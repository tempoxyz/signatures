#!/bin/sh
# Clone upstream Aeneas and apply the numbered repo patches (Lean library only,
# no OCaml). Used by scripts/check.sh so Lean builds work without opam.
set -eu

cd "$(dirname "$0")/.."
repo_root=$(pwd)
rev=2e3d4488280bb8a95411db81019a7854a784861f
patch_dir="$repo_root/aeneas-patches"

sha256_stdin() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum | awk '{print $1}'
  else
    shasum -a 256 | awk '{print $1}'
  fi
}

patches=$(
  cd "$patch_dir"
  LC_ALL=C
  for p in [0-9][0-9][0-9][0-9]-*.patch; do
    [ -f "$p" ] && printf '%s\n' "$p"
  done | LC_ALL=C sort
)
if [ -z "$patches" ]; then
  echo "error: no numbered patches found under $patch_dir" >&2
  exit 1
fi

digest=$(
  {
    printf 'rev %s\n' "$rev"
    printf '%s\n' "$patches" | while IFS= read -r name; do
      [ -n "$name" ] || continue
      printf 'patch %s\n' "$name"
      cat "$patch_dir/$name"
    done
  } | sha256_stdin
)

fresh_clone=0
if [ ! -d .tools/aeneas/.git ]; then
  git clone --quiet https://github.com/AeneasVerif/aeneas.git .tools/aeneas
  fresh_clone=1
fi
cd .tools/aeneas

head_rev=$(git rev-parse HEAD 2>/dev/null || true)
recorded_head=$(cat .git/aeneas-applied-head 2>/dev/null || true)
recorded_digest=$(cat .git/aeneas-patches.sha256 2>/dev/null || true)
dirty=$(git status --porcelain)
am_in_progress=0
if [ -d .git/rebase-apply ] || [ -d .git/rebase-merge ]; then
  am_in_progress=1
fi

if [ "$fresh_clone" = "0" ] && [ "$am_in_progress" = "0" ] && [ -z "$dirty" ] && \
   [ -n "$head_rev" ] && [ "$head_rev" = "$recorded_head" ] && \
   [ "$digest" = "$recorded_digest" ]; then
  exit 0
elif [ "$fresh_clone" = "0" ] && { \
     [ "$am_in_progress" = "1" ] || [ -n "$dirty" ] || \
     { [ -n "$head_rev" ] && [ "$head_rev" != "$rev" ] && [ "$head_rev" != "$recorded_head" ]; }; \
   }; then
  if [ -z "${CI:-}" ] && [ "${FORCE_RESET:-0}" != "1" ]; then
    echo "error: .tools/aeneas has local modifications or unexported commits." >&2
    echo "Export them with git format-patch into aeneas-patches/ or re-run with FORCE_RESET=1." >&2
    exit 1
  fi
fi

git am --abort 2>/dev/null || true
if ! git cat-file -e "${rev}^{commit}" 2>/dev/null; then
  git fetch --quiet origin "$rev"
fi
git checkout --quiet --force "$rev"
git clean -fdq --exclude=.lake
rm -f .git/aeneas-applied-head .git/aeneas-patches.sha256
printf '%s\n' "$patches" | while IFS= read -r name; do
  [ -n "$name" ] || continue
  if ! GIT_COMMITTER_NAME="rust-pq" GIT_COMMITTER_EMAIL="noreply@local" \
    git am --no-gpg-sign --quiet "$patch_dir/$name"; then
    echo "error: failed to apply aeneas-patches/$name" >&2
    exit 1
  fi
done
git rev-parse HEAD > .git/aeneas-applied-head
printf '%s\n' "$digest" > .git/aeneas-patches.sha256

set -euo pipefail
case "$TOOLS" in
  base) want=$BASE_SHA ;;
  head) want=$HEAD_SHA ;;
  *) echo "::error::the plan named tools '$TOOLS', neither base nor head"; exit 1 ;;
esac
[[ "$want" =~ ^[0-9a-f]{40}([0-9a-f]{24})?$ ]] || {
  echo "::error::the work step recorded no commit id for the $TOOLS: '$want'"; exit 1; }
python - "$want" <<'PY'
import os, re, subprocess, sys
want = sys.argv[1]
# a file of a statement folder: projects/<p>/<h>/<name>.v, projects/<p>/<h>/dune, projects/<p>/<h>/images/dune
name = re.compile(r"projects/[^/]+/[^/]+/(?:[^/]+\.v|dune|images/dune)")
env = dict(os.environ, GIT_NO_REPLACE_OBJECTS="1", GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)
# what these gits take of the global configuration: the stall guard's proxy for github.com, which a lazy fetch here goes
# through (tools/oft/README.md, "The stall guard"). Where it comes from the guard's include, a file of the guard's
# supervisor under /proc/ in either of its forms, the include goes on, and with it the extra names that the file gives
# git in the clones of the job's workspace, so that these gits lose both when the guard ends; else the proxy alone does.
# The script ships to the public repository, whose tree has no tools/publish/, so it reads as guard_proxy_entry of
# tools/publish/fetch-refs does, in a copy of its own.
guard = "http.https://github.com/.proxy"
read = subprocess.run(["git", "config", "--global", "--includes", "--show-origin", "--get", guard],
                      capture_output=True, text=True)
origin, _, value = read.stdout.rstrip("\n").partition("\t")
if read.returncode == 0 and value:
    path = origin[len("file:"):] if origin.startswith("file:") else ""
    included = re.fullmatch(r"/proc/[0-9]+/(?:cwd/[0-9a-f]{32}\.gitconfig|fd/[0-9]+)", path)
    key, value = ("include.path", path) if included else (guard, value)
    n = int(env.get("GIT_CONFIG_COUNT", "0"))
    env.update({"GIT_CONFIG_COUNT": str(n + 1), "GIT_CONFIG_KEY_%d" % n: key, "GIT_CONFIG_VALUE_%d" % n: value})
def git(*args, data=None):
    return subprocess.run(["git", "-C", "base", *args], input=data, env=env, check=True,
                          capture_output=True).stdout
listed = git("ls-tree", "-r", "-z", "--full-tree", "--name-only", want, "--", "projects").decode()
committed = {p for p in listed.split("\0") if name.fullmatch(p)}
def entries(d):
    try:
        return list(os.scandir(d))
    except (FileNotFoundError, NotADirectoryError):
        return []
now, odd = {}, []
for p in entries("base/projects"):
    for h in (entries(p.path) if p.is_dir(follow_symlinks=False) else []):
        if not h.is_dir(follow_symlinks=False):
            continue
        found = [(f, "projects/%s/%s/%s" % (p.name, h.name, f.name)) for f in entries(h.path)]
        images = [f for f, _ in found if f.name == "images" and f.is_dir(follow_symlinks=False)]
        found += [(g, "projects/%s/%s/images/%s" % (p.name, h.name, g.name))
                  for d in images for g in entries(d.path)]
        for f, rel in found:
            if not name.fullmatch(rel):
                continue
            if f.is_file(follow_symlinks=False):
                now[rel] = f.path
            else:
                odd.append(rel)
both = sorted(committed & set(now))
out = git("cat-file", "--batch", data="".join("%s:%s\n" % (want, rel) for rel in both).encode())
differ, i = [], 0
for rel in both:
    j = out.index(b"\n", i)
    head = out[i:j].split()
    if len(head) != 3 or head[1] != b"blob":
        differ.append(rel)
        i = j + 1
        continue
    size = int(head[2])
    blob, i = out[j + 1:j + 1 + size], j + 1 + size + 1
    with open(now[rel], "rb") as f:
        if f.read() != blob:
            differ.append(rel)
bad = [("changed", r) for r in differ] + [("added", r) for r in sorted(set(now) - committed)]
bad += [("deleted", r) for r in sorted(committed - set(now))] + [("not a regular file", r) for r in sorted(odd)]
for why, rel in bad:
    print("%s: %s" % (rel, why))
if bad:
    print("::error::%d file(s) above, as the %s's tools render them for this check, are not the committed "
          "ones of %s: the rendering changed what a statement says with no committed statement file changed "
          "with it" % (len(bad), os.environ["TOOLS"], want[:12]))
    sys.exit(1)
print("the %d statement files this check compiles are the committed ones of %s" % (len(both), want[:12]))
PY

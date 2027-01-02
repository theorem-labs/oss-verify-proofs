/* The static launcher of the Rocq actions. A Rocq action's input root holds no system: the image's tree lies under
 * buck-out/, so its programs start through the image's own loader, and no shell raises the stack.
 *
 * usage: launch [OPTION]... -- PROGRAM [ARGUMENT]...
 *        NAME [ARGUMENT]...    where NAME.launch exists: its lines are the options, then "--" and PROGRAM, and the
 *                              ARGUMENTs follow PROGRAM's (a copy of the launcher that stands in for a program)
 *
 *   --stack N        set the stack's soft limit to N bytes, or to the hard limit where that is lower
 *   --flags-out F    write to F the JSON list of PROGRAM's arguments after its first `compile`, as they are run
 *   --view V         lay the view that the JSON file V describes in the folder VIEW of the working folder and run
 *                    PROGRAM there (below)
 *   --loader L       run PROGRAM through the loader L, with PROGRAM as its argv[0]
 *   --env K=V        set K to V in PROGRAM's environment (repeatable)
 *   --compile-args NAME
 *                    fail, naming the compile's source file NAME and the argument, where PROGRAM's arguments are not of
 *                    the shape that the compile rule gives them (check_args)
 *
 * V is {"links": E, "outputs": E, "folders": [P...], "closure": [N...]}, where E maps each path of the view to a
 * declared path, as an object whose values are a path or a list of one path, or as a list of the two in turn. A
 * declared path and each N are read from V's own folder, so that V holds no path from the project root, which would
 * hold Buck2's isolation dir. Each N is a node of the closure, a JSON file {"links": E, "closure": [N...]} whose
 * declared paths and Ns are read from its own folder: a compile's view names the nodes of the files that it imports
 * directly, each of which names its own imports', so that no file lists a whole closure, which would grow with the
 * depth of the imports. The launcher takes each N as a path from the working folder, the input root, with each `.`
 * dropped and each `x/..` folded, and refuses an absolute N and an N that leaves the root. It walks the nodes
 * breadth-first from V's, reads each such path once, however many routes reach it, and takes each node's links as
 * V's own. It keys a node by its path, not by its file's inode, as a worker may hard-link two equal node files whose
 * Ns name other nodes from their own folders. It makes each folder P of the view and the folders on the way to each
 * path, links each path of "links" to its declared path, runs PROGRAM in VIEW, and once PROGRAM exits 0 moves each
 * path of "outputs" that PROGRAM wrote to its declared path. So the paths that PROGRAM is given are paths of the view
 * alone, and none of them holds the isolation dir or is absolute. PROGRAM and L are paths from the folder that PROGRAM
 * runs in. PROGRAM's exit status is the launcher's; the launcher's own failures exit 127.
 */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

#define VIEW "rocq-view"
#define FAILED 127

static __attribute__((noreturn)) void die(const char *what, const char *detail) {
	fprintf(stderr, "launch: %s%s%s\n", what, detail ? ": " : "", detail ? detail : "");
	exit(FAILED);
}

static void *grow(void *p, size_t n) {
	p = realloc(p, n);
	if (!p)
		die("out of memory", NULL);
	return p;
}

static char *join(const char *a, const char *b) {
	size_t n = strlen(a) + strlen(b) + 2;
	char *s = grow(NULL, n);
	snprintf(s, n, "%s/%s", a, b);
	return s;
}

/* The JSON of the view: a small reader of objects, arrays and strings. */
struct reader {
	const char *s, *end, *file;
};

static void bad_json(struct reader *r) {
	die("the view is not JSON of its form", r->file);
}

static void blank(struct reader *r) {
	while (r->s < r->end && (*r->s == ' ' || *r->s == '\n' || *r->s == '\r' || *r->s == '\t'))
		r->s++;
}

static int peek(struct reader *r) {
	blank(r);
	return r->s < r->end ? *r->s : -1;
}

static void expect(struct reader *r, char c) {
	if (peek(r) != c)
		bad_json(r);
	r->s++;
}

static void put_utf8(char **out, size_t *len, size_t *cap, unsigned cp) {
	char buf[4];
	int n;
	if (cp < 0x80)
		buf[0] = cp, n = 1;
	else if (cp < 0x800)
		buf[0] = 0xc0 | cp >> 6, buf[1] = 0x80 | (cp & 0x3f), n = 2;
	else if (cp < 0x10000)
		buf[0] = 0xe0 | cp >> 12, buf[1] = 0x80 | (cp >> 6 & 0x3f), buf[2] = 0x80 | (cp & 0x3f), n = 3;
	else
		buf[0] = 0xf0 | cp >> 18, buf[1] = 0x80 | (cp >> 12 & 0x3f), buf[2] = 0x80 | (cp >> 6 & 0x3f),
		buf[3] = 0x80 | (cp & 0x3f), n = 4;
	if (*len + n + 1 > *cap)
		*out = grow(*out, *cap = 2 * (*cap + n + 1));
	memcpy(*out + *len, buf, n);
	*len += n;
}

static unsigned hex4(struct reader *r) {
	unsigned v = 0;
	for (int i = 0; i < 4; i++, r->s++) {
		if (r->s >= r->end)
			bad_json(r);
		char c = *r->s;
		if (c >= '0' && c <= '9')
			v = v * 16 + (c - '0');
		else if (c >= 'a' && c <= 'f')
			v = v * 16 + (c - 'a' + 10);
		else if (c >= 'A' && c <= 'F')
			v = v * 16 + (c - 'A' + 10);
		else
			bad_json(r);
	}
	return v;
}

static char *string(struct reader *r) {
	expect(r, '"');
	size_t len = 0, cap = 64;
	char *out = grow(NULL, cap);
	while (r->s < r->end && *r->s != '"') {
		unsigned c = (unsigned char)*r->s++;
		if (c == '\\') {
			if (r->s >= r->end)
				bad_json(r);
			c = (unsigned char)*r->s++;
			switch (c) {
			case 'b': c = '\b'; break;
			case 'f': c = '\f'; break;
			case 'n': c = '\n'; break;
			case 'r': c = '\r'; break;
			case 't': c = '\t'; break;
			case 'u': {
				c = hex4(r);
				if (c >= 0xd800 && c < 0xdc00 && r->end - r->s >= 6 && r->s[0] == '\\' && r->s[1] == 'u') {
					r->s += 2;
					unsigned lo = hex4(r);
					c = 0x10000 + ((c - 0xd800) << 10) + (lo - 0xdc00);
				}
				put_utf8(&out, &len, &cap, c);
				continue;
			}
			default: break;
			}
		}
		if (len + 2 > cap)
			out = grow(out, cap *= 2);
		out[len++] = c;
	}
	expect(r, '"');
	out[len] = '\0';
	return out;
}

struct entries {
	char **view, **declared;
	size_t n, cap;
};

static void add(struct entries *e, char *view, char *declared) {
	if (e->n == e->cap) {
		e->cap = e->cap ? 2 * e->cap : 256;
		e->view = grow(e->view, e->cap * sizeof *e->view);
		e->declared = grow(e->declared, e->cap * sizeof *e->declared);
	}
	e->view[e->n] = view;
	e->declared[e->n++] = declared;
}

static void entries(struct reader *r, struct entries *e) {
	if (peek(r) == '[') {
		r->s++;
		while (peek(r) != ']') {
			char *view = string(r);
			expect(r, ',');
			add(e, view, string(r));
			if (peek(r) == ',')
				r->s++;
		}
		r->s++;
		return;
	}
	expect(r, '{');
	while (peek(r) != '}') {
		char *view = string(r);
		expect(r, ':');
		char *declared;
		if (peek(r) == '[') {
			r->s++;
			declared = string(r);
			expect(r, ']');
		} else
			declared = string(r);
		add(e, view, declared);
		if (peek(r) == ',')
			r->s++;
	}
	r->s++;
}

/* A declared path, read from base, as a whole path. */
static char *declared_path(const char *base, const char *declared) {
	return declared[0] == '/' ? strdup(declared) : join(base, declared);
}

/* The bytes of the file that fd opens, whose stat is st; the caller frees them. */
static char *read_whole(int fd, const struct stat *st, const char *what, const char *file) {
	char *data = grow(NULL, st->st_size + 1);
	for (off_t got = 0; got < st->st_size;) {
		ssize_t n = read(fd, data + got, st->st_size - got);
		if (n <= 0)
			die(what, file);
		got += n;
	}
	close(fd);
	return data;
}

/* A list of strings. */
static void strings(struct reader *r, struct entries *e) {
	expect(r, '[');
	while (peek(r) != ']') {
		add(e, string(r), NULL);
		if (peek(r) == ',')
			r->s++;
	}
	r->s++;
}

static void read_view(const char *file, struct entries *links, struct entries *outputs, struct entries *folders,
		      struct entries *closure) {
	int fd = open(file, O_RDONLY);
	struct stat st;
	if (fd < 0 || fstat(fd, &st) != 0)
		die("cannot read the view", file);
	char *data = read_whole(fd, &st, "cannot read the view", file);
	struct reader r = {data, data + st.st_size, file};
	expect(&r, '{');
	while (peek(&r) != '}') {
		char *key = string(&r);
		expect(&r, ':');
		if (!strcmp(key, "links"))
			entries(&r, links);
		else if (!strcmp(key, "outputs"))
			entries(&r, outputs);
		else if (!strcmp(key, "folders"))
			strings(&r, folders);
		else if (!strcmp(key, "closure"))
			strings(&r, closure);
		else
			die("the view has a key other than links, outputs, folders and closure", key);
		if (peek(&r) == ',')
			r.s++;
	}
	free(data);
}

static __attribute__((noreturn)) void die_in(const char *what, const char *file, const char *detail) {
	size_t n = strlen(file) + strlen(detail) + 3;
	char *where = grow(NULL, n);
	snprintf(where, n, "%s: %s", file, detail);
	die(what, where);
}

static int is_up(const char *s, size_t k) {
	return k == 2 && s[0] == '.' && s[1] == '.';
}

/* A relative path with each empty and `.` component dropped and each `x/..` folded, or "." where none is left. */
static char *normalize(const char *path) {
	char *out = grow(NULL, strlen(path) + 2);
	size_t n = 0;
	for (const char *s = path; *s;) {
		size_t k = strcspn(s, "/");
		const char *last = n && is_up(s, k) ? memrchr(out, '/', n) : NULL;
		size_t top = last ? last - out + 1 : 0;
		if (n && is_up(s, k) && !is_up(out + top, n - top))
			n = top ? top - 1 : 0;
		else if (k && !(k == 1 && s[0] == '.')) {
			if (n)
				out[n++] = '/';
			memcpy(out + n, s, k);
			n += k;
		}
		s += k;
		if (*s)
			s++;
	}
	if (!n)
		out[n++] = '.';
	out[n] = '\0';
	return out;
}

/* The folder of V from the working folder, normalized; ".." where V lies outside the working folder, so that each node
 * that V names lies outside too. */
static char *view_folder(const char *view, const char *cwd) {
	if (view[0] == '/') {
		size_t n = strlen(cwd);
		if (strncmp(view, cwd, n) || view[n] != '/')
			return strdup("..");
		view += n + 1;
	}
	const char *slash = strrchr(view, '/');
	char *dir = slash ? strndup(view, slash - view) : strdup(".");
	char *folder = normalize(dir);
	free(dir);
	return folder;
}

/* The nodes of the closure reached so far, by path, in open addressing that is at most half full. */
struct path_set {
	char **slot;
	size_t n, cap;
};

static char **path_slot(struct path_set *s, const char *p) {
	unsigned long long h = 0xcbf29ce484222325ull;
	for (const unsigned char *c = (const unsigned char *)p; *c; c++)
		h = (h ^ *c) * 0x100000001b3ull;
	size_t i = (h ^ h >> 32) & (s->cap - 1);
	while (s->slot[i] && strcmp(s->slot[i], p))
		i = (i + 1) & (s->cap - 1);
	return &s->slot[i];
}

/* Adds p to s: 0 where s holds it already, else 1. */
static int path_add(struct path_set *s, char *p) {
	if (2 * (s->n + 1) > s->cap) {
		struct path_set old = *s;
		s->cap = old.cap ? 2 * old.cap : 64;
		s->slot = grow(NULL, s->cap * sizeof *s->slot);
		memset(s->slot, 0, s->cap * sizeof *s->slot);
		for (size_t k = 0; k < old.cap; k++)
			if (old.slot[k])
				*path_slot(s, old.slot[k]) = old.slot[k];
		free(old.slot);
	}
	char **at = path_slot(s, p);
	if (*at)
		return 0;
	*at = p;
	s->n++;
	return 1;
}

/* Adds to closure, unless seen holds it, the node that ref names in the file from, ref read from folder, from's folder:
 * by the node's normalized path from the working folder, which seen keys. */
static void reach(const char *from, const char *folder, const char *ref, struct path_set *seen,
		  struct entries *closure) {
	if (ref[0] == '/')
		die_in("a node of the view's closure named by an absolute path", from, ref);
	char *joined = join(folder, ref);
	char *node = normalize(joined);
	free(joined);
	if (!strcmp(node, "..") || !strncmp(node, "../", 3))
		die_in("a node of the view's closure outside the working folder", from, ref);
	if (path_add(seen, node))
		add(closure, node, NULL);
	else
		free(node);
}

/* The node at file, a normalized path from the working folder cwd: its links go to links, their declared paths made
 * whole from the node's own folder, so that the view's laying takes them as V's, and its Ns go to closure. */
static void read_node(const char *file, const char *cwd, struct entries *links, struct path_set *seen,
		      struct entries *closure) {
	int fd = open(file, O_RDONLY);
	struct stat st;
	if (fd < 0 || fstat(fd, &st) != 0)
		die("cannot read a node of the view's closure", file);
	char *data = read_whole(fd, &st, "cannot read a node of the view's closure", file);
	const char *slash = strrchr(file, '/');
	char *folder = slash ? strndup(file, slash - file) : strdup(".");
	char *base = slash ? join(cwd, folder) : strdup(cwd);
	struct reader r = {data, data + st.st_size, file};
	expect(&r, '{');
	while (peek(&r) != '}') {
		char *key = string(&r);
		expect(&r, ':');
		if (!strcmp(key, "links")) {
			size_t first = links->n;
			entries(&r, links);
			for (size_t k = first; k < links->n; k++) {
				char *whole = declared_path(base, links->declared[k]);
				free(links->declared[k]);
				links->declared[k] = whole;
			}
		} else if (!strcmp(key, "closure")) {
			expect(&r, '[');
			while (peek(&r) != ']') {
				char *ref = string(&r);
				reach(file, folder, ref, seen, closure);
				free(ref);
				if (peek(&r) == ',')
					r.s++;
			}
			r.s++;
		} else
			die_in("a node of the view's closure has a key other than links and closure", file, key);
		free(key);
		if (peek(&r) == ',')
			r.s++;
	}
	free(base);
	free(folder);
	free(data);
}

/* Adds to links the links of each node that a breadth-first walk reaches from the Ns of V, the file view. */
static void walk(const char *view, const char *cwd, struct entries *refs, struct entries *links) {
	struct path_set seen = {0};
	struct entries closure = {0};
	char *folder = view_folder(view, cwd);
	for (size_t k = 0; k < refs->n; k++)
		reach(view, folder, refs->view[k], &seen, &closure);
	for (size_t k = 0; k < closure.n; k++)
		read_node(closure.view[k], cwd, links, &seen, &closure);
	free(folder);
	free(seen.slot);
}

/* A path of the view: relative, with no empty, `.` or `..` component. */
static void check_view_path(const char *p) {
	if (!*p || *p == '/')
		die("a path of the view that is not inside it", p);
	for (const char *s = p; *s;) {
		size_t n = strcspn(s, "/");
		if (n == 0 || (n == 1 && s[0] == '.') || (n == 2 && s[0] == '.' && s[1] == '.'))
			die("a path of the view that is not inside it", p);
		s += n;
		if (*s)
			s++;
	}
}

static void make_parents(char *path) {
	for (char *s = path + 1; *s; s++) {
		if (*s != '/')
			continue;
		*s = '\0';
		if (mkdir(path, 0755) != 0 && errno != EEXIST)
			die("cannot make the folder", path);
		*s = '/';
	}
}

static void write_flags(const char *file, int argc, char **argv) {
	int i = 0;
	while (i < argc && strcmp(argv[i], "compile"))
		i++;
	if (i == argc)
		die("--flags-out, but PROGRAM has no argument `compile`", file);
	make_parents(strdup(file));
	FILE *f = fopen(file, "w");
	if (!f)
		die("cannot write the flags", file);
	fputc('[', f);
	for (int j = i + 1; j < argc; j++) {
		fputs(j > i + 1 ? ", \"" : "\"", f);
		for (const unsigned char *s = (const unsigned char *)argv[j]; *s; s++) {
			if (*s == '"' || *s == '\\')
				fprintf(f, "\\%c", *s);
			else if (*s < 0x20)
				fprintf(f, "\\u%04x", *s);
			else
				fputc(*s, f);
		}
		fputc('"', f);
	}
	fputs("]\n", f);
	if (fclose(f) != 0)
		die("cannot write the flags", file);
}

static void move(const char *from, const char *to, const char *view_path) {
	struct stat st;
	if (lstat(from, &st) != 0 || !S_ISREG(st.st_mode))
		die("PROGRAM wrote no file at the output", view_path);
	char *parent = strdup(to);
	make_parents(parent);
	if (rename(from, to) == 0)
		return;
	if (errno != EXDEV)
		die("cannot move the output", view_path);
	int in = open(from, O_RDONLY), out = open(to, O_WRONLY | O_CREAT | O_TRUNC, st.st_mode & 0777);
	if (in < 0 || out < 0)
		die("cannot copy the output", view_path);
	char buf[1 << 16];
	ssize_t n;
	while ((n = read(in, buf, sizeof buf)) > 0)
		if (write(out, buf, n) != n)
			die("cannot copy the output", view_path);
	if (n < 0 || close(out) != 0)
		die("cannot copy the output", view_path);
	close(in);
	unlink(from);
}

/* DUNE_NATIVE_FLAGS of defs.bzl, which every compile passes after the theory's and the toolchain's flags. */
static const char *const native_flags[] = {"-w", "-deprecated-native-compiler-option", "-w",
                                           "-native-compiler-disabled", "-native-compiler", "ondemand"};

/* Whether native_flags stand at args[i], before the source at args[last]. */
static int native_at(char **args, int i, int last) {
	int count = sizeof native_flags / sizeof *native_flags;
	if (i + count > last)
		return 0;
	for (int k = 0; k < count; k++)
		if (strcmp(args[i + k], native_flags[k]))
			return 0;
	return 1;
}

/* The count of the arguments of a theory's or a toolchain's flag of an admitted shape at args[i], before the source at
 * args[last], or 0: `-w VALUE`, and the bare -write-interface of the fork's rocq#34, which writes the library's
 * interface beside its .vo and names its fresh universe levels by their declarations, loading nothing and setting no
 * option. */
static int shape_at(char **args, int i, int last) {
	if (i + 1 < last && !strcmp(args[i], "-w"))
		return 2;
	return i < last && !strcmp(args[i], "-write-interface");
}

/* Refuse, naming NAME and the argument, the compile's arguments args[0..n) after PROGRAM unless they are in the order
 * and of the shapes that defs.bzl's compile action gives them, before PROGRAM runs, so that Rocq reads no option that
 * this check does not know: compile and -q; the theory's and the toolchain's flags, each of a shape of shape_at;
 * native_flags; -boot; one or more pairs `-R DIR NAME` or `-Q DIR NAME`; the source, alone and last. -q keeps the
 * user's rcfile out (sysinit/coqargs.ml:417 of the fork); Rocq reads its arguments by position, and right after compile
 * no option can take -q as its value. A flag of another shape, whatever flags.bzl or the theory gives, is refused until
 * shape_at admits its shape. */
static void check_args(const char *name, char **args, int n) {
	if (n < 2 || strcmp(args[0], "compile") || strcmp(args[1], "-q")) {
		fprintf(stderr, "launch: %s: the compile's arguments do not start with compile -q, so Rocq may load the user's "
		        "rcfile, which this check does not read\n", name);
		exit(FAILED);
	}
	int last = n - 1, i = 2, pairs = 0;
	for (int k; !native_at(args, i, last) && (k = shape_at(args, i, last));)
		i += k;
	if (native_at(args, i, last)) {
		i += sizeof native_flags / sizeof *native_flags;
		if (i < last && !strcmp(args[i], "-boot"))
			for (i++; i + 2 < last && (!strcmp(args[i], "-R") || !strcmp(args[i], "-Q")); i += 3)
				pairs++;
	}
	if (i > last) {
		fprintf(stderr, "launch: %s: the compile's arguments end before the source, which the compile rule passes "
		        "last\n", name);
		exit(FAILED);
	}
	size_t len = strlen(args[i]);
	if (!pairs || i != last || args[i][0] == '-' || len < 3 || strcmp(args[i] + len - 2, ".v")) {
		fprintf(stderr, "launch: %s: the compile's argument %d, %s, is none that the compile rule passes there\n", name,
		        i + 1, args[i]);
		exit(FAILED);
	}
}

int main(int argc, char **argv) {
	char **all = argv + 1;
	int n = argc - 1;
	const char *argv0 = NULL;

	/* NAME.launch beside NAME: a copy of the launcher that stands in for a program. */
	char self[PATH_MAX];
	const char *me = argv[0];
	if (!strchr(me, '/')) {
		ssize_t len = readlink("/proc/self/exe", self, sizeof self - 1);
		if (len < 0)
			die("cannot read /proc/self/exe", NULL);
		self[len] = '\0';
		me = self;
	}
	char *conf = grow(NULL, strlen(me) + 8);
	sprintf(conf, "%s.launch", me);
	FILE *cf = fopen(conf, "r");
	if (cf) {
		argv0 = argv[0];
		char **lines = NULL;
		size_t count = 0;
		char *line = NULL;
		size_t cap = 0;
		ssize_t len;
		while ((len = getline(&line, &cap, cf)) >= 0) {
			if (len && line[len - 1] == '\n')
				line[--len] = '\0';
			lines = grow(lines, (count + 1) * sizeof *lines);
			lines[count++] = strdup(line);
		}
		fclose(cf);
		all = grow(NULL, (count + argc) * sizeof *all);
		memcpy(all, lines, count * sizeof *all);
		memcpy(all + count, argv + 1, (argc - 1) * sizeof *all);
		n = count + argc - 1;
	}

	const char *loader = NULL, *flags_out = NULL, *view = NULL, *compiled = NULL;
	unsigned long long stack = 0;
	int i = 0;
	for (; i < n && strcmp(all[i], "--"); i += 2) {
		if (i + 1 >= n)
			die("an option without its value", all[i]);
		const char *o = all[i], *v = all[i + 1];
		if (!strcmp(o, "--stack")) {
			char *end;
			stack = strtoull(v, &end, 10);
			if (*end || !*v)
				die("--stack takes a number of bytes", v);
		} else if (!strcmp(o, "--flags-out"))
			flags_out = v;
		else if (!strcmp(o, "--view"))
			view = v;
		else if (!strcmp(o, "--loader"))
			loader = v;
		else if (!strcmp(o, "--env")) {
			const char *eq = strchr(v, '=');
			if (!eq || eq == v)
				die("--env takes K=V", v);
			char *k = strndup(v, eq - v);
			if (setenv(k, eq + 1, 1) != 0)
				die("cannot set", k);
		} else if (!strcmp(o, "--compile-args"))
			compiled = v;
		else
			die("an unknown option", o);
	}
	if (i + 1 >= n)
		die("no PROGRAM after --", NULL);
	char *prog = all[i + 1];
	char **rest = all + i + 2;
	int nrest = n - i - 2;

	if (stack) {
		struct rlimit r;
		if (getrlimit(RLIMIT_STACK, &r) != 0)
			die("getrlimit", strerror(errno));
		r.rlim_cur = (r.rlim_max != RLIM_INFINITY && r.rlim_max < stack) ? r.rlim_max : stack;
		if (setrlimit(RLIMIT_STACK, &r) != 0)
			die("setrlimit", strerror(errno));
	}
	if (flags_out)
		write_flags(flags_out, nrest, rest);

	struct entries links = {0}, outputs = {0}, folders = {0}, closure = {0};
	char **from = NULL, **to = NULL;
	if (view) {
		char cwd[PATH_MAX];
		if (!getcwd(cwd, sizeof cwd))
			die("getcwd", strerror(errno));
		char *dir = strdup(view);
		char *slash = strrchr(dir, '/');
		if (slash)
			*slash = '\0';
		char *base = slash ? (dir[0] == '/' ? dir : join(cwd, dir)) : strdup(cwd);
		read_view(view, &links, &outputs, &folders, &closure);
		walk(view, cwd, &closure, &links);
		if (mkdir(VIEW, 0755) != 0)
			die("cannot make the view's folder", VIEW);
		for (size_t k = 0; k < folders.n; k++) {
			check_view_path(folders.view[k]);
			char *at = join(VIEW, folders.view[k]);
			char *with_slash = join(at, "");
			make_parents(with_slash);
		}
		for (size_t k = 0; k < links.n; k++) {
			check_view_path(links.view[k]);
			char *target = declared_path(base, links.declared[k]);
			struct stat st;
			if (stat(target, &st) != 0)
				die("a declared path of the view is not found", links.declared[k]);
			char *at = join(VIEW, links.view[k]);
			make_parents(at);
			if (symlink(target, at) != 0) {
				char old[PATH_MAX];
				ssize_t len = errno == EEXIST ? readlink(at, old, sizeof old - 1) : -1;
				if (len < 0 || (old[len] = '\0', strcmp(old, target)))
					die("two declared paths for one path of the view", links.view[k]);
			}
		}
		from = grow(NULL, (outputs.n + 1) * sizeof *from);
		to = grow(NULL, (outputs.n + 1) * sizeof *to);
		for (size_t k = 0; k < outputs.n; k++) {
			check_view_path(outputs.view[k]);
			from[k] = join(VIEW, outputs.view[k]);
			make_parents(from[k]);
			to[k] = declared_path(base, outputs.declared[k]);
			from[k] = join(cwd, from[k]);
		}
		if (chdir(VIEW) != 0)
			die("cannot enter the view's folder", VIEW);
	}
	if (compiled)
		check_args(compiled, rest, nrest);

	char **args = grow(NULL, (nrest + 5) * sizeof *args);
	int k = 0;
	const char *path = prog;
	if (loader) {
		path = loader;
		args[k++] = (char *)loader;
		args[k++] = "--argv0";
		args[k++] = (char *)(argv0 ? argv0 : prog);
	}
	args[k++] = prog;
	for (int j = 0; j < nrest; j++)
		args[k++] = rest[j];
	args[k] = NULL;

	if (!outputs.n) {
		execv(path, args);
		die("cannot run", path);
	}
	pid_t pid = fork();
	if (pid < 0)
		die("fork", strerror(errno));
	if (pid == 0) {
		execv(path, args);
		die("cannot run", path);
	}
	int status;
	while (waitpid(pid, &status, 0) < 0)
		if (errno != EINTR)
			die("waitpid", strerror(errno));
	if (WIFSIGNALED(status))
		return 128 + WTERMSIG(status);
	if (WEXITSTATUS(status) != 0)
		return WEXITSTATUS(status);
	for (size_t j = 0; j < outputs.n; j++)
		move(from[j], to[j], outputs.view[j]);
	return 0;
}

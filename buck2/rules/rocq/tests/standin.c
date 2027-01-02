/* The stub toolchain's stand-in for `rocq compile`: no Rocq, only the outputs that a compile declares, as functions
 * of the parts of the file that a change of each kind changes.
 *
 * usage: standin compile [FLAG]... FILE.v
 *
 * It takes the file's Rocq comments out first (nested, as Rocq lexes them, with string literals lexed inside them
 * too), and drops each line that holds nothing but blanks once its comments are out. Of the lines left, those from a
 * line that holds `Proof.` to the next line that holds `Qed.`, `Defined.`, `Admitted.` or `Abort.` are the proof
 * lines. It writes FILE.vo from the proof lines, FILE.glob from every line left, and, given -write-interface, FILE.vos
 * from the other lines: a comment edit changes no output, a statement edit the interface alone, and a proof edit,
 * its layout included, the .vo alone. For each line left that is `Redirect "<name>" Print Assumptions <term>.`, as
 * the unit check's wrappers write them, it writes <name>.out in its working folder with what Rocq prints for a term
 * that assumes nothing, so that a stub unit's check runs its wrappers with this program as `rocq`.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static __attribute__((noreturn)) void die(const char *what, const char *detail) {
	fprintf(stderr, "standin: %s: %s\n", what, detail);
	exit(1);
}

static char *read_file(const char *path, size_t *len) {
	FILE *f = fopen(path, "rb");
	if (!f)
		die("cannot read", path);
	size_t cap = 1 << 16, n = 0;
	char *data = malloc(cap);
	size_t got;
	while (data && (got = fread(data + n, 1, cap - n, f)) > 0)
		if ((n += got) == cap)
			data = realloc(data, cap *= 2);
	if (!data || ferror(f))
		die("cannot read", path);
	fclose(f);
	*len = n;
	return data;
}

/* Whether the line holds the sentence word (`Proof.`), not as the end of a longer name. */
static int holds(const char *line, const char *word) {
	for (const char *s = strstr(line, word); s; s = strstr(s + 1, word)) {
		char before = s == line ? ' ' : s[-1];
		if (!(before == '_' || before == '\'' || before == '.' || (before >= '0' && before <= '9') ||
		      (before >= 'a' && before <= 'z') || (before >= 'A' && before <= 'Z')))
			return 1;
	}
	return 0;
}

static void write_file(const char *base, const char *ext, const char *data, size_t len) {
	char *path = malloc(strlen(base) + strlen(ext) + 1);
	sprintf(path, "%s%s", base, ext);
	FILE *f = fopen(path, "wb");
	if (!f || fwrite(data, 1, len, f) != len || fclose(f) != 0)
		die("cannot write", path);
}

/* <name>.out of each line of code that is `Redirect "<name>" Print Assumptions <term>.`, in the working folder. */
static void redirects(const char *code, size_t c) {
	static const char closed[] = "Closed under the global context\n";
	for (size_t s = 0; s < c;) {
		size_t e = s;
		while (e < c && code[e] != '\n')
			e++;
		char *line = strndup(code + s, e - s);
		const char *p = line + strspn(line, " \t");
		static const char head[] = "Redirect \"", tail[] = "\" Print Assumptions ";
		const char *q = strncmp(p, head, strlen(head)) ? NULL : strchr(p + strlen(head), '"');
		if (q && !strncmp(q, tail, strlen(tail))) {
			char *base = strndup(p + strlen(head), q - p - strlen(head));
			write_file(base, ".out", closed, strlen(closed));
			free(base);
		}
		free(line);
		s = e + 1;
	}
}

int main(int argc, char **argv) {
	if (argc < 3 || strcmp(argv[1], "compile"))
		die("usage", "standin compile [FLAG]... FILE.v");
	const char *src = NULL;
	int interface = 0;
	for (int i = 2; i < argc; i++) {
		size_t n = strlen(argv[i]);
		if (n > 2 && !strcmp(argv[i] + n - 2, ".v"))
			src = argv[i];
		if (!strcmp(argv[i], "-write-interface"))
			interface = 1;
	}
	if (!src)
		die("no file", "FILE.v");
	size_t len;
	char *text = read_file(src, &len);

	/* The text with its comments out, and for each of its lines whether a comment was in it. */
	char *code = malloc(len + 1);
	char *commented = calloc(len + 1, 1);
	size_t c = 0, line_start = 0;
	int depth = 0;
	for (size_t i = 0; i < len;) {
		if (text[i] == '(' && i + 1 < len && text[i + 1] == '*') {
			depth++;
			commented[line_start] = 1;
			i += 2;
		} else if (depth && text[i] == '*' && i + 1 < len && text[i + 1] == ')') {
			depth--;
			i += 2;
		} else if (text[i] == '"') {
			size_t j = i + 1;
			while (j < len && !(text[j] == '"' && !(j + 1 < len && text[j + 1] == '"')))
				j += text[j] == '"' ? 2 : 1;
			j = j < len ? j + 1 : len;
			if (!depth) {
				memcpy(code + c, text + i, j - i);
				c += j - i;
			}
			i = j;
		} else {
			if (!depth) {
				code[c++] = text[i];
				if (text[i] == '\n')
					line_start = c;
			}
			i++;
		}
	}
	code[c] = '\0';

	char *vo = malloc(c + 1), *vos = malloc(c + 1), *glob = malloc(c + 1);
	size_t nvo = 0, nvos = 0, nglob = 0;
	int proof = 0;
	for (size_t s = 0; s < c;) {
		size_t e = s;
		while (e < c && code[e] != '\n')
			e++;
		char *line = strndup(code + s, e - s);
		size_t blank = strspn(line, " \t\r");
		if (!(commented[s] && blank == e - s)) {
			int in = proof || holds(line, "Proof.");
			if (in)
				proof = !(holds(line, "Qed.") || holds(line, "Defined.") || holds(line, "Admitted.") ||
				          holds(line, "Abort."));
			char *to = in ? vo : vos;
			size_t *n = in ? &nvo : &nvos;
			memcpy(to + *n, line, e - s);
			*n += e - s;
			to[(*n)++] = '\n';
			memcpy(glob + nglob, line, e - s);
			nglob += e - s;
			glob[nglob++] = '\n';
		}
		free(line);
		s = e + 1;
	}

	char *base = strndup(src, strlen(src) - 2);
	write_file(base, ".vo", vo, nvo);
	write_file(base, ".glob", glob, nglob);
	if (interface)
		write_file(base, ".vos", vos, nvos);
	redirects(code, c);
	return 0;
}

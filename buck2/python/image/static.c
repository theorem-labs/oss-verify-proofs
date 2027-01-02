/* The image's check of its C toolchain, which the image pins because the Rocq actions' launcher builds in it if the
 * person declines the mirror, from stage 1's main pull request until the checker pull request moves it onto checker,
 * and if the launcher cannot move onto checker, from the move of shared on, for good; otherwise only ExceptionList's
 * `cc -static` uses it.  The Dockerfile builds this file by the launcher's `cc -static -O2 -Wall -Werror` and runs it:
 * it starts a child as the launcher does, under a limit, and prints the child's exit status. */
#include <stdio.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

int main(void)
{
	struct rlimit limit;
	pid_t child;
	int status;

	if (getrlimit(RLIMIT_NOFILE, &limit) != 0)
		return 1;
	child = fork();
	if (child < 0)
		return 1;
	if (child == 0)
		_exit(limit.rlim_cur > 0 ? 7 : 1);
	if (waitpid(child, &status, 0) != child || !WIFEXITED(status))
		return 1;
	printf("static %d\n", WEXITSTATUS(status));
	return 0;
}

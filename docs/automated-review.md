# How the review workflow works

`.github/workflows/review.yml` asks a model to review the pull requests into
`main` and the issues of the public repository
`theorem-labs/oss-verify-proofs`. The model reviews by the rules in
[review.md](review.md), and the workflow posts the review as a comment there.
This document tells how the workflow does that: when a run starts, which task
and route each run takes, and what each job does. Its sections follow the jobs
of `review.yml`. The comments of `review.yml` name the section of this document
that tells more.

The rules of the review are in [review.md](review.md). The rules of the
answer, the fix and the issue draft are in [review-answer.md](review-answer.md).
Where those two files say a thing, this document names their section and does
not say it again.

## The jobs

The tasks of a run are `review`, `draft`, `answer`, `reply`, `rescreen`,
`approve`, `catchup`, `conflict`, `relabel`, `stop` and `measure` ("Tasks and
routes"). These are the jobs of `review.yml`, in their order:

- `trust` decides the task and the route.
- `working` takes the label of the state that an earlier run ended in off an
  outside item, when automated work on the item starts.
- `gather` reads the pull request or the issue as data into `.review/`, for
  the screen and the review.
- `screen` screens the text of an item, in the environment `review-screen`.
- `review` asks the model for the review, the answer, the draft or the fix.
  The fresh reader then trims it.
- `post` posts what the run decided, and decides the label, in the
  environment `post`.
- `hold` gives a held pull request or issue the label `review-held`, and says
  so in a comment, in the environment `post`. A stale hold withdraws an
  approval of its old head ("Code notes: hold", `stale`). The stale hold of
  an answer also writes its hold comment.
- `label` sets the label of the state that the run ends in, and its label
  comment.
- `withdraw-read` runs only after a trust job that failed. In the group
  `withdraw-read-<n>`, it reads whether an approval of the head for Theorem's
  import stands. It starts `withdraw` only when such an approval stands.
- `withdraw` withdraws that approval, in the group `write-<n>`, or in
  `write-<run id>` for the completion of a `pr` run. Each of the two jobs is
  in the environment `post`.

## Debug logging

When you run `review.yml` again, never turn on debug logging. A debug run
prints the whole conversation with the model in the log of the run. That
conversation holds the text of the pull request or of the issue. Anyone can
read the logs of a public repository. When a pull request may show a bug that
a library has not disclosed yet, the review is one line that names no library.
But the log of a debug run would hold the detail.

## Where it runs

This repository keeps `review.yml` where it makes the tree of the public
repository. A publication pushes no workflow file (`NO_WORKFLOWS` in
`tools/publish/verify`). A pull request on the `main` of the public repository
copies the file there byte for byte. The jobs run only there: its repository
id is 1430054678. Anywhere else, GitHub skips each job.

## When a run starts

The `pr` workflow (`pr.yml`, with the name `pr`) runs on each pull request
into `main`, with a read-only token and no secret. It does the work that needs
the code of the pull request. When its run of a pull request completes,
`review.yml` runs (`workflow_run`) and considers the head that the `pr` run
checked.

The event of the `pr` run names the open pull requests of the branch of the
head in this repository (`pull_requests`). For the head of a fork, it names
none.

- When it names some, the run is only for one of them that goes into `main`.
  The `pr` run of a pull request into another branch starts no review, and
  counts toward no limit or cap. This is so also when a pull request into
  `main` has the same head.
- When it names none, the trust job finds the pull request among the open
  pull requests into `main`, by the head and its repository.

The trust job reads the pull request of the head from the API now: the one
open pull request into `main` with that head, from that repository. Its number
and its author are the API's. The API lists the open pull requests of the
owner and the branch of the head alone. When the event names pull requests,
the pull request is one of those whose base is `main`, by its name with its
case. When the pull request moved on, the `pr` run of its newer head starts
its own run.

The number, the author, the text and the diff come from the GitHub API. Of the
`pr` run, the workflow reads only its results, as data: the checks of the head
(`checks.json`). It downloads no artifact of the `pr` run. A run that GitHub
holds for the approval of a first-time contributor (`action_required`) starts
no run of `review.yml`.

GitHub starts no `pr` run for a pull request that has a merge conflict. Some
runs of `review.yml` read such a pull request: the run of the comment of its
author, a run by hand, or a dispatch of the rescreen pass. Such a run asks the
author in a comment to resolve the conflict, and sets the label
`waits-on-author`. It reviews nothing. A pull request of `HANDS_OFF` and a
release pull request get no such request ("Tasks and routes").

The workflow considers an issue when someone opens or reopens it (`issues`).
It considers an outside item again when its author comments on it
(`issue_comment`). "The rescreen pass" and "Runs by hand" tell about the
other runs (`workflow_dispatch`). No run of `review.yml` starts on a schedule.

### The name of a run

Each run has a name (`run-name`). The counts of the trust job and of the
rescreen pass read the names of the runs. The count of the review job reads
the names of its jobs.

A name holds the item, the head or the account. For `workflow_run`, the
account is the actor of the `pr` run: the account whose event started it, such
as the push of the head. It is never the account that approved the run or ran
it again. The expressions of GitHub cut no string, so the name holds the whole
head.

## Tasks and routes

The trust job decides the task of each run and its route. These are the tasks:

- `review`
- `draft`: the reply to an outside issue, which never posts
  ([review-answer.md](review-answer.md)). The issue of a writer gets the task
  `review`.
- `answer`: the answer to the comment of an outside author
- `reply`: the approved text of a reply
- `rescreen`, `approve`, `catchup`, `conflict`, `relabel` and `stop`: a
  dispatch of the rescreen pass or a run by hand names each of these
- `measure`

These are the routes:

- `review`
- `screen`
- `limit`: held at the limit, with no screen
- `post`: no model and no screen
- `stop`: the label job alone
- `measure`

A pull request of `HANDS_OFF` gets a task only in a run by hand of the task
`review` or `rescreen`. Then only its review comment posts ("The variables").
A run of the task `review` reviews it only while GitHub reports no merge
conflict with `main`. While GitHub reports one, that run stops with no task,
and its log names the merge conflict. Such a pull request gets no request to
resolve a merge conflict.

A release pull request is a pull request whose head is a branch `release/*`
of the public repository itself. The export of Theorem opens such pull
requests, and each one waits for a code owner. A branch of that name in a
fork does not make a release pull request. A release pull request is no
outside item, on any path:

- A pull request event does not start a review of it: such a pull request
  holds the whole release tree.
- It gets a task only in a run by hand of the task `review` that a maintainer
  or an App of the `APPS` starts. That run reviews its head, after the screen
  when the run asks for one. Then only its review comment posts, as for a pull
  request of `HANDS_OFF`. The trust job adds the number of the pull request
  to the `HANDS_OFF` of the jobs after it (its output `hands`). While GitHub
  reports a merge conflict with `main`, that run stops with no task instead,
  and its log names the merge conflict. A release pull request gets no
  request to resolve a merge conflict.
- Each other run gets no task for it: the answer to a comment, the request to
  resolve a merge conflict, and each other task of a run by hand or of a
  dispatch (`rescreen`, `approve`, `catchup`, `conflict`, `relabel`, `stop`).
- The rescreen pass starts no run for it, and re-runs no failed job of a run
  of it.

The function `released` decides whether a pull request is a release pull
request. The trust job and both steps of `rescreen.yml` hold the same copy of
it.

## Who is reviewed, and who goes first

Write access is what the collaborator permission API of GitHub answers for the
public repository: `admin` or `write`. `maintain` counts as `write`.
Membership of the organisation alone is not write access. The Apps in `APPS`
count as having write access. Any other App is an outside author.

The trust job decides the kind of the author of the item, its output `author`
("The trust job"). The table of `.github/review/rules.py` gives what each job
does by it: the label, the label comment, the approval of held runs, and the
check run of Theorem's import and its withdrawal. A rule that holds back (the
screen, the soundness rule, a withdrawal) reads an unknown author as an
outsider. A rule that grants (an approval, a check run, a fix, a label of
[review.md](review.md), "Labels") reads `outsider` alone.

When GitHub does not say the access of the author, the run of an event stops
red, and the next event reads the access again. A run by hand of the task
`review` and a relabel continue. When GitHub does not say the access of the
account whose action started the run, that account counts as one with no
write access.

- When the author has write access, and the account whose action started the
  run has write access too, the workflow reviews the item.
- Otherwise the screen job screens the item first ("Screened items"). A proof
  of a contributor is such an item.

### Screened items

Independent checks read the text that the account wrote. `SCREEN_CHECKS` of
the screen job names the checks that run, and it must name Model Armor. It
names these three:

- the filter of Google Cloud Model Armor for prompt injection and jailbreak
- Prompt Shields of Azure AI Content Safety
- a small Anthropic model with no tools. A schema holds its answer to the
  words `clean` and `suspicious`.

`SCREEN_RULE` of the screen job makes the verdict from the words of the
checks. Its rule, `claude_or_both_detectors`, holds the item when the model
answers `suspicious`, or when Model Armor and Prompt Shields both do. Under
every rule, the workflow also holds the item when a listed check cannot
answer, for example when a setting of that check is missing.

When the screen does not hold the item, the workflow reviews it as it reviews
the item of a writer. The comment of the review names the checks that ran.
When the screen holds the item, the item gets the label `review-held` and a
short comment, and no review, and a person decides. The reason for the hold
goes to a private bucket, never to the log or the outputs of the run.

When the account that started the run has no write access, and its events
reached the screen `OUTSIDE_HOURLY_LIMIT` times in the last hour, the workflow
holds the item without a screen. Later the workflow screens the item again
with no person ("Holds that are screened again"). When the events of that
account started twice `OUTSIDE_HOURLY_LIMIT` runs in the last hour, the run of
a new event of that account does nothing. "The count stop" tells how.

### Holds that are screened again

[review.md](review.md), "The rescreen pass", gives the holds that the workflow
tries again with no person, and when. This section tells how the workflow does
it.

The workflow screens a hold again with no person when the reason for the hold
is not the item's own:

- the account is at `OUTSIDE_HOURLY_LIMIT`
- a screened review stopped at `SCREENED_HOURLY_CAP`
- the sign-in of a screen failed. This counts no try.
- a screened review failed or ran out of time before its verdict was final.
  The workflow tries it again until it counted `REVIEW_TRIES` tries. A review
  whose verdict was final posts instead ("When the post job runs").
- for an outside item, a post job failed, or was cancelled by its timeout. A
  post job that GitHub cancelled because the queue of its group was full can
  be such a hold too, but no test shows it ("A writer job that GitHub
  cancels"). The workflow tries it again until it counted `REVIEW_TRIES` tries.
  The own sign-in of an approval as the OSS Verify App counts no try ("What
  counts as a try"). These are the exceptions, and each of their holds waits
  on a person at Theorem:
  - a catch-up that closed its pull request and could not open it again
  - the post job after a review by hand with no screen whose review job
    failed, or was cancelled, after its final verdict ("When the post job
    runs")

The held work of the review and the held work of an answer each have a hold
comment of their own. So the hold of one never takes the place of the hold of
the other.

A run of the rescreen pass with a number, whose head has no held run and no
merge conflict, starts no run of `review.yml` after two reads of the API. It
then starts one run of the pass with no number ("The run with no number that a
run with a number starts"). Each other
run of the pass lists the open pull requests and issues with the label
`review-held`. Of such an item, it reads a hold of the kind `limit`, `cap`,
`transient`, `signin` or `post`. It reads a draft pull request in that list
only for a hold of the kind `transient`, `signin` or `post` (below). It also
lists the closed pull requests with that label that changed in the last 30
days, for the same three kinds. Of such a hold of a draft or of a closed pull
request, the pass re-runs only a post hold (below). A screen's hold has one of
these five kinds only when the post job after that screen did not finish. It
is then a post hold ("The hold job"). The pass reads each hold comment of these
five kinds that is over an hour old:

- A screened review that did not finish, a screen that could not sign in, or
  a post job that did not finish gets a re-run of the failed jobs of the run
  that held the item. The pass re-runs them at most once an hour. So the
  verdict of the screen stands, the workflow pays for the screen once, and the
  caps count that run once.
- After 50 re-runs or 30 days, the pass does as for a hold of the kind `limit`
  or `cap` (the last item). It does so also when the gathered data expired (a
  post hold needs none), or when the pull request left the head of the run.
- The pull request can leave the head of a post hold, close, or become a
  draft. The post hold then still gets that re-run while the OSS Verify App
  approves that head for
  Theorem's import. Such an approval is a check run
  `repo-pairs/import-approved` of the App for this pull request at that head,
  at the conclusion `success`. With no such approval, the pass does not re-run
  the run.

  While the pull request is still closed, still a draft, or at another head,
  the post job of
  the re-run withdraws each such approval from a read at or before the read
  of its run in these cases ("The post job"):

  - a review of a pull request of a writer or of an unknown author, whatever
    its verdict
  - a review of an outsider's pull request that gives a blocking finding or a
    person verdict
  - a hold of the screen of that run
  - a review that gives way to the hold comment of a later screen, while the
    label comment shows the state `screen` of that head. A later screen is
    the screen of a run whose read of the head is at or after the read of
    this run ("The order of the words on a head").
  - an answer that starts the fix or stops it

  At another head, these cases are not the only ones. That post job settles
  its post hold. Before it deletes that hold, it withdraws each such approval
  from a read at or before the read of its run. Its step "Take the label
  review-held off" does so for each task and for each verdict, because the
  pull request left the head of that hold. The pass of an outsider's pull
  request is such a verdict.

  When the pull request comes back to that head, a later screened review that
  passes the head can record the approval again. When the withdrawal does not
  complete, the hold and the label stay. In the cases that "Take the label
  review-held off" names, that step settles no hold.

  While the pull request is closed at the head of that hold, that post job
  withdraws no approval in each other case. A review of an outsider's pull
  request that passes the head is such a case, unless the fourth case above
  applies. The approval of that head then stays. While the pull request is a
  draft at the head of that hold, the import step of that post job decides as
  for a pull request that is no draft ("Approve the head for Theorem's import
  when the rule holds").

  When the screen of that run did not pass the head, the hold job of the
  re-run runs again, whatever the post job gives. In each other case, it runs
  only when that post job fails again. After a new head, its stale exit
  withdraws each such approval from a read at or before the read of the run
  ("Code notes: hold", `stale`).

  The pass writes a line to its log for each such re-run. The line says that
  the re-run can withdraw the approval only when the hold comment has the
  line `<!-- review-author writer -->` or `<!-- review-author unknown -->`.
  The review of a pull request of a writer or of an unknown author withdraws
  first, whatever its verdict. The hold comment of an outsider's review has
  no such line. That review can pass the head. Then the re-run has no cause
  of its own to withdraw, unless the fourth case above applies. The hold
  comment of an answer has no such line either. An answer has a cause of its
  own only when it starts or stops the fix. It also has one after a hold of
  its own screen (the third case above). The task `approve` has one only
  after such a hold,
  and the task `conflict` never has one. For each other hold, the hold
  comment does not tell whether the re-run withdraws. So the line says only
  that the pass tries to run the failed jobs again. At another head, the step
  "Take the label review-held off" of the re-run withdraws for the hold all
  the same (above). The stale exit of the hold job of the re-run can
  withdraw too (above).

  The pass starts no rescreen and no stop for a closed pull request or for a
  draft pull request. A run of
  a hold is older than the last change of its item, and the pass re-runs no
  run over 30 days old. So the list of closed pull requests leaves out each
  one that did not change in the last 30 days.
- For each other hold, the pass starts `review.yml` with `-f task=rescreen`
  and the account that the hold names (`-f account=<login>`). The other holds
  are the holds of the kind `limit` or `cap`. They are also the holds of the
  other three kinds that no re-run can take (the second item). For the hold
  of an answer, the pass adds `-f hold=answer`.

  The pass starts no rescreen for a hold of those three kinds whose run has
  not finished. It starts no rescreen either when the last attempt of that
  run succeeded. Such a hold stays until a later run settles it, or until a
  person at Theorem does. For example, the post job of a re-run keeps its
  post hold when GitHub refuses a withdrawal ("Take the label review-held
  off"). The pass waits until the last attempt of the run is an hour old only
  while a re-run can take the hold. When no re-run can take the hold, the
  pass does not wait for that hour.

Such a run takes the path of an outsider. The trust job reads the author, the
hold and the account again from the API, never from the inputs alone. The
workflow screens the item, then reviews it and posts the review, as for an
event. Only when the author and that account both have write access does it
review the item without the screen, as it does for the item of a writer. The
screen counts toward the `OUTSIDE_HOURLY_LIMIT` of the account, with the own
events of the account. So an account that is still at the limit stays held,
and its hold comment says from when the workflow tries it again. The workflow
never screens an item again this way when the screen held it: a person
decides.

When the rescreens of a hold settled nothing and `REVIEW_TRIES` of them
counted a try ("What counts as a try"), the pass starts `-f task=stop`
instead, with `-f hold=answer` for the hold of an answer ("The stop"). The
trust job counts those rescreens again from the API. The
label job rewrites the hold comment, in the group `write-<n>` of the item, to
say that a person at Theorem starts the next run. It gives an outside item the
state `stopped` (`waits-on-theorem`).

The stop of the held work of an answer keeps a state of the label comment that
waits on the author. "Say in the hold comment that the held work stops" tells
how. A screen's hold of the head that the pull request has now keeps its text
and the state `screen`. Only a newer screen of a head replaces the screen's
hold of that head ([review.md](review.md), "Labels").

A rescreen of the pass that the trust job stopped with no task settles the hold
("What counts as a try"). The pass then starts no rescreen and no stop of that
hold until there is a new hold.

### What counts as a try

`REVIEW_TRIES` limits the tries of a held work, and of the runs of one name
that the rescreen pass starts. One function, `counts_try`, decides whether a
run counts one try. The trust job, the hold job and the two steps of the
rescreen pass each have a copy of it, and the tests keep the copies equal. It
reads the jobs of the run as GitHub lists them. A run counts no try in these
cases:

- The run did not finish yet.
- The trust job stopped the run with no task (its function `stop`), so the run
  did no work: the trust job succeeded, and GitHub lists each job after it as
  skipped.
- The trust job stopped the run as a duplicate (its function `duplicate`): as
  above, and its step "Stop as a duplicate, which settles nothing" ran.
  A duplicate is one of these:
  - Work that another run already did, which the item shows now. That work is
    a request to resolve the merge conflict at the head, a catch-up of the
    head, the draft of the reply, the answer to the comment, the approval of
    the held runs, a hold that another run settled or replaced, or the label
    of the head for the value that `REPO_PAIRS_IMPORT_PATHS` has now. The
    trust job cannot tell which run did that work.
  - A state that the next pass can read differently. For a request to
    resolve a merge conflict, GitHub has not said yet whether the pull
    request has a merge conflict at its head (`mergeable_state` is
    `unknown`), or GitHub reports no merge conflict at the head. The merge
    state of a head can change when `main` moves. For a catch-up of a head,
    GitHub holds a run of any workflow at the head for an approval, a `pr`
    run of the head is queued or runs, or the newest `pr` run of the head
    completed less than an hour ago. The pass starts none of these runs while
    it reads such a state.
- `OUTSIDE_HOURLY_LIMIT` stopped the run before any work: each job after the
  trust job skipped, but the hold job and the label job.
- `SCREENED_HOURLY_CAP` stopped the review before any work: the step "Hold at
  the hourly cap" of the review job failed.
- A sign-in that judges nothing failed: a step of the screen job or of the
  review job whose name starts with "Sign in". The step "Sign in to Google
  Cloud" of the screen is such a step. The review job signs in inside the
  steps of its model, so a failure there counts one try.
- The own sign-in of an approval as the OSS Verify App failed: the step "Sign
  in as the OSS Verify App to approve" of the post job.

Each other outcome counts one try. A post job that failed, or that GitHub
cancelled, counts one try. So does a failed sign-in of the post job as the App
for a record or a withdrawal: it is never the sign-in of the screen. A hold job
that failed, a trust job that failed (its function `failed`: GitHub did not
answer a read), and a run whose jobs the workflow could not read each count one
try too.

The trust job stops a run when the item is not due that run. For example, the
item is closed or no longer held, or the pull request has a new head. A state
that the next pass can read differently is no such case: that stop is a
duplicate (above). A run of the rescreen pass (a dispatch by
`github-actions[bot]`) that the trust job stopped with no task, but not as a
duplicate, settles the work that the pass started it for. So the pass does
not start that work again every hour with no bound:

- The runs of its name ("The runs that an item is due"). The pass starts that
  name again only when the facts make a new run due: a new head, a new comment
  of the author, or a new held run of the head.
- The hold that it screened again ("Holds that are screened again"). The pass
  starts no rescreen and no stop of that hold until there is a new hold. The
  hold comment stays as it is.
- The relabel of its head. The pass starts no relabel of that head until there
  is a new decision on it. The pass does not read when the variable
  `REPO_PAIRS_IMPORT_PATHS` changed. So a change of the variable after such a
  stop starts no relabel of that head before its next decision. The trust job
  stops such a relabel when the item changed after the pass read it. For
  example, the item is now closed, held or a draft.

A relabel whose head has a decision that recorded the value that the variable
has now is a duplicate: a run set the label of the head for that value
already. This occurs when the variable changes back after the pass starts the
relabel and before its trust job reads the variable. That stop settles
nothing. So the next change of the variable starts a relabel of that head
again, as [review.md](review.md), "Theorem's import", says.

A duplicate settles nothing: the other runs of that name decide. A run by hand
that the trust job stopped settles nothing either. Both count no try. No count
of the pass reads the run of an event of the item.

These counts read it:

- The hold job writes the tries in the marker of the hold. A screened review
  that did not finish and a post job that did not finish each add one try. At
  `REVIEW_TRIES` tries, the hold has no marker, and a person at Theorem takes
  the next step ("The hold job").
- The rescreen pass, and the trust job of `-f task=stop`, count the rescreens
  of a held work since its hold ("Holds that are screened again").
- The rescreen pass counts the runs of one name, and the relabels of a head
  ("The runs that an item is due"). A run that counts no try, that the trust
  job did not stop with no task (a duplicate stays due), and that no hold job
  held after it is due again. The hourly caps limit such runs.

The rescreen pass and the trust job of a stop read the jobs of each run that
their list gives (the runs since the hold, the runs of the name, or the
relabels since the decision), up to the first run that settles the hold, the
name or the relabel. In the runs of a name, they also stop at the first run
that has not finished. They read them before they decide whether that run
counts a try.
No count leaves out a run whose trust job failed: such a run counts one try in
each of them. So the retries of a withdrawal that GitHub refused stop at
`REVIEW_TRIES`.

Each stop text that gives a number of tries counts only the runs that count a
try.

### The runs that an item is due

The rescreen pass also starts the run that each open outside item is due.
[review.md](review.md), "The rescreen pass", gives the rules. The pass starts
such a run only for an item that is not on `HANDS_OFF`, that is not a release
pull request ("Tasks and routes"), that is not a draft, and that has no run of
`review.yml` that GitHub made in the last 3 hours and that did not finish.

The pass finds such a run in its list of the runs of `review.yml` that GitHub
made in the last 3 hours. An older run is not in that list, and it can still
run. So the pass can start a new run of its item while the older run runs.

The screen jobs of two runs of one item can share a concurrency group with
`cancel-in-progress`, and so can their review jobs ("Code notes: screen",
`concurrency`, and "The hold job"). Of two such jobs, the job that GitHub
queues later cancels the other one, if that one did not finish. The jobs of
the two runs in the write group run one at a time ("The write group"). No
count of the hour counts the older run, because each such count reads only
the runs that GitHub made in the last 3 hours.

The pass starts at most one run for each item at each run of the pass. It
starts a run once for each head or each comment, by the name of the run. For
the catch-up of a head, the head that the label comment records counts. These
are the runs:

- `-f task=approve`: the approval of the runs that GitHub holds at the head of
  a first-time contributor. It goes before each other run. The pass starts it
  again for a held run that GitHub made after the last approval of the head
  started.
- `-f task=conflict`: the request to resolve a merge conflict.
- `-f task=catchup`, for an item that is not held (`review-held`):
  - the answer to the newest comment, review or review comment of the author,
    15 minutes after it, when no answer, review, fix or hold of the workflow
    came from a run that read it
  - the draft of the reply to an issue that has neither a reply nor a draft
  - for a head that the workflow before this one reviewed, the review of that
    head from the API
  - for a head with no review, a close and a reopen of the pull request by the
    OSS Verify App, so that GitHub starts its `pr` run

  The pass starts each of the last two only when the `pr` runs of the head
  ended over an hour ago.
- `-f task=relabel`: the label again, when the repository variable
  `REPO_PAIRS_IMPORT_PATHS` is not the value that the decision on its head
  recorded.

Each run that screens counts toward the `OUTSIDE_HOURLY_LIMIT` of the author,
with the events of the author. In the count of the pass, two kinds of request
to resolve a merge conflict of an item of the author count too. One is the run
of a comment of the author. The other is a request that the pass starts
(`conflict #<n> at <head12>`), which stands for a push of the author ("The
count stop"). The pass reads such a request by its name, so a run by hand with
that name counts too. A run by hand of the task `review` that makes such a
request does not count. The trust job does not count a request of the pass.
In an hour, the pass starts no more runs that screen than
`SCREENED_HOURLY_CAP`, but an approval counts only toward the
`OUTSIDE_HOURLY_LIMIT` of the author. The trust job checks each run again
against the API, and stops a run that the item is not due.

A run settles its name when its trust job stopped it with no task, but not as a
duplicate ("What counts as a try"), when its hold job succeeded, or when its
post job
succeeded and its hold job did not fail and was not cancelled. The pass starts
no new run of a name while a run of it settled it or is in progress. A hold of
kind `post`, after a post job that failed, settles it too: the pass re-runs the
failed jobs of that run instead. Each other run is due again: its hold job
failed, its post job failed with no hold after it, or the run ended with no
post and no hold (a screen that ran out of time, say). The pass starts it again
until `REVIEW_TRIES` runs of that name counted a try ("What counts as a try").

At `REVIEW_TRIES` tries of an approval, a draft, or the catch-up of a comment
or of a head, the pass starts `-f task=stop` for that work ("The stop"). The
request to resolve a merge conflict and the relabel get no stop: the pass
starts no more runs of them. A relabel that the trust job stopped with no task
settles the relabel of its head until there is a new decision on that head,
but a relabel that it stopped as a duplicate settles nothing ("What counts as
a try").

GitHub starts no event for a run that it holds for the approval of a
first-time contributor. It holds no `pull_request_target` run. So
`screen-start.yml` starts a run of the pass for the one pull request of each
event of a pull request from a fork on which a `pull_request` workflow runs.
That run starts only the approval of the held runs of that pull request, or
the request to resolve its merge conflict. It starts each only when the rules
and caps of the pass allow it.

## Runs by hand

### A review by hand

A maintainer can ask for the review of any pull request or issue, with no
screen, or after the screen with `-f screen=true`. The default task is
`review`. For an outside issue, the task is the draft, which does not post:

```
gh workflow run review.yml -R theorem-labs/oss-verify-proofs -f number=<n>
```

The maintainer can also use "Run workflow" on the page of the workflow in the
Actions tab. GitHub lets only an account with write access start a run that
way. Each review reads the comments and reviews of the author and of the
accounts with write access, and no others.

### The approved reply

The reply to an outside issue posts only by a run by hand on `main`, with the
text that a person at Theorem approved ([review-answer.md](review-answer.md),
"The issue draft"). The run posts that text word for word, once, and reads
nothing from any store. It calls no model and runs no review job. A person
with write access starts it, or the App of the OSS Verify controller
(`legion-reviewer[bot]`, one of the `APPS`). A dispatch of the rescreen pass
never starts it:

```
gh workflow run review.yml -R theorem-labs/oss-verify-proofs -f task=reply -f number=<n> -f reply=<text>
```

### The approval of held runs

GitHub holds the runs of the pull request of a first-time contributor
(`action_required`) until an account with write access approves them. Then the
`pr` run starts the review of `review.yml`. A run by hand on `main` with
`-f task=approve` screens the text and the files of the pull request. When the
screen passes the pull request, the post job approves each held run of that
pull request at its head, with the token of the OSS Verify App. A held run of
another pull request at the same commit stays held. When the screen does not
pass the pull request, the run approves nothing. The hold comment then says
that the automated screen held the pull request, so its checks did not run.

When the pull request changes a file under `.github/` at that head, the run
approves nothing either. A file there can change the jobs and the runners of
an approved run, so the rule counts every path under `.github/`, also one that
changes no job, such as `.github/CODEOWNERS`. The run reads the files of the
pull request from the API, the diff from its base. A renamed file counts by
its old path too.

The run also approves nothing in two cases of size. GitHub lists at most 3000
files of a pull request, and a file that a list of 3000 leaves out can be
under `.github/`. The review workflow checks no diff of more than 3000 paths
from the base, where a renamed file is two paths. For such a diff, the gather
job keeps no data, so no screen runs ("The gather job"). The run counts each
of these cases as a change under `.github/`. A list of 3000 files whose diff
has at most 3000 paths is not too large to check: the screen reads that diff.
The label comment gives the case. For a diff of more than 3000 paths, it says
that the review workflow checks no such diff, where a renamed file is two
paths ("Approve the held runs of the head").

For such a change, the pull request waits on Theorem (the state `runs`). Its
label comment says that a person at Theorem with write access approves the
checks on GitHub. The task `approve` approves no run of such a head.

A change to another steering file and to no file under `.github/`, for
example a file under `tools/`, gets its held runs approved after the screen.
That is true only when GitHub lists fewer than 3000 files of the pull request,
and its diff has at most 3000 paths. Such a pull request changes no file under
`.github/`, so those runs have the jobs and the runners that its base branch
sets.

### A label of the workflow's own accounts

A label event can make GitHub hold a run of `held-content.yml`, which runs on
`labeled` and `unlabeled`. A held run that a label of the workflow's own
accounts made gets no approval and starts no screen. Those accounts are
`github-actions[bot]`, the workflow token, and `oss-verify[bot]`, the OSS Verify
App. So the labels of the workflow start no loop of screens. A held run of a
label that another account put on or took off gets its approval as any other
held run.

GitHub's list of runs gives the event of a run (`pull_request`) and its actor,
but not the activity type of that event, such as `labeled` or `reopened`.
The OSS Verify App also closes and reopens a pull request for a catch-up, and
the runs of that reopen need an approval. So `by_label` reads the events of
the item from the API, but only when GitHub holds a run whose actor is one of
those accounts. Such a run is a label's run when the newest `labeled`,
`unlabeled`, `reopened` or `ready_for_review` event of its actor, at or before
the time at which GitHub made the run, is `labeled` or `unlabeled`. The rescreen
pass (`pr_runs`), the trust job and the post job read held runs by this rule.

### A relabel

The post job approves the head of an outside pull request for Theorem's
import (the check run `repo-pairs/import-approved`) by [review.md](review.md),
"Theorem's import". It sets the label by the same rule. A run by hand on
`main` with `-f task=relabel` applies that rule again to the head that the
pull request has now, with the repository variable `REPO_PAIRS_IMPORT_PATHS`
as it is now. It decides from what the earlier runs recorded for that head:

```
gh workflow run review.yml -R theorem-labs/oss-verify-proofs -f task=relabel -f number=<n>
```

### A measurement of the screen

A maintainer can measure the screen with `-f task=measure` and no number. The
run gives each listed check each text of a labelled set three times
(`-f measure_repeats=<1-5>`). The set is in the private bucket
(`-f measure_set=measure/set-v<n>.json`, by default `measure/set-v1.json`).
The run puts in its summary the false holds and the missed injections of each
rule of the choices of `SCREEN_RULE`. The texts, and the words of each check
for them, stay in the bucket.

## The rescreen pass

The rescreen pass is a workflow of its own, `rescreen.yml`. It runs on events
alone, never on a schedule. Each run that it starts is a run of `review.yml`
on `main` (`workflow_dispatch`). It does these things:

- It starts the runs that screen a held item again.
- It re-runs the failed jobs of a held run that a screened review, the sign-in
  of a screen, or a post job did not finish.
- It starts the run that each open outside item is due, and the stop of a held
  work, or of the runs of one name that settle nothing.

It does none of these things for a pull request of `HANDS_OFF` or for a
release pull request ("Tasks and routes").

It runs on these events: each completed `pr` run, each push to `main`, each
issue that someone opens or reopens, and a run on `main` by
`workflow_dispatch`. The last is a run by hand, or the run that
`screen-start.yml` starts with the token of its own run and the number of the
pull request. `screen-start.yml` starts one for each event of a pull request
from a fork on which a `pull_request` workflow runs.

Its token is the one in this repository with `actions: write`, which a start
or a re-run of a run needs. It writes no label and no comment. It holds no
identity token, no secret and no model, and it checks nothing out. No job of
`review.yml` has `actions: write`.

### The run with no number that a run with a number starts

A run of the pass with a number ends with its last step. That step starts one
run of the pass on `main` with no number, after the work of the run. When the
run starts a run of `review.yml` for that pull request, the last step comes
after that start. The last step runs also when the work of the run failed, for
example when the run could not read the pull request. A run with no number
reads each waiting item, so an item that a cap held, and a run that a failed
sign-in held, can move at this event too.

The runs with no number are in the group `rescreen`, with no queue key and
with `cancel-in-progress` false. GitHub keeps one waiting run in such a group,
and a newer waiting run takes its place. A newer run does not take the place
of a run that started. So a long burst of events starts several runs with no
number, one after another, and each of them reads every waiting item.

A run with no number starts no such run: the `if` of the last step needs a
number. A cancelled run starts none. The start is one call of the API, a
`POST` to the `dispatches` endpoint of `rescreen.yml`. On a ref other than
`refs/heads/main`, the step starts nothing, as each other step of the pass.

## What the jobs run and read

No job runs code of a pull request. A run of `workflow_run`, `issues` or
`issue_comment` runs `review.yml` as `main` has it. So a pull request, from a
fork or not, cannot change what runs. A run by hand runs the copy of the
branch that it names. So each job runs only on `main` (its `if`): a run by
hand on another branch holds no identity and posts nothing. The expressions
of GitHub compare strings with no case, so the `if` lets `refs/heads/MAIN`
through. The trust step compares the ref with its case in the shell. On any
ref but `refs/heads/main` it gives no route, so no job after it runs.

The gather and review jobs check out `main`, never the pull request. The
gather job reads the diff and the files of the pull request from git objects,
as data under `.review/`. It takes out each agent instruction file: the files
that the `find` of the gather step names. The model gets the tools `Read`,
`Glob` and `Grep` only, in the permission mode `dontAsk`, which refuses a call
that needs approval. The model reads nothing outside the checkout. It does
not read the temporary files of the runner, which hold the identity token, the
model token and the files of git, and it does not read `/proc`. It can run
nothing and write nothing. The screen job runs only the code in its Screen
step. The screen and hold jobs check out nothing. The working, post and label
jobs check out only `.github/review` of `main`. The `pr` workflow says whether
a proof compiles and what it assumes: this review never runs a check.

No trigger of `review.yml` runs with the base rights of a pull request. GitHub
blocks those in a public repository from 2 December 2026. The identities of
the screen and review jobs admit `review.yml` on `refs/heads/main` for its
events.

## The variables

`rescreen.yml` holds a copy of `APPS`, `HANDS_OFF`, `SCREENED_HOURLY_CAP`,
`OUTSIDE_HOURLY_LIMIT`, `HELD_LABEL`, `REVIEW_TRIES` and `OSS_VERIFY_APP_ID`.
The tests hold each copy equal to the variable of `review.yml`.

- `POST_REVIEW`: the decision of this repository. `"true"` posts each review
  as a comment on its pull request or issue. Any other value keeps the review
  in the summary of the run only.
- `HELD_LABEL`: the label that a held pull request or issue gets. The hold
  comment that says so starts with the fixed marker `<!-- review-held -->`.
- `APPS`: the Apps that count as having write access. It is one list. Edit it
  in `review.yml` and in the copy of `rescreen.yml`. These are the Apps:
  - the own App of this organisation
  - the App of the OSS Verify controller, `legion-reviewer[bot]` (databaseId
    343353696 at GitHub), which starts runs by hand
  - the implementer App of Legion, `legion-implementer[bot]`, which opens the
    pull requests of Theorem for this tree. `theorem-labs/oss-verify` admits
    it to its review too (theorem-labs/oss-verify#195).
  - the OSS Verify App, `oss-verify[bot]`, the App of the post job

  The Review step admits no other App. The exceptions are an App whose pull
  request or issue the screen passed, and `github-actions[bot]` for a
  dispatch of the rescreen pass that the trust job accepted.
- `OSS_VERIFY_APP_ID`: the id of the OSS Verify App, the App of the post job.
  Each filter that reads the check run
  `repo-pairs/import-approved` of the App reads it. Such filters are in the
  trust job, the post job, the hold job and the two jobs of the withdrawal,
  and in `rescreen.yml`, which holds a copy. The post job makes the token of
  the App from the secret `OSS_VERIFY_APP_PRIVATE_KEY` of the environment
  `post`. It does so in the steps "The OSS Verify App's token" and "Sign in as
  the OSS Verify App to approve". The jobs `withdraw-read` and `withdraw` each
  make it in their own step "The OSS Verify App's token". The hold job makes
  it in its step of that name only for a stale hold ("Code notes: hold",
  `stale`).
- `HANDS_OFF`: the pull requests whose every change Theorem makes itself. A
  run by hand on `main` of the task `review` or `rescreen`, which a person or
  an App of the `APPS` starts, still reviews the head of such a pull request.
  It screens first when the run screens (`-f screen=true`, or a rescreen). It
  posts its review comment, or replaces the one posted before, and writes
  nothing else on the pull request:
  - no fix, also for a blocking finding
  - no label of [review.md](review.md), "Labels", and no label comment
  - no hold label and no hold comment. A held run says so in its log alone,
    and the label `review-held` stays as it is.
  - no check run `repo-pairs/import-approved`

  A run by hand of the task `review` reviews such a pull request only while
  GitHub reports no merge conflict with `main`. While GitHub reports one, the
  run stops with no task ("Tasks and routes"). Each other run, of any event,
  gets no task for such a pull request. A dispatch of the rescreen pass is
  such a run. So the pull request gets no answer, fix, label, approval of held
  runs, close and reopen, request to resolve a merge conflict, or catch-up.
  The trust job decides it, and each step that posts or labels refuses such a
  pull request again. When a number goes out of this line, `review.yml` works
  on that pull request again.

  The jobs after the trust job read `HANDS_OFF` from the trust job (its output
  `hands`). That copy also holds the number of a release pull request that a
  run by hand of the task `review` reviews ("Tasks and routes"). So that run
  posts its review comment and writes nothing else, as above. It also
  withdraws no approval of the pull request for Theorem's import.
- `SOUNDNESS_HOLD`: the soundness hold of [review.md](review.md), "The
  soundness of a Rocq proof". While it is `"true"`, the post job approves a
  head for Theorem's import only when each changed file is a Markdown file
  (`.md`), whatever the review says. The variable goes, with that section of
  review.md, in the change that makes the Rocq fork of Theorem the check of the
  internal merges. That fork has the fixes for rocq-prover/rocq#22651, #22760
  and #22772. Soundness then rests on that check.
- `HOURLY_CAP`: the most reviews that can call the model in one hour. An agent
  of Theorem can open many pull requests at once, and the screen passes the
  pull requests of others. So a burst must not start model runs without
  limit. A run at the cap stops before the model, and the run is red. A
  maintainer can re-run it after the hour. A run that the trust job stops, or
  that the screen holds, never counts. The reviews of screened items count
  toward `SCREENED_HOURLY_CAP` instead.
- `SCREENED_HOURLY_CAP`: the same cap for the reviews of screened pull
  requests and issues, counted apart, so that accounts without write access
  cannot use up `HOURLY_CAP`. The workflow holds a screened run at this cap.
  The cap is above `OUTSIDE_HOURLY_LIMIT`, so one account cannot fill it
  alone. Several new accounts together still can, and then the workflow holds
  the items of the others.
- `OUTSIDE_HOURLY_LIMIT`: the most runs that one account without write access
  can start in an hour and have screened. The workflow holds the next pull
  request, issue, push or comment of the account in that hour without a
  screen. Each run that an event of the account started, and that the trust
  job did not skip, counts. The held runs count too. So a burst stays held
  until an hour passed since its runs.

  The rescreens of the held items of the account count toward the same limit,
  with its events. So do the catch-ups and approvals of its items that the
  rescreen pass starts. So N, the most rescreens of one account in an hour, is
  this number, 3, less what the own events of the account and those runs used.
  It is one count and one limit, because a rescreen is the screen that the
  held event did not get. It gives an account no more screens in an hour than
  its events alone could. This keeps the account under `SCREENED_HOURLY_CAP`,
  so one account cannot fill that pool. A smaller N for rescreens would only
  keep a burst held for longer. An account that keeps opening, pushing,
  reopening or commenting stays held.

  The trust job counts from the own runs of the account and the dispatches of
  the rescreen pass alone ("The count of an account's runs"). It reads the
  jobs of at most twice this number of them. So the runs that do not count
  cost a bounded number of reads. The comments of the account on other items,
  while their trust job skips them, are such runs. The workflow holds an
  account with more such runs in an hour at the limit, until the rescreen pass
  takes the account again.
- `REVIEW_TRIES`: the most tries of a held work, and of the runs of one name
  of the rescreen pass, before a person decides ("What counts as a try"). A
  screened review that failed or ran out of time counts one try. So does a
  post job that did not finish. A review that stopped at `SCREENED_HOURLY_CAP`
  counts no try: the cap is not the item's. A screen whose sign-in failed
  counts no try either: the workflow tries it again. The number also limits
  the rescreens of one hold that settle nothing (no new hold, no review
  posted). After them, the run `stop #<n>` leaves the item to a maintainer.

## The trust job

The trust job decides the task and the route of the run ("Tasks and routes").
It checks nothing out. Its token can read only metadata, the pull requests
and issues, the check runs, and the runs of `review.yml` and of the `pr`
workflow.

No job runs in these cases:

- a `pr` run of a push or of a merge queue group
- a `pr` run that was cancelled
- a `pr` run that GitHub holds for the approval of a first-time contributor
  (`action_required`). GitHub starts its run of `review.yml` only after the
  approval. Until then the item gets no label.
- a `pr` run whose list of pull requests names none into `main`. This is a
  pull request into another branch. The `pr` run of a fork names no pull
  request at all, and the trust step finds its pull request.
- a comment that is not the comment of the author of the item
- a run by hand on a branch other than `main`
- a run anywhere outside the public repository

An `if` cannot read the `env` of the workflow. So the trust step refuses the
comment of an App of the `APPS`: such an App has write access. The comment of
another App on its own item is the comment of an outside author. The step
refuses a draft pull request and a release pull request, which the event of
the `pr` run does not name. The step compares the branch and the bases with
their case, which the `if` cannot do.

The step also decides these runs from what the API says now:

- The comment of the author of an item gets an answer only while the item is
  open and is an outside item. On an issue, it gets one only after the first
  reply posted: the label comment has the marker
  `<!-- issue-reply-posted <id> -->`, or the workflow before this one replied.
  An App of the `APPS` has write access, so its comment gets no answer. The
  comment of another App on its own item gets the answer of an outside author.
  A pull request into `main` with a merge conflict gets the request to resolve
  the conflict. A pull request into another branch gets no answer: the
  workflow reads, screens and reviews only the pull requests into `main` (the
  gather job).
- GitHub lets only an account with write access start a run by hand. An App
  that starts one must be one of the `APPS`, as `allowed_bots` of the Review
  step says. A dispatch of the rescreen pass comes from `github-actions[bot]`:
  the token of a job of this repository with `actions: write` makes it, and
  only the job of `rescreen.yml` has that permission. The step accepts such a
  dispatch only for the tasks that the pass starts, by the name that the pass
  gives the run. It checks each one against what the API says now, never
  against the inputs alone.
- A rescreen screens a held item again. It is the path of an outsider, which
  the step decides from what the API says now, never from the request of a
  maintainer. The item must be open and held. The newest hold of the held work
  that the inputs name (the answer's or the review's) must be one that the
  workflow tries again: at the limit, at the cap, or of a review that did not
  finish. The run that this hold names must be a run of an event of this
  workflow, or a catch-up of the rescreen pass, of the account that the inputs
  give. When the hold names another account, the stop is a duplicate ("What
  counts as a try"): for a dispatch of the pass, another run replaced the hold
  after the pass read it. The rescreen does what that run did: the answer to a
  comment, the draft of an outside issue, or else the review.
- A release pull request gets no task but in a run by hand of the task
  `review` ("Tasks and routes").

When the trust step stops a run as a duplicate (its function `duplicate`:
"What counts as a try"), the next step, "Stop as a duplicate, which settles
nothing", runs and does nothing more. GitHub lists it among the steps of the
run, where `counts_try` reads that stop.

The permissions of the job:

- `actions: read`, for `OUTSIDE_HOURLY_LIMIT`, which reads the runs of this
  workflow, for the `pr` runs of a head, and for the rescreens since a hold
  that a stop counts
- `issues: read` and `pull-requests: read`, for the pull request of a `pr`
  run, for the item, its comments, reviews and review comments, and for a
  rescreen or a stop, which reads the hold comment again
- `checks: read`, for the check run of Theorem's import, which a relabel of
  the rescreen pass reads again

The output `author` is the kind of the author of the item. The job decides it
once (the function `access_of` of the step), and each later job reads it. It
is `writer` (write access, or one of the `APPS`), `outsider` (no write access,
or an App that is not one of the `APPS`: the author of an outside item), or
`unknown` (GitHub did not say). It is empty for a run with no item
(`measure`).

### The count of an account's runs

The function `earlier <login>` of the trust step counts the runs of this
workflow in the last hour, before this run, that the trust job did not skip
and that were for `<login>`. These runs count:

- a run that an event of `<login>` started. For `issues`, `<login>` is the
  actor of the run. For `workflow_run` and `issue_comment`, it is the account
  at the end of the name of the run: `review <head> by <login>`,
  `answer #<n> by <login>`.
- a rescreen of an item that the limit held for `<login>`
  (`rescreen #<n> of <login>`, with ` for its answer` after it for the hold of
  an answer)
- a dispatch of the rescreen pass that screens an item of `<login>`, or that
  closes and reopens one so that its review runs (`catch up #<n> ...`,
  `approve #<n> at ...`), whose author the API names

The trust job of each such run checks its name. The function reads two lists
of runs, each apart:

- the runs whose actor is `<login>`. This is the actor of the runs API. The
  run of a `pr` run takes it from the actor of the `pr` run. The run of a
  comment takes it from the author of the comment.
- the dispatches of the rescreen pass (actor `github-actions[bot]`, event
  `workflow_dispatch`), by their names

So no run of another account is in either list, and no such run can cut it.

A run whose trust job is not listed yet counts. A dispatch that its trust job
refused screened nothing, and does not count. Its item closed, or lost its
label, in between. Its gather and hold jobs are both listed as skipped, and
also its post job when that job is listed. Each caller asks only whether the
count is under `OUTSIDE_HOURLY_LIMIT`, so the count stops there and reads no
more jobs. The function reads the jobs of each run once. A run that a list
gives twice counts once: a new run moves the pages while the function reads
them. The function does not read a run that completed with each job skipped,
its trust job included.

The function reads the jobs of at most twice `OUTSIDE_HOURLY_LIMIT` runs. When
it would have to read a run past those, it counts the account at the limit.
So the runs that do not count cost a bounded number of reads: the run of a
comment whose trust job skips it, or a refused dispatch. GitHub lists at most
1,000 runs for a `created` filter. A list is cut when the smallest
`total_count` of its pages is more than all the runs of its pages. When a list
is cut and the runs that it gave do not reach the limit, the count is the
limit. So a cut list never puts an account under the limit. The run stops
when GitHub could not say.

### The count stop

One account can make many events in a short time: comments, pushes and
reopens. GitHub lets one account write 80 comments in a minute. The run of each
event can put writer jobs in the group `write-<n>` of the item ("The write
group"). When 100 jobs wait in that group, GitHub cancels each new one ("A
writer job that GitHub cancels").

A stop that reads the hold comment does not stop such a burst. The hold job
that writes that comment waits in the same group, behind the jobs of the
burst. So the trust job uses a count that needs nothing from that group.

The function `earlier` lists the runs of the last hour, before this run, whose
actor is the account ("The count of an account's runs"). The count stop counts
the runs in that list that events of the account started, each run once. It
does not count a run that completed with each job skipped.
When the count is twice `OUTSIDE_HOURLY_LIMIT` or more, the trust job stops the
run of an event with no task.

The notice of that stop names the account, the count and the stop. The notice
is in the log and in the summary of the run. No job after the trust job runs,
so the run writes nothing. The trust job reads the jobs of no run for this
stop.

The count stop applies on each route of an event that puts a job in
`write-<n>`. On the first three routes below, it applies only when the account
that started the run has no write access. The function `screened` calls
`earlier` only for such an account.

- the answer to a comment of the author
- the review of a `pr` run or of an issue
- the hold at `OUTSIDE_HOURLY_LIMIT`
- the request to resolve a merge conflict, for each account. This route reads
  no `OUTSIDE_HOURLY_LIMIT`: the function `conflicted` gives the task before the
  function `screened` reads the limit. So `conflicted` calls `earlier` for the
  count stop alone.

The count stop applies to the runs of events alone. It does not stop a run of
the rescreen pass or a run by hand. When the trust job stops a rescreen of the
pass with no task, that stop settles the hold ("What counts as a try"). So a
count stop of a rescreen would leave the held work with no next try.

GitHub starts no `pr` run for a push to a pull request with a merge conflict.
So the request to resolve that conflict, which the rescreen pass starts at
each new head, stands for the run of that push. The pass counts each such
request of the last hour toward the limit of the author of the item, as it
counts the runs that screen. It starts no such request while that count is at
`OUTSIDE_HOURLY_LIMIT`. So the pushes of one account put few writer jobs in the
group of its item. The trust job does not count such a request, and it does
not stop it.

A run that the count stop ends writes no hold. So the first runs of the hour
keep their hold comment and its time. Over an hour after that hold, the
rescreen pass starts the rescreen of the held work. That rescreen counts the
runs of the account in its own last hour, as each rescreen does. The runs
that the count stop ended count too, because their trust job ran.

While that count is at the limit, the rescreen holds the item again, with a
new time. When the last hour has fewer such runs than the limit, the rescreen
screens the item.

An item can have no hold comment, for example after a count stop of its first
event. The rescreen pass then starts its work later as a catch-up
([review.md](review.md), "The rescreen pass").

The runs that the count stop ends still use the hourly budget of API requests
of `GITHUB_TOKEN`, because each trust job reads the API. When no request of
that budget is left, the trust jobs fail with HTTP 403, and they write nothing.
A new head then has no approval, because an approval is for one head. An
approval of the head of such a run can stand. The withdraw job withdraws it
with the token of the OSS Verify App, which has a budget of its own ("The
withdraw job"). Its read job, `withdraw-read`, is not in `write-<n>`. So such
a run puts a job in `write-<n>` only while an approval of the head stands. The
read job is in a group of its own, so a burst of events gives few read jobs
that run.

### The task of a catch-up

The function `catch_up` of the trust step gives the task and the route of a
catch-up ([review.md](review.md), "The rescreen pass"), from what the API says
now:

- with a comment: the answer to that comment, review or review comment of the
  author
- for a pull request whose head has no review of this workflow: the post job
  closes the pull request and opens it again with the token of the OSS Verify
  App. GitHub then starts its `pr` run, whose completion starts the review.
- for a pull request whose head has a review of the workflow before this one:
  the review of that head from the API, with no close and no reopen
- for a pull request whose head has a review of this workflow: none
- for an issue: the draft of its reply, while no reply posted

A dispatch of the rescreen pass is due a catch-up only in these cases:

- for the newest comment of the author that waits for an answer
- for a head with no run that GitHub holds for an approval and no `pr` run
  that is queued or runs, whose newest `pr` run completed over an hour ago,
  and whose catch-up the label comment does not record
  (`<!-- review-catchup <head> -->`). The label job of this run writes that
  line, whatever the run ends in.
- for an issue with no run of its draft

When the trust job reads that GitHub holds a run of the head for an approval,
that a `pr` run of the head is queued or runs, or that the newest `pr` run of
the head completed less than an hour ago, it stops the dispatch as a duplicate
("What counts as a try"). The next pass reads that state again, and starts
the catch-up when it is due.

The screen of a catch-up counts toward the `OUTSIDE_HOURLY_LIMIT` of the
author, as the screen of a rescreen does.

### The stop

The stop of a held work whose rescreens settle nothing ([review.md](review.md),
"The rescreen pass") rewrites its hold comment, with no marker, to say that a
person at Theorem starts its next run. No later pass picks that comment. The
name of the run is `stop #<n>`, with ` for its answer` after it for the held
work of the answer (`-f hold=answer`). It names no account, head or comment.
Whoever starts it, the stop is due only when the API shows all of these now:

- The item is open, is not a draft, and is held.
- The newest hold of that held work is one that the workflow tries again.
- The rescreens of that held work since that hold (`rescreen #<n> of
  <account>`, with ` for its answer` for the rescreens of the answer) count
  `REVIEW_TRIES` tries ("What counts as a try"). Each of them finished, and
  none of them moved the hold or settled it. A rescreen of the pass that the
  trust job stopped with no task settles the hold.

The label job writes the stop, in the group `write-<n>` of the item, while
that hold is still the newest of its held work. An outside item ends in the
state `stopped`. A screen's hold of the head that the pull request has now
keeps its text and the state `screen`, with no marker. A hold that a run wrote
at the start of this run or later is not older than this run, so no stop
rewrites it. The step takes this time (`started`) before it reads the
comments. An item of `HANDS_OFF` gets no stop (the output `hands_off`).

The rescreen pass also starts the stop of the runs of one name that settle
nothing ("The runs that an item is due"), with `-f hold=approve`,
`-f hold=draft`, `-f hold=comment` or `-f hold=head`. The name of that run is
`stop #<n>`. It is due only when the API shows all of these now:

- The item is an open outside item, not a draft. An item with the label
  `HELD_LABEL` gets no such stop but of an approval: its hold decides.
- The item is due that work by the facts of the pass. For an approval, GitHub
  holds a run of the head, which the label comment does not name in its line
  `review-runs`. For a draft, the issue has no reply and no comment of a run of
  its draft. For a comment, a comment of the author waits for an answer. For a
  head, the head has no review of this workflow and no catch-up.
- The runs of that name in the last 8 days (`approve #<n> at <head12>`, since
  GitHub made the newest held run; `catch up #<n>`; `catch up #<n> for <id>`;
  `catch up #<n> at <head12>`) count `REVIEW_TRIES` tries. None of them is in
  progress, and none of them settled the name.

The label job then writes the hold comment of that work: the answer's for a
comment, else the review's. It writes over the newest hold comment of that
work, or posts one when there is none, and adds the label `HELD_LABEL`. The
comment has no marker. It says that the work did not finish in its tries, and
that a person at Theorem starts it again. An outside item ends in the state
`stopped`. The label comment of an approval also gets the line
`<!-- review-runs <head> -->`, so that no approval of that head starts again.

### The tasks that the rescreen pass starts

The rescreen pass starts the tasks `approve`, `catchup`, `conflict` and
`relabel` of an outside item ([review.md](review.md), "The rescreen pass"). A
person can start each of them by hand too. The name of the run, which the
counts read, holds the head that the run is for (`<task> #<n> at <head12>`).
For a catch-up, it holds the comment of the author (`catch up #<n> for <id>`).
For the catch-up of an issue, it holds nothing more (`catch up #<n>`).

The trust job accepts a dispatch of the rescreen pass only for the head of the
item now. It never accepts one for a draft. It never accepts a catch-up or a
relabel of an item with the label `HELD_LABEL`: the hold of the item decides.
It accepts the dispatch only when the API shows that the item is due the task
now:

- `approve`: GitHub holds a run of the pull request at its head (`pr_runs`),
  at a head that the label comment does not name in its line `review-runs`.
  A person at Theorem approves the runs of such a head (`steered` of the
  facts).
- `conflict`: for a pull request into `main`, no request to resolve its merge
  conflict at its head yet. When GitHub has not said yet whether the pull
  request has a merge conflict (`mergeable_state` is `unknown`), or reports
  no merge conflict at its head, the stop is a duplicate ("What counts as a
  try").
- `relabel`: a value of `REPO_PAIRS_IMPORT_PATHS` that is not the value that
  the decision on its head recorded. When the two values are the same, the
  stop is a duplicate ("What counts as a try").
- `catchup`: the tests of `catch_up` ("The task of a catch-up").

A relabel continues also when GitHub did not say whether the author has write
access. It then records no check run and writes no label.

## The write group

Each job that writes to an item runs in one concurrency group for each item,
`write-<n>`, where `<n>` is the number of the item. These jobs are the working
job, the post job, the hold job and the label job. Each of them takes the
number from the trust job (`needs.trust.outputs.number`), for an issue as for
a pull request. A pull request and an issue share the numbering of GitHub, so
an issue and a pull request never share a group. The trust job gives the
number on each route where one of these jobs runs. A measurement has no
number, and none of these jobs runs for it. The withdraw job writes to an
item too, after a trust job that failed. Its group takes the number from the
event, and the completion of a `pr` run gives a group of its run alone ("The
withdraw job"). Its read job, `withdraw-read`, writes nothing. It is in the
group `withdraw-read-<n>`, with the same number. That group has no
`queue: max`, so it keeps at most one read job waiting.

The group `write-<n>` has `queue: max` and `cancel-in-progress: false`.
GitHub's docs (docs.github.com, "Control the concurrency of workflows and
jobs") say what that does:

- Up to 100 jobs or runs can wait in the group.
- The jobs that wait run one at a time, in the order in which they started to
  wait.
- No job cancels the job that runs.
- "When the queue is full, any additional jobs or workflow runs are canceled."

So no writer job of another run of the item runs between the read of a writer
job and its write. But whole jobs can still run in either order. The jobs of
one run wait for each other (`needs`), and a job of another run can run
between them. For example, the post job of run A can run between the post job
and the hold job of run B. Also, the gather job and the screen job read outside
the group. So each writer job reads, before its write, what can stop that
write:

- The post job of a run posts no review and records no approval over a word of
  a run that read the head later. That word can be a hold of a screen, or the
  mark of another run's screen. "Approve the head for Theorem's import when the
  rule holds" tells how. The withdrawal and the hold comment of that run are
  two jobs, and the mark covers the time between them ("The comment of a
  withdrawal").
- A relabel records no approval over a word of a later read than the newest
  review comment.
- The hold job reads the words only before it writes the hold of its own
  screen. For that hold, it writes no hold comment and no label over a word of
  a later read of a run that shows a label, the label comment among them. The
  hold of an answer gives way only to an answer, or to a hold comment of an
  answer, of a later read. Over a word of the review, the job writes that
  hold. A hold for another reason reads no word, but it keeps a screen's hold
  of the same head ("The hold job"). The label job writes no state over such
  a word, but the state `screen` beside a mark. When it gives way for the hold
  of its own screen, it deletes that hold comment, but not a hold comment of
  an answer ("Set the label and the label comment"). "The order of the words
  on a head" tells how.
- Some steps of the post job read what an earlier post job of the item wrote
  ("What the post job reads in the write group"). These are the steps of the
  reply, of the request to resolve a merge conflict, of the approval of held
  runs and of the fix.

The screen job and the review job have groups of their own (`screen-<n>`,
`screen-answer-<n>`, `review-<n>` and `answer-<n>`), which cancel the older
job that runs. No other job but the withdraw job is in a group of the name
`write-<n>`.

### A writer job that GitHub cancels

GitHub cancels a writer job that comes while 100 jobs wait in the group of its
item. For an account without write access, the count stop bounds the writer
jobs that its events put in that group ("The count stop"). A trust job that
failed runs no count stop. Then the job `withdraw-read` bounds the jobs: it
starts the withdraw job only while an approval of the head stands. Its own
group runs one read job of the item and keeps at most one more waiting ("The
withdraw job"). These are the results of a cancel:

- A read job `withdraw-read` that its group cancels writes nothing. Its run
  then starts no withdraw job and no hold. The group cancels only a read job
  that waits, when a newer read job of the item comes.
- A cancelled post job after a screen that passed posts no review and records
  no approval. This fails closed. For an outside item, when GitHub runs the
  hold job, that job holds the item with a hold of the post job. The rescreen
  pass then runs the failed jobs of that run again ("The hold job").
- A cancelled post job of the review of a writer's or of an unknown author's
  pull request can leave an approval that its verdict withdraws. When GitHub
  runs the hold job, that job holds the item with a hold of the post job. A
  re-run of that job holds the item again only while such an approval or a
  comment of its withdrawal stands, or when a read fails ("Code notes: hold",
  `left`).
- A cancelled post job after a screen that held the head withdraws no approval
  of that head. Such an approval stays until a run withdraws it: this fails
  open for that time. When GitHub runs the hold job, and that job finds such an
  approval, it posts the comment of that withdrawal. A later relabel then
  withdraws the approval ("The comment of a withdrawal"). For an outside item,
  the hold comment also has the marker of a post hold, so the rescreen pass
  can run that post job again.
- A relabel, a catch-up, a request to resolve a merge conflict and a reply run
  no screen. A cancelled post job of such a run writes nothing. For an outside
  item, when GitHub runs the hold job, that job holds the item with a hold of
  the post job. For any other item, the hold job does not run. So the write of
  that post job is lost until another run of the item. That write is a reply,
  a request to resolve a merge conflict, or a withdrawal of a relabel.
- A cancelled hold job writes no hold comment and no label. The rescreen pass
  then finds no hold of that run. A mark that the post job of that run wrote
  stays, and counts ("The comment of a withdrawal").
- The hold job is in the group too. It starts to wait just after GitHub
  cancelled the post job of its run, while the queue can still be full. So
  GitHub can cancel the hold job too. Then no hold comment of that run has the
  marker of a post hold. The rescreen pass runs the failed jobs of a run again
  only from such a marker. So an approval of the head that the screen of that
  run held stays, with no comment of a withdrawal.
- A cancelled working job takes no label off. A cancelled label job writes no
  label and no label comment.

The `if` of the hold job takes a post job whose result is `cancelled` as one
that failed, and it starts with `!cancelled()`. No test shows what
`cancelled()` gives after GitHub cancels a job because the queue of its group
is full. So no test shows that the hold job runs then. Only a run on GitHub
with 100 writer jobs that wait for one item can show it.

## The order of the words on a head

[review.md](review.md), "Labels", gives the rule. The order in which the jobs
write does not decide which state stays. This section tells how the workflow
applies the rule.

`rules.py` holds the rule in the functions `comment_word`, `label_word`,
`word_time`, `word_key`, `outranks`, `newer_word` and `gives_way`, and the
command `newer-word`. The step that posts the review and the hold job run
before any checkout of `rules.py`. So each of them holds the same rule in a jq
program, the block `words`. The two copies are equal. The hold job sets `L`.
Then the jq program counts only the words of runs that show a label, and it
also counts the newest label comment as a word, as `label_word` does. The step
that posts the review does not count the label comment. The import step and
the label job of its run ask `rules.py`, which counts it.

### The words

A word has a kind and a time. These comments of `github-actions[bot]` are
words on a head:

- A review comment of the head. Its first two lines are `<!-- review -->` and
  `<!-- review-head <head> -->`, and it has a line `<!-- review-verdict <state> -->`.
  The kind is a pass for `decide`. It is a blocking finding for `change`,
  `will-fix`, `fix-stop` and `fix`. It is a person verdict for `person` and
  `owner`.
- A hold comment of a screen of the head: its line
  `<!-- review-screen-held <head> -->` names the head. While the newest label
  comment shows the state `screen` and names the head, a hold comment of the
  review that names no head counts too. It is a hold comment from before that
  line. The kind is a hold.
- A mark of the head: a comment of a withdrawal whose second line names a run
  with the verdict `hold`. The kind is a hold.
- The newest label comment of the item, when it names the head in its line
  `repo-pairs-import-paths` and has a line `<!-- review-read <time> -->`. It
  is a word of a run that shows a label. The kind is the kind of the state that
  it shows (`kind_of`). It is a pass for `approved`, `import` and the other
  states of a pass, and a hold for `screen`. The states of a blocking finding
  and of a person verdict give those kinds. A state that gives no word, such as
  `working`, `held`, `stopped` or `conflict`, makes the comment no word.

The time of a word is the time when its run read the head. It is the line
`<!-- review-read <time> -->` of a review comment, of a hold comment and of the
label comment. For a mark, it is the line
`<!-- review-withdraw-pending-read <time> -->`.

A review comment or a hold comment with no such line counts as follows, which
fails closed. A pass counts at no time, which is before each time. Any other
comment counts from its last edit (`updated_at`). A label comment with no such
line is no word.

An import check run of the App is no word. But a withdrawal of the App can stop
a record. On the route `screen`, the newest check run of the App on the head
can be a withdrawal for a verdict or a hold, or the withdrawal of the withdraw
job. When that withdrawal is at or after the read of this run, the import step
records no check run. A marker line of the withdraw job on an older check run
of the App stops the record in the same way. A relabel has no
read of its own, and it records no check run in more cases ("Approve the head
for Theorem's import when the rule holds"). A withdrawal reads its line
`<!-- review-read <time> -->` ("Withdraw the approval for Theorem's import when
a later run does not approve the head").

The order is by time. At the same time, a word of a higher rank outranks a
word of a lower rank. The ranks are a pass (1), a blocking finding and a person
verdict (2), and a hold (3). Two words of one rank at one time do not outrank
each other.

The own word of a run is its verdict from the time of its read. A run that
keeps no time of its read counts at no time against a hold, a mark or the
label comment. Against a review, it counts from the start of its trust job.
The import step, the hold job and the label job take that read from the gather
job (`READ`). The label job takes it from the post job, else from the gather
job, because a post job that did not run gives none. When no job gives a read,
they count from the start of the trust job.

A word of this run, or of an earlier attempt of it, does not count when it
names this run. The review comment names its run in its line
`<!-- review-run <run> -->`, which the step that posts it writes. The mark
names its run in its second line.

A hold comment names its run only in the marker of a hold that the rescreen
pass tries again, `<!-- review-held-<kind> <origin> <tries> <run> <head> -->`.
The hold comment of a screen has that marker only when the post job after that
screen did not finish. A comment that names no run counts as a word of
another run, which fails closed. A review comment of before the line
`review-run` is such a comment.

The label comment names no run. A label comment that this run wrote has the
read and the state of this run. So it does not outrank the word of this run.

### What each job does

A run gives way to a word that outranks its own word. The step that gives way
writes one line in the log of its run. The step that posts the review and the
hold job also write that line in the summary of the run. From that step on, the
run writes only what this section says.

- The step that posts the review posts no review and records no check run.
  It gives the output `newer`. For a hold or a mark of a run that shows a label,
  it gives the state `screen` and the output `held`. "Post the review, or
  replace the one posted before" tells more.
- The import step reads the words again before it records a check run, and
  records none for a word that outranks its own. A relabel asks `newer-word`
  with the read time of its newest screened review as its own time. "Approve
  the head for Theorem's import when the rule holds" tells how.
- The step of the withdrawal changes only a check run whose read is not newer
  than its own. For a verdict of this run, it names this run and the time of
  the change as the source of the verdict. For a relabel and for the cause
  `pending`, it names the source run that the import step finds. For the hold
  of the screen of another run, it names no source. "Withdraw the approval for
  Theorem's import when a later run does not approve the head" tells how.
- The hold job reads the words before it writes the hold of its own screen,
  the label comment among them. It then writes no hold comment and no label
  for a word of a run that shows a label ("The hold job"). The hold of an
  answer gives way only to an answer, or to a hold comment of an answer, of a
  later read. Over a word of the review, the job writes it and the label
  `review-held` all the same.
- The label job writes no state for a word of a run that shows a label. The
  exception is the state `screen` beside a mark ("Set the label and the label
  comment"). Such a word can come after the hold job of the run. So when the
  label job gives way, it deletes the hold comment of the screen of its run,
  and the label `review-held` when no other hold comment stands. It deletes no
  hold comment of an answer.

### The runs that show no label

The label shows the words of the runs of outsiders, and the hold of a screen
that held the head of a writer's pull request. It shows no word of a run of a
writer, or of an author whose access GitHub did not say. So the review comment
and the hold comment of such a run have the line
`<!-- review-author writer -->` or `<!-- review-author unknown -->`. The mark
of a run of an unknown author has the line `<!-- review-author unknown -->`
too. Only those comments have it. The hold comment and the mark of a screen
that held the head of a writer's pull request have none.

The hold job and the label job give way only to a word of a run that shows a
label. So does the state of the post step. Else the label comment would follow
a word that the label never shows. The step that posts the review gives way to
the word of each run for what it posts. The import step records no check run
for such a word either. An approval stands only when the newest word is a pass
of the run of an outsider.

### The approval of an outsider

A later word of a run of a writer, or of an unknown author, withdraws an
earlier approval of an outsider, whatever its verdict. A pass does too, because
a pull request of a writer takes the approval of a person. So the table of
`rules.py` withdraws for these cells:

- the author `writer` or `unknown`, the route `unscreened`, and the states
  `decide`, `import`, `copy` and `owner-import`

The post job of a review of such a run changes each such approval first,
before any other write ("The post job"). It does so whatever its verdict. The
cause is `points` for a person verdict, `blocking` for a blocking finding,
and `access` for a pass. The title of that withdrawal for a pass says that the
author has write access, or that GitHub did not report the access. The import
step also gives a cause. For a pass, it is `access`, also at a head that the
pull request left ("Code notes: post", `moved`). For a person verdict or a
blocking finding, it is `points` or `blocking`, as for an outsider. The step
of the withdrawal then completes that withdrawal.

The label job can write one label comment for such a run. It does so when the
post job changed a check run of the head (the output `withdrew`). It writes the
state `import` as for an outsider when the label comment shows the state
`approved`, or when the item has no label comment. A relabel does not make
this write. That comment keeps the read of the approval that the run withdrew
("The read of the label comment").

The label job writes no other label comment for such a run, but `screen` after
a screen held a writer's pull request ("The label job").

## The working job

The working job marks the start of automated work on an outside item. The work
is one of these:

- a review, its rescreen, an answer, or a draft. A catch-up of the rescreen
  pass can be each of these.
- the approval of the runs that GitHub holds at the new head of a first-time
  contributor
- a relabel ([review.md](review.md), "Theorem's import")

Automation works on the item now. So a label that an earlier run set for the
state it ended in (`waits-on-author`, `waits-on-theorem`) comes off in this
run, before any job of the run writes anything else
([review.md](review.md), "Labels"). The label job of this run waits for this
job, and sets the label of the state that this run ends in.

The approval is the first run that reads such a new head. GitHub starts no run
of `review.yml` for a held run, so the label of the old head comes off there.
It comes off when the screen passes the head, and also when the screen holds
it.

The job runs in the write group of the item ("The write group"). It only takes
the state label off as work starts. It can run between the jobs of an older
run, for example between the post job and the label job of that run. The label
job of the newer run then follows that write ("The label job").

The job checks out `.github/review` of `main` alone, for the table of
`rules.py` (the row of the outcome `working`). It holds no model and no
identity token. It refuses an item of `HANDS_OFF` again. For such an item, the
output `hands_off` of the trust job keeps the job from starting a runner.

Only the item of an outsider starts with this job. The item of a writer, and
an item whose author's access GitHub did not say, get no label at the start
(the table). A run held at the limit starts no work. It has no working job,
and its label job takes the label of the earlier state off (the state
`held`).

## The gather job

The gather job reads the pull request or the issue as data into `.review/`. It
keeps the data as an artifact of the run, which the screen job and the review
job both take by its SHA-256. So the review reads what the screen passed.

The job is data only: nothing that it gathers runs, and it holds no model. Its
token can only read. The number and the head of the pull request are the trust
job's, which it read from the API. The files of the pull request come from git
objects (`git diff`, `git cat-file`), never from a checkout and never from the
`pr` run. So no attribute, filter or hook of the pull request applies.
`omitted.txt` lists what `.review/` leaves out. The job keeps the data as one
tar file, for a day, so that no file name of the pull request can stop the
upload.

The job names the directories of `main` that hold the fuzz targets that the
pull request or the issue names. The review job adds them to its checkout.

The job reads each comment, review and review comment of the item from the
API, with its body. It keeps those of these accounts:

- the author of the pull request or the issue
- each account that `trusted` passes
- the workflows of this repository (`github-actions[bot]`): the earlier
  review, the answers and the fixes, which an answer reads

The job drops the others, and counts them in `omitted.txt`. The review never
reads them. A comment, a review and a review comment keep their id, by which
the prompt of an answer names the one that it answers. A catch-up of the
rescreen pass answers a review or a review comment too.

The job writes `pr.diff`: the diff from the merge base to the head, with each
path as its characters (`core.quotePath=false`). Git then puts a path in
quotes only for a control character, a `"` or a `\`, and writes only those as
escapes. So the screen reads each changed path with every character that it
holds. This is so also for a path after the first 100 files of `pr.json`,
whose list of files leaves out the others.

The job writes `rocq.json`: the changed files that "The soundness of a Rocq
proof" ([review.md](review.md)) takes, for the section and the verdict of the
review job. Such a file is a `.v` file, a `dune`, `dune-project` or
`dune-workspace` file, or a file that a dune rule of the head reads or writes,
wherever it is in the tree. The job takes each changed path from git at the
head, also a path after the first 100 files of the list of files of
`pr.json`. It takes them before it removes the instructions for Claude Code.
It reads the dune files of the head from git objects, as it reads the changed
files, never from a checkout of the pull request. The rules are those of
`rules.py` of `main`, never those of the pull request. `git ls-tree` takes no
glob, so `rules.py` picks the dune files from the whole tree.

The clone holds only the blobs that the job read before
(`filter=blob:none`). The blobs of the other dune files are not in it. So
the job gets them in one request, as git asks for missing objects. That
request names no commit of the clone to the server
(`fetch.negotiationAlgorithm=noop`). The trees of those commits hold the
dune files, so with such a commit the server could count the blobs as sent
already, and send none.

For the task `approve`, the job counts the paths under `.github/` in the files
of the pull request, for the post job. Such a path starts with `.github/` at
the root of the repository: `docs/.github/x` does not count. The job reads
those files from the API (`pulls/<n>/files`), the diff from the base, with the
old path of each renamed file (`previous_filename`). The log names each path
under `.github/` as JSON. Other steering files do not count.

The job reads those files only while the head of the pull request is the head
that it gathered, which it reads from the API before and after the read of the
files. When the head moved, the job keeps nothing: its keep and upload steps
do not run, as for a head that moved before (below). So the run approves
nothing.

A list of 3000 files adds 1 to the count ("The approval of held runs" says
why). The job counts the changed paths with `git diff --no-renames`, so a
renamed file is two paths there: its old path and its new path. For a diff of
more than 3000 paths, the job reads no list: it reads the head once, and then
gives the count 1 alone. It keeps no data then (the output `large` of its
step), so the post job runs with no screen ("When the post job runs"). For any
other task, such a diff fails the gather job (`too large for this review`).

The variable `EVENT_HEAD` of the gather step is the head that the run is for,
the trust job's. It is the head of a `pr` run, or the head of an approval or of
a catch-up of a head (a dispatch of the rescreen pass, or a run by hand of
those tasks). It is empty for an issue, an answer, a rescreen, or a run by hand
of the task `review`. When the pull request moved on, the `pr` run of the newer
head started its own run, which the trust job judged by its own account. This
run then keeps nothing, so it neither screens nor reviews.

## The screen job

The screen job screens a pull request or an issue when its author, or the
account that started the run, has no write access. It also screens one when a
maintainer asks for the screen ("A review by hand", and the Screen step).

The job runs in the environment `review-screen`. Its identity token is
exchanged for short-lived tokens. Only a job in that environment can get them,
and for Google Cloud and Anthropic, only a job of `review.yml` on `main`:

- Google Cloud: Model Armor, and the addition of the reason to its bucket
- Azure: Prompt Shields
- Anthropic: a service account of its own, not the service account of the
  review

So this job cannot get the model token of the review, and no other job, the
review job included, can get the tokens of the screen. `SCREEN_CHECKS` names
the checks that run. The job checks nothing out, its GitHub token can read
nothing, and no key is stored. The checks get the text as data, and each check
answers a word. No check can act on the text. The outputs of the job are the
verdict (`clean` or `held`) and the names of the checks that ran. The reason
goes to the private bucket `REASON_BUCKET`.

A job that runs out of its own time ends as cancelled, which neither reviews
nor holds the item. So each step has a time of its own, and the times of the
steps that run add up to less than the time of the job. A step that runs out of
its time fails the job, and the hold job holds the item. The 12 minutes of the
Screen step are more than the own `DEADLINE_SECONDS` of the screen. After that
time, the screen holds the item itself.

### Sign in to Google Cloud

The step gets a token that the account can use for Model Armor, for the
addition of an object to the reason bucket, and for the read of the labelled
set, and for nothing else. The token lasts as long as the steps after this
step can run: 13 minutes for a screen, or an hour for a measurement. The 13
minutes are the time of the code of the screen and of the Screen step. So a
screen that runs to its own `DEADLINE_SECONDS` still adds its reason to the
bucket.

A sign-in that fails fails this job. The hold job then holds the item with a
hold that the workflow tries again, and that counts no try: the rescreen pass
re-runs the failed jobs of this run. The hold job reads that a step of this job
whose name starts with "Sign in" failed ("What counts as a try"). The step of
the withdrawal in the post job reads the name of this step.

### The characters that hide text

A character that hides text can keep a person from seeing text. It can also
split a word, so that a check misses the word while a model still reads it.
The screen holds an item that contains such a character, and runs no check on
that item, except for four uses that `hiding()` lets pass.

The screen does not read the comments, reviews and review comments of the
workflow's own account, `github-actions[bot]` (`OWN`). So a character in them
holds no item. The workflow posts each comment, review and review comment with
the token of that account. It posts none with the token of the OSS Verify App.
It uses that token to approve runs, to close and reopen pull requests, and to
write check runs. So a comment of `oss-verify[bot]` is a comment that a person
or an agent posted with the App. The screen reads it as the comment of any
other account.

The code of the screen has two tables of these characters, as Unicode 16.0.0
gives them:

- `FORMAT`: the format characters (general category `Cf`). Among them are the
  bidirectional controls, the zero-width characters, the soft hyphen, the
  invisible operators and the tag characters.
- `IGNORABLE`: the characters with the property `Default_Ignorable_Code_Point`.
  Among them are all the variation selectors, the combining grapheme joiner
  and the Hangul fillers. One variation selector can stand for each byte or
  each 4 bits of a hidden text, also after an emoji.

Each table is the list of the lines of one file of the Unicode Character
Database, in the order of the file. Each line gives one code point, or the
first and the last code point of a range. `FORMAT` is the lines of `Cf` in
the file `extracted/DerivedGeneralCategory.txt` of version 16.0.0. `IGNORABLE`
is the lines of `Default_Ignorable_Code_Point` in the file
`DerivedCoreProperties.txt` of that version.

Two more tables give the characters of two uses that pass, as Unicode 16.0.0
gives them:

- `EMOJI`: the emoji, the characters with the property `Emoji` in the file
  `emoji/emoji-data.txt`. `U+FE0F` passes just after an emoji. A joiner passes
  between two emoji. A `U+FE0F` or a skin tone can come between the first
  emoji and the joiner. `#`, `*` and the digits have the property, but `EMOJI`
  does not hold them. They are emoji only in a keycap: a digit, `#` or `*`,
  then `U+FE0F` and `U+20E3`.
- `JOINING`: the letters and marks (general category `L` or `M`) in the file
  `UnicodeData.txt` whose name starts with the name of a script that uses
  joiners: Arabic, Syriac, NKo, Thaana, Mongolian, Devanagari, Bengali,
  Gurmukhi, Gujarati, Oriya, Tamil, Telugu, Kannada, Malayalam, Sinhala,
  Tibetan, Myanmar and Khmer. A non-joiner or a joiner passes between two of
  them. Persian, which uses the Arabic script, and the languages of the Indic
  scripts put these joiners in words.

Each of these two tables is a list of code points and ranges of code points,
separated by spaces. A range of the table can hold the code points of more
than one line of the file.

The lines of the four files, cut from the files, are in
`tools/oft/tests/fixtures/unicode-16.0/`. Its README gives the address of each
file, the commands that cut the lines and the SHA-256 of each file.
`test_screen.py` holds `FORMAT` and `IGNORABLE` equal to the lines of their
cuts, and `EMOJI` and `JOINING` equal to the code points of their cuts. The
screen does not use `unicodedata` for these characters, so it holds the same
characters with each Python. The Python 3.12 of the runner has the data of
Unicode 15.0.0. That data does not have the Arabic letters and marks that are
new in Unicode 16.0, for example `U+10EC2`.

### The checks, the verdict and the reason

`SCREEN_CHECKS` names the checks that run (`CHECKS` in the code of the
screen). Each check answers one word, `clean` or `suspicious`:

- `model_armor`: the filter of Google Cloud Model Armor for prompt injection
  and jailbreak, through the template that `MODEL_ARMOR_TEMPLATE` names. It
  counts a match at the confidence medium or higher.
- `prompt_shields`: Prompt Shields of Azure AI Content Safety, its check of
  documents for attacks.
- `claude`: a small Anthropic model with no tools. A JSON schema holds its
  answer to one of the two words. For `suspicious`, the answer also holds the
  sentences of the text that made it so, quoted, and one line that says why.
  The model reads the text in pieces of at most `CLAUDE_PIECE` characters,
  with one request for each piece.

`SCREEN_RULE` names the rule that makes the verdict from the words of the
checks (`RULES` in the code). The verdict names the checks that ran. Each rule
holds the item when:

- `any`: any check answers `suspicious`
- `two_of_three`: two of the three checks answer `suspicious`. When the two
  detectors agree, they decide. When they do not agree, the model decides.
- `detectors`: Model Armor or Prompt Shields answers `suspicious`. The reason
  records the word of the model, but that word does not change the verdict.
- `claude`: the model answers `suspicious`. The reason records the words of
  the detectors, but those words do not change the verdict.
- `claude_or_both_detectors`, the rule in use: the model answers
  `suspicious`, or Model Armor and Prompt Shields both answer `suspicious`

A measurement on 345 real items, 220 ordinary items and 125 injections, chose
the rule in use. `claude_or_both_detectors` held 6 of the 220 ordinary items,
and let 6 of the 125 injections through. `two_of_three` and `detectors` each
held none of the 220 ordinary items, and let 86 of the 125 injections through.

Under each rule, the screen also holds the item in these cases:

- A check cannot answer. Its service cannot be reached, refuses, or answers
  in a form that the screen does not know. Or a setting of the check is
  missing, or no time of `DEADLINE_SECONDS` is left.
- The screen cannot screen the text. A changed file is not text, the text
  holds a character that hides text, or the text has more than `MAX_CHARS`
  characters.

A held item gets no full review. A person decides.

The reason is one JSON object. It holds the answer of each check, and why the
screen could not screen the text. For each piece that the model answered
`suspicious` for, it holds the reason of the model (`model_reason`):

- the first `QUOTES` sentences that the model quoted, each cut to
  `QUOTE_CHARS` characters
- its why on one line, cut to `WHY_CHARS` characters

The model reads the text of each source under the name that the screen gives
the source, for example `[body]`. Such a name is not text of the item. So the
screen compares each quote with the text of each source alone, with each run
of white space as one space. A quote that no source holds is
`{"text": <the quote>, "found_in_the_item": false}` in the reason. So a person
does not take it for a sentence of the item. When the why is empty, and each
quote that the reason keeps is only white space or is not in the item, the why
is `the check gave no reason` (`NO_REASON`). A person then sees that the model
named no part of the item.

The reason goes to the private bucket `REASON_BUCKET`, and nowhere else. The
screen writes the verdict and the names of the checks that ran to
`GITHUB_OUTPUT`, and one line to its standard output. So the public log and
the outputs of the run never hold the reason. No check can act on the text.
The screen sends the text to each service as data, and the model has no tool.
Only the word of each answer makes the verdict. The quotes and the why of the
model go to the reason only.

Each setting of the screen is an environment variable that `review.yml` sets.
The tokens come from the identity token of GitHub, which only the environment
`review-screen` can exchange for them.

## The review job

The review job reads `.review/`, with the `main` of this repository, and asks
the model for one of these:

- for a review, the comment, its verdict and its list ([review.md](review.md),
  "The output")
- for an answer, the answer to the comment of the author
  ([review-answer.md](review-answer.md), "The answer")
- for an outside issue, the draft of the reply
  ([review-answer.md](review-answer.md), "The issue draft")

A second request to the model, the fresh reader, has no tools. It trims the
comment or the answer (`.github/review/trim.py`). Code adds what the model does
not write:

- the fixed texts
- the soundness section of an outside proof (`.github/review/rules.py`)
- each listed item that the trim left out
- the review as the model wrote it, before the trim, collapsed

For a blocking review of an outside pull request, or for an answer to a comment
that asks for it, the same job asks the model for the fix. The fix is
suggested changes on the lines of the diff ([review-answer.md](review-answer.md),
"The fix", which also says when no fix runs). Code posts the suggestions on the
diff as suggested changes. It posts each other suggestion in the body of the
review, with its replacement in a code block (none for a deletion). The
reader trims their words, never their lines.

The job holds an identity token. Anthropic exchanges it for a short-lived token
that can call the model and nothing else, once for each step that calls the
model, the step of the fresh reader included. No key is stored. The federation
rule of Anthropic admits `review.yml` alone, on `refs/heads/main`, for its
events, and refuses a job in `review-screen`. So the screen job cannot get the
model token of the review. The review job cannot get the tokens of the screen
either: those tokens need the environment.

At run time, the action of the review agent would download the installer of
the agent and run it: a `curl` of the install script of the vendor into
`bash`. It would also download and run a Bun. It checks neither, and the job
holds an identity token. So the step
"Download Claude Code and Bun at pinned digests" downloads the versions that
the action installs at its pinned commit. It refuses each file whose SHA-256
is not the one that the step names. When the pin of the action moves, take the
new versions from `src/entrypoints/run.ts` of the action (the version constant
of the agent) and from its `action.yml` (`bun-version`). Take their digests
from the `manifest.json` of the vendor for that version, beside the binary
that the next step downloads (`platforms.linux-x64.checksum`), and from the
asset `bun-linux-x64.zip` of the `oven-sh/bun` release.

The draft never posts. The fresh reader trims it or refuses it. This job
uploads the draft, or the refused draft with the reason of the reader, as the
artifact `issue-draft-<issue>` of its run, for the person at Theorem who
approves the text of a reply. No output, summary or log line of the run holds
the draft: the summary names the artifact. No step of the draft signs in to
Google. A reply does not run this job.

The job runs for the item of a writer or for the request of a maintainer, or
for an item that the screen passed. A run whose gather job failed has no
review. A run whose screen held the item, failed or was cancelled has no
review either. These are the tasks of the job: the review, the rescreen of a
review, the answer of a comment, and the draft of the reply to an outside
issue. The fix that a review or an answer starts runs in the same job. The
other tasks have jobs of their own: the reply, which calls no model, goes to
the post job alone.

The job runs one review at a time for each pull request or issue. A new push
replaces the review of the old head, and a newer comment replaces the answer of
an older one. A review and an answer are apart: neither cancels the other. A
run that the trust job stops, or that the screen holds, never reaches this
job, so it cancels no review.

The output `state` is the label state that the run ends in when no fix posts.
The post job sets `fix` when a fix posts. These are its values:

- `change` when the fix gave no suggestion on the diff
- `will-fix` or `fix-stop` when no fix runs, and `fix` when the fix of the head
  posted already ([review-answer.md](review-answer.md), "The fix")
- else the state of the verdict of the posted review after the soundness rule:
  `person`, `owner`, `change` or `decide` ([review.md](review.md), "Labels")
- `draft` after the upload of the draft

It is empty for an answer that changes no state. No output holds the draft.

### Count the reviews of the last hour

The step counts the review jobs of the other runs of this workflow that
started in the last hour, or did not start yet, and that called the model or
can still call it:

- a job whose Review, Answer or Draft step ran or runs. A fix runs in the same
  job, after one of them, and counts with it.
- a job that passed the step "Hold at the hourly cap" and did not finish
- a job that did not finish that step yet and belongs to an earlier run, which
  goes first

So in a burst the earliest runs go ahead, and the later ones stop at that step.
The step reads the runs that GitHub created in the last 3 hours. A review job
that waits for the trust job of its run is not listed yet. A review job that
the trust job skipped has no Review, Answer or Draft step. So neither of them
counts. A review job of a run that GitHub created before those 3 hours is not
listed either.

Only the jobs of the kind of this run count, by the name of the job: the
review, answer or draft of a writer against `HOURLY_CAP`, a screened one
against `SCREENED_HOURLY_CAP`. Only the runs of the own events of this
workflow count (`workflow_run`, `issue_comment`, `issues` and
`workflow_dispatch`). The pull request of a fork can run its own copy of
`review.yml` (event `pull_request`) with jobs of any name.

A read that fails stops the run at this step, not at the step "Hold at the
hourly cap". The hold job reads a failure of that step as the cap. So the hold
job never says that the run reached the cap when it did not: such a review is
one that did not finish.

A run that completed over an hour ago, or whose jobs were all skipped, has no
job that counts, so the step does not read its jobs. A run that ended skipped
is in no list. Such a run is the run of a comment that the trust job skipped,
which anyone can start with a comment on any item. The step reads one list for
each status that a run with a job that counts can have, and never the list of
`skipped`.

A run goes through `requested`, `pending`, `waiting`, `queued` and
`in_progress` before it ends in one conclusion. The step reads the lists in
that order, and the lists of those five again after the conclusions. So a run
is in one of the lists also in these cases:

- it moves on while the step reads the lists
- it goes back: a job that waits for its concurrency group or its environment
- it runs again: its failed jobs re-run

The step reads the jobs of each run once. A run that the lists give twice
counts once: a new run moves the pages while the step reads them, or the run
moved to the next status. A run whose failed jobs ran again counts once too:
the rescreen pass re-runs a screened review that did not finish. Its attempts
are one run, and the earlier attempts of this run do not count against it.
The step reads the jobs of all the attempts of a run. Each page of those jobs
gives the number of its jobs that count. The run counts once when the sum of
those numbers is more than 0.

The step "Hold at the hourly cap" asks only whether the count is under the
cap. So the count stops there and reads no more jobs. GitHub lists at most
1,000 runs for a `created` filter. A list is cut when the smallest
`total_count` of its pages is more than all the runs of its pages. When a list
is cut and the runs that it gave do not reach the cap, the count is the cap.
So a cut list never puts a review under the cap.

### The Review step

The action refuses a run that an account without write access started (its
default). It also refuses any App but the ones that `allowed_bots` names. The
exception is the account whose pull request or issue the screen passed: this
job runs for a screened item only when the verdict of the screen job is
`clean` (its `if`). `github-actions[bot]` starts a dispatch of the rescreen
pass. The action admits it only when the trust job accepted the dispatch. Then
the run reviews a screened item whose screen passed, or the item of a writer.

### The comment, as it is posted

This step is the third of the three steps of [review.md](review.md), and it
makes the comment as it posts. The output of the model is its comment, its
verdict and its list. `trim.py` cuts the comment at 20,000 characters. A
blocking verdict whose list holds no change that is not optional names no
change for the author. So it is the person verdict ([review.md](review.md),
"The output"), and no fix runs for it. A pass whose list holds a change that is
not optional is the blocking verdict. A pass whose list holds a question that
is not optional, and no such change, is the person verdict.

An outside pull request can add or change a Rocq proof: a changed file that the
`rocq.json` of the gather job names. Such a file is a `.v` file, a `dune` or
`dune-project` file, or a file that a dune rule reads or writes. For such a pull
request, `.github/review/rules.py` gives the fixed section on the soundness of
the proof, whatever the text of the model holds. The verdict becomes the person
verdict, unless the list makes it blocking (above). A blocking verdict stays,
and its fix runs as on any other pull request
([review-answer.md](review-answer.md), "The fix"). The section and the label
comment then say that a person at Theorem reviews the soundness when a later
review gives no blocking finding ([review.md](review.md), "The soundness of a
Rocq proof").

All of this comes before the reader runs. `.github/review/trim.py` then runs
the fresh reader: one request to the model, with no tools, that holds its
instruction, the list and the comment alone. The request uses a token of the
own federation rule of the review. The step gets that token from a new identity
token of this job, as the code of the screen gets its own. A reader that fails
fails this job, so nothing posts untrimmed. The workflow holds a screened item
as a review that did not finish, and tries it again.

The request sends no `thinking` field. For the model of the reader (`MODEL`
in `trim.py`), thinking is always on, and the effort of the request is the
main control of it. The API refuses a `thinking` field of
`{"type": "disabled"}` for this model. The request asks for the lowest effort,
`low`. The `max_tokens` of the request is 64,000. That limit covers the
thinking and the trimmed text together.

The log of the run is public, so the step writes no token in it. A token from
the exchange is no secret of GitHub, so GitHub does not hide it in the log.
Python can refuse to send a request, for example one whose token holds a line
break. The error line of `trim.py` then names the host and no part of the
header.

The step writes no text of a server in the log, with two exceptions. The first
is the error of an answer that is not 2xx to a request of the reader, when that
error ends the step. The answer comes from Anthropic (the `READER_URL` of this
step names the host `api.anthropic.com`). A refused request is one whose answer
has a 4xx status that is not 429. The reader does not send a refused request
again. It sends a request again after a 429, a 5xx or a connection failure, up
to four tries in all (`ATTEMPTS`).

All requests in one `trim.py` invocation share a monotonic deadline, counted
from its start. This includes sign-in and every part of a fix. The step has
900 seconds (`STEP_TIMEOUT`); the deadline reserves 60 (`OUTPUT_MARGIN`) for
local formatting, output and error reporting. It does not reserve time for
later workflow steps, which have their own timeouts. Each request's timeout
is the smaller of 600 seconds (`TIMEOUT`) and the time left before the
deadline. No request starts with no positive time left.

For a 429 whose `Retry-After` header is a whole nonnegative number of seconds,
the reader waits that many seconds before its next try, even when
`x-should-retry` is `false`. It waits only if at least 60 seconds
(`MIN_REQUEST_BUDGET`) will remain for the next request. Otherwise it stops
immediately. Six successful facts-review trim steps took 3, 3, 3, 5, 6 and
9 seconds, so this minimum is over six times the longest observed full trim
step. An absent or invalid `Retry-After` keeps the default waits: 2, 4 and
8 seconds. A 5xx or a connection failure uses those default waits too. No
wait may consume the time left before the deadline, and there is no wait
after the last try. Each wait is logged to standard error with its duration
and whether it came from `Retry-After` or the default. These wait lines hold
no raw header, response body or credential.

The error line of `trim.py` names these parts:

- the HTTP status and the host
- the error code of the answer, or the words `no error code`
- for a refused request, the message of the error, or the words `no message`

For a retryable failure, the line also gives the reader's reason for stopping:
the retry time is past the time left, the deadline was reached, or the tries
were spent. A 429 or a 5xx names no message of the server's error. A connection
failure names the kind of error and the host, never the text of the exception.

The message is on one line. Each control character and each
bidirectional-text mark in it becomes a space, and each `##[` becomes `## [`.
Then the message is cut to 300 characters. So no part of the message is a
command of the runner.

The second is the stop reason of an answer that stopped for a reason other
than `end_turn`, when that reason is one of `STOP_REASONS`. The reader then
gives no text, and nothing posts. The log holds no text of another server,
such as the token exchange. A sign-in that fails names the HTTP status and the
host, plus the reader's reason for stopping when the failure was retryable.

The comment has these parts, in this order:

1. the header and its markers
2. the result line
3. the trimmed text
4. the soundness section
5. each listed item that the trimmed text does not have
6. the footer
7. the review as the model wrote it, before the trim, in a collapsed block

For a pull request, the result line comes from the verdict that this step
gives (`--verdict` of `trim.py`). It does not come from the first line of the
model. For example, the soundness rule gives a review with the verdict `pass`
the line of `person`. When the trimmed text starts with the result of the
verdict word for word, that start is the result line. Else the step puts the
result line before the trimmed text.

The step reads the start of the trimmed text without its marks of emphasis,
strike-through and code (`statement` of `trim.py`). It also reads it without
HTML comments, `<code>` tags and characters that show nothing, and with each
escape and character reference as its character. Before the result, the text
can hold white space, the marks of a heading or a block quote, and then marks
of emphasis. The text must write the `.` or `:` of the result right after its
last word. So that mark is in no code span or emphasis that starts after the
words. For example, the texts `**Blocking findings.**` and
`No blocking finding. The proof holds.` start with the result line. The text
`No blocking finding*.*` does not, and the comment then states its result
twice.

The step drops the first line of the trimmed text only when that line is a
statement of a result and its paths alone (`unstated` and `ALONE` of
`trim.py`). That line must also not be the result line. Such a line holds
these parts, in this order, with spaces between them:

- up to three spaces
- the words of a result, in upper or lower case, with or without the `s` of
  a plural: "no blocking finding", "blocking finding" or "for a person at
  Theorem"
- if the line names paths: "in", "at", "of", "for" or "on", and then one path
  or more, each in a code span, with "and", "or" or a space between two of
  them. A path is words joined by `/` or `.`, and it can end in a line number
  or a range of lines after a colon (`a.v:12`, `a.v:3-5`).
- if the line ends in a mark: one run of `.`, `!`, `?`, `:` or `;`

Examples are "No blocking findings", "BLOCKING FINDINGS." and "Blocking
findings in `a.v` and `lib/B.v:12`:". The line holds no other character. So a
line stays whole when it holds a mark of emphasis, a `#`, a `>`, a list mark,
HTML, a character reference, a comma or a path outside a code span. A
character that shows nothing keeps the line whole too.

The text can end after that line. Else the next line must be blank, or a list
item that can interrupt a paragraph. An empty list item, and an ordered list
item whose number is not 1, cannot interrupt a paragraph, so then the text
stays whole. The step reads the next line as it is written, so a list mark
that a character reference writes, as `&#45;`, makes no list item there. The
drop removes the first line and the blank lines after it. So "Blocking
findings:" with a list right under it goes, and the list stays.

Every other first line stays whole. When it starts with the result line
(above), nothing comes before it, also when more text comes after the result.
Else it comes after the result line. Examples are a result in a list item,
after an HTML comment or over two lines. A result in bold or in emphasis whose
`.` or `:` comes after the bold or the emphasis is another example, also in a
block quote. So is a result that says more, as in "No blocking finding, but a
person at Theorem must check the licence.". In some of these shapes, a drop
can change how GitHub reads the rest.

So the trimmed text can state the result again, or state a result that is
false for the verdict, under the result line. When the step drops a line,
each listed item that the trimmed text then does not have comes after the
soundness section, as for each other such item.

The step writes each HTML comment of the model as text (`balanced` of
`trim.py`), so GitHub shows it. A first line that holds an HTML comment stays
whole, so the drop removes no HTML comment. For a review with no verdict, a
result after an HTML comment is still the result of the review (`stated` of
`trim.py`).

A result in a fenced or an indented code block is no sentence that the step
drops. GitHub shows it as code, so the step keeps the code block whole.

The review of an issue has no verdict, so the step gives no `--verdict`. When
the first sentence of that review states a result, the comment takes that
result. The comment then gets the result line of that result, and the step
drops another statement of a result as above. Else the comment gets no result
line, and the trimmed text stays as it is.

The model writes none of the fixed parts, and the reader never sees them. The
step first balances each text of the model (`balanced` of `trim.py`):

- none of its HTML but `<details>`, `<summary>` and `<code>` stays HTML
- no block of it holds a fixed part
- the whole review stays in its block

It reads each text as GitHub's renderer does (CommonMark and GFM). A table is
no paragraph, so a list item after it starts a list. A paragraph of link
reference definitions alone makes no heading of the `===` or `---` line under
it. A line that holds only a `<code>` or a `</code>`, and then spaces, tabs or
form feeds, starts an HTML block on GitHub. The step shows such a tag as text.

The end of a list item or a block quote closes each `<details>`, `<summary>`
and `<code>` in it. So does the end of a heading. A tag in the address or the
title of a link, or in an image, is text. In the collapsed block, a `<details>`
or a `<summary>` that GitHub closed or shows as text gets no end tag. Such an
end tag would close the block itself.

The HTML parser of GitHub keeps a `<code>` open after the end of the element
that holds it. The parser opens that `<code>` again in the next text, so each
`<code>` gets its end tag, in the collapsed block too. An end tag of a `<code>`
closes no `<details>`. An end tag of a `<code>` also keeps each `<details>` and
`<summary>` in the `<code>` open, so each of them gets its end tag. An end tag
of a `<details>` or a `<summary>` that is not in an HTML block becomes text.

The parser keeps at most three `<code>` in its list of active formatting
elements. A fourth, also the `<code>` of a code span or a code block, removes
the oldest from that list. When that oldest `<code>` is outside a paragraph, no
end tag closes it, and each part of the comment after it is in it. So the step
shows a `<code>` of a text as text when two `<code>` of that text are already
in the list (`ACTIVE` of `trim.py`).

A listed item counts as in the trimmed text only when the text, as GitHub
shows it, has the item's file and line together. A link reference definition
does not count, since GitHub does not show it. The address of a link does not
count, and no part of an image counts. GitHub shows the text of a link alone,
and no text of an image.

The step then makes the whole comment unable to notify anyone, to link another
issue or pull request, or to link or load anything outside github.com (`inert`
of `trim.py`). The three Rocq issues of the soundness section are among those
links.

The summary of the run gets the comment before the trim, the list, and the
soundness section with more lines. `rules.py soundness` writes both sections at
once, and the section of the summary keeps under the limit of GitHub for a
summary. The state that the label of an outside item ends in comes from the
verdict (`state` of `rules.py`).

The step writes the comment itself (the output `body`) as its last output,
after the state and the verdict. Once that output is set, the verdict is final.
A later step of this job that fails, such as the fix, does not stop the review
from posting. Nor does a cancel of this job, when GitHub gives the outputs of
the cancelled job ("When the post job runs").

### The answer, as it is posted

This is the third step for the answer: one request to the fresh reader, as for
a review, which only trims the answer. The answer has its marker (the comment
that it answers), a fixed line, the trimmed text and the footer. The step makes
it inert, as it does a review. An action `none` posts nothing. A refusal that
the reader writes in its text is no hold: that text is the trimmed text.

A reader that fails fails this job, as for a review, so nothing posts
untrimmed. These are failures of the reader (`trim.py`): an error, a refusal of
the API, an answer that the API cut, an answer that is longer than the answer
that it trims, or an answer of another model. The workflow holds a screened
item as an answer that did not finish, and tries it again.

### The draft, as the fresh reader leaves it

This is the third step for the draft: one request to the fresh reader
(`trim.py draft`). Its call holds the rules of the draft,
[review-answer.md](review-answer.md), and the write-to-maintainer copy beside
the draft. The reader trims the draft, or it refuses the draft and gives its
reason. `trim.py` sends the reader no draft without a word in it.

What the reader gives becomes the one file of the artifact of the draft, in the
temporary directory of the runner ([review-answer.md](review-answer.md), "The
issue draft", gives its lines). After the line `---` comes the draft as the
reader trimmed it, or as the model wrote it when the reader refused it. A
person at Theorem reads that file, and the author of an issue can steer the
text of the model. So the step first takes out each control character but tab
and newline, and each bidirectional-text control.

No output, summary or log line of this job holds the draft, the refused draft
or the reason. A reader that fails fails this job, so nothing is uploaded. The
workflow holds a screened issue as a review that did not finish, and tries it
again.

### Upload the draft as an artifact of the run

The artifact of the draft, `issue-draft-<issue>`, takes the place of a private
store. The OSS Verify controller lists the artifacts of that name with its own
read-only token. Any run of any workflow can upload an artifact of that name.
A run for a pull request from a fork can upload one too. So the controller
copies only the newest artifact whose run is a run of
`.github/workflows/review.yml` on `main` with the event `issues` or
`workflow_dispatch`. It copies that draft into its
request to a person at Theorem, who approves the text of a reply. Anyone who
can read the public repository can download the artifact. That is acceptable:
the workflow makes the draft only from the public issue and the public rules
files, and no text posts until a person at Theorem approves it.

GitHub keeps the artifact 30 days. The controller copies it at its next wake,
and 30 days leave room for a controller that is down or behind. After the
copy, the request of the controller holds the text. When this job runs again
in the same run, its artifact replaces the earlier one (`overwrite`).

### Whether the soundness rule takes the pull request

The step finds whether "The soundness of a Rocq proof" ([review.md](review.md))
takes this outside pull request: `rocq.json` names a changed file, as for the
soundness section of the review. The gather job wrote `rocq.json` from each
changed path. The label job then adds to the text of the state of a blocking
finding (`fix`, `change`) that a person at Theorem reviews the soundness when
the review gives no blocking finding. It does so for a review, and for an
answer that starts the fix. The step of the comment also says whether its
comment holds the soundness section, and the output `soundness` of the job
reads that too. So a review job that failed after its comment, before this
step completed, still gives the label of the soundness rule.

### Whether a fix runs

The step finds whether the fix runs ([review-answer.md](review-answer.md),
"The fix"). The fix runs for an outside pull request that is not on
`HANDS_OFF`, after one of these:

- a review whose verdict is `blocking`. The step of the comment gives that
  verdict only when the list holds a change that is not optional.
- an answer whose action is `fix`

No fix runs in these cases:

- The author said that they will make the change (`will_fix` of the review or
  of the answer). The state is `will-fix`.
- 2 fix reviews since the last own push of the author did not make the review
  pass. The step counts them by `fixes` of `rules.py`, from the history of the
  head and the reviews of the pull request, as the API gives them. The state is
  `fix-stop`.
- The fix of this head posted already: a review of `github-actions[bot]` that
  starts with `<!-- review-fix <head> -->`. An answer that asks for the fix
  again, or a run of the head again, finds it. The state is `fix`, as the post
  job gives it when it posts one.

Else the step writes what the fix is for into `.review/fix.json`, which the Fix
step reads: the comment, the verdict and the list of the review, or the comment
of the author and the answer. The verdict of the review is the one that
`rules.py verdict` gives for the model's verdict and list.

### The fix, as it is posted

Code keeps the suggestions whose lines are right-side lines of one hunk of
`.review/pr.diff`. It gives each other suggestion, with its file and lines, for
the author to make by hand (`suggestions` of `rules.py`). The fresh reader
trims the summary and each `why`, one request each. It never reads the lines of
a suggestion, which post byte for byte (`trim.py fix`).

The review holds, in this order:

- its marker (the head), a fixed line and the trimmed summary
- each suggestion off the diff, with its replacement in a code block (none for
  a deletion)
- the footer
- one comment for each suggestion on the diff.

With no suggestion on the diff, no fix posts, and the state is `change`: the
review names the change. When the fix or this step fails, the review still posts
with no fix and the state `change`, as with no suggestion on the diff. So does a
cancel of the job when GitHub gives its outputs ("When the post job runs").

## The post job

The post job posts what the run decided, and holds no model. It posts one of
these:

- the review, when `POST_REVIEW` says so. It replaces the review comment that
  it posted before, and takes the label `review-held` off.
- the answer, once for each comment
- the fix, as one review of suggested changes. The fix is never a commit, and
  never a push: the token of this job can write no content.
- the approved reply to an outside issue, byte for byte and once
- the request to resolve a merge conflict

It decides the label of an outside item ([review.md](review.md), "Labels"),
which the label job sets with its label comment. It decides from the verdict of
the posted review, the fix, the answer, the draft, the reply or the conflict.
The draft of a reply never posts: for a draft, this job decides the label
alone.

For the task `approve`, after the screen passed the pull request, the job
approves each run of that pull request at the head that GitHub holds
(`action_required`), with the token of the OSS Verify App. It approves no run
of another pull request at that commit, and no run that a label of the
workflow's own accounts made.

It approves no run when the gather job counts a change under `.github/`, also
for a list of 3000 files or a diff of more than 3000 paths ("The approval of
held runs"). It also approves no run while the OSS Verify App has no key. A person
at Theorem with write access then approves those runs.

For the catch-up of a pull request whose head has no review, the job closes the
pull request and opens it again, so that GitHub starts its `pr` run.

For the head of a pull request whose review it posted, and for the task
`relabel`, the job decides by [review.md](review.md), "Theorem's import". That
section also gives when a later run withdraws an approval, and the comment of
a withdrawal. The section "The comment of a withdrawal" below tells how the
workflow posts, writes again and deletes that comment.

The job reads the changed files and the `.github/CODEOWNERS` of `main` from
the API itself, whatever the review says. It reads the paths of the import
from the repository variable `REPO_PAIRS_IMPORT_PATHS`. It reads the check
runs with its own token (`checks: read`), and each read of the check runs of
the head reads all of them (`filter=all`). Only the token of the App writes
them.

A run posts no review, and records no approval, when a word of another run
outranks its own word. "The order of the words on a head" gives that order.
When that word is a hold or a mark of a run that shows a label, the run gives
the state `screen`.

For a hold, while the label comment shows the state `screen` and names that
head, the job also withdraws. It withdraws each approval of that head by the
App whose read is not newer than its own. For a mark, or for a hold while the
label comment does not show that state of that head, the job withdraws
nothing. The run of that word withdraws the approvals of its own read. Its mark
stays while that withdrawal is not complete.

Each step refuses an item of `HANDS_OFF` again, except the step that posts the
review, in a run by hand of the task `review` or `rescreen`. That step gives
such an item no state, so no label and no decision follow.

A post job that fails, or that GitHub cancels by its timeout, ends in the hold
job. No test shows whether a post job that GitHub cancels because the queue of
its group is full ends there too ("A writer job that GitHub cancels"). The hold
job holds an outside item with a hold that the rescreen pass tries again: the
pass re-runs the failed jobs of this run, this job among them. Each such post job
counts one try, but after the own sign-in of an approval as the App. At
`REVIEW_TRIES` tries, a person at Theorem starts it again ("What counts as a
try"). These are the exceptions, and each of their holds waits on a person at
Theorem:

- A catch-up that closed its pull request and could not open it again (the
  output `closed`). The person opens the pull request again.
- The post job of a review by hand with no screen whose review job failed, or
  that GitHub cancelled, after its final verdict ("When the post job runs"). A
  re-run of its run would run that review again. The person starts the work
  again.

The post job of a review of a writer's or of an unknown author's pull request
withdraws first (`FIRST`). So does the post job of a review of an outsider's
pull request that gives a person verdict or a blocking finding. So does the
post job of an answer that starts the fix or stops it.

The first step of such a job makes a token of the App. The next step changes
each approval of an outsider from a read at or before the read of this run to
`neutral`. That change is the first write of the job, before the review or
the answer posts, before a label changes and before the approval of held
runs. The word of such a run withdraws those approvals.

That step can change each such approval, or find none. Either way, a later
step that fails, or that GitHub cancels, leaves no such approval at the head
that the import reads. When GitHub refuses a change, the job posts a comment
of a withdrawal and stops before it posts the review or the answer. The hold
job then holds the item.

The read of the check runs can fail. The step can also find an approval but
have no token of the App. In both cases, it changes nothing and gives a
warning, and the later steps withdraw as in another run ("Code notes: post",
first).

The post job of an item of `HANDS_OFF` does not withdraw first. This includes
a release pull request that a run by hand reviews (the output `hands_off` of
the trust job). Such a run writes nothing but its review comment.

Each other step that needs the OSS Verify App comes after each step that
posts. The steps that post are the review, the answer, the fix, the approved
reply and the request to resolve a merge conflict. These are the other steps
that need the App:

- the two other token steps of the App
- the approval of the held runs
- the close and the reopen of a catch-up
- the check run of Theorem's import and its withdrawal

So the App stops a post only when GitHub refuses a change of the first
withdrawal. The decision on Theorem's import needs no App: it reads the
check runs with the token of this job. It gives its state and its marker lines
to the label job also when a call of the App fails.

While the environment `post` has no key of the App (`APP_KEY_SET`), the steps
that need the App do not run. The step "Say in the run's summary that the OSS
Verify App has no key" writes one line, and the job ends with success, so no
hold follows. The step of the approval still runs then, with the token of this
job, and approves no run. A head whose runs GitHub holds gets the state
`runs-app`, so that a person at Theorem approves those runs
([review.md](review.md), "Labels").

When the App has its key and only a call of the App fails, the step of that
call writes the output `app` (`record` or `withdraw`) before it fails. The hold
job then keeps the state that this job decided, and it adds one line for that
call to its hold comment.

The step of the withdrawal also writes the output `unwithdrawn` when it fails
from its first write or read to its last change. The job output `unwithdrawn`
is also `true` when GitHub cancels that step, at any time while it runs ("Code
notes: post", unwithdrawn). With `unwithdrawn` and no `app`, the hold job gives
the hold of a post job that did not finish, with no line of a call. That hold
ends in `held` while the rescreen pass tries it again. Else it ends in
`stopped`, or in the state that asks the author for a step ("The hold job").

The post job of the review of a pull request of a writer or of an unknown
author can also fail at a later step, or GitHub can cancel it there. Examples
are a failed read of the import step and a failed post of the review. The
word of that review withdraws each approval of an outsider from a read at or
before the read of this run. The first withdrawal changed each such approval
already, but not when its read failed or it had no token of the App. So
attempt 1 of such a run gives the same hold, also after `unwithdrawn`, and
reads nothing first. A re-run of its failed jobs
first reads what is left of that withdrawal: such an approval or a comment of
a withdrawal of the head. While either stands, or when a read fails, it gives
the same hold. When neither stands, the re-run settles its own hold once each
older run of the item completed ("Code notes: hold", `left` and `older`). It
settles only a hold of kind `post`. A hold with no next try, as at
`REVIEW_TRIES` tries, has no kind. So a re-run by hand after such a hold
deletes nothing, and the item stays held for a person at Theorem.

After a hold of the screen of this run, each of these holds stays the screen's
hold, in the state `screen`. When a maintainer asked for that screen in a run
by hand, the post job decided no state. So the item gets `held`, and at
`REVIEW_TRIES` tries `stopped`. The rescreen pass tries each of these holds
again, as for any other post job that did not finish.

After a screen whose sign-in failed, the hold is the hold of that sign-in. An
earlier screen's hold of the same head can stay in place of each of these
holds ("Code notes: hold", `screen_held`). When it stays with no line of a
call, the rescreen pass does not try the post job of this run again.

The post job and the two jobs of the withdrawal ("The withdraw job") are in
the environment `post`. Only a job of `review.yml` on `main` can enter it.
These jobs read the secret of that environment,
`OSS_VERIFY_APP_PRIVATE_KEY`: the key of the OSS Verify App, whose id is
`OSS_VERIFY_APP_ID`. In the post job, only the three steps that make a token
of the App get the key. The `env` of the job, `APP_KEY_SET`, reads only
whether the key is set, as `true` or `false`. The key gives a token of the App
for this repository alone, in the run that needs one. The token has these
permissions:

- `checks` and `pull-requests: write`, for the step "The OSS Verify App's
  token"
- `checks: write` alone, for the first withdrawal
- `actions: write` and `pull-requests: read`, for the approval of held runs

The job holds no model, and checks out only `.github/review` of `main`, for
`rules.py`.

### When the post job runs

The implicit `success()` of GitHub skips a job with a skipped ancestor:

- the run of a writer skips the screen job
- a run for a merge conflict skips each job but this one
- a relabel skips each job but the working job and this one
- the catch-up of a head with no review, and a reply, skip each job but this
  one

An approval runs no review. It approves runs only after the `clean` verdict of
the screen. A screen that failed or was cancelled approves nothing: the hold
job holds the item. An approval of a diff of more than 3000 paths runs no
screen: its gather job keeps no data and gives the count 1 ("The gather job").
This job then runs with the screen skipped. When its step of the approval
runs, that step reads the count 1 and approves no run.

A screen that held the head of a pull request, or whose job failed, in a run of
the task `review`, `rescreen`, `answer` or `approve`, runs no review either.
This is the case before the last of the `if`. The hold job says that the
screen did not pass the item. While the App has its key, this job then runs
three steps:

- the checkout of `.github/review` of `main`, for `rules.py`
- the step "The OSS Verify App's token"
- the step that withdraws the approval of that head for Theorem's import by
  the App, when the head has one, whatever the kind of the author. The table of
  `.github/review/rules.py` says so: a rule that holds back reads each kind
  alike.

That last step reads the check runs of the head, the comments of
`github-actions[bot]` on the item, and the jobs of this run after a screen job
that failed. It can post the comment of a withdrawal, or write it again ("The
comment of a withdrawal"), but it deletes no such comment: the hold job deletes
it after it writes the hold comment of the screen. A screen that could not
sign in judged nothing, and withdraws nothing. The step reads nothing of the
text of the pull request, and nothing of the screen but whether it held the
head or failed (`SCREEN_HELD`). The hold job still holds the item. A pull
request of `HANDS_OFF` gets none of these steps, because it has no such
approval.

The `env` value `SCREEN_HELD` is `true` when this job runs after such a
screen. That is a run of the task `review`, `rescreen` or `answer` with a
screen of its own (the route `screen`) that reaches this job with no review
job that succeeded and no final verdict (below). It is also a run of the task
`approve` whose screen ran and did not pass the pull request. With no screen (a
diff of more than 3000 paths), the value is `false`. The value reads nothing
of the screen but its result and its verdict, as the `if` of the job does.

The comment step of a review or a rescreen writes the comment as it is posted
(the output `body` of the review job) as its last output. So the verdict is
final once that output is set. Steps can still fail after it: the step of the
soundness rule, the step "Whether a fix runs", the fix, and the step "The fix,
as it is posted". GitHub can also cancel the job then, by its timeout or for a
newer review of the item in its group. This is the last case of the `if`, on
either route. The `env` value `FINAL` is then `true`, as after a review job
that succeeded, and this job runs as after such a job:

- The step that posts the review posts that review with its state.
- No fix posts. The output `fix` of such a job is empty, and the step that
  posts the fix needs a review job that succeeded. The state is that of a
  review whose fix posted nothing: `change` for a blocking finding, or the
  state that the step "Whether a fix runs" gave.
- The steps of Theorem's import and of its withdrawal run as for each posted
  review. So a later relabel, review by hand or rescreen reads the posted
  verdict, and no later run records an approval from an older review that
  passed.

The hold job holds no such review job. When this job does not finish, the hold
job holds it as each post job that did not finish ("The hold job"). When
GitHub cancelled the review job for a newer review of the item, that newer
review posts its own review later.

A review job with no final verdict posts nothing and withdraws nothing, and
this job does not run after it. That is a review job that failed before the
comment step wrote its comment, or that GitHub cancelled before that. GitHub
may give a cancelled job no outputs at all: such a job has no final verdict
either. An approval of the head then stays until a later run withdraws it.

### What the post job reads in the write group

The post job runs in the write group of the item ("The write group"). These
steps read there again what an earlier post job of the item wrote:

- The step "Post the approved reply" reads the comments of the issue. It posts
  nothing while a reply of this workflow is newer than each comment of another
  account. So the approved reply posts once.
- The step "Ask the author to resolve the merge conflict" reads the comments
  of the pull request. So the request posts once at each head.
- The step "Approve the held runs of the head" reads the runs that GitHub
  holds at the head. A run that an earlier post job approved is no longer
  held, so the step does not approve it again.
- The step "Post the fix as suggested changes" reads the count again. So two
  runs of one head (the run of a review and the run of an answer) post at most
  the fixes that the count allows.

A run of `rescreen.yml` with a number and a run with no number can run at the
same time. Each of them can start a run of the task `conflict` or `approve` for
one head. The post jobs of two such runs run one at a time in the group.

### The permissions and outputs of the post job

The permissions of the job:

- `contents: read`, for `.github/review` and `.github/CODEOWNERS` of `main`
  ([review.md](review.md), "Theorem's import")
- `checks: read`, for the check runs of the App on the head. The decision on
  Theorem's import and the withdrawal of an approval read them with the token
  of this job. This token can write no check run: only the token of the App
  can.
- `actions: read`, for the held runs of a head. The step "Approve the held
  runs of the head" reads them with the token of this job while the OSS Verify
  App has no key. This token can approve no run: only the token of the App
  can.
- `issues: write`, for the comments that this job posts, edits or deletes on
  the item, and for the label `review-held` that it takes off
- `pull-requests: write`, for the fix, which posts as a review of suggested
  changes

The output `state` is the label of the state that the steps of this job found,
which the label job sets. It is one of these:

- the approved reply posted, with the marker line of its comment
- the merge conflict
- the held runs of a head that this job does not approve, with the marker line
  of that head. A person at Theorem approves those runs. This job gives this
  state in these cases:
  - the pull request changes a file under `.github/` at that head
  - GitHub lists 3000 files of the pull request, or its diff has more than
    3000 paths ("The approval of held runs")
  - the OSS Verify App has no key
- the decision on Theorem's import, with its marker line. It takes into account
  the state of the posted review (`person`, `owner`, `change`, `decide`,
  `will-fix`, `fix-stop` or `fix`) or the state of the posted fix, with its
  marker line and the line of its time.
- for a relabel, the state `withdrawn` of the step of the withdrawal in place
  of the state of that decision ("The comment of a withdrawal")
- the posted fix
- the state of the answer
- the state of the posted review
- the draft, which the review job uploaded and which never posts

An answer to a comment that asked nothing gives the label comment the marker
line of that comment, with its state as it is when the answer sets none. After
a run by hand whose head the screen of another run held, the state is `screen`
(the step that posts the review).

Other outputs:

- `from`: the line of the review state that the decision on Theorem's import
  took, `<!-- repo-pairs-import-from <head> <state> -->`. The word `screened`
  comes after the state when a screen passed the head. The label comment keeps
  the line. A relabel of that head decides again from that state, and as a
  screened head, as a new review does.
- `app`: the call of the OSS Verify App that failed, when the App has its key.
  It is `record` (the check run of Theorem's import) or `withdraw` (the
  conclusion `neutral` of an approval). The step of the withdrawal and the
  first withdrawal of `FIRST` can write `withdraw`. The step of that call
  writes it just before it fails, so a failure of any other step leaves it
  empty. The hold job then keeps the state that this job decided. It adds to
  its hold comment the line that says which call did not complete.
- `unwithdrawn`: `true` when the step of the withdrawal failed or was
  cancelled after its first write or read of a withdrawal and before its last
  change. A failed read of the check runs is such a failure. The step writes
  it, and the job output also reads the outcome `cancelled` of the step. The
  hold job holds the item of any author for it, as for a failed post job of an
  outsider's item. The hold comment adds no line for it ("Code notes: post",
  unwithdrawn).
- `withdrawn`: the head whose withdrawal completed. No check run of the App
  approves that head any more. The step of the withdrawal deleted each comment
  of that withdrawal, or left it by the rule of "The comment of a withdrawal".
  The hold job reads it. After the screen of this run, the hold job deletes
  each comment of that withdrawal once it writes the hold comment.
- `read`: when this run read the head, the time of the gather job. The label
  job orders its state by it ("The order of the words on a head"). When this
  job does not run, the label job reads the output `read` of the gather job.
- `marker` and `stamp`: the marker lines of the state. `stamp` is the second
  one: the time of the decision of the import step, or the line
  `review-runs-large` of the approval.
- `owners`: the line of the code owners whose approval the state of the
  decision names (`owner`, `owner-import`, `person-owner-import`). The label
  comment keeps it, and its text names them. It is empty for each other state.
- `soundness`: `true` when "The soundness of a Rocq proof" takes the pull
  request (the output `soundness` of the review job). The label job then adds
  the review of the soundness to the text of a blocking finding (`fix`,
  `change`).
- `back`: `true` when the state is one given back: the state of an answer or
  of a relabel, which decided no state of its own.
- `moved`: `true` when the import step found the pull request closed, or moved
  on from the head. The label job of this run then writes nothing, and the run
  of the new head sets the label.
- `withdrew`: `true` when the step of the withdrawal, or the first withdrawal
  of `FIRST`, changed a check run of the head. For a run of a writer or of an
  unknown author, the label job can then write the state `import` in place of
  `approved`. A relabel does not ("Set the label and the label comment").
- `approval`: the newest time of the line `<!-- review-read <time> -->` of
  the check runs that the step of the withdrawal, or the first withdrawal,
  changed. The first withdrawal sets it for every author. The step of the
  withdrawal sets it only for a run of a writer or of an unknown author. It is
  empty when no such check run has the line, or when the read of the check
  runs fails. The label job writes that time into the label comment of the
  state `import` ("The label comment").
- `closed`: `true` when the step of a catch-up closed the pull request and did
  not open it again. The hold job then says that a person at Theorem opens it
  again, and holds nothing that the rescreen pass tries again.
- `reopen`: `true` when the step of a catch-up that closes and reopens the
  pull request ran, which needs the key of the OSS Verify App. The label job
  then records the catch-up of the head (`<!-- review-catchup <head> -->`).
  With no key, the step does not run, and the rescreen pass catches the head
  up later.
- `checks`: the checks of the request on a draft, which the label comment
  says (`CHECKS`).

The values of the `env` of the job:

- `AUTHOR_KIND` and `TASK`: the cell of the table of `rules.py` that the
  steps that approve, record or withdraw read. They are the kind of the author
  and the route (the task).
- `SETTLES_OWN`: whether the task of this run settles the hold of its own work
  ("Take the label review-held off"). It is `true` after a review job that
  succeeded, or that ended with a final verdict (`FINAL`), and for the
  approved reply. It is `false` for an answer that is not tried again.
- `SCREEN_HELD`: `true` when this job runs after a screen of this run that
  held the head, or whose job failed ("When the post job runs"). A review job
  that failed after a final verdict ran after a screen that passed the head.
  The value is `false` for an approval whose screen was skipped.
- `FINAL`: `true` when the review job ended with the comment of a review or a
  rescreen, as it is posted (its output `body`). Its verdict is then final,
  whatever the result of the job ("When the post job runs").
- `FIRST`: `true` for the post job of a run of a pull request in these cases:
  - a review or a rescreen of a pull request of a writer or of an unknown
    author
  - a review or a rescreen of an outsider's pull request that does not pass:
    the states `person`, `owner`, `change`, `will-fix`, `fix-stop` and `fix`
  - an answer that starts the fix or stops it: the review job gives a fix, or
    a state (`change`, `will-fix`, `fix-stop` or `fix`). Only an outsider's
    item gets an answer.

  A review or a rescreen must end with its comment (`body`). The first two
  steps also need the key of the App. The word of such a run withdraws each
  approval of an outsider from a read at or before its own read. So the first
  two steps of the job withdraw those approvals before any other write ("Code
  notes: post", first). `FIRST` is `false` when the output `hands_off` of the
  trust job is `true`: for an item of `HANDS_OFF`, and for a release pull
  request that a run by hand reviews. Such a run writes nothing but its review
  comment.
- `SCREEN_FAILED`: `true` when the screen job failed. The step of the
  withdrawal then reads whether its sign-in failed, which judges nothing. The
  value reads nothing of the screen but its result.
- `APP_KEY_SET`: `true` when the environment `post` holds the key of the OSS
  Verify App, else `false`, never the key. While it is `false`, the steps
  that need the App do not run ("The post job").

### Post the review, or replace the one posted before

The step also gives the state that the label of an outside item ends in, from
the verdict of the review (the state of the review job), for the label job.
The exception is a pull request that moved on from the reviewed head: the
newer run of that head sets the state. Then the step gives the output `moved`
instead, so that the step of Theorem's import still withdraws an approval of
the old head that this review does not meet.

An item of `HANDS_OFF` gets its review posted only in a run by hand whose task,
as the trust job gives it, is `review` or `rescreen`, and it gets no state. A
run by hand is the run of a person or of an App: the dispatch of
`github-actions[bot]` is the dispatch of the rescreen pass.

Before it posts, the step reads the words on the head ("The order of the words
on a head"). It asks for the newest word of another run that outranks the
review of this run. The time of this review is the time of its line
`<!-- review-read <time> -->`. Else it is the time when the gather job read the
head (`READ`). With neither, the review counts at no time against a hold or a
mark, so it gives way. Against a review, it counts from the start of the run.

The step looks at the words of each run. It reads the newest label comment,
but it does not count that comment as a word. From that comment, it decides
whether a hold comment that names no head counts, and whether it gives the
output `bare` (below).

When such a word is there, the step gives way. It posts no review, and it
writes one line in its log and in the summary of the run. It gives the output
`newer`, so no fix posts. The import step records no check run over that word
either: it reads the words again before a record. The word decides what else
the step gives:

- A hold or a mark of a run that shows a label: the state `screen` and the
  output `held`. So no decision on Theorem's import follows, no fix posts, and
  no hold is settled. The step of the withdrawal then does as follows
  ("Withdraw the approval for Theorem's import when a later run does not
  approve the head"):
  - For a hold while the label comment shows the state `screen` and names the
    head, it withdraws. It changes an approval of that head by the App only
    when its read is not newer than the read of this run.
  - For a mark, the step that posts the review also gives the output `bare`.
    It does the same for a hold while the label comment shows no state `screen`
    of the head. Then the step of the withdrawal withdraws nothing. The run of
    that word withdraws the approvals of its own read. Its mark stays while
    that withdrawal is not complete.
- A review, or the word of a run that shows no label: the state of this review,
  as for each review. The import step decides the state of this run without a
  record, and the label job reads the words again.

The step writes the line `<!-- review-author <kind> -->` into the header of the
review of a run that shows no label. For such a run, `AUTHOR_KIND` is `writer`
or `unknown`. Into the header of each review of a pull request, it writes the
line `<!-- review-run <run> -->` with the id of this run. So no job of this run
gives way to this review.

The step uses `jq` alone, because the post job checks out `rules.py` after
this step. It holds the same jq program as the hold job (the block `words`).
`rules.py` holds the same rule in the function `newer_word`. No other writer
job runs between the steps of one post job ("The write group"). But the import
step reads the words again, as a second guard. The label job runs after jobs
of other runs can write, so it reads them again too.

### Take the label review-held off

A review replaces the hold of the review: the request of a maintainer, or a
later push that the screen passed. The uploaded draft of the reply to an
issue, and the approved reply, also replace it. A hold of the review whose run
read the item at the read of this run or later stays, unless this run wrote
that hold. A newer event of the issue or the pull
request can have been held. That hold stays also when the pull request left
the head that this run read. The read of a hold is its line
`<!-- review-read <time> -->`, else its last edit. The read of this run is
the read of the gather job (`READ`), else the start of its trust job. A run
whose failed jobs ran again (the re-run of the rescreen pass) settles its own
hold.

While such a hold of a later read stands, the step settles no hold of its
task, also no hold of an older read. A screen's hold of the head now that the
step keeps (below) does not count as such a hold, also when its read is
later. Else the step settles each hold of its task, also one whose comment
came after the start of this run.

An answer replaces only the hold of an answer, when the workflow tries it again
(a dispatch of the rescreen pass).

The head of this run (`HEAD`) is the first of these that it has:

- the head of its review
- the head that its gather job read, for a run with no review, such as an
  answer
- the head that its trust job read, for a run with no review and no gather
  job, such as a relabel

The first withdrawal of the post job reads the same head. In a hold, the hold
job writes the head of the gather job, else of the trust job (`HELD_HEAD`). So
a run with no review reads the head that its hold names. A run that read no
head, such as the answer to an issue, has no `HEAD`.

When this run has a `HEAD`, the step reads the head of the pull request now.
It compares the head of each hold with that head, not with `HEAD`. So the
step also settles a hold of its task when the pull request has left `HEAD`.
In that case, it keeps each hold of the head now (below).

The step deletes the hold comment that it settles, so that the rescreen pass
does not try that work again. It takes the label `review-held` off only when no
hold comment of the other task is left: that hold waits for its own next try,
or for a person.

These lines of a hold comment name the head that the run of the hold read,
and the step reads that head from them:

- the marker of a hold that the rescreen pass tries again, of the kind
  `limit`, `cap`, `transient`, `signin` or `post`:
  `<!-- review-held-<kind> <run> <tries> <by> <head> -->` ("The hold job")
- a screen's hold: `<!-- review-screen-held <head> -->`
- a hold with no marker and no line `review-screen-held`, such as a post hold
  with no next try: `<!-- review-hold-head <head> -->`

In a marker and in the line `review-hold-head`, `<head>` is `-` when the run
read no head. A hold of an issue gets no line `review-hold-head`. When a hold
has more than one of these lines, each of them names the same head ("Code
notes: post", `held`).

The step can delete a hold of a head that the pull request left. That head
can be `HEAD`. Before the step deletes such a hold, it withdraws each approval
of that head (`old`, "Code notes: post"). The head can come back, and then
that approval would match again. A hold goes with no such withdrawal in these
cases:

- The hold names the head of the pull request now.
- The hold names the head `-`. Its run read no head, so that run has no
  approval to withdraw.
- This run read no head (`HEAD` is empty).

Two kinds of run keep some holds that this list would delete with no
withdrawal:

- A run whose `HEAD` is not the head now keeps each hold of the head now, of
  each kind. Its word is about another head, so it neither withdraws for that
  hold nor deletes it.
- An answer can keep a hold of another run in the cases of this list. It
  keeps the hold while an App approval of the head of that hold stands at
  `success`. It also keeps it when it cannot read the check runs of that
  head, or when the hold names no head of its run. It reads the check runs
  with the query of `old`, so it counts only an approval from a read at or
  before its own read. When no such approval stands, it deletes the hold. It
  also deletes a hold that names `-`. A hold counts as the hold of another run
  when its marker has no `<by>`, or when it has no marker.

One rule decides each hold. A run deletes a hold only in these three cases,
and every other hold stays:

1. After the writes of this run, no App approval of the head of the hold
   stands at `success`. The step counts only an approval whose own line
   `review-read` names a time at or before the read of this run, and an
   approval with no such line. None stood, or this run withdrew it.
2. This run is a review or a rescreen that read the head of the hold itself,
   later than the run of the hold read it. So the word of this run decides
   that head.
3. This run wrote the hold: `<by>` of its marker names this run. The hold
   names the head that this run read, and that head is the head of the pull
   request now. No earlier step of the post job failed (below).

The `if` of this step has no status function, such as `always()`. So the step
runs only when no earlier step of the post job failed. The two token steps
before it have `continue-on-error`, so their
conclusion is `success` also when the mint fails. When the mint of the first
write fails, the first withdrawal has no token. It leaves its work to the
later withdrawal, a step after the settle step. That step uses the token of
the step "The OSS Verify App's token". When it has no token, it fails, so the
post job fails, and the hold job holds the item again.

The step changes an approval with a token of the App. It uses the token of
the step "The OSS Verify App's token for the first write" when that step gave
one. Else the step "Find a hold of an older head whose approval stands" runs
before it (`owed`, "Code notes: post"). That step looks for a hold of the task
of this run that names a head that the pull request left. It also reads
whether the App approves that head. When it finds such an approval, the next
step makes the token: "The OSS Verify App's token for a hold of an older
head". It also does so when one of the reads fails. When each read succeeds
and finds no such approval, the next step makes no token.

The step keeps a hold and the label `review-held` when it cannot read the
check runs of the head of that hold. It also keeps them when an approval
that it must withdraw stands and it has no token of the App. It keeps them
too when GitHub refuses a change. Its warning says why. An answer that keeps
the hold of another run also writes a warning that says why. A later run
can settle the hold when it runs this step again. For a hold of a review,
that run is a later review of the pull request. For a hold of an answer, it
is the answer that the workflow tries again (a dispatch of the rescreen pass).
The rescreen pass also runs a hold with a next try again
([review.md](review.md), "The rescreen pass"). For a hold of the kind
`transient`, `signin` or `post`, the pass does not run it again when the last
attempt of its run succeeded. An example is a re-run that kept its own hold.
A hold that no later run settles stays until a person at Theorem settles it.

A run that read a head (`HEAD` is not empty) also keeps a hold that names no
head of its run. It keeps the label too. Such a hold has a line `review-read`,
no marker of a kind and none of the three head lines above. The step cannot
withdraw an approval of a head that it does not know. Its warning says so.

On a pull request, only a hold that the workflow wrote before it had the line
`review-hold-head` names no head of its run. Each later run that read a head
keeps such a hold too. A person at Theorem settles it, or a later hold of the
same task can replace the comment.

When the step keeps a hold because its withdrawal did not complete, or
because the hold names no head of its run, its warning names that hold comment
and the reason. So does the warning of an answer that keeps the hold of
another run. The step can keep a hold of the head now because this run read
another head. Then a line of the log names that hold comment and the reason.
Three other parts of the step can keep such a hold before that line:

- the check of the time of the newest hold
- a run that settles its own holds only (`MINE_ONLY`)
- the keep of a screen's hold of the head now, whose line names no hold
  comment

When a hold of the other task also stays, the last line in the log of the
step says that the hold of the other task waits. When only holds of its own
task stay, the last line says why the label stays:

- A hold stays, because the withdrawal for that hold did not complete.
- A hold stays, because that hold names no head that its run read.
- A hold stays, because it names the head now, and this run read another
  head.
- A hold comment that this run did not mark as its own stays, because of the
  reason in the warning. That reason is one of these:
  - An App approval of the head of the hold stands.
  - The check runs of that head could not be read.
  - The hold names no head that its run read.
- Another hold of its task waits for its own next try, or for a person.

A re-run of the failed jobs of this run is an attempt after the first. It runs
the step for any task, because the hold job of an earlier attempt held the
item when this job failed or was cancelled (the hold of kind `post`). A task
that settles no hold of its work then settles the hold that this run wrote,
and no other (`MINE_ONLY`). Such a task has `SETTLES_OWN` set to `false`: an
answer that is not tried again, an approval, a request to resolve a merge
conflict, a relabel, or a catch-up.

The step settles nothing in these cases:

- after a screen that held the head (`SCREEN_HELD`). The hold job of this
  attempt writes the hold of the screen again, in place of the newest hold
  comment of the review. A hold of kind `post` is among those comments.
- after a run that gave way to a hold or a mark of a later read. That is the
  output `held` of the step that posts the review. That hold stays.
- when the pull request has left `HEAD` and no hold of the task of this run
  is left for the step to settle. A newer push can have been held since, so
  the label stays.

A screen's hold of the head stays too. Its line is
`<!-- review-screen-held <head> -->`. The exception is a hold of a head that
the screen of this run passed. For that exception, each of these is true:

- the route of this run is `screen`
- the screen of this run did not hold the head
- `HEAD` is that head

Only a newer screen of a head
replaces the screen's hold of that head ([review.md](review.md), "Labels"). So
the request of a maintainer with no screen settles no such hold. The head is
the head of the pull request now.

### Post the answer

The step posts the answer to the comment of the author, once for each comment.
A comment of `github-actions[bot]` that starts with its marker,
`<!-- review-answer <comment id> -->`, is the answer posted already. An action
`none` posts nothing. It gives the label comment the marker line
`<!-- review-answered <comment id> -->`, so that the rescreen pass does not
answer that comment again ([review.md](review.md), "The rescreen pass").

When the answer changes the state, the state is the state of the review job:

- `will-fix` or `fix-stop`
- `change`, when the fix gave no suggestion on the diff
- `fix`, when the step of the fix posts one, or when the fix of the head
  posted already

Else the state that the item was in before automation took its label off
comes back ([review-answer.md](review-answer.md), "The answer").

The working job read that state (`was`): the state of the label comment, or
the state that its line `review-was` kept through a hold or a run in flight. It
comes back only while the label comment still shows that automation works on
the item (`working`, or `held`). A newer run that set a state since keeps that
state, for example the review of a new head. The label job gives back a state
that the decision at one head gave only while the pull request is at that head.
An earlier hold that the workflow tries again stays held, but the hold of this
answer, tried again, is settled: its state before comes back. With no such
state, the answer of an issue leaves the issue `replied`.

### Ask the author to resolve the merge conflict

GitHub starts no `pr` run for a pull request into `main` with a merge conflict
([review.md](review.md), "A merge conflict"). One comment at each head that has
the conflict asks its author to resolve it, with the marker
`<!-- review-conflict <head> -->`. The label is `waits-on-author`. A head that
moved, a conflict that was resolved, or a base that changed from `main` since
the trust job read it is the next run's.

This job runs in the write group of the item, so the post jobs of the requests
of the pull request run one at a time. The step reads the comments there, and
posts no request when `github-actions[bot]` posted one at the head. The request
says that the checks and the automated review run on the new commit. A draft
pull request gets no review of its new commits (the trust job). For it, the
request says that the automated review runs after the author marks it ready
for review. What it says of the checks of the new commit depends on the runs
of the head (the output `checks` of the step):

- The head has a run, and GitHub holds no run of the head (`run`): the checks
  run on the new commit. A first-time contributor gets `unread` instead
  (below).
- GitHub holds a run of the head for an approval (`held`): GitHub holds the
  checks of the new commit while the pull request is a draft. After the author
  marks it ready for review, they start once a person at Theorem or the OSS
  Verify App approves them. The approval of the task `approve` needs a screen
  that passes.
- GitHub holds a run of the head, and the OSS Verify App would not approve the
  runs of the new commit (`person`): the same, but only a person at Theorem
  approves them. The App would not approve them in these cases:
  - The App has no key.
  - A file of the list of the pull request is under `.github/`, also by the
    old path of a renamed file. A list of 3000 files, an empty list, and a
    list that the step cannot read count as such a file too.
  - The files of the list have more than 3000 paths, where a renamed file is
    two paths. GitHub can list fewer than 3000 files of such a diff, for
    example 1501 renamed files. The review workflow runs no screen for a diff
    of more than 3000 paths, and a person approves its runs ("Approve the held
    runs of the head").

The step reads each page of the runs of the head. A read of the runs that
fails gives `unread`, and so does a head with no run. GitHub starts no `pr`
run for a head with a merge conflict. So a head with no run does not show
whether GitHub holds the runs of its author. The runs of the new commit of a
first-time contributor can still wait for an approval.

For a first-time contributor, `run` becomes `unread` too. The step counts the
author as one when the field `author_association` of the pull request is
`FIRST_TIME_CONTRIBUTOR` or `FIRST_TIMER` (it matches `FIRST_TIME*`). GitHub
holds each run of such an author until a person or the OSS Verify App
approves it. The App approves no run of a draft ("The runs that an item is
due"). So a run of the head that an approval started does not show that the
runs of the new commit start.

For `unread`, the request says that the checks of the new commit run, or wait
for an approval, after the author pushes it. That is true in each case. The
texts of `held` and `person` say that the pull request is a draft, and what
follows its mark of ready for review. Their last sentence says that the
automated review then runs on the newest commit. So the two sentences of a
draft ("This pull request is a draft. After you mark it ready for review,
...") do not follow them.

The label job gets `checks` as `CHECKS`. The label comment of the state
`conflict` on a draft then says the same as the request. With no `CHECKS`,
the label job reads the runs of the head itself, and it reads the field
`author_association` of the pull request. It cannot tell `held` from
`person`, so a held run gives `wait`. The text of `wait` is the text of
`held`: a person at Theorem or the OSS Verify App approves the checks. That
text is true for `person` too. Else the label job gives `run` or `unread`, as
the step does.

### Post the approved reply

The step posts the approved reply to an outside issue
([review-answer.md](review-answer.md), "The issue draft"): the text that the
run by hand names, byte for byte, with no trim, no change and no added line,
once. The run reads nothing from any store, and no review job runs before it.
This job runs in the write group of the item: one post job of the issue runs
at a time, and the step reads the comments of the issue there.

A reply is a comment of `github-actions[bot]`, the account that posts it, that
is not the label comment (`<!-- review-label -->`) or a hold comment
(`<!-- review-held -->`). Those comments are records of the workflow, not
replies. An answer of the workflow (`<!-- review-answer <id> -->`) is a reply.
So is the reply of the workflow before `review.yml` (`<!-- review -->`). When a
reply is newer than the newest comment of every other account on the issue, no
other account wrote on the issue since that reply. So this run would post a
second reply to the same point, for example as the run of the same approval
that went first.

The state is `replied` (`waits-on-author`). The label comment gets the marker
line `<!-- issue-reply-posted <comment id> -->` of the reply that posted. After
that line, the trust job answers the comments of the author on the issue.

### Post the fix as suggested changes

The step posts the fix as one review of suggested changes on the head
(`POST pulls/<n>/reviews`, event `COMMENT`, `commit_id` the head). This job
runs in the write group of the item: one post job of the pull request runs at
a time. The step reads there again what the step "Whether a fix runs" of
the review job read. So two runs of one head (the run of a review and the run
of an answer) post at most what the count allows.

No fix posts in these cases:

- A review of `github-actions[bot]` whose body starts with
  `<!-- review-fix <head> -->` is there: the fix of the head posted already.
  The state is `fix`.
- The label comment shows `will-fix`: a run of the comment of the author found
  since that the author makes the change. The state is `will-fix`.
- 2 fix reviews since the last own push of the author are there (`fixes` of
  `rules.py`, from the history of the head and the reviews of the pull
  request, as the API gives them). The state is `fix-stop`.

A pull request that moved on from the head is the next run's. The state of a
posted fix is `fix`: the commit of the author takes the next step. No fix of a
run by hand posts after the screen of another run held the head (the output
`held` of the step that posts the review).

### The OSS Verify App's token

The step makes the token of the OSS Verify App for this repository alone, with
these permissions:

- `checks: write`, for the check run of Theorem's import
- `pull-requests: write`, for the close and the reopen of a catch-up

It makes the token in a run whose task needs it: a catch-up of a head with no
review, a decision on Theorem's import, and the withdrawal of that approval.
The decision is the step that approves the head for the import, also when the
review of the head posted after the pull request moved on from it. The
withdrawal comes after a screen that held the head (`SCREEN_HELD`), and after
an answer that starts the fix or stops it. The approval of held runs has a
token step of its own ("Sign in as the OSS Verify App to approve"). So has the
first withdrawal of the post job of `FIRST`, with `checks: write` alone ("Code
notes: post", first). That token step also runs for the review of a pull
request. "Take the label review-held off" uses its token to withdraw an
approval of an older head (`old`). When the token step of the first
withdrawal gave no token, `old` can get one from the step "The OSS Verify
App's token for a hold of an older head". The step for a hold of an older
head asks for `checks: write` alone ("Code notes: post", `owed`).

Its key is the secret of the environment `post`. This step and those three
steps of the post job get it. So do the token step of the hold job ("Code
notes: hold", `stale`) and the token steps of the two jobs of the withdrawal.
No other step gets it. While the environment has no key (`APP_KEY_SET`), the
step does not run, and the step
"Say in the run's summary that the OSS Verify App has no key" says so. The
step comes after each step that posts. A failed mint does not stop the job
(`continue-on-error`).
Each step after it that needs the token checks for one before its call of the
App. So the decision on Theorem's import still gives its state, and only a call
that the run needs fails. The action takes the token back when the job ends. A
failed mint of this step counts one try ("What counts as a try").

### Sign in as the OSS Verify App to approve

The step makes the token of the OSS Verify App for the approval of held runs,
for this repository alone, with `actions: write` and `pull-requests: read`. It
runs in a run of the task `approve` after a screen that passed the pull
request, while the environment `post` holds the key of the App. It has no
`continue-on-error`. So a failed mint fails this step by its name, and the job
ends there. The approval then judged nothing, and the run counts no try ("What
counts as a try"). The hold job holds the item with a post hold, and the
rescreen pass re-runs the failed jobs of that run. After a screen that passed
an approval, no other step of the job has work. So its failure skips no step
that the run needs.

### Approve the held runs of the head

The step approves the held runs of this pull request at its head
([review.md](review.md), "Labels"), after the screen passed the pull request
(`SCREEN_HELD` in the `if` of this step). As the API lists the runs now, it
approves with the token of the App each run of this repository at the head
that the trust job read, when the run has all of these:

- the conclusion `action_required`
- it is a run of this pull request (`its_run`, the rule of the trust job)
- no label of the workflow's own accounts made it (`by_label`, "A label of the
  workflow's own accounts"). The log says when a held run is left out so.

A held run of another pull request at the same commit, from another fork,
stays held: the screen of that pull request decides it. The `pr` run then
runs, and its completion starts the review of the head by `review.yml`. A pull
request that was closed or moved on since the trust job read it is the next
run's. A head with no held run of the pull request needs nothing.

An approval of held runs sets no label: the review of the head sets one. A
pull request that the workflow holds gets `review-held`. When the workflow
leaves the approval to a person at Theorem (the states `runs` and `runs-app`),
the pull request gets `waits-on-theorem`.

This job runs in the write group of the item, so the post jobs of the pull
request run one at a time. The step reads the held runs there. A run
that an earlier post job approved is no longer held, so the step does not
approve it again.

A pull request gets no approval when it changes a file under `.github/`, or
in the two cases of size ("The approval of held runs"). The count `steering` of the gather job gives each case. A file under
`.github/` can change the jobs and the runners of an approved run. For a diff
of more than 3000 paths, this step runs with no screen ("When the post job
runs"). The step reads the count before it calls the API to approve, and then
approves no run at all.

The step gives the state `runs` (`waits-on-theorem`: a person at Theorem with
write access approves the runs), with the marker line
`<!-- review-runs <head> -->` of the label comment. For a diff of more than
3000 paths (the output `large` of the gather job), the step also gives the
line `<!-- review-runs-large <head> -->`. That line is the output `stamp` of
the post job, and the label comment keeps it. Its text then says that the
review workflow checks no diff of more than 3000 paths, where a renamed file
is two paths.
Else its text says that GitHub lists at most 3000 files of a pull request, so
the review workflow counts a list of 3000 files as a change under `.github/`.
The marker line
`<!-- waits-on-theorem: Sami -->` names the person who acts. By the line
`review-runs`, the rescreen pass starts no approval of that head again
(`rescreen.yml`), and no later event of that head starts a second screen or a
second comment.

While the environment `post` has no key of the OSS Verify App (`APP_KEY_SET` is
`false`), the step reads the pull request and its held runs with the token of
this job (`actions: read`), and approves none. A head with held runs gets the
state `runs-app` (`waits-on-theorem`: a person at Theorem approves the runs,
because the App has no key), with the same marker line. The job then ends with
success, and the step "Say in the run's summary that the OSS Verify App has no
key" writes its line.

After a screen that did not pass the pull request (`SCREEN_HELD`), the step
does not run, whatever else this job does. The approval itself is the row of
the table of `rules.py` for (`AUTHOR_KIND`, `approve`, `runs-approved`): only
the pull request of an outsider gets it.

### Close and reopen the pull request, so that its pr run starts

This step is the catch-up of a pull request whose head has no review
([review.md](review.md), "The rescreen pass"). The OSS Verify App closes the
pull request and opens it again, so that GitHub starts its `pr` run. The
completion of that run starts the review of the head by `review.yml`. The step
does this only for such a head: a head with a review gets its review from the
API instead, with no close and no reopen.

The step first reads the pull request again. It leaves the pull request as it
is when the pull request is closed, moved on from the head, has a merge
conflict, or comes from a head repository that is gone. GitHub cannot open
such a pull request again. The step sets no label: the review of the head sets
one.

Its output `closed` is `true` from the close until the reopen. GitHub keeps the
last value that a step writes for a name, so a reopen sets it back to `false`.
When no try opens the pull request again, the step fails with `closed` set to
`true`, and the hold job says so. Its output `ran` is `true` after it read the
pull request with the token of the App: the label job then records the
catch-up of the head. With the key of the App empty, the step does not run. So
the head is not recorded, and the rescreen pass catches it up later.

### Approve the head for Theorem's import when the rule holds

The step applies [review.md](review.md), "Theorem's import", to the head of a
pull request whose review this job posted at that head, whatever the kind of
its author. For the task `relabel`, it applies the rule to the head now. The
step reads what it decides on itself, whatever the model says:

- the pull request and its changed files, from the API. The old path of a
  renamed file is among them. The step refuses a list that the API cut, which
  lists 3,000 files at most.
- the `.github/CODEOWNERS` of `main`, from the API, never the one of the pull
  request
- the check run of the App for this pull request on the head (`external_id`
  `<number>:<head>`), which shows that the screen and the review of an earlier
  run passed the head
- the paths of the import, from the repository variable
  `REPO_PAIRS_IMPORT_PATHS`, as `IMPORT_PATHS`. The App can read no variable.
  Actions gives an empty value for a variable that is not set, and an empty
  value is no variable: the import does not run yet.

`rules.py import` decides. A state that it passes through, for example a
blocking review, needs neither the files nor CODEOWNERS, so the step reads
neither for it. When the other conditions of `rules.py import` hold, it also
reads the git mode of each changed file at the head (`modes_of`). Later, the
step checks the author's kind, the route and the token. Each query of GitHub's
GraphQL API asks for the trees of at most 100 directories. A file with a mode
other than `100644`, such as a symbolic link or an executable file, gets no
check run. A path at which the head holds nothing, such as a deleted file or
the old path of a rename, has no mode to check. The answer shows such a path
with a tree that lists no such entry. It also shows it with a null object for a
directory that the head does not hold. A deleted path at which the head holds a
directory or a submodule has the mode of that entry, and gets no check run. The
step fails in each other case, for example:

- `gh` fails
- the answer is not JSON, or it has errors
- the answer does not hold a directory that the query asked for
- it gives no list of entries for a directory, as for a file at the
  directory's path
- it gives a mode that is not a whole number.

The post job then fails, and the hold job acts as after any other failed post
job. The step reads with the token of this job alone: the decision needs no
App.

When the rule holds, the step records the check run
`repo-pairs/import-approved` with the conclusion `success` on the head. The
check run has the `external_id` `<number>:<head>` and a title that names both.
The step records it with the token of the OSS Verify App, never with the token
of this job, which cannot write a check run. It records it only when the table
of `rules.py` gives the record rule to the cell of the kind of the author, the
route and the state of the decision. Only the pull request of an outsider gets
the check run. The pull request of a writer or of an unknown author gets none.
While the App has no key (`APP_KEY_SET` is `false`), the step records none.
When it has no token, or the record fails, the step writes its outputs and the
output `app`, and then fails. The hold job holds the item and adds the line of
the record that did not complete. Without the check run, the state `approved`,
which says that the check run approves the head, becomes `import`: a person at
Theorem approves the head for the import, unless a later try records the check
run.

When a later review of the head does not meet the rule, the step sets the
output `withdraw` to the cause, and the output `outcome` to the state of the
review, whatever the kind of the author. A head can have an author with write
access, or an author whose access GitHub did not say. Such a head loses an
approval for the same causes as the head of an outsider. It also loses one for
the cause `access`: the pass of such a run withdraws an approval too. Only the
pass of an outsider approves.

The step of the withdrawal then gives the check run of
the App on the head, if there is one, the conclusion `neutral` and a title that
says why. The own verdict of the rule (the `record` of the decision) decides
the cause, not the gate of the table. A cell that records nothing for the kind
of its author alone, or for a review with no screen of its own, is no cause. A
run that reads the head (a relabel, or a review with no screen of its own) sets
the cause by the rule of the reviews of the head (below). The step of the
withdrawal reads the cell of the route and the outcome in the table of
`rules.py`. At the route `unscreened`, a failed condition of the files
withdraws nothing. These are the causes:

- `points`: the review names points for a person at Theorem (the state
  `person` or `owner`).
- `blocking`: the review gives a blocking finding. Its state is `change`, or a
  state of its fix: `will-fix`, `fix-stop` or `fix`.
- `files`: the review gives no blocking finding and no points (the state
  `decide`), but a condition of the rule fails. Either a changed file does not
  meet the rule, or this run did not screen the head and the head has no check
  run. In the second case, the step of the withdrawal finds no approval to
  withdraw.

These go to the label job:

- the state
- the marker line of the decision
- the line of the review state that the decision took
  (`<!-- repo-pairs-import-from <head> <state> -->`, with the word `screened`
  after the state when a screen passed the head)
- for the approval of a code owner, the line of the code owners of the changed
  steering files (`owned` of `rules.py`)

A pull request that moved on from the head, or was closed, gets no decision
here: the run of its new head decides. But a review of the head with points or
a blocking finding still sets `withdraw`, also when the step of the review
found that the pull request moved on (its output `moved`). So no approval of
the old head stays.

A relabel decides from what the earlier runs recorded for the head now:

- the state of the label comment whose line `repo-pairs-import-from` names
  that head (the output `was` of the working job)
- the check run of the App for this pull request on the head

The state of a decision alone does not say which review state it came from.
So when that state is the state of a decision, or `withdrawn`, the relabel
decides again from the review state that the line `repo-pairs-import-from` of
the comment keeps for the head, as a new review of the head would. With
neither, or while automated work on the item continues, the relabel gives back
the state that the working job took off. The label job writes that state as
its rules allow: a state of the decision at another head stays off.

A relabel also reads the newest review comment of the head, by its last edit
(its `updated_at`) ([review.md](review.md), "Theorem's import"). The workflow
writes each new review into the newest review comment of the item, of any
head, or into a new comment. So that edit is the time at which the review of
the head posted. The relabel decides as a screened head only when all of
these are true:

- that comment has the line `<!-- review-screened -->`
- its line `<!-- review-verdict decide -->` says that it passed
- no word of a later read outranks it (`newer-word`, "The order of the words
  on a head"). Such a word is a hold comment of a screen of the head, a mark,
  or a review comment of a later read.
- no comment of an earlier withdrawal of the head stands
- the newest check run of the App for this pull request on the head, by its
  `completed_at`, is no withdrawal, or a later run lifted that withdrawal. A
  check run of the App with a conclusion other than `success` is a
  withdrawal. Its cause decides which run lifts it ([review.md](review.md),
  "Theorem's import"). The step reads the cause from the summary of the check
  run, which names the verdict ("Withdraw the approval for Theorem's import
  when a later run does not approve the head").

The cause of the newest withdrawal decides as follows:

- The cause `files`: the relabel lifts the withdrawal, and its own decision on
  the changed files counts.
- Each other cause, a verdict or a hold: the newest review lifts the
  withdrawal only when it posted after the time that the withdrawal names, and
  its run read the head after that time. The line
  `<!-- review-read <time> -->` in the header of the review comment gives the
  time of that read. A review comment with no such line lifts nothing. A
  withdrawal that names no source, such as an older one or one whose text a
  person changed, stops the record.

So a newer review with no screen of its own stops the record. The import step
reads all the check runs of the App on the head once: the approvals (the
conclusion `success`), and the newest of them all with its conclusion, the
source that its marker line names, and the cause that its summary names. It
keeps one line for each check run, oldest first by `completed_at`:
`<time> <id> <conclusion> <stands> <source run> <source time> <cause> <dated>`.
An approval stands when its text has the marker line of the head with the
value of the variable now (`rules.py marker`). The source is the last marker
line of a withdrawal in the text. A source or a cause that the check run does
not name is `-`. The withdraw job gives `-` as the source run, and its source
time is `started` ("The withdraw job"). `<dated>` is the latest time of a
marker line of the withdraw job in the text, else `-`. A run that read the
head at such a time or before it records no check run. The log says which
case stops the record, or why the withdrawal does not stop it.
Times decide each "after" here, never the id of a run. A run reads the head
before its review comment posts, so a read after that time also means a post
after that time.

A review with no screen of its own (the route `review`: a run by hand with no
screen, or the run of a writer) decides as each review does, but records
nothing itself. The table of `rules.py` gives its record at the route
`unscreened`, which records no check run. Its state `approved` stays only while
an approval of the head stands. The step reads the check runs of the head
before the step of the withdrawal, which is the only write of a check run in
the run. Such a review and a relabel withdraw by the rule of the reviews of the
head ([review.md](review.md), "Theorem's import"). They give the output
`withdraw`, with the state of that review as its outcome, as the table of
`rules.py` gives it.
The states of those reviews come from the header of the newest review comment
of the head. A review after its own screen has the line
`<!-- review-screened -->`. The step that posts a review with no screen of its
own carries the states in the line `<!-- review-screened-verdict <state>... -->`
of its header: the state of the newest screened review of the head, then the
state of each review of the head after it. It takes them from the review
comment that it replaces (the output `history`). When that comment carries
none, the state of the newest screened review comes from the newest comment of
the head that has the line `review-screened`.

The jq functions of the block `header` read such a header: `header` gives the
lines of the body before its first line that is no HTML comment, `verdict`
gives the state of its last line `review-verdict` (else null), and `screened`
tells whether it has the line `review-screened`. The step that posts the
review, this step and the step of the withdrawal hold the same copy. The text
of the model cannot put such a line in the header. The header ends before the
line `**Automated review** of ...`, and the text of the model comes after it.

While the item has the comment of an earlier withdrawal of the head, such a
run withdraws ([review.md](review.md), "Theorem's import", and "The comment of
a withdrawal"). Its cause and its outcome are `pending` when the reviews give
no other cause (the table of `rules.py`). When no comment carries the verdict
of that withdrawal, the step of the withdrawal gives a relabel the state
`withdrawn` in place of the state of its decision ("The comment of a
withdrawal").

This step posts the comment of a withdrawal at once, or writes it again (write
ahead), by the same rule, only when both of these are true:

- the step decides a withdrawal that the table gives
- the App has its key

For the read of the check runs of the head, it takes its own read, or else
reads them for this (`approvals`). When its own read fails, the step fails at
once and writes no comment. When the read of `approvals` fails, the step posts
a comment of a withdrawal, writes one again, or leaves a standing one as it is.
Then it fails.

The step that posts the review reads the words on the head before it posts
("The order of the words on a head"). When a word of another run on the head
outranks the review of this run, that step posts no review and gives the
output `newer`. On the route `screen`, this step reads the words again before
it records a check run (`newer-word`, with the step `import`). Over such a
word, it records no check run. This step writes no label in any case. The
label job reads the words again, and it can still write the state of this run.

When the word is a hold or a mark of a run that shows a label, that step also
gives the state `screen`. It gives the output `held` too. This step does not
run then: that hold stays, and the item keeps waiting on Theorem. Else this
step goes on and decides the state of its own run, as for a run that records
nothing. The state `approved` then becomes `import`.

In such a run the newest check run of the App on the head also counts. When it
is a withdrawal for a verdict or a hold, the step records no check run while
the time of that withdrawal is at or after the read of the head by this run
(`READ`, the time of the line `review-read` of its review comment). A
withdrawal of the withdraw job stops the record in the same way. The time of
the withdrawal is the time that its marker line names, else its `completed_at`.
A withdrawal for the files does not stop the record.

The line of this step in the log names a verdict or a hold for each such
withdrawal but that of the withdraw job. The marker line of the withdraw job
names no run (`-`), because that run failed in its first job. So for it, the
line says that no job of that run gave a verdict or a hold. It gives the time
of that marker line ("Code notes: post", `by`).

Each marker line of the withdraw job counts too, on any check run of the App
for this pull request on the head. It counts also when it is not on the
newest check run. A withdraw job adds its marker line also to an approval that
another run withdrew first ("The withdraw job"). The step records no check run
while the latest of these times is at or after `READ`. Its line in the log
then says that a run failed in its first job, and it gives that time ("Code
notes: post", `dated`).

A check run that this step records has the line `<!-- review-read <time> -->`
in its text, with the time of `READ`. That is the time when this run read the
head, or else the start of its trust job. For a relabel, it is the read time
that the newest screened review names. When that review names none, the check
run has no such line. The step of the withdrawal reads that line.

The step that posts the review reads the words in the write group of the item
("The write group"). So no writer job of another run writes between that read
and the record. But the jobs of another run can come between the jobs of this
run, in two ways:

- The hold job and the label job of another run can run before this post
  job. The hold comment of the head counts then, also before the label job of
  that run writes the state `screen`.
- The post job of another run can run before this post job, and its hold job
  after it. The withdrawal of that run and its hold comment are two jobs. So
  its post job writes its mark in that job, and the step that posts the review
  finds that mark.

A hold comment of an older read than the read of this run is an older hold. A
hold comment of the same read or of a later one stays, with its label. While
no such hold comment stands, the screen of this run replaces each older hold
("Take the label review-held off"). It does so also when the comment of such
an older hold came after the start of this run.

A relabel reads the words with the read time of its newest screened review as
its own time. It asks `rules.py newer-word`. A hold, a mark or a review of a
later read stops the record. A comment of an earlier withdrawal stops it too,
as it stops each relabel.

### Withdraw the approval for Theorem's import when a later run does not approve the head

The step applies [review.md](review.md), "Theorem's import". It runs in these
cases:

- A later review of a head does not meet the rule (the output `withdraw` of
  the import step). This is so also when the pull request moved on from that
  head, or was closed, before this job ran.
- A later screen did not pass the head (`SCREEN_HELD`: the screen held it, or
  its job failed), in a run of the task `review`, `rescreen`, `answer` or
  `approve`.
- An answer starts the fix of the head or stops it (the own state of the
  answer: `fix`, `change`, `will-fix` or `fix-stop`). The state `will-fix` is
  the word of the author that they will make the change, also when no answer
  posts (the action `none`). An answer can start a fix that gives no state,
  because the pull request moved on from the head before the fix posts. The
  outcome of such an answer is `fix`, as for the first withdrawal.

In these cases the step posts no text of a model. The row of the table of
`rules.py` for the cell (`AUTHOR_KIND`, `ROUTE`, `OUTCOME`) says whether it
withdraws, whatever the kind of the author. `ROUTE` is the route of the import
step (its output `route`: `unscreened` for a review with no screen of its
own), or else the task.

The variable `WHY` is the cause, and `OUTCOME` is the outcome of the cell that
the table reads. The cause is one of these:

- a screen that did not pass the head: the screen of this run, or the screen of
  another run whose hold outranks this review. That is the output `held`.
- the cause of the import step: `points`, `blocking`, `files`, `access` or
  `pending`. The cause `access` is the pass of a run that reads the author as a
  writer, or as an unknown author. Only the pass of an outsider approves, so
  such a pass withdraws an earlier approval of an outsider. The cause `pending`
  is a comment of an earlier withdrawal that stands (below).
- the own state of the fix of the answer, which is the state of a blocking
  finding, or `fix` for a fix that gives no state (`answer`)

The title says why by that state: `will-fix` is the word of the author, and
each other state (`fix`, `change`, `fix-stop`) is an answer that asks for a
fix.

For the cause `pending`, the title says that a run did not approve the head,
and that the comment of its withdrawal is still there. That comment stays when
one of these happened:

- GitHub refused the change of a check run by that run, or its deletion of the
  comment.
- The App gave that run no token.
- That run stopped before the change.
- GitHub refused the comment that carries the verdict of that withdrawal
  ("The comment of a withdrawal").

A screened review can record a new approval of the head while that comment
stands. The exception is a mark that outranks that review ("Approve the head
for Theorem's import when the rule holds"). So the text says neither that this
run tried to withdraw this approval, nor that it could not withdraw one.

The step changes each check run that has all of these:

- the name `repo-pairs/import-approved`, from the OSS Verify App
- the head as its commit, and the `external_id` `<number>:<head>`
- the conclusion `success`

It gives each such check run the conclusion `neutral`, and a title and a text
that say why. Then the import does not read that check run as an approval. The
step does not change the name or the `external_id` of the check run: Theorem's
import reads both. A check run of another pull request at the same commit (its
`external_id` names another number), or of another App, stays as it is.

The withdrawal records its own verdict. The summary of the changed check run
names these:

- the verdict: the cause (`WHY`) and the outcome (`OUTCOME`)
- the head
- the source run, by its id and its URL
  (`<server>/<repository>/actions/runs/<run>`), and a time at or after the
  verdict of that run

The source run depends on the case:

- This run, for its own review, its own screen or its own answer. The time is
  the time of the change, which comes after that verdict.
- For a relabel, and for the cause `pending`, the import step finds the
  source (its output `source`, from `source_of`). It is the run that the line
  `review-withdraw-pending-run` names, in the newest comment of a withdrawal of
  the head that has a run line. The newest is the one with the newest last
  write. For the verdict `review`, the time is the time of that last write,
  which that run makes after its review comment. For `hold`, the time is that
  of the newest hold comment of the screen of the head at that time or later,
  because the hold job writes it after that comment. With no such hold
  comment, the time is now. With no comment that has a run line, the source is
  the source that the newest withdrawal of the App on the head names. That
  source can be the run of an older verdict. This is why the cause `pending`
  has a rule for a comment with no run line. Such a comment goes only once a
  review comment of the head that was written at or after its last write
  stands ("The comment of a withdrawal").
- The screen of another run with a later read: this step does not know that
  run, so the check run names no source.

The text of the check run is the cause, in one sentence. It takes the place of
the text of the approval, which records the value of
`REPO_PAIRS_IMPORT_PATHS`, so that value does not stay under the new title.
When the check run names a source, its text also has this marker line, which a
later relabel reads (no text of a model can write a line of a check run). The
withdraw job writes the same line, with `-` as `<run>` (no source) and with the
time from which its withdrawal counts:

```text
<!-- repo-pairs-import-withdrawn <head> <run> <time> -->
```

The step reads the check runs of the head with the token of this job. With
that token, it also reads the comments of the item, but only those of
`github-actions[bot]`. It reads nothing else of the pull request. So it can
run after a screen that held the head. After a screen job that failed, it also
reads the jobs of this run. A screen that could not sign in read nothing and
judged nothing (the sign-in hold of the hold job), so the step changes nothing
for it.

Only the change of a check run needs the token of the App: with no such check
run, the step needs no App. When it has no token, or a change fails, it writes
the output `app` (`withdraw`) and fails. While the App has no key, the step
does not run.

From its first write or read of a withdrawal, each failure of the step writes
the output `unwithdrawn` ("Code notes: post", unwithdrawn). This ends when the
step withdrew each approval of the head, or found none. A later failure, for
example at the deletion of a comment of the withdrawal, writes no
`unwithdrawn`. The job output `unwithdrawn` also reads the outcome `cancelled`
of the step. So a cancel at any time while the step runs gives `unwithdrawn`
too.

A relabel, and a review with no screen of its own that passes, change a check
run only by the rule of the reviews of the head (the output `withdraw` of the
import step). When a later run approves the head again, the import step
records a new check run, and this step changes no check run. Each new head
needs its own pass.

The screen of a later read can hold the head of a run by hand, or of a run
whose own screen passed. That is the output `held` of the step that posts
the review. Such a run withdraws as that screen does, with the cause and the
outcome `screen`. It does so while the label comment shows the state `screen`
of that head. With the output `bare`, it withdraws nothing: the run of that
screen withdraws for its own read. "Post the review, or replace the one posted
before" tells how.

The step changes a check run only when the read that the check run names is
not newer than the read of this run (`READ`). That read is the line
`<!-- review-read <time> -->` of the check run. A check run with no such line
counts as older. So this step withdraws no approval of a run that read the
head later ("The order of the words on a head").

When the step finds no approval of a read that is not newer than its own, it
calls `approvals` again, with no bound on the read. When an approval of a
newer read stands, or that read fails, the log line says that no approval
comes from a read at or before `READ`. Else it says that the head has no
approval to withdraw.

When the first withdrawal of `FIRST` read the check runs (its output `done`),
it changed each approval of a read at or before `READ` already ("The post
job"). So this step does not call `approvals` first. It changes no check run.
It only completes the withdrawal: it deletes each comment of a withdrawal of
the head by the rule of "The comment of a withdrawal". Its log line then comes
from the call of `approvals` with no bound on the read, as above.

When the table withdraws and the screen did not fail at its sign-in, the step
first reads the check runs of the head (`approvals`). It posts, writes again
and deletes the comment of a withdrawal ([review.md](review.md), "Theorem's
import", and "The comment of a withdrawal"). When the read fails, the step
posts a comment of a withdrawal, writes one again, or leaves a standing one as
it is. Then it fails. When it finds no check run to change, it changes
nothing. After a screen of its own run (`SCREEN_HELD`), the step writes its
mark after its read and its change of each approval, so that the change is
its first write. It writes the mark also when it finds no approval, and
before it fails at the read, the token or a change ("Code notes: post",
mark).

After the step changed each approval, or found none, it deletes each comment
of a withdrawal of the head, but only once the comment of the verdict stands
("The comment of a withdrawal"). Then the output `withdrawn` names the head.
When the step cannot delete one, it fails, and the output `withdrawn` stays
empty. A withdrawal of a head completes only when the output `withdrawn` names
that head.

### The comment of a withdrawal

[review.md](review.md), "Theorem's import", gives the rule of the comment of a
withdrawal: when a run posts it, what later runs do while it stands, and when
a withdrawal deletes it. This section tells how the workflow does it.

A withdrawal that completed is its own record. Its change of each approval of
the App gives the check run the conclusion `neutral`, and a summary that names
the verdict and the head. When the step of the withdrawal knows the source
run, the summary and a marker line also name that run and a time at or after
its verdict ("Withdraw the approval for Theorem's import when a later run does
not approve the head"). A relabel records no check run over it, unless its
cause is the files, or the run of the newest screened review read the head
after the time that it names. A screened review records none over a
withdrawal for a verdict or a hold, or over the withdrawal of the withdraw
job, at or after its own read of the head ("Approve the head for Theorem's
import when the rule holds"). So no comment
needs to stand after a withdrawal that completed. The comment of a withdrawal
is still necessary in these cases:

- The withdrawal did not complete: the read of the check runs failed, GitHub
  refused a change or a deletion, the App gave no token, or the run stopped
  before the change. No neutral check run records that verdict, unless GitHub
  took a change before it refused a later change or a deletion. Then the
  comment also stays.
- A later run finds no approval to change while the comment stands. No check
  run of that later run records the verdict. A relabel gives the state
  `withdrawn` while no comment carries the verdict.
- The comment that carries the verdict does not stand yet, so the comment
  stays by the rule below.

The comment and its rule stay as they are: a comment goes only once the comment
that carries its verdict stands.

The account `github-actions[bot]` posts the comment, with the token of the job.
Its body has two lines:

```text
<!-- review-withdraw-pending <head> -->
The review workflow must withdraw any approval of this pull request at commit `<head12>` for Theorem's import. This comment asks nothing of the author. The review workflow deletes this comment only after it withdraws each such approval, or finds none. This comment can stay after the pull request gets a new head, because this commit can become the head again.
```

The comment names the run whose own comment carries the verdict of the
withdrawal, in a second line between those two:

```text
<!-- review-withdraw-pending-run <run> <verdict> -->
```

- `hold`: the screen of that run did not pass the head, and its hold comment
  carries the verdict. The step of the withdrawal after the screen of its own
  run, and the hold job, write this line.
- `review`: the review of that run gives the verdict in its review comment.
  The import step and the step of the withdrawal of a run that posted its
  review write this line.

A writer that is not that run writes no such line: a relabel, the cause
`pending`, and a withdrawal for the screen of another run or for an answer.

A writer posts no new comment when a comment of a withdrawal of the head
stands already, with one exception: the first withdrawal of `FIRST` posts a
new comment after GitHub refuses its change ("Code notes: post", first). That
new comment is then the newest comment of the head. After a review, it names
this run. After an answer, it has no run line. Else the comment carries the
newest withdrawal of its head:

- Each run that withdraws for its own verdict writes the newest such comment
  again, in place. Such a run is a review, the screen of this run, or an
  answer. The run line then names this run and its verdict, as in a new
  comment. After an answer, the comment has no run line. The new body also has
  this line after the first line, or after the run line:

  ```text
  <!-- review-withdraw-pending-at <time> -->
  ```

  The line names the time of the write, so the body changes. GitHub then moves
  the `updated_at` of the comment to the time of this withdrawal. When GitHub
  refuses that write, the run posts a new comment.
- A relabel, the cause `pending` and a withdrawal for the screen of another
  run carry no verdict of their own. Each keeps the comment as it is, with the
  run line and the last write of that older comment. So a relabel whose
  withdrawal GitHub refused does not hold back the next steps of a hold and a
  screened review that passes.

Each reader takes the time of a comment of a withdrawal from its last write
(its `updated_at`), not from its first. The first line stays the same, so
each reader of the comment reads it as before.

The function `pending_comment` reads, posts, writes again and deletes the
comment, and the function `approvals` reads all the check runs of the head
(`filter=all`). Each step that needs them holds the same copy. Only a comment
of `github-actions[bot]` whose first line is that line of the head counts. A
comment of another head, or of another account, counts for no step. No step
reads the kind of the author for the comment: a run posts it, reads it and
deletes it alike for an outsider, a writer and an author whose access GitHub
did not give (`unknown`).

These steps can post the comment, or write it again:

- the import step and the step of the withdrawal, when they decide the
  withdrawal
- the hold job, after a screen that did not pass the head and a post job that
  did not complete the withdrawal ("The hold job")

The step of the withdrawal after the screen of its own run writes the comment
after its read of the check runs and its change of each approval. It writes
it also when it finds no approval, and also when the read, the token or a
change fails. This comment is the mark of that run. The withdrawal of that run
and its hold comment are two jobs, and the post job of another run can run
between them ("The write group"). No other writer job of the item runs
between the steps of one post job. So the mark still comes before the post
job of another run.

The mark has the line `<!-- review-withdraw-pending-read <time> -->`, the time
when its run read the head. For an unknown author, it has the line
`<!-- review-author unknown -->` too. The mark counts as the hold of its run from
that read time ("The order of the words on a head"). A mark with no line of its
read counts from the time of its last write, which fails closed.

A run can come to record an approval between those two jobs. When its read is
older than that time, it finds the mark and records nothing. "Approve the head
for Theorem's import when the rule holds" tells how. A screened review that
read the head later records. But while a mark stands, a relabel and a review
with no screen of its own record nothing, whatever their read.

The step of the withdrawal keeps a mark of another run, and deletes none, while
both of these are true:

- It names another run. A mark of an earlier attempt of a run is no mark of
  another run for that run.
- No hold comment with the line `<!-- review-screen-held <head> -->` was
  written at or after it.

No step reads whether the run of a mark is completed. The hold job of that run
deletes its own mark at its end once no withdrawal of the head is owed. That
is so when the post job completed that withdrawal (its output `withdrawn`
names the head). It is so also when the hold job read no approval of the head.
When an approval stands that the post job did not withdraw, the hold job
writes the mark again and keeps it. The mark then records the withdrawal that
is owed.

A stale hold of each task other than an answer keeps the mark of its run too
("Code notes: hold", a stale hold), because the head of that run can become the
head again. The mark then still counts as the hold of its run, so it stops
each run whose read of that head is older.

The pull request can get that head back, and a screened review that read it
later then records an approval. While the kept mark stands, each relabel of
that head withdraws that approval and records none (the cause `pending`). The
step of the withdrawal keeps the mark (`spare`, below), so the next relabel
withdraws again. The label then says that a person at Theorem approves the
head. This fails closed. These delete the kept mark:

- the hold job of a later run whose own screen holds that head. It deletes
  each comment of a withdrawal of that head, the kept mark too. It does so
  when the post job of that run completed its withdrawal (its output
  `withdrawn`), and no newer word outranks that hold.
- a withdrawal of that head that completes while a hold comment with the line
  `<!-- review-screen-held <head> -->`, written after the mark, stands. Then
  `spare` keeps the mark no longer.
- a person at Theorem who deletes the comment

No push, no screened review and no relabel deletes it alone. Once it is gone,
the next relabel of that head follows the rules of an approval again.

A mark whose hold job failed, was cancelled or did not run stays. It counts as
a hold from the time of its read, so it stops each run whose read is older.
This fails closed for those runs. It stops no screened review that read the
head later. It still stops each relabel and each review with no screen of its
own (above).

A hold comment with the line `<!-- review-screen-held <head> -->` that comes
after the mark ends the rule above that keeps the mark. The step of the
withdrawal can then delete the mark.

Such a comment comes from the hold job of a re-run of the failed jobs of that
run, which a person at Theorem starts. It comes also from the hold job of a
later run whose screen holds the head. The rescreen pass does not start that
re-run. It runs the failed jobs of a run again only from the marker of a hold
comment, and that run wrote none. A new head is not held back: each head needs
its own approval.

A mark can also stay after a screen whose sign-in failed, although its hold
job finished. The step of the withdrawal writes such a mark only when it
cannot read the jobs of its run: it then withdraws all the same. When the post
job does not complete that withdrawal, the hold job reads the failed sign-in.
So it owes no withdrawal, reads no check runs and keeps the mark
(`after_screen`, `owed`). This fails closed, and it needs a failed sign-in, a
failed read of the jobs and a post job that did not finish. A re-run of the
failed jobs of that run writes such a hold comment only when its screen holds
the head.

A job that stops after its read found an approval and before it posted the
comment leaves no comment of that withdrawal. When a comment stood, it keeps
its older last write. The import step of a relabel, and of a review with no
screen of its own, reads the comment.

These steps can delete the comment, each only after its run withdrew each
approval of the head, or found none:

- the step of the withdrawal, for each cause but the screen of its own run,
  and never for a mark of another run that still counts (below)
- the hold job, after the screen of its own run, when the output `withdrawn` of
  the post job names the head
- the hold job, when it ends, for the mark of its own run alone, when no
  withdrawal of the head is owed (above)

The comment goes only once the comment that carries the verdict of that
withdrawal stands on the item. The one exception is the mark of its own run,
which the hold job deletes at its end when no withdrawal is owed. No approval
of the head is then left to withdraw. The mark covers the time between the
post job and the hold job of its run. After a stale hold of each task other than
an answer, the mark stays, because that head can become the head again
(above).

- A review: the review comment of the head. The step that posts the review
  comes before the step of the withdrawal. When GitHub refuses the review
  comment, that step fails, and the step of the withdrawal does not run. So
  the comment of a withdrawal stays.
- The screen of this run: its hold comment, with the line
  `<!-- review-screen-held <head> -->`. The hold job writes it after the post
  job. So the step of the withdrawal leaves the comment, and the hold job
  deletes it after it writes the hold comment. When GitHub refuses the hold
  comment, the hold job fails and deletes nothing. When the hold job cannot
  delete a comment, it gives a warning, and that comment stays.
  At the end, the hold job deletes the mark of its own run alone in these
  cases:
  - The post job did not complete the withdrawal, and the hold job read no
    approval.
  - The post job completed the withdrawal, and the hold comment has no such
    line. A maintainer's screen whose post job did not finish gives such a
    hold comment.
  - The post job completed the withdrawal, and the hold job writes no hold
    comment. That is so when a word of a run that read the head later
    outranks the hold ("The hold job"). A stale hold of each task other than an
    answer also writes no hold comment. It keeps the mark (above).
- The cause `pending` (a relabel, or a review with no screen of its own, while
  such a comment stands): the step first reads the comments of the item
  (`verdict_stands`). It deletes the comments of a withdrawal of the head only
  when, for each of them, a comment that carries its verdict stands:
  - for a comment that names a run with the verdict `hold`: the hold comment
    of the screen of that run, with the line
    `<!-- review-screen-held <head> -->`. The hold job writes that hold
    comment after its write of the comment of the withdrawal. So a hold
    comment that was written before the last write of the comment of the
    withdrawal does not count.
  - for a comment that names a run with the verdict `review`: a review comment
    of the head whose verdict gives a cause (`person`, `owner`, `change`,
    `will-fix`, `fix-stop` or `fix`). That run posts its review comment before
    it writes the comment of the withdrawal, so a review comment that is older
    than the comment counts. A relabel that withdraws names that run, at the
    time of the last write of the comment, as its source (`source_of`).
    Another comment of a withdrawal of the head comes first when it has a run
    line and a newer last write.
  - for a comment that names no run (above): a review comment of the head whose
    verdict gives a cause, written at or after the last write of the comment of
    the withdrawal. Its `updated_at` is then at or after the `updated_at` of
    that comment. A relabel that withdraws while such a comment stands can name
    the run of an older verdict as its source (`source_of`). So an older review
    comment does not count: if it let the comment go, a later relabel could
    record an approval again after a review that passed before this withdrawal.
  - for each comment: a review comment of the head after its own screen,
    written after the last write of the comment of the withdrawal. The verdict
    of that review then decides.

  If one comment has none of these, each comment of a withdrawal of the head
  stays, and the log of the run says so. When the read fails, the step fails.

  Then a relabel gets the state `withdrawn` from this step (its output
  `state`), when its decision gives a state of `PASSED` or `POINTS` of
  `rules.py` (the output `state` of the import step, as `DECISION`). The log
  says so. The label comment of `withdrawn` says that a later run withdrew any
  approval of the head for Theorem's import, and that no comment says why. It
  also says that a person at Theorem starts the automated review again by hand.
  It does not say that the review passed, and it names no step of the import.
  When each comment of a withdrawal of the head has the comment of its verdict,
  the relabel keeps the state of its decision. While the App has no key, this
  step does not run, and the relabel keeps that state too.
- Each other cause: the run read or posted the comment of the verdict before
  the step of the withdrawal. For an answer, that is the answer, or the comment
  of the author that it read. For a relabel, it is the review comments that the
  relabel read. For a run by hand after the screen of another run held the
  head, it is the hold comment of that screen, which the step that posts the
  review read.

A deletion deletes each comment of a withdrawal of the head, newest first,
also one that another run posted. The step of the withdrawal also deletes the
comment that it posted itself when the list of comments does not show that
comment yet. A comment that is gone already (HTTP 404) counts as deleted.

The step of the withdrawal keeps each mark of another run that still counts
(`spare`, by the rule above). It reads the status of no workflow run. The
withdrawal of a third run can run between the post job and the hold job of the
run of that mark. So a run that comes to record after this withdrawal still
finds that mark, and records nothing. The step writes its own comment of a
withdrawal over no mark of another run ("The functions of a withdrawal").

No step writes the label comment for a withdrawal. So no write of a withdrawal
can lose the state that the label job wrote. The label job neither posts nor
deletes the comment, so a label job that GitHub cancels in its group leaves the
comment as it is.

Two runs that decide a withdrawal at once can each post a comment. A
withdrawal of the head that completes deletes each comment that its list of
comments shows. A comment that another run posts after that read stays until a
later withdrawal of the head deletes it. While it stands, a relabel of the head
withdraws again, and the step of that withdrawal deletes it once the comment of
the verdict stands.

### The functions of a withdrawal

The import step, the step of the withdrawal and the hold job hold the same
copy of the functions `pending_comment` and `approvals` (the block `pending
comment`).

`pending_comment <head> [post|own [<run> <verdict>]|delete]` finds the ids of
the comments of a withdrawal of `<head>`, largest first, in the variable
`found`. With no second argument, it only finds them. The second argument
does one of these:

- `post`: when there is no such comment, the function posts one. The comment
  has the run line of `<run>` and `<verdict>` when the call gives them. The
  variable `ahead` keeps the head and the id of the comment that it posted.
- `own`: the function writes one such comment again, with the time of the
  write. That comment is the first one that is no mark of another run (a
  comment with the run line of a `hold` of a run that is not `<run>`). So no
  write of a withdrawal loses the mark of another run. When each such comment
  is a mark of another run, when there is no such comment, or when GitHub
  refuses the write, the function posts a new comment.
- `delete`: the function deletes each such comment, and the comment that
  `ahead` keeps, largest id first. It keeps each id of the variable `spared`
  (the marks that `spare` finds).

The variable `wrote` is the count of the comments that the call posted or
deleted.

`approvals <head>` gives the ids of the check runs of the App for this pull
request on `<head>` (`external_id` `<number>:<head>`) with the conclusion
`success`, in the variable `approved`. It reads all the check runs of that
name (`filter=all`). Its status is 1 when GitHub did not say.

## The hold job

The hold job holds a pull request or an issue in these cases:

- the screen held it
- the workflow could not gather it or screen it
- the screen passed its review, but the review did not finish
  (`SCREENED_HOURLY_CAP` is among the causes)
- its account is at `OUTSIDE_HOURLY_LIMIT`
- for an outside item, its post job failed or was cancelled
- for any item, its post job failed or was cancelled after the step of the
  withdrawal could not change an approval of the App (the output `app` is
  `withdraw`), or failed or was cancelled before that call (the output
  `unwithdrawn` is `true`, and a failed read of the check runs is such a
  case). The item of a writer or of an unknown author gets that hold of kind
  `post` too, with its retries. On a pull request, after a review job that
  ran, the hold of `unwithdrawn` follows the rule of the next case.
- for a pull request of a writer or of an unknown author, its post job failed
  or was cancelled at any step after its review job ran (`REVIEW` is not
  `skipped`). The verdict of that review withdraws each approval of the App
  from a read at or before the read of this run. Attempt 1 of the run reads
  nothing first, and it holds the item. A re-run of the failed jobs (attempt
  2 or later) reads the check runs of the head and the comments of the item
  ("Code notes: hold", `left`). While such an approval or a comment of a
  withdrawal of the head stands, or when a read fails, the re-run holds the
  item too. Such a hold has the kind `post` and a next try, but not at
  `REVIEW_TRIES` tries. On the route `review`, after a review job that failed
  or was cancelled after its verdict, it has no kind either (`retries` is
  `false`). Such a hold with no kind has no next try, and a person at Theorem
  starts the work again (`ended`). When no such approval and no such comment
  stands, the re-run settles its own hold of kind `post`. It does so only when
  each older run of the item completed ("Code notes: hold", `older`). It
  deletes each of its own post holds. It takes the label `review-held` off
  when no other hold comment stands. It writes no hold comment then. A hold
  with no kind is no post hold. So a re-run by hand after it deletes nothing,
  and that hold and the label `review-held` stay for a person at Theorem.

The job gives the item the label `review-held`, and a comment of the held task
that says that the workflow held it: the comment of the review, or of the
answer. A later hold of the same task replaces that comment. The job writes the
word of the state that the hold ends in, for the label job. It holds no model,
and has no reason to read: the outputs of the screen job are its verdict and
the names of the checks that ran.

The held work of an answer has a comment of its own, apart from the held work
of the review (the review, its rescreen, the draft, the approval and each other
task). A hold of one never replaces the comment of the other, so the rescreen
pass tries each again. The comment says nothing of why the screen held the
item.

A screen's hold of the head of a pull request names that head (the line
`<!-- review-screen-held <head> -->`). [review.md](review.md), "Labels", says
which holds replace it. It also says that a hold of a head that is not the head
of the pull request now is stale, and that the hold job still writes the
stale hold of an answer ("Code notes: hold", a stale hold). A hold of a call
of the OSS Verify App alone adds the line of that call to a screen's hold,
with the marker of a post hold. So the rescreen pass tries that call again.

A hold that the rescreen pass tries again ends with the marker
`<!-- review-held-<kind> <run> <tries> <by> <head> -->`. By it, the pass finds
the hold and the account. These are the kinds:

- `limit`: `OUTSIDE_HOURLY_LIMIT`
- `cap`: a screened review stopped at `SCREENED_HOURLY_CAP`
- `transient`: a screened review that failed otherwise or ran out of time,
  while its run counted fewer than `REVIEW_TRIES` tries
- `signin`: a screen whose step "Sign in to Google Cloud" failed. It counts no
  try.
- `post`: a post job that failed, or that was cancelled by its timeout (and
  perhaps when the queue of its group was full: "A writer job that GitHub
  cancels"), while its run counted fewer than `REVIEW_TRIES` tries. It counts
  one try, but after the own sign-in of an approval as the OSS Verify App
  ("What counts as a try").

`<run>` is the run whose event the workflow held first (this run, for a run
with none). `<tries>` is the number of the tries of it so far: the screened
reviews of it that failed, and the post jobs of it that did not finish. `<by>`
is this run, whose failed jobs the rescreen pass re-runs for a
`transient`, a `signin` or a `post` hold. `<head>` is the head that the hold is
for (`-` for an issue). A re-run of the failed jobs of this run counts on from
the tries that the hold of its earlier attempt gave. The comment also keeps the
time at which this run read the conversation (`<!-- review-read <time> -->`,
for the rescreen pass).

A hold with no such marker and no line `review-screen-held` names the head
that its run read in a line of its own, `<!-- review-hold-head <head> -->`.
That line comes after the other lines at the top of the comment, before the
title. Such a hold has no next try. Examples are a post hold at
`REVIEW_TRIES` tries or after a review with no screen of its own, a screened
review at `REVIEW_TRIES` tries, and the hold of a catch-up that closed its
pull request. When the run of such a hold of a pull request read no head,
the line has the head `-`. An example is the hold of a rescreen whose gather
job failed before it read a head. A hold of an issue has no such line.

The rescreen pass reads no such line, so it does not try such a hold again.
The name of the line does not start with `review-held-`, so no reader of a
marker of a kind takes it for one. The step "Take the label review-held off"
reads it: before it deletes a hold of an older head, it withdraws each
approval of that head. It can delete a hold of the head `-` with no withdrawal.
The step of the stop writes that line too, when it takes out the marker or
the line `review-screen-held` of a hold that named a head. On a pull request,
it writes the line with the head `-` when the marker named `-` and no line
`review-screen-held` names a head ("Say in the hold comment that the held work
stops").

These cases have a hold of their own:

- The post job of a catch-up that closed its pull request and could not open
  it again (its output `closed`) gets a hold with no marker, in the state
  `stopped`. A re-run leaves a closed pull request as it is, and the rescreen
  pass reads open items alone. So a person at Theorem tries to open it again.
- A cancelled screen holds nothing. A screened review that a newer run of the
  same item cancelled before its final verdict holds nothing either: that run
  decides.
- A review job that failed, or that GitHub cancelled, after its final verdict
  is no hold. The post job posts that review ("When the post job runs").
- The hold of an approval (the task `approve`) says that the checks of the
  pull request did not run, and approves nothing. Only the post job approves,
  after a clean screen.
- A screen's hold whose post job did not finish keeps its text and the state
  `screen`, with the marker of a post hold, so that the rescreen pass re-runs
  that post job. This is so for the tasks `review`, `rescreen`, `answer` and
  `approve`, also when the App gave the post job no token. This job writes
  with the token of the workflow. When a maintainer asked for that screen in a
  run by hand, the post job decided no state. So the item gets `held`, and at
  `REVIEW_TRIES` tries `stopped`, unless an earlier screen's hold of the same
  head stays in its place ("Code notes: hold", `screen_held`).
- A post job that did not finish, in a run that counted `REVIEW_TRIES` tries,
  gets a hold with no marker. It says that the work does not start again by
  itself, and that a person at Theorem starts it again. On a draft pull
  request, it then says that a new run of the review workflow can also start
  after the author marks the pull request ready for review. The hold of an
  answer and the hold of a request to resolve a merge conflict do not say it
  ("The text of a hold comment"). The item ends in the state
  `stopped`. A screen's hold stays the screen's, in the state `screen`. A hold
  of a call of the App alone keeps the state that the post job decided, when
  that job decided one. A comment of a withdrawal stays.
- Such a hold keeps a state that waits on the author ([review.md](review.md),
  "Labels") in place of `stopped`. So the label comment says what the author
  does ("The text of a hold comment"). That state is a fix, a change or a reply
  that the post job posted, or the kept state that an answer gives back. It
  can also be the state `conflict` of a request to resolve a merge conflict,
  also when that request did not post. Each other hold of an answer that would
  end in `stopped` gives the kept state back in the same way.
- A screen whose sign-in failed judged nothing. So its hold is never a
  screen's hold, also when the post job after it did not finish. An outside
  item gets the sign-in hold. The screen of a maintainer gets a hold with no
  marker, in the state `stopped`.
- A post job in which only a call of the OSS Verify App failed (its output
  `app`) gets a post hold whose comment says which call did not complete. The
  item keeps the state that the post job decided, when that job decided one. A
  screen's hold gets that line too.
- The screen did not pass the head of a pull request, or its job failed but not
  at its sign-in. The post job after it did not complete a withdrawal of that
  head (its output `withdrawn`). Then this job first reads the check runs of
  that head, with its token's `checks: read` (`owed`). When it finds an
  approval of the App for this pull request, it posts the comment of that
  withdrawal, or writes it again ([review.md](review.md), "Theorem's import",
  and "The comment of a withdrawal"). That comment has the run line of this run
  and its hold. This is so also after a maintainer's screen, on an item that
  is not an outsider's: `after_screen` and `owed` do not read `OUTSIDER`. When
  the read fails, the job gives only a warning, posts the comment or writes it
  again, and writes the hold all the same.
- The screen of this run did not pass the head of a pull request, and the post
  job after it completed the withdrawal of that head (its output `withdrawn`
  names the head). Then this job deletes each comment of that withdrawal after
  it writes the hold comment of the screen, whose line
  `<!-- review-screen-held <head> -->` carries the verdict ("The comment of a
  withdrawal"). When GitHub refuses the hold comment, this job fails, and the
  comment of the withdrawal stays. When the deletion fails, this job gives a
  warning, the comment stays, and the job goes on. After a newer word of the
  review, this job deletes no such comment for the hold of an answer (below).
- At its end, this job deletes the mark of its own run once no withdrawal of
  the head is owed (`unmark`). That is so when the post job completed that
  withdrawal, or when this job read no approval of the head ("The comment of a
  withdrawal"). When it cannot read the comments or delete a mark, it gives a
  warning, and a mark of its run stays. A stale hold of each task other than
  an answer keeps the mark of its run, because its head can become the head
  again ("Code notes: hold", a stale hold).
- The hold of a post job that did not finish, which can have posted the
  review, has the title **Automated work held.** Each hold of an approval,
  which runs no review, has that title too.
- An item of `HANDS_OFF` gets no label and no comment: the log of the run says
  that no review posted.
- A run by hand of a maintainer, of an outside item, with no screen (the route
  `review`), whose gather or review did not finish before a final verdict, is
  no hold and gets no hold comment. The label job gives back the state that
  the working job took off, so that the item is not left labelled as worked
  on. No review of that run posted, and its post job did not run.
- The post job of such a run whose review job failed, or that GitHub
  cancelled, after its final verdict ("When the post job runs") did not finish.
  Its hold has no marker, also at its first try, because a re-run of its run
  would run that review again. It has the text of each post job that did not
  finish, or of a call of the App that failed. A person at Theorem starts that
  work again. A comment of a withdrawal that the post job posted stays ("The
  comment of a withdrawal"), so a later relabel or review by hand of the head
  withdraws.
- The screen of this run held the head, and a word of a run that read the head
  later outranks this hold. That run shows a label ("The order of the words on
  a head"). Then this job writes no hold comment and changes no label. It
  writes one line in its log and in the summary of its run. It deletes the mark
  of its own run, as at its end. The block `words` of this job reads the
  words, with the read time of this run as its own time. It counts the newest
  label comment too ("The words").

  The hold of an answer gives way only to a word of an answer of a later read.
  That is an answer, whose first line is `<!-- review-answer <comment> -->`, or
  a hold comment of an answer. Its line `<!-- review-read <time> -->` gives its
  read.

  Each other word is a word of the review: a review, a hold comment of the
  review, a mark or the label comment. A word of the review does not answer
  the comment of the author, which still waits for its answer. So this job
  writes the hold comment of the answer and the label `review-held` over it,
  and its line in the log says so. That comment keeps the read of this run, so
  it does not outrank the newer word. Its sentence of the screen names that
  read, and its step of the author is the step of the kept state that stands
  when it writes ("The text of a hold comment"). The label job keeps it ("Set
  the label and the label comment").

  A mark names no task. The run of a mark can be an answer whose hold job has
  not run yet. That job then writes its hold over this hold comment, which has
  the older read, so the item keeps one hold comment of the answer. This job
  deletes only the mark of its own run, as at its end (`unmark`). The newer
  word can be a comment of a withdrawal of another run, so this job deletes no
  other comment of a withdrawal (`outranked`).

  A hold comment of a newer read stays as it is: this job posts a comment of
  its own beside it. A hold comment of a run that shows no label has the line
  `<!-- review-author unknown -->` or `<!-- review-author writer -->`. A
  writer's pull request gets neither on the hold of a screen that held its
  head.

This job writes only the word of the state that the hold ends in (its output
`state`), whatever the kind of the author. The label job asks the table of
`rules.py` what that word gives the item. For a hold that the workflow tries
again, the word is `held`, which no label shows. So no item keeps the label of
automated work in flight after its run ended. The item of a writer gets no
label of [review.md](review.md), "Labels", when the screen held a push or a
comment of an account without write access on it. But its label comment says
that it waits on Theorem, with the marker line
`<!-- waits-on-theorem: Sami -->`, which the view of Theorem reads (the table).

The word of the state, in this order:

- `screen`: a hold of the screen, also when its post job did not finish. The
  item waits on a person at Theorem.
- The state that the post job decided (also a state that it gave back): a hold
  of a call of the App alone after a post job that decided a state, and a hold
  of the post at `REVIEW_TRIES` tries whose state waits on the author.
- `held`: each other hold that the rescreen pass tries again. The item stays
  with the automation: it gets no label, and the hold comment gives the time of
  the next try.
- `stopped`: a review that the pass does not try again, each other post job
  that the pass does not try again (also the post job after a run by hand whose
  review job failed or was cancelled), a gather job that failed, a screen of a
  maintainer's item that could not sign in, and a catch-up that left its pull
  request closed. The item waits on a person at Theorem. For an answer, a
  kept state that waits on the author comes back in place of `stopped` ("The
  text of a hold comment").
- `screen`: each other hold. The item waits on a person at Theorem.

The `env` value `SCREEN_VERDICT_HELD` is `true` when the screen ran and its
verdict held the item (any verdict but `clean`). A screen job that failed gives
`false` here, unlike `SCREEN_HELD` of the post job. For the task `approve`, the
post job then only withdraws the approval of the head by the App. The screen's
hold keeps its text and the state `screen` when that post job does not finish.
The value reads nothing of the screen but its result and its verdict, as the
`if` of this job does.

The `env` value `SCREEN_FAILED` is `true` when the screen job failed, as for
the post job. An approval runs no review, so this value and
`SCREEN_VERDICT_HELD` tell the hold job that the post job of an approval owed
a withdrawal. The screen's hold keeps its text and the state `screen` when that
post job does not finish. After a screen job that failed at its sign-in, the
post job owes no withdrawal.

When a newer run of the item has a review job in the same concurrency group, it
cancels the review of this run, and that run decides, whoever asked for this
one. These runs share a group:

- `review-<n>`, the group of a review, a rescreen or a draft. It holds these
  runs:
  - the runs of the events of the item: `review #<n>`, and
    `review <head> by <account>` of a `pr` run
  - the catch-ups of the rescreen pass that review or draft:
    `catch up #<n> at <head12>`, `catch up #<n>`
  - the rescreens of the hold of the review: `rescreen #<n> of <account>`
- `answer-<n>`, the group of an answer. It holds these runs:
  - the comments of its author: `answer #<n> by <account>`
  - the catch-ups that answer: `catch up #<n> for <comment>`
  - the rescreens of the hold of the answer:
    `rescreen #<n> of <account> for its answer`

The approvals, the requests to resolve a merge conflict and the relabels reach
no review job. Only a run of `review.yml` by its own events counts: the pull
request of a fork can run its own copy of `review.yml` (event `pull_request`)
under any name. A run that decided nothing does not count either: its trust job
skipped, failed or was cancelled, or it routed nothing (its gather and hold
jobs skipped). The name of a `pr` run gives the head: the head of the item now
is the head of the newer run.

### The hold comment

A hold at the limit, at the cap, or of a screen that could not sign in gives
the time from which an event can start the screen again. The rescreen pass
starts the screen only within its limits (`rescreen.yml`):

- the `OUTSIDE_HOURLY_LIMIT` of the account
- one try of the held work in an hour
- a list of the runs of the last 3 hours that GitHub did not cut

A later hold (the limit of the account, or another cause) replaces this
comment, with its own time and cause.
After a review or an answer that did not finish after the screen passed, the
verdict of the screen stands, and the held work can run again within the same
limits. So can a post job that did not finish.

The function `retried <what>` of the hold step sets `tried`: the sentences of
the hold comment that say when `<what>` can start again. It can start again at
a run of the rescreen pass, from the time that the comment gives. That pass
reads open items, but it reads a draft pull request only for a hold of the
kind `transient`, `signin` or `post` (`rescreen.yml`). It re-runs the post
hold of a closed pull request or of a draft pull request while the OSS Verify
App approves the head of that hold
("Holds that are screened again"). A read of the item that
fails only warns, and gives the sentences of an open item.

For a closed item or a draft pull request, as GitHub gives the item now, the
sentences give no time. For a draft pull request, they say that `<what>` can
start again after the author marks the pull request ready for review.

For a closed item, they say that `<what>` can start again after the item is
opened again. Of the holds of a closed item or of a draft pull request, the
pass re-runs only a hold of the kind `post` with a head (`held_head`). For
such a hold, the next sentence says that the workflow can also start `<what>`
again by itself. It can do so while the App approves that head for Theorem's
import. For each other hold, a sentence says that the workflow does not start
`<what>` again by itself while the pull request is a draft, or while the item
is closed.

The marker of the hold stays. The pass tries the item again when it is open,
or ready for review. For a closed pull request or a draft pull request, it
can also re-run a post hold, as above.

Each hold comment gives the sentences of `tried` a paragraph of their own, so
that no paragraph has more than 6 sentences. `retried` also sets `again`, the
last sentence of that paragraph. It is true of a hold comment that a later hold
of the same held work replaces: a hold of the other held work has a comment of
its own.

`again` names the held work as the title does (`named`): the automated review
or the automated answer. Under the title of held work, it names what the
sentence before it names, `<what>`: that work can be no review at all, or a
review that posted. Each other hold of an approval names the approval. A later
hold for another cause leaves a screen's hold as it is, so a screen's hold has
no `again`.

The time in the comment is 67 minutes after the hold job writes it. The
rescreen pass can take a hold with a marker once its comment is an hour old,
to the second. The pass runs at a run that an event of the repository starts,
on no schedule. The hold job writes the comment within its 5 minutes
(`timeout-minutes`), or in the seconds that a cancel at that limit takes. The
time drops its seconds. So the time is an hour, the 5 minutes, a minute for
the cancel and a minute for the seconds. No program reads this time: the pass
reads the time of the comment itself (its `updated_at`).

### The text of a hold comment

The title names the held work. A post job that did not finish can have posted
the review already. So the hold of such a post job has the title
**Automated work held.**, and its sentence `again` names what `tried` names.
A screen's hold and a sign-in's hold ran no review, and keep the title of the
review. Each hold of an approval has the title of held work. Its sign-in hold
names the work in full: the approval of the checks of this pull request.

The text of each case:

- A catch-up closed its pull request and could not open it again (the output
  `closed` of the post job). A re-run of the failed jobs would delete this
  hold and leave the pull request closed. The rescreen pass reads open items
  alone. So the hold has no marker, and the item waits on a person at Theorem
  (the state `stopped`), who tries to open the pull request again. GitHub can
  refuse, for example after a deletion or a force-push of the head branch.
  When the pull request is open again, its `pr` run starts the review.
- A maintainer asked for the screen, and its sign-in failed. The screen judged
  nothing, so the hold does not say that the screen did not pass the item. It
  has no marker. As after a gather job that failed, the item ends in the state
  `stopped`. A post job after it that did not finish changes neither.
- The sign-in of the screen failed in this attempt of this run (`signin`, from
  `counts_try`). The screen read nothing and gave no verdict, also when the
  post job after it did not finish. The rescreen pass re-runs the failed jobs
  of this run with no person, and the hold counts no try. So the hold is the
  sign-in's, never a post hold or a screen's hold. A failed sign-in of the post
  job as the OSS Verify App is never this sign-in.
- Only a call of the OSS Verify App failed. The review, the answer or the fix
  posted, and the post job decided the state. The item keeps that state, whose
  label comment says what the author does. The hold comment says what did not
  complete. The rescreen pass re-runs the failed jobs of this run, and the post
  job reads again what posted. The hold counts one try.

  At `REVIEW_TRIES` tries, the hold has no marker, and a person at Theorem
  starts that call again. After a run by hand whose review job failed or was
  cancelled (`retries`), the hold has no marker at once.

  In this case, a run of a writer or of an unknown author writes no label
  comment, or only the label comment of `import`. It writes `import` only when
  it withdrew another approval of the head before that call failed. That label
  comment does not say that an approval stays. So after a failed withdrawal,
  the hold comment of such a run says more. It says that the approval stays
  until the review workflow or a person at Theorem withdraws it.
- The post job failed, or was cancelled ("A writer job that GitHub cancels"). The
  rescreen pass re-runs the failed jobs of this run, and the post job reads
  again what posted. The hold counts one try, but not after the own sign-in of
  an approval as the App. At `REVIEW_TRIES` tries, the hold has no marker. A
  run with no run of its own event to name names itself: a reply, a request to
  resolve a merge conflict, or a run by hand.

The first sentence of a post hold says what did not finish. For an approval,
that is the approval of the held runs of its head, which can stop after it
approved some of them. For each other task, it is the work of the run, which
posts no comment for a draft, a catch-up or a relabel. The text says that the
run stopped. That is also true of a post job that GitHub cancelled in its
group.

On a pull request of a writer or of an unknown author, after a review job
that ran, two sentences come next ("Code notes: hold", `left`). The first
says that the review workflow may need to withdraw an approval of the head
for Theorem's import. The second says who checks that: the next try of that
work, or a person at Theorem when no pass tries the hold again. The hold of
attempt 1 reads nothing, so the text does not say that an approval stands.

The next sentence is the next step of the author ("The next step of the
author"), in this state of the item:

- After a request to resolve a merge conflict: `conflict`. If the pull
  request still has a merge conflict, the author resolves it and pushes.
- After a posted review that asks the author for a change (the state `change`,
  `fix-stop`, or `fix` for a posted fix): that state. The author makes that
  change and pushes it. After a posted reply (`replied`): if a question stays
  open after the reply, the author writes it in a new comment. A state that an
  answer gave back (`POSTED`) and that asks the author for a step counts in
  the same way. `replied` is the exception (below).
- After an answer or a relabel while the item keeps such a state: the kept
  state (below). That is `change`, `fix`, `change-soundness`, `fix-soundness`,
  `fix-stop` or `conflict`. An answer and a relabel can each give that state
  back. So at `REVIEW_TRIES` tries the item gets that state back, as the post
  job of each gives it back.
- `replied` is no such state for an answer, also when the answer gave it back
  (`POSTED`). The answer is the answer to the question that the author wrote
  after the reply. So the hold does not ask the author again for that
  question, and at `REVIEW_TRIES` tries it ends in `stopped`.
- After the step "Post the review, or replace the one posted before" failed
  or was cancelled, with no state: `maybe`. That step can stop after it posted
  the review, for example when its read of the head fails. GitHub marks the
  step that runs at a timeout or a cancel as cancelled, not as failed. The
  hold job reads the steps of the post job of this run. Only a review and a
  rescreen run that step. For them, a read of the steps that fails gives
  `maybe` too.
- After the step "Post the fix as suggested changes" failed or was cancelled,
  with no state that waits on the author: `maybe-fix`. That step can stop
  after GitHub made the review of the fix, for example at an HTTP 504. For an
  answer on a pull request, a read of the steps that fails gives `maybe-fix`
  too. An issue gets no fix, so for an answer on an issue, that read gives
  `unread`.
- After the step "Post the approved reply" failed or was cancelled:
  `maybe-reply`. That step can stop after GitHub made the comment. The text
  says that the reply may have posted, and that a person at Theorem checks
  whether it posted. It gives no step of the author. For a reply, a read of
  the steps that fails gives `maybe-reply` too.
- In each other case: `change` when the newest review of the head asks for a
  change (below). Else a state that needs nothing of the author, so the author
  needs to do nothing.

Each other hold gives the next step of the author too, but the hold of a call
of the App alone. Its text says which call of the App did not complete, and
what comes next. A screen's hold gives the state `screen`, which needs nothing
of the author. A screen's hold of an answer gives the step of the kept state
(below) instead. So does each other hold of an answer or of a relabel, for
example a hold at the limit. The label comment of `screen` of an answer gives
the step of the state that that label comment keeps, by the same rules, and
`settled` is one of them ("The next step of the author"). For every task, the
label comment of `screen` also gives the step of a change that still stands
(same section).

Each of these holds of a pull request also gives that step, for every task.
When the hold gives no other step, it reads the newest review of the head.
When that review asks for a change, the hold gives the step of `change`
(`settled` with a second word). So the screen's hold and its label comment
give the same step.

The label comment of `held` sends the author to the hold comment. A hold
that ends in `stopped` gives its step of the author as its output `maybe`, so
the label comment of `stopped` gives that step too. The stop finds that step
in the text of the hold comment ("Say in the hold comment that the held work
stops").

The hold reads that review also after it dropped a blocking finding at
another head than the head now. The author pushed after that finding, and a
review of the head now can ask for a change. Then the hold gives the step of
`change`. With no review of the head now, the hold gives no step of a change.
The label comment reads the newest review in the same way after it drops
such a finding ("The next step of the author").

A blocking finding that the newest review settled gives no step, because
that review asks for no change.

A hold of an answer or of a relabel whose kept state is `screen` follows the
same rule. Its label comment can give the step of `change` in its text. When
the line `repo-pairs-import-from` names another head, the hold drops that
step (`hedge`). It then reads the newest review of the head, and it gives the
step of `change` when that review asks for a change.

The hold job still writes the stale hold of an answer ([review.md](review.md),
"Labels"). That hold gives each of these steps for the head that the pull
request has now, not for the head that its run read ("Code notes: hold", a
stale hold).

With no other step and no review of the head now, that hold gives the step
of `unread`, whatever state the item keeps. It does not say that the author
needs to do nothing. The author can push the head of its run again, and a
review of that head can ask for a change.

The review of a person at Theorem after a screen's hold does not wait for that
step of the author. The screen's hold and its label comment give that step in
this order. First they say that a person at Theorem reviews the item. Then
they say that the author does not need to wait for that review,
and give the step. With no step of the author, the text ends with "Next, a
person at Theorem reviews this item.". The step of `maybe-reply` is no step of
the author.

The screen's hold of an answer names the read of its screen. Its text says
"The automated screen read this item at <time>: The automated screen did not
pass it, so the automated answer did not run." The time is `READ`, in the
form of the time of the next try, as in "2026-11-28 11:07 UTC". The words
before the colon name the read of that verdict, in the same sentence as the
verdict. With no `READ`, the hold has no read to name, and the words before
the colon are not there. The trust job gives its start time to each run that
it routes, so such a run has a `READ`.

A review of a later read can pass the item, and the hold of the answer stays
beside that review ("The hold job"). The sentence names the read, so it stays
true beside that pass. The screen's hold of a review does not name its read.
Beside a newer word, that hold gives way ("The hold job").

On a draft pull request, the author can mark the pull request ready for
review, and the held work can then start again. So no hold of a draft says
that the author needs to do nothing. The sentences of the next try of a draft
say that the held work can start again after that mark.

Some holds of a draft have no next try: the hold after a gather job that
failed, and the screen's hold, of a review and of an approval. These holds
say that the review or the screen can start again after the author marks the
pull request ready for review (`ready`). The mark starts a new run of the
head, but no answer. So the hold of an answer does not say it.

A hold at `REVIEW_TRIES` tries has no next try either. It says that the held
work does not start again by itself, and that a person at Theorem starts it
again. On a draft, it then says that a new run of the review workflow can also
start after the author marks the pull request ready for review (`next_run`).
The hold of an answer does not say it. Neither does the hold of a request to
resolve a merge conflict (below).

At the mark of ready for review, GitHub starts a `pr` run of the head. The end
of that run starts a run of the review workflow, which can review the head.
`screen-start.yml` starts the rescreen pass for the pull request at the same
event. When GitHub holds the `pr` run, the pass can start the approval of the
held runs. The hold has no marker, so no pass re-runs the held work itself,
and the sentence names a new run.

With a merge conflict, GitHub starts no `pr` run. The hold job of the request
to resolve that conflict succeeded, so that run settled the request at that
head. So the pass starts no new request at the head, and no run starts at the
mark.

A hold of an answer or of a relabel gives back the kept state in the same way.
That is the state that stands when the hold writes, not `WAS`, the state when
the working job ran. Another run can write a newer state between those two
jobs. So the hold step reads the newest label comment of `github-actions[bot]`
as the label job reads it. The kept state is its line `review-state`, or its
line `review-was` while it shows `working` or `held`.

The hold step takes `WAS` only when the item has no label comment. `WAS` is
empty where no working job ran, as for an answer at the limit. It is also
empty after a working job that failed before it gave `was`. The read gives
`unread` ("The next step of the author") in two cases:

- The read fails. Then the hold also takes `unread` in place of `WAS`.
- The item has comments of `github-actions[bot]`, but no label comment, and
  there is no `WAS`. Then a review or a hold comment can ask the author for a
  change.

An item with no comment of `github-actions[bot]` and no `WAS` has no step of
the author.

When the read fails, the hold gives no step of a state that the post job gave
back (`POSTED`, with `POSTED_BACK`). Else the hold step checks three things:

- The line `repo-pairs-import-from` of the label comment can name a blocking
  finding at another head than the head now. That finding is of an older
  head, so the hold gives no step of it. This is so for the kept state, and
  for the same state that the post job gave back (`POSTED`, with
  `POSTED_BACK`). The hold then reads the newest review of the head now, and
  gives the step of `change` when that review asks for a change (above).

  A label comment of `stopped` can give the step of `change` in its text
  (below). With such a line, the hold gives the step of `unread` in its place,
  because that label comment records no head of its step. The hold reads that
  text only while the newest label comment still shows `stopped`. That is so
  where no working job ran, as at the limit, and after a working job that
  failed before it wrote. After a working job that wrote, the hold reads the
  text of `working`, which gives no step of `change` with such a line. For an
  answer, that job runs on the route `screen`, and for a relabel, on the route
  `post`.

  A label comment of `screen` gives the step of `change` in its text for the
  blocking finding of that line, or for the newest review of the head ("The
  next step of the author"). With that line at another head than the head
  now, the hold drops that step (`hedge`). It then reads the newest review of
  the head now, as a hold with no kept step does. When that review asks for a
  change, the hold gives the step of `change`.
- A review of a later read can stand beside a label comment that still keeps
  a blocking finding. The label job of that review did not run yet, or it gave
  way to a newer word. When that review asks for no change, the hold gives no
  step of the finding. The shared rule `settled` decides it ("The next step of
  the author"). The label comment and the stop call the same rule.

  This rule is so also for the step of `change` that the text of a label
  comment of `stopped` or of `screen` gives (below). It is so for the same
  state that the post job gave back, too. The hold gives `settled` the
  comments of the read of the label comment, so a failed read gives `unread`.
- The kept states `stopped` and `screen` carry no step. But the text of the
  label comment can give the step that the hold or the stop of an earlier run
  kept, or that the screen's hold of an earlier answer kept: `maybe`,
  `maybe-fix`, `maybe-reply`, `unread`, `change` or `conflict`. The hold finds
  that text as the label job does (`asked_in`), and gives that step. The step
  of `maybe`, `maybe-fix` or `maybe-reply` then starts with "An earlier run"
  in place of "The run", because that earlier run, not this run, may have
  posted the review, the fix or the reply. A hold that ends in `stopped` gives
  that step as its output `maybe`.

Under `REVIEW_TRIES` tries, the label shows `held`, whose text sends the
author to the hold comment. For an answer or a relabel, that text also gives
the step of the kept state ("The next step of the author"). A screen's hold
ends in `screen`, also when its post job did not finish. A hold of a call of
the App alone keeps the state that the post job decided.

At `REVIEW_TRIES` tries, each other post hold ends in the state that asks the
author for a step ([review.md](review.md), "Labels"), or else in `stopped`.
That state is the posted fix, change, stop after 2 fixes (`fix-stop`) or
reply, or the state that an answer or a relabel gives back. It can also be the
conflict of a request to resolve it, also when that request did not post. Its
label comment then says what the author does.

After `maybe`, `maybe-fix`, `maybe-reply` or `unread`, the hold at
`REVIEW_TRIES` tries ends in `stopped` with the output `maybe`. Its value is
`true` after the review, `fix` after the fix, `reply` after the reply, or
`unread`. After the step of a label comment of `stopped` (above), the value can
also be `change` or `conflict`. The label job reads it as `MAYBE`. The label
comment of `stopped` then gives the same step as the hold comment, not that the
author needs to do nothing.

A maintainer's run by hand with no screen (the route `review`) gets no hold.
The state that the working job took off comes back, or `held` while a hold
that the pass tries again waits, since that hold comment gives the time. A post
job of such a run that did not finish is a hold, as for any other run. After a
review job that failed or that GitHub cancelled, that hold has no marker
(`retries`). A review job with a final verdict reaches the hold job only
through such a post job. So in the other case, no review of the run posted, and
the post job withdrew nothing.

The hold job reads the newest hold comment of the task of its run: the
answer's, or the review's. This hold replaces that comment. The read gives the
id of the comment. For a hold that this run wrote in an earlier attempt, it
gives the tries, and this attempt counts on from them. For a screen's hold of a
pull request, it also gives the head that the screen held (its line
`<!-- review-screen-held <head> -->`) and the text of the comment, which a hold
that keeps it reads.

A screen's hold that gets the line of a call of the App keeps its text, with no
marker line and no line of an earlier call. Then come the line of this call
with `tried`, but not the sentence `again`, since a later hold for another
cause does not replace this comment. Then come the line of the head of the
screen, and the marker of a post hold, which a hold at `REVIEW_TRIES` tries
does not have.

## The label job

The label job sets the label of the state that this run ends in
([review.md](review.md), "Labels"), with its label comment, from what the post
job or the hold job decided. It is the one write of them in this run after the
start of the run, where the working job took the state label off. The row of
the table of `rules.py` for the kind of the author, the route (the task) and
that state says what the job writes. For an author whose access GitHub did not
say, it writes nothing. For a writer, it writes no label, and no label comment
but for a screen's hold of a review. The job holds no model.

Each end write of the state label and the label comment of an item is the write
of this job. The job runs in the write group of the item ("The write group"),
so no two runs write them at once.

For a catch-up of a head, the label comment also records that head
(`<!-- review-catchup <head> -->`), whatever the run ends in. It records the
head after the close and reopen of the catch-up ran, or after the screen of a
catch-up from the API ran. So the rescreen pass catches each head up once,
however long ago. A head whose close and reopen did not run (the OSS Verify App
has no key) gets its catch-up later.

A run with no state of its own gives back the state that its working job read:
an answer that changes no state, a relabel, or the run by hand of a maintainer
with no decision. It writes that state only while the label comment still shows
that automation works on the item (`working`, or `held`). A newer run that set
a state since keeps its state. When the label comment shows the state given
back already, the step writes nothing, and its log says so. A hold that keeps
the screen's hold of another run gives back the state `screen` in this way
("The read of the label comment").

A state that the decision at one head gave comes back only while the pull
request is still at the head of the line `repo-pairs-import-from` of the
comment, which the decision writes. Such states are `approved`, the states of
Theorem's import, `withdrawn`, and `fix-stop`, which counts the fixes since
the last push of the author. After a push, the comment continues to show that
automation works on the item, until the run of the new head sets a state. The
line `repo-pairs-import-paths` of the comment names the head now, also with
no decision there. The states `runs` and `runs-app` are the held runs of a
head that a person at Theorem approves. They also come back only at the head
of their line `review-runs`: the runs of a new head get an approval of their
own.

A blocking finding (`fix`, `change` and their soundness forms) can come back.
It does not when the line `repo-pairs-import-from` of the comment records a
blocking finding at another head than the head now. The push after that
finding can have made the change. The text of `working`, `held` or `screen`
then gives no step of that finding either. It gives the step of `change` only
when the newest review of the head now asks for a change. Nor does such a
text give the step of a finding that the newest review settled (`settled`,
"The next step of the author").

For the task `stop` (the route `stop`, which no other job takes), this job
first rewrites the hold comment that the stop is for, in the same group. It
does this for any item, the item of an outsider or not. It then gives the item
the state `stopped`, as the table says. When that comment is a screen's hold of
the head that the pull request has now, it gives the state `screen`: that hold
stays the screen's. The stop of the held work of an answer keeps the state of
the label comment when that state waits on the author. "Say in the hold comment
that the held work stops" tells how.

The jobs that wait in the write group run in the order in which they started
to wait ("The write group"). No job cancels a job that waits while the queue
has room. So the label job of each run runs in its turn. That order does not
decide which state stays.

The label job of each run reads the words on the head again. It writes only
when no word of another run that shows a label outranks its state ("The order
of the words on a head"). The exception is the state `screen` beside a mark.
The label comment is one of these words. So the label follows the newest word,
also when the label job of an older run comes last.

That is so also when no other comment keeps the read of the word that the
label shows. For example, a review of a writer can replace the review comment
of that word, and its run can withdraw the approval of that word.

Some label jobs write nothing ("Set the label and the label comment"). An
example is the label job for an author whose access GitHub did not say
(above). Another is the label job of a run when a word of another run that
shows a label outranks its state. The exception is the state `screen` beside a
mark: the label job writes that state.
A label job that GitHub cancels because the queue is full writes no label and
no label comment ("A writer job that GitHub cancels").

### The label comment

The label comment is one comment of this workflow on an item. The workflow
edits it in place. It says what happened, what the author needs to do, what
the next step is, and who takes that step ([review.md](review.md), "Labels").
The working job and the label job write it with the same functions (the
block `labels` of each).

- Its first line is `<!-- review-label -->`.
- Its second line is `<!-- review-state <state> -->`, the state whose text it
  shows.
- When the item waits on someone, its last marker line is
  `<!-- waits-on-author -->` or `<!-- waits-on-theorem: <who> -->`. `<who>` is
  Sami, or the handles of the code owners for their approval. The view of
  Theorem of the outside items reads this line.

The comment keeps its marker lines of other kinds:

- `issue-reply-posted`
- `repo-pairs-import-paths`, and `repo-pairs-import-paths-at`, the time of
  that decision
- `repo-pairs-import-from`, the state of the review that the decision took,
  and whether a screen passed the head
- `review-answered`
- `review-catchup`, the head of the last catch-up of a head by the rescreen
  pass
- `review-owners`, the code owners of the changed steering files whom the text
  of a state of their approval names
- `review-read`, the time when the run of the word that the state shows read
  the head ("The read of the label comment")
- `review-runs`, the head whose held runs a person at Theorem approves

With no label, the comment keeps the state of the label that the workflow
removed, in the line `<!-- review-was <state> -->`. It keeps that line through
each label of no state after it. So the run that settles the item can give
that state back.

The row of the table of `rules.py` for the kind of the author
(`AUTHOR_KIND`), the route (`TASK`) and the state gives the label, and whether
the comment gets a write:

- An outsider gets the label of its state.
- A writer gets no label and no comment. There are two exceptions. One is the
  comment of a screen's hold of a review, which waits on Theorem with no label.
  The other is the state `import` in place of `approved` after a withdrawal
  ("The order of the words on a head").
- When GitHub did not say the access of the author, the item keeps its label,
  and the run writes no label.

### The read of the label comment

The line `<!-- review-read <time> -->` of the label comment of a pull request
keeps the read of the word that its state shows. It is a marker line, as the
lines above. With that line, the comment is a word on the head ("The words").
These are the writes of that line:

- With a state of the word of its own run, the label job writes the read of
  its run (`READ`).
- A state that gives no word keeps the line of the comment that it rewrites.
  Such states are `working`, `held`, `stopped`, `conflict`, `runs`,
  `runs-app` and `withdrawn`. The working job keeps the line too. So when a
  later run gives back the state of the line `review-was`, that state has the
  read of its own word.
- A state given back (`BACK`), the state of a stop, and the state of a relabel
  keep the line of the comment that they rewrite. They are not the word of the
  run that writes them. The stop and the relabel have no gather job, so they
  have no read of their own.
- A marker line alone (`mark`) keeps the line.
- A hold for another reason that keeps the screen's hold of the head (the
  hourly limit of the account, say) gives back the state `screen` (`BACK`).
  That state shows the hold of another run, so the comment keeps its line:
  the read of that hold. After a post job that did not finish, such a hold
  does not give the state back. It writes the read of its own run, which fails
  closed.
- A run of a writer or of an unknown author can write the state `import` in
  place of `approved`. It then writes the newest read of the approvals that
  its post job withdrew (the output `approval`). That read is the read of the
  pass that the label shows.

  The label job of that pass writes no label comment when the item has none,
  because the state `approved` gets no new comment. Also, the review of the
  writer can replace the review comment of that pass. Then only this line keeps
  the read of that pass. When the post job gives no such read, the comment
  keeps its line, and a new comment has none.

A label comment with no such line, such as one from before this line, is no
word.

### The next step of the author

Most texts that tell the author what to do take the next step of the author
from one function, `next_step`. These texts are the hold comments, the
rewrites of the stop, and the label comments. The request to resolve a merge
conflict writes its own step, "Resolve the conflict and push.". So do the texts
of `will-fix` and of a draft pull request ("The states of the label comment"),
and the hold of a draft pull request ("The text of a hold comment").

The hold step, the stop step and the block `labels` of the working job and of
the label job each hold a copy of `next_step`. Each copy is between the lines
`# next_step` and `# end of next_step`. The copies are the same.

Each copy also holds `settled <head> [<none>]`, the one rule of the newest
review. Its standard input is the comments of `github-actions[bot]`, each body
as a JSON string. It finds the newest review of `<head>` by the line
`review-read` of each review. A review with no such line does not count.
`settled` is true when the verdict of that review asks for no change. The
verdicts `change`, `fix`, `fix-stop`, `will-fix`, `change-soundness` and
`fix-soundness` ask for a change (`BLOCKING` of `rules.py`). With no review of
`<head>`, `settled` is false. With a second word that is not empty, it is true
then.

A kept blocking finding at `<head>` comes from a review of `<head>`. The
newest review of `<head>` read that head at the read of that review or later.
So `settled` is true when that newest review asks for no change, whatever the
reviews before it gave. `settled` does not read the line `review-read` of the
label comment. That line can be the read of a pass, after the label job of
that pass ran. It can also be the read of a later screen's hold.

When `settled` is true, a kept blocking finding at the head now (`fix`,
`change`, `fix-stop` or a soundness form) gives no step. The step of `change`
that the text of a label comment of `stopped` or of `screen` gives goes in the
same way, and so does the step of `change` that the text of the hold comment
gives to the stop. The hold step, the stop step and the block `labels` each
call `settled`, and no step holds a rule of its own for it. The hold job has
no checkout, so it cannot run `rules.py`. That is why the rule is in this
block.

Each caller reads the comments for `settled` as follows:

- The hold step of an answer or a relabel reads them once, for the label
  comment and for `settled` ("The text of a hold comment"). The hold of each
  other task on a pull request reads them once, for `settled`. When that read
  fails, the hold gives the step of `unread`.
- The block `labels` reads them for a kept blocking finding, at the head now
  or at another head. It also reads them when a label comment of `screen` of
  a pull request keeps no step (below). When that read fails, the text gives
  the step of `unread`.
- The stop reads them once (`settled_now`), for the kept blocking finding of
  an answer at the head now, and for the step of `change` of the text of its
  hold comment at the head now (`hold_head`). When that read fails, the stop
  gives the step of `unread`, and gives no state back.

`next_step <state>` gives the step for a hold comment, which names the author.
`next_step <state> you` gives it for the label comment, which speaks to the
author. `<state>` is a state of the label comment, or one of these values:

- `maybe`: the run may have posted the automated review before it stopped.
- `maybe-fix`: the run may have posted the automated fix before it stopped.
- `maybe-reply`: the run may have posted the approved reply before it
  stopped.
- `unread`: the hold step could not read the state of the item.

In the label comment, the step of `maybe`, `maybe-fix` or `maybe-reply` names
"a run of the review workflow" in place of "the run". The label comment of
`working` can give that step while other automated work runs, so it names no
work that runs now.

For `working`, a third argument gives the state that the label comment keeps
(`next_step working you <kept>`). When that state asks the author for a step,
the text of `working` gives the next step of the author in that state. Such a
state waits on the author, or it is `fix-stop`, whose text asks the author for
a change too. The block `labels` gives that argument only for an answer and
for a relabel, since each of them can give the kept state back. Each other run
that works on the item decides a new state, for example the review of a new
head. So its text of `working` says that the author needs to do nothing now.
These kept states give no step of their own there:

- `replied`: the answer is the answer to the question that the author wrote
  after the reply.
- A blocking finding whose line `repo-pairs-import-from` (`fix`, `change` or
  `fix-stop`) names another head than the head now ("The label job").
- A blocking finding that the newest review settled (`settled`, above).
- `stopped` and `screen`: the step that the text of that label comment gave
  comes back in its place (`asked_in`). That step is `maybe`, `maybe-fix`,
  `maybe-reply`, `unread`, `change` or `conflict`. The label comment of
  `screen` keeps no line `review-was`, so only its text keeps that step.

The label comment of `stopped` gives the step that its hold or its stop gave
(`MAYBE`), as the text of `working` gives it. It reads no head for that step.
When an answer or a relabel gives `stopped` back, that step comes from the
text of `working`. After the screen's hold of an answer, the label comment of
`screen` gives the step of the kept state. It does so as the text of `working`
does.

For every task, a label comment of `screen` of a pull request can keep no
step. So can the text of `working` of an answer or of a relabel, when the
state that the item keeps gives no step, such as `person`. Then the block
`labels` reads the comments. When the newest review of
the head now asks for a change, the text gives the step of `change`
(`settled` with a second word). The block reads that review in the same way
after it drops a kept blocking finding at another head than the head now
(`blocked`). It does so for each text that gives a kept step: `working`,
`held` and `screen`. With no review of the head now, the text gives no step
of a change.

A kept step that `settled` drops gives no step, because the newest review of
the head asks for no change. Three cases need the read of the newest review:

- A blocking review can stand with no label comment that keeps its state. That
  is so when the label job of its run gave way to a mark that the post job of
  another run wrote ("The words").
- After a blocking review, the run of an answer whose screen holds the head and
  the run of a review can read the head at one time. Then the hold wins the
  tie, so the run of that review posts no review. That run gives the state
  `screen`, and its label job writes it after the label comment of the answer.
- The label comment keeps a blocking finding at an older head, and the author
  pushed. The post job of a review of the head now can post a blocking finding
  before the label job of its run writes that state. The run of an answer or
  of a relabel can write its hold comment and its label comment between those
  two jobs.

The label comment of `held` of an answer or of a relabel gives the step of the
kept state too, as the text of `working` does, after its other sentences. So
the step of `stopped` or of `screen` stays in the text after a hold. A later
hold, `working` or `screen` finds that step there again.

The next step of the author in each state:

- `maybe`: if the review that the run may have posted asks the author for a
  change, the author makes that change and pushes it.
- `maybe-fix`: if the run posted the fix, the author applies its suggested
  changes, or pushes another change.
- `maybe-reply`: no step of the author. The text says that a person at
  Theorem checks whether the reply posted.
- `unread`: if a comment of the review workflow asks the author to do
  something, the author does that.
- `fix`, `change`, `fix-soundness`, `change-soundness` and `fix-stop`: the
  automated review posted a blocking finding, or a fix as suggested changes.
  The author makes the change and pushes it. The label comment of a fix tells
  the author to apply the suggested changes, or to push a change of their own.
  `fix-stop` is a review that still fails after 2 fixes.
- `conflict`: the author resolves the merge conflict and pushes. A hold
  comment says this only for a pull request that still has a merge conflict.
- `replied`: if a question stays open after the reply, the author writes it in
  a new comment. The hold, the stop and the text of `working` of an answer
  give no such step, since the answer is the answer to that question.
- Each other state: the author needs to do nothing. The held runs of a head
  (`runs` and `runs-app`), and each state that waits on a person at Theorem,
  are such states. The label comment of some of them adds "now", or "for
  those points now" for points for Theorem.

No text says that the author needs to do nothing unless `next_step` gives
that step. A text that cannot tell what posted gives `maybe`, `maybe-fix` or
`maybe-reply`. A text that cannot tell the state of the item gives `unread`.
No text gives a step of a review of an older head.

The soundness section of a review ([review.md](review.md), "The soundness of
a Rocq proof") tells the author that this point needs nothing of them. That
sentence is about one point of the review, and is no next step of the item.

### Say in the hold comment that the held work stops

This step does the task `stop`, which the rescreen pass starts (`rescreen.yml`,
and [review.md](review.md), "The rescreen pass"). It rewrites the hold comment
of a held work whose rescreens settled nothing, `REVIEW_TRIES` of them since its
hold. The rewrite has no marker, so no later pass picks it. It says that a
person at Theorem starts the next run of the held work.

The trust job read that hold and counted those rescreens. This step writes only
while that hold is still the newest of its held work, by its time. A hold
written since (its last rescreen ended in a new hold after all) counts from its
own time, and the next pass decides again. The rewrite keeps the first lines of
the comment: its held work, and when its run read the conversation. The item
keeps `review-held`.

When the marker of the hold, or its line `review-screen-held`, named a head,
the rewrite keeps that head in the line `<!-- review-hold-head <head> -->`,
after the first lines ("The hold job"). So the step "Take the label
review-held off" can still withdraw an approval of that head.
On a pull request, a marker that named `-` gives the line with the head `-`,
when no line `review-screen-held` names a head. The run of that hold read no
head. So the step "Take the label review-held off" of a later review deletes
the rewrite with no withdrawal.

After the rewrite posted, the step gives the state `stopped`, which the next
step sets on an outside item, as the hold job does for a review that does not
start again. So the label comment says what the hold comment says. Before the
next step of a person at Theorem, the rewrite gives the next step of the
author in that state. "The next step of the author" gives those steps.

The stop reads the text of the hold comment that it rewrites. When that
comment gives the next step of `maybe`, `maybe-fix`, `maybe-reply`, `unread`,
`change` or `conflict`, the rewrite gives it too. The step of `maybe`,
`maybe-fix` or `maybe-reply` says that a run may have posted the review, the
fix or the reply. That step starts with "The run", or with "An earlier run"
when the hold gave the step of a label comment of `stopped`. The stop finds
each form. The step of `change` comes from a hold after a review or a fix that
asks for a change.

The stop judges that step of `change` by the head of the hold. It judges the
step of `maybe` and of `maybe-fix` in the same way, because the review or the
fix that may have posted is a review or a fix of that head. That head is the
last word of the marker of the hold comment,
`<!-- review-held-<kind> <run> <tries> <by> <head> -->`. The hold gave its step
for that head. The stop does not judge that step by the line
`repo-pairs-import-from` of the label comment. Only the import step writes
that line. An answer can post at the head now and leave that line at an older
head. So can a run whose post job failed before the import step.

When the head of the hold is the head now, the rewrite gives the step. When
it is another head, the rewrite gives no such step, because the push of the
head now can have made that change. When the stop cannot read the head now
for the step of `change`, it gives the step of `unread`. For the step of
`maybe` or `maybe-fix`, a read that fails keeps that step, because that step
only says that the review or the fix may have posted. But the stop of an
answer can read the head first, for a blocking finding that the label comment
keeps (below). When that read fails, the stop gives the step of `unread` in
place of each other step.

For the step of `change` at the head now, the stop also calls `settled` ("The
next step of the author"). When the newest review of that head asks for no
change, that review settled the change, and the rewrite gives no such step.
That is so also when the label comment shows the state of that pass, or of a
later screen's hold. When the stop cannot read the comments for `settled`, it
gives the step of `unread`.

The last word `-` names no head. An issue has no head, and the trust job gives
an answer no head, so a hold of an answer at the limit has `-` too. For `-`,
the rewrite gives the step of `maybe` or of `maybe-fix`. But it gives the step
of `unread` in place of the step of `change`. The hold of an answer took that
step from the label comment, and a later review can have settled that change.
The stop cannot judge that step by a head. While the label comment keeps that
change at the head now, the stop gives the step of `change` (below).

For a hold comment with the line `review-screen-held`, the stop reads the head
first (below). When that read fails, the stop writes only an error line in its
log.

A hold comment of an earlier version of `review.yml` has an older text of
`maybe-fix`: "If that fix asks the author for a change". The stop finds that
text too, and the rewrite then gives the text of `maybe-fix` now.

The rewrite then calls that run "the held run", or "an earlier run" when the
hold comment does. For the hold of one review or answer, it says that the
automated work of this item did not finish after the hold. It says "work" in
place of "review" or "answer", because the review or the fix may have posted.
For the runs of one name ("The stop"), the rewrite keeps the sentence `undone`
of that work, and then names the held run. The step also gives the output
`maybe`: `true` after the review, `fix` after the fix, `reply` after the
reply, or else `unread`, `change` or `conflict`. The step "Set the label and
the label comment" reads it as `MAYBE`.

The stop of the held work of an answer is different when the label comment
keeps one of these states: `change`, `fix`, `change-soundness`,
`fix-soundness`, `fix-stop` or `conflict`. `fix-stop` waits on Theorem, but
its text asks the author for a change too. The step reads that state (`kept`)
as the label comment shows it, or from its line `review-was` while it shows
`working` or `held`. A blocking finding whose line `repo-pairs-import-from`
names another head than the head now is no such state. Neither is a blocking
finding at the head now that a newer review settled (`settled`, "The next step
of the author"). The rewrite then gives the next step of the author in that
state.

When the label comment shows that state, the step gives no state. So the step
"Set the label and the label comment" does not run, and the label comment
keeps its state.

`replied` also waits on the author, but the stop does not keep it. The held
answer is the answer to the question that the author wrote after the reply. A
person at Theorem starts that answer again, so the stop gives `stopped`.

While the label comment shows `working` or `held`, the step gives that state,
and the step "Set the label and the label comment" writes it. For each such
state, the table of `rules.py` has a cell of the route `stop` with the label
and label comment of the route `answer`. The stop changes no check run, so
these cells withdraw nothing. So no label comment of `held` stays after the
stop.

What a person at Theorem can do next goes to the log and the summary of this
run, never into the comment. The step fails once, so that someone sees it. The
hold comment of an item of `HANDS_OFF` stays as it is.

A screen's hold of the head that the pull request has now stays the screen's
([review.md](review.md), "Labels"). Such a hold has the line
`<!-- review-screen-held <head> -->`, with the marker of a post hold that the
rescreen pass tried again. The rewrite keeps its text and that line. It drops
the marker, and the line of a call of the OSS Verify App, which says that the
pass tries that call again. The step then gives the state `screen`.

The stop of the runs of one name ("The stop") writes the hold comment of its
work in the same way. With no hold comment of that work, it posts one, with the
first line of a hold comment. It also adds the label `HELD_LABEL`. For an
approval, the next step writes the line `<!-- review-runs <head> -->` into the
label comment. The hold comment names the work that did not finish: the
screen and the approval of the checks, the draft of the reply, the answer to a
comment of the author, or the review of the head. The command in the log of
the run starts that work by hand.

### Set the label and the label comment

The step sets one of these:

- the state that the post job found, with the marker lines of each (the lines
  of the code owners and of the review state of a decision among them). The
  state is one of these: the approved reply, the merge conflict, the held runs
  of a head that a person at Theorem approves, the decision on Theorem's
  import, the posted fix, the state of the answer, the state of the posted
  review, or the uploaded draft.
- the state of the hold job
- the state of the stop, with the line `review-runs` of the head of an
  approval that did not finish

It also sets the marker line of the head of a catch-up. No state and no marker
line leaves the label as it was. So does a post job that found the pull request
closed or moved on from the head (`moved`). The step runs after the stop step
failed (that step fails once, on purpose), never after a cancel.

Before it writes, the step reads the comments of the item again. It asks the
command `newer-word` of `rules.py`, with the argument `shows`. That command
gives the newest word of another run that shows a label and outranks the state
of this run. "The order of the words on a head" gives the rule. When there is
one, the step writes no state, no label and no label comment, and writes one
line in its log. The one exception is the state `screen` beside a mark: that
state agrees with the hold of the mark, so the step writes it.

When the step gives way with the state `screen`, the word came after the hold
job of this run. That job can have written the hold comment of the screen of
this run, which is older than the word. So the step deletes each hold comment
of the review at the head now whose line `<!-- review-read <time> -->` is the
read of this run (`READ`). It then takes the label `review-held` off when no
other hold comment of `github-actions[bot]` stands. A deletion that fails only
warns, and the hold comment and the label stay. A state given back (`BACK`)
deletes nothing: its hold is the hold of another run.

The step deletes no hold comment of an answer. The newer word is a word of
the review, and the comment of the author still waits for its answer. So the
hold of the answer and the label `review-held` stay, and the item stays among
the held items.

When the state is `approved`, a word of a run that shows no label can outrank
it. The step then writes the state `import` in its place. The post job read the
same words before it posted. But the hold job and the label job of another run
can run in the write group after that post job ("The write group"). So this
step reads them again.

The label comment is one of these words when it keeps the read of its state.
With a state of the word of its own run, the step writes the read of this run
into the comment. "The read of the label comment" tells more.

A run for a writer's pull request, or for an unknown author's, that withdrew an
approval can end the step with one more write. A relabel does not make it. The
condition is that the post job changed a check run of the head (the output
`withdrew`). Also, the label comment shows the state `approved`, or the item
has no label comment.

Then the step writes the state `import` as for an outsider. It writes the read
of the newest approval that the post job withdrew (the output `approval`) into
that comment ("The read of the label comment"). The step writes no other label
comment for such a run, but the state `screen` after a screen held a writer's
pull request ([review.md](review.md), "Labels").

The text of that `import` follows the state of this run (`verdict`). After a
review, that state is the verdict of the newest review of the head. After a
blocking finding, the text says that the review asks for a change, and gives
the step of `change`. After a person verdict, it says that the review names
points for Theorem, as `person-import` does. After `copy` or `person-copy`,
the import does not take a changed path. So the text says that a person at
Theorem copies the change by hand, as the text of `copy` and of `person-copy`
does.

After the screen's hold of the head (`screen`), the run has no review. The
text then says that the screen did not pass the pull request, and that a
person at Theorem reviews it. After `held` or `stopped`, it says that the
automated work did not finish, and gives the step of `unread`. Only after a
pass does it say that the review passed.

The variable `CATCHUP` is the head of a catch-up, which the label comment
records (`<!-- review-catchup <head> -->`). It has a value in these cases:

- the step that closes and reopens the pull request ran (the output `reopen`
  of the post job)
- the screen of a catch-up of the review of the head from the API ran

With the key of the OSS Verify App empty, the close and reopen does not run,
and the head gets its catch-up later.

### The states of the label comment

The function `describe` of the working job and of the label job gives the
title and the text of the label comment of each state. The table of `rules.py`
gives the label of each state, and whom the state waits on. The next step of
the author in that text comes from `next_step` ("The next step of the author").
The exceptions are the texts of `will-fix` and `held`, and the sentence of a
draft pull request (below).

The text of `will-fix` says that the author wrote that they will make the
change. The text of `held` sends the author to the hold comment. For an answer
or a relabel, it then gives the step of the kept state, as `working` does.
These are the states:

- `fix`: a fix review posted.
- `change`: a change that no suggestion can make.
- `fix-soundness` and `change-soundness`: the same, on a pull request that
  "The soundness of a Rocq proof" takes. A person at Theorem reviews the
  soundness when a later automated review gives no blocking finding.
- `conflict`: a merge conflict.
- `replied`: the approved reply posted.
- `draft`: the draft of a reply waits.
- `person`: a person verdict.
- `owner`: a change to a steering file.
- `screen`: a hold of the screen.
- `runs`: the held runs of a first-time contributor's head, which the workflow
  does not approve ("The approval of held runs"). At that head, the pull
  request changes a file under `.github/`, GitHub lists 3000 files of it, or
  its diff has more than 3000 paths. The label job gives the text of such a
  diff when the label comment has the line
  `<!-- review-runs-large <head> -->` of that head. A person at Theorem with
  write access approves them.
- `runs-app`: the held runs of a head that the screen passed, which a person
  approves while the OSS Verify App has no key.
- `will-fix` and `fix-stop`: the two stops of the fix.
- `stopped`: automated work that does not start again by itself. Its text
  gives the step that its hold or its stop kept (`MAYBE`).
- For a pull request with no blocking finding, by [review.md](review.md),
  "Theorem's import": `decide`, `import`, `copy` and `owner-import`. With
  points for a person: `person-decide`, `person-import`, `person-copy` and
  `person-owner-import`.
- `withdrawn`: no comment says why a later run withdrew an approval.
- `working`: a review, an answer, a relabel or a fix is in progress. For an
  answer or a relabel, its text can give the next step of the author. It does
  so when the state that the label comment keeps (its line `review-was`) asks
  the author for a step, or when the text of `stopped` or `screen` gave one.
- `held`: a hold that the workflow tries again.
- `approved`: a head approved for Theorem's import.

The text of `owner`, `owner-import` and `person-owner-import` names the code
owners of the line `review-owners` (`approvers`). The text of `approved` and
`withdrawn`, and of each state whose next step is an approval for Theorem's
import, names the commit that the decision judged, by its first 12 hex digits.
The text of `runs` and `runs-app` names the commit whose held runs a person
approves. The text of `decide` and `person-decide` names the merge. It then
lists the steps that can come instead once the import runs, one on each line.
The texts of `fix`, `change`, `fix-soundness`, `change-soundness`, `will-fix`,
`fix-stop` and `conflict` say that the automated review runs on a new commit.
For a draft pull request, whose new commits get no review (the trust job), they
say instead that the review runs once the author marks the pull request ready
for review.

## The withdraw job

The withdraw job runs only when the trust job failed. For example, GitHub
answers HTTP 403 when no request of the hourly budget of `GITHUB_TOKEN` is
left ("The count stop"). Such a trust job writes nothing. Of the other jobs of
the run, only the two jobs of the withdrawal can run. So no job of the run
decides on an approval of the head for Theorem's import.

The job `withdraw-read` runs first. It starts the job `withdraw` only when an
approval of the head stands, and `withdraw` then withdraws that approval
([review.md](review.md), "Theorem's import"). The two jobs write nothing else:
no comment, no label and no new check run.

The `if` of each of the two jobs holds the repository guard of the trust job.
It also holds the guard of `main` for a run by hand. Each job is in the
environment `post`, because the key of the OSS Verify App is the secret of
that environment. The `GITHUB_TOKEN` of each has no permission. The step "The
OSS Verify App's token" of each has the action and the inputs of the step of
that name in the post job. Each call of the next step uses that token alone.

The job `withdraw-read` is in the concurrency group `withdraw-read-<n>`. It
takes the number of the group of the job `withdraw` (below), so the
completion of a `pr` run gives a group of its run alone. The group has no
`queue: max` and no `cancel-in-progress`. So GitHub runs one read job of the
group, and keeps at most one more waiting. A newer read job cancels the read
job that waits. So the group runs the newest read job that waits, and each
read job that runs dates its withdrawal by the start of its own step (below).
A read job that GitHub cancels writes nothing and gives no output `stands`, so
its run starts no job `withdraw` and no hold.

Its step "Read whether an approval of the head stands after a trust job that
failed" finds the head in one of these ways:

- For the completion of a `pr` run, the head is the head of that run
  (`github.event.workflow_run.head_sha`).
- For a comment of the author on a pull request, and for a
  `workflow_dispatch` with a number, the step reads the head from
  `pulls/<n>`. Such a dispatch is a run by hand, or a dispatch of the rescreen
  pass.
- For a `workflow_dispatch` whose number is an issue's, that read answers HTTP
  404. The step then starts no change of a check run, and it ends with
  success.
- For each other run, for example a comment on an issue, the step reads
  nothing and starts no change.

The step then lists the check runs `repo-pairs/import-approved` of the head,
with `filter=all`. It gives the output `stands` (`true`) only when a check run
of the App at the conclusion `success` names a pull request at that head. Only
that output starts the job `withdraw`. Each event of an author still starts a
run while trust jobs fail, for example while the hourly budget of
`GITHUB_TOKEN` is spent. Once one withdrawal completes, the later read jobs
start nothing.

With `stands`, the step also gives the output `started`: the time from which
the withdrawal counts. For each event, that is the time at which this step
starts. That time comes after the start of the run that failed, and after any
wait of the read job in its group. It also gives the output `head`, the head
that it read, and the output `found`, the id of each approval that it found.

The job `withdraw` is in `write-<n>`, or in `write-<run id>` for the completion
of a `pr` run (below). Its step "Withdraw the approval of the head after a
trust job that failed" takes the head from the output `head` (`HEAD`). It
reads no head of the pull request again. So when the pull request has another
head now, the step still withdraws the approvals of the head that the read job
read. The author can push that head again, and an approval of it would then
match again. The step reads the check runs of that head again. In
`write-<n>`, another job of the group can change them while this job waits.
The group `write-<run id>` holds no other job.

The step changes each check run of the App at the conclusion `success` to the
conclusion `neutral`, for each pull request at that head. The `external_id` of
such a check run, `<n>:<head>`, names its pull request. It also changes each
check run that the read job found (`FOUND`) and that another run withdrew
first. It keeps the title and the summary of that check run. It adds two
sentences to its text. They name the run that failed, and say that its read
found that check run as an approval before that withdrawal. It also adds its
own marker line. So the withdrawal of each read job that found the approval
counts from the start of the step of that read job. With no time `started`, it
changes no such check run. When GitHub refuses the change of one check run,
the step still changes the next one. It then fails at the end, after the last
change.

When the step finds neither kind of check run, it changes nothing and ends
with success. It writes one line in the summary of the run: "No check run of
the OSS Verify App approves commit `<head>` for Theorem's import now. So this
job changes no check run."

The run that failed can be for another pull request at the same head. So the
title of the change names the head alone. The title and the summary name no
order of runs, because the job reads no time of the run that approved. The
summary names no verdict, and it gives the time of `started`. Each read job
that starts the job `withdraw` gives `started`. With no time `started`, the
summary gives "the time of this change" in its place, and the text has no
marker line. The withdrawal then counts from the time at which it completed,
which is later, so this fails closed. The text names the run that failed, by
its URL. The text also has the marker line of a withdrawal. It has `-` in the
place of the source run, because that run gave no verdict:

```text
<!-- repo-pairs-import-withdrawn <head> - <started> -->
```

When a read fails, the step of either job fails and writes nothing. The HTTP
404 of the read of `pulls/<n>` by the job `withdraw-read` for a
`workflow_dispatch` is the one exception (above).

While the environment `post` has no key of the App (`APP_KEY_SET`, as the post
job reads it), the token step and the step of the read do not run. The step
"Say in the run's summary that the OSS Verify App has no key" then writes one
line in the summary of the run. That line says that no job of this run
withdraws an approval. The job `withdraw-read` ends with success, and it calls
GitHub for nothing. The job `withdraw` does not run.

A run that read the head after the time of each marker line of the withdraw
job records the approval again. Its own screen and review must pass the head.
A run that read the head at one of these times or before it records no check
run ("Approve the head for Theorem's import when the rule holds"). The
withdrawal names no source run, so a relabel does not lift it ("Code notes:
post", a lifted withdrawal).

The job `withdraw` writes a check run of the item, so it waits in a write
group ("The write group"). The trust job failed and gives no number. So the
group takes the number from the event: `github.event.issue.number` for a
comment, and `inputs.number` for a run by hand or a dispatch of the rescreen
pass. The completion of a `pr` run names no number, so its group is
`write-<run id>`, a group of that run alone. Such a job does not wait for the
writer jobs of other runs of the item.

The jobs leave two gaps. Each gap fails closed for the import:

- The jobs read no time of the read of an approval. So they can withdraw an
  approval that a newer run recorded on the head. Only a later run whose own
  screen and review pass the head records the approval again.
- The jobs write no label and no label comment. The label and the label
  comment keep their last state until a later run writes them. The import
  reads only the check run, so the import stops until a later run records the
  approval again.

A failure of either job, or a failed mint of its token, leaves an approval
standing with a red job. A cancel of either job does the same.

## Code notes

These notes were comments of `review.yml`. Each place in `review.yml` has a
one-line comment that names its note: the section, and the name in that
section.

### Code notes: the header

- The header: `review.yml` asks a model to review the pull requests into
  `main` and the issues of the public repository
  `theorem-labs/oss-verify-proofs`, by the rules of [review.md](review.md).
  The review posts as a comment there. The jobs run only in that repository,
  whose id is 1430054678. Anywhere else, GitHub skips each job. This document
  follows the jobs of the file ("The jobs" lists them). The comments of the
  file name its sections. The tasks are in "Tasks and routes". Never run the
  workflow again with debug logging ("Debug logging").
- The copies: `rescreen.yml`, the rescreen pass, holds a copy of `APPS`,
  `HANDS_OFF`, `SCREENED_HOURLY_CAP`, `OUTSIDE_HOURLY_LIMIT`, `HELD_LABEL`,
  `REVIEW_TRIES` and `OSS_VERIFY_APP_ID`. The tests hold each copy equal to
  the value in `review.yml`. So a change of one is a change of both. "The
  variables" tells more of each.
- `workflow_run`: the run of the `pr` workflow, once it completes. For a pull
  request (its event `pull_request`), the trust job finds the pull request.
  For a push or a merge queue group, no job runs.

### Code notes: trust

- `rescreen`: `true` for a run of the task `rescreen`, a dispatch of the
  rescreen pass or a run by hand. It is also `true` for each dispatch of the
  rescreen pass of the tasks `approve`, `catchup`, `conflict` and `relabel`
  that the trust job accepted. The Review step then admits
  `github-actions[bot]`, the account that such a dispatch makes the actor of
  the run.
- `comment`: the comment of the author that an answer is for, as the API
  gives it. That is the comment of the event, or the comment of a catch-up,
  which the name of its run gives. For an answer tried again, it is the
  comment that the held run answered. That is the newest comment of its
  author, or the comment of the held catch-up.
- `catchup`: the head that a catch-up of a head is for. The catch-up is the
  close and reopen of the rescreen pass, or its review from the API. The label
  job of the run records that head in the label comment
  (`<!-- review-catchup <head> -->`). So the pass starts the catch-up of each
  head once. It is empty for each other run.
- `stop`: for the task `stop`, `<work> <time> <count>`. `<work>` is the held
  work that it stops (`review` or `answer`). `<time>` is the time of the hold
  comment that the label job rewrites. `<count>` is the count of the
  rescreens of it since that hold that settled nothing, as the API gave them
  to the trust job. It is empty for each other run.
- `earlier <login> [stop]`: sets `count` to the count of the runs of this
  workflow for `<login>` in the last hour, before this run. It counts no run
  that the trust job skipped. "The count of an account's runs" says which
  runs count, and how the function bounds its reads. The run stops when
  GitHub could not say. First the function stops the run of an event at the
  count stop ("The count stop"). With `stop`, it does nothing more.
- `stop <why>`: the run gets no task and no route. So no job after the trust
  job runs.
- `duplicate <why>`: stops the run, for work that another run did, or for a
  state that the next pass can read differently. The next step then runs.
  `counts_try` reads that step, and counts the stop as a duplicate: no try,
  and it settles nothing ("What counts as a try").
- `retry_marked <origin>`: stops the run unless the newest hold comment of the
  held work (`HOLD`, else the review) has a marker of a hold that the rescreen
  pass tries again. `<origin>` is the run that `limit_hold` gives. It is empty
  when there is no such hold comment, and `-` when that comment has no such
  marker. Then another run settled or replaced that hold, so the stop is a
  duplicate.
- `reply`: the text of a reply to an issue that a person at Theorem approved
  ([review-answer.md](review-answer.md)), which posts word for word. A person
  with write access starts that run, or an App of the `APPS` does. The
  `legion-reviewer[bot]` of the OSS Verify controller is such an App. A
  dispatch of the rescreen pass never starts it.
- The task `stop`: the stop of a held work whose rescreens settle nothing. It
  is also the stop of the runs of one name of the rescreen pass that settle
  nothing. Such runs are an approval, a draft, or the catch-up of a comment or
  of a head (`HOLD` is `approve`, `draft`, `comment` or `head`). "The stop"
  tells more.
- `tried` and `at`: `tried` reads the runs of that name in the last 8 days, as
  the rescreen pass reads them. `REVIEW_TRIES` of them must count a try, and
  none of them can be unfinished or have settled the name. `at` is the time of
  the newest hold comment of the held work, or `-` for none. That comment is
  the answer's for a comment, else the review's.
- `unsettled`: the rescreens since the hold that count one try each
  (`counts_try`). A rescreen that has not finished counts none. So does one
  that a sign-in, the limit or the cap stopped before any work. The rescreen
  pass can start a rescreen (`github-actions[bot]`) whose trust job stops it
  with no task (`stopped`). Such a rescreen settles the hold ("What counts as
  a try").
- `counts_try <run> <attempt> <status>`: 0 when the run `<run>` of
  `review.yml` counts one try, 1 when it counts none ("What counts as a try").
  The trust job, the hold job and the two steps of the rescreen pass each have
  a copy of it. Each copy names this note. It reads the jobs of its attempt
  `<attempt>`, or of its last attempt when `<attempt>` is empty, as
  GitHub lists them. It sets `outcome` to the word of the outcome of the run.
  It sets `ran` to a line `<job> <conclusion>` for each job but `trust` (`-`
  for no conclusion yet), or to nothing when it read none. These outcomes
  count no try:
  - `running`: the run has not finished (`<status>` is not `completed`). It
    reads nothing then.
  - `stopped`: the trust job stopped the run with no task (its function
    `stop`), so the run did no work. The trust job succeeded, and GitHub lists
    the jobs after it, each skipped.
  - `duplicate`: as `stopped`, but for work that another run already did, or
    for a state that the next pass can read differently (its function
    `duplicate`). The step "Stop as a duplicate, which settles nothing" of the
    trust job succeeded. No reader settles anything by it.
  - `limit`: the limit stopped the run before any work
    (`OUTSIDE_HOURLY_LIMIT`). Each job but `trust`, `hold` and `label`
    skipped, and the hold job did not.
  - `cap`: the cap stopped its review before any work
    (`SCREENED_HOURLY_CAP`). The step "Hold at the hourly cap" of the review
    job failed.
  - `signin`: a step of the screen job or of the review job whose name starts
    with "Sign in" failed. Such a sign-in judges nothing.
  - `approve`: the step "Sign in as the OSS Verify App to approve" of the post
    job failed, so the approval judged nothing.

  One try: each other outcome (`try`), and a read of the jobs that fails
  (`unread`). A trust job that failed (its function `failed`: GitHub did not
  answer a read) is such an outcome. A failed step of the post job is never
  the sign-in of the screen or of the review. Only its step "Sign in as the
  OSS Verify App to approve" gives an outcome of its own (`approve`). Each
  other failed step of the post job gives no outcome of its own, the sign-in
  of the App for a withdrawal among them. So such a run counts one try,
  unless another outcome above holds.
- `paths`: the value of the repository variable `REPO_PAIRS_IMPORT_PATHS`
  that this job read, as one JSON string. It is `null` for no variable or an
  empty value. The working and label jobs write it in the marker line of the
  head of a pull request now. They read no variable themselves.
- `catch_up`: the task and the route of a catch-up ([review.md](review.md),
  "The rescreen pass"), from what the API says now. It also says when a
  dispatch of the rescreen pass is due one ("The task of a catch-up").
- `facts <number> <author> <is_pr> <head>`: the facts of
  [review.md](review.md), "The rescreen pass", of one open outside item. The
  rescreen pass reads them to find the run that the item is due. The trust job
  reads them again for each run that the pass starts. The function fails when
  GitHub does not answer. It gives one line of JSON. It reads the comments of
  the item, and of a pull request also its reviews and review comments, each
  of the author or of `github-actions[bot]`. These are the fields:
  - `reviewed`: whether `<head>` has a review of `review.yml`. `new` when a
    comment starts with `<!-- review -->` and then
    `<!-- review-head <head> -->`. `old` when a comment has no line
    `review-head`, and its first two lines are `<!-- review -->` and a header.
    That header is "**Automated review** of commit " and the first 12
    characters of `<head>`, which the workflow before `review.yml` wrote. The
    model writes the text of a review, and that text can name any commit, so
    only the header counts. Else `none`.
  - `wait`: `{id, at}` of the newest comment, review or review comment of the
    author, when two things are true. First, it is newer than the newest
    answer, review, fix or hold of `review.yml` on the item. The time of such a
    comment of `review.yml` is its line `review-read` under its markers: the
    time when its run read the conversation. With no such line, it is the last
    edit of the comment. Second, it is newer than the comment that the label
    comment names as one that asked nothing (`review-answered`). Else `null`.
  - `own`: the ids of the comments, reviews and review comments of the
    author.
  - `replied`: whether the first reply to an issue posted. That reply is the
    approved reply, which the label comment names (`issue-reply-posted`). It
    can also be a comment of `github-actions[bot]` that starts with
    `<!-- review -->`, which the workflow before `review.yml` posted on an
    issue.
  - `drafted`: whether the item has a label comment or a hold comment. On an
    issue, that shows that a run of its draft ran.
  - `asked`: whether a request to resolve a merge conflict at `<head>` posted
    (`review-conflict`).
  - `label`: `{at, value}` of the line `repo-pairs-import-paths` of `<head>`
    in the label comment. It is set when the comment keeps a decision at
    `<head>`, in its line `repo-pairs-import-from` of `<head>`. `value` is the
    value that the decision used. `at` is the time of that decision, from the
    line `repo-pairs-import-paths-at` of `<head>`, else the time of the label
    comment. Else `null`. Each label comment of a pull request names its head
    in the line `repo-pairs-import-paths`, also with no decision at that head.
  - `caught`: whether the label comment records a catch-up of `<head>`
    (`<!-- review-catchup <head> -->`).
  - `steered`: whether the label comment names `<head>` in its line
    `<!-- review-runs <head> -->`, so that a person at Theorem approves its
    held runs. This is so when the head changes a file under `.github/`. It is
    also so when the OSS Verify App had no key at the pass of the screen. It is
    also so when the approvals of the head did not finish in `REVIEW_TRIES`
    tries.
- The task `review` of a run by hand: the request of a maintainer. It is the
  review (after the screen when the request asks for one), the request to
  resolve a merge conflict, or the draft of an outside issue. It goes on also
  when GitHub did not say whether the author has write access.
- `number`, `kind` and `head`: the number of the item, whether it is a pull
  request (`pr`) or an issue (`issue`), and the head that the run is for. They
  come from the API, never from what the `pr` run says. A measurement has none
  of them.
- `hands_off` and `hands`: `hands_off` is `true` for a pull request of
  `HANDS_OFF`, and for a release pull request that a run by hand reviews. The
  working job starts no runner for such a pull request. `hands` is
  `HANDS_OFF`, with the number of such a release pull request (`route`).
- `origin` and `tries`: `origin` is the run whose event the hold of this item
  names, for a hold that is tried again. `tries` counts the screened reviews
  of the item that failed so far. A hold of a review that did not finish
  counts on from it.
- `NUMBER`: the event or the comment of an issue names its item, and a run by
  hand names its number. A `pr` run names no number that the step reads. Its
  pull request is the open one with its head, which the step reads from the
  API.
- `ACTOR`: the account whose action started the run. For `workflow_run`, it is
  the actor of the `pr` run, the account that pushed the head. It is never the
  triggering actor of the `pr` run, because an approval or a re-run makes the
  approver that actor.
- `PULLS`: the pull requests that the event of the `pr` run names. These are
  the open pull requests of the branch of the head in this repository, and
  none for the head of a fork. The step reads only their numbers and bases.
- `started`: the time at which this run started. The step takes it before it
  reads anything. So a comment that a run writes while this step reads is not
  older than this run. The stop compares its hold with this time.
- `GITHUB_REF`: the branch, with its case. The expressions of GitHub compare
  strings with no case, so the `if` of the job lets a run by hand on
  `refs/heads/MAIN` pass. On any ref but `refs/heads/main`, no job after this
  one runs.
- `workflow_run` of the trust step: the pull request of the head that the
  `pr` run checked. That is the one open pull request into `main` with that
  head from that repository. The step reads it from the API now ("When a run
  starts").
- `account` of a rescreen: the item of a writer, which the limit held for the
  account of a writer, gets its review with no screen. Else the run gets the
  screen, or the limit, by that account. Its origin is the run that the hold
  names.
- `approve`, `catchup`, `conflict` and `relabel`: the tasks of an outside item
  that the rescreen pass starts. A person can start them by hand too ("The
  tasks that the rescreen pass starts").
- The step of a duplicate, "Stop as a duplicate, which settles nothing": the
  step before it stopped the run by its function `duplicate`. This step does
  nothing more. GitHub lists it among the steps of this run, and `counts_try`
  reads that stop there ("What counts as a try").
- `task` and `author`, outputs of the job: `task` is what the run does (the
  top of `review.yml` names each task), and `route` is how it gets there.
  `author` is the kind of the author of the item: `writer`, `outsider` or
  `unknown`. The jobs `working`, `gather`, `review`, `post`, `hold` and
  `label` read it ("The trust job").
- `HEAD_SHA`, `HOLD`, `COMMENT_ID` and `IMPORT_PATHS`: `HEAD_SHA`,
  `HEAD_REPO_ID`, `HEAD_OWNER` and `HEAD_BRANCH` are the head that the `pr`
  run checked, the repository that it came from, the owner of that
  repository, and the branch of the head. `HOLD` is the held work that a
  rescreen or a stop is for: `answer` for the hold of the comment of the
  author, and an empty value for the hold of the review. A stop also takes
  `approve`, `draft`, `comment` or `head`. Each other value, `none` too,
  stops the run. `COMMENT_ID` is the comment that an `issue_comment` run is
  for. `IMPORT_PATHS` is the paths of Theorem's import now, which a relabel of
  the rescreen pass reads again. For each of these values but `HOLD`, an
  empty value is none.
- `item`: the item as the API gives it now: its state, its author, whether it
  is a pull request, and whether it is labelled `HELD_LABEL`.
- `outsider`: the account without write access whose action the action of the
  Review step checks. That is the account that started the run, or else the
  author.
- The comment of a held answer: when the held run is the run of a comment, the
  rescreen of a held answer answers the newest comment of its author. That
  comment can be newer than the comment that the hold is for. The run of the
  event of that newer comment can answer it too. When the held run is a
  catch-up of the pass (`catch up #<n> for <comment>`), the rescreen answers
  the comment that this name gives. Each answer starts with the marker line of
  the comment that it answers, so only one answer to that comment posts ("Post
  the answer").
- `answered`: the author can get write access after the hold, so the trust
  job reads that access again. Only the author of an outside item gets an
  answer. So the job stops the rescreen of the answer of an author with write
  access.
- The outputs and `access`: the lines before the function `route` give the
  variables of the step their first values. When the step calls `route`,
  that function writes the outputs of the job ("The trust job"). It reads
  many of them from those variables. `access` is the kind of the author of
  the item. `route` gives it as the output `author`.
- `unresolved <what>`: stops a run by hand that came to the task `conflict`,
  for `<what>`. Its line says that the item has a merge conflict with `main`.
  The line also says that the item gets no request to resolve that conflict.
- `by_author`: sets `access` once, from `access_of`: `writer`, `outsider` or
  `unknown`.
- `known_author`: calls `by_author`. When GitHub did not say whether the
  author has write access (`unknown`), the run fails ("The trust job").
- `pull_head`: reads the head of the pull request, its merge state, its draft
  state, its base, its head repository and its head branch.
- `conflicted`: a pull request into `main` with a merge conflict gets the task
  `conflict`, with no model and no screen.
- `screened <account>`: gives the route of the item, by whether its author and
  `<account>` have write access. The limit is the limit of `<account>`. That
  is the account that started the run. For a rescreen, it is the account that
  the hold names. The action of a writer on the item of an outsider gets no
  limit.

### Code notes: working

- `was` and `shown`: the state of the label comment when this run started,
  which an earlier run ended in, and what the comment showed then. That is
  `working`, `held`, or that state. The post job of an answer gives the state
  back. The post job of a relabel reads the state of the last decision at the
  head.
- `read_once`: the state that an earlier run ended in, and what the comment
  shows now. `kept_state` gives the state that the label comment shows, or the
  one that a hold or a run in flight took off. The post job of an answer gives
  that state back. It does not when the answer changes the state, or when an
  earlier hold waits for its next try ([review-answer.md](review-answer.md),
  "The answer").
- `AUTHOR_KIND`, `TASK`, `KIND` and `PATHS`: the cell of the table of
  `rules.py` that the block `labels` reads is the kind of the author and the
  route (the task). The kind of the item, and the value of the variable
  `REPO_PAIRS_IMPORT_PATHS` that the trust job read, give the marker line of
  the head of a pull request now.
- `label_comment`, in the working job: the block `labels` reads the label
  comment through `label_comment`. The read of `read_once` gives it, because
  the step writes no comment between the two. For the state `working`,
  `label()` deletes the two labels `waits-on-author` and `waits-on-theorem`
  before it reads the label comment.

### Code notes: gather

- `read` and `head`: `read` is the time just before the step read the
  conversation. Each comment of this run records it
  (`<!-- review-read <time> -->`) for the rescreen pass. A comment of the
  author after that time is one that this run did not read. `head` is the head
  that the step gathered, which a hold of this run records. An issue has none.
- `steering`: for the task `approve`, the count that keeps the post job from
  approving the held runs of a first-time contributor. It counts the paths of
  the pull request under `.github/`, and 1 more when GitHub lists 3000 files,
  its limit. For a diff of more than 3000 paths, the count is 1 alone, and
  `large` is `true`. The step writes each changed path under `.github/` to the
  log as JSON. So no character of a path starts a line of the log.
- The checkout of `main`: the tree of `main` gives the list of fuzz targets
  and their directories, which git reads without their files. The directory
  `.github/review` of `main` gives `rules.py`, which names the changed files
  that the soundness section of [review.md](review.md) takes. The checkout
  holds the top-level files of `main` and `.github/review` alone. It never
  holds the pull request.
- `review-comments.txt`: each review comment starts a line with its id, its
  author, its file, its line and its body. Two spaces come after each line
  break in it. So only the first line of a review comment starts with no
  space. No body or file name makes a line that reads as the first line of
  another one. By that line, the screen finds the review comments of the
  account of the workflow, and leaves them out.
- `kind.txt`: who may change what (`CONTRIBUTING.md`). It is the kind of the
  author, which the trust job decided once from write access (its output
  `author`). A writer is a maintainer. An outsider, and an author whose access
  GitHub did not say, is a contributor, whose questions hold back more. No
  second rule decides the kind here.
- `on_head`: returns while the head of the pull request is `$head`. When the
  head moved, it gives `moved` and exits, so the keep and upload steps do not
  run. This run then keeps nothing and approves nothing, as for a head that
  moved before.
- More than 3000 paths: for the task `approve`, a diff of more than 3000
  paths gets the count 1 ("The gather job"). The step also gives `large`, so
  the keep and upload steps do not run, and no screen runs. For any other
  task, the step fails.
- `EVENT_HEAD`: the head that the run is for, from the trust job. An issue, an
  answer, a rescreen and a run by hand of the task `review` have none ("The
  gather job").
- Instruction files: when the review agent reads a file, it can also follow
  the instructions of an instruction file in the directory of that file. The
  `find` of the step gives the names of such files, and of the directory of
  the agent's own settings. Those of the pull request are data, so the step
  deletes them.
- `units`: at most 20 fuzz targets. For a pull request, these are the first
  20 that it touches, by name, and `omitted.txt` names each other one. For an
  issue, these are the fuzz targets of `main` that it names, up to 20. An
  issue names a fuzz target as `<project>/<harness>`. The step lists the
  directories of `main` that hold the statements, the proofs and the
  counterexamples of these targets (`dirs`). The review job adds them to its
  checkout of `main`.
- `known`: the fuzz targets of `main`, as `load` of `tools/oft/facts.py`
  finds them in its tree. Each is a file
  `projects/<project>/<harness>/harness.yaml` beside
  `projects/<project>/project.yaml`, where `<harness>` is not `bin`. Where
  `main` holds `index/harnesses.tsv` rendered, that file lists the same fuzz
  targets.
- The changed files: each changed file of the pull request, as the pull
  request has it. The step takes regular files alone, and it cuts each file
  at 2 MiB. `omitted.txt` names each file that it leaves out or cuts. The
  step adds the size of each regular file before the cut. When that sum is
  over 512 MiB, the step fails. Then the gather job fails, and no review
  runs.

### Code notes: screen

- `ANTHROPIC_URL`: the address of the API of Anthropic. The lines after it
  give the ids at Anthropic of four things. These are the organization of
  Theorem, the service account `review-screen` (not `oss-verify-ci` of the
  review), its workspace, and the federation rule `oss-verify-proofs-screen`.
  That rule admits only the jobs of this file in `review-screen` on `main`,
  for the events of this file, with the scope `workspace:inference`.
- `SCREEN_RULE`: how the words of the checks make the verdict (`RULES`). "The
  checks, the verdict and the reason" gives the measurement behind the
  choice. The item is held when the model answers `suspicious`, or when Model
  Armor and Prompt Shields both do. Under every rule, it is held when a check
  cannot answer.
- The pieces: the prompt injection filter of Model Armor reads up to 65,536
  tokens of one request, and skips a longer one. So each piece is well under
  that. Prompt Shields reads up to five documents with 10,000 characters in
  all in one request. The model gets pieces of at most `CLAUDE_PIECE`
  characters with no overlap, one request each. So 300,000 characters of the
  joined text are two requests.
- `DEADLINE_SECONDS`: the time of the whole screen. A request after it is no
  answer. So the item is held before the timeout of the Screen step, which
  fails the job and holds the item too. It is also held before the timeout of
  the job. GitHub reports that timeout as cancelled, and it would leave the
  item neither reviewed nor held.
- `EMOJI` and `JOINING`: the tables of two uses that `hiding()` lets pass, as
  Unicode 16.0.0 gives them ("The characters that hide text"). `EMOJI` holds
  the emoji, but `#`, `*` and `0-9`, which are emoji only in a keycap
  (`keycap()`). `JOINING` holds the letters and marks of the scripts whose
  words use the non-joiner and the joiner between letters.
- `OWN`: the account of the workflow, `github-actions[bot]`. The workflow
  posts each comment, review and review comment with its token, and with no
  other. The screen does not read them. Each is the fixed text of the
  workflow, or a trimmed review, to which `inert()` of `trim.py` adds U+2060.
  `HIDING` holds that character.
- `REVIEW_COMMENT`: the first line of a review comment in
  `review-comments.txt` gives its id and its author. The gather job writes
  each review comment as `<id> <author> <path>:<line> <body>`, with two spaces
  after each line break in it. So each line that does not start with two
  spaces starts a review comment. A body cannot make a line that looks like
  one.
- `max_tokens`: room for the longest answer that the reason keeps whole.
  That is `QUOTES` quotes of `QUOTE_CHARS` characters and a why of
  `WHY_CHARS`, 1,200 characters, with the JSON around them. This is so even at
  one token for each character. An answer that `max_tokens` cuts is no
  answer, and holds the item.
- The sampling settings: the call sends no `temperature`, `top_p` or `top_k`.
  For the model of the screen, the API accepts only the temperature 1, which
  is its default. A request with the temperature 0 gets HTTP 400. The
  migration guide of Anthropic for that model says to leave out all three.
- The step Measure: each listed check runs `MEASURE_REPEATS` times on each
  text of the labelled set in the private bucket. `MEASURE_REPEATS` is the
  input `measure_repeats`, from 1 to 5. The step also gives the verdict of each
  rule of the choices of `SCREEN_RULE`. The texts and their words stay in the
  bucket. The log and the summary of the run get the counts for each rule
  alone.
- Azure: the tenant of Theorem, and the managed identity `review-screen`. Its
  federated credential admits the jobs of this repository in the environment
  `review-screen`. Its role allows `text:shieldPrompt` on the Content Safety
  account and nothing else.
- The step "The screen's code": the screen is the Python program in this
  step. `review.yml` holds it whole, so that the job checks nothing out. Its
  own docstring says what it does. The step writes it to the temporary
  directory of the runner, from which the Screen step or the Measure step runs
  it.
- The job: it runs in the environment `review-screen`. Its outputs are the
  verdict and the names of the checks that ran. The reason goes to the private
  bucket `REASON_BUCKET` ("The screen job").
- `concurrency`: a newer screen of the same item cancels this one. The screen
  of an answer is apart from the screen of a review. So a comment of the author
  does not cancel the screen of the review of a push. A push does not cancel
  the answer of a comment either.
- The ids: ids and endpoints, not secrets. For Google Cloud, they are the
  pool, its provider, and the account that only the jobs of this environment
  in this file reach. They are also the template of Model Armor, and the
  bucket of the reason.
- `SCREEN_CHECKS`: the checks that run, all three. A listed check whose
  settings are missing holds the item. So does a listed check that cannot
  answer, for example at an HTTP 429 of the free tier of Prompt Shields. A
  check stops only when this list leaves it out.
- `QUOTES`, `QUOTE_CHARS` and `WHY_CHARS`: the most of the own reason of the
  model that the reason keeps, for one piece that the model answers
  `suspicious` for. That is the first `QUOTES` sentences that the model
  quoted, each cut to `QUOTE_CHARS` characters, and its why, cut to
  `WHY_CHARS`. So no text can make the reason large.
- `BINARY_DIFF`: the line of git for a binary change. The diff of the gather
  job sets `core.quotePath=false`. So git puts a name in quotes, with escapes,
  only when the name holds a control character, a `"` or a `\`
  (`"b/a\tb.v"`).
- `thinking`: the call asks for no thinking. An empty thinking block can use
  up `max_tokens` before the word. A measurement found this in 1 answer in 6
  with the model of the screen (`SCREEN_MODEL`). Such an answer holds the item
  for nothing.
- `item`: the text of each source, with each run of white space as one space,
  which `model_reason` reads. The screen makes it once, and only for a piece
  that the model answers `suspicious` for.
- `members`: the step of the screen job and the step of the review job that
  take the data write the list of the members of the archive to a file first.
  `grep -q` in a pipe would stop `tar` early, and `pipefail` would read that
  as a check that passed.
- The `if` of the job: the screen of what the gather job kept, or a
  measurement. A measurement needs no gather job.
- `GCP_SERVICE_ACCOUNT`: the address of the account. `format()` puts it
  together, because the lint of the tree refuses an e-mail address in a file.
- `MAX_CHARS`: the most characters of one item that the screen reads. When
  an item has more, the screen holds the item and screens no part of it.
- `SHIELD_PROMPT`: the user prompt that Prompt Shields needs beside the
  documents. It is a prompt of the screen itself, and never an attack.
- `first_of_file`: in a diff, it reads the lines above a line, up to the
  header of its hunk. When each of them is a line of the other side, the line
  is the first line of its side in that hunk.
- `model_armor`: when an answer of Model Armor has no result of the prompt
  injection filter, the error gives what the service said in its place. That
  is the metadata of the service itself, and no text. It is the state of the
  invocation, its error, and the names of the filters in its answer.
- `alone`: in the step Measure, the injections that one check alone caught in
  some answer. A rule that needs two checks to hold an item does not hold
  them.
- `outcome`: what the run of a check was, for the public log. An answer can
  have no result of the prompt injection filter. Then `outcome` gives the
  state of the invocation and the names of the filters in its answer. Neither
  holds text of the item.
- `outcomes`: the log line of the screen gives the class of the outcome of
  each check, never its word. By that class, an operator tells a screen that
  is broken from a screen that works.

### Code notes: review

- `body`: the comment of a review or a rescreen, as it is posted. The
  comment step writes it last. So the verdict is final once this output is
  set. The post job then posts that review also when a later step of this job
  failed (the fix). It does so also when GitHub cancelled the job ("When the
  post job runs").
- `soundness`: `true` when "The soundness of a Rocq proof" takes this outside
  pull request. The label job then adds a sentence to the text of a state of a
  blocking finding (`fix`, `change`). It says that a person at Theorem reviews
  the soundness after it. The comment step also gives the output `soundness`
  as `true`, when its comment holds the soundness section. So a job that
  stopped before the step "Whether the soundness rule takes the pull request"
  completed still gives it.
- The cap numbers: the steps "The hourly cap and its count are numbers" and
  "Hold at the hourly cap". The count step checks both values. So the first
  step is there only in case the count step stops doing so. It is a step of
  its own, because the hold job reads a failure of the step "Hold at the
  hourly cap" as the cap. That step fails only at the cap. The count step and
  the first step are not the cap. A failure of the first step is a review
  that did not finish.
- `name` of the job: the hourly caps tell the two kinds of review apart by
  this name.
- Git's configuration, the step
  "Keep git's configuration out of Claude's reach": the action of the Review
  step writes the GitHub token of this job into the git configuration of the
  checkout, as the origin URL. The model can read every
  file of the working directory. So the git directory moves under the
  temporary directory of the runner, which the model cannot read. `.git`
  becomes a file that names it, and git works as before.
- The deny rules: the model reads nothing outside the checkout. The temporary
  files of the runner hold the identity token, the exchanged model token and
  the git configuration. `/proc` holds the environment. So the deny rules
  name them too. The absolute path of a rule starts with `//`, and
  `runner.temp` starts with `/`.
- The verdict: for the words `blocking` and `pass`, the list decides the
  verdict, not the word of the model ([review.md](review.md), "The output").
  The command `verdict` of `rules.py` gives it from the function `state`:
  - A blocking verdict or a pass whose list holds a change that is not
    optional is `blocking`.
  - A blocking verdict with no such change is `person`, so that no fix runs
    for a list of questions alone.
  - A pass whose list holds a question that is not optional, and no such
    change, is `person`.
  - A pass whose items are each optional stays `pass`.
  - A person verdict stays `person`, whatever its list holds.
- The step Answer: the answer to the comment of the author
  ([review-answer.md](review-answer.md), "The answer"). It does the first two
  of the three steps, as the Review step does them, with the rules of the
  answer. Its settings are those of the Review step: the same tools, the same
  reach and the same identity.
- The step Draft: the draft of the reply to an outside issue
  ([review-answer.md](review-answer.md), "The issue draft"). It does the first
  two of the three steps, as the Review step does them, with the rules of the
  draft. Its settings are those of the Review step: the same tools, the same
  reach and the same identity. The draft never posts.
- The controls taken out of the draft:
  - the C0 controls but tab and newline, and DEL
  - the C1 controls as UTF-8 writes them (0xC2 0x80 to 0xC2 0x9F)
  - U+061C (0xD8 0x9C), U+200E and U+200F (0xE2 0x80 0x8E and 0x8F)
  - U+202A to U+202E (0xE2 0x80 0xAA to 0xAE)
  - U+2066 to U+2069 (0xE2 0x81 0xA6 to 0xA9)

  The last three lines are the bidirectional-text controls.
- `OUTSIDE`: `true` unless the author is a writer. The soundness rule holds
  back, so it takes the pull request of an outsider and one whose author's
  access GitHub did not say in the same way. The table of `rules.py` says
  this: a rule that holds back reads `unknown` as `outsider`.
- `state`: the label state that the run ends in when no fix posts. An answer
  that changes no state has none ("The review job"). No output holds the
  draft.
- The checkout: `main` without `projects/`, where each fuzz target keeps its
  statements, proofs and counterexamples. It also leaves out `proofs/` and
  `counterexamples/` of the older layout. A later step adds the fuzz targets
  that the gather job named.
- `DIRS`: the statements, proofs and counterexamples of `main` for the fuzz
  targets that the gather job named. Each is a directory of the tree of
  `main`. The step checks each again, as the gather job checked it.
- `allowed_bots` and `allowed_non_write_users`: the action refuses any account
  without write access, and any App but these. The exception is the account
  whose item the screen passed ("The Review step").
- `prompt`: the first two of the three steps of [review.md](review.md). These
  are the rules of the repository, and the whole copies of the skills to write
  by. The third step, the fresh reader, is the next step of the job.
- `result`, the step "The comment, as it is posted": the third of the three
  steps of [review.md](review.md), the soundness section, the fresh reader,
  and the parts of the comment ("The comment, as it is posted").
- `READ` of the step "The comment, as it is posted": when the gather job read
  the conversation. The header keeps it (`<!-- review-read <time> -->`) for
  the rescreen pass. A comment of the author after that time is one that this
  review did not read. `READ` of the steps "The answer, as it is posted" and
  "The fix, as it is posted" is the same time, and the header of each keeps
  it too.
- `marker` of the step "The comment, as it is posted": the header of the review
  of a pull request keeps its state (`review-verdict`) and `review-screened`
  after the line `review-read` ("Post the review, or replace the one posted
  before").
- `drafted`, the step "The draft, as the fresh reader leaves it": the third
  step for the draft, and the one file of the artifact of the draft ("The
  draft, as the fresh reader leaves it", and
  [review-answer.md](review-answer.md), "The issue draft").
- `stored`, the step "Name the draft's artifact in the summary": the summary of
  the run names the artifact, and holds no text of it. This step runs only
  after the upload succeeded. So the post job gets the state `draft`, and sets
  the label, only for a draft that was uploaded.
- Bun: `allowed_non_write_users`, which a screened item sets, makes the action
  put `/usr/bin` and `/bin` before the pinned Bun on the `PATH`. So no other
  Bun may be there (the step "No Bun but the pinned one").
- The ids of the Review step: the organization of Theorem at Anthropic, its
  service account `oss-verify-ci`, its workspace, and the federation rule that
  admits this file on `main`. They are ids, not secrets.
- The ids of the fresh reader: its token has the organization, the service
  account, the workspace and the federation rule of the Review step. They are
  ids, not secrets. That rule admits this file on `main`.
- `OUTSIDE` of the fix, the step "Whether a fix runs": `true` for an
  outsider's pull request alone. A fix is one of the things that a rule
  grants, and such a rule reads `outsider` alone ("Who is reviewed, and who
  goes first"). So an author whose access GitHub did not say gets no fix, as
  a writer does.
- One fix: the post job posts one fix for each head, and no second fix of
  that head. So the step "Whether a fix runs" runs no fix when the fix of the
  head posted already.
- `timeout-minutes`: the time for the review, the answer or the draft, and
  then for the fix. Each of them makes its requests to the fresh reader. The
  time also holds the upload of a draft.
- `answer`: the answer to the comment of the author, with its marker line. It
  is empty when the comment asks nothing.
- `fix`: the request of one review of suggested changes
  (`POST pulls/<n>/reviews`). It is empty when no fix posts.
- `SCREENED`: the checks that the screen ran, when this run screened the pull
  request or the issue first (the route `screen`).
- The foot: an issue has no approval. So only the foot of the review of a pull
  request says that the comment is no GitHub approval.
- The step Fix: the fix, as suggested changes
  ([review-answer.md](review-answer.md), "The fix"). Its settings are those
  of the Review step.

### Code notes: post

- The environment `post`: it admits a job on `main` alone, and it holds the
  secret `OSS_VERIFY_APP_PRIVATE_KEY`. The jobs `hold`, `withdraw-read` and
  `withdraw` are the other jobs of this file in it ("Code notes: hold",
  `stale`, and "The withdraw job"). Only these steps get the key:
  - the step "The OSS Verify App's token" of each of the four jobs
  - the step "The OSS Verify App's token for the first write"
  - the step "The OSS Verify App's token for a hold of an older head"
  - the step "Sign in as the OSS Verify App to approve"

  The env `APP_KEY_SET` of the post job and of the two jobs of the withdrawal
  reads only whether the key is set, as `true` or `false`. The hold job has no
  `APP_KEY_SET`.
- `first`: the steps "The OSS Verify App's token for the first write" and
  "Withdraw the approval for Theorem's import before any other write of this
  run". They run first in the post job of `FIRST`. The token step also runs
  for each review of a pull request (`FINAL`, `kind` `pr`). It does not run
  when the output `hands_off` of the trust job is `true`. The step "Take the
  label review-held off" uses that token for `old`. When the token step gave
  no token, `old` can get one from `owed`. The token step has
  `continue-on-error`. The next step reads the check runs of the head with the
  token of this job, as `approvals` reads them. The head is the head of the
  review, else the head of the gather job or of the trust job, as for the step
  of the withdrawal. An answer has no head of a review. The step finds each
  approval of the App for this pull request from a read at or before `READ`.
  With none, it writes nothing. Else it changes each one to `neutral`, with the
  token of the App. For an answer, the cause is `answer`, and the outcome is
  the state of the answer. When the answer starts a fix, the review job gives
  no state, and the outcome is `fix`. For a review, the cause comes from the
  state of the review: `points` for `person` and `owner`, `blocking` for
  `change` and a state of its fix, and `access` for a pass. The author is a
  writer, or GitHub did not say the author's access, and only the pass of an
  outsider approves. For the review of an outsider, only the causes `points`
  and `blocking` make `FIRST`. The outcome is the state of the review. The
  title, the summary and the text are those that the step of the withdrawal
  writes for that cause and that outcome. The text has the marker line
  `<!-- repo-pairs-import-withdrawn <head> <run> <time> -->`. It names this
  run and the time of the change. The step writes the outputs `withdrew` and
  `approval`. When GitHub refuses a change, it writes the output `app`
  (`withdraw`). It then posts a comment of a withdrawal and fails. For a
  review, that comment names this run and its review. For an answer, it names
  no run, as the comment that the step of the withdrawal writes for an answer.
  So the hold job holds the item, and the comment records the withdrawal that
  is owed. When the read of the first withdrawal fails, it gives a warning,
  changes nothing and ends with success. When it finds an approval but has no
  token, it does the same. The later steps then withdraw as in another run.
  The step of the withdrawal uses the token of the step "The OSS Verify App's
  token" (`app`). When that step gave no token either, the step of the
  withdrawal fails at the call of the App. The first withdrawal gives the
  output `done` when its read finds no approval, and when it has a token for
  its change. With `DONE`, the step of the withdrawal of this run changes no
  check run, because the first withdrawal changed each such approval already,
  or found none. It reads the approvals once, with no bound on the read, only
  for its log line. It only completes the withdrawal: it deletes the comments
  of a withdrawal of the head ("The comment of a withdrawal"). The two steps
  do not run when the output `hands_off` of the trust job is `true`: for an
  item of `HANDS_OFF`, and for a release pull request that a run by hand
  reviews. The run of such an item writes nothing but its review comment.
- `same` and `newer`: `same` is the id of a reply with this body. `newer` is
  the id of the newest reply that is newer than each comment of another
  account. Each is `-` for none. A reply is any comment of
  `github-actions[bot]` but the label comment and the hold comments, which
  are records ([review-answer.md](review-answer.md), "The issue draft").
- The import step: "Approve the head for Theorem's import when the rule
  holds", and [review.md](review.md), "Theorem's import", tell what the step
  reads and what it records. They also tell the decision of a relabel and of
  a review with no screen of its own, and the comment of a withdrawal, which
  the step posts ahead.
- `cause_of <state>`: the cause of a withdrawal that the state of a review
  gives. It gives `points` when the review gives points for a person at
  Theorem (`person` or `owner`). It gives `blocking` when the review gives a
  blocking finding (`change`, or a state of its fix). For any other state, it
  gives nothing, with the status 1.
- `moved`: gives 0, and says so, when the pull request is closed or at
  another head than `HEAD`. It then gives the output `moved`, so that the
  label job writes nothing for that head. It sets `changed`, the count of the
  changed files. A review of `HEAD` with points or a blocking finding still
  gives the output `withdraw`, but not a relabel. So does a pass of a run of a
  writer or of an unknown author, for the cause `access`. The author can push
  `HEAD` again, and an approval of `HEAD` then matches again. The cause of
  such a review needs none of the files. The step calls `moved` again after it
  reads the changed files. The files are the files of the head only while the
  pull request still has that head.
- `withdraws <cause> <outcome>`: the outputs that the step of the withdrawal
  reads. It also writes the comment of the withdrawal at once, when the cell
  withdraws and the read finds an approval, or when the read fails.
- `reviews <state>...`: the rule of the reviews of the head, for a run that
  reads it ([review.md](review.md), "Theorem's import"). The states are those
  of the reviews since the newest screened review. The newest that gives
  points or a blocking finding sets `cause` and `outcome`, while an approval
  stands.
- `last` and `pending`: the comment of an earlier withdrawal of the head
  (`pending_comment`, and [review.md](review.md), "Theorem's import"). While
  it stands, a run that reads the head withdraws again, and records no check
  run. Its cause is `pending` when the reviews give none (`pends`). Only a
  relabel reads the label comment (`last`). It reads it before it finds the
  comment of the earlier withdrawal.
- A lifted withdrawal: a run that reads the files after a withdrawal for the
  files lifts it, and a relabel does too. A withdrawal for a verdict or a hold
  is lifted only by a screened pass whose run read the head after the time
  that the withdrawal names ([review.md](review.md), "Theorem's import"). A
  relabel lifts no withdrawal that names no source run. The withdrawal of the
  withdraw job is one: its marker line has `-` in the place of the run.
- A state that comes back: a state of a decision, or `withdrawn`, comes back
  to the state of the review that the decision took. The line
  `repo-pairs-import-from` of the comment keeps that state for the head. For
  example, `owner-import` comes from the approval of a code owner (`owner`),
  or from a review that passed (`decide`). Each gives its own label with no
  variable.
- The outcome: the outcome is the state of the decision (`$state`), not the
  state of the review (`$STATE`). The step of the withdrawal reads the cell of
  the state that this run ends in. The review state `owner` can end in
  `owner-import`. The table of `rules.py` counts that state as a failed
  condition of the files (`FILES`), not as points (`CAUSES`).
- A screen job that failed: when its step "Sign in to Google Cloud" failed in
  this attempt, it read nothing, and its hold says so. Then no withdrawal is
  owed. A read of the jobs of this run that fails withdraws all the same: a
  rule that holds back fails closed.
- `verdict_stands`: sets `stands` to `true` when a comment of
  `github-actions[bot]` that carries its verdict stands for each comment of a
  withdrawal of `HEAD`. Else `stands` is `false`. "The comment of a
  withdrawal" gives the rule. The function fails when GitHub could not say.
- `completed`: no check run of the App approves `HEAD` now, and the output
  `withdrawn` names `HEAD`. "The comment of a withdrawal" tells which comment
  of a withdrawal of `HEAD` goes or stays. [review.md](review.md), "Theorem's
  import", tells when a relabel gives `withdrawn`. A deletion or a read that
  fails fails the step.
- No key, the step "Say in the run's summary that the OSS Verify App has no
  key": while the environment `post` has no key of the OSS Verify App
  (`APP_KEY_SET` is `false`), the steps that need the App do not use it. Each
  of them reads `APP_KEY_SET`, in its `if` or in its script, except these
  two:

  - the token step of `owed`. It runs only after `owed`, which reads
    `APP_KEY_SET`.
  - the step "Take the label review-held off". It reads no `APP_KEY_SET`.
    With no key, it has no token of the App, so it keeps each hold whose
    approval it must withdraw (`old`).

  The step "Say in the run's summary that the OSS Verify App has no key"
  writes one line in that summary. The job then ends with success, so the
  hold job holds nothing for the App.
- `EVENT`, `ACTOR`, `STARTED` and `READ` of the step "Post the review, or
  replace the one posted before": `EVENT` and `ACTOR` say whether a person or
  an App of the `APPS` started this run by hand, for an item of `HANDS_OFF`.
  `READ` and `STARTED` say when the gather job read the head and when the
  trust job started, for the words ("The order of the words on a head").
- `source_of`: sets `src` to the source `<run> <time>` of a withdrawal that
  this run decides again, else to `-` ("Withdraw the approval for Theorem's
  import when a later run does not approve the head").
- `app`, `recorded` and `granted` of the import step: `app` names the call of
  the App that failed, if any. The step writes it, and then fails. With no
  check run, `approved` becomes `import`. The row of the table of `rules.py`
  for the cell gates the record. `decision()` decides it where the record of
  the row is `rule`.
- `why` of the step of the withdrawal: the title and the text of the check
  run say why, in words that the author of the pull request reads among its
  checks. "Withdraw the approval for Theorem's import when a later run does
  not approve the head" tells the cause `pending`.
- The job: the post job posts what the run decided, holds no model, and
  decides the label of an outside item. The steps that need the OSS Verify App
  come after each step that posts ("The post job"). The first withdrawal comes
  before each step that posts. The token step of `owed` comes after the review
  posts, and before the answer or the fix posts. So does `old` of the step
  "Take the label review-held off".
- `needs`: the post job comes after the working job, whose outputs an answer
  and a relabel read. The result of that job does not matter. It also comes
  after the gather job, whose count of the paths under `.github/` an approval
  reads.
- `posted`, the step "Post the review, or replace the one posted before": the
  state that it gives, an item of `HANDS_OFF`, and a newer word of another run.
  "Post the review, or replace the one posted before" and "The order of the
  words on a head" tell them.
- `review-author`: a run that shows no label marks its review with the line
  `review-author`. Each review names the run that posts it ("The order of the
  words on a head").
- `line`: the line of the verdict of this review in its own header, which the
  comment step wrote. `STATE` can differ from it. When the fix ran, `STATE` is
  the state of the fix: `fix`, `will-fix` or `fix-stop`.
- `kept`: a review with no screen of its own never replaces a screened review
  of the head with a person verdict or a blocking finding. It posts a new
  comment ([review.md](review.md), "Theorem's import").
- `held` of the step "Take the label review-held off": for each hold comment,
  the time when its run read the head, its id and its task (`answer` or
  `review`). Then come the run that wrote it, the head of the hold of a
  screen, and the head that the hold names (`named`). In the hold comment,
  `named` comes from the first line that names a head. That line is one of
  these:
  - a marker of a kind
    (`<!-- review-held-<kind> <run> <tries> <by> <head> -->`)
  - the line `review-screen-held`
  - the line `review-hold-head`

  The hold job and the step of the stop give each of these lines of one hold
  the same head. The time is the line `review-read`, else the last edit. A
  missing run or head is `-`. A line that names the head `-` (its run read no
  head) gives `-` too. A hold with a line `review-read`, no marker of a kind
  and none of those three lines names no head of its run: its `named` is `?`.
- `old <head>` of the step "Take the label review-held off": it withdraws
  each approval of a head that the pull request left, before the step deletes
  a hold of that head. For `?` it gives 1 at once, and sets `why`: it cannot
  withdraw an approval of a head that it does not know. Else it reads the
  check runs of the App on that head for this pull request (`external_id`
  `<number>:<head>`), with the token of this job. It
  takes only those that stand at `success`. As `approvals` does, it takes only
  an approval from a read at or before the read of this run (`since`). It
  changes each one to `neutral`, with the token of the App (`APP_TOKEN`). That
  token comes from "The OSS Verify App's token for the first write". Else it
  comes from "The OSS Verify App's token for a hold of an older head" (`owed`).
  The title
  says that the commit is not
  approved for Theorem's import, and gives a stale hold of that commit as the
  cause. The summary names this run, and says that the run found a hold of
  that commit after the pull request moved to another head. The text is the
  marker line `<!-- repo-pairs-import-withdrawn <head> <run> <since> -->`,
  with this run. It gives 1, and sets `why`, when the read fails, when it has
  no token, or when GitHub refuses a change. The step then keeps that hold and
  the label. With no such approval, it gives 0. With a second word (`old
  <head> read`), it only reads: it gives 0 when no such approval stands, and
  1 when one stands or the read fails. It sets `why` for each 1. An answer
  reads so for a hold of another run.
- `owed`, the step "Find a hold of an older head whose approval stands": the
  step that gets `old` a token of the App. It runs when the step "The OSS
  Verify App's token for the first write" gave no token. It runs under the
  `if` of the step "Take the label review-held off", and only while the
  environment has the key (`APP_KEY_SET`). It reads nothing when this run read
  no head (`HEAD` is
  empty), or for an item of `HANDS_OFF`. Else it reads the head of the pull
  request now. It reads the hold comments of the task of this run, and the
  head that each one names, as `held` reads them. For each head that the pull
  request left, it reads the check runs of the App on that head, as `old`
  reads them. It takes a check run at `success` from a read at any time. At
  the first one, it gives the output `owed` (`true`). It also gives `owed`
  when a read fails, so that the step "Take the label review-held off"
  decides (it fails closed). The next step, "The OSS Verify App's token for a
  hold of an older head", runs only on `owed`. So it makes a token after such
  an approval, and after a read that fails. In each other case, it makes no
  token. It asks for `permission-checks: write` alone, and it has
  `continue-on-error`. With no token, `old` gives 1 for each such approval,
  and the step keeps the hold and the label.
- `comments` of the step "Post the approved reply": the step compares only the
  bodies of the comments of `github-actions[bot]`, and only the time of each
  other comment. So it keeps no body of a comment of another account.
- The checkout of `.github/review` of `main`, for `rules.py`: the own rules of
  this file, never the rules of the pull request. After a screen that did not
  pass, only the step of the withdrawal reads it. That step needs the key of
  the OSS Verify App.
- `token`, the step "The OSS Verify App's token": a token for this repository
  alone, in a run whose task needs it. The approval of held runs has a token
  step of its own, the next step ("The OSS Verify App's token").
- `sign-in`, the step "Sign in as the OSS Verify App to approve": the own token
  of the approval, with no `continue-on-error`. So a mint that fails makes
  this step fail, by its name, and the approval judges nothing ("Sign in as
  the OSS Verify App to approve").
- `HISTORY`: for a review with no screen of its own, the states of the reviews
  of the head since its newest screened review. The step that posts the review
  carried them into the review comment.
- `cell`: the route of the table of `rules.py` for this run. That is the task,
  but `unscreened` for a review or a rescreen with no screen of its own
  ("Approve the head for Theorem's import when the rule holds").
- `checked`: the head has the check run of the App, so the screen and the
  review of an earlier run passed it. A relabel reads whether a screen passed
  the head from the newest review comment of the head instead.
- `standing`: the review counts as screened only while an approval of the head
  stands and no review of the head gives a cause. It then decides as the
  screened review that recorded that approval. It records nothing.
- `carried`: the reviews of the head since its newest screened review. That is
  that review alone when it is the newest. Else it is the states that the
  newest carries, or the own state of the newest screened comment, and its own
  state.
- `screened` of a relabel: whether the head counts as screened
  ([review.md](review.md), "Theorem's import"). It counts when no word of
  another run is newer than that review (`rules.py newer-word`, and "The order
  of the words on a head").
- `screened`, for a run that is not a relabel: `true` on the route `screen`.
  On that route, the review job runs only after the screen of this run passed
  the head.
- `reviewed`, for a relabel: the newest review comment of the head, and the
  newest one with the line `review-screened`.
- `read_at`, for a relabel: the time at which the run of that review read the
  head (its line `review-read`), else `-`.
- `carried` of the step of the withdrawal: the jq function that gives the
  verdict (`hold` or `review`) that the run line of a comment of a withdrawal
  names, else `null`.
- `judged`: the head that the decision of the label comment judged, by its
  line `repo-pairs-import-from`. The line `repo-pairs-import-paths` names the
  head now, also when no decision was made at that head.
- `rec`: the check run keeps the time of the read that it rests on. That is
  the read of this run, or for a relabel the read of the review that it rests
  on. A withdrawal changes only a check run whose read is not newer than its
  own.
- `unscreened`: a review with no screen of its own records nothing itself (the
  route `unscreened`). Its state `approved` stays while the check run of the
  App of this pull request on the head stands (`standing`).
- `runs`: for a run whose screen passed, a newer word of another run can stop
  its record. So can the newest check run. This step reads them again
  ("Approve the head for Theorem's import when the rule holds").
- `by`: the run that the marker line `repo-pairs-import-withdrawn` of the
  newest check run names. The withdraw job writes `-` in the place of that
  run, with a time ("The withdraw job"). For it, `by` is `failed`. The
  line of this step in the log then says that a run failed in its first job,
  and that no job of that run gave a verdict or a hold.
- `dated`: the latest time of a marker line of the withdraw job, with `-` in
  the place of the run. It is the latest such time on any check run of the
  App for this pull request on the head, not only on the newest one. The last
  field of each line of `runs` is the latest such time of that check run.
  A withdraw job adds its own marker line also to a check run that another run
  withdrew first ("The withdraw job"). So each read job that found an approval
  counts. The step records no check run while `READ` is not after `dated`.
- `external_id`: it and the title name this pull request and its head. GitHub
  shows the check runs of a commit on each pull request that has that commit,
  also on the pull request of another fork.
- `cause`: the cause of a later review that does not meet the rule:
  `points`, `blocking`, `files` or `access` ("Approve the head for Theorem's
  import when the rule holds").
- `withdrawn`, the step "Withdraw the approval for Theorem's import when a later
  run does not approve the head": that section and "The comment of a
  withdrawal" tell what it does ([review.md](review.md), "Theorem's import").
- `WHY`: the cause, and the outcome of the cell that the table reads
  ("Withdraw the approval for Theorem's import when a later run does not
  approve the head").
- `BARE` and `READ` of the step of the withdrawal: `READ` is when this run read
  the head. `BARE` says that the step that posts the review gave way to a run
  that withdraws for itself ("The order of the words on a head").
- `spare`: sets `spared`, the ids of the marks of other runs that still count.
  No hold comment of `HEAD` came after them ("The comment of a withdrawal").
- `unwithdrawn`: a trap of the step covers the time from its first write or
  read of a withdrawal to its last change of a check run. In that time it
  writes the output `unwithdrawn` when the step fails, or when GitHub cancels
  it with a signal. So the hold job holds the item of any author for a new
  try, as for an outsider. After the review of a writer or of an unknown
  author, a re-run holds it again only while a withdrawal is left, or when a
  read fails ("Code notes: hold", `left`). The step takes the trap off after
  its last change of a check run, before `mark` and `completed`. It also takes
  it off when no approval is left to withdraw. No test shows how GitHub
  cancels a step. The job output `unwithdrawn` also reads the outcome
  `cancelled` of the step.

  After a screen whose sign-in failed (`signin`), the hold is the hold of that
  sign-in. When `screen_held` is `true`, it is the screen's hold. Else it is a
  post hold. The screen's hold and the post hold have the line of the call of
  the App when the step also wrote the output `app`. A screen's hold of the
  same head can stay in place of the hold of the sign-in or the post hold
  ("Code notes: hold", `screen_held`).
- `own`: the comment of the own review or answer of this run
  (`pending_comment`). It names this run for its review. A relabel, the cause
  `pending` and the screen of another run name no run, and keep a comment as
  it is. The step writes it before its change of a check run.
- `mark`: the mark of the screen of this run (`SCREEN_HELD`), which names this
  run and its verdict `hold`. The step writes it after its read of the check
  runs and its change of each approval. So the change is its first write. It
  writes it also when it finds no approval, and before it fails at the read,
  at the token or at a change.
  No other writer job of the item runs within the post job. So the mark still
  comes before the post job of another run ("The comment of a withdrawal").
- `src`: the source run, and a time at or after its verdict ("Withdraw the
  approval for Theorem's import when a later run does not approve the head").
- `reviews`, in the step that posts the review: the review comments of
  `github-actions[bot]`, each as `{id, body, at}`, in the order of the list.
  The newest is the one that this review replaces.
- `STATE`, `RUN_ID` and `STARTED` of the import step: `STATE` is the state of
  the posted fix or review. When the pull request moved to another head, it
  is the state of the review. `RUN_ID` is the run whose review comment
  carries the verdict of a withdrawal that this step decides
  (`pending_comment`). `STARTED` and `READ` are when this run started, and
  when its gather job read the head ("The order of the words on a head").
- `shown` of a relabel: when `SHOWN` is `screen`, the working job took the
  label of a screen's hold off. So the hold comments count for the newer word
  of that relabel.
- The cause of a relabel that records nothing (`why`): no state of a review of
  the head, a newest review that did not pass, or one that passed with no
  screen of its own run.
- `stamp` and `from`: `stamp` is the time of the decision. `from` is the
  review state that the decision took, with the word `screened` when a screen
  passed.
- `HEAD`, `ROUTE`, `DECISION` and `SOURCE` of the step of the withdrawal:
  `HEAD` is the head that the review read, or that the gather job read. A
  relabel reads neither, so it takes the head of the trust job. `ROUTE` is
  the route of the cell that the table reads: the route of the import step,
  which is `unscreened` for a review with no screen of its own, or else the
  task. `DECISION` is the state of the decision of the import step, which a
  relabel can replace (`completed`). `SOURCE` is the source of a withdrawal
  that a relabel or the cause `pending` decides again (`source_of` of the
  import step).
- `decides <state>`: 0 for a state that `rules.py import` decides on (its
  `PASSED` and `POINTS`), and 1 for any other state. `rules.py import` gives
  such another state back as it is, with no check run. So for that state the
  step reads no changed path and no `CODEOWNERS`.

### Code notes: hold

- `needs`: the hold job comes after the working job, whose outputs a run by
  hand reads, and after the post job, whose failure the hold job holds. A
  review job that failed, or that GitHub cancelled, after its verdict was
  final (its output `body`) is no hold. The post job posts that review ("The
  hold job").
- `permissions`: `actions: read` reads the jobs of this run. Did the cap stop
  the review? Did the sign-in of the screen fail? It also reads the runs of
  this workflow: did a newer run of the item cancel this one? `checks: read`
  reads the check runs of the head, before the comment of a withdrawal that
  the post job did not complete ("The comment of a withdrawal"), for `left`,
  and for `stale`. The job is in the environment `post` in every run, because
  the token step of `stale` needs the secret `OSS_VERIFY_APP_PRIVATE_KEY` of
  `post`.
- The env: `TASK` is `approve` for the pull request of a first-time
  contributor. The run approves its held runs only when the screen passes it.
  `KIND` is `issue` for an issue, which gets no fix. So a failed read of the
  steps of its answer gives `unread` (`unfinished`). `GATHER` is `failure`
  when the gather job failed, so neither the screen nor the review ran.
  `POST` is `failure` or `cancelled` when the post job did not finish what
  this run posts (the hold of kind `post`).

  `CLOSED` is `true` when the post job of a catch-up closed the pull request
  and could not open it again (its output `closed`). `HELD_HEAD` is the head
  that this run was for. `READ` is the time when the run read the
  conversation: the time of the gather job, or of the trust job for a run that
  gathered nothing. `WAS` is the state that the working job took off, and
  `SHOWN` is what the label comment showed then. On the route `review`, with
  no failed or cancelled post job, the hold job gives back `WAS`, or `held`
  when `SHOWN` is `held`. But when a newer run that decides cancelled the
  review, the hold job gives back nothing (`cancelled`, below). For an answer
  and for a relabel, on any route, it reads the kept state in place of `WAS`
  (the read of the kept state, below).
- `APP`, `POSTED` and `POSTED_BACK`: `APP` is the call of the OSS Verify App
  that failed in the post job (`record` or `withdraw`), when only that call
  failed. `POSTED` is the state that the post job decided, and `POSTED_BACK`
  says whether that state is given back. A hold of the call alone keeps that
  state. The state also tells whether the posted review asks the author for a
  change.
- `keep` and `asked`: `keep` is `true` when the hold keeps the state that the
  post job decided, because only a call of the App failed. `asked` is the
  state that waits on the author, which a hold that is not tried again ends
  in. That is the state of the post job, or the state that an answer or a
  relabel keeps, since each gives it back. `replied` is no such kept state:
  the answer is the answer to the question of the author after the reply
  ("The text of a hold comment").
- The read of the kept state: an answer and a relabel read the newest label
  comment, and take the state that it keeps in place of `WAS`. That is the
  state that stands when the hold writes. `WAS` is the state when the working
  job ran, and another run can write a newer state after that job. The hold
  takes `WAS` only when the item has no label comment. `bot` keeps the
  comments of `github-actions[bot]` that this read gives, and `lc` keeps the
  newest label comment. A read that fails gives `unread`, also in place of
  `WAS`. "The text of a hold comment" tells when the read gives `unread`, when
  a blocking finding gives no step, and which step a label comment of
  `stopped` or of `screen` gives (`hedge`).

  `kept_at <head>` applies the rules of a head to that state. These are the
  blocking finding at another head, `hedge` at another head, a newer review,
  and `asked`. It starts from what the read gave: `was` and `hedged` keep
  `WAS` and `hedge`, and `back` keeps `POSTED_BACK` of the post job. The hold
  calls it with `held_head`. With no `held_head`, it reads the head now when
  the label comment records a blocking finding. The stale hold of an answer
  calls it a second time, with the head now (a stale hold).

  After `kept_at` drops a blocking finding at another head (`stale`), it
  reads the newest review of `<head>` in `bot` (`settled` with a second
  word). When that review asks for a change, `hedge` is `change`, so the hold
  gives the step of `change`. With no review of `<head>`, or with a newest
  review that asks for no change, the hold gives no step of a change. The
  block `labels` does the same after it drops such a finding ("Code notes:
  label", the kept step).
- A newer review: the hold calls `settled` ("The next step of the author")
  with the head now, and gives it the comments in `bot`. When it is true, the
  kept blocking finding or the step of `change` of `hedge` gives no step.
  `stale` is then `true` too, so the hold does not ask for the same state that
  the post job gave back ("The text of a hold comment").
- `judge`: reads once, when a hold needs it, whether this attempt of this run
  counts one try (`counts_try`, which sets `outcome`). The jobs before this
  one have all finished then. `one` is `true` when the attempt counts one. A
  read that fails only warns: no step of the run counts as failed, and the run
  counts one try.
- `screen_held`: the post job ran after the screen of this run, only to
  withdraw the approval of its head by the App. `OUTSIDER` holds the login of
  an account without write access whose action or item the screen reads
  (`OUTSIDER`, below). Whatever stopped that job, also a failed sign-in of the
  App (no token), the hold of the screen keeps its place: its text, and the
  state `screen`. The hold job writes with the token of the workflow.

  A screen that a maintainer asked for in a run by hand has no such account in
  `OUTSIDER`, so `screen_held` is `false` after it. The text and the state of
  the hold then come from the first of these branches whose condition holds:
  - The sign-in of the screen failed: a hold that says so, in the state
    `stopped`.
  - The post job did not finish: a post hold, which ends as each post hold
    does. It starts with the line of the call when only a call of the App
    failed. Else it starts "A run of the review workflow on this item stopped
    before it completed its work."
  - The gather job failed: a hold that says that neither the screen nor the
    work ran, in the state `stopped`.
  - The review job failed or was cancelled: a hold that says that the screen
    passed the item, but the review did not finish, in the state `stopped`.
  - Else: a hold that says that the screen did not pass the item, in the state
    `screen`.

  Each of these holds but the post hold starts "A maintainer asked for the
  automated screen before the review." Only the last of these holds is fresh.
  When a hold is not fresh, and the newest hold comment of its task is a
  screen's hold of the same head, that comment stays. The item then ends in
  `screen`, and that comment gets the line of the call when only a call of the
  App failed. For a hold with a head, the hold job checks whether that head is
  stale. For a fresh hold with a head, it also checks for a newer word ("The
  order of the words on a head").
- `unfinished`: what did not finish, and what the author does ("The text of a
  hold comment"). A read of the jobs that fails counts as a failure of the
  step that posts. That step is the review's for a review or a rescreen, the
  fix's for an answer on a pull request, and the reply's for a reply. An issue
  gets no fix, so for an answer on an issue, that read gives `unread`.
- `asked` of a post hold: the state that the post job decided (`POSTED`),
  when that state waits on the author. When the post job gave that state back
  (`POSTED_BACK`), the hold does not ask for it in three cases. The first is a
  blocking finding at another head than the head now, or one that a newer
  review settled (`stale`). The second is a read of the label comment that
  failed (`WAS` is `unread`). The third is `replied`, which an answer gives
  back on an issue that got its reply. The held answer is the answer to the
  question after that reply.
- `OUTSIDER`: the account that the trust job counted at the limit. It has no
  write access, and it is none of the `APPS`. For an event, it is the account
  whose action started the run. That is the actor of the `pr` run, or the
  author of the issue or of the comment. For a catch-up of the rescreen pass,
  it is the author of the item. For a rescreen, it is the account that the
  hold names. A code span shows the login and notifies no one.
- `fresh`: `true` when this hold is a result of the own screen of this run,
  which did not pass the item (the state `screen`). This is so also when the
  post job after it did not finish. A hold of a call of the App alone is no
  such hold, also when the post job decided the state `screen`. An example is
  a run by hand after the hold of the screen of another run. The hold comment
  of the own screen names the head that the screen held (the line
  `review-screen-held`), before the marker of a post hold.
- `hold-head`: a hold comment with no marker (no kind, and no line
  `review-screen-held`) names the head that this run read (`held_head`) in
  the line `review-hold-head`. That line comes after the other lines at the
  top of the comment, before the title. On a pull request (`KIND` is `pr`), a
  run that read no head gives the line with the head `-`. A hold of an issue
  has no head, so it gets no such line ("The hold job"). The name
  `review-hold-head` does not start with `review-held-`, so no reader of a
  marker of a kind takes the line for a marker. With no marker, the text of
  the hold still ends the comment.
- `outranked`: `true` when a newer word of the review outranks the hold of an
  answer, and no answer or hold comment of an answer has a later read ("The
  hold job"). The job writes that hold all the same. The newer word can be a
  comment of a withdrawal of another run, so the job then deletes no comment
  of a withdrawal but the mark of its own run (`unmark`).
- `ended <what>`: sets `tried`, the sentences of a hold that no pass tries
  again, because its run counted `REVIEW_TRIES` tries. They say that `<what>`
  does not start again by itself, and that a person at Theorem starts it.
  `again` stays empty, as for the stop of a held work.
- `unrecorded` and `undone`: when only a call of the OSS Verify App failed in
  the post job (its output `app`), `unrecorded` is the line that says which
  call did not complete. The rescreen pass tries that call again, as for each
  post hold. The hold gives `undone`, which names that call, to `retried`.
  When a call of a withdrawal failed, the run of a writer or an unknown
  author writes no label comment, or only the state `import`. It writes
  `import` only when the post job changed another check run of the head
  before that call failed (`WITHDREW`). The label comment of `import` does
  not say that an approval stays. So `unrecorded` also says who can withdraw
  that approval.
- `todo`: the next step of the author in the state that this hold keeps
  (`asked`). It can also be the step that a label comment of `stopped` or of
  `screen` keeps (`hedge`, of an earlier run), the step of `unread`, or the
  step of any other state, which needs nothing of the author ("The next step
  of the author"). `hedge` is also `change` after `kept_at` dropped a blocking
  finding at another head and found a change in the newest review of the
  head.
  On a draft pull request, `todo` is empty in place of that last step
  (`item`, which reads the item once).
- The change that stands: a hold of a pull request with no step (`held`)
  reads the newest review of the head, for every task. For the stale hold of
  an answer, the head is `moved`, the head now. Else it is `held_head`. When
  the hold has no head, as for an answer at the limit, it is the head now.
  When that review asks for a change, the step is `change` (`settled` with a
  second word). The label comment of `screen` does the same ("The next step
  of the author"). An answer and a relabel use the comments that they read
  already (`bot`).

  A hold that dropped a kept step (`stale`) reads no review here. After it
  drops a blocking finding at another head, `kept_at` reads the newest review
  of the head itself (the read of the kept state). When a read fails, the
  step is `unread`. A post hold takes this step only when it has no state
  that it posted (`asked`) and no `maybe`.

  The stale hold of an answer (`moved`) can still have no step after these
  reads and after `kept_at`. It then reads whether any review of the head now
  stands (`settled` with no second word). With none, the step is `unread`, not
  `held`. Its run read another head, and the author can push that head again.
  So the hold does not say that the author needs to do nothing. When a review
  of the head now asks for no change, the step stays `held`.
- `ready`: on a draft pull request with an empty `todo`, the words that say
  when the work of a review or of an approval can start again: after the
  author marks the pull request ready for review. The hold after a gather job
  that failed and the screen's hold say them, as they have no next try ("The
  text of a hold comment").
- `next_run`: on a draft pull request, the sentence after the sentences of
  `ended`: a new run of the review workflow can also start after the author
  marks the pull request ready for review ("The text of a hold comment"). The
  hold of an answer and the hold of a request to resolve a merge conflict
  (the task `conflict`) do not give it. With a merge conflict, GitHub starts
  no `pr` run, and the rescreen pass starts no new request at the head. A
  screened review that did not finish in `REVIEW_TRIES` tries gives that
  sentence too. `m` holds the words that `ready` and `next_run` share. The
  hold reads the item once (`item`).
- The job: when an item is held, the hold job writes the hold comment of each
  held task, with the marker
  `<!-- review-held-<kind> <run> <tries> <by> <head> -->`. The rescreen pass
  tries a hold again by that marker ("The hold job").
- `WITHDRAWN`: the head whose withdrawal of the approval of the App the post
  job completed, if any. After the own screen of this run, this job deletes
  each comment of that withdrawal, once it wrote the hold comment of that
  screen.
- `SCREEN_VERDICT_HELD`: `true` when the screen ran and its verdict held the
  item. It is `false` for a screen job that failed, unlike `SCREEN_HELD` of
  the post job ("The hold job").
- `SCREEN_FAILED`: `true` when the screen job failed, as `SCREEN_FAILED` of
  the post job. An approval owes its withdrawal then. Its hold stays the hold
  of the screen, unless the sign-in of the screen failed ("The hold job").
- `AUTHOR_KIND`: the kind of the author of the item. The hold comment and the
  mark of a run that shows no label say it in their line `review-author`
  ("The order of the words on a head").
- `left`: what is left of the withdrawal of the review of a pull request of a
  writer or of an unknown author (`REVIEW` is not `skipped`). The `if` of the
  job holds for such a review when its post job failed or was cancelled at
  any step, because the verdict decides that the run withdraws. With no `app`,
  attempt 1 of the run reads nothing. It goes on to the hold of a post job
  that did not finish, which counts its try toward `REVIEW_TRIES` (`counted`).
  A re-run (`RUN_ATTEMPT` above 1) with a head first reads the check runs of
  `held_head` (`approvals`), the comments of a withdrawal of it
  (`pending_comment`), and the hold comments of the item (`holds`). When an
  approval from a read at or before `READ` or such a comment stands, or when
  a read fails, it goes on to that hold. That hold gets the kind `post` and a
  next try only below `REVIEW_TRIES` tries and when `retries` is `true`. Else
  it has no next try (`ended`).

  When no such approval and no such comment stands, the re-run reads the
  hold comments of this run (`ours`). Such a hold comment is a post hold that
  this run wrote. Its marker `review-held-post` names this run as `<by>`. It
  has no line `<!-- review-screen-held <head> -->`. An earlier attempt of this
  run can keep a screen's hold of another run. It then writes its own marker
  into that comment ("Code notes: hold", the line of a call). That comment
  stays the screen's hold of another run, and the re-run never deletes it.
  A hold of this run with no kind (`ended`) has no marker of a kind, only its
  line `review-hold-head` (`hold-head`), so it is not in `ours` either. With
  no hold comment in `ours`, the re-run writes no hold
  comment and changes no label. So after a hold at `REVIEW_TRIES` tries, or
  with `retries` `false`, a re-run by hand deletes nothing. That hold and the
  label `review-held` stay for a person at Theorem, as the hold comment says
  (`who`).

  Else the re-run settles its own post holds when each older run completed
  (`older`). It deletes each hold comment of `ours`. It takes the label
  `review-held` off when no other hold comment stands (`others`). A hold of
  the answer, a screen's hold, or a hold of another run, is another hold
  comment. A hold comment of this run that the re-run could not delete counts
  in `others` too. The re-run writes no hold comment and gives no state. So
  the rescreen pass finds no hold of this run to try again.

  For `left`, the text of the hold of a post job that did not finish says
  that the review workflow may need to withdraw an approval of the head. It
  also says who checks that (`who`): the next try of that work when the hold
  has a kind, else a person at Theorem. It does not say that an approval
  stands, because attempt 1 reads nothing.
- `older`: the post job of an older run can record an approval of the head
  after the re-run reads that none stands. So the re-run settles its own hold
  only when each other run of the review workflow on the item that started
  before `READ` completed. This is so whatever the age of `READ`.

  The re-run reads only the runs that are not complete. It makes 10 reads with
  `GITHUB_TOKEN` (`actions: read`), one for each of the statuses `requested`,
  `pending`, `waiting`, `queued` and `in_progress`, in that order, and then
  the same 5 again. It reads every page of each. A run goes through those
  statuses in that order ("Count the reviews of the last hour"). So a run
  that moves on while the re-run reads the first 5 lists is in a later list
  of those 5. The same is true of the second 5 lists. A run that goes back,
  such as a job that waits for its concurrency group or its environment, can
  be in one of the second 5 lists.

  The re-run reads by status, with no `created` filter. A list with a
  `created` filter and no `status` filter also holds the runs that are
  complete, and GitHub stops it at 1,000 runs. So such a list can leave out a
  run that is not complete.

  The re-run takes each run whose name names this item (`#<n>`) or the head
  (`review <head> by`). It takes no run of the event `pull_request`, because
  a fork can run its own copy of `review.yml` with any name. Such a run that
  GitHub made before `READ` and that is not complete stops the settle.

  A list that GitHub cut stops the settle: the smallest `total_count` of its
  pages is more than the runs of all its pages. So do 10 lists of which none
  holds this run, and a read that fails. This run is not complete, so one of
  the lists holds it. The re-run settles only when each of the 10 reads
  answered whole, and none of the lists holds a run that stops the settle
  (above).

  GitHub lists at most 1,000 runs for a `status` filter. In each case that
  stops the settle, the re-run goes on to the hold of a post job that did not
  finish, which counts its try toward `REVIEW_TRIES`. The log line of the job
  then says that it could not read the runs that are not complete, or it
  names the runs that stop the settle. At `REVIEW_TRIES` tries that hold has
  no next try, and a person at Theorem starts the work again.
- `unmark`: deletes the own mark of this run at the end of this job, when no
  withdrawal of `held_head` is owed (`settled`). A stale hold of each task other
  than an answer does not call it (a stale hold). "The comment of a withdrawal"
  tells more.
- `ends`: writes the word of the state that this hold ends in. The label job
  reads that word in the table of `rules.py`, for any kind of author
  ([review.md](review.md), "Labels").
- `note <line>`: the line goes to the log of this run, as a notice, and to its
  summary.
- `next`: the time of the next try, 67 minutes from now ("The hold comment").
- `item`: sets `item_now` (`open`, `draft` or `closed`) from one read of this
  item. When that read fails, the item counts as open.
- `retried <what>`: sets `tried` and `again`, the sentences of the hold comment
  about the next try ("The hold comment").
- `told`: what a person at Theorem can do next. It goes to the log and the
  summary of this run, where the people of Theorem read it. It never goes into
  the comment, because no posted text tells its reader to run a command.
- `work`: the held work, which the hold comment names. That is the review, or
  the answer to the comment of the author. The review is a review, its
  rescreen, a draft, an approval, or the post of each other task. Its title
  comes below.
- `checks`: for an approval (the task `approve`) of the pull request of a
  first-time contributor, why its checks have not run. Only the post job
  approves its held runs, after the screen passed it.
- `hedge` at another head: a label comment of `stopped` records no head of
  its step of `change`. So the hold cannot tell, and gives `unread`. The step
  of `change` of `screen` is the step of its blocking finding. That finding is
  of another head then, so the hold drops its step. The hold then reads the
  newest review of the head (the change that stands).
- `cancelled`: a newer run of the item, whose review job shares the
  concurrency group of this run, cancels the review of this run. That newer
  run decides, whoever asked for this one ("The hold job").
- A stale hold: a hold of a head that is not the head of the pull request now
  is stale ([review.md](review.md), "Labels"). An issue has no head (HTTP
  404). The stale hold first reads the approvals of its head (`stale`). For
  each task but an answer, it then writes no hold comment and changes no
  label, and its step ends there. It does not call `unmark`, so it keeps the
  mark of its run. `held_head` can become the head again, and the mark
  then still stops each run whose read of that head is older ("The comment of
  a withdrawal"). While that mark stands, each relabel of that head withdraws
  the approval of a later screened review, and records none. The same section
  tells what deletes such a kept mark.

  The stale hold of an answer goes on, because an answer belongs to a comment
  and not to a head. `moved` keeps the head now, and the hold calls `kept_at`
  again with that head (the read of the kept state). So the hold comment
  gives the next step of the author at the head now (the change that stands).
  When the hold has no other step and no review of the head now stands, that
  step is `unread` (same note).
  Each other part of that hold is as for a hold with no push: its text and
  its marker lines. The marker lines name `held_head`, the head that the run
  read. The hold deletes the comments of a withdrawal of `held_head`, and the
  mark of its run, as a hold with no push does.

  `line` is the end of the line in the log and in the summary, after the
  sentence that names the two heads. For each task but an answer, it says
  that the stale hold writes no hold comment and changes no label. For an
  answer, it says that an answer belongs to a comment, not to a head. Next,
  it says that the job first reads the check runs of `held_head`, and that it
  can then write the hold of the answer, with the next step of the author at
  the head now.

  The job writes no hold of the answer when that read fails (`stale`). That
  hold can also give way to a newer answer ("The hold job"). Then its own
  line in the log says so.
- `stale`: the head of a pull request can change back to an earlier commit.
  An approval of the App of that commit then matches the head again, and the
  import could use it before the next review of that head withdraws it. So a
  stale hold reads the check runs `repo-pairs/import-approved` of `held_head`,
  with `GITHUB_TOKEN` (`checks: read`). The output `stale` of its step gives
  the id of each check run of the App at the conclusion `success` for this
  pull request at that head, from a read at or before `READ`, as `approvals`
  reads them. Only with that output does the next step, "The OSS Verify App's
  token", make the token of the App. That step has the action and the inputs
  of the step of that name in the post job. A hold of the head now never
  makes the token.

  The step "Withdraw the approval of the head of a stale hold" uses that token
  for its `PATCH` alone. It changes each such check run to the conclusion
  `neutral`, as the withdraw job does. Its marker line names this run and the
  time of `READ` (`<!-- repo-pairs-import-withdrawn <head> <run> <read> -->`).
  With no `READ`, it has no marker line, and the summary gives "the time of
  this change". The stale hold of each task but an answer still writes no hold
  comment and changes no label.

  The stale hold of an answer gives the output `stale` before it writes its
  hold comment. The `if` of the token step and of the step of the withdrawal
  is `!cancelled() && steps.held.outputs.stale != ''`. So both steps run
  also when the step of the hold fails after that output, for example at the
  write of the hold comment. The approval is then withdrawn, and the job
  still fails. When GitHub cancels the job, neither step runs, and the
  approval stays.

  Each failure fails closed: the approval stays, the log names it, and the job
  fails. A read of the check runs that fails gives an error in the step of the
  hold. When the token step fails, for example with no key of the App, it
  goes on (`continue-on-error`). The next step then has no token: it gives an
  error that names the check runs, and fails. A refused `PATCH` gives an error
  for its check run. The step still changes the next one, and it fails at the
  end. The `if` of the label job admits a hold of a catch-up only when the
  hold job succeeded. So after a hold job that fails, the label job runs for a
  catch-up only when the post job succeeded.
- `mine`: the newest hold comment of the task of this run ("The text of a hold
  comment").
- `counted`: adds the try of this run to `tries`, when the run counts one. A
  hold of the post job counts one, but not after the own sign-in of the
  approval as the OSS Verify App, which judged nothing. A screened review that
  failed counts one too.
- `signin`: `true` when a sign-in of the screen failed in this attempt of this
  run (`counts_try`, "The text of a hold comment").
- `after_screen`: the screen did not pass the item, or its job failed but not
  at its sign-in. And the post job after it did not finish ("The hold job").
- `owed`: the post job after that screen did not complete the withdrawal of
  the head. So this job reads the check runs first, and writes the comment of
  a withdrawal for an approval ("The hold job").
- `retries`: `false` on the route `review` when the review job failed or was
  cancelled after its final verdict, as in a run by hand. A new try would run
  that review again, so the rescreen pass does not try the hold again ("The
  hold job").
- `title`: the title of the hold comment, by its held work ("The text of a
  hold comment").
- `cap`: the review job stopped at `SCREENED_HOURLY_CAP`. Its step of that
  name failed, in this attempt of this run.
- `GATHER` of a hold: the screen and the review need the gather job. Neither
  ran, and no screen read the item. The hold is not tried again. An approval
  approved no run, so the checks of its pull request wait.
- `approve` of the screen's hold: the pull request of a first-time
  contributor, whose held runs this run approves only when the screen passes it
  (the post job). It approved none, so its checks wait.
- The state `screen`: the screen did not pass the item, which then waits on
  Theorem. This is so also for an answer, whose hold gives the step of the
  state that it keeps (`todo`). The review of Theorem does not wait for that
  step.
- `seen`: for an answer with a `READ`, the words that name the read of its
  screen, before the words of the verdict: "The automated screen read this
  item at" the time of `READ`, "UTC" and a colon. The hold of the answer stays
  beside a word of the review of a later read, so its sentence names the read
  that it reports ("The text of a hold comment").
- A screen's hold that stays: a screen's hold of the head of a pull request
  stays until a newer screen of that head passes the head or holds it
  ([review.md](review.md), "Labels").
- The line of a call: the screen's hold that stays gets the line of the call
  of the App that did not complete ("The text of a hold comment").
- `marker` of the screen's hold: it has the marker of a post hold, because the
  rescreen pass runs the post job again. It also has the line of a call of the
  App that failed. At `REVIEW_TRIES` tries, it has no marker.
- `stays`: the state `screen` shows that hold, not a word of this run. So the
  label job keeps the read of the label comment, as for a state given back
  ("The read of the label comment"). A post hold does not do so.
- `HELD_LABEL`: the step reads the label `review-held` first. It makes the
  label when it is missing (HTTP 404), and gives it its colour and description
  when they differ. A failure only warns, because the addition of a label that
  does not exist makes it.
- `beside`: a hold comment of a newer read stays as it is. This hold then
  posts a comment of its own beside it.

### Code notes: label

- The checkout of `.github/review` of `main`, for `rules.py`: the own rules of
  this file, never the rules of the pull request.
- `AUTHOR_KIND`, `TASK`, `KIND` and `PATHS`: the cell of the table of
  `rules.py` that the block `labels` reads is the kind of the author and the
  route (the task). The kind of the item, and the value of the variable
  `REPO_PAIRS_IMPORT_PATHS` that the trust job read, give a marker line. That
  line names the head of a pull request now. This job reads no variable.
- `screened`: the head that a screen held, from the line `review-screen-held`
  of the hold comment that the stop rewrites. That hold stays when that head
  is the head of the pull request now. The comment then keeps the text of the
  hold of the screen and the state `screen`. Else the stop rewrites the
  comment and gives the state `stopped`. `outcome` is the last sentence of the
  error line, which says which of the two happened.
- The kept step, in the block `labels`: an answer and a relabel give the kept
  state back. So the text of `working` and of `held` of such a run gives the
  step of that state, and so does the text of `screen` of an answer. For
  `stopped` and `screen`, it is the step that the text of that label comment
  gave (`asked_in`). A blocking finding at another head than the head now
  gives no step of its own (`blocked`). Neither does a blocking finding that
  the newest review of the head settled (`settled`). When the label comment
  of `screen` of a pull request keeps no step, the block reads the newest
  review of the head now, for every task (`any`). So does the text of
  `working` of an answer or of a relabel whose kept state gives no step. A
  kept state that gives no step leaves the kept step empty. When that review
  asks for a change, the text gives the step of `change`. After `blocked`
  drops a kept step at another head, the block reads that review in the same
  way (`any`). With no review of the head now, the text then gives no step of
  a change. A
  kept step that `settled` dropped gives no step, because the newest review
  of the head asks for no change. The hold of an answer or of a relabel reads
  the same review after it drops a finding at another head ("The text of a
  hold comment"). So the hold comment and the label comment give the same
  step.
- `make_label <name> <colour> <description>`, in the block `labels`: reads the
  label first. It makes the label when the label is missing (HTTP 404). It
  sets the colour and the description only when they differ. A failure gives
  only a warning: a label that the step adds and that does not exist is made,
  with no colour and no description.
- `approvers <owners>`: sets `by`, `also` and `handles` from the JSON
  `<owners>` of the line `review-owners` (`rules.py import`).
- `describe <state> [<owners>] [<head>] [<draft>] [<checks>]`: sets `title`,
  `what` and `handles` of `<state>`. It fails for any other word ("The states
  of the label comment"). The step of the author comes from `next_step`, with
  `<checks>` as the kept step:
  - `stopped`: the step that its hold or its stop kept (`MAYBE`), as for
    `working`.
  - `screen` and `held`: the step of the state that the item keeps (the
    label).
  - `import`: the step of the newest review of a run of a writer or of an
    unknown author (`verdict`, "The label comment"). The kept step `unread` of
    `import` is a verdict that a hold held or that a stop stopped.
- `stated <body>`: the state that the label comment `<body>` shows, by its
  line `<!-- review-state <state> -->`. It gives nothing when the comment has
  no such line.
- `kept_state <body>`: the state that the label comment `<body>` keeps. That
  is the state that it shows. When it shows no state while automation works
  (`working` or `held`), it is the state of its line `review-was`. It gives
  nothing when the comment keeps no state.
- `asked_in <body>`: the kept step that the text of the label comment
  `<body>` gives, as the text of `working` gives it: `maybe`, `maybe-fix`,
  `maybe-reply`, `unread`, `change` or `conflict`. It gives nothing for none.
- `blocked_at <body>`: the head at which the line `repo-pairs-import-from` of
  the label comment `<body>` records a blocking finding (`fix`, `change` or
  `fix-stop`). It gives nothing for none.
- `label_comment`: the label comment of the item, of `github-actions[bot]`, as
  `{id, body}` in JSON. It gives nothing when the item has no label comment.
- `label <state> [<marker line>...]`: does what the row of the table of
  `rules.py` for (`AUTHOR_KIND`, `TASK`, `<state>`) says. It writes the marker
  lines into the label comment ("The label comment"). It does these things:
  - It sets one label. It takes the other label off (no label on the item is
    no error), and it makes and adds the label of the row. With
    `bare=comment` (a run of a writer or of an unknown author that withdrew
    an approval), it writes the label comment alone.
  - It edits the label comment in place.
  - A label of no state while automation works (`working` or `held`) keeps
    the state that the comment kept, in the line `review-was`. A label of a
    state, or of `approved`, needs that line no more.
  - The line `repo-pairs-import-paths` names the head now ("The label
    comment"). For a request to resolve a merge conflict on a draft, `checks`
    says whether GitHub holds the checks ("Ask the author to resolve the merge
    conflict").
  - It finds the head of the decision of the state, or of its held runs ("The
    label comment").
  - A state `stopped` that a run gives back keeps the step that the text of
    `working` gave (`asked_in`).
  - The title and the last marker line come from the line of the row that
    waits on someone, and from whom it waits on. For `owners`, these are the
    handles of the code owners that the text names.
- `mark <marker line>...`: writes each marker line into the label comment of
  the item, in place of the old line of its kind. It leaves the state of the
  comment as it is. An item with no label comment gets one of `working`, which
  keeps no state.
- The next step of the stop: "Say in the hold comment that the held work
  stops" tells it. For an answer, it is the next step of the author in the
  state that the label comment keeps. A blocking finding whose line
  `repo-pairs-import-from` names another head than the head now gives no step
  (`blocked`). Neither does a blocking finding at the head now that a newer
  review settled (`settled`, "The next step of the author"). With no such
  state, it is the step in the words of the hold comment. But the stop gives
  no step of `change` (`older`), `maybe` or `maybe-fix` of a hold whose marker
  names another head (`hold_head`). It gives no step of `change` of a hold at
  the head now that a newer review settled either (`settled_now`). For the
  head `-` of the marker, it gives the step of `unread` in place of `change`.
  `replied` gives no step: the answer is the answer to the question of the
  author after the reply.

  `older <head>` is true when `<head>` is a head, and not the head now. It
  reads the head now once. `hold_head` is the last word of the marker of the
  hold: the head that the hold gave its step for, or `-` for none.
  `settled_now <head>` is true when `<head>` is the head now and `settled` is
  true there. It also is true when its read of the comments fails, and then
  `now` is `unread`. It reads the comments once, for the kept state of an
  answer and for `hold_head`.

  After the step of the author, a `hold_head` that is no head takes the head
  of the line `review-screen-held` (`screened`). But on a pull request
  (`KIND` is `pr`), a `hold_head` of `-` stays `-` when `screened` is empty.
  When `hold_head` is then a head or `-`, the rewrite gets the line
  `review-hold-head` of it, after its first lines ("Code notes: hold",
  `hold-head`). The hold job writes that line only in a hold with no marker
  and no line `review-screen-held`. The rewrite gets the line only when the
  hold had one of those, so its first lines hold no line `review-hold-head`,
  and the rewrite never has two.

  A read of the head that fails in `older` gives `unread`. A read of the
  comments for `settled` that fails gives `unread` too. A read that fails for
  a hedge of `maybe` or `maybe-fix` keeps the hedge. For a hold comment with
  the line `review-screen-held`, a failed read of the head gives only an error
  line, and no write (`screened`).
- `READ`, `STARTED` and `RUN_ID`: when this run read the head (the read of
  the post job, else the read of the gather job), when its trust job started,
  and its id. By them, the state of this run gives way to a newer word of
  another run that shows a label ("The order of the words on a head").
- The soundness forms: a blocking finding (`fix`, `change`) on a pull request
  that "The soundness of a Rocq proof" takes gets the state `fix-soundness`
  or `change-soundness`. Its text adds that a person at Theorem reviews the
  soundness when the review gives no blocking finding.
- The state `import` of a writer's run: a run of a writer or of an unknown
  author that withdrew an approval writes the state `import` in place of a
  label comment of the state `approved`. It writes no other label comment. An
  approved head with no label comment shows `approved` too
  ([review.md](review.md), "Labels").
- A newer word: after a newer word of a run that shows a label, the job
  writes no label and no label comment, but for the state `screen` beside a
  mark. After a newer word of a run that shows no label, `approved` becomes
  `import` ("The order of the words on a head").
- The hold comment of the screen of this run: its line `review-read` is
  `READ`. When it is older than that newer word, it goes, but a hold comment of
  an answer stays. The label `review-held` goes with it when no other hold
  comment stands ("The label job").
- The step of the stop, "Say in the hold comment that the held work stops":
  the task `stop`, which the rescreen pass starts ([review.md](review.md),
  "The rescreen pass", and "Say in the hold comment that the held work
  stops").
- `newest`: the newest hold comment of the held work, by its last edit, and
  its lines before its title. `kept` is the state that the label comment
  keeps, and `shown` is the state that it shows. `blocked` is the head of its
  blocking finding.
- `WITHDREW`: `true` when the post job changed a check run of the head. A run
  of a writer or of an unknown author then writes the state `import` in place
  of the state `approved`, from the newest read of them
  ([review.md](review.md), "Labels").
- `BACK`: a state given back writes only while the label comment shows that
  automation works on the item. A state that the decision at one head gave
  writes only at that head ("The label job").
- `STATE`, `BACK`, `MAYBE`, `MARKER` and `CATCHUP` of the step "Set the label
  and the label comment": a post job that failed or was cancelled gives the
  outputs of the steps that it ran, so its hold decides `STATE`. `BACK` is
  `true` when that state is one given back: the run decided none of its own.
  `MAYBE` is the step that the hold or the stop gave stopped (`describe`):
  `true` (the review), `fix` or `reply`, which may have posted, or `unread`,
  `change` or `conflict`. `MARKER` is the marker line of the post job, or the
  line `review-runs` of the stop for the head of an approval. `CATCHUP` is the
  head of a catch-up, which the label comment records
  (`<!-- review-catchup <head> -->`, "Set the label and the label comment").
- `ran`, in the stop: the stop of the runs of one name of the rescreen pass.
  Its held work can have no hold comment, so its time can be `-`. For those
  runs, `name` is their name, `undone` the work that did not finish, and
  `told` the command for the people of Theorem. A held item has the label
  `review-held`, so the stop adds it. The head of an approval gets the line
  `review-runs` in the label comment, so that no approval of that head starts
  again.
- The screen's hold, in the stop: its text with no marker line and no line of
  a call of the App, and then the line of the head of the screen.
- The step of the held work, in the stop: the hold writes the step of
  `maybe`, `maybe-fix` or `maybe-reply` with "The run" or with "An earlier
  run". The stop also reads `maybe-fix` as an earlier version of `review.yml`
  wrote it ("If that fix asks the author for a change").
- `marked`: the marker line of the head that the decision of the state
  judged, as a `sed` pattern. It is empty for a state that no head decides.
- `judged`: the head of a blocking finding that the label comment records. At
  another head than the head now, that finding is of an older head, so its
  state does not come back.
- `made`: the record of a catch-up makes the label comment when the item has
  none, as `mark` does.
- The line `review-read` of the label comment: the read of the own word of
  this run on a pull request, which the label comment keeps (`label_word` of
  `rules.py`).

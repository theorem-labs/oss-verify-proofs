---
# The review workflow of theorem-labs/oss-verify-proofs. It reviews each head of an outside pull request, answers
# each comment of the author, and drafts each reply to an outside issue.
# Compile it with gh-aw v1.4.8: `gh aw compile --strict review` writes review.lock.yml and .github/aw/actions-lock.json.
name: review
# A dispatch's request_id, which `legion gh` sends once cybermonklabs/legion#9592 lands, and finds this run by after a
# lost answer, ends the title; a run with none keeps the title before it.
run-name: >-
  ${{ github.event_name == 'workflow_run' && format('Review of run {0}', github.event.workflow_run.event == 'workflow_run'
  && github.event.workflow_run.display_title || github.event.workflow_run.id)
  || github.event_name == 'workflow_dispatch' && format('Pull request {0}', inputs.number)
  || github.event_name == 'issues' && format('Issue {0}', github.event.issue.number)
  || format('Comment on item {0}', github.event.issue.number) }}${{ inputs.request_id && format(' · {0}', inputs.request_id) || '' }}
on:
  workflow_run:
    # Review start, review-start.yml, stands for such a run of a fork's pull request, for which GitHub starts nothing
    # here. gh-aw checks its daily limit of AI Credits before a run on workflow_run, and not before a dispatched one.
    workflows: [pr, public-ci, Review start]
    types: [completed]
    # In GitHub's branch filters `?` matches zero or one of the character before
    # it, so `a?**` matches every branch, as `**` does. The pattern stands in place
    # of the directive `# gh-aw: ignore[workflow-run-scope]`, which gh-aw v1.4.8
    # does not apply to a finding of the frontmatter
    # (pkg/workflow/lint/suppressions.go), so its strict compile refuses `['**']`.
    branches: ['a?**']
  issues:
    types: [opened]
  issue_comment:
    types: [created]
  workflow_dispatch:
    inputs:
      number:
        description: The number of the pull request or issue
        required: true
        type: string
      request_id:
        description: The id `legion gh` gives a dispatch, which this run's title carries; leave it empty
        type: string
        required: false
        default: ""
  roles: all
  permissions:
    pull-requests: read
    issues: read
  steps:
    - name: Resolve the item
      id: resolve
      env:
        GH_TOKEN: ${{ github.token }}
        RUN_EVENT: ${{ github.event.workflow_run.event }}
        RUN_CONCLUSION: ${{ github.event.workflow_run.conclusion }}
        RUN_TITLE: ${{ github.event.workflow_run.display_title }}
        RUN_HEAD_SHA: ${{ github.event.workflow_run.head_sha }}
        RUN_HEAD_REPOSITORY: ${{ github.event.workflow_run.head_repository.full_name }}
        RUN_HEAD_BRANCH: ${{ github.event.workflow_run.head_branch }}
        DISPATCH_NUMBER: ${{ inputs.number }}
        ISSUE_NUMBER: ${{ github.event.issue.number }}
        COMMENT_AUTHOR: ${{ github.event.comment.user.login }}
      run: |
        # The item of this run and the task on it, read from the GitHub API with the run's own token. The run acts
        # only on main, and only for an open item whose author is no GitHub App and has no write access to this
        # repository, whoever started the run, and that is no pull request from a branch release/* of this repository.
        # The values of the event come in through env alone. A read that fails ends the step, so the run fails and
        # posts nothing.
        set -euo pipefail
        stop() {
          echo "The run acts on nothing: $1."
          printf '%s\n' act=false task= kind= number= head= >> "$GITHUB_OUTPUT"
          exit 0
        }
        if [ "$GITHUB_REF" != refs/heads/main ]; then
          stop "it runs on $GITHUB_REF, not on refs/heads/main"
        fi
        repo=$GITHUB_REPOSITORY
        # The base branch, head commit, head branch and head repository of a pull request, as one line of tab-separated
        # values.
        refs='[.base.ref, .head.sha, .head.ref, .head.repo.full_name] | @tsv'
        pull=
        head=
        posted=false
        case $GITHUB_EVENT_NAME in
          workflow_run)
            # A run of review-start.yml, the one workflow of the trigger that itself runs on workflow_run, succeeds only
            # after a run that checked a fork's pull request. Its title, which main's copy of the file sets, is the id of
            # that run, whose values take the place of its own.
            if [ "$RUN_EVENT" = workflow_run ]; then
              if [ "$RUN_CONCLUSION" != success ]; then
                stop "review-start.yml ended $RUN_CONCLUSION, so the run that it names is not of a fork's pull request"
              fi
              if ! [[ $RUN_TITLE =~ ^[1-9][0-9]*$ ]]; then
                echo "::error::The title of the run of review-start.yml is not the id of a run."
                exit 1
              fi
              run=$(gh api "repos/$repo/actions/runs/$RUN_TITLE" \
                --jq '[.event, .head_sha, .head_branch, .head_repository.full_name] | @tsv')
              IFS=$'\t' read -r RUN_EVENT RUN_HEAD_SHA RUN_HEAD_BRANCH RUN_HEAD_REPOSITORY <<< "$run"
            fi
            if [ "$RUN_EVENT" != pull_request ]; then
              stop "the run is of the event $RUN_EVENT, not of pull_request"
            fi
            # The run of a fork's head lists no pull request, so the item is the one open pull request into main
            # whose head commit, head repository and head branch are those of the run.
            pulls=$(gh api --paginate "repos/$repo/pulls?state=open&per_page=100" --jq '.[]')
            found=$(jq -cs --arg sha "$RUN_HEAD_SHA" --arg repository "$RUN_HEAD_REPOSITORY" \
              --arg branch "$RUN_HEAD_BRANCH" 'map(select(.base.ref == "main" and .head.sha == $sha
                and .head.repo.full_name == $repository and .head.ref == $branch))' <<< "$pulls")
            count=$(jq length <<< "$found")
            if [ "$count" != 1 ]; then
              stop "$count open pull requests into main have the head of the run"
            fi
            item=$(jq -r '.[0] | [.number, .state, .user.login, .user.type, "pull"] | @tsv' <<< "$found")
            pull=$(jq -r ".[0] | $refs" <<< "$found")
            task=review
            ;;
          workflow_dispatch | issues | issue_comment)
            number=$ISSUE_NUMBER
            if [ "$GITHUB_EVENT_NAME" = workflow_dispatch ]; then
              number=$DISPATCH_NUMBER
            fi
            # The number goes into each endpoint, so it must be a whole number.
            if ! [[ $number =~ ^[1-9][0-9]*$ ]]; then
              echo "::error::The number of the item is not a positive whole number."
              exit 1
            fi
            item=$(gh api "repos/$repo/issues/$number" --jq \
              '[.number, .state, .user.login, .user.type, if has("pull_request") then "pull" else "issue" end] | @tsv')
            ;;
          *)
            stop "it runs on the event $GITHUB_EVENT_NAME"
            ;;
        esac
        IFS=$'\t' read -r number state author type kind <<< "$item"
        if [ "$state" != open ]; then
          stop "$kind $number is $state"
        fi
        if [ "$type" = Bot ]; then
          stop "the author of $kind $number, $author, is a GitHub App"
        fi
        if [ "$GITHUB_EVENT_NAME" = issue_comment ] && [ "$COMMENT_AUTHOR" != "$author" ]; then
          stop "the comment is not by $author, the author of $kind $number"
        fi
        # GitHub gives the permission write for the role maintain.
        permission=$(gh api "repos/$repo/collaborators/$author/permission" --jq .permission)
        case $permission in
          admin | maintain | write)
            stop "the author of $kind $number, $author, has the permission $permission"
            ;;
        esac
        if [ "$kind" = issue ] && [ "$GITHUB_EVENT_NAME" != issues ]; then
          # The first reply to an issue has posted once issue-reply.yml posted it: a comment of github-actions[bot]
          # that holds no marker of a review comment, or a successful run of issue-reply.yml titled `reply #<number>`,
          # which only a maintainer or the OSSV controller starts, whatever the reply holds; a run that `legion gh`
          # dispatched has ` · <request_id>` after that title, which the read takes off. The markers of a review
          # comment are the two that gh-aw puts on each comment of this workflow, and `<!-- review-label -->` and
          # `<!-- review-held -->`, which comments of the review workflow that this one replaces hold on older items, a
          # drafted issue among them.
          plain=$(gh api --paginate "repos/$repo/issues/$number/comments?per_page=100" --jq '.[]
            | select(.user.login == "github-actions[bot]")
            | select((.body // "")
              | (contains("<!-- gh-aw-agentic-workflow:") or contains("<!-- gh-aw-execution:")
                or contains("<!-- review-label -->") or contains("<!-- review-held -->")) | not)
            | .id')
          if [ -n "$plain" ]; then
            posted=true
          else
            runs="repos/$repo/actions/workflows/issue-reply.yml/runs?status=success&per_page=100"
            titles=$(gh api --paginate "$runs" --jq '.workflow_runs[].display_title | sub(" · [0-9a-f]{16}$"; "")')
            if grep -Fqx -- "reply #$number" <<< "$titles"; then
              posted=true
            fi
          fi
        fi
        case $GITHUB_EVENT_NAME in
          workflow_dispatch)
            if [ "$kind" != issue ]; then
              task=review
            elif [ "$posted" = true ]; then
              task=answer
            else
              task=draft
            fi
            ;;
          issues)
            task=draft
            ;;
          issue_comment)
            if [ "$kind" = issue ] && [ "$posted" != true ]; then
              stop "the first reply to issue $number has not posted"
            fi
            task=answer
            ;;
        esac
        # The head of a pull request: on workflow_run, that of the pull request with the head of the run; else the head
        # that the API gives now, from one read.
        if [ "$kind" = pull ]; then
          if [ -z "$pull" ]; then
            pull=$(gh api "repos/$repo/pulls/$number" --jq "$refs")
          fi
          IFS=$'\t' read -r base_ref head branch repository <<< "$pull"
          # An export pull request, which the publisher App opens from a branch release/* of this repository, gets no
          # review. The App opens none from a fork, so a pull request from a fork's branch of that name gets one.
          if [ "$repository" = "$repo" ] && [[ $branch == release/* ]]; then
            stop "pull request $number is an export pull request, from the branch $branch of $repo"
          fi
        fi
        printf '%s\n' act=true "task=$task" "kind=$kind" "number=$number" "head=$head" >> "$GITHUB_OUTPUT"
# The repository guard: every job runs only on theorem-labs/oss-verify-proofs, whose id
# is 1430054678. On any other repository that holds the same files, no job runs. gh-aw v1.4.8 puts
# this condition into the if of pre_activation and of activation. jobs.activation.if adds the condition that the run
# acts. Each other job needs activation, directly or through another job, and each job of jobs: holds the guard too.
if: github.repository_id == 1430054678
concurrency:
  # The reviews of forks' pull requests, which start on a successful run of review-start.yml, queue in one group: gh-aw's
  # daily limit adds up the completed runs alone, so the check before each of them holds all those before it.
  group: >-
    review-${{ github.event.workflow_run.event == 'workflow_run' && github.event.workflow_run.conclusion == 'success'
    && 'forks' || github.event.workflow_run.head_sha || github.event.issue.number || inputs.number }}
  cancel-in-progress: false
  queue: max
user-rate-limit:
  max-runs-per-window: 10
  window: 180
  events: [issues, issue_comment]
permissions:
  contents: read
  pull-requests: read
  issues: read
  actions: read
  checks: read
  id-token: write
# The runner of the agent job, pinned by its OS version. gh-aw's other jobs run on ubuntu-slim, but detection, whose
# runner safe-outputs.threat-detection.runs-on sets.
runs-on: ubuntu-24.04
engine:
  id: claude
  # The sign-in to Anthropic by federation: the federation rule admits only review.lock.yml on main of this
  # repository, and the organization, service account and workspace ids are those that the review of this repository
  # uses today.
  auth:
    type: github-oidc
    provider: anthropic
    federation-rule-id: fdrl_01C3tzN2HgVvsJxVGN67nfFU
    organization-id: 5fd73c3e-8a2c-4166-b80d-fb5ce0c1b4a6
    service-account-id: svac_01WdHTLcJPEfiPttcuLK1hGT
    workspace-id: wrkspc_01Qr1iUVcow4jdgQM7Amfks5
checkout:
  pull-request: false
tools:
  github:
    # The gateway starts the MCP server by ghcr.io/github/github-mcp-server:<version>, so the version carries the
    # digest, and a failed local tag of the image cannot make Docker pull the tag. With a digest in version, gh-aw
    # v1.4.8 drops GITHUB_FEATURES: fields_param from the server's env unless features names it.
    version: v2.3.0@sha256:f8ee4dedc7d5c8cb32854ab91cc92a31c55a8a5510708cf8742e9f9427588ca6
    features: fields_param
    min-integrity: none
    toolsets: [context, repos, issues, pull_requests, actions]
  bash: [cat, grep, ls, head, tail, wc, sort, uniq]
  cli-proxy: false
safe-outputs:
  github-token: ${{ secrets.GITHUB_TOKEN }}
  timeout-minutes: 15
  report-failure-as-issue: false
  report-issues: false
  # gh-aw's create_report_incomplete_issue handler opens an "[incomplete]" issue by default, and report-issues: false
  # does not switch it off. This switches it off; it adds no output.
  report-incomplete:
    create-issue: false
  threat-detection:
    runs-on: ubuntu-24.04
  # The review and its comments post on the head that the run resolved. With no commit-id, a run with no workflow_run
  # event posts them on the head at the time of the post, which can be a commit that the review did not read. Each
  # output goes to the item that the run resolved, whatever number the model names: the text of an item can ask it to
  # write on another one.
  needs: [withdraw]
  submit-pull-request-review:
    allowed-events: [COMMENT]
    target: ${{ needs.withdraw.outputs.number }}
    commit-id: ${{ needs.withdraw.outputs.head }}
  create-pull-request-review-comment:
    max: 100
    target: ${{ needs.withdraw.outputs.number }}
    commit-id: ${{ needs.withdraw.outputs.head }}
  add-comment:
    target: ${{ needs.withdraw.outputs.number }}
    max: 1
  add-labels:
    allowed: [waits-on-author, waits-on-theorem]
    create-if-missing: true
    target: ${{ needs.withdraw.outputs.number }}
  remove-labels:
    allowed: [waits-on-author, waits-on-theorem, review-held]
    target: ${{ needs.withdraw.outputs.number }}
  scripts:
    review-verdict:
      description: Give the verdict of the review of the pull request, once for each review.
      inputs:
        verdict:
          description: "The verdict: pass, blocking or person."
          required: true
          type: string
      script: |
        return { success: true };
    issue-draft:
      description: Give the draft of the reply to the new issue, once for each draft.
      inputs:
        text:
          description: The text of the draft.
          required: true
          type: string
      script: |
        return { success: true };
jobs:
  pre-activation:
    outputs:
      act: ${{ steps.resolve.outputs.act }}
      task: ${{ steps.resolve.outputs.task }}
      kind: ${{ steps.resolve.outputs.kind }}
      number: ${{ steps.resolve.outputs.number }}
      head: ${{ steps.resolve.outputs.head }}
  # The run acts only on the item that the resolve step found (jobs.pre-activation.outputs.act). gh-aw v1.4.8 joins
  # this condition to the if of activation with &&.
  activation:
    if: needs.pre_activation.outputs.act == 'true'
  # Each run for an outside item starts with this job, which needs no job that runs after activation and so has no
  # detection condition; the agent needs it. It reads only the number, the task and the head that the resolve step read
  # from the API, through env in its steps and by expression in its concurrency group, and no output of the agent. It
  # needs pre_activation for those values, because gh-aw v1.4.8 compiles no jobs.activation.outputs into the lock file,
  # so the activation job cannot pass them on. The prompt's reference to needs.withdraw.outputs.import_key is what makes
  # the compiled agent job need withdraw.
  # The newest review run of a head decides its approval. An automatic run and a run by hand of one head stand in two
  # groups of the workflow's own concurrency, and two pull requests can have one head, so withdraw and verdict share a
  # group of their own: keyed on the reviewed head for a review, and on the item's number for every other task, which
  # writes no check run. While either job runs, no other run's withdraw or verdict writes the marks and approvals of
  # that head. Its name differs from the workflow's own group, which this run holds while it runs, so the job does not
  # wait for its own run. queue: max keeps every job that waits in the group (up to 100), in the order they began to
  # wait, and none cancels another.
  withdraw:
    needs: [pre_activation, activation]
    if: github.repository_id == 1430054678
    runs-on: ubuntu-24.04
    environment: post
    timeout-minutes: 10
    concurrency:
      group: >-
        review-marks-${{ needs.pre_activation.outputs.task == 'review' && needs.pre_activation.outputs.head
        || needs.pre_activation.outputs.number }}
      cancel-in-progress: false
      queue: max
    # The item is an issue or a pull request. GitHub refuses a label write on a pull request without
    # pull-requests: write (HTTP 403), whatever the right on issues.
    permissions:
      checks: read
      issues: write
      pull-requests: write
    outputs:
      head: ${{ needs.pre_activation.outputs.head }}
      number: ${{ needs.pre_activation.outputs.number }}
      import_key: ${{ steps.key.outputs.present }}
      mark: ${{ steps.mark.outputs.id }}
    steps:
      # On every task, with the workflow's own token and no key: the item waits on Theorem until a run whose safe
      # outputs gh-aw accepts sets the final label, so a flagged run or a run that does not end leaves it there.
      - name: Set the label waits-on-theorem
        env:
          GH_TOKEN: ${{ github.token }}
          NUMBER: ${{ needs.pre_activation.outputs.number }}
        run: |
          set -euo pipefail
          # The number goes into each endpoint, so it must be a whole number.
          if ! [[ $NUMBER =~ ^[1-9][0-9]*$ ]]; then
            echo "::error::The resolve step gave no item number."
            exit 1
          fi
          jq -n '{labels: ["waits-on-theorem"]}' \
            | gh api --method POST "repos/$GITHUB_REPOSITORY/issues/$NUMBER/labels" --input - --silent
          # GitHub answers 404 for a label that the item does not carry, and another run or a person can take
          # waits-on-author off at any time. So a 404 is no error here; each other error fails the step.
          if ! err=$(gh api --method DELETE "repos/$GITHUB_REPOSITORY/issues/$NUMBER/labels/waits-on-author" \
              --silent 2>&1); then
            grep -Fq '(HTTP 404)' <<< "$err" || { echo "$err" >&2; exit 1; }
          fi
          echo "Item $NUMBER waits on Theorem."
      # Whether the environment post holds the key of the OSS Verify App: true or false, never the key.
      - name: Whether post holds the key
        id: key
        env:
          KEY_SET: ${{ secrets.OSS_VERIFY_APP_PRIVATE_KEY != '' }}
        run: |
          set -euo pipefail
          present=false
          if [ "$KEY_SET" = true ]; then
            present=true
          fi
          echo "present=$present" >> "$GITHUB_OUTPUT"
      - name: Sign in as the OSS Verify App
        id: app
        if: steps.key.outputs.present == 'true' && needs.pre_activation.outputs.task == 'review'
        uses: actions/create-github-app-token@v3.3.0
        with:
          client-id: Iv23liAWPMahJZYsw3un
          private-key: ${{ secrets.OSS_VERIFY_APP_PRIVATE_KEY }}
          repositories: oss-verify-proofs
          permission-checks: write
      # Each earlier approval of the head, a check run repo-pairs/import-approved of the OSS Verify App (app id
      # 5447700) with the conclusion success, goes to neutral, so that no approval of the head stands while this run
      # reviews it. A check run of another App stays as it is. A read or a write that fails fails the job, and the
      # agent does not start.
      - name: Withdraw the earlier approvals of the head
        id: takeback
        if: steps.key.outputs.present == 'true' && needs.pre_activation.outputs.task == 'review'
        env:
          GH_TOKEN: ${{ github.token }}
          APP_TOKEN: ${{ steps.app.outputs.token }}
          HEAD: ${{ needs.pre_activation.outputs.head }}
        run: |
          set -euo pipefail
          if ! [[ $HEAD =~ ^[0-9a-f]{40}$ ]]; then
            echo "::error::The resolve step gave no head commit."
            exit 1
          fi
          checks="repos/$GITHUB_REPOSITORY/commits/$HEAD/check-runs"
          ids=$(gh api --paginate "$checks?check_name=repo-pairs/import-approved&filter=all&per_page=100" --jq '
            .check_runs[] | select(.name == "repo-pairs/import-approved" and .app.id == 5447700
              and .conclusion == "success") | .id')
          for id in $ids; do
            jq -n --arg run "$GITHUB_RUN_ID" --arg head "$HEAD" '{conclusion: "neutral", output: {
                title: "A new review run of this head started",
                summary: "Review run \($run) of \($head) started, so this approval no longer stands."}}' \
              | GH_TOKEN=$APP_TOKEN gh api --method PATCH "repos/$GITHUB_REPOSITORY/check-runs/$id" --input - --silent
            echo "Set the check run $id to neutral."
          done
      # Only then the run's own mark: a new check run repo-pairs/import-approved of the App on the head, created
      # completed neutral, since GitHub moves no completed check run back to in progress. verdict sets it to success
      # when it approves and the mark is still the newest of the head. It comes after the take-back, so a job that
      # stops between the two leaves no approval beside a newer mark; and this job, run again, makes a new mark.
      - name: Mark this run on the head
        id: mark
        if: steps.key.outputs.present == 'true' && needs.pre_activation.outputs.task == 'review'
        env:
          GH_TOKEN: ${{ steps.app.outputs.token }}
          NUMBER: ${{ needs.pre_activation.outputs.number }}
          HEAD: ${{ needs.pre_activation.outputs.head }}
        run: |
          set -euo pipefail
          if ! [[ $NUMBER =~ ^[1-9][0-9]*$ && $HEAD =~ ^[0-9a-f]{40}$ ]]; then
            echo "::error::The resolve step gave no pull request number and head commit."
            exit 1
          fi
          id=$(jq -n --arg number "$NUMBER" --arg head "$HEAD" --arg run "$GITHUB_RUN_ID" '{
              name: "repo-pairs/import-approved", head_sha: $head, external_id: "\($number):\($head)",
              status: "completed", conclusion: "neutral", output: {title: "Review run \($run) of this head",
                summary: "The mark of review run \($run). It reads success only when that run approves the head."}}' \
            | gh api --method POST "repos/$GITHUB_REPOSITORY/check-runs" --input - --jq .id)
          if ! [[ $id =~ ^[1-9][0-9]*$ ]]; then
            echo "::error::GitHub gave no id of the new check run."
            exit 1
          fi
          echo "id=$id" >> "$GITHUB_OUTPUT"
          echo "Marked review run $GITHUB_RUN_ID of $HEAD with the check run $id."
      - name: Say that post holds no key
        if: steps.key.outputs.present != 'true'
        run: |
          echo "The environment post holds no key of the OSS Verify App, so this job withdrew no approval and made no" \
            "mark." >> "$GITHUB_STEP_SUMMARY"
  # The approval, the run's mark at success: only on a review run that detection accepted, only from the agent's output
  # as gh-aw validated it, only for a pull request into main whose author the API gives no write access, and only with
  # the task, the pull request number and the head that the resolve step read from the API, never with a number or a
  # head of the agent's item, which the model chooses. It needs pre_activation for those values, and withdraw so that it
  # starts after the withdrawal and for the run's mark. It shares withdraw's concurrency group (withdraw says why).
  verdict:
    needs: [pre_activation, activation, agent, detection, withdraw]
    if: github.repository_id == 1430054678
    runs-on: ubuntu-24.04
    environment: post
    timeout-minutes: 10
    concurrency:
      group: >-
        review-marks-${{ needs.pre_activation.outputs.task == 'review' && needs.pre_activation.outputs.head
        || needs.pre_activation.outputs.number }}
      cancel-in-progress: false
      queue: max
    permissions:
      checks: read
      pull-requests: read
    steps:
      # gh-aw's steps "Upload agent artifacts" and "Upload agent output fallback artifact" upload the output that gh-aw
      # validated, agent_output.json, with the agent's raw tool calls, safeoutputs.jsonl. No step reads the raw calls.
      # The decide step reads the output on a review run alone.
      - name: Download the agent's output
        if: needs.pre_activation.outputs.task == 'review'
        uses: actions/download-artifact@v8.0.2
        with:
          pattern: "{agent,agent-output-fallback}"
          merge-multiple: true
          path: ${{ runner.temp }}/agent-output
      - name: Decide whether the head is approved for the import
        id: decide
        env:
          GH_TOKEN: ${{ github.token }}
          NUMBER: ${{ needs.pre_activation.outputs.number }}
          HEAD: ${{ needs.pre_activation.outputs.head }}
          TASK: ${{ needs.pre_activation.outputs.task }}
        run: |
          set -euo pipefail
          # no <why>: the head is not approved for the import: say why, write record=false and end 0.
          no() {
            echo "No import check run: $1."
            echo "record=false" >> "$GITHUB_OUTPUT"
            exit 0
          }
          if [ "$TASK" != review ]; then
            no "the task is $TASK, not review"
          fi
          # The number and the head go into each endpoint and into the check run.
          if ! [[ $NUMBER =~ ^[1-9][0-9]*$ && $HEAD =~ ^[0-9a-f]{40}$ ]]; then
            echo "::error::The resolve step gave no pull request number and head commit."
            exit 1
          fi
          # The verdict, from the output that gh-aw validated alone: one review_verdict item, whose verdict is pass.
          verdicts=$(jq -c '[(.items // [])[] | select(.type == "review_verdict") | .verdict]' \
            "$RUNNER_TEMP/agent-output/agent_output.json")
          count=$(jq length <<< "$verdicts")
          if [ "$count" != 1 ]; then
            no "the agent's output holds $count review_verdict items, not one"
          fi
          # gh-aw keeps the first review_verdict item alone and gives each further one as an error of the output. So a
          # second verdict, which can take the first one back, is in the errors alone.
          refused=$(jq 'any((.errors // [])[]; tostring | contains("review_verdict"))' \
            "$RUNNER_TEMP/agent-output/agent_output.json")
          if [ "$refused" != false ]; then
            no "gh-aw refused a further review_verdict item"
          fi
          # The verdict's exact text is pass, blocking or person, or it is none of them: jq compares the whole value, so
          # a value with one more character, such as a line break that $(...) would take away, is none of them.
          verdict=$(jq -r '.[0] | if IN("pass", "blocking", "person") then . else "none" end' <<< "$verdicts")
          if [ "$verdict" != pass ]; then
            # The model chose the verdict, so the message names it only when it is blocking or person, and else holds
            # none of its text: the runner reads a workflow command such as ##[warning] anywhere in a line.
            case $verdict in
              blocking | person)
                no "the verdict is $verdict, not pass"
                ;;
              *)
                no "the verdict is none of pass, blocking and person"
                ;;
            esac
          fi
          # The pull request, its base, its author and its changed files, from the GitHub API and not from the model.
          pull=$(gh api "repos/$GITHUB_REPOSITORY/pulls/$NUMBER" \
            --jq '[.state, .head.sha, .base.sha, .base.ref, .changed_files, .user.login, .user.type] | @tsv')
          IFS=$'\t' read -r state sha base base_ref changed author type <<< "$pull"
          # The base goes into the endpoint that lists the files.
          if ! [[ $base =~ ^[0-9a-f]{40}$ ]]; then
            echo "::error::GitHub gave no base commit of pull request $NUMBER."
            exit 1
          fi
          if [ "$state" != open ]; then
            no "pull request $NUMBER is $state"
          fi
          # A pull request into main only, the rule by which the resolve step finds the pull request of a run: a run
          # by hand names any pull request, and the base of a pull request can change after the resolve step reads it.
          # Git takes no branch name with a colon or a [ in it, so this line of the log holds no workflow command.
          if [ "$base_ref" != main ]; then
            no "pull request $NUMBER goes into $base_ref, not main"
          fi
          if [ "$sha" != "$HEAD" ]; then
            no "the head of pull request $NUMBER is $sha now, not the reviewed head $HEAD"
          fi
          # An outside pull request only: its author, not the account that started the run, is no GitHub App and has
          # no write access to this repository. GitHub gives the permission write for the role maintain.
          if [ "$type" = Bot ]; then
            no "the author of pull request $NUMBER, $author, is a GitHub App"
          fi
          permission=$(gh api "repos/$GITHUB_REPOSITORY/collaborators/$author/permission" --jq .permission)
          case $permission in
            admin | maintain | write)
              no "the author of pull request $NUMBER, $author, has the permission $permission"
              ;;
          esac
          # The files of the reviewed head itself: the compare endpoint names the base and the head commits, so a push
          # while the job reads gives no other head's files. GitHub gives the files on the first page of the answer
          # alone, so the read takes no further page.
          files=$(gh api "repos/$GITHUB_REPOSITORY/compare/$base...$HEAD?per_page=1" \
            --jq '(.files // [])[] | [.filename, .previous_filename // empty] | @json')
          # A second read of the pull request finds a push that moved its head, a close, or a base other than main,
          # while the job read. The compare form, not this read, makes the files the reviewed head's.
          again=$(gh api "repos/$GITHUB_REPOSITORY/pulls/$NUMBER" \
            --jq '[.state, .head.sha, .base.ref, .changed_files] | @tsv')
          IFS=$'\t' read -r state_again sha_again base_ref_again changed_again <<< "$again"
          if [ "$state_again" != open ] || [ "$sha_again" != "$HEAD" ] || [ "$base_ref_again" != main ] ||
            [ "$changed_again" != "$changed" ]; then
            no "pull request $NUMBER changed while the job read its files"
          fi
          listed=$(jq -s length <<< "$files")
          # GitHub's compare answer lists 300 files at most, so a list of 300 files can be cut short.
          if [ "$listed" -ge 300 ]; then
            no "GitHub's compare lists $listed files, and it lists 300 at most, so the list can be cut short"
          fi
          # The list holds each changed file only when it is as long as changed_files.
          if [ "$listed" != "$changed" ]; then
            no "GitHub lists $listed of the $changed changed files"
          fi
          # Each changed file, and each file that a rename takes away, is a Markdown file: its name ends with .md.
          markdown=$(jq -s 'all(.[][]; endswith(".md"))' <<< "$files")
          if [ "$markdown" != true ]; then
            no "a changed file is not a Markdown file"
          fi
          # No changed file, and no file that a rename takes away, is under .github/: it holds the workflows, the code
          # owners and the review's own rules, which the review cannot judge, so a change there waits for a person.
          github=$(jq -s 'any(.[][]; startswith(".github/"))' <<< "$files")
          if [ "$github" != false ]; then
            no "a changed file is under .github/"
          fi
          echo "Pull request $NUMBER at $HEAD is approved for the import."
          echo "record=true" >> "$GITHUB_OUTPUT"
      # Whether the environment post holds the key of the OSS Verify App: true or false, never the key.
      - name: Whether post holds the key
        id: key
        env:
          KEY_SET: ${{ secrets.OSS_VERIFY_APP_PRIVATE_KEY != '' }}
        run: |
          set -euo pipefail
          present=false
          if [ "$KEY_SET" = true ]; then
            present=true
          fi
          echo "present=$present" >> "$GITHUB_OUTPUT"
      - name: Sign in as the OSS Verify App
        id: app
        if: steps.decide.outputs.record == 'true' && steps.key.outputs.present == 'true'
        uses: actions/create-github-app-token@v3.3.0
        with:
          client-id: Iv23liAWPMahJZYsw3un
          private-key: ${{ secrets.OSS_VERIFY_APP_PRIVATE_KEY }}
          repositories: oss-verify-proofs
          permission-checks: write
      # The approval is this run's mark at success, written only while that mark is the newest mark of the head: the
      # App's check run repo-pairs/import-approved on it with the highest id, since GitHub sets the id and the caller
      # sets started_at. Where a newer review run marked the head, that run decides, and this run's mark stays neutral.
      - name: Record the approval on this run's mark
        id: record
        if: steps.decide.outputs.record == 'true' && steps.key.outputs.present == 'true'
        env:
          GH_TOKEN: ${{ github.token }}
          APP_TOKEN: ${{ steps.app.outputs.token }}
          NUMBER: ${{ needs.pre_activation.outputs.number }}
          HEAD: ${{ needs.pre_activation.outputs.head }}
          MARK: ${{ needs.withdraw.outputs.mark }}
        run: |
          set -euo pipefail
          if ! [[ $MARK =~ ^[1-9][0-9]*$ ]]; then
            echo "::error::withdraw gave no mark of this run."
            exit 1
          fi
          checks="repos/$GITHUB_REPOSITORY/commits/$HEAD/check-runs"
          newest=$(gh api --paginate "$checks?check_name=repo-pairs/import-approved&filter=all&per_page=100" --jq '
            .check_runs[] | select(.name == "repo-pairs/import-approved" and .app.id == 5447700) | .id' \
            | sort -n | tail -n 1)
          if [ "$newest" != "$MARK" ]; then
            echo "No import check run: the newest mark of $HEAD is the check run ${newest:-(none)}, not this run's" \
              "mark $MARK."
            exit 0
          fi
          jq -n --arg number "$NUMBER" '{status: "completed", conclusion: "success", output: {
              title: "Approved for the import", summary: "The review passed pull request \($number) at this head."}}' \
            | GH_TOKEN=$APP_TOKEN gh api --method PATCH "repos/$GITHUB_REPOSITORY/check-runs/$MARK" --input - --silent
          echo "Recorded repo-pairs/import-approved for pull request $NUMBER on $HEAD, on this run's mark $MARK."
      - name: Say that post holds no key
        if: steps.key.outputs.present != 'true'
        run: |
          echo "The environment post holds no key of the OSS Verify App, so this job recorded no import check run." \
            >> "$GITHUB_STEP_SUMMARY"
  # The draft of the first reply to a new issue, as an artifact that the OSSV controller reads: only on a run that
  # detection accepted, only on the task draft, which the resolve step gives for an issue whose first reply has not
  # posted, for the issue's number that it gave, never a number of the agent's item, and only from the agent's output
  # as gh-aw validated it. It needs pre_activation for those values, and reads nothing of the API. It needs activation
  # too: gh-aw v1.4.8 makes activation wait for each job of jobs: that needs pre_activation and not activation. This
  # job needs detection, which runs after activation, so without activation in its needs gh-aw v1.4.8's strict compile
  # refuses this job as a cycle.
  draft:
    needs: [pre_activation, activation, detection]
    if: github.repository_id == 1430054678
    runs-on: ubuntu-24.04
    timeout-minutes: 10
    permissions: {}
    steps:
      # The same download as verdict's, on the task draft alone. No step reads the agent's raw tool calls,
      # safeoutputs.jsonl.
      - name: Download the agent's output
        if: needs.pre_activation.outputs.task == 'draft'
        uses: actions/download-artifact@v8.0.2
        with:
          pattern: "{agent,agent-output-fallback}"
          merge-multiple: true
          path: ${{ runner.temp }}/agent-output
      - name: Write the draft
        id: text
        env:
          TASK: ${{ needs.pre_activation.outputs.task }}
          KIND: ${{ needs.pre_activation.outputs.kind }}
          NUMBER: ${{ needs.pre_activation.outputs.number }}
        run: |
          set -euo pipefail
          # stop <why>: no draft: say why and end 0, with no output number.
          stop() {
            echo "No draft: $1."
            exit 0
          }
          # The task, the kind and the number of the item come from the resolve step, never from the model.
          if [ "$TASK" != draft ] || [ "$KIND" != issue ]; then
            stop "the task is $TASK and the kind of the item is $KIND, not draft and issue"
          fi
          # The number goes into the name of the artifact, so it must be a whole number.
          if ! [[ $NUMBER =~ ^[1-9][0-9]*$ ]]; then
            echo "::error::The resolve step gave no issue number."
            exit 1
          fi
          # The draft, from the output that gh-aw validated alone: one issue_draft item.
          drafts=$(jq -c '[(.items // [])[] | select(.type == "issue_draft") | .text]' \
            "$RUNNER_TEMP/agent-output/agent_output.json")
          count=$(jq length <<< "$drafts")
          if [ "$count" != 1 ]; then
            stop "the agent's output holds $count issue_draft items, not one"
          fi
          mkdir -p "$RUNNER_TEMP/issue-draft"
          {
            printf 'issue: %s\nrun: %s\n---\n' "$NUMBER" "$GITHUB_RUN_ID"
            jq -j '.[0] | if type == "string" then . else error("the draft is not text") end' <<< "$drafts"
          } > "$RUNNER_TEMP/issue-draft/issue-draft.txt"
          echo "number=$NUMBER" >> "$GITHUB_OUTPUT"
      - name: Upload the draft
        if: steps.text.outputs.number != ''
        uses: actions/upload-artifact@v7.0.2
        with:
          name: issue-draft-${{ steps.text.outputs.number }}
          path: ${{ runner.temp }}/issue-draft/issue-draft.txt
          if-no-files-found: error
---

# Review

This run has one task on one item:

- The task: `${{ needs.pre_activation.outputs.task }}` (`review`, `answer` or `draft`).
- The item: number `${{ needs.pre_activation.outputs.number }}`, a `${{ needs.pre_activation.outputs.kind }}` (`pull`
  for a pull request, `issue` for an issue).
- The head of the pull request: `${{ needs.pre_activation.outputs.head }}`. For an issue it is empty.
- The import key: `${{ needs.withdraw.outputs.import_key }}`. When this value is not `true`, the import key is absent.

Act only on that item, and on a pull request only on that head. Each tool call names that item number.

- For the task `review`, call `review_verdict` once for each review of the head, with the verdict `pass`, `blocking` or
  `person`, and not at all when the run gives no review.
- For the task `draft`, call `issue_draft` once, with the draft.
- For the task `answer`, call neither of them.

The rules of the review and of the answer are below, then the skills that they name, with their reference and example
files. Obey them.

{{#runtime-import .github/review/review.md}}

{{#runtime-import .github/review/review-answer.md}}

{{#runtime-import .github/review/skills/asd-ste100/SKILL.md}}

{{#runtime-import .github/review/skills/asd-ste100/references/writing-rules.md}}

{{#runtime-import .github/review/skills/asd-ste100/examples/before-after.md}}

{{#runtime-import .github/review/skills/ce-noslop/SKILL.md}}

{{#runtime-import .github/review/skills/ce-noslop/references/patterns.md}}

{{#runtime-import .github/review/skills/ce-noslop/references/terminology.md}}

{{#runtime-import .github/review/skills/write-to-maintainer/SKILL.md}}

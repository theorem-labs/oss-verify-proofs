---
name: write-to-maintainer
description: "Use before you write or edit any comment, reply, issue or pull request text that an outside maintainer reads, including the enrollment review comment."
---
Copied from theorem-labs/oss-verify at 0666dceb (.claude/skills/write-to-maintainer/).

# Write to a maintainer

If this skill disagrees with the code, a command's output or its `--help`, follow those and say which line of this skill is wrong.

1. Post one comment per decision. When the decision changes, edit that comment instead of posting a new one.
2. Put the decision in the first sentence.
3. List at most 5 blocking items. Give each one its file and line, and the change to make. Put any further blocking items in the collapsed block.
4. Do not restate what passed, or what the diff or the checks already show.
5. Write no thanks, no apology, no promise and no date.
6. Keep the visible text under 1,500 characters. Put everything else in one collapsed `<details>` block.
7. Keep a reply under 80 words.
8. Write only facts that you checked.

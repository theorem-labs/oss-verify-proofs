# The Unicode 16.0 fixture of test_screen.py

The screen of `.github/workflows/review.yml` holds an item that holds a character that hides text. Its two tables,
`FORMAT` and `IGNORABLE`, give these characters as Unicode 16.0.0 gives them. Two more tables, `EMOJI` and `JOINING`,
give the characters of two uses that pass: `U+FE0F` and a joiner beside an emoji, and a non-joiner or a joiner between
two letters or marks of a script that uses joiners. This fixture is the source of the four tables: the lines of four
files of the Unicode Character Database 16.0.0, cut from the files that unicode.org serves.

| file | cut from | its lines |
|---|---|---|
| `DerivedGeneralCategory-Cf.txt` | https://www.unicode.org/Public/16.0.0/ucd/extracted/DerivedGeneralCategory.txt | the general category `Cf` (format characters) |
| `DerivedCoreProperties-Default_Ignorable_Code_Point.txt` | https://www.unicode.org/Public/16.0.0/ucd/DerivedCoreProperties.txt | the property `Default_Ignorable_Code_Point` |
| `emoji-data-Emoji.txt` | https://www.unicode.org/Public/16.0.0/ucd/emoji/emoji-data.txt | the property `Emoji` |
| `UnicodeData-joiner-scripts.txt` | https://www.unicode.org/Public/16.0.0/ucd/UnicodeData.txt | the letters and marks (general category `L*` or `M*`) whose name starts with the name of a script that uses joiners |

Each of the first three cuts holds the first 5 lines of its file (the name of the file, its date, the copyright, the
trademark notice and the terms of use), then each line of the file that gives the category or the property, in the
order of the file. Each such line gives one code point, or the first and the last code point of a range, before its
first `;`.

`UnicodeData.txt` has no such first lines: each of its lines gives one code point, then its name and its general
category, each after a `;`. Its cut holds each line whose name starts with one of these words, then a space or the
`;`, and whose general category starts with `L` or `M`, in the order of the file: ARABIC, SYRIAC, NKO, THAANA,
MONGOLIAN, DEVANAGARI, BENGALI, GURMUKHI, GUJARATI, ORIYA, TAMIL, TELUGU, KANNADA, MALAYALAM, SINHALA, TIBETAN, MYANMAR
and KHMER. These are the scripts whose words use the zero-width non-joiner and joiner between their letters (Persian
among the languages of the Arabic script, and the Indic scripts).

On 2026-11-20, these commands, in an empty directory, downloaded the first two whole files and the licence, and made
the first two cuts:

```sh
curl -sS -O https://www.unicode.org/Public/16.0.0/ucd/extracted/DerivedGeneralCategory.txt
curl -sS -O https://www.unicode.org/Public/16.0.0/ucd/DerivedCoreProperties.txt
{ head -n 5 DerivedGeneralCategory.txt
  grep -E '^[0-9A-F]+(\.\.[0-9A-F]+)? +; Cf #' DerivedGeneralCategory.txt; } > DerivedGeneralCategory-Cf.txt
{ head -n 5 DerivedCoreProperties.txt
  grep -E '^[0-9A-F]+(\.\.[0-9A-F]+)? +; Default_Ignorable_Code_Point #' DerivedCoreProperties.txt; } \
  > DerivedCoreProperties-Default_Ignorable_Code_Point.txt
curl -sS -o LICENSE https://www.unicode.org/license.txt
```

On 2026-11-24, these commands, in an empty directory, downloaded the other two whole files, and made the other two
cuts:

```sh
curl -sS -O https://www.unicode.org/Public/16.0.0/ucd/emoji/emoji-data.txt
curl -sS -O https://www.unicode.org/Public/16.0.0/ucd/UnicodeData.txt
{ head -n 5 emoji-data.txt
  grep -E '^[0-9A-F]+(\.\.[0-9A-F]+)? +; Emoji +#' emoji-data.txt; } > emoji-data-Emoji.txt
grep -E '^[0-9A-F]+;(ARABIC|SYRIAC|NKO|THAANA|MONGOLIAN|DEVANAGARI|BENGALI|GURMUKHI|GUJARATI|ORIYA|TAMIL|TELUGU|KANNADA|MALAYALAM|SINHALA|TIBETAN|MYANMAR|KHMER)( [^;]*)?;[LM][a-z];' \
  UnicodeData.txt > UnicodeData-joiner-scripts.txt
```

The SHA-256 of each file:

| file | bytes | sha256 |
|---|---|---|
| `DerivedGeneralCategory.txt`, the whole file | 274423 | `7676ab755a41ef82108460238569e60ad65c191ddafe61b36c6765ec1353f293` |
| `DerivedCoreProperties.txt`, the whole file | 1115959 | `39d35161f2954497f69e08bdb9e701493f476a3d30222de20028feda36c1dabd` |
| `emoji-data.txt`, the whole file | 113024 | `f1365a5173eee18e1f98b240cdc492e84a25f1ce7e0c9d1094eb29c41a22696a` |
| `UnicodeData.txt`, the whole file | 2175362 | `ff58e5823bd095166564a006e47d111130813dcf8bf234ef79fa51a870edb48f` |
| `DerivedGeneralCategory-Cf.txt`, the cut | 1588 | `cbf71136d34acfd02a5f73ed4a68e09ed52b4144273aa2cc1c8a57f4483541bf` |
| `DerivedCoreProperties-Default_Ignorable_Code_Point.txt`, the cut | 2718 | `f95de4f2e33866c0ab8610a96c9bf9e337c1c690d87c60e540f6ae5f9fd64212` |
| `emoji-data-Emoji.txt`, the cut | 35598 | `f3a3bd289c63dd430f45ed67ae95e68da8668604d2e7985dbbcbf050c195aa23` |
| `UnicodeData-joiner-scripts.txt`, the cut | 172551 | `98853d1809e3af8200449d39b643eafee262665c3aa2e3699e5d66a5979bafe3` |
| `LICENSE`, the Unicode License v3 | 1995 | `e7a93b009565cfce55919a381437ac4db883e9da2126fa28b91d12732bc53d96` |

The terms of use of the four files (https://www.unicode.org/terms_of_use.html) give the Unicode License v3 for the
data files of Unicode, and `LICENSE` holds it. It lets a person copy and distribute the data files when the copyright
and permission notice of `LICENSE` goes with each copy.

`ScreenTest.test_the_screens_tables_are_the_lines_of_the_fixture` holds the tables `FORMAT` and `IGNORABLE` of the
screen equal to the lines of their two cuts. `ScreenTest.test_each_code_point_of_the_fixture_holds_the_item` gives
each code point of those two cuts to the screen's `hiding()` between two Latin letters, where none of the uses that
pass applies: each one holds the item.

`ScreenTest.test_the_screens_tables_of_the_uses_that_pass_are_the_code_points_of_the_fixture` holds the tables `EMOJI`
and `JOINING` equal to the code points of their two cuts: `EMOJI` without `#`, `*` and `0` to `9`, which are emoji
only in a keycap. A range of these two tables can hold the code points of more than one line of a cut, so that the
tables are short. `ScreenTest.test_each_code_point_of_the_tables_of_the_uses_that_pass_passes_there` gives each code
point of those two cuts to `hiding()` in the use that it lets pass: each one passes.

To move to a newer Unicode version, for example 17.0.0:

1. In the four `curl` commands of the data files above, put the new version in place of `16.0.0`. The URL of the
   licence has no version.
2. Run the commands in an empty directory. Check that the first 5 lines of each file but `UnicodeData.txt` are still
   the lines that this README names. If not, change `head -n 5`. Check that the scripts that use joiners are still
   the ones that this README names.
3. Put the four cuts, `LICENSE` and this README in a new directory `fixtures/unicode-<major>.<minor>/` (for example
   `fixtures/unicode-17.0/`), and remove `fixtures/unicode-16.0/`.
4. In this README, put the new version in place of 16.0 and 16.0.0, and the date of the download in place of
   2026-11-20 and 2026-11-24. In the SHA-256 table, put the bytes (`wc -c`) and the SHA-256 (`sha256sum`) of each new
   file.
5. In `tools/oft/tests/test_screen.py`, change `UNICODE` (the directory), the version that
   `test_the_screens_tables_are_the_lines_of_the_fixture` expects in `UNICODE_VERSION`, the counts of code points
   that `test_each_code_point_of_the_fixture_holds_the_item` (4206 for 16.0.0) and
   `test_the_screens_tables_of_the_uses_that_pass_are_the_code_points_of_the_fixture` (1431 and 2771 for 16.0.0)
   expect, the new code points of `JOINING` that the second one names, and the version in their comments and
   docstrings.
6. In the screen of `.github/workflows/review.yml`, change `UNICODE_VERSION` and the version in its comments. Change
   the two tables `FORMAT` and `IGNORABLE` to the lines of the new cuts, and the two tables `EMOJI` and `JOINING` to
   the code points of the new cuts.
7. Run test_screen.py. Its tests then hold the tables of the screen equal to the new cuts.

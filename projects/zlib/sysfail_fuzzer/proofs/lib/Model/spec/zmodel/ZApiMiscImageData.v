(* Machine-generated data computed from the task's compiled program image. *)
(* Modified by Theorem Labs, 2026-11: move the checked image table entries for ZApiMisc into a separate data module. *)
From Stdlib Require Import ZArith List String.
Import ListNotations.
Open Scope Z_scope.

Abbreviation zlibVersion_m_offset_0 := (("1.4")%string : string) (only parsing).
Abbreviation zmsg_table_offset_1 := (([ "need dictionary"; "stream end"; ""; "file error"; "stream error"; "data error";
    "insufficient memory"; "buffer error"; "incompatible version"; "";
    "incorrect header check"; "unknown compression method"; "invalid window size";
    "unknown header flags set"; "header crc mismatch"; "invalid block type"; "invalid stored block lengths";
    "too many length or distance symbols"; "invalid code lengths set"; "invalid bit length repeat";
    "invalid code -- missing end-of-block"; "invalid literal/lengths set"; "invalid distances set";
    "invalid literal/length code"; "invalid distance code"; "invalid distance too far back";
    "incorrect data check"; "incorrect length check" ])%string : list string) (only parsing).
Abbreviation x2n_table_m_table_2 := ([
   1073741824; 536870912; 134217728; 8388608; 32768; 3988292384; 2984685714; 2691310871;
   3982654894; 2295415911; 3619421802; 3963911953; 2390663536; 1680310286; 1296546528; 167662735;
   2206543119; 808857370; 2069535939; 838779241; 2683044394; 1821240772; 366380877; 1608415822;
   3134787127; 776888047; 1319870996; 2829349568; 1117427358; 344797226; 3289097936; 3303156796 ] : list Z) (only parsing).

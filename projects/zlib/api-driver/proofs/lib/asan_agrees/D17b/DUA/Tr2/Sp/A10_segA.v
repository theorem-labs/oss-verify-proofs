(*                           (row A_A10 OWNER,                     ;                   cut,        front terms): the FRONT
   D17b/DUA/Tr2/Sp/A10_segA.v =        's module name of arm 10's machine segments (         's A9_topPA and the A10_top*
   parts Require it by this name). It holds ONLY the two parts and aliases (     an alias, not a second constant):
     PART W1 = Sp/A10_segA1 (              ; entry target_run+0x15e8 .. the deflate call, ra target_run+0x3848);
     PART W2 = Sp/A10_segA2 (        ; ret_pc target_run+0x3848 .. A10_EXIT target_run+0x5660).
   One parsing-only notation per name a top writes QUALIFIED as `A10_segA.X` (grep of the tops' texts:             's
   A10_topCA / topDA / topHA, its        list, and        's A10_topTA / A10_topA; A10_topPA / A10_topZA Require
   A10_segA1 directly); each points at the text that DEFINES X. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Export A10_segA1 A10_segA2.

(* names defined in PART W1 (A10_segA1) *)
Abbreviation A10_EXIT := A10_segA1.A10_EXIT (only parsing).
Abbreviation A10_P508 := A10_segA1.A10_P508 (only parsing).
Abbreviation A10_P510 := A10_segA1.A10_P510 (only parsing).
Abbreviation A10_K3 := A10_segA1.A10_K3 (only parsing).
Abbreviation A10_RET_DEFL := A10_segA1.A10_RET_DEFL (only parsing).
Abbreviation A_FLUSHES10 := A10_segA1.A_FLUSHES10 (only parsing).
Abbreviation a10o_s5 := A10_segA1.a10o_s5 (only parsing).

(* names defined in PART W2 (A10_segA2) *)
Abbreviation A10_LOOP := A10_segA2.A10_LOOP (only parsing).
Abbreviation A10_T := A10_segA2.A10_T (only parsing).
Abbreviation A_FMT_def_push10 := A10_segA2.A_FMT_def_push10 (only parsing).
Abbreviation A_W_def_push10 := A10_segA2.A_W_def_push10 (only parsing).
Abbreviation A_FMT_counters10 := A10_segA2.A_FMT_counters10 (only parsing).
Abbreviation A10_SWTAB := A10_segA2.A10_SWTAB (only parsing).
Abbreviation push_res10 := A10_segA2.push_res10 (only parsing).
Abbreviation a10o_s6 := A10_segA2.a10o_s6 (only parsing).
Abbreviation hset_loop10o := A10_segA2.hset_loop10o (only parsing).
Abbreviation a10o_found := A10_segA2.a10o_found (only parsing).
Abbreviation a10o_s7 := A10_segA2.a10o_s7 (only parsing).
Abbreviation a10o_s8 := A10_segA2.a10o_s8 (only parsing).
Abbreviation a10o_s9 := A10_segA2.a10o_s9 (only parsing).
Abbreviation a10o_s10 := A10_segA2.a10o_s10 (only parsing).
Abbreviation a10o_s11 := A10_segA2.a10o_s11 (only parsing).
Abbreviation a10o_s12 := A10_segA2.a10o_s12 (only parsing).

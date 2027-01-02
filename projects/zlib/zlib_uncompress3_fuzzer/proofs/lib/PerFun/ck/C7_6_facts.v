(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: AFreeMid.v (release lines 20-23,
   25-33, 51-64, 68-76, 84-117, 120-151, 153-184, 196-552; addresses written as Symbols names), AFreeStoreR.v (release
   lines 20-25, 28-41, 43-49, 51-55, 57-61, 63-67, 69-98, 110-138, 141-189, 201-1028; addresses written as Symbols
   names), F_amalloc_preS.v (release lines 25-46, 48-218), ARepStoreG.v (release lines 19-22, 25-41, 44-53, 60-62,
   64-66, 68-70, 72-75, 77-82, 84-89, 91-97, 99-103, 106-134, 136-145, 147-153, 158-177, 186-628), ASecSlog.v (its Ltac,
   Require, Import, Unset and Open Scope lines only), F_afreeC_iface.v (its Require, Import, Unset and Open Scope lines
   only), ASF_read.v (release lines 31-85, 87-88, 90-94, 96-207, 209-262, 264-273, 275-357), F_irt.v (release lines
   19-25, 70-79, 82-86, 88-89, 91-101, 103-109, 111-117, 224-234, 334-340, 342-358; istrlen_spec, istrchr_spec and
   imemset_specZ proved from the walks of internal_strlen, internal_strchr and internal_memset in zshared/P1.v,
   find_byte_Some and find_byte_None from their copies there; the sections Strlen, Strchr and Memset, list_all_repeat,
   lor_land15_ne and imemset_post removed; addresses written as Symbols names), I_printf_lib.v (release lines 36-37,
   77-79, 101-107, 110-112, 115-119, 121-123, 129-136, 142-149, 151-157, 159-185, 188-194), F_memchr.v (its Require,
   Import, Unset and Open Scope lines only), I_strnlen.v (release lines 49-50, 53-54, 69-72, 106-127, 130-135, 308,
   311-318, 327, 363-368, 376-391, 394-399, 604-618; 5 names not in the release; addresses written as Symbols names),
   Strnlen_proof.v (release lines 15-16, 18-40), F_printf_core_conv.v (release lines 100, 106, 122, 139, 156-157,
   160-162, 312-404, with a new proof at 312-404: exact of the walk in zshared/P2pc5.v; also the new lemma
   printf_core_code_A; removed: Fok, Fok_trans, env_now, fmt_rng, lo_cells14, lo_join, lo_split, out_callq, rc_now,
   sink_call, sink_store, tinv; addresses written as Symbols names), F_printf_core_cvd.v (release lines 91, 146-147,
   308-354, with a new proof at 308-354: exact of the walk in zshared/P2pc1.v; removed: env_now, fl_shl52, fmt_rng,
   lo_cells, out_callq, rc_now, sink_call, sink_store, tinv; addresses written as Symbols names); in the 14 modules made
   from release files, these sentences that the release texts do not have: 51 Local redefinitions of lia, lia3, lia3_u,
   lia_tier0u, tlia and tlia_u that first run the hypothesis selection of ZArithSel (a Require of ZArithSel in 12 of the
   14 modules); 56 Local redefinitions that set the tactic hooks acc_facts, addr_diff, transport_after_call, zs_idioms,
   zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed with _default) in the Defaults_
   modules of ck/C7_1.v; 26 other Local redefinitions, of acc_facts, transport_chunks and
   zify_convert_to_euclidean_division_equations_flag, each with the body that a release file gives that tactic (12 of
   them with names in the body written with a longer module path in front, for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); Proof using lines on 95
   lemmas, 94 of them followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's context the section
   variables that its list does not name, but not one that the goal depends on, nor a section Let whose hypotheses all
   stay; in 12 sentences besides the Local redefinitions, names written with a longer module path in front (for example
   F_printf_core_common.ctx_all as C7_3.F_printf_core_common.ctx_all); in those modules, besides the Requires of
   ZArithSel, 132 Require, Import and Export sentences that the release texts do not have (59 Import sentences of
   modules of the merged ck/ files (for example Import C7_5.ASecFacts); 57 release sentences with some of their names
   only; 6 Requires of lib/Symbols.v; 1 Import by full module path (Import
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AsanS); 9 others (for example From
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require KitCore)), in place of 16 of
   theirs; in the 14 modules made from release files, against the release texts, leaving out changes only of white space
   or of these kinds (Require, Import and Export sentences; numbers written as Symbols names; names written with a
   longer module path; Proof using lines; pin_clear steps; Local redefinitions of tactics; and Section CANSEC, Context
   and End CANSEC lines): 17 new or changed proofs, in the modules F_irt, I_strnlen, F_printf_core_conv and
   F_printf_core_cvd; 9 new or changed lemma statements, in the modules F_irt, I_strnlen and F_printf_core_conv; 4 other
   new or changed sentences, in the modules F_memchr and I_strnlen; besides the cited lines, the modules with cited
   lines copy word for word these lines of the same release files (each release line counted once): 121 lines of Require
   and Import sentences; 214 lines of Section, Variable, Variables, Hypothesis, Context and End sentences; 3 lines of
   Let definitions; 13 lines of Set and Unset sentences; 15 lines of Open Scope sentences; 110 lines of Ltac definitions
   and Ltac redefinitions; and 3 lines of Notations; outside the cited lines, the modules with cited lines hold 17
   release lines whose only change is white space (line breaks or indentation), and 12 whose only change, apart from
   white space, is that numbers are written as Symbols names. *)
(* Modified by Theorem Labs, 2026-12: 30 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before; 11 of them are in the modules
   made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: its links to the shared walk of printf_core name the renamed files
   zshared/PrintfCoreKit.v, PrintfCoreWalk1.v and PrintfCoreWalk5.v, and give the walk this family's record
   (zshared/PrintfCoreAsanEnv.v); the instruction list comes from zshared/PrintfCoreCode.v. *)
(* Modified by Theorem Labs, 2026-12: loads ck/CellLia.v; the lemmas KG_ctx, KG_t, KG_res and KG_obj name, for each
   written range, the one hypothesis that keeps it apart, with the tactics kpre_store and kws of that file; the tactic
   kind of the section KindsG starts with kpre_store too, through the new tactic kpre, in place of its own first step;
   the disjointness goals of store_prim use lia_d1 of that file, which first gives lia at most one "or" hypothesis,
   after its d1_flat has split the "and" hypotheses; in mid_kit the proof that the call's writes miss the fake stack
   names the hypotheses for each range, with krange of ck/CellLia.v, in place of trying five fixed sets of hypotheses in
   turn; store_freeR splits the cases of the list block and of the global list only for the goals that name them, after
   the goal is split, with kfact_cases of ck/CellLia.v; the proof of printf_core_code_A gives the computed value to the
   kernel once, by a VM cast at Qed, instead of computing it twice. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   5 comments are new. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C7_6.v, SHA-256
   0f9efdca2a99f80437049dde9d664f7496a1fd0d3a5722fe1ece24ce81484eca; items without data of ck/C7_6.v; names of files
   that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C7_6_facts.v,
   SHA-256 4ce41ce87de457996d943c0ac2759acafed7996859e99b1c24e7f7c11ea56573; with the module paths of this target. *)
(* 2 modules: statements about the program's image that state no address, word or byte of it, from C7_6 (ARepStoreG,
   ASF_read). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From Ltac2 Require Ltac2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C7_Iface C7_5.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl
  AsanEmbed
  AsanCtrl_data.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg ABase
  AsanStatementsAndWalkKit AsanRuntimeState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  RunConst
  StoreFast ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  C8_13_generalAnd2More BothRuntimeState_general C7_4_general2 C7_6_general C8_Iface_general KitCore_general.

Module ARepStoreG.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu StepFAndExecF.ExecF AsanCtrl_data.AsanCtrl AsanCtrl AsanEmbed AsanW.AImg AsanW.ABase
  BothRuntimeState_general2And3More.ABase_general.ABase AsanStatementsAndWalkKit.AMalloc_iface ATypes
    KitCore_general.ABase
  AsanRuntimeState.ADepot_iface C8_13_generalAnd2More.AsanRuntimeState_general.ARep
    BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep AsanRuntimeState.ARep
  AsanRuntimeState.ALayout C7_Iface.AHeapP C7_5.F_amalloc_arep C7_5.F_amalloc_tailg RunConst.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Section CANSEC1.
Context {rc : runConstT}.
Definition store_prim_stmt (DI : ADepotIface) (AQ ASEC : alayout -> astate -> aconc -> amem -> Prop) (AFK : alayout -> list ablock -> amem -> Prop)
    (CI : list (Z * Z)) : Prop :=
  forall (L : alayout) (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
         (m : amem) (st : astate) (LB : list ablock) (X : aconc) (n lo c cnt k b1 : Z) (maxc csz : word) (uj : list byte),
  let S := size_of_class c in let AB := C8_13_generalAnd2More.AsanRuntimeState_general.ARep.aslot_addr L c k in let UB
    := AB + rz_size n in
    let PG := shad UB + shlen (n - n mod 8) in
  alayout_ok L -> arng L RNG st -> AREP (AH DI AQ ASEC AFK) L st X m -> ablocks L st X LB -> AFK L LB m ->
  1 <= n -> is_primary n = true -> class_id (needed_size n) = c -> c_count (get_cls st c) = cnt -> 0 < cnt ->
  nth_error (xc_cache (x_cls X c)) (Z.to_nat (cnt - 1)) = Some k -> busy_of X c k = None -> 0 <= k < ndist st c ->
  maxc = Z_to_bv 64 (max_count st c) -> csz = Z_to_bv 64 S -> 0 <= b1 < 256 ->
  ATOP <= lo -> lo <= bv_unsigned sp - AMALLOC_STACK ->
  (16 < rz_size n -> junk_at m (AB + 16) (rz_size n - 32)) ->
  junk_at m (UB + n) (S - rz_size n - n) ->
  fill_at m (shad AB + 1) (shlen (rz_size n) - 1) 0xfa ->
  fill_at m (PG + (if n mod 8 =? 0 then 0 else 1)) (shlen S - shlen (rz_size n) - shlen (n - n mod 8) - (if n mod 8 =? 0 then 0 else 1)) 0xfa ->
  junk_at m (al_t L + 2768) 16 -> junk_at m (al_t L + 2792) 8 ->
  forall ms',
    malloc_post_gen DI L ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc n (al_t L) c cnt AB UB PG (if n mod 8 =? 0 then 0 else 1) lo b1 maxc csz uj m ms' ->
    amalloc_post CI (AHEAP_P (AH DI AQ ASEC AFK)) L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB n lo m
      (set_next (N.succ (a_next st)) (set_live (<[ a_next st := CPrim c n ]> (a_live st))
         (put_cls c (cls_set_count (cnt - 1) (get_cls st c)) st)), Some (a_next st)) RNG ms'.
End CANSEC1.
End ARepStoreG.

Module ASF_read.
Set Warnings "-require-in-module".
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu asan_agrees_alloc_forced_only.Lib.LiaTuning AsanCtrl AsanW.AImg AsanW.ABase
  KitCore_general.ABase C8_13_generalAnd2More.AsanRuntimeState_general.ARep
    BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep AsanRuntimeState.ARep
  BothRuntimeState_general.ARepQ C8_Iface_general.ARepQ C7_Iface.ARepQ ATypes C7_4_general2.AFreeRead RunConst
  STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section VariantS.
Context {rc : runConstT}.
Variables (H : aholes) (L : alayout) (st : astate) (X : aconc) (Q : qconc) (m : amem).
Local Abbreviation max_count_24S := (C7_6_general.ASF_read.max_count_24S st).
Hypothesis AR : AREP H L st X m.
Hypothesis AQ : AQUAR_at L st X Q m.
Lemma WFS' : C8_13_generalAnd2More.AsanRuntimeState_general.ARep.awf L st X. Proof using rc H L st X m AR.
  ltac2:(PinC.pin_clear [@rc; @H; @L;
  @st; @X; @m; @AR]). exact
  (proj1 AR). Qed.
Lemma CPS' : qcoupled L st X Q. Proof using L st X Q m AQ. ltac2:(PinC.pin_clear [@L; @st; @X; @Q; @m; @AQ]). exact
  (proj1 (proj2 (proj2 (proj2 (proj2 AQ))))). Qed.
Lemma cnt24_le16S : c_count (get_cls st K_BATCH_CLASS) <= 16.
Proof using rc H L st X m AR. ltac2:(PinC.pin_clear [@rc; @H; @L; @st; @X; @m; @AR]).
  pose proof max_count_24S as MC. pose proof WFS' as WF0. destruct WF0 as (_ & _ & _ & _ & _ & PERC & _).
  destruct (PERC K_BATCH_CLASS K24) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CNTB & _). lia.
Qed.
End VariantS.
End ASF_read.

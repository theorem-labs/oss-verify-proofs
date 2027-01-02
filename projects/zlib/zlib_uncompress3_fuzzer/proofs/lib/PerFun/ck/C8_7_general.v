(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: ADepot_init.v (release lines
   18-40, 42-57, 59-81, 88-94, 96-100, 102-111, 113-117, 119-120, 122-133, 135-220; addresses written as Symbols names),
   ASecSlog.v (its Ltac, Require, Import, Unset and Open Scope lines only), F_afreeC_iface.v (its Require, Import, Unset
   and Open Scope lines only), ASF_read.v (release lines 31-85, 87-88, 90-94, 96-207, 209-262, 264-273, 275-357),
   F_irt.v (release lines 19-25, 70-79, 82-86, 88-89, 91-101, 103-109, 111-117, 224-234, 334-340, 342-358; istrlen_spec,
   istrchr_spec and imemset_specZ proved from the walks of internal_strlen, internal_strchr and internal_memset in
   zshared/P1.v, find_byte_Some and find_byte_None from their copies there; the sections Strlen, Strchr and Memset,
   list_all_repeat, lor_land15_ne and imemset_post removed; addresses written as Symbols names), I_printf_lib.v (release
   lines 36-37, 39-40, 42-46, 48-63, 77-79, 101-107, 110-112, 115-119, 121-123, 129-136, 142-149, 151-157, 159-185,
   188-194), F_memchr.v (its Require, Import, Unset and Open Scope lines only), I_strnlen.v (release lines 49-50, 53-54,
   69-72, 106-127, 308, 311-318, 327, 363-368, 376-391, 604-618; 5 names not in the release; addresses written as
   Symbols names), Strnlen_proof.v (release lines 15-16, 18-40), F_printf_core_conv.v (release lines 100, 106, 122, 139,
   156-157, 160-162, 312-404, with a new proof at 312-404: exact of the walk in zshared/P2pc5.v; also the new lemma
   printf_core_code_AU; removed: Fok, Fok_trans, env_now, fmt_rng, lo_cells14, lo_join, lo_split, out_callq, rc_now,
   sink_call, sink_store, tinv; addresses written as Symbols names), F_printf_core_cvd.v (release lines 91, 146-147,
   308-354, with a new proof at 308-354: exact of the walk in zshared/P2pc1.v; removed: env_now, fl_shl52, fmt_rng,
   lo_cells, out_callq, rc_now, sink_call, sink_store, tinv; addresses written as Symbols names), F_printf_core_cvfp.v
   (release lines 91, 118, 153, 298-344, with a new proof at 298-344: exact of the walk in zshared/P2pc1.v; removed:
   Fok, Fok_trans, env_now, fmt_rng, fp_postq, lo_cells, out_callq, rc_now, sink_call, sink_store, tinv; addresses
   written as Symbols names), F_printf_core_cvs.v (release lines 91, 114, 132, 152, 307-384, with a new proof at
   307-384: exact of the walk in zshared/P2pc1.v; removed: body_loc, env_now, fmt_rng, lo_cells, out_callq, rc_now,
   sink_call, sink_store, tinv; addresses written as Symbols names), F_printf_core_cvu.v (release lines 91, 146, 148,
   299-310, with a new proof at 299-310: exact of the walk in zshared/P2pc1.v; removed: env_now, fmt_rng, lo_cells,
   out_callq, rc_now, sink_call, sink_store, tinv; addresses written as Symbols names), F_printf_core_cvx.v (release
   lines 91, 142, 150-151, 300-359, with a new proof at 300-359: exact of the walk in zshared/P2pc1.v; removed: POST,
   env_now, fmt_rng, lo_cells, out_callq, rc_now, sink_call, sink_store, tinv; addresses written as Symbols names),
   F_printf_core_dir.v (release lines 91, 121, 123, 125-127, 302-407, with a new proof at 302-407: exact of the walk in
   zshared/P2pc2.v; removed: SPv, env_now, fmt_rng, lo_cells, out_callq, rc_now, sfx, sink_call, sink_store, tinv;
   addresses written as Symbols names), F_printf_core_dloop.v (release lines 91, 144, 298-359, with a new proof at
   298-359: exact of the walk in zshared/P2pc4.v; removed: dloop_post, env_now, fmt_rng, out_callq, rc_now, sink_call,
   sink_store, tinv; addresses written as Symbols names), F_printf_core_end.v (release lines 91, 119, 128, 299-306, with
   a new proof at 299-306: exact of the walk in zshared/P2pc1.v; removed: env_now, fmt_rng, out_callq, rc_now,
   sink_call, sink_store, tinv; addresses written as Symbols names); in the 18 modules made from release files, these
   sentences that the release texts do not have: 77 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and
   tlia_u that first run the hypothesis selection of ZArithSel (a Require of ZArithSel in 17 of the 18 modules); 49
   Local redefinitions that set the tactic hooks acc_facts, addr_diff, transport_after_call, zs_idioms, zs_idioms_in,
   zs_wrap and zs_wrap_in back to their release bodies, copied (renamed with _default) in the Defaults_ modules of
   ck/C8_1.v; 33 other Local redefinitions, of acc_facts, transport_chunks and
   zify_convert_to_euclidean_division_equations_flag, each with the body that a release file gives that tactic (16 of
   them with names in the body written with a longer module path in front, for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); 2 release sentences in
   which asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only (all of them Local redefinitions);
   Proof using lines on 74 lemmas, 73 of them followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's
   context the section variables that its list does not name, but not one that the goal depends on, nor a section Let
   whose hypotheses all stay; in 37 sentences besides the Local redefinitions, names written with a longer module path
   in front (for example F_printf_core_common.ctx_all as C8_3.F_printf_core_common.ctx_all); in those modules, besides
   the Requires of ZArithSel, 356 Require, Import and Export sentences that the release texts do not have (84 Import
   sentences of modules of the merged ck/ files (for example Import C8_1.ABase); 81 release sentences with some of their
   names only; 151 release sentences (whole, or with only some of their names) in which
   asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only; 15 release sentences (whole, or with
   only some of their names) in which asan_ubsan_agrees_alloc_forced_only.BothW is written
   asan_agrees_alloc_forced_only.AsanW; 12 Requires of lib/Symbols.v; 1 Import by full module path (Import
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AsanS); 12 others (for example From
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt)), in place of 187 of theirs; in the 18 modules made
   from release files, against the release texts, leaving out changes only of white space or of these kinds (Require,
   Import and Export sentences; numbers written as Symbols names; names written with a longer module path; module paths
   of asan_ubsan_agrees_alloc_forced_only written as paths of asan_agrees_alloc_forced_only; Proof using lines;
   pin_clear steps; Local redefinitions of tactics; and Section CANSEC, Context and End CANSEC lines): 24 new or changed
   proofs, in the modules F_irt, I_strnlen, F_printf_core_conv, F_printf_core_cvd, F_printf_core_cvfp,
   F_printf_core_cvs, F_printf_core_cvu, F_printf_core_cvx, F_printf_core_dir, F_printf_core_dloop and
   F_printf_core_end; 9 new or changed lemma statements, in the modules F_irt, I_strnlen and F_printf_core_conv; 4 other
   new or changed sentences, in the modules F_memchr and I_strnlen; besides the cited lines, the modules with cited
   lines copy word for word these lines of the same release files (each release line counted once): 87 lines of Require
   and Import sentences; 500 lines of Section, Variables, Hypothesis, Context and End sentences; 24 lines of Set and
   Unset sentences; 33 lines of Open Scope sentences; 98 lines of Ltac definitions and Ltac redefinitions; and 3 lines
   of Notations; outside the cited lines, the modules with cited lines hold 22 release lines whose only change is white
   space (line breaks or indentation), 27 whose only change, apart from white space, is that numbers are written as
   Symbols names, and 143 whose only change, apart from white space, is that module paths of
   asan_ubsan_agrees_alloc_forced_only are written as paths of asan_agrees_alloc_forced_only (141 lines of Require
   sentences and 2 lines of Ltac redefinitions). *)
(* Modified by Theorem Labs, 2026-12: 35 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before; 15 of them are in the modules
   made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: its links to the shared walk of printf_core name the renamed files
   zshared/PrintfCoreKit.v, PrintfCoreWalk1.v, PrintfCoreWalk2.v, PrintfCoreWalk4.v and PrintfCoreWalk5.v, and give the
   walk this family's record (zshared/PrintfCoreAsanEnv.v); the instruction list comes from zshared/PrintfCoreCode.v. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_7.v, SHA-256
   b85e969a2184c175ef2c02873bc3143116f90f882ce413de2624b9f10bcc87fe; items without data of ck/C8_7.v; names of files
   that are joined now. *)
(* Modified by Theorem Labs, 2026-12: items that other files hold now left out; loads and names of other files brought
   up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C8_7_general.v,
   SHA-256 ca60ff9049b330db07e4a05dbf5e221d9cea7114068482302c73b2bd6dba6058; with the module paths of this target. *)
(* 5 modules: definitions, lemmas and tactics that hold no data of the program, from C8_7 (ASF_read, I_printf_lib,
   I_strnlen, I_strnlen_2, Strnlen_proof). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith Lists.List Bool.Bool micromega.Lia NArith.NArith.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require ADepotKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require WalkAndLiaTier0U
  LiaTuning MachineStepsAndNumberGoals StoreFast ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general C78_general2
  C7_4_general2 C8_1_general C8_Iface_general Strnlen_iface_general.

Module ASF_read.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu BothRuntimeState_general.ARepQ C8_Iface_general.ARepQ C8_1_general.ARepQP
  C7_4_general2.AFreeRead.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel ATypes.
Section VariantS.
Variables (L : alayout).
Lemma qfirst_casesS : forall qs, qfirst L qs = 0 \/ exists q, In q qs /\ qfirst L qs = abatch_addr L (qb_slot q).
Proof using L. ltac2:(PinC.pin_clear [@L]). intros [|q qs]; [left; reflexivity| right; exists q; split; [left;
  reflexivity| reflexivity]]. Qed.
Lemma qlast_casesS : forall qs, qlast L qs = 0 \/ exists q, In q qs /\ qlast L qs = abatch_addr L (qb_slot q).
Proof using L. ltac2:(PinC.pin_clear [@L]).
  intros qs. destruct qs as [|q0 qs0] eqn:E; [left; reflexivity| right]. rewrite <- E.
  assert (NE : qs <> []) by (subst; discriminate).
  exists (List.last qs dummy_qb). pose proof (app_removelast_last dummy_qb NE) as D. split.
  - rewrite D at 2. apply in_or_app. right. left. reflexivity.
  - rewrite D at 1. apply qlast_app1.
Qed.
End VariantS.
End ASF_read.

Module I_printf_lib.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu MachineStepsAndNumberGoals.Step.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac recell H k len mid' :=
  lazymatch type of H with rw_cells ?segs ?m ?A ?cs =>
    let pre := eval cbn [firstn] in (firstn k cs) in
    let mid := eval cbn [firstn skipn] in (firstn len (skipn k cs)) in
    let post := eval cbn [skipn Nat.add] in (skipn (k + len) cs) in
    change (rw_cells segs m A cs) with (rw_cells segs m A (pre ++ mid ++ post)) in H;
    apply (ADepotKit.rw_cells_recell_mid segs m A pre mid post mid') in H;
    [ cbn [app] in H | cbv; repeat split; reflexivity | vm_compute; reflexivity ]
  end.
End I_printf_lib.

Module I_strnlen.
Set Warnings "-require-in-module".
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu StrFun Shadow asan_agrees_alloc_forced_only.Lib.LiaTuning
  asan_agrees_alloc_forced_only.Lib.StoreFast STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
Import C78_general2.IsnPShared.
Section MEMCHR.
Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (buf :
  list byte) (RLO RHI : Z).
Local Notation S := (bv_unsigned a0).
Local Notation cc := (bv_unsigned a1 mod 256)%Z.
Local Notation n := (bv_unsigned a2).
Local Notation N := (hitlen cc n buf).
Hypothesis R1 : (RLO <= S /\ S + N <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO /\ RHI <= KEND)%Z.
Lemma hitlen_range : (0 <= N <= n)%Z.
  Proof using a0 a1 a2 buf RLO RHI R1. ltac2:(PinC.pin_clear [@a0; @a1; @a2; @buf; @RLO; @RHI; @R1; @m; @F; @lo; @LO;
    @KLO; @MI; @ST; @SEPB; @GOT; @SHB; @INI; @LAY; @UNP; @WR1; @RMC; @BUF; @OK; @RNG; @sp; @RSTK; @RSL; @ISL]).
    unfold hitlen. pose proof (bv_unsigned_in_range 64 a2) as R. unfold bv_modulus in R.
    destruct (find_byte cc (firstn (Z.to_nat n) buf)) as [j|] eqn:E; [|lia].
    apply find_byte_Some in E. destruct E as [E _]. rewrite firstn_length in E. lia.
  Qed.
End MEMCHR.
End I_strnlen.

Module I_strnlen_2.
Set Warnings "-require-in-module".
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu StrFun Shadow asan_agrees_alloc_forced_only.Lib.LiaTuning
  asan_agrees_alloc_forced_only.Lib.StoreFast STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
Import C78_general2.IsnPShared.
Section STRNLEN.
Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (buf :
  list byte) (RLO RHI : Z).
Local Notation S := (bv_unsigned a0).
Local Notation n := (bv_unsigned a1).
Local Notation N := (hitlen 0 n buf).
Hypothesis R1 : (RLO <= S /\ S + N <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO /\ RHI <= KEND)%Z.
Lemma hitlen_range2 : (0 <= N <= n)%Z.
  Proof using a0 a1 buf RLO RHI R1. ltac2:(PinC.pin_clear [@a0; @a1; @buf; @RLO; @RHI; @R1; @m; @F; @lo; @LO; @KLO; @MI;
    @ST; @SEPB; @GOT; @SHB; @INI; @LAY; @UNP; @WR1; @RMC; @BUF; @OK; @RNG; @sp; @RSTK; @RSL; @ISL]).
    unfold hitlen. pose proof (bv_unsigned_in_range 64 a1) as R. unfold bv_modulus in R.
    destruct (find_byte 0 (firstn (Z.to_nat n) buf)) as [j|] eqn:E; [|lia].
    apply find_byte_Some in E. destruct E as [E _]. rewrite firstn_length in E. lia.
  Qed.
End STRNLEN.
End I_strnlen_2.

Module Strnlen_proof.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run Strnlen_iface_general.Strnlen_iface C78_general2.IsnPShared.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Lemma hitlen0_strnlen_rl : forall n buf, hitlen 0 n buf = strnlen_rl n buf.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
End Strnlen_proof.

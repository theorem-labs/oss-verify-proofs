(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            a14 (              (a): mine with the IJ set): ISR_ENDA in RtIendAXJK's 1.4 form, word for word (window pointer at state + 88, 1.3.1: + 72); source md5                                  *)
(** * ZL2W.RtRunEndKA —                   (          s5a: RUNENDK, the harness K instance at RTBA with the AX tops;
      g-residue        s3: isr / isown as Variables with their keep laws as hypotheses, run_end's cost the sum of its
      callees').  NEW.
    [rta_run_end_KA]: RtM2MemDefsJK.rta_run_end_specJK (RtM2MemJK's RUNENDK) at the AX instance over RT := RTBA:
      e := RtMSpecA.reffA, z := rzc_specA cu u2win, env := envAX at (slot5_B, rt_cstatic, flag5_B, allowBA),
      frameAX / clientAX / ffrAX / ffheldAX (flag5_B), glk := RtEnvAXLawsJK2.glk2, hstk := RtStkA.hstkA,
      rcore := rcore_cA at dsr := RtM0DRepA.dsrA (RtDendAXJK's rep) and an abstract inflate rep isr,
      cost := [cost_reAX] (deflateEnd's + inflateEnd's + the two frees', so CTIE is Z.le_refl), each free at
      [cost_frAX] = 0 (the least RtFreeKAX's COSTF allows; = 16 in all, ZA_END_COST).
    It is g-residue's RtM2RunEndJK.rta_run_end_cJK (        ) with its Section discharged:
    - the laws: ZL2W/RtLawsRtbaX (RtLawsRtba's proofs, word for word, at an abstract rt_cstatic), JMEVT_X there,
      and MON := RtLawsRtba.MON_RTBA;
    - the callees: FREEK :=             's RtFreeKAX.rta_free_AXJK (      ), DENDK := RtDendAXJK.rta_dend_AXJK,
      IENDK := RtIendAXJK.rta_iend_AXJK, each with RtcGlueA's RTBA runtime facts (AXF / KS / KC / K5 / KSH /
      ART_fr_det) and RtbaSlotsA.AF_RTBA;
    - the stacks: RtStkA's tables (HRE_A, ZSTK_dendA, ZSTK_iendA, and cstkA RCFree = RT_STACK).
    rt_cstatic is a Variable with KCS (rt_cstatic a -> client_static a), so the text serves FUZZJ at
    W5D/CstaticNeA.client_static_ne (KFIX, KCS := KCS_ne) and at client_static (KCS := fun a h => h).
    NAMED hypotheses, each until its owner's text lands (none is assumed in a shipped closure):
    - FREEC / FREECH: the runtime's free core, plain and chain forms.  Both are CLOSED at the A5InstA instance
      (step nstep_ok, nexit, silent mem_node, MR JInstS.MRS): W5D/FreeJClosed.freec_RTBA_closed and             's
      W5D/FreeJch.freec_RTBA_closed_ch (      ); MR_mat there is JInstS.MRS_mat (the       applies all three);
    - DSR_K at dsrA:             's open point (a) (          s4a);
    - isr / isown, ISR_ENDA (RtIendAXJK's form, word for word; r2:        's RtIendAXJK r2         , with the K pre's
      zpub as a premise), ISR_K: g-residue's text 2 (the AX inflate rep; at isr := RtIRepAX.isrA they are
      RtIEndRepAX.isrA_end and RtIRepAX.isrA_keep). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState
  ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_flag.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2FsA AsanOnly.ZL2W.RtEnvA0 AsanOnly.ZL2W.RtEnvA5 AsanOnly.ZL2W.RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtEnvAXLaws
  AsanOnly.ZL2W.RtEnvAXLawsJK2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtbaSlotsA AsanOnly.W5D.RtbaLawsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtcGlueA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtEnvLawsJ2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  Core.ZL2W.RtM2Run Core.ZL2W.RtM2ZDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM2CoreA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM2DefsJK
  AsanOnly.ZL2W.RtM2ZDefsJK AsanOnly.ZL2W.RtM2MemDefsJK AsanOnly.ZL2W.RtM2RunEndJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtLawsRtba AsanOnly.ZL2W.RtM0DRepA
  AsanOnly.ZL2W.RtDendAXJK AsanOnly.ZL2W.RtIendAXJK AsanOnly.ZL2W.RtFreeKAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtLawsRtbaX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.MallocCoreJ
  AsanOnly.W5D.FreeCoreJch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.FreeJClosed AsanOnly.W5D.FreeJch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.JInstS AsanOnly.W5D.RtStkA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.GzIA.IA_EndR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzI.IRealS.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Import ListNotations.
Local Open Scope Z_scope.

 Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.map_cbv_get ::= let g := lazymatch goal
   with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tget
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Frame.mkR] in g in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.set_concl g'. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.map_cbv_set ::= let g := lazymatch goal
   with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tset
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Frame.mkR] in g in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.set_concl g'. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.solve_load ::= first [
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.solve_load_base |
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.solve_load_image ]. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_after_store ::= lazymatch goal with
   | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Exec.evt ?segs ?Q
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.MState.MS ?R ?F ?pc ?fc ?rv
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat
   ?kn)) ?bs) ?ro) => let c' :=
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.cell_of_bytes bs in let n := eval cbv
   in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize c') in lazymatch goal with |
   H : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells segs m A ?cs0 |- _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_gc;
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.split_for_access H segs m A cs0 kn n;
   let cs := lazymatch type of H with
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells _ _ _ ?cs => cs end in let c
   := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.eval_cell_at cs kn in lazymatch c
   with Corelib.Init.Datatypes.Some ?c0 => let HB := fresh "HB" in let kz := eval cbv in (Stdlib.ZArith.BinInt.Z.of_nat
   kn) in first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_worthy cs;
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_get
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_szC A cs H ltac:(fun L S s =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_bound
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_bound segs m
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells A cs L H ltac:(fun B sn =>
   pose proof (B : (0 <= A /\ A + Stdlib.ZArith.BinInt.Z.of_nat sn <= 2 ^ 64)%Z) as HB; change
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells segs m A L) in H; try
   lazymatch goal with | HI : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.mem_inv segs
   m |- _ => apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_inv_store_cbytes
   segs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_store_ok segs m A L kn c0 _
   H); [ exact (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell) (Corelib.Init.Datatypes.Some
   c0)) | reflexivity ] ] end; change bs with
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'); let H' := fresh "CH" in
   pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_write segs m A L
   kn c0 c' H (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell) (Corelib.Init.Datatypes.Some
   c0)) (@Corelib.Init.Logic.eq_refl Corelib.Init.Datatypes.nat n) Corelib.Init.Logic.I) as H'; clear H; let cs' := eval
   cbv beta iota zeta delta [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb
   Stdlib.Arith.PeanoNat.Nat.sub] in
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd cs kn c') in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_succ A L
   constr:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd L kn c') s H'
   ltac:(fun L' S' => change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells
   segs (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')) A cs') in H'; let T
   := fresh "zhT" in pose proof (Corelib.Init.Logic.I :
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.ztgt A s kz) as T;
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.store_ctx_pose
   Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c') ltac:(fun _ _ _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'))
   ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')); clear T; let m' := fresh
   "m" in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.gen_mem
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')) m'; clear HB; try
   clear m; try rename H' into H))) | pose proof
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_bound segs m A cs H) as HB;
   cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cells_size
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.add]
   in HB; try lazymatch goal with | HI :
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.mem_inv segs m |- _ => apply
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_inv_store_cbytes segs m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_store_ok segs m A cs kn c0 _
   H); [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.cells_cbv; reflexivity |
   reflexivity] ] end; change bs with
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'); let H' := fresh "CH" in
   pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_write segs m A cs
   kn c0 c' H ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.cells_cbv;
   reflexivity) ltac:(reflexivity) Corelib.Init.Logic.I) as H'; clear H; cbv beta iota zeta delta
   [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb
   Stdlib.Arith.PeanoNat.Nat.sub] in H';
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.store_ctx_pose
   Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c') ltac:(fun _ _ _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'))
   ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')); let m' := fresh "m" in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.gen_mem
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')) m'; clear HB; try
   clear m; try rename H' into H ] end end end. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_after_store_opt ::= lazymatch goal
   with | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Exec.evt ?segs _
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.MState.MS _ _ _ _ _
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat
   _)) _) _) => match goal with | H :
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells segs m A _ |- _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_after_store | _ => idtac end | _ =>
   idtac end.
 Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.map_cbv_get ::= let g := lazymatch goal
   with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tget
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Frame.mkR] in g in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.set_concl g'. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.map_cbv_set ::= let g := lazymatch goal
   with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tset
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Frame.mkR] in g in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.set_concl g'. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.solve_load ::= first [
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.solve_load_base |
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.solve_load_image ]. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_after_store ::= lazymatch goal with
   | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Exec.evt ?segs ?Q
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.MState.MS ?R ?F ?pc ?fc ?rv
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat
   ?kn)) ?bs) ?ro) => let c' :=
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.cell_of_bytes bs in let n := eval cbv
   in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize c') in lazymatch goal with |
   H : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells segs m A ?cs0 |- _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_gc;
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.split_for_access H segs m A cs0 kn n;
   let cs := lazymatch type of H with
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells _ _ _ ?cs => cs end in let c
   := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.eval_cell_at cs kn in lazymatch c
   with Corelib.Init.Datatypes.Some ?c0 => let HB := fresh "HB" in let kz := eval cbv in (Stdlib.ZArith.BinInt.Z.of_nat
   kn) in first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_worthy cs;
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_get
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_szC A cs H ltac:(fun L S s =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_bound
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_bound segs m
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells A cs L H ltac:(fun B sn =>
   pose proof (B : (0 <= A /\ A + Stdlib.ZArith.BinInt.Z.of_nat sn <= 2 ^ 64)%Z) as HB; change
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells segs m A L) in H; try
   lazymatch goal with | HI : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.mem_inv segs
   m |- _ => apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_inv_store_cbytes
   segs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_store_ok segs m A L kn c0 _
   H); [ exact (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell) (Corelib.Init.Datatypes.Some
   c0)) | reflexivity ] ] end; change bs with
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'); let H' := fresh "CH" in
   pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_write segs m A L
   kn c0 c' H (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell) (Corelib.Init.Datatypes.Some
   c0)) (@Corelib.Init.Logic.eq_refl Corelib.Init.Datatypes.nat n) Corelib.Init.Logic.I) as H'; clear H; let cs' := eval
   cbv beta iota zeta delta [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb
   Stdlib.Arith.PeanoNat.Nat.sub] in
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd cs kn c') in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_succ A L
   constr:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd L kn c') s H'
   ltac:(fun L' S' => change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells
   segs (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')) A cs') in H'; let T
   := fresh "zhT" in pose proof (Corelib.Init.Logic.I :
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.ztgt A s kz) as T;
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.store_ctx_pose
   Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c') ltac:(fun _ _ _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'))
   ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')); clear T; let m' := fresh
   "m" in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.gen_mem
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')) m'; clear HB; try
   clear m; try rename H' into H))) | pose proof
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_bound segs m A cs H) as HB;
   cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cells_size
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.add]
   in HB; try lazymatch goal with | HI :
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.mem_inv segs m |- _ => apply
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_inv_store_cbytes segs m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_store_ok segs m A cs kn c0 _
   H); [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.cells_cbv; reflexivity |
   reflexivity] ] end; change bs with
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'); let H' := fresh "CH" in
   pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_write segs m A cs
   kn c0 c' H ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.cells_cbv;
   reflexivity) ltac:(reflexivity) Corelib.Init.Logic.I) as H'; clear H; cbv beta iota zeta delta
   [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb
   Stdlib.Arith.PeanoNat.Nat.sub] in H';
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.store_ctx_pose
   Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c') ltac:(fun _ _ _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'))
   ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')); let m' := fresh "m" in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.gen_mem
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')) m'; clear HB; try
   clear m; try rename H' into H ] end end end. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_after_store_opt ::= lazymatch goal
   with | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Exec.evt ?segs _
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.MState.MS _ _ _ _ _
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat
   _)) _) _) => match goal with | H :
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells segs m A _ |- _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_after_store | _ => idtac end | _ =>
   idtac end.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

(** each free's cost: the least RtFreeKAX's COSTF allows *)
Definition cost_frAX (O1 O2 : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z))
  (p : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr) (n : Z) : Z := 0.

Section RunEndKA.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}
  {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.PState.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.AS.AsanAcct.same_but_materialized mo mo' -> MR mm mo'.
(** the runtime's free core, plain (RtDendAXJK / RtIendAXJK) and chain (RtFreeKAX) forms; closed at A5InstA's
    instance below *)
Hypothesis FREEC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.MallocCoreJ.free_coreJ step
  nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.ps_so
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_free_k.
Hypothesis FREECH : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.FreeCoreJch.free_coreJch step
  nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.ps_so
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_free_k.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA cu u2win).
(** the client statics the runtime keeps (CstaticNeA.client_static_ne in KFIX) *)
Variable rt_cstatic : Z -> Prop.
Hypothesis KCS : forall a, rt_cstatic a -> client_static a.

(** the deflate stream rep is RtDendAXJK's (RtM0DRepA.dsrA); its keep law is             's open point (a) *)
Hypothesis DSR_K : forall (ds : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zDS zA) (m m'
  : mem) S, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM0DRepA.dsrA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ds m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM0DRepA.dsownA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr ds)) m m' ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM0DRepA.dsrA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ds m' S.
(** the inflate stream rep, abstract (g-residue's text 2): RtIendAXJK's one fact, word for word, and the keep law *)
Variable isr : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zIS zA -> mem -> Z -> Prop.
Variable isown : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zIS zA -> list
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z).
(* r2 (       ;                order finding,           s2):        's RtIendAXJK r2 form, word for word: the
   stream's public 48 bytes come from the K pre (its zpub), not from isr *)
Hypothesis ISR_ENDA : forall (is : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zIS zA) (m
  : mem) (S ni ai ti no ao to : Z) (p1 p2 : list byte), isr is m S ->
  rw_cells psegs m S (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zlib_iface.zs_pub ni ai ti
    no ao to p1 p2) ->
  exists (msgp adl md : Z) (jdt jrs : list byte) (ps :
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr),
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzI.IRealS.ii_s is = ps
    /\ rw_cells psegs m S (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_EndR.iar_strmF
      ni ai ti no ao to p1 p2 msgp (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ps)
      jdt adl jrs)
    /\ rw_cells psegs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ps) [C8
      (Z_to_bv 64 S); C4 (Z_to_bv 64 md)] /\ 16180 <= md <= 16211
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ps mod 8 = 0
    /\ ((exists (pw : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr) (nw : Z),
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzI.IRealS.ii_w is = Some pw
           /\ rw_cells psegs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ps + 88)
             [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr pw))] /\ 0
             <= nw
           /\ Permutation (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr)
             (isown is)) [(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr pw, nw);
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ps, 7176)])
        \/ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzI.IRealS.ii_w is = None /\ rw_cells psegs m
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ps + 88) [C8 (Z_to_bv 64 0)]
           /\ Permutation (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr)
             (isown is)) [(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ps, 7176)])).
Hypothesis ISR_K : forall (is : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zIS zA) (m m'
  : mem) S, isr is m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr (isown is)) m m' -> isr is m' S.

(** the instance (RtLawsRtba's, at rt_cstatic) *)
Local Notation envR := (envAX (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
  (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B
                           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaSlotsA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffheldR := (ffheldAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) flag5_B).
Local Notation glkR := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtEnvAXLawsJK2.glk2 (St
  := St) RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr (ART RTBA) (rt_live RTBA)
  (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B
                           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaSlotsA.allowBA).
Local Notation rcoreR := (RtM2CoreA.rcore_cA zA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM0DRepA.dsrA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr) isr).
Local Notation rownR := (rown_c zA
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM0DRepA.dsownA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr) isown).

(** run_end's cost: its four calls' (RtM2RunEndJK's CTIE, left side) *)
Definition cost_reAX (Ob : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z)) (r
  : mrun zA) (R PL : Z) (fin : bool) : Z :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDendAXJK.dend_costAX (Ob ++ isown (m_is zA r)
    ++ [(m_cbuf zA r, RT_PIECE_MAX); (m_obuf zA r, RT_PIECE_MAX)]) (m_ds zA r)
    (R + 8)
  + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIendAXJK.iend_costAX (Ob ++ [(m_cbuf zA r,
    RT_PIECE_MAX); (m_obuf zA r, RT_PIECE_MAX)]) (m_is zA r) (R + 120)
  + cost_frAX Ob [(m_obuf zA r, RT_PIECE_MAX)] (m_cbuf zA r) RT_PIECE_MAX
  + cost_frAX Ob [] (m_obuf zA r) RT_PIECE_MAX.

(** ** the three callees at the instance *)
Local Ltac rt_facts :=
  first [ exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaSlotsA.AF_RTBA| exact
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.AXF_RTBA| exact
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.ART_fr_det_RTBA| exact KCS| exact
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.KS_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.KC_RTBA| exact
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.K5_RTBA| exact
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.KSH_RTBA| exact FREEC| exact
          FREECH| exact MR_mat
        | solve [intros; cbv [cost_frAX]; lia]| exact ISR_ENDA| exact
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.ZSTK_dendA| exact
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.ZSTK_iendA
        | (cbv [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.cstkA]; lia) ].

Lemma FREEK_X : RtM2DefsJK.rta_free_specJK step nexit silent MR RTBA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr envR frameR
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.cstkA glkR
  cost_frAX ffrR ffheldR.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtFreeKAX.rta_free_AXJK; rt_facts.
  Qed.

Lemma DENDK_X : RtM2ZDefsJK.rta_dend_specJK step nexit silent MR RTBA zA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr envR frameR clientR
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.zstkA
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM0DRepA.dsrA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM0DRepA.dsownA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr) glkR
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDendAXJK.dend_costAX ffrR ffheldR.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDendAXJK.rta_dend_AXJK; rt_facts.
  Qed.

Lemma IENDK_X : RtM2ZDefsJK.rta_iend_specJK step nexit silent MR RTBA zA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr envR frameR clientR
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.zstkA
  isr isown glkR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIendAXJK.iend_costAX ffrR
    ffheldR.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIendAXJK.rta_iend_AXJK; rt_facts.
  Qed.

(** ** RUNENDK *)
Theorem rta_run_end_KA : RtM2MemDefsJK.rta_run_end_specJK step nexit silent MR RTBA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA zA envR frameR clientR
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.hstkA rcoreR rownR glkR cost_reAX ffrR
    ffheldR.
Proof using CE__ AR__ LAY step nexit silent MR MR_mat FREEC FREECH cu u2win rt_cstatic KCS DSR_K isr isown ISR_ENDA ISR_K.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2RunEndJK.rta_run_end_cJK with (cstk
    := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.cstkA) (zstk :=
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.zstkA) (ffcells := ffcellsAX)
    (cost_free := cost_frAX) (cost_dend :=
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDendAXJK.dend_costAX) (cost_iend :=
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIendAXJK.iend_costAX).
  all: first
    [ exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.JMEVT_X _ _ _ _ MR_mat)|
      exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LAWS_X rt_cstatic)|
      exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.MON_RTBA| exact DSR_K|
      exact ISR_K
    | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.L_cmono_X| exact
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.L_cstate_X| exact
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.L_csub_X| exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LSE_X rt_cstatic)
    | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LSF_X| exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LSP_X rt_cstatic)| exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LSA_X rt_cstatic)| exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.CLAWS_X rt_cstatic)
    | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.HRE_A| exact
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LFF_X| exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LF8_X rt_cstatic)| exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LF9_X rt_cstatic)
    | exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LFP_X rt_cstatic)| exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.JLAWS_X rt_cstatic)| exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.GLK_MONO_X rt_cstatic)
    | exact FREEK_X| exact DENDK_X| exact IENDK_X
    | solve [split; [intros; cbv [cost_frAX]; lia|
                    split; intros; cbv
                      [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDendAXJK.dend_costAX
                      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIendAXJK.iend_costAX
                      Zlib_iface.ZA_END_COST]; lia]]
    | (intros; unfold cost_reAX; apply Z.le_refl) ].
Qed.
End RunEndKA.


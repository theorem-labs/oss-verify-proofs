(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV draft (ASan 1.4 edition): ISR_INITA is RtIinitAXJK 1.4's, word for word (iar_repR14 at IAR_ZALLOC / IAR_ZFREE / 0 in place of iar_repR + iar_keptR; 7176), ISOWN_A at 7176, mcost_nn 7176. Not built. *)
(** * ZL2W.RtRunInitKA —                   (          s5a: RUNINITK, the harness K instance at RTBA with the AX tops;
      g-residue        s3: the stream reps as Variables with their keep laws as hypotheses, run_init's cost the sum of
      its callees'; unit-d         MEMSETK := RtMemsetAXJK.memset_specJK_AX2, chkm := chkmAX).  NEW.
    [rta_run_init_KA]: RtM2MemDefsJK.rta_run_init_specJK (RtM2MemJK's RUNINITK) at the AX instance over RT := RTBA,
    ZL2W/RtRunEndKA's instance (envAX at (slot5_B, rt_cstatic, flag5_B, allowBA), frameAX / clientAX / ffrAX /
    ffheldAX, glk2, hstk := RtStkA.hstkA, rcore := rcore_cA at RtM0DRepA.dsrA and an abstract inflate rep isr), with
    chkm := RtMemsetAXJK.chkmAX and the cost / need below.
    It is g-residue's RtM2RunInitJK.rta_run_init_cJK (        ) with its Section discharged:
    - the laws: ZL2W/RtLawsRtbaX; MON := RtLawsRtba.MON_RTBA; HRI := RtStkA.HRI_A;
    - the callees, each with its RTBA runtime facts (RtcGlueA's AXF / KS / KC / K5 / KSH / ART_fr_det, RtbaSlotsA.AF_RTBA,
      RtbaLawsA / RtLawsRtba's ART_*, RtbaLiftV's memset V / H_VER / ic / shw, Zr_dresetAR4V's closed RESETR):
      MEMSETK := unit-d's RtMemsetAXJK.memset_specJK_AX2 at cost 0; DINITK := RtDinitAXJK.rta_dinit_AXJK;
      IINITK := RtIinitAXJK.rta_iinit_AXJK; MALLOCK :=             's RtMallocKAX.rta_malloc_AXJK (      ) at cost
      mcost n and need 1 (the least its COSTM / NEEDM allow);
    - the cost: [cost_riAX] = memset's + deflateInit2_'s + inflateInit2_'s + the two mallocs', every callee cost
      independent of the owned list, so CT1-CT4 hold by unfolding; the need [need_riAX] = 9 covers NT1-NT4 with
      deflate's 5 owned blocks (RtM0DRepA.dsownA) and at most 2 inflate blocks (ISOWN_LEN).
    NAMED hypotheses (none assumed in a shipped closure):
    - MR_mat, MR_clV, MALLC / MALLCH (the malloc core, plain and chain): CLOSED at A5InstA's instance (nstep_ok, nexit,
      mem_node, JInstS.MRS) by JInstS.MRS_mat, MrsVmgrowA.MR_clV_MRS, MallocJRtba.mallc_RTBA, MallocJch.mallc_RTBA_ch
      (the       applies all four);
    - DSR_K at dsrA:             's open point (a) (          s4a);
    - isr / isown with ISR_INITA / ISOWN_A (RtIinitAXJK's forms, word for word; r3:        's RtIinitAXJK r2
      76724d37 ISR_INITA, D2), ISR_K and ISOWN_LEN: g-residue's text 2 (at isr := RtIRepAX.isrA: RtIInitRepAX's
      isrA_init_kept, RtIRepAX's isownA_iW / isrA_keep / isownA_len);
    - CHKM_MOVE at chkmAX: the cost table's (unit-d        s2; g-residue's ZzChkmFwdProbe). *)

From Stdlib Require Import ZArith List Lia Bool.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtEnvAXLawsJK2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtbaSlotsA AsanOnly.W5D.RtbaLawsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtcGlueA AsanOnly.W5D.RtbaLiftV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  Core.ZL2W.RtM2Run Core.ZL2W.RtM2ZDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM2CoreA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM2DefsJK
  AsanOnly.ZL2W.RtM2ZDefsJK AsanOnly.ZL2W.RtM2MemDefsJK AsanOnly.ZL2W.RtM2RunInitJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtLawsRtba
  AsanOnly.ZL2W.RtLawsRtbaX AsanOnly.ZL2W.RtM0DRepA AsanOnly.ZL2W.RtDinitAXJK AsanOnly.ZL2W.RtIinitAXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtMallocKAX
  AsanOnly.ZL2W.RtMemsetAXJK AsanOnly.ZL2W.RtIinitJ AsanOnly.ZL2W.RtIinitJ14_cells.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.MallocCoreJ
  AsanOnly.W5D.MallocCoreJch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtStkA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.A.Zr_dresetAR4V.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.I3Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
(* r3: ISR_INITA's D2 modules *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.GzIA.IA_InitR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_drep Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZIface ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZG.ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtJMcpsP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
#[local] Existing Instance harness_allocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Import ListNotations.
Local Open Scope Z_scope.

 Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.map_cbv_get ::= let g := lazymatch
   goal with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tget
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

(** ** the callee costs and needs the instance takes (each the least its K wrapper allows) *)
Definition cost_msAX (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z)) (A
  n : Z) : Z := 0.
Definition cost_maAX (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z)) (n
  : Z) : Z := mcost n.
Definition need_maAX (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z)) (n
  : Z) : Z := 1.

Lemma mcost_nn : forall n, 0 <= mcost n.
Proof. intros n. unfold mcost. destruct (Z.leb_spec n 64512); lia. Qed.

Section RunInitKA.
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
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtJMcpsP.mr_pcl
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_vmgrow.vmgrow_stable MR RTBA.
(** the runtime's malloc core, plain (RtDinitAXJK / RtIinitAXJK) and chain (RtMallocKAX) forms *)
Hypothesis MALLC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.MallocCoreJ.malloc_coreJ step
  nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.ps_so
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_malloc_k.
Hypothesis MALLCH : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.MallocCoreJch.malloc_coreJch
  step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.ps_so
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_malloc_k.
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
(** the inflate stream rep, abstract (g-residue's text 2): RtIinitAXJK's two facts, word for word, the keep law, and
    the owned list's length bound *)
Variable isr : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zIS zA -> mem -> Z -> Prop.
Variable isown : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zIS zA -> list
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z).
(* r3 (       ;               ,           s5):        's RtIinitAXJK r2 ISR_INITA, word for word (D2: the block's
   kept bytes, their length, the raw-windowBits adler cell, and the layout facts) *)
Hypothesis ISR_INITA : forall (m : mem) (S A wb : Z) (junk : list byte),
  IA_InitR.iar_wb_ok wb ->
  RtIinitJ14_cells.iar_repR14 m S A wb IA_InitR.IAR_ZALLOC IA_InitR.IAR_ZFREE 0 ->
  (* [A14] no kept bytes at 1.4 *)
  Z.of_nat (length junk) = 7176 ->
  (IA_InitR.iar_wrap wb = 0 -> rw_cells psegs m (S + 96) [C8 (Z_to_bv 64 (ubsan_halts.Z.ZIface.zs_adler
    (ubsan_halts.Z.ZApiInst.iz_z (ubsan_halts.ZG.ZTaintI.zi_init_wb wb))))]) ->
  ZG_irep.ichunk_ok W5AC.AI.Z_iimgA.haII A 7176 -> ZG_irep.istrm_ok W5AC.AI.Z_iimgA.haII S -> Core.P.Z_drep.apart S 112
    A 7176 -> ZG_drep.sh_apart S A 7176 ->
  ZG_drep.sh_apart S S 112 ->
  isr (Core.ZL2.I3Init.iW (ubsan_halts.Spec.Monad.fit 7176 (map bv_unsigned junk))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.bA A, A) wb) m S.
Hypothesis ISOWN_A : forall (j : list Z) (A wb : Z), isown (Core.ZL2.I3Init.iW j
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.bA A, A) wb) =
  [((OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.bA A, A), 7176)].
Hypothesis ISR_K : forall (is : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zIS zA) (m m'
  : mem) S, isr is m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr (isown is)) m m' -> isr is m' S.
Hypothesis ISOWN_LEN : forall is : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zIS zA,
  (length (isown is) <= 2)%nat.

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
Local Notation chkmR := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtMemsetAXJK.chkmAX RTBA
  (St := St)).

(** memset's checked range moves down a frame push (RtM2RunInitJK's CHKM_MOVE at chkmAX): the cost table's *)
Hypothesis CHKM_MOVE : forall c s m m' O (sp sp' tp : word) lo A n A' n', envR c s m O sp tp lo ->
  lo <= bv_unsigned sp' -> chkmR c s m sp A n ->
  bv_unsigned sp' <= bv_unsigned sp -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  munch [(bv_unsigned sp', bv_unsigned sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> chkmR c s m' sp' A' n'.

(** run_init's cost: its calls' (RtM2RunInitJK's CT4, left side; no callee cost reads the owned list) *)
Definition cost_riAX (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z)) (pl
  : rt_plan) (R PL : Z) : Z :=
  cost_msAX O (R + 8) 312
  + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.dinit_costAX O (R + 8) (s_level
    (p_set pl)) (s_wbits (p_set pl)) (s_mem (p_set pl)) (s_strategy (p_set pl))
  + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIinitAXJK.iinit_costAX O (R + 120)
    (s_iwbits (p_set pl))
  + cost_maAX O RT_PIECE_MAX + cost_maAX O RT_PIECE_MAX.
(** run_init's need: deflateInit2_'s 5, then its 5 blocks, inflateInit2_'s 1 and at most 2 blocks, two mallocs *)
Definition need_riAX (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z)) (pl
  : rt_plan) (R PL : Z) : Z := 9.

Lemma dsownA_len : forall ds : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zDS zA, (length
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM0DRepA.dsownA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr ds) <= 5)%nat.
Proof. intros [[b|] t]; [destruct b as [[[[b0 b1] b2] b3] b4]|]; cbn; lia. Qed.

(** ** the four callees at the instance *)
Local Ltac rt_facts :=
  first [ exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaSlotsA.AF_RTBA| exact
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.AXF_RTBA| exact
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.ART_fr_det_RTBA| exact KCS| exact
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.KS_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.KC_RTBA| exact
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.K5_RTBA| exact
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.KSH_RTBA| exact MALLC| exact
          MALLCH| exact MR_mat
        | exact MR_P| exact ISR_INITA| exact ISOWN_A| exact
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaLawsA.ART_live_place_RTBA| exact
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.ART_live_disj_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaSlotsA.ART_flag_place_RTBA|
          exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaLawsA.ART_live_ff_apart_RTBA|
          exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.ART_user_write_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.R_isPoisoned.rip_proof| exact
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaLiftV.rtba_asan_memsetV| exact
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaLiftV.H_VER_RTBA| exact
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaLiftV.rtba_shw
        | exact
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.A.Zr_dresetAR4V.dresetAR_proofV_closed
          _ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaSlotsA.AF_RTBA
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.AXF_RTBA
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaLiftV.rtba_asan_memsetV)
        | (intros Σ m H; pose proof
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaLiftV.rtba_ic Σ m H) as IC; tauto)
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.ZSTK_dinitA| exact
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.ZSTK_iinitA
        | solve [unfold ALLOC_RAS; cbn [In]; repeat (first [left; reflexivity| right])]
        | (intros; cbv [cost_msAX]; lia)
        | (intros; unfold cost_maAX; lia)
        | (intros; unfold need_maAX; lia)
        | (cbv [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.zstkA
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.cstkA RT_STACK]; lia) ].

Lemma MEMSETK_X : RtM2ZDefsJK.rta_memset_specJK step nexit silent MR RTBA envR frameR clientR
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.zstkA glkR cost_msAX
  chkmR.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtMemsetAXJK.memset_specJK_AX2;
  rt_facts. Qed.

Lemma DINITK_X : RtM2ZDefsJK.rta_dinit_specJK step nexit silent MR RTBA zA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr envR frameR clientR
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.zstkA
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM0DRepA.dsrA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM0DRepA.dsownA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr) glkR
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.dinit_costAX
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.dinit_needAX ffrR ffheldR.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.rta_dinit_AXJK;
  rt_facts. Qed.

Lemma IINITK_X : RtM2ZDefsJK.rta_iinit_specJK step nexit silent MR RTBA zA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr envR frameR clientR
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.zstkA
  isr isown glkR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIinitAXJK.iinit_costAX
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIinitAXJK.iinit_needAX ffrR ffheldR.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIinitAXJK.rta_iinit_AXJK;
  rt_facts. Qed.

Lemma MALLOCK_X : RtM2DefsJK.rta_malloc_specJK step nexit silent MR RTBA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr envR frameR
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.cstkA glkR
  cost_maAX need_maAX ffrR ffheldR.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtMallocKAX.rta_malloc_AXJK;
  rt_facts. Qed.

(** ** RUNINITK *)
Theorem rta_run_init_KA : RtM2MemDefsJK.rta_run_init_specJK step nexit silent MR RTBA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA zA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr envR
  frameR clientR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.hstkA rcoreR rownR glkR
    cost_riAX need_riAX chkmR ffrR ffheldR.
Proof using CE__ AR__ LAY step nexit silent MR MR_mat MR_P MALLC MALLCH cu u2win rt_cstatic KCS DSR_K isr isown ISR_INITA ISOWN_A ISR_K ISOWN_LEN CHKM_MOVE.
  pose proof (mcost_nn 7176) as M1. pose proof (mcost_nn RT_PIECE_MAX) as M2.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2RunInitJK.rta_run_init_cJK with
    (cstk := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.cstkA) (zstk :=
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.zstkA) (ffcells := ffcellsAX)
    (cost_ms := cost_msAX) (cost_di :=
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.dinit_costAX) (need_di :=
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.dinit_needAX)
    (cost_ii := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIinitAXJK.iinit_costAX)
      (need_ii := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIinitAXJK.iinit_needAX)
      (cost_ma := cost_maAX) (need_ma := need_maAX).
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
    | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.HRI_A| exact
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LFF_X| exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LF8_X rt_cstatic)| exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LF9_X rt_cstatic)
    | exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LFP_X rt_cstatic)| exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.JLAWS_X rt_cstatic)| exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.GLK_MONO_X rt_cstatic)
    | exact CHKM_MOVE| exact MEMSETK_X| exact DINITK_X| exact IINITK_X| exact MALLOCK_X
    | (split; [intros; cbv [cost_msAX]; lia|];
       split; [intros; unfold
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.dinit_costAX,
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.Zr_dinit_ifaceAR.ZA_DINITAR_COST;
               repeat match goal with
                      | |- context [mcost ?x] => let H := fresh "MC" in pose proof (mcost_nn x) as H; revert H;
                                                 generalize (mcost x)
                      end;
               intros; lia|];
       split; intros; cbv
         [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIinitAXJK.iinit_costAX cost_maAX];
         apply mcost_nn)
    | solve [intros; cbv [cost_riAX cost_msAX cost_maAX
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIinitAXJK.iinit_costAX]; lia]
    | solve [intros; cbv [need_riAX
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.dinit_needAX]; lia]
    | solve [intros O pl R PL ds0; cbv [need_riAX
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIinitAXJK.iinit_needAX]; pose proof
      (dsownA_len ds0); lia]
    | solve [intros O pl R PL ds0 is0; cbv [need_riAX need_maAX]; pose proof (dsownA_len ds0);
             pose proof (ISOWN_LEN is0); lia]
    | solve [intros O pl R PL ds0 is0 q1; cbv [need_riAX need_maAX]; pose proof (dsownA_len ds0);
             pose proof (ISOWN_LEN is0); lia] ].
Qed.
End RunInitKA.

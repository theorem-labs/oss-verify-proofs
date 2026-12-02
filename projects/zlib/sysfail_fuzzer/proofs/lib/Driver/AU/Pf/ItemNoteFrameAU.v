(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame Cells Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg StdioFilesA RTlsA ShadowA StackA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_nsiteS ArmFrameKitSA ASpPresSAU AFpZoneSAU LawsGlueA A_sitesA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hget0_siteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A53_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A53_state.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A53_sites.
Section NoteFrame44.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.
  Definition returned F FB rcw pc a0 s6 s7 s8 s9 s10 s11 fc m (ms:machine_state) :=
    exists ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR,
    ms=MS (arm_regsSAU F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz pc) fc None m (seg_rom psegsAUS).
  Definition nt_post44 (k : Z) (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (zw:word) (RA : Z) (rcw s6 s7 s8 s9 s10 s11 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    AFpZone.fpk (ac_L F) RNG RNG' /\ exists a0 fc' m',
    returned F FB rcw RA a0 s6 s7 s8 s9 s10 s11 fc' m' ms' /\ frm0 fc' /\ rw_cells psegsAUS m' (ac_s1 F+80) [C8 zw] /\
    st53 librep hp AI F FB RNG' d' s' m' sv /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' /\ room53 d0 (k+1) d'.

  Lemma sa_note_post44 : forall k F FB RNG d0 d s m c sv zw RA rcw s6 s7 s8 s9 s10 s11 line r s' R' ms',
    ctx53 RESV F FB sv -> st53c librep hp AI F FB RNG d s m c sv -> room53 d0 k d -> rw_cells psegsAUS m (ac_s1 F+80) [C8 zw] -> 0 <= k ->
    ret_pc (wz RA) = wz RA -> 0 <= zlength line <= 239 -> AFpZone.fpk (ac_L F) RNG R' ->
    A_nsiteS.note_postA librep hp AI (arm_ctxA F FB) d c line m (ac_s1 F)
      (wz RA) (wz (ac_sp F)) (wz (ac_s1 F)) (wz FB) (wz (shadow_of FB)) (wz FB) rcw s6 s7 s8 s9 s10 s11 r s' R' ms' ->
    nt_post44 k F FB RNG d0 m sv zw RA rcw s6 s7 s8 s9 s10 s11 (snd r) s' R' ms'.
  Proof.
    intros until ms'. intros (OK & ESP & BK & NS & RSV) (FP & MC & (lo & mid & DF) & DK) (ROOM & GZ & MF & DI) CELL K0 RET LEN FK
      (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & EQ & FC & ED & MC' & PR & MU & WM & ABOVE).
    pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB OK BK)) as SITE.
    split; [exact FK|]. exists a0, fc', m'. split.
    { exists (wz RA), t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR'. rewrite RET in EQ. exact EQ. }
    split; [exact FC|]. split.
    { eapply RtCellsHeapA.rw_cells_keep;[exact CELL|]. intros a H.
      change (ac_s1 F+80 <= a < ac_s1 F+80+8) in H.
      pose proof CELL as (_ & _ & UB & _). change (ac_s1 F+80+8<=2^64) in UB.
      split;[unfold Mem.mrd;rewrite ABOVE by lia;reflexivity|apply WM]. }
    split.
    - eexists. split.
      + exact (AFpZoneSAU.fpA_fpk_minvc AI librep hp (arm_ctxA F FB) RNG R' RNG d s m c SITE MC FK FP).
      + split; [exact MC'|]. split.
        * exists lo, mid. unfold dframeA in *. eapply RtCellsHeapA.rw_cells_keep; [exact DF|]. intros x HX.
          pose proof DF as (_ & _ & UB & _). split; [unfold Mem.mrd; rewrite ABOVE by lia; reflexivity|apply WM].
        * exact (SAU_A53_sites.site_dfk53 librep hp AI F FB RNG d s m c m' OK MC DK PR).
    - split.
      + eapply ArmFrameKitSA.presFA_weakenSA; [|exact PR]. intros x X. right; exact X.
      + split; [exact ROOM|]. split; [exact GZ|].
        destruct (proj1 (A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC') as (LA & LBL & err & _ & _ & WF' & _).
        rewrite ED in WF' |- *. pose proof (vw_cur _ (di_wf _ DI)) as PC.
        split.
        * eapply ArmKitPA.mf_transA; [exact MF| |exact K0|lia].
          unfold A_nsiteS.vnote_dA. destruct (d_terse d); [|destruct (Z.ltb_spec 262144 (d_out_written d + zlength line))];
            constructor; cbn -[zlength Z.max Z.add fnv_fold]; try reflexivity; try lia; try (exists []; reflexivity).
          exists [line]; reflexivity.
        * unfold A_nsiteS.vnote_dA in *. destruct DI. destruct (d_terse d); [|destruct (_ <? _)]; constructor; assumption.
  Qed.

End NoteFrame44.

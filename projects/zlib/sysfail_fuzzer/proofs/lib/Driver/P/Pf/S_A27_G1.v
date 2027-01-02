(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec BudDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_fr_core.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma bud_post_keep : forall (d d' : DS), bud_pre d -> d_h d' = d_h d -> d_steps d' = d_steps d -> (dblk d -> dblk d') -> bud_post d'.
Proof.
  intros d d' (S1 & B & K) EH ES KB. unfold bud_post. split; [| exact (KB K)].
  eapply dbud_eqh; [| exact EH]. eapply dbud_mono; [exact B|]. rewrite ES. unfold BUD_W. lia.
Qed.

 
Lemma loc_split : forall m A (loc : list byte), rw_cells psegsS m A [CB 232 loc] ->
  exists (l1 : list byte) (z0 : Z) (l2 : list byte),
    length l1 = 112%nat /\ length l2 = 112%nat /\
    rw_cells psegsS m A [CB 112 l1] /\ rw_cells psegsS m (A + 112) [C8 (Z_to_bv 64 z0)] /\ rw_cells psegsS m (A + 120) [CB 112 l2].
Proof.
  intros m A loc H.
  assert (L : length loc = 232%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  assert (R : rw_cells psegsS m A ([CB 112 (firstn 112 loc)] ++ CB (8 * 1) (firstn 8 (skipn 112 loc)) :: [CB 112 (skipn 120 loc)])).
  { eapply rw_cells_recast; [exact H| | |].
    - cbn. rewrite !length_firstn, !length_skipn. repeat split; lia.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r.
      replace (skipn 120 loc) with (skipn 8 (skipn 112 loc)) by (rewrite skipn_skipn; reflexivity).
      rewrite firstn_skipn. apply firstn_skipn.
    - reflexivity. }
  apply rw_cells_cb_wordsS in R. cbn [zjunks zcells app] in R.
  apply (proj1 (rw_cells_app psegsS m A [_] _)) in R. destruct R as [R1 R2]. cbn [cells_size csize Nat.add] in R2.
  apply (proj1 (rw_cells_app psegsS m _ [_] _)) in R2. destruct R2 as [R2 R3]. cbn [cells_size csize Nat.add] in R3.
  exists (firstn 112 loc), (zjunk (firstn 8 (firstn 8 (skipn 112 loc)))), (skipn 120 loc).
  split; [rewrite length_firstn; lia|]. split; [rewrite length_skipn; lia|]. split; [exact R1|].
  split; [replace (A + 112) with (A + Z.of_nat 112) by lia; exact R2|].
  replace (A + 120) with (A + Z.of_nat 112 + Z.of_nat 8) by lia. exact R3.
Qed.

Lemma loc_merge : forall m A (l1 l2 : list byte) (w : word), length l1 = 112%nat -> length l2 = 112%nat ->
  rw_cells psegsS m A [CB 112 l1] -> rw_cells psegsS m (A + 112) [C8 w] -> rw_cells psegsS m (A + 120) [CB 112 l2] ->
  rw_cells psegsS m A [CB 232 (l1 ++ le8 w ++ l2)].
Proof.
  intros m A l1 l2 w L1 L2 R1 R2 R3.
  assert (R : rw_cells psegsS m A ([CB 112 l1] ++ [C8 w] ++ [CB 112 l2])).
  { apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [exact R1|]. cbn [cells_size csize Nat.add].
    apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [replace (A + Z.of_nat 112) with (A + 112) by lia; exact R2|].
    cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 112 + Z.of_nat 8) with (A + 120) by lia. exact R3. }
  eapply rw_cells_recast; [exact R| | |].
  - cbn [cells_wf cell_wf]. rewrite !length_app, length_le8, L1, L2. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity.
  - reflexivity.
Qed.

 
Lemma cells_size_mapC8 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; simpl; [reflexivity| rewrite IH; lia]. Qed.

Section S27G1.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.

   
  Lemma s27_skip_post : forall F (d d' : DS) st (m m' : mem) (c c' : vmc) LA LBL W (sv : list word) (loc' : list byte)
      (gp tp y1 t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    AINV librep hp F d st m c LA LBL -> sactx_ok F ->
    munch W m m' -> wmono psegsS m m' -> wbelow W (ac_lo F) (ac_sp F + S_V_OFF + 648) -> mem_inv psegsS m' ->
    stk psegsS m' (ac_lo F) (ac_sp F) ->
    VAT psegsS m' (ac_sp F + S_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    d_steps d' = d_steps d ->
    rw_cells psegsS m' (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) ->
    rw_cells psegsS m' (ac_sp F - S_DS_FRAME) [CB 232 loc'] ->
    presS F (winArmS F) m m' -> arm_frame d d' -> frm0 fc ->
    arm_postS librep hp F 27 d m sv gp tp (2, d') st
      (MS (mkR y1 (wz (ac_sp F - S_DS_FRAME)) gp tp t0 t1 t2 s0 (wz 2) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz S_DEPI) fc None m' (seg_rom psegsS)).
  Proof.
    intros until fc. intros AI AOK MU WM WB MI ST V REL WF EA EHc EAr EH ET EB EP EC ES EAN EST SV LC PR AF FRM.
    unfold arm_postS.
    exists y1, t0, t1, t2, s0, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FR, fc, m', loc'.
    split; [reflexivity|]. split; [exact FRM|]. split; [lia|].
    split; [eapply AINV_minv; eapply ainv_reframeL; eassumption|].
    split; [exact SV|]. split; [exact LC|]. split; [exact PR| exact AF].
  Qed.

   
  Lemma s27_post_minv : forall F (d d' : DS) st (m m' : mem) (sv : list word) (loc' : list byte)
      (gp tp y1 t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    MemInvS librep hp F d' st m' ->
    rw_cells psegsS m' (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) ->
    rw_cells psegsS m' (ac_sp F - S_DS_FRAME) [CB 232 loc'] ->
    presS F (winArmS F) m m' -> arm_frame d d' -> frm0 fc ->
    arm_postS librep hp F 27 d m sv gp tp (2, d') st
      (MS (mkR y1 (wz (ac_sp F - S_DS_FRAME)) gp tp t0 t1 t2 s0 (wz 2) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz S_DEPI) fc None m' (seg_rom psegsS)).
  Proof.
    intros until fc. intros MI SV LC PR AF FRM.
    unfold arm_postS.
    exists y1, t0, t1, t2, s0, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FR, fc, m', loc'.
    split; [reflexivity|]. split; [exact FRM|]. split; [lia|].
    split; [exact MI|]. split; [exact SV|]. split; [exact LC|]. split; [exact PR| exact AF].
  Qed.
End S27G1.

 
Lemma presS_trans : forall F W (m m' m'' : word -> option byte), presS F W m m' -> presS F W m' m'' -> presS F W m m''.
Proof.
  intros F W m m' m'' H1 H2 a Ha HC. destruct (H1 a Ha HC) as [E1 V1]. destruct (H2 a Ha HC) as [E2 V2].
  split; [congruence| intros X; apply V2, V1, X].
Qed.

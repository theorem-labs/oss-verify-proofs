(*                         (api r2         , ASan pin          =                            , lps         ): PROOF of the FIXED
   statement D17b/DUA/Tr2/Seg/A_S08_TD (          ), row A_S08_TD of                    Theorem A_S08_TD_segment (the 8 teardown
   fragments target_run+0x6094 .. +0x60e8). 11-15 route (        D17b/DUA/Sp, replay-free by grep -c): A_tr_TD (loop control),
   A_tr_TDB (the two bodies' raw walks), A_fr_TD (the bodies' frames). r2 code of the teardown (function-relative offsets only):
     target_run+0x6094 li a0,64                                   (TD -> TDO)
     target_run+0x6098 li s2,0 ; mv s3,a0 ; mv s4,s11             (TDO -> TD1; r2: s11 = V + 192, a register copy)
     target_run+0x60a4 lw a0,0(s4) ; bne a0,s3 ; mv a0,s10 ; mv a1,s2 ; jal dsl_hclear   (TD1 -> TDI)
     target_run+0x60b8 add s4,s4,24 ; addw s2,s2,1 ; bne s4,s9     (TDI -> TD1 | TDT; r2: the end V + 576 in s9)
     target_run+0x60c4 addw a0,s3,-1 ; bltu s5,s3                  (TDT -> TDO | TD2I; s5 = 1)
     target_run+0x60cc li s2,0 ; li s3,16                          (TD2I -> TD2)
     target_run+0x60d4 mv a0,s10 ; mv a1,s2 ; jal dsl_hclear       (TD2 -> TD2T)
     target_run+0x60e0 addw s2,s2,1 ; bne s2,s3                    (TD2T -> TD2 | END)
   No shadow check in the segment (the handle loads are frame accesses), reports 0.
   Library: Tr2/Sp A_hclearA (dsl_hclear_segA), ASpKitTD / ASpClose (mine), ASpKit, ASpKitS, ASpKitG, ASpKitW, ASpKitF, A_minvA,
   ASpPres, A_zallocA, A_tr_closeA (    names). Section hypotheses (Section FrTDA): the 11-15 A_fr_TD Section's, with their r2
   statements = Tr2/Sp/ASpMach.arm_machA fields lr_frameA, lr_vmA, gs_frameA, aci_fileA, aci_bufA, lr_clearA, lr_kindsA,
   lr_hp_noneA, am_kill_defA, am_kill_infA; and MSETF (CalleeF6a.asan_memset_run6aF, A_hclearA's own Section hypothesis). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameOccA CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts DslMonad VmCells VmRepA ArmSpecA DriverD DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpKitW ASpKitTD ASpKitS ASpKitG ASpKitF ASpClose.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_hclearA A_tr_closeA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMach.   (* A_DEFLATE_END_M / A_INFLATE_END_M = AddrA.f_deflateEnd / f_inflateEnd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase A_S08_TD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_J.   (* the walks' VAT_hsplit / hcells_split3 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.


Section TrTD.
Context {rc : runConstT}.

(** target_run+0x6094: li a0,64 (11-15 A_tr_TD.v:33) *)
Lemma A_tr_TD_head : frag_TD_head_stmtA.
Proof.
  unfold frag_TD_head_stmtA, A_TR_TD, A_TR_TDO. intros. unfold lregsA.
  zstep. apply ExecF.evtF_done. reflexivity.
Qed.

(** target_run+0x6098: li s2,0 ; mv s3,a0 ; mv s4,s11 (11-15 A_tr_TD.v:39; r2 reads no frame word) *)
Lemma A_tr_TD_ohead : frag_TD_ohead_stmtA.
Proof.
  unfold frag_TD_ohead_stmtA, A_TR_TDO, A_TR_TD1. intros. unfold lregsA.
  zstep. zstep. zstep. apply ExecF.evtF_done. reflexivity.
Qed.

(** target_run+0x60b8: add s4,s4,24 ; addw s2,s2,1 ; bne s4,s9 with s9 = V + 576 (11-15 A_tr_TD.v:52, s10 there) *)
Lemma A_tr_TD_itail : frag_TD_itail_stmtA.
Proof.
  unfold frag_TD_itail_stmtA, A_TR_TDI, A_TR_TD1, A_TR_TDT.
  intros F SPE RNG k i m x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR fc V0 VB IR. unfold lregsA.
  zstep. zstep. zstep.
  match goal with |- context [Z_to_bv 64 (bv_swrap 32 ?e)] => rewrite (swrap32_id e) by lia | _ => idtac end.
  (* the statement allows V + 576 = 2^64 (then s9 = 0): the branch is decided by hand *)
  destruct (Z.eq_dec (i + 1) 16) as [E16|N16].
  - replace (V_A F + 192 + 24 * i + 24) with (V_A F + 576) by lia. rewrite bv_eqb_refl. cbn [negb].
    apply ExecF.evtF_done. replace (i + 1 <? 16) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (V_A F + 192 + 24 * (i + 1)) with (V_A F + 576) by lia. reflexivity.
  - destruct (bv_eqb (Z_to_bv 64 (V_A F + 192 + 24 * i + 24)) (Z_to_bv 64 (V_A F + 576))) eqn:K.
    + exfalso. unfold bv_eqb in K. apply Z.eqb_eq in K.
      rewrite (unsigned_lit (V_A F + 192 + 24 * i + 24)) in K by lia.
      destruct (Z.lt_ge_cases (V_A F + 576) (2^64)) as [LT|GE].
      * rewrite (unsigned_lit (V_A F + 576)) in K by lia. lia.
      * rewrite unsigned_lit_wrap in K. replace (V_A F + 576) with (2^64) in K by lia.
        rewrite Z_mod_same_full in K. lia.
    + cbn [negb]. apply ExecF.evtF_done. replace (i + 1 <? 16) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (V_A F + 192 + 24 * i + 24) with (V_A F + 192 + 24 * (i + 1)) by lia. reflexivity.
Qed.

(** target_run+0x60c4: addw a0,s3,-1 ; bltu s5,s3 with s5 = 1 (11-15 A_tr_TD.v:76, s9 there) *)
Lemma A_tr_TD_otail : frag_TD_otail_stmtA.
Proof.
  unfold frag_TD_otail_stmtA, A_TR_TDT, A_TR_TDO, A_TR_TD2I.
  intros F SPE RNG k m x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x28 x29 x30 x31 FR fc KR. unfold lregsA.
  zstep.
  match goal with |- context [Z_to_bv 64 (bv_swrap 32 ?e)] => rewrite (swrap32_id e) by lia | _ => idtac end.
  replace (k + -1) with (k - 1) by lia || idtac.
  zstep.
  destruct (Z.eq_dec k 1) as [E1|N1].
  - brF_f Br. clear Br. apply ExecF.evtF_done.
    replace (1 <? k) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
  - brF_t Br. clear Br. apply ExecF.evtF_done.
    replace (1 <? k) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

(** target_run+0x60cc: li s2,0 ; li s3,16 (11-15 A_tr_TD.v:94) *)
Lemma A_tr_TD2_head : frag_TD2_head_stmtA.
Proof.
  unfold frag_TD2_head_stmtA, A_TR_TD2I, A_TR_TD2. intros. unfold lregsA.
  zstep. zstep. apply ExecF.evtF_done. reflexivity.
Qed.

(** target_run+0x60e0: addw s2,s2,1 ; bne s2,s3 (11-15 A_tr_TD.v:100) *)
Lemma A_tr_TD2_tail : frag_TD2_tail_stmtA.
Proof.
  unfold frag_TD2_tail_stmtA, A_TR_TD2T, A_TR_TD2, A_TR_END.
  intros F SPE RNG i m x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x28 x29 x30 x31 FR fc IR. unfold lregsA.
  zstep.
  match goal with |- context [Z_to_bv 64 (bv_swrap 32 ?e)] => rewrite (swrap32_id e) by lia | _ => idtac end.
  zstep.
  destruct (Z.eq_dec (i + 1) 16) as [E16|N16].
  - brF_f Br. clear Br. apply ExecF.evtF_done.
    replace (i + 1 <? 16) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
  - brF_t Br. clear Br. apply ExecF.evtF_done.
    replace (i + 1 <? 16) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.
End TrTD.

(** ** The two bodies' raw walks (11-15 A_tr_TDB.v), up to Tr2/Sp/A_hclearA.dsl_hclear_segA, whose four exits they restate at
    target_run's registers. r2: V in s10 (11-15 s11), i / k / the handle pointer in s2 / s3 / s4, sp = s1 = ac_s1 F; the
    register file is ASpInv.lregsA. *)
Ltac retfixA := match goal with |- context [ret_pc ?r] => replace (ret_pc r) with r by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.

Section TrTDB.
  Context {rc : runConstT}.
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.

  (** dsl_hclear_segA's premises at V and target_run's sp (11-15 A_tr_TDB.v:39; r2: the image footprint by AddrA names) *)
  Definition hcl_pre (RNG : footprint) (m : word -> option byte) (SP V lo i : Z) (v : vmc) (kd p n : Z) : Prop :=
    VAT psegs m V v /\ vmc_wf v /\ V mod 8 = 0 /\ amem_rng V VSIZE /\ AddrA.img_hi <= V /\ mem_inv psegs m
    /\ 0 <= i < 16 /\ nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m /\ shz0 psegs m V VSIZE /\ A_hclearA.vhull_ok RNG m V
    /\ stk psegs m lo SP /\ ATOP <= lo /\ lo <= SP - 4128 /\ V + VSIZE <= lo /\ SP mod 16 = 0 /\ SP <= 2 ^ 47
    /\ stk_shz0 psegs m SP 4128
    /\ rng RNG lo (SP - lo) /\ rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) /\ rng RNG V VSIZE
    /\ rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)).

  (** the second loop's body target_run+0x60d4: mv a0,s10 ; mv a1,s2 ; jal dsl_hclear -> back at TD2T (11-15 A_tr_TDB.v:48) *)
  Lemma A_tr_TD2_step : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE lo i : Z) (v : vmc)
      (kd p n : Z) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x28 x29 x30 x31 : word),
    hcl_pre RNG m (ac_s1 F) (V_A F) lo i v kd p n ->
    (kd = 0 -> forall (m' : word -> option byte) (y10 y11 y12 y13 y14 : word),
       VAT psegs m' (V_A F) v ->
       munch [(V_A F + VH_OFF + 24 * i, V_A F + VH_OFF + 24 * i + 24); (ac_s1 F - 32, ac_s1 F)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' -> stk psegs m' lo (ac_s1 F) ->
       ExecF.evtF psegs RNG Q (MS (lregsA F SPE (Z_to_bv 64 A_TR_TD2T) x5 x6 x7 y10 y11 y12 y13 y14 x15 x16 x17
                                    (Z_to_bv 64 i) (Z_to_bv 64 16) x20 x28 x29 x30 x31)
                                FR (Z_to_bv 64 A_TR_TD2T) fc None m' (seg_rom psegs))) ->
    (kd <> 0 -> kd <> 3 -> kd <> 4 ->
     forall (m' : word -> option byte) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       A_hclearA.hclr_mem (V_A F) i (ac_s1 F) lo v m m' ->
       ExecF.evtF psegs RNG Q (MS (lregsA F SPE (Z_to_bv 64 A_TR_TD2T) y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17
                                    (Z_to_bv 64 i) (Z_to_bv 64 16) x20 y28 y29 y30 y31)
                                FR (Z_to_bv 64 A_TR_TD2T) fc None m' (seg_rom psegs))) ->
    (kd = 3 -> forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       A_hclearA.hclr_mem (V_A F) i (ac_s1 F) lo v m m' ->
       ExecF.evtF psegs RNG Q (MS (lregsA F SPE (Z_to_bv 64 A_TR_TD2T) y5 y6 y7 (Z_to_bv 64 p) y11 y12 y13 y14
                                    y15 y16 y17 (Z_to_bv 64 i) (Z_to_bv 64 16) x20 y28 y29 y30 y31)
                                FR (Z_to_bv 64 A_hclearA.A_DEFLATE_END) fc None m' (seg_rom psegs))) ->
    (kd = 4 -> forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       A_hclearA.hclr_mem (V_A F) i (ac_s1 F) lo v m m' ->
       ExecF.evtF psegs RNG Q (MS (lregsA F SPE (Z_to_bv 64 A_TR_TD2T) y5 y6 y7 (Z_to_bv 64 p) y11 y12 y13 y14
                                    y15 y16 y17 (Z_to_bv 64 i) (Z_to_bv 64 16) x20 y28 y29 y30 y31)
                                FR (Z_to_bv 64 A_hclearA.A_INFLATE_END) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 i) (Z_to_bv 64 16)
                                 x20 x28 x29 x30 x31)
                             FR (Z_to_bv 64 A_TR_TD2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PRE KA KB KC KD.
    destruct PRE as (V0 & WF & VA & VR & VI & MI & IR & NTH & RT & SZV & VHU & ST & LOA & LOS & VLO & SP16 & SP47 & SZS & FSTK & FIMG
                     & FV & FVS).
    unfold lregsA in *. unfold A_TR_TD2, A_TR_TD2T in *.
    (* mv a0,s10 ; mv a1,s2 ; jal dsl_hclear *)
    zstep. zstep. zstep.
    eapply (A_hclearA.dsl_hclear_segA MSETF Q RNG (V_A F) i (ac_s1 F) lo v kd p n m FR fc); try eassumption.
    - intros E0 m' y10 y11 y12 y13 y14 V' MU' WM' MI' ST'. retfixA. exact (KA E0 m' y10 y11 y12 y13 y14 V' MU' WM' MI' ST').
    - intros N0 N3 N4 m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. retfixA.
      exact (KB N0 N3 N4 m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM).
  Qed.

  (** the first loop's body target_run+0x60a4 for (k, i): lw a0,0(s4) ; bne a0,s3 -> TDI ; mv a0,s10 ; mv a1,s2 ;
      jal dsl_hclear -> back at TDI (11-15 A_tr_TDB.v:93) *)
  Lemma A_tr_TD1_step : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE lo k i : Z) (v : vmc)
      (kd p n : Z) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    hcl_pre RNG m (ac_s1 F) (V_A F) lo i v kd p n -> 1 <= k <= 64 ->
    (kd <> k -> forall y10 : word,
       ExecF.evtF psegs RNG Q (MS (lregsA F SPE x1 x5 x6 x7 y10 x11 x12 x13 x14 x15 x16 x17
                                    (Z_to_bv 64 i) (Z_to_bv 64 k) (Z_to_bv 64 (V_A F + 192 + 24 * i)) x28 x29 x30 x31)
                                FR (Z_to_bv 64 A_TR_TDI) fc None m (seg_rom psegs))) ->
    (kd = k -> k <> 3 -> k <> 4 ->
     forall (m' : word -> option byte) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       A_hclearA.hclr_mem (V_A F) i (ac_s1 F) lo v m m' ->
       ExecF.evtF psegs RNG Q (MS (lregsA F SPE (Z_to_bv 64 A_TR_TDI) y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17
                                    (Z_to_bv 64 i) (Z_to_bv 64 k) (Z_to_bv 64 (V_A F + 192 + 24 * i)) y28 y29 y30 y31)
                                FR (Z_to_bv 64 A_TR_TDI) fc None m' (seg_rom psegs))) ->
    (kd = k -> k = 3 -> forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       A_hclearA.hclr_mem (V_A F) i (ac_s1 F) lo v m m' ->
       ExecF.evtF psegs RNG Q (MS (lregsA F SPE (Z_to_bv 64 A_TR_TDI) y5 y6 y7 (Z_to_bv 64 p) y11 y12 y13 y14
                                    y15 y16 y17 (Z_to_bv 64 i) (Z_to_bv 64 k) (Z_to_bv 64 (V_A F + 192 + 24 * i)) y28 y29 y30 y31)
                                FR (Z_to_bv 64 A_hclearA.A_DEFLATE_END) fc None m' (seg_rom psegs))) ->
    (kd = k -> k = 4 -> forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       A_hclearA.hclr_mem (V_A F) i (ac_s1 F) lo v m m' ->
       ExecF.evtF psegs RNG Q (MS (lregsA F SPE (Z_to_bv 64 A_TR_TDI) y5 y6 y7 (Z_to_bv 64 p) y11 y12 y13 y14
                                    y15 y16 y17 (Z_to_bv 64 i) (Z_to_bv 64 k) (Z_to_bv 64 (V_A F + 192 + 24 * i)) y28 y29 y30 y31)
                                FR (Z_to_bv 64 A_hclearA.A_INFLATE_END) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                 (Z_to_bv 64 i) (Z_to_bv 64 k) (Z_to_bv 64 (V_A F + 192 + 24 * i)) x28 x29 x30 x31)
                             FR (Z_to_bv 64 A_TR_TD1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PRE KR KA KB KC KD.
    pose proof PRE as (V0 & WF & VA & VR & VI & MI & IR & NTH & RT & SZV & VHU & ST & LOA & LOS & VLO & SP16 & SP47 & SZS & FSTK
                       & FIMG & FV & FVS).
    unfold lregsA in *. unfold A_TR_TD1, A_TR_TDI in *. unfold VSIZE in VLO, FV.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    pose proof V0 as V1.
    apply (proj1 (VAT_hsplit psegs m (V_A F) v HL)) in V1. destruct V1 as (VLO1 & VH & VHI).
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegs m (V_A F + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
    rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE.
    remember (V_A F + 192 + 24 * i) as hA eqn:EhA.
    (* lw kind(i) ; bne kind,k -> TDI *)
    zstep. rewrite (sx32_small kd) by lia. zstep.
    destruct (Z.eq_dec kd k) as [EK|NK].
    2:{ brF_t Br. clear Br. subst hA. apply (KA NK). }
    brF_f Br. clear Br. subst kd.
    (* mv a0 = &V ; mv a1 = i ; jal dsl_hclear *)
    zstep. zstep. zstep. clear VLO1 VH1 VE VH2 VHI. subst hA.
    eapply (A_hclearA.dsl_hclear_segA MSETF Q RNG (V_A F) i (ac_s1 F) lo v k p n m FR fc); try eassumption.
    all: first
      [ (intros E0; exfalso; lia)
      | (intros _ N3 N4 m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM; retfixA;
         exact (KB eq_refl N3 N4 m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM))
      | (intros E3 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM;
         exact (KC eq_refl E3 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM))
      | (intros E4 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM;
         exact (KD eq_refl E4 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM)) ].
  Qed.
End TrTDB.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

Section FrTDA.
  Context {rc : runConstT}.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  (** A_hclearA's Section hypothesis (11-15 A_fr_TD.v:59) *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  (** ASpMach.arm_machA field lr_frameA (11-15 A_fr_TD.v:60 LR_FRAME) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  (** field lr_vmA (11-15 :66 LR_VM) *)
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  (** field gs_frameA (11-15 :68 GS_FRAME) *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  (** fields aci_fileA / aci_bufA (11-15 :73, :75) *)
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** fields lr_clearA, lr_kindsA, lr_hp_noneA (11-15 :77, :79, :85) *)
  Hypothesis LR_CLEAR : forall m d ps LA LBL i, librep m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
    librep m (hclr i d) (set_nthN i ps 0) LA LBL.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = DslZlib.K_DEF <-> exists z ds, h_p e = Some (DslZlib.ZO_def z ds))
    /\ (h_kind e = DslZlib.K_INF <-> exists z st, h_p e = Some (DslZlib.ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = DslZlib.K_RAW <-> exists bs, h_p e = Some (DslZlib.ZO_raw bs))
    /\ (h_kind e = DslZlib.K_ZBUF <-> exists bs, h_p e = Some (DslZlib.ZO_zbuf bs)).
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  (** fields am_kill_defA / am_kill_infA (11-15 :86, :88; r2 entries A_DEFLATE_END_M / A_INFLATE_END_M) *)
  Hypothesis AM_KILL_DEF : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (DslZlib.ZO_def z ds) ->
    kill_stmtA librep hp AI glob_shzA ASpMach.A_DEFLATE_END_M (zkill_def z ds) pv F i d.
  Hypothesis AM_KILL_INF : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (DslZlib.ZO_inf z st) ->
    kill_stmtA librep hp AI glob_shzA ASpMach.A_INFLATE_END_M (zkill_inf z st) pv F i d.
  #[local] Abbreviation MINV := (MemInvA librep hp AI glob_shzA).

  (** the frame predicate across a destructor (11-15 A_fr_TD.v:97) *)
  Lemma sprivXA_killA : forall F K SPE RNG (d : DS) st T sv m m' c SPV,
    spctx_okA F K SPE -> sprivXA F SPE T sv m -> presFA AI F (fun _ => False) m m' ->
    (forall a, SPV <= a < 2^47 -> m' (Mem.wa a) = m (Mem.wa a)) -> SPV <= ac_s1 F ->
    MemInvAc librep hp AI glob_shzA F RNG d st m' c ->
    sprivXA F SPE T sv m'.
  Proof.
    intros F K SPE RNG d st T sv m m' c SPV SP SPR PR KSP SPL MC.
    apply (MemInvAc_iff librep hp AI glob_shzA) in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & _).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK' & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (SPA' : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA' SPE16) as (TS' & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'. rewrite <- ES1 in TS'.
    unfold ARM_STACK_A in ALS.
    pose proof (div8_bounds (ac_fr F)).
    destruct (sprivXA_open _ _ _ _ _ SPR) as (X0 & hv0 & sn0 & sw0 & h20 & fsv0 & FSZ & AF0 & SR0 & AK0).
    eapply (sprivXA_close F SPE T X0 hv0 sn0 sw0 h20 fsv0 sv m' FSZ).
    - eapply aframeA_eqonA; [exact FSZ| exact AF0|]. intros a Ha. split.
      + apply KSP. lia.
      + intros _. destruct STK' as (_ & _ & S). exact (proj1 (S a ltac:(lia))).
    - eapply (sprestA_presFA AI F SPE sv fsv0 m m' SR0);
        [eapply presFA_weaken; [exact PR| intros a0' []]| exact FK5| exact FR32| | | exact A32| |];
        unfold amem_rng, SHB, HIGHMEM_LO, TR_STACK_A, A_TR_FRAME, ARM_STACK_A in *; lia.
    - eapply (afk_keepVA AI F m m' AOK); [eapply presFA_weaken; [exact PR| intros a0' []]| exact AK0].
  Qed.

  (** what dsl_hclear's clearing path leaves (11-15 A_fr_TD.v:130) *)
  Lemma hclr_windowA : forall F K SPE RNG (d : DS) st m m' T sv c LA LBL errv i,
    spctx_okA F K SPE -> MemInvAo librep hp AI glob_shzA F RNG d st m c LA LBL errv -> sprivXA F SPE T sv m -> 0 <= i < 16 ->
    A_hclearA.hclr_mem (V_A F) i (ac_s1 F) (ac_lo F) c m m' ->
    warmA F (A_hclearA.hclear_ws (V_A F + VH_OFF + 24 * i) (ac_s1 F)) []
    /\ stk_shz0 psegs m' (ac_sp F) ARM_STACK_A /\ stdout_file m' (psa_so st) /\ scratch_okA m' d LA
    /\ sprivXA F SPE T sv m' /\ presFA AI F (winFA F SPE) m m'
    /\ stk psegs m' (ac_lo F) (ac_sp F).
  Proof.
    intros F K SPE RNG d st m m' T sv c LA LBL errv i SP MO SPR IR (V' & MU & WM & MI' & ST' & SZ4).
    pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF3b & _).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                      & SZ0 & SW & SHZV & GLOB & VHU & PENA).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'. rewrite <- ES1 in TS.
    assert (TSR : SPE - 720 <= ac_s1 F <= SPE - 704) by lia. clear TS.
    assert (VF : 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF in *; lia).
    unfold ARM_STACK_A in ALS.
    pose proof (div8_bounds (ac_s1 F - 4128)) as D8a. pose proof (div8_bounds (ac_s1 F)) as D8b.
    pose proof (div8_bounds (ac_sp F)) as D8c. pose proof (div8_bounds (ac_lo F + 4096)) as D8d.
    assert (N4 : Z.of_nat (nshz (ac_s1 F - 4128) 4096) = 512)
      by (rewrite nshz_val by lia; Z.div_mod_to_equations; lia).
    set (W := A_hclearA.hclear_ws (V_A F + VH_OFF + 24 * i) (ac_s1 F)) in MU |- *.
    assert (HWS1 : win_vss1 F (ac_s1 F - 4128) W).
    { subst W. unfold A_hclearA.hclear_ws, win_vss1. rewrite N4.
      constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd].
      - left. unfold VH_OFF, V_A, A_V_OFF, A_V_SIZE in *. lia.
      - right. left. lia.
      - right. right. rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (WA : warmA F W []).
    { subst W. unfold A_hclearA.hclear_ws, warmA, warmGA. rewrite N4.
      constructor; [| constructor; [| constructor; [| constructor]]]; unfold warm_bodyA, warm_baseA; cbn [fst snd].
      - right. right. left. unfold VH_OFF, V_A, A_V_OFF, A_V_SIZE in *. lia.
      - left. lia.
      - right. left. rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (DJW : forall A k, 0 <= k -> (A + k <= V_A F \/ V_A F + A_V_SIZE <= A) -> A + k <= ac_s1 F - 4128 ->
                    (A + k <= SHB \/ HIGHMEM_LO <= A) -> disjoint_from W A k).
    { intros A k K0 D1 D2 D3. subst W. unfold A_hclearA.hclear_ws. cbn [disjoint_from]. rewrite N4.
      rewrite !shadow_of_div. unfold VH_OFF, V_A, A_V_OFF, A_V_SIZE, amem_rng, SHB, HIGHMEM_LO in *.
      (*      2.97 s u in the full context; lia sees only the window's facts *)
      clear - K0 D1 D2 D3 IR TSR VF ALS AL AH AB47 AAB ALO SPE16 LOS ESP ES1 D8a D8b TOP SAB SP0 VIM A32 FR32. repeat split; lia. }
    split; [exact WA|].
    split.
    { eapply (stk_shz0_join3 W m m' (ac_sp F) (ac_s1 F) 4128);
        [lia| reflexivity| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia| lia| unfold ARM_STACK_A; lia
        | unfold ARM_STACK_A; lia| lia| exact SZ0| exact MU| | | exact SZ4].
      - subst W. unfold A_hclearA.hclear_ws. cbn [disjoint_from]. rewrite N4.
        rewrite nshz_val by (unfold ARM_STACK_A; lia). rewrite !shadow_of_div.
        unfold VH_OFF, V_A, A_V_OFF, A_V_SIZE, amem_rng, SHB, HIGHMEM_LO, ARM_STACK_A in *.
        repeat split; Z.div_mod_to_equations; lia.
      - subst W. unfold A_hclearA.hclear_ws. cbn [disjoint_from]. rewrite N4.
        rewrite nshz_val by (unfold HIGHMEM_LO in *; lia). rewrite !shadow_of_div.
        unfold VH_OFF, V_A, A_V_OFF, A_V_SIZE, amem_rng, SHB, HIGHMEM_LO in *.
        repeat split; Z.div_mod_to_equations; lia. }
    split.
    { eapply stdout_file_munchA; [exact SO| exact MU| apply DJW| apply DJW]; unfold V_A, A_V_OFF, A_V_SIZE, SHB in *; lia. }
    split.
    { eapply scratch_okA_munchD; [exact SCR| reflexivity| exact MU| apply DJW; unfold V_A, A_V_OFF, A_V_SIZE, SHB in *; lia..|].
      intros b Hb. assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (V_apart_blk AI F RNG st LA LBL m HP (actx_okA_site F AOK) b HbL) as VB.
      pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F LA LBL m b HP HbL) as (BK & B1 & BR).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
      apply DJW; unfold SHB, HIGHMEM_LO in *; lia. }
    split.
    { destruct SPR as ((X1 & hv1 & sn1 & sw1 & h21 & SPR0) & AK1). split.
      - exists X1, hv1, sn1, sw1, h21.
        eapply (sprivA_munchVSS F SPE T X1 hv1 sn1 sw1 h21 sv m m' W (ac_s1 F - 4128));
          [exact SPR0| exact MU| exact WM| exact HWS1| | | | | | exact ESP| |];
          unfold amem_rng, SHB, HIGHMEM_LO, TR_STACK_A, A_TR_FRAME, ARM_STACK_A in *; lia.
      - eapply (afkA_munchVSS F m m' W (ac_s1 F - 4128) AK1 MU WM HWS1);
          unfold amem_rng, SHB, HIGHMEM_LO, TR_STACK_A, A_TR_FRAME, ARM_STACK_A in *; lia. }
    split.
    { eapply presFA_weaken; [exact (presF_armA AI F RNG st LA LBL m m' _ _ HP (actx_okA_site F AOK) MU WM WA SI)|].
      intros a Ha. unfold winFA. right. unfold winVA, V_A, A_V_OFF, A_V_SIZE in Ha.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048. lia. }
    eapply (stk_frame_upA F (ac_s1 F - 4128) W m m' STK ST' MU WM HWS1);
      unfold V_A, A_V_OFF, A_V_SIZE, amem_rng, SHB, HIGHMEM_LO in *; lia.
  Qed.

  (** the opened invariant and the context facts every body uses (11-15 A_fr_TD.v:223) *)
  #[local] Ltac td_open SP FP MO :=
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VHU & PENA);
    pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & _);
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF3b & _);
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9);
    pose proof (@ATOP_lo _) as AL; pose proof (@ATOP_hi _) as AH;
    pose proof (FKA _ FK5) as FKF;
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF;
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.

  (** dsl_hclear_segA's premises at target_run's sp = s1, from the opened invariant (11-15 A_fr_TD.v:238) *)
  Lemma td_hcl_preA : forall F K SPE RNG (d : DS) st m c LA LBL errv i kd p n,
    spctx_okA F K SPE -> fpA F RNG -> MemInvAo librep hp AI glob_shzA F RNG d st m c LA LBL errv -> 0 <= i < 16 ->
    nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) ->
    hcl_pre RNG m (ac_s1 F) (V_A F) (ac_lo F) i c kd p n.
  Proof.
    intros F K SPE RNG d st m c LA LBL errv i kd p n SP FP MO IR NTH. td_open SP FP MO.
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'. rewrite <- ES1 in TS.
    assert (TSR : SPE - 720 <= ac_s1 F <= SPE - 704) by lia. clear TS.
    unfold ARM_STACK_A in ALS.
    pose proof (minv_wfcA librep hp AI glob_shzA _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    split; [exact V|]. split; [exact WFC|]. split; [unfold V_A, A_V_OFF; Z.div_mod_to_equations; lia|].
    split; [exact RV|]. split; [exact VIM|]. split; [exact MEMI|]. split; [lia|]. split; [exact NTH|].
    split; [exact RTC|]. split; [exact SHZV|]. split; [exact VHU|].
    split; [destruct STK as (K0 & K1 & K2); split; [exact K0|]; split; [lia|]; intros a Ha; apply K2; lia|].
    split; [lia|]. split; [lia|].
    split; [unfold V_A, A_V_OFF, VSIZE in *; lia|]. split; [Z.div_mod_to_equations; lia|]. split; [lia|].
    split; [unfold stk_shz0 in *; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0];
            unfold ARM_STACK_A; first [lia | Z.div_mod_to_equations; lia]|].
    split; [eapply ExecF.rng_sub'; [exact FP1| lia]|]. split; [eapply ExecF.rng_sub'; [exact FP3| lia]|].
    split; [exact FP6| exact FP7].
  Qed.
  (** the destructor exits of both bodies, once (11-15 A_fr_TD.v:328-361 / :362-395 / :462-498 / :499-535, which repeat it four
      times): from the kill contract at the exit of dsl_hclear_segA back to [ret] at target_run's return pc *)
  #[local] Ltac td_kill_exit KS RET SP SPR' PR' FP MK DINV AOK FRM :=
    eapply ImplAKit.implMDA_mono;
    [ eapply (KS _ _); [exact (actx_okA_site _ AOK)| exact FP| exact MK| exact DINV
                       | rewrite unsigned_lit by lia; unfold KILL_STACK_A, ARM_STACK_A; lia
                       | rewrite unsigned_lit by lia; Z.div_mod_to_equations; lia
                       | reflexivity| reflexivity| rewrite unsigned_lit by (unfold RET; lia); reflexivity
                       | reflexivity| exact FRM]
    | idtac ].

  Lemma frag_TD2_body_proofA : frag_TD2_body_stmtA zkill_def zkill_inf librep hp AI glob_shzA.
  Proof.
    unfold frag_TD2_body_stmtA.
    intros F K SPE RNG d st m T sv i x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR DC DINV IR FRM.
    destruct MI as (c & MC). apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    td_open SP FP MO.
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'. rewrite <- ES1 in TS.
    assert (TSR : SPE - 720 <= ac_s1 F <= SPE - 704) by lia. clear TS.
    unfold ARM_STACK_A in ALS.
    pose proof (minv_wfcA librep hp AI glob_shzA _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    destruct (slot_factsA librep hp LR_KINDS F d c m _ _ LBL i REL WF LR IR)
      as (kd & p & n & NTH & EKD & HPP & PR & EN & KD & KI & K0 & KDR).
    assert (L16 : (Z.to_nat i < length (mv_h c))%nat) by (pose proof (wf_h_len c WFC) as HL16; unfold NHANDLES in HL16; lia).
    set (e0 := nthN (Z.to_N i) (d_h d) h_empty) in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.dsl_hclear, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.handle_at.
    apply implMDA_pure_bindA. cbn [fst snd]. fold e0. rewrite <- EKD.
    apply A_zallocA.implMDA_prefix.
    apply (A_tr_TD2_step MSETF RNG _ F SPE (ac_lo F) i c kd p n m FR fc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x28 x29 x30 x31).
    - exact (td_hcl_preA F K SPE RNG d st m c LA LBL errv i kd p n SP FP MO IR NTH).
    - (* exit A: an empty slot: nothing happens but the frame *)
      intros K00 m' y10 y11 y12 y13 y14 V' MU' WM' MI' ST'. apply ExecF.evtF_done.
      rewrite (proj2 (Z.eqb_eq _ _) K00). apply A_zallocA.implMDA_retD. apply ExecF.evtF_done.
      assert (HWV : win_vs1 F (ac_s1 F - 32) [(V_A F + VH_OFF + 24 * i, V_A F + VH_OFF + 24 * i + 24); (ac_s1 F - 32, ac_s1 F)]).
      { constructor; [left; cbn; unfold VH_OFF, V_A, A_V_OFF, A_V_SIZE; lia| constructor; [right; cbn; lia| constructor]]. }
      destruct (frag_closeA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d d st m m' T sv c c LA LBL
                  errv _ (ac_s1 F - 32) SP MO SPR MU' WM' MI' ST' HWV ltac:(lia) ltac:(lia) V' REL WF
                  eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as (MI2 & SPR2 & PR2).
      split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_refl|].
      exists (Z_to_bv 64 A_TR_TD2T), x5, x6, x7, y10, y11, y12, y13, y14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m'.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact MI2|]. split; [exact SPR2|]. split; [exact PR2|].
      split; [exact DINV|].
      unfold hclear_relA. left. split; [| reflexivity].
      pose proof (vw_h_len _ WF) as HL16.
      pose proof (proj1 (Forall_forall _ _) (di_h0 _ DINV) e0
                    ltac:(subst e0; rewrite nthN_nth; apply nth_In; rewrite Z_nat_NA by lia; lia)) as H00.
      apply H00. rewrite <- EKD. exact K00.
    - (* exit B: a kind without destructor: the slot cleared *)
      intros N0 N3 N4 m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. apply ExecF.evtF_done.
      rewrite (proj2 (Z.eqb_neq kd 0) N0). apply A_tr_closeA.implMDA_modify_bindA. unfold z_killD.
      assert (NLP : lib_payload (h_p e0) = false).
      { destruct (h_p e0) as [[bs|bs|z ds|z st0]|] eqn:EP; try reflexivity; exfalso.
        - apply N3. apply (proj2 KD). exists z, ds. reflexivity.
        - apply N4. apply (proj2 KI). exists z, st0. reflexivity. }
      pose proof (hclr_windowA F K SPE RNG d st m m' T sv c LA LBL errv i SP MO SPR IR HM)
        as (WA & SZ' & SO' & SCR' & SPR' & PR' & STKF).
      destruct HM as (V' & MU' & WM' & MI' & ST' & SZ4).
      assert (MINV' : MemInvAc librep hp AI glob_shzA F RNG (hclr (Z.to_N i) d) st m'
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_h c (A_hclearA.hclear_list (mv_h c) (Z.to_nat i)))).
      { eapply minv_clear_closeA; try eassumption.
        - eapply vm_rel_hclrA; try eassumption; lia.
        - reflexivity.
        - rewrite pws_hclearA by exact L16. rewrite set_nthN_set_nth, Z_nat_NA by lia. reflexivity. }
      destruct (h_p e0) as [[bs|bs|z ds|z st0]|] eqn:EP; try discriminate NLP.
      all: apply A_zallocA.implMDA_retD; apply ExecF.evtF_done.
      all: split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_refl|].
      all: exists (Z_to_bv 64 A_TR_TD2T), y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR, fc, m'.
      all: split; [reflexivity|]; split; [exact FRM|]; split; [eexists; exact MINV'|].
      all: split; [exact SPR'|]; split; [exact PR'|]; split; [apply dinv_clear_slotA; exact DINV|].
      all: unfold hclear_relA; right; split; [subst e0; rewrite <- EKD; lia| constructor; [reflexivity| apply incl_refl]].
    - (* exit C: K_DEF: deflateEnd by am_kill_defA *)
      intros E3 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. apply ExecF.evtF_done.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply A_tr_closeA.implMDA_modify_bindA. unfold z_killD.
      destruct (proj1 KD ltac:(unfold DslZlib.K_DEF; lia)) as (z & ds & EP). rewrite EP.
      pose proof (hclr_windowA F K SPE RNG d st m m' T sv c LA LBL errv i SP MO SPR IR HM)
        as (WA & SZ' & SO' & SCR' & SPR' & PR' & STKF).
      destruct HM as (V' & MU' & WM' & MI' & ST' & SZ4).
      assert (MK : MemInvKcA librep hp AI glob_shzA F RNG (Z.to_N i) p d st m'
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_h c (A_hclearA.hclear_list (mv_h c) (Z.to_nat i))) LA LBL).
      { eapply minvK_closeA; try eassumption.
        - eapply vm_rel_hclrA; try eassumption; lia.
        - reflexivity.
        - eapply pws_hclear_restoreA; [exact NTH| lia]. }
      pose proof (AM_KILL_DEF F d (Z.to_N i) z ds p EP) as KS. unfold kill_stmtA in KS.
      td_kill_exit KS A_TR_TD2T SP SPR' PR' FP MK DINV AOK FRM.
      cbv beta. intros [[] d'] st' RNG' ms' (LE & PO). unfold kill_postA in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2
                      & PR2 & PA2 & STK2 & DINV' & KF & WMk).
      split; [exact LE|].
      exists (Z_to_bv 64 A_TR_TD2T), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
      replace (ret_pc (Z_to_bv 64 A_TR_TD2T)) with (Z_to_bv 64 A_TR_TD2T)
        by (symmetry; apply ret_pc_even; [unfold A_TR_TD2T; lia| reflexivity]).
      split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
      split.
      { rewrite (unsigned_lit (ac_s1 F)) in STK2 by lia.
        exact (sprivXA_killA F K SPE RNG' d' st' T sv m' m'' _ (ac_s1 F) SP SPR' PR2 STK2 ltac:(lia) MI2). }
      split; [eapply presFA_trans; [exact PR'| eapply presFA_weaken; [exact PR2| intros a0' []]]|].
      split; [exact DINV'|].
      unfold hclear_relA. right. split; [subst e0; rewrite <- EKD; lia| exact KF].
    - (* exit D: K_INF: inflateEnd by am_kill_infA *)
      intros E4 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. apply ExecF.evtF_done.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply A_tr_closeA.implMDA_modify_bindA. unfold z_killD.
      destruct (proj1 KI ltac:(unfold DslZlib.K_INF; lia)) as (z & st0 & EP). rewrite EP.
      pose proof (hclr_windowA F K SPE RNG d st m m' T sv c LA LBL errv i SP MO SPR IR HM)
        as (WA & SZ' & SO' & SCR' & SPR' & PR' & STKF).
      destruct HM as (V' & MU' & WM' & MI' & ST' & SZ4).
      assert (MK : MemInvKcA librep hp AI glob_shzA F RNG (Z.to_N i) p d st m'
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_h c (A_hclearA.hclear_list (mv_h c) (Z.to_nat i))) LA LBL).
      { eapply minvK_closeA; try eassumption.
        - eapply vm_rel_hclrA; try eassumption; lia.
        - reflexivity.
        - eapply pws_hclear_restoreA; [exact NTH| lia]. }
      pose proof (AM_KILL_INF F d (Z.to_N i) z st0 p EP) as KS. unfold kill_stmtA in KS.
      td_kill_exit KS A_TR_TD2T SP SPR' PR' FP MK DINV AOK FRM.
      cbv beta. intros [[] d'] st' RNG' ms' (LE & PO). unfold kill_postA in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2
                      & PR2 & PA2 & STK2 & DINV' & KF & WMk).
      split; [exact LE|].
      exists (Z_to_bv 64 A_TR_TD2T), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
      replace (ret_pc (Z_to_bv 64 A_TR_TD2T)) with (Z_to_bv 64 A_TR_TD2T)
        by (symmetry; apply ret_pc_even; [unfold A_TR_TD2T; lia| reflexivity]).
      split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
      split.
      { rewrite (unsigned_lit (ac_s1 F)) in STK2 by lia.
        exact (sprivXA_killA F K SPE RNG' d' st' T sv m' m'' _ (ac_s1 F) SP SPR' PR2 STK2 ltac:(lia) MI2). }
      split; [eapply presFA_trans; [exact PR'| eapply presFA_weaken; [exact PR2| intros a0' []]]|].
      split; [exact DINV'|].
      unfold hclear_relA. right. split; [subst e0; rewrite <- EKD; lia| exact KF].
  Qed.
  Lemma frag_TD1_body_proofA : frag_TD1_body_stmtA zkill_def zkill_inf librep hp AI glob_shzA.
  Proof.
    unfold frag_TD1_body_stmtA.
    intros F K SPE RNG d st m T sv k i x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR fc
      SP FP MI SPR DC DINV KR IR FRM.
    pose proof MI as MI0.
    destruct MI as (c & MC). apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    td_open SP FP MO.
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'. rewrite <- ES1 in TS.
    assert (TSR : SPE - 720 <= ac_s1 F <= SPE - 704) by lia. clear TS.
    unfold ARM_STACK_A in ALS.
    pose proof (minv_wfcA librep hp AI glob_shzA _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    destruct (slot_factsA librep hp LR_KINDS F d c m _ _ LBL i REL WF LR IR)
      as (kd & p & n & NTH & EKD & HPP & PR & EN & KD & KI & K0 & KDR).
    assert (L16 : (Z.to_nat i < length (mv_h c))%nat) by (pose proof (wf_h_len c WFC) as HL16; unfold NHANDLES in HL16; lia).
    set (e0 := nthN (Z.to_N i) (d_h d) h_empty) in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.handle_at. apply implMDA_pure_bindA. cbn [fst snd]. fold e0. rewrite <- EKD.
    apply A_zallocA.implMDA_prefix.
    apply (A_tr_TD1_step MSETF RNG _ F SPE (ac_lo F) k i c kd p n m FR fc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31).
    - exact (td_hcl_preA F K SPE RNG d st m c LA LBL errv i kd p n SP FP MO IR NTH).
    - exact KR.
    - (* exit A: another kind: nothing happens *)
      intros NK y10. apply ExecF.evtF_done.
      rewrite (proj2 (Z.eqb_neq _ _) NK). apply A_zallocA.implMDA_retD. apply ExecF.evtF_done.
      split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_refl|].
      exists x1, x5, x6, x7, y10, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact MI0|]. split; [exact SPR|]. split; [apply presFA_refl|].
      split; [exact DINV|].
      unfold td1_relA. fold e0. rewrite <- EKD, (proj2 (Z.eqb_neq _ _) NK). reflexivity.
    - (* exit B: the kind, without destructor: the slot cleared *)
      intros EK N3 N4 m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. apply ExecF.evtF_done.
      rewrite (proj2 (Z.eqb_eq _ _) EK).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.dsl_hclear, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.handle_at.
      apply implMDA_pure_bindA. cbn [fst snd]. fold e0. rewrite <- EKD.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply A_tr_closeA.implMDA_modify_bindA. unfold z_killD.
      assert (NLP : lib_payload (h_p e0) = false).
      { destruct (h_p e0) as [[bs|bs|z ds|z st0]|] eqn:EP; try reflexivity; exfalso.
        - apply N3. rewrite <- EK. apply (proj2 KD). exists z, ds. reflexivity.
        - apply N4. rewrite <- EK. apply (proj2 KI). exists z, st0. reflexivity. }
      pose proof (hclr_windowA F K SPE RNG d st m m' T sv c LA LBL errv i SP MO SPR IR HM)
        as (WA & SZ' & SO' & SCR' & SPR' & PR' & STKF).
      destruct HM as (V' & MU' & WM' & MI' & ST' & SZ4).
      assert (MINV' : MemInvAc librep hp AI glob_shzA F RNG (hclr (Z.to_N i) d) st m'
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_h c (A_hclearA.hclear_list (mv_h c) (Z.to_nat i)))).
      { eapply minv_clear_closeA; try eassumption.
        - eapply vm_rel_hclrA; try eassumption; lia.
        - reflexivity.
        - rewrite pws_hclearA by exact L16. rewrite set_nthN_set_nth, Z_nat_NA by lia. reflexivity. }
      destruct (h_p e0) as [[bs|bs|z ds|z st0]|] eqn:EP; try discriminate NLP.
      all: apply A_zallocA.implMDA_retD; apply ExecF.evtF_done.
      all: split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_refl|].
      all: exists (Z_to_bv 64 A_TR_TDI), y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR, fc, m'.
      all: split; [reflexivity|]; split; [exact FRM|]; split; [eexists; exact MINV'|].
      all: split; [exact SPR'|]; split; [exact PR'|]; split; [apply dinv_clear_slotA; exact DINV|].
      all: unfold td1_relA; fold e0; rewrite <- EKD, (proj2 (Z.eqb_eq _ _) EK).
      all: unfold hclear_relA; right; split; [subst e0; rewrite <- EKD; lia| constructor; [reflexivity| apply incl_refl]].
    - (* exit C: K_DEF: deflateEnd by am_kill_defA *)
      intros EK E3 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. apply ExecF.evtF_done.
      rewrite (proj2 (Z.eqb_eq _ _) EK).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.dsl_hclear, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.handle_at.
      apply implMDA_pure_bindA. cbn [fst snd]. fold e0. rewrite <- EKD.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply A_tr_closeA.implMDA_modify_bindA. unfold z_killD.
      destruct (proj1 KD ltac:(unfold DslZlib.K_DEF; lia)) as (z & ds & EP). rewrite EP.
      pose proof (hclr_windowA F K SPE RNG d st m m' T sv c LA LBL errv i SP MO SPR IR HM)
        as (WA & SZ' & SO' & SCR' & SPR' & PR' & STKF).
      destruct HM as (V' & MU' & WM' & MI' & ST' & SZ4).
      assert (MK : MemInvKcA librep hp AI glob_shzA F RNG (Z.to_N i) p d st m'
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_h c (A_hclearA.hclear_list (mv_h c) (Z.to_nat i))) LA LBL).
      { eapply minvK_closeA; try eassumption.
        - eapply vm_rel_hclrA; try eassumption; lia.
        - reflexivity.
        - eapply pws_hclear_restoreA; [exact NTH| lia]. }
      pose proof (AM_KILL_DEF F d (Z.to_N i) z ds p EP) as KS. unfold kill_stmtA in KS.
      td_kill_exit KS A_TR_TDI SP SPR' PR' FP MK DINV AOK FRM.
      cbv beta. intros [[] d'] st' RNG' ms' (LE & PO). unfold kill_postA in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2
                      & PR2 & PA2 & STK2 & DINV' & KF & WMk).
      split; [exact LE|].
      exists (Z_to_bv 64 A_TR_TDI), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
      replace (ret_pc (Z_to_bv 64 A_TR_TDI)) with (Z_to_bv 64 A_TR_TDI)
        by (symmetry; apply ret_pc_even; [unfold A_TR_TDI; lia| reflexivity]).
      split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
      split.
      { rewrite (unsigned_lit (ac_s1 F)) in STK2 by lia.
        exact (sprivXA_killA F K SPE RNG' d' st' T sv m' m'' _ (ac_s1 F) SP SPR' PR2 STK2 ltac:(lia) MI2). }
      split; [eapply presFA_trans; [exact PR'| eapply presFA_weaken; [exact PR2| intros a0' []]]|].
      split; [exact DINV'|].
      unfold td1_relA. fold e0. rewrite <- EKD, (proj2 (Z.eqb_eq _ _) EK).
      unfold hclear_relA. right. split; [subst e0; rewrite <- EKD; lia| exact KF].
    - (* exit D: K_INF: inflateEnd by am_kill_infA *)
      intros EK E4 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. apply ExecF.evtF_done.
      rewrite (proj2 (Z.eqb_eq _ _) EK).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.dsl_hclear, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.handle_at.
      apply implMDA_pure_bindA. cbn [fst snd]. fold e0. rewrite <- EKD.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply A_tr_closeA.implMDA_modify_bindA. unfold z_killD.
      destruct (proj1 KI ltac:(unfold DslZlib.K_INF; lia)) as (z & st0 & EP). rewrite EP.
      pose proof (hclr_windowA F K SPE RNG d st m m' T sv c LA LBL errv i SP MO SPR IR HM)
        as (WA & SZ' & SO' & SCR' & SPR' & PR' & STKF).
      destruct HM as (V' & MU' & WM' & MI' & ST' & SZ4).
      assert (MK : MemInvKcA librep hp AI glob_shzA F RNG (Z.to_N i) p d st m'
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_h c (A_hclearA.hclear_list (mv_h c) (Z.to_nat i))) LA LBL).
      { eapply minvK_closeA; try eassumption.
        - eapply vm_rel_hclrA; try eassumption; lia.
        - reflexivity.
        - eapply pws_hclear_restoreA; [exact NTH| lia]. }
      pose proof (AM_KILL_INF F d (Z.to_N i) z st0 p EP) as KS. unfold kill_stmtA in KS.
      td_kill_exit KS A_TR_TDI SP SPR' PR' FP MK DINV AOK FRM.
      cbv beta. intros [[] d'] st' RNG' ms' (LE & PO). unfold kill_postA in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2
                      & PR2 & PA2 & STK2 & DINV' & KF & WMk).
      split; [exact LE|].
      exists (Z_to_bv 64 A_TR_TDI), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
      replace (ret_pc (Z_to_bv 64 A_TR_TDI)) with (Z_to_bv 64 A_TR_TDI)
        by (symmetry; apply ret_pc_even; [unfold A_TR_TDI; lia| reflexivity]).
      split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
      split.
      { rewrite (unsigned_lit (ac_s1 F)) in STK2 by lia.
        exact (sprivXA_killA F K SPE RNG' d' st' T sv m' m'' _ (ac_s1 F) SP SPR' PR2 STK2 ltac:(lia) MI2). }
      split; [eapply presFA_trans; [exact PR'| eapply presFA_weaken; [exact PR2| intros a0' []]]|].
      split; [exact DINV'|].
      unfold td1_relA. fold e0. rewrite <- EKD, (proj2 (Z.eqb_eq _ _) EK).
      unfold hclear_relA. right. split; [subst e0; rewrite <- EKD; lia| exact KF].
  Qed.

  (** THE SEGMENT: the eight teardown fragments of row A_S08_TD *)
  Theorem A_S08_TD_segment :
    frag_TD_head_stmtA /\ frag_TD_ohead_stmtA
    /\ frag_TD1_body_stmtA zkill_def zkill_inf librep hp AI glob_shzA /\ frag_TD_itail_stmtA /\ frag_TD_otail_stmtA
    /\ frag_TD2_head_stmtA /\ frag_TD2_body_stmtA zkill_def zkill_inf librep hp AI glob_shzA /\ frag_TD2_tail_stmtA.
  Proof.
    split; [exact A_tr_TD_head|]. split; [exact A_tr_TD_ohead|]. split; [exact frag_TD1_body_proofA|].
    split; [exact A_tr_TD_itail|]. split; [exact A_tr_TD_otail|]. split; [exact A_tr_TD2_head|].
    split; [exact frag_TD2_body_proofA| exact A_tr_TD2_tail].
  Qed.
End FrTDA.

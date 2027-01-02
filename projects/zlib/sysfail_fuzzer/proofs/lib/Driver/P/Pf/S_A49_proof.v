(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS GzqS GzqM GzqLeaf SysState ZHooksS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP TrampSysStmt TrampSysStmtS SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGz4951S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model P_aflag PA_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts GzRunNoWf GzCompRunNoWf GzErrorS GzErrorRun GzWrite_m GzWriteRun
     GzFlushM GzGrowS GzGrowW_proof GzBoundS GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzWrErrno.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitErrnoP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzqStmtPS GzCallP GzCallConcP SchedRepS ZliftSRefileP ZliftSExitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP GzHinvRewindP GzSeekPS GzFlushPS GzFlushPS5K.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzArmCallP GzArmCallPf GzRefileMachS HStoreKitS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzInHeapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsCFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP GzqLocalsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From Stdlib Require Import Permutation.
From stdpp Require base.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzqArmLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS hget0_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_Agzq_walk S_Agzq_walk2 S_A49_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A49.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
Definition FMT_gz_flushS : list Z := str "gz_flush fl=%d rc=%d err=%d" ++ [10; 0].
Definition fl_lineS (f r e : Z) : list Z := s"gz_flush fl=" ++ sdecZ f ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ e ++ nl.
Lemma line_gz_flushS : forall f r e, -2^31 <= f < 2^31 -> -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 ->
  renders FMT_gz_flushS [PA_i f; PA_i r; PA_i e] (fl_lineS f r e).
Proof. intros f r e R1 R2 R3. unfold FMT_gz_flushS, fl_lineS, nl. pp_line. Qed.
Lemma fl_lineS_len : forall f r e, 1 <= zlength (fl_lineS f r e) <= 239.
Proof.
  intros f r e. unfold fl_lineS, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length f) as L1. pose proof (PA_model.sdecZ_length r) as L2.
  pose proof (PA_model.sdecZ_length e) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (sdecZ f). generalize dependent (sdecZ r). generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma fl_lineS_bytes : forall f r e, Forall (fun ch => 0 <= ch < 256) (fl_lineS f r e).
Proof.
  intros. unfold fl_lineS, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

 
 
 
 
Lemma u8_model49 : forall (d : DS) c, mv_pc c = d_pc d -> mv_frame_end c = d_fe d ->
  Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  P_aflag.u8_val c (to_bytes (d_prog d)) = (if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d)).
Proof.
  intros d c E1 E2 BY P0. unfold P_aflag.u8_val. rewrite E1, E2.
  destruct (Z.ltb_spec (d_pc d) (d_fe d)) as [LT|GE].
  - rewrite (proj2 (Z.leb_gt (d_fe d) (d_pc d)) LT). apply PA_fr_lib.zbyte_at_to_bytes; assumption.
  - rewrite (proj2 (Z.leb_le (d_fe d) (d_pc d)) GE). reflexivity.
Qed.
Lemma u8_pc_model49 : forall (d : DS) c, mv_pc c = d_pc d -> mv_frame_end c = d_fe d ->
  P_aflag.u8_pc c = (if d_fe d <=? d_pc d then d_pc d else d_pc d + 1).
Proof.
  intros d c E1 E2. unfold P_aflag.u8_pc. rewrite E1, E2.
  destruct (Z.ltb_spec (d_pc d) (d_fe d)) as [LT|GE];
    [rewrite (proj2 (Z.leb_gt (d_fe d) (d_pc d)) LT)| rewrite (proj2 (Z.leb_le (d_fe d) (d_pc d)) GE)]; reflexivity.
Qed.
Lemma sd_pc_same49 : forall (d : DS), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma sd_pc_pcfe49 : forall (d : DS) x, d_pc (sd_pc d x) = x /\ d_fe (sd_pc d x) = d_fe d /\ d_op_off (sd_pc d x) = d_op_off d.
Proof. intros d x. destruct d. split; [reflexivity| split; reflexivity]. Qed.
Lemma vm_rel_sd_pc49 : forall hp PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
Proof. intros hp PAY CFG d c x R. destruct d. unfold vm_rel in *. cbn in *. tauto. Qed.
Lemma vm_wf_sd_pc49 : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma dinv_sd_pc49 : forall (d : DS) x, dinv d -> d_op_off d <= x <= d_fe d -> dinv (sd_pc d x).
Proof.
  intros d x DI R. pose proof (vm_wf_sd_pc49 d x (di_wf d DI) R) as W'.
  destruct d. destruct DI. constructor; cbn in *; assumption.
Qed.
Lemma dinv_sd_pcW49 : forall (d : DS) x, dinv d -> vm_wf (sd_pc d x) -> dinv (sd_pc d x).
Proof. intros d x DI W'. destruct d. destruct DI. constructor; cbn in *; assumption. Qed.

 
Local Lemma stk_store4_49 : forall (m m' : word -> option byte) lo hi q w, stk psegsS m lo hi -> munch [(q, q + 4)] m m' ->
  wmono psegsS m m' -> rw_cells psegsS m' q [C4 w] -> 0 <= q -> stk psegsS m' lo hi.
Proof.
  intros m m' lo hi q w (L0 & H0 & HS) MU WM [[_ HB] _] Q0. split; [exact L0|]. split; [exact H0|].
  intros a Ha. destruct (HS a Ha) as [W [b B]]. split; [apply WM; exact W|].
  destruct HB as (B0 & B1 & HB). cbn [cells_bytes cbytes app] in HB, B1.
  destruct (Z_lt_ge_dec a q) as [L|L]; [| destruct (Z_lt_ge_dec a (q + 4)) as [L2|L2]].
  - exists b. unfold mrd in *. rewrite MU; [exact B|]. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
  - assert (I4 : (Z.to_nat (a - q) < length (le4 w ++ []))%nat) by (rewrite app_nil_r, length_le4; lia).
    pose proof (HB _ I4) as HBi.
    destruct (nth_error (le4 w ++ []) (Z.to_nat (a - q))) as [x|] eqn:NE; [| apply nth_error_None in NE; lia].
    exists x. replace (wa a) with (wa (q + Z.of_nat (Z.to_nat (a - q)))) by (f_equal; lia). exact HBi.
  - exists b. unfold mrd in *. rewrite MU; [exact B|]. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
Qed.

 
Local Lemma presS_of_munch_out49 : forall F (Wn : Z -> Prop) W (m m' : word -> option byte), munch W m m' -> wmono psegsS m m' ->
  (forall a, 0 <= a < 2^64 -> pclientS F Wn a -> outside W a) -> presS F Wn m m'.
Proof.
  intros F Wn W m m' MU WM H a Ha HC. split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. exact (H a Ha HC).
Qed.

 
Lemma mf_zexit_h49 : forall (d d' : DS) hs k, ZliftSExitP.zexit_shape d d' ->
  d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + k -> d_pc d <= d_fe d -> 0 <= k -> mf k d (sd_h d' hs).
Proof.
  intros d d' hs k E A P K. unfold ZliftSExitP.zexit_shape in E. rewrite E. destruct d. cbn in *.
  constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity).
Qed.

 
Lemma ztinv_t49 : forall (d : DS) s e, ZtInvU.ztinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRdErrno.erange e ->
  ZtInvU.ztinv (sd_t d (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s) e)).
Proof.
  intros d s e H R. destruct d as [? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ?]; destruct d_t.
  destruct H as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12 & _).
  exact (conj I1 (conj I2 (conj I3 (conj I4 (conj I5 (conj I6 (conj I7 (conj I8 (conj I9 (conj I10 (conj I11
    (conj I12 R)))))))))))).
Qed.

 
Lemma bv_signed_small49 : forall x, -1 <= x < 8 -> bv_signed (Z_to_bv 64 x) = x.
Proof.
  assert (H : forallb (fun k => Z.eqb (bv_signed (Z_to_bv 64 (Z.of_nat k - 1))) (Z.of_nat k - 1)) (seq 0 9) = true)
    by (vm_compute; reflexivity).
  intros x Hx. rewrite forallb_forall in H. specialize (H (Z.to_nat (x + 1)) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in H by lia. replace (x + 1 - 1) with x in H by lia. apply Z.eqb_eq. exact H.
Qed.

 
 
 
 
Lemma gz_error_none_runL_nowf49 : forall garb g err own,
  (GzStateS.gz_err g = Z_MEM_ERROR -> GzStateS.gz_msg g = GzStateS.GzNoMsg) ->
  Permutation (GzStateS.gz_blks g) own ->
  GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => GzErrorS.gz_error_h hk g err None) own
    (fun g1 kept => Permutation (GzStateS.gz_blks g1) kept /\ g1 = GzStateS.gz_error_m g err None None).
Proof.
  intros garb g err own HA P. unfold GzErrorS.gz_error_h.
  eapply (GzRunNoWf.gz_runL_weaken_nowf (0 + 0) (0 + 0) 0 0); [lia | lia | intros a k H; exact H |].
  apply (GzRunNoWf.gz_runL_bind_nowf 0 0 0 0) with (R1 := fun _ kept => Permutation (GzErrorRun.gz_blks_nomsg g) kept); [lia | |].
  - unfold GzErrorS.gz_msg_free_h, GzStateS.gz_msg_freed. pose proof (GzErrorRun.gz_blks_msg g) as PM.
    destruct (GzStateS.gz_msg g) as [|b s] eqn:EM; cbv beta iota.
    + cbn [GzErrorRun.msgblk app] in PM. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
      eapply perm_trans; [apply Permutation_sym; exact PM | exact P].
    + destruct (GzStateS.gz_err g =? Z_MEM_ERROR) eqn:EE.
      * apply Z.eqb_eq in EE. pose proof (HA EE) as X. discriminate X.
      * cbn [GzErrorRun.msgblk app] in PM.
        assert (P2 : Permutation own (b :: GzErrorRun.gz_blks_nomsg g))
          by (eapply perm_trans; [apply Permutation_sym; exact P | exact PM]).
        apply GzRunNoWf.gz_runL_free_nowf.
        -- eapply Permutation_in; [apply Permutation_sym; exact P2 | left; reflexivity].
        -- pose proof (GzRunFacts.gz_rem1_perm_cong b _ _ P2) as P3. cbn [GzRunS.gz_rem1] in P3. rewrite N.eqb_refl in P3.
           apply Permutation_sym. exact P3.
  - intros [] kept PK. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split.
    + cbn [GzStateS.gz_error_m]. eapply perm_trans; [apply GzErrorRun.blks_errmsg | exact PK].
    + reflexivity.
Qed.



Definition flrel49 (g : GzStateS.gzst) (r : Z * GzStateS.gzst) (kept : list N) : Prop :=
  Permutation (GzStateS.gz_blks (snd r)) kept
  /\ GzStateS.gz_mode (snd r) = GzStateS.gz_mode g
  /\ (GzStateS.gz_mode g <> GzStateS.GZ_WRITE -> snd r = g)
  /\ (fst r = GzWrite_m.ZW_STREAM_ERROR \/ fst r = GzStateS.gz_err (snd r)).

Lemma run_flush49 : forall g fl, (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) ->
  GzRunNoWf.gz_runL_nowf 16 16 ZHooksD.G0 (fun hk => GzFlushM.gzflush_m hk g fl) (GzStateS.gz_blks g) (flrel49 g).
Proof.
  intros g fl HW. unfold GzFlushM.gzflush_m.
  assert (PC : forall a k k', Permutation k k' -> flrel49 g a k -> flrel49 g a k').
  { intros a k k' Pk (Pa & Ra). split; [eapply perm_trans; [exact Pa| exact Pk]| exact Ra]. }
  match goal with |- GzRunNoWf.gz_runL_nowf _ _ _ (fun hk => if ?c then _ else _) _ _ => destruct c eqn:B end.
  - apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|]. unfold flrel49. cbn [fst snd].
    split; [apply Permutation_refl|]. split; [reflexivity|]. split; [intros _; reflexivity| left; reflexivity].
  - assert (HM : GzStateS.gz_mode g = GzStateS.GZ_WRITE).
    { apply Bool.orb_false_iff in B as [B _]. apply Bool.negb_false_iff in B. apply Z.eqb_eq in B. exact B. }
    pose proof (HW HM) as W0.
    eapply (GzRunNoWf.gz_runL_bindN_nowf 0 0 16 16 16 16);
      [lia| lia| lia| apply gz_error_none_runL_nowf49; [exact (proj1 (proj2 W0))| apply Permutation_refl]|].
    intros g1 kept1 [P1 E1]. cbv beta.
    assert (W1 : GzWriteRun.gz_wokw g1) by (rewrite E1; apply GzErrorRun.gz_error_m_wokw; exact W0).
    eapply GzRunNoWf.gz_runL_perm_nowf; [exact P1| exact PC|].
    match goal with |- GzRunNoWf.gz_runL_nowf _ _ _ (fun hk => if ?c then _ else _) _ _ => destruct c eqn:F end.
    + apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|]. unfold flrel49. cbn [fst snd].
      split; [apply Permutation_refl|]. split; [rewrite HM; exact (proj1 (proj1 W1))|].
      split; [intros X; exfalso; exact (X HM)| left; reflexivity].
    + assert (HF : 0 <= fl <= 5).
      { apply Bool.orb_false_iff in F as [F1 F2]. apply Z.ltb_ge in F1. apply Z.ltb_ge in F2.
        unfold GzWrite_m.ZW_FINISH in F2. lia. }
      destruct (GzStateS.gz_skip g1 =? 0) eqn:SK.
      * eapply (GzRunNoWf.gz_runL_bindN_nowf 0 0 16 16 16 16); [lia| lia| lia|
          apply GzRunNoWf.gz_runL_ret_nowf with (R := fun p kept => p = (0, g1) /\ kept = GzStateS.gz_blks g1);
            [lia| lia| split; reflexivity]|].
        intros p kept2 [-> ->]. cbv beta iota. cbn [negb andb].
        eapply (GzRunNoWf.gz_runL_bindN_nowf 8 8 0 0 16 16);
          [lia| lia| lia| exact (GzCompRunNoWf.gz_comp_run_L_nowf g1 fl W1 HF)|].
        intros [r3 g3] kept3 (W3 & P3 & _). cbv beta iota. cbn [fst snd] in W3, P3.
        apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|]. unfold flrel49. cbn [fst snd].
        split; [exact P3|]. split; [rewrite HM; exact (proj1 (proj1 W3))|].
        split; [intros X; exfalso; exact (X HM)| right; reflexivity].
      * assert (HS : 0 < GzStateS.gz_skip g1).
        { pose proof W1 as [Wk _]. unfold GzWrite_m.gz_wok in Wk. destruct Wk as (_ & _ & _ & _ & Hsk & _).
          apply Z.eqb_neq in SK. lia. }
        eapply (GzRunNoWf.gz_runLd_bind_nowf (fun r => if GzStateS.gz_size (snd r) =? 0 then 7 else 8) (fun _ => 8) 8 8 16);
          [lia| intros a; cbv beta; destruct (GzStateS.gz_size (snd a) =? 0); lia|
           exact (GzCompRunNoWf.gz_zero_run_fine_nowf g1 W1 HS)|].
        intros [r g2] kept2 (W2 & P2 & _). cbv beta iota. cbn [negb andb]. cbn [fst snd] in W2, P2.
        destruct (r =? -1).
        -- apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|]. unfold flrel49. cbn [fst snd].
           split; [exact P2|]. split; [rewrite HM; exact (proj1 (proj1 W2))|].
           split; [intros X; exfalso; exact (X HM)| right; reflexivity].
        -- eapply GzRunNoWf.gz_runL_perm_nowf; [exact P2| exact PC|].
           eapply (GzRunNoWf.gz_runL_bindN_nowf 8 8 0 0 8 8);
             [lia| lia| lia| exact (GzCompRunNoWf.gz_comp_run_L_nowf g2 fl W2 HF)|].
           intros [r3 g3] kept3 (W3 & P3 & _). cbv beta iota. cbn [fst snd] in W3, P3.
           apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia|]. unfold flrel49. cbn [fst snd].
           split; [exact P3|]. split; [rewrite HM; exact (proj1 (proj1 W3))|].
           split; [intros X; exfalso; exact (X HM)| right; reflexivity].
Qed.

Section ArmS49.
  Context {rc : runConstT}.
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : (word -> option byte) -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
   
  Variable Df        : Z.

  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsS) librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawS gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsS) librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis note_siteGS : note_siteGS.note_siteGS_stmt.
  Hypothesis hget0_siteS : hget0_siteS.hget0_siteS_stmt.
  Hypothesis Z49S : zstepS 49%N = ArmsGz4951S.op_gz_flush raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK49S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 49%N.
  Hypothesis BKK49S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 49%N.
   
  Hypothesis HDF : 0 <= Df <= ARM_STACK_S.
  Hypothesis GZFL : @GzFlushPS5K.gzflush_spec_s5K_stmt rc psegsS AddrPS.d_fabsent AddrPS.f_gzflush RHEAP PSpPres.rpres
                      LibBlkMap.lbl_rel LibBlkMap.bmap (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS
                      rauxv_ok RATP prelro_cells0 gz_defrep gz_infrep Df.
  Hypothesis GZE : GzqStmtPS.gzerror_stmtPS.
   
  Hypothesis GZRM : GzHinvRewindP.GZ_RHINV_MODEL gz_rhinv.
  Hypothesis GZRR : GzHinvRewindP.GZ_RHINV_REWIND gz_rhinv.

  Theorem flush_S_core : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 49%N.
  Proof using GZE GZFL GZRM GZRR HDF LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV TW Z49S
              hget0_siteS note_siteGS.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR EXK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    pose proof HDF as HDF0.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((49 =? 27)%N) with false. change ((28 <=? 49)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia)))).
    rewrite Z49S. unfold ArmsGz4951S.op_gz_flush.
    rewrite <- S49_ENTRY_arm. unfold wz in *.
    assert (ND : (S_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
     
    apply PA_fr_lib.implM_prefix'. apply s49_s0. apply evt_done.
    eapply implMD_bind.
    { eapply (hget0_siteS gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsS) librep hp LR_FRAME LR_VM LR_KINDS LR_HP_NZ
                F d st m c K_GZ);
        first [ exact AOK| exact MC| (cbn; tauto)
              | (match goal with |- ?G => idtac "S49_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w dh0 st2 ms2 PO2.
    destruct PO2 as (y13 & y14 & y15 & y16 & mh & -> & -> & ED & MCh & A0R & FOUND & MUh & WMh & PRh).
    cbn [snd] in ED, MCh. cbn [fst] in A0R, FOUND. subst dh0.
    rewrite (ret_pc_even S49_RET_HGET) by (unfold S49_RET_HGET; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
    unfold wz in *.
    assert (PCB : d_pc d <= hget0_siteS.hget0_pcS d <= d_fe d).
    { unfold hget0_siteS.hget0_pcS. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    set (dh := sd_pc d (hget0_siteS.hget0_pcS d)) in *.
    set (ch := set_pc c (hget0_siteS.hget0_pcS d)) in *.
    assert (PCh : d_pc dh <= d_fe dh) by (unfold dh; destruct d; cbn in *; lia).
    assert (SVh : rw_cells psegsS mh (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsS); [exact SV| exact MUh| exact WMh|].
      eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
        [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia| rewrite cells_size_map_C8G, LSV; unfold S_DS_SAVES_OFF, S_V_OFF; lia]. }
    assert (LOCh : rw_cells psegsS mh (ac_sp F - 336) [CB 232 loc]).
    { eapply (rw_cells_transport psegsS); [exact LOC| exact MUh| exact WMh|].
      eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
        [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia| cbn; unfold S_V_OFF; lia]. }
    assert (PRAh : presS F (winArmS F) m mh) by (eapply presS_monoG; [exact PRh| intros q X; left; exact X]).
    assert (MFh : mf 0 d dh) by (apply mf_sd_pcG; exact PCB).
    assert (EXKh : ExitKitP.exit_kitP mh).
    { eapply ExitKitP.exit_kitP_munch; [exact MUh| exact WMh| | exact EXK].
      intros a Ha. destruct (ExitKitP.exit_kit_cells_imgP a Ha) as (H1 & _).
      cbn [outside]. unfold S_V_OFF, ATOP_MIN in *.
      split; [lia| exact I]. }
    destruct (proj1 (MemInvSc_NL librep hp F dh st mh ch) MCh) as (LAh & LBLh & NLh & LRh).
    pose proof NLh as (Vh & RELh & WFh & CHh & SCRh & HPh & CBh & AEFh & SOh & PAYh & CFGh & IB1h & IB2h & IB3h
                       & ERRh & UPh & URh & SYSh & SBh & MEMIh & STh & AUXh & GZh).
    pose proof RELh as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20
                        & E21 & E22 & E23 & E24 & E25 & E26 & HSRh & E27 & E28).
    pose proof WFh as WFh0. destruct WFh0 as [WP _ WPL _ WCUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHLh _ _ _ _ _].
     
    set (b0 := if d_fe dh <=? d_pc dh then 0 else znth (d_prog dh) (d_pc dh)).
    set (pc1 := if d_fe dh <=? d_pc dh then d_pc dh else d_pc dh + 1).
    set (d2 := sd_pc dh pc1).
    assert (B0R : 0 <= b0 < 256).
    { unfold b0. destruct (d_fe dh <=? d_pc dh); [lia|]. unfold znth. destruct (Z.ltb_spec (d_pc dh) 0); [lia|].
      destruct (nth_error (d_prog dh) (Z.to_nat (d_pc dh))) eqn:EN.
      - rewrite (nth_error_nth _ _ _ EN). exact (proj1 (Forall_forall _ _) WP _ (nth_error_In _ _ EN)).
      - rewrite nth_overflow by (apply nth_error_None; exact EN). lia. }
    match goal with |- implM _ _ _ _ ?MS0 => set (ms0 := MS0) end.
    unfold dsl_choice.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = ((Z.to_N b0 mod 9)%N, d2) /\ s' = st /\ ms' = ms0).
    { eapply implMD_bind with (Q1 := fun r s' ms' => r = (b0, d2) /\ s' = st /\ ms' = ms0).
      - unfold dsl_u8. apply implMD_pure. apply evt_done. split; [| split; reflexivity].
        unfold b0, d2, pc1. destruct (d_fe dh <=? d_pc dh); [rewrite sd_pc_same49|]; reflexivity.
      - intros aa d' s' ms' (EA & -> & ->). injection EA as -> ->.
        apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity]. }
    intros aa d' s' ms' (EA & -> & ->). injection EA as -> ->. subst ms0. cbv zeta.
    set (kz := Z.of_N (Z.to_N b0 mod 9)).
    assert (KZ : kz = b0 mod 9) by (unfold kz; rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity).
    assert (KZR : 0 <= kz < 9) by (rewrite KZ; apply Z.mod_pos_bound; lia).
    set (fl := kz - 1).
    assert (FLR : -1 <= fl < 8) by (unfold fl; lia).
     
    pose proof (PA_lib.u8_pre_ofA hp F dh st mh ch LAh LBLh AOK Vh RELh WFh CHh HPh IB1h IB2h IB3h) as (WFC & U8P & PAYP0 & PAYT0).
    assert (UV : P_aflag.u8_val ch (to_bytes (d_prog dh)) = b0) by (apply u8_model49; [exact E3| exact E5| exact WP| lia]).
    assert (UPC : P_aflag.u8_pc ch = pc1) by (apply u8_pc_model49; [exact E3| exact E5]).
    assert (PCB1 : d_op_off dh <= pc1 <= d_fe dh) by (unfold pc1; destruct (Z.leb_spec (d_fe dh) (d_pc dh)); lia).
    assert (PCB1' : d_pc dh <= pc1 <= d_fe dh) by (unfold pc1; destruct (Z.leb_spec (d_fe dh) (d_pc dh)); lia).
    assert (DIh : dinv dh) by (exact (dinv_sd_pcW49 d _ DI WFh)).
    assert (DI2 : dinv d2) by (apply dinv_sd_pc49; [exact DIh| exact PCB1]).
    assert (DH2 : d_h d2 = d_h d) by (unfold d2, dh; destruct d; reflexivity).
    assert (OB2 : d_out_bytes d2 = d_out_bytes d) by (unfold d2, dh; destruct d; reflexivity).
    assert (AN2 : d_alloc_n d2 = d_alloc_n d) by (unfold d2, dh; destruct d; reflexivity).
    assert (PC2 : d_pc d2 <= d_fe d2).
    { unfold d2. rewrite (proj1 (sd_pc_pcfe49 dh pc1)), (proj1 (proj2 (sd_pc_pcfe49 dh pc1))). exact (proj2 PCB1'). }
    assert (MF2 : mf (0 + 0) d d2) by (exact (mf_trans 0 0 _ _ _ MFh (mf_sd_pcG dh pc1 PCB1') ltac:(lia) ltac:(lia))).
    assert (COMMON : forall m2 : word -> option byte,
              VAT psegsS m2 (ac_sp F + S_V_OFF) (set_pc ch pc1) -> mem_inv psegsS m2 ->
              munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] mh m2 -> wmono psegsS mh m2 ->
              MemInvSc librep hp F d2 st m2 (set_pc ch pc1)
              /\ rw_cells psegsS m2 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)
              /\ rw_cells psegsS m2 (ac_sp F - 336) [CB 232 loc]
              /\ presS F (winArmS F) m m2
              /\ ExitKitP.exit_kitP m2).
    { intros m2 V1 MI1 MU1 WM1.
      assert (STV : stk psegsS m2 (ac_lo F) (ac_sp F)).
      { eapply (stk_transport_disjoint psegsS); [exact STh| exact MU1| exact WM1| cbn; unfold S_V_OFF; split; [lia| exact I]]. }
      split.
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F dh d2 st mh m2 [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] ch
                  (set_pc ch pc1));
          first [ exact AOK| exact MCh| exact MU1| exact WM1| exact MI1| exact STV| exact V1
                | (apply vm_rel_sd_pc49; exact RELh) | (apply vm_wf_sd_pc49; [exact WFh| exact PCB1])
                | reflexivity | (unfold d2, dh; destruct d; reflexivity) | apply Z.le_refl
                | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; unfold S_V_OFF; lia) ]. }
      split.
      { eapply (rw_cells_transport psegsS); [exact SVh| exact MU1| exact WM1|].
        cbn [disjoint_from]. rewrite cells_size_map_C8G, LSV. unfold S_V_OFF, S_DS_SAVES_OFF. split; [lia| exact I]. }
      split.
      { eapply (rw_cells_transport psegsS); [exact LOCh| exact MU1| exact WM1|].
        cbn [disjoint_from cells_size csize]. unfold S_V_OFF. split; [lia| exact I]. }
      split.
      { eapply PA_fr_lib.presS_trans; [exact PRAh|].
        apply (presS_of_munch_out49 F _ _ mh m2 MU1 WM1). intros a Ha HC.
        unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
        - cbn [outside]. split; [| exact I]. intros X. apply H2. left. unfold winVS, S_V_OFF in *. lia.
        - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPh (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
          cbn [outside]. unfold S_V_OFF. split; [lia| exact I].
        - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP in H1. unfold S_V_OFF. split; [lia| exact I]. }
      eapply ExitKitP.exit_kitP_munch; [exact MU1| exact WM1| | exact EXKh].
      intros a Ha. destruct (ExitKitP.exit_kit_cells_imgP a Ha) as (H1 & _).
      cbn [outside]. unfold S_V_OFF, ATOP_MIN in *.
      split; [lia| exact I]. }
    destruct w as [[slot e]|].
    -  
      destruct FOUND as (SL & EE & HK & HPN & HPA & P0).
      set (pv := nthN slot (pws c) 0) in *.
      change (hget0_siteS.hget0_a0S c (Some (slot, e))) with pv in *.
      cbn [fst] in *.
       
      apply PA_fr_lib.implM_prefix'.
      eapply (s49_s1 _ pv (ac_sp F + S_V_OFF) ch (to_bytes (d_prog dh)) mh FR fc);
        [exact A0R| exact Vh| (unfold u8ro; rewrite E1; exact PAYh)| exact MEMIh| exact U8P| intros PZ; exfalso; lia| ].
      intros PNZ m2 z12 V1 MI1 MU1 WM1.
      unfold fl49. rewrite UV. rewrite UPC in V1. rewrite <- KZ. fold fl.
      destruct (COMMON m2 V1 MI1 MU1 WM1) as (MC2 & SV2 & LOC2 & PRA2 & EXK2).
      set (c2 := set_pc ch pc1) in *.
      apply evt_done.
       
      clear COMMON MCh NLh LRh Vh RELh WFh CHh SCRh HPh CBh AEFh SOh PAYh CFGh IB1h IB2h IB3h ERRh UPh URh SYSh SBh MEMIh STh
            AUXh GZh E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 HSRh E27 E28
            WP WPL WCUR WHLh WFC U8P PAYP0 PAYT0 UV UPC SVh LOCh EXKh V1 MI1 MU1 WM1 PRh MUh WMh.
      destruct (proj1 (MemInvSc_NL librep hp F d2 st m2 c2) MC2) as (LA2 & LBL2 & NL2 & LR2).
      pose proof NL2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                         & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & (GZ2 & _)).
      pose proof WF2 as WF20. destruct WF20 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL2 _ _ _ _ _].
      destruct (LR_KINDS m2 d2 (pws c2) LA2 LBL2 LR2) as (KE & KG & _).
      assert (EN : nthN slot (d_h d2) h_empty = e) by (rewrite DH2; symmetry; exact EE).
      assert (EIN : In e (d_h d2)).
      { rewrite <- EN. rewrite nthN_nth. apply nth_In. rewrite WHL2. lia. }
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HPG).
      pose proof (KG slot g SL ltac:(rewrite EN; exact HPG)) as (HREP & HHI & HIH).
      change (pws c2) with (pws c) in HREP, HHI, HIH.
      change (nthN slot (pws c) 0) with pv in HREP, HHI, HIH.
       
      cbv beta iota. rewrite HPG. cbv beta iota zeta.
      assert (LOC2X : GzLocaleP.LOCALE_OK psegsS m2 (Z_to_bv 64 RATP)) by exact (proj2 (proj2 EXK2)).
       
      assert (RMT : d_alloc_n d2 + GzFlushPS.GZFLUSH_TICKS < 2^31).
      { unfold GzFlushPS.GZFLUSH_TICKS. rewrite AN2. lia. }
      assert (RAE : bv_unsigned (Z_to_bv 64 S49_RET_FL) mod 2 = 0) by (unfold S49_RET_FL; vm_compute; reflexivity).
      pose proof (@GzArmCallP.minv_gz_call_pre_room rc librep hp F d2 st m2 c2 LA2 LBL2 (ac_sp F - 336)
                    Df GzFlushPS.GZFLUSH_TICKS (Z_to_bv 64 S49_RET_FL) fc
                    AOK NL2 LR2 LR_BLKS DI2 RMT) as PRE0.
      pose proof (LR_BLKS m2 _ (pws c2) LA2 LBL2 LR2) as (PB2 & LBR2).
      assert (ND2 : List.NoDup (map fst (d_blocks d2))) by (pose proof (di_ids _ DI2) as [_ X]; exact X).
      assert (NB2 : List.NoDup (map blk_id LBL2)).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP2) as NDA. rewrite !map_app in NDA.
        exact (NoDup_app_remove_l _ _ (NoDup_app_remove_l _ _ NDA)). }
      pose proof (GzInHeapS.gz_in_heap_slotS d2 [] LBL2 slot g ltac:(rewrite EN; exact HPG) ND2 PB2 LBR2 NB2) as GIH.
      cbn [app] in GIH.
      pose proof (run_flush49 g fl (fun MW => proj1 (proj2 (HIH MW)))) as RUN.
      pose proof (vw_alloc_n _ WF2) as WA2.
      destruct (RUN (ZHooksS.gs0 d2)) as (ga1 & gs1 & es1 & RR1 & LG1 & SC1 & CF1 & EV1 & TK1 & NT1 & RQ1 & PK1 & REL1).
      eapply implMD_bind.
      { eapply (ZliftSRefileP.zliftS_refile_nowf raw_malloc raw_free psegsS _ ZHooksD.G0
                  (fun hk => GzFlushM.gzflush_m hk g fl) snd (flrel49 g) 16 16 d2 slot g st).
        - exact RUN.
        - intros a kept (P & _). exact P.
        - rewrite EN. exact HPG.
        - exact PB2.
        - exact ND2.
        - pose proof (di_ids _ DI2) as [X _]. first [exact X | (unfold ids_ok in X; exact X)].
        - lia.
        - unfold GzFlushPS.GZFLUSH_TICKS in RMT. lia.
        - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ZliftSExitErrnoP.zliftS_exit_implM_errno psegsS _ ZHooksD.G0 _ d2 ga1 gs1 st);
            [exact RR1|].
          change (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzFlushM.gzflush_m hk g fl) d2)
            with (GzFlushPS.gzflush_z g fl d2).
          unfold S_GQ_FLUSH.
          eapply GZFL; [ apply bv_signed_small49; exact FLR | unfold GzStateS.gz_s32; lia | ].
          split; [rewrite unsigned_lit; [reflexivity| lia]|]. split; [lia|]. split; [exact HREP|]. split; [exact GIH|].
          split; [intros RD; exact (GZRM _ _ _ _ (HHI RD))|]. split; [exact HIH|].
          apply PRE0.
          + first [ (clear - HDF0 ALO ARS ATR AB47 A16 AL SPD16; lia) | lia ].
          + first [ (clear - HDF0 ALO ARS ATR AB47 A16 AL SPD16; lia) | lia ].
          + unfold GzArmCallP.gzarm_sp, S_DS_FRAME. first [ (clear - HDF0 ALO ARS ATR AB47 A16 AL SPD16; lia) | lia ].
          + first [ (clear - HDF0 ALO ARS ATR AB47 A16 AL SPD16; lia) | lia ].
          + unfold GzFlushPS.GZFLUSH_TICKS, ARM_TICKS_MAX. first [ (clear; lia) | lia ].
          + first [ (clear - HDF0 ALO ARS ATR AB47 A16 AL SPD16; lia) | lia ].
          + exact FRM.
          + exact LOC2X. }
      clear PRE0 KZ.
      cbv beta. intros [r g1] d3 st3 ms3 ((POST & ER1 & ZX & TK & SO & EZ3) & RF).
      unfold GzFlushPS5K.gzflush_postK in POST. cbv beta iota in POST.
      destruct POST as (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & F3 & fc3 & m3 & LBL3 & -> &
                        GPOST & BK3 & LK3 & GREP3 & GIH3 & PRD3 & PWR3).
      cbn [fst snd] in ER1, ZX, TK, SO, EZ3. subst ga1.
      

      assert (G1M : GzStateS.gz_mode g1 = GzStateS.gz_mode g) by exact (proj1 (proj2 REL1)).
      assert (TKB : d_alloc_n d2 <= d_alloc_n d3 <= d_alloc_n d2 + 16).
      { rewrite TK, TK1. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        unfold GzFlushPS.GZFLUSH_TICKS in RMT. clear - WA2 RMT NT1.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
      assert (TKR : 0 <= d_alloc_n d3 < 2^31) by (unfold GzFlushPS.GZFLUSH_TICKS in RMT; clear - TKB RMT WA2; lia).
      assert (XIN : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d2) LBL2) pv g a -> in_block LBL2 a).
      { intros a [Ha|(b & k & _ & _ & Hk & Hr)].
        - destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            (k & Hk & HA & Hn) & _).
          exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| clear - Ha HA Hn; lia].
        - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| exact Hr]. }
      pose proof (@GzArmCallPf.minv_of_gz_call_post rc hp F d2 d3 st st3 m2 m3 c2 LA2 LBL2 LBL3 _ (ac_sp F - 336) _
                    AOK ltac:(unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia) NL2 GPOST XIN ZX TKR SO)
        as (NL3 & PRA3 & MAG3 & FC3 & ND3 & IDS3).
       
      unfold ZArmsGen.hstore.
      apply PA_fr_lib.implMD_modify_bind. cbv beta.
      set (HE4 := {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := h_n e |} : handle DslZlibS.zobj).
      set (d4 := sd_h d3 (set_nthN slot (d_h d3) HE4)).
      cbn [fst snd] in RF.
      pose proof RF as (Fr & nb & INC & DB & DH3 & PERM3 & ND3' & NBF).
      pose proof GPOST as (DP3 & XP3 & NDB3 & IDB3).
      pose proof DP3 as (MI3 & STK3 & RAUX3 & RH3 & LBR3 & RP3 & SYS3 & ERR3 & SCH3 & KL3).
      assert (NB3 : List.NoDup (map blk_id LBL3)).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH3) as NDA. rewrite !map_app in NDA.
        exact (NoDup_app_remove_l _ _ NDA). }
      destruct (ZliftSRefileP.refile_lbl d2 d3 Fr nb LBL2 LBL3 DB LBR2 LBR3 ND2 NDB3 NB3 LK3) as (NL & ELBL & LRNL).
      assert (SELF2 : GzStateP.blk_is (LibBlkMap.bmap (d_blocks d2) LBL2) (GzStateS.gz_self g) pv 248).
      { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                          SB & _). exact SB. }
      destruct (@GzRefileMachS.refile_mach rc hp F d2 d3 st st3 m2 m3 c2 LA2 LBL2 LBL3 (ac_sp F - 336) fc3 slot g g1 16
                  AOK ltac:(unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia) NL2 GPOST SL ltac:(rewrite EN; exact HPG) SELF2 PB2 ND2
                  LBR2 RF) as (M2 & M3).
       
      assert (GMODE : GzStateS.gz_mode g = GzStateS.GZ_READ \/ GzStateS.gz_mode g = GzStateS.GZ_WRITE).
      { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                          _ & _ & _ & _ & _ & _ & _ & _ & _ & GM & _). exact GM. }
      assert (GV : GzqS.gz_valid g = true).
      { unfold GzqS.gz_valid. destruct GMODE as [E|E]; rewrite E; reflexivity. }
       
      assert (HINV4 : GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsS) m3
                        (LibBlkMap.bmap (d_blocks d4) LBL3) pv g1).
      { change (d_blocks d4) with (d_blocks d3). split; [exact GREP3|]. split; [| exact PWR3].
        intros RD1. assert (RD : GzStateS.gz_mode g = GzStateS.GZ_READ) by (rewrite <- G1M; exact RD1).
        apply (GZRR m2 m3 (LibBlkMap.bmap (d_blocks d2) LBL2) (LibBlkMap.bmap (d_blocks d3) LBL3) pv g g1 (HHI RD) RD (PRD3 RD1)).
        left. apply (proj1 (proj2 (proj2 REL1))). rewrite RD. intros X. vm_compute in X. discriminate X. }
      clear PRD3 PWR3.
      pose proof (f_equal d_t ZX) as DT3. pose proof (f_equal d_arena ZX) as DA3. pose proof (f_equal d_h ZX) as DHX.
      cbn in DT3, DA3, DHX.
       
      assert (ZT4 : ZtInvU.ztinv d4).
      { pose proof (LR_ZTINV _ _ _ _ _ LR2) as Z2.
         
        assert (EG1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRdErrno.erange (ZHooksS.gs_errno gs1)).
        { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWrErrno.gzflush_m_errno ZHooksD.G0 g fl (ZHooksS.gs0 d2)
                    (r, g1) gs1 _ RR1).
          pose proof Z2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ER2). exact ER2. }
        assert (ER3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRdErrno.erange (zt_errno (d_t d3))).
        { rewrite EZ3. exact EG1. }
        pose proof (ztinv_t49 d2 (zt_sys (d_t d3)) (zt_errno (d_t d3)) Z2 ER3) as Z2t.
        apply (HStoreKitS.ztinv_refile37 _ d4 slot HE4 Z2t).
        - unfold d4. cbn [d_t sd_h sd_t]. exact DT3.
        - unfold d4. cbn [d_h sd_h sd_t]. rewrite DHX. reflexivity.
        - intros z ds H. discriminate H.
        - intros z st0 H. discriminate H.
        - intros g0 Hp. unfold HE4 in Hp |- *. cbn [h_p h_n] in Hp |- *. injection Hp as Eg0. subst g0.
          rewrite G1M.
          pose proof Z2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZSM & _).
          destruct (ZSM e g EIN HPG) as [[M N]|[M N]]; [left | right]; (split; [exact M | exact N]). }
       
      assert (LR4 : librep m3 d4 (pws c2) LA2 LBL3).
      { refine (LR_REFILE_GZ m2 m3 d2 d4 (pws c2) LA2 LBL2 LBL3 slot g g1 (zt_sys (d_t d3)) (zt_errno (d_t d3)) Fr nb NL
                  LR2 SL _ _ _ _ INC DB ELBL LRNL ND2 NDB3 _ ZT4 HINV4 M2 M3).
        - rewrite EN. exact HPG.
        - unfold d4. cbn [d_h sd_h]. rewrite DHX, EN. reflexivity.
        - unfold d4. cbn [d_t sd_h]. exact DT3.
        - unfold d4. cbn [d_arena sd_h]. exact DA3.
        - unfold d4. cbn [d_h d_blocks sd_h]. rewrite DHX.
          unfold ZliftSRefileP.gz_refile_h in PERM3. rewrite EN in PERM3. exact PERM3. }
       
      pose proof NL3 as (V3 & REL3 & WF3 & _).
      pose proof WF3 as WF30. destruct WF30 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL3 WH3 _ _ _ _].
      assert (EIN3 : In e (d_h d3)) by (rewrite DHX; exact EIN).
      assert (HSR3 : hs_rel hp (d_h d3) (mv_h c2)).
      { pose proof REL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                            & _ & _ & H & _). exact H. }
      set (HS4 := set_nthN slot (d_h d3) HE4).
      assert (HSR4 : hs_rel hp HS4 (mv_h c2)).
      { unfold HS4. rewrite set_nthN_set_nth. apply (HStoreKitS.hs_rel_set_nth37 hp _ _ _ HE4 h_empty HSR3).
        intros [[k p] n] HR. rewrite <- nthN_nth, DHX, EN in HR. unfold HE4. cbn in HR |- *.
        destruct HR as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ4.
        split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; clear - PNZ4 Hp; lia|]. split; [exact Hp | exact Hn]. }
      assert (WF4 : vm_wf (sd_h d3 HS4)).
      { apply HStoreKitS.vm_wf_sd_h37; [exact WF3 | unfold HS4; rewrite length_set_nthN; exact WHL3 |].
        unfold HS4. rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact WH3 |].
        pose proof (proj1 (Forall_forall _ _) WH3 e EIN3) as (W1 & W2). cbv beta in W1, W2 |- *. unfold HE4.
        cbn [h_kind h_n]. rewrite <- HK. split; [exact W1 | exact W2]. }
      

      pose proof NL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (G3 & _)).
      assert (SW2 : SysState.sys_wf (DslZlibS.zt_sys (d_t d2))) by exact (SysCellsP.sys_cells_wf _ _ _ _ SYS2).
      assert (STP : 0 <= d_steps d2 <= GzBoundS.GZ_STEPS_MAX).
      { pose proof (vw_steps _ WF2) as STV1. pose proof (vw_budget _ WF2) as STV2. pose proof (vw_step_max _ WF2) as STV3.
        unfold GzBoundS.GZ_STEPS_MAX. clear - STV1 STV2 STV3. lia. }
      assert (GZ4 : forall i g0, (i < 16)%N -> h_p (nthN i (d_h (sd_h d3 HS4)) h_empty) = Some (ZO_gz g0) ->
                      GzBoundS.gz_runU (d_steps (sd_h d3 HS4)) g0).
      { intros i g0 Hi Hg. change (d_h (sd_h d3 HS4)) with HS4 in Hg. change (d_steps (sd_h d3 HS4)) with (d_steps d3).
        unfold HS4 in Hg.
        destruct (BudKeepD.nthN_set_nthN_cases (d_h d3) slot i HE4 h_empty) as [E|E]; rewrite E in Hg.
        - unfold HE4 in Hg. cbn [h_p] in Hg. assert (Eg : g0 = g1) by congruence. subst g0.
          pose proof (G3 slot g ltac:(first [exact SL | (clear - SL; lia)]) ltac:(rewrite DHX, EN; exact HPG)) as (LW & SM).
          destruct GMODE as [MR|MW].
          + assert (EQ : g1 = g).
            { apply (proj1 (proj2 (proj2 REL1))). rewrite MR. intros X. vm_compute in X. discriminate X. }
            rewrite EQ. exact (conj LW SM).
          + pose proof (proj1 (proj2 (HIH MW))) as W0.
            pose proof W0 as ((_ & _ & _ & _ & _ & _ & _ & _ & SZ0 & _) & (EM0 & _)).
            assert (GRW : GzGrowS.grow 0 g g1).
            { refine (GzGrowW_proof.gzflush_grow g fl (ZHooksS.gs0 d2) (r, g1) gs1 _ _ (fun M => proj1 (HIH M)) SW2 RR1).
              - split.
                + split; [exact (proj1 (stdpp.base.NoDup_ListNoDup _) (proj1 GIH))|]. split; [right; exact (conj MW W0)|].
                  split; [intros Z0; destruct (SZ0 Z0) as (A1 & A2 & _); exact (conj A1 A2)| exact EM0].
                + intros RD. exfalso. rewrite MW in RD. vm_compute in RD. discriminate RD.
              - exact (GzBoundS_proof.gz_runU_bnd _ g STP
                         (GZ2 slot g ltac:(first [exact SL | (clear - SL; lia)]) ltac:(rewrite EN; exact HPG))). }
            destruct (GRW LW) as (LW1 & SM1). split; [exact LW1| clear - SM SM1; lia].
        - exact (G3 i g0 Hi Hg). }
      pose proof (HStoreKitS.minvnl_hstore37 hp F d3 HS4 st3 m3 m3 c2 LA2 LBL3 _ [] AOK NL3 (munch_refl [] m3)
                    (wmono_refl psegsS m3) MI3 (Forall_nil _) (HStoreKitS.vm_rel_sd_h37 _ _ _ _ _ _ REL3 HSR4) WF4 GZ4) as NL4.
      change (sd_h d3 HS4) with d4 in NL4.
      assert (MC4 : MemInvSc librep hp F d4 st3 m3 c2)
        by (apply MemInvSc_NL; exists LA2, LBL3; split; [exact NL4 | exact LR4]).
       
      rewrite (ret_pc_even S49_RET_FL) by (unfold S49_RET_FL; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
      destruct (GzqLocalsP.gzrep_gzerror_cells psegsS gz_defrep gz_infrep m3 _ pv g1 GREP3 P0) as (ma & GE).
      assert (LOC3 : rw_cells psegsS m3 (ac_sp F - 336) [CB 232 loc]).
      { apply (GzRepsCFrame.rw_cells_agree_pw m2 m3 _ _ LOC2). intros a Ha. cbn [cells_size csize] in Ha.
        apply MAG3; first [ (clear - Ha ALO ARS ATR AB47 AL A16 SPD16; lia) | lia ]. }
      destruct (GzqLocalsP.locals_split112 psegsS m3 (ac_sp F - 336) loc LOC3) as (l1 & w & l2 & LS3).
      pose proof (GzqLocalsP.locals_e_cell psegsS m3 (ac_sp F - 336) l1 w l2 LS3) as EC3.
      apply PA_fr_lib.implM_prefix'.
      eapply (s49_s2 _ (ac_sp F - 336) w (Z_to_bv 64 r) m3 F3 fc3); [exact EC3| exact MI3|].
      intros m4 CQ4 MU4 WM4 MI4.
       
      assert (PVR : pv + 248 <= ATOP /\ (pv + 248 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv)).
      { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                          (k & Hk & HA & Hn) & _).
        pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KIN.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2
                      ltac:(apply in_or_app; right; apply in_or_app; right; exact KIN)) as (_ & _ & _ & R4 & R5).
        first [ (clear - R4 R5 HA Hn; lia) | lia ]. }
      assert (TRH4 : forall A cs, rw_cells psegsS m3 A cs -> A + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegsS m4 A cs).
      { intros A cs RC HA1. eapply (rw_cells_transport psegsS); [exact RC| exact MU4| exact WM4|].
        cbn [disjoint_from]. split; [first [ (clear - HA1 ALO ARS AL A16; lia) | lia ]| exact I]. }
      assert (VALID1 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g1) = true) by (rewrite G1M; exact GV).
      destruct GE as (GE1 & GE2 & GE3 & GE4 & GE5 & GE6 & GE7 & GE8).
      unfold S_GQ_ERR.
      eapply (GZE _ pv (ac_sp F - 336 + 112) (GzStateS.gz_mode g1) (GzStateS.gz_err g1) ma m4 F3 fc3).
      { exact MI4. }
      { right. split; [exact GE1|]. split; [exact GE2|]. split; [exact GE3|]. split; [exact GE4|]. split; [exact GE5|].
        split; [apply TRH4; [exact GE6| cbn; lia]|].
        split; [apply TRH4; [exact GE7| cbn; lia]|].
        apply TRH4; [exact GE8| cbn; lia]. }
      { right. split; [first [ (clear - PVR ALO ARS ATR AB47 AL A16; lia) | lia ]|].
        split; [first [ (clear - PVR ALO ARS ATR AB47 AL A16; lia) | lia ]|].
        split; [exists (Z_to_bv 64 0); exact CQ4|]. right. first [ (clear - PVR ALO ARS ATR AB47 AL A16; lia) | lia ]. }
      { intros y11'' y12'' y13'' NS. exfalso. unfold GzqLeaf.gzerror_stores in NS.
        rewrite VALID1, (proj2 (Z.eqb_neq pv 0)), (proj2 (Z.eqb_neq (ac_sp F - 336 + 112) 0)) in NS
          by (first [ (clear - PNZ PVR ALO ARS ATR AB47 AL A16; lia) | lia ]).
        discriminate. }
      intros m5 y11'' y12'' y13'' STO CQ5 MU5 WM5 MI5.
      rewrite (ret_pc_even S49_RET_ERR) by (unfold S49_RET_ERR; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
       
      assert (ER1' : - 2 ^ 31 <= GzStateS.gz_err g1 < 2 ^ 31) by (unfold GzStateS.gz_s32 in GE4; lia).
      assert (RVR : - 2 ^ 31 <= r < 2 ^ 31).
      { destruct (proj2 (proj2 (proj2 REL1))) as [ER|ER]; cbn [fst snd] in ER; rewrite ER; [| exact ER1'].
        first [ (unfold GzWrite_m.ZW_STREAM_ERROR; clear; lia) | (vm_compute; split; [discriminate| reflexivity]) ]. }
      assert (FLR32 : - 2 ^ 31 <= fl < 2 ^ 31) by (clear - FLR; lia).
      eapply (s49_s3 _ _ (ac_sp F - 336) (GzStateS.gz_err g1) m5 F3 fc3); [exact ER1'| exact CQ5|].
      apply evt_done.
      assert (GV1 : GzqS.gz_valid g1 = true) by (unfold GzqS.gz_valid in *; rewrite G1M; exact GV).
      assert (ERRN : GzqS.gz_errnum g1 = GzStateS.gz_err g1) by (unfold GzqS.gz_errnum; rewrite GV1; reflexivity).
      rewrite ERRN.
      change (s"gz_flush fl=" ++ sdecZ fl ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ (GzStateS.gz_err g1) ++ [10])
        with (fl_lineS fl r (GzStateS.gz_err g1)).
      pose proof (f_equal d_out_bytes ZX) as OBX. pose proof (f_equal d_pc ZX) as PCX. pose proof (f_equal d_fe ZX) as FEX.
      cbn in OBX, PCX, FEX.
      assert (OB4 : d_out_bytes d4 = d_out_bytes d).
      { unfold d4; cbn [d_out_bytes sd_h]; rewrite OBX; first [exact OB2 | reflexivity]. }
      assert (PC4 : d_pc d4 <= d_fe d4).
      { unfold d4; cbn [d_pc d_fe sd_h]; rewrite PCX, FEX; first [exact PC2 | (cbn in *; lia)]. }
       
      pose proof NL3 as (_ & _ & _ & _ & _ & HP3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST3 & _ & _).
      assert (MU35 : munch [(ac_sp F - 336 + 112, ac_sp F - 336 + 116)] m3 m5).
      { intros x Hx. rewrite (MU5 x).
        - apply MU4. exact Hx.
        - cbn [outside] in *. replace (ac_sp F - 336 + 112 + 4) with (ac_sp F - 336 + 116) by lia. exact Hx. }
      assert (WM35 : wmono psegsS m3 m5) by exact (wmono_trans psegsS m3 m4 m5 WM4 WM5).
      assert (ST5 : stk psegsS m5 (ac_lo F) (ac_sp F)).
      { apply (stk_store4_49 m3 m5 (ac_lo F) (ac_sp F) (ac_sp F - 336 + 112) (Z_to_bv 64 (GzStateS.gz_err g1)) ST3);
          [| exact WM35| exact CQ5| first [ (clear - ALO ARS ATR AB47 AL A16; lia) | lia ]].
        replace (ac_sp F - 336 + 112 + 4) with (ac_sp F - 336 + 116) by (clear; lia). exact MU35. }
      assert (V5 : VAT psegsS m5 (ac_sp F + S_V_OFF) c2).
      { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V3| exact MU35| exact WM35|].
        cbn [disjoint_from]. unfold S_V_OFF. split; [lia| exact I]. }
      pose proof (HStoreKitS.vm_rel_sd_h37 _ _ _ _ _ _ REL3 HSR4) as REL4. change (sd_h d3 HS4) with d4 in REL4, WF4.
      assert (MC5 : MemInvSc librep hp F d4 st3 m5 c2).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d4 d4 st3 m3 m5 _ c2 c2);
          [ exact AOK| exact MC4| exact MU35| exact WM35
          | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; lia)
          | exact MI5| exact ST5| exact V5| exact REL4| exact WF4
          | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; lia) ..
          | first [ apply Z.le_refl | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; lia) ] ]. }
      pose proof (fl_lineS_len fl r (GzStateS.gz_err g1)) as LL.
      eapply implMD_bind.
      { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d4 st3 m5 c2 FMT_gz_flushS
                  (fl_lineS fl r (GzStateS.gz_err g1)) [PA_i fl; PA_i r; PA_i (GzStateS.gz_err g1)] S_FMT_GZ_FLUSH [] []).
          exact AOK. exact MC5.
          (apply rw_cells_nilG; first [ (clear - ALO ARS ATR AB47 AL A16; lia) | lia ]).
          (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; first [ (clear - ALO ARS ATR AB47 AL A16; lia) | lia ]).
          exact SPD16.
          (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; first [ (clear - ALO ARS ATR AB47 AL A16; lia) | lia ]).
          (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; first [ (clear - ND ALO ARS ATR AB47 AL A16; lia) | lia ]).
          (apply rw_cells_nilG; first [ (clear - ALO ARS ATR AB47 AL A16; lia) | lia ]).
          (match goal with |- Pf_iface.fmt_static _ _ = true => vm_compute; reflexivity end).
          (match goal with |- Pf_iface.args_static _ _ => idtac end;
             cbn [Pf_iface.args_static Pf_iface.arg_static app];
             split; [split; [exact FLR32| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                             change (2 ^ Z.of_N 64) with (2 ^ 64); apply mod64_mod32G]|];
             split; [split; [exact RVR| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                             change (2 ^ Z.of_N 64) with (2 ^ 64); apply mod64_mod32G]|];
             split; [split; [exact ER1'| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                             change (2 ^ Z.of_N 64) with (2 ^ 64); apply mod64_mod32G]| exact I]).
          (apply line_gz_flushS; [exact FLR32| exact RVR| exact ER1']).
          (match goal with |- fp_calls _ _ _ = [] => vm_compute; reflexivity end).
          apply fl_lineS_len. apply fl_lineS_bytes.
          (match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF;
             first [ (clear - ALO ARS ATR AB47 AL A16; lia) | lia ]).
          (unfold S_DS_FRAME; cbn [cells_size Z.of_nat];
             first [ (clear - ALO ARS ATR AB47 AL A16 SPD16 ND OB4 OB2 OBX RM1 RM2 RM3 LL PC4 PC2; lia) | lia ]).
          exact FC3. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6
                       & MC6 & FC6 & PR6 & MU6 & WM6).
      cbn [snd] in Ed6, MC6. subst d6.
      apply implMD_ret.
      rewrite (ret_pc_even S49_RET_NOTE) by (unfold S49_RET_NOTE; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
       
      eapply (s49_s4 _ r m6 FR6 fc6); [lia|]. apply evt_done.
       
      assert (SV3 : rw_cells psegsS m3 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
      { apply (GzRepsCFrame.rw_cells_agree_pw m2 m3 _ _ SV2). intros a Ha. rewrite cells_size_map_C8G, LSV in Ha.
        unfold S_DS_SAVES_OFF in Ha.
        apply MAG3; unfold S_DS_SAVES_OFF; first [ (clear - Ha ALO ARS ATR AB47 AL A16 SPD16; lia) | lia ]. }
      assert (SV5 : rw_cells psegsS m5 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply (rw_cells_transport psegsS); [exact SV3| exact MU35| exact WM35|].
        cbn [disjoint_from]. unfold S_DS_SAVES_OFF. split; [lia| exact I]. }
      assert (LOC5 : exists loc', rw_cells psegsS m5 (ac_sp F - 336) [CB 232 loc']).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsS m3 _ _ 0 1 LS3) as P1. cbn in P1. rewrite Z.add_0_r in P1.
        pose proof (GzqRepCellsP.rw_cells_slice psegsS m3 _ _ 2 1 LS3) as P3. cbn in P3.
        assert (P1' : rw_cells psegsS m5 (ac_sp F - 336) [CB 112 l1]).
        { eapply (rw_cells_transport psegsS); [exact P1| exact MU35| exact WM35|]. cbn [disjoint_from]. split; [cbn; lia| exact I]. }
        assert (P3' : rw_cells psegsS m5 (ac_sp F - 336 + 116) [CB 116 l2]).
        { eapply (rw_cells_transport psegsS); [exact P3| exact MU35| exact WM35|]. cbn [disjoint_from]. split; [lia| exact I]. }
        assert (J : rw_cells psegsS m5 (ac_sp F - 336) [CB 112 l1; C4 (Z_to_bv 64 (GzStateS.gz_err g1)); CB 116 l2]).
        { apply (GzqLocalsP.rw_cells_app2 psegsS m5 _ [CB 112 l1] [C4 (Z_to_bv 64 (GzStateS.gz_err g1)); CB 116 l2]); [exact P1'|].
          replace (ac_sp F - 336 + Z.of_nat (cells_size [CB 112 l1])) with (ac_sp F - 336 + 112) by reflexivity.
          apply (GzqLocalsP.rw_cells_app2 psegsS m5 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g1))] [CB 116 l2]); [exact CQ5|].
          replace (ac_sp F - 336 + 112 + Z.of_nat (cells_size [C4 (Z_to_bv 64 (GzStateS.gz_err g1))])) with (ac_sp F - 336 + 116)
            by (cbn; lia).
          exact P3'. }
        exact (GzqLocalsP.locals_merge112 psegsS m5 _ _ _ _ J). }
      destruct LOC5 as (loc5 & LOC5).
      assert (SV6 : rw_cells psegsS m6 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply (rw_cells_presSG F (winVS F)); [exact SV5| exact PR6| unfold S_DS_SAVES_OFF, S_DS_FRAME; lia|].
        intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF in *. lia. }
      assert (LOC6 : rw_cells psegsS m6 (ac_sp F - 336) [CB 232 loc5]).
      { eapply (rw_cells_presSG F (winVS F)); [exact LOC5| exact PR6| unfold S_DS_FRAME; lia|].
        intros q Hq X. cbn in Hq. unfold winVS, S_V_OFF in *. lia. }
       
      assert (PR35 : presS F (winArmS F) m3 m5).
      { apply (presS_of_munch_out49 F _ _ m3 m5 MU35 WM35). intros a Ha HC.
        unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
        - cbn [outside]. split; [| exact I]. intros X. apply H2. right. unfold winDS, S_DS_SAVES_OFF, S_DS_FRAME. lia.
        - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
          cbn [outside]. split; [first [ (clear - Hr R1 R4 R5 ALO ARS AL A16; lia) | lia ]| exact I].
        - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP in H1.
          split; [first [ (clear - H1 Ha ALO ARS ATR AB47 AL A16; lia) | lia ]| exact I]. }
      assert (PRA6 : presS F (winArmS F) m m6).
      { eapply PA_fr_lib.presS_trans; [exact PRA2|]. eapply PA_fr_lib.presS_trans; [exact PRA3|].
        eapply PA_fr_lib.presS_trans; [exact PR35|]. eapply presS_monoG; [exact PR6| intros q X; left; exact X]. }
      

      pose proof (mf_trans _ 16 _ _ _ MF2 (mf_zexit_h49 d2 d3 (set_nthN slot (d_h d3) HE4) 16 ZX TKB PC2 ltac:(lia))
                    ltac:(lia) ltac:(lia)) as MF4.
      change (sd_h d3 (set_nthN slot (d_h d3) HE4)) with d4 in MF4.
      pose proof (mf_trans _ 1 _ _ _ MF4 (PA_model.vnote_d_mf true (fl_lineS fl r (GzStateS.gz_err g1)) d4 ltac:(lia) PC4)
                    ltac:(lia) ltac:(lia)) as MF6.
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM6|]. split; [destruct (r =? 0); unfold DSL_OK, DSL_LIBERR; lia|].
      split; [eexists; exact MC6|].
      split; [exact SV6|]. split; [exact LOC6|]. split; [exact PRA6|].
      eapply mf_arm_frame; [exact MF6| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
    -  
      cbv beta iota.
      apply PA_fr_lib.implM_prefix'.
      eapply (s49_s1 _ 0 (ac_sp F + S_V_OFF) ch (to_bytes (d_prog dh)) mh FR fc);
        [lia| exact Vh| (unfold u8ro; rewrite E1; exact PAYh)| exact MEMIh| exact U8P| | intros X; exfalso; apply X; reflexivity].
      intros _ m2 z10 z11 z12 V1 MI1 MU1 WM1.
      rewrite UPC in V1.
      destruct (COMMON m2 V1 MI1 MU1 WM1) as (MC2 & SV2 & LOC2 & PRA2 & EXK2).
      apply evt_done. apply implMD_ret. apply evt_done.
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM|]. split; [unfold DSL_SKIP; lia|]. split; [eexists; exact MC2|].
      split; [exact SV2|]. split; [exact LOC2|]. split; [exact PRA2|].
      eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

   
  Theorem S_A49_proof : S_A49.S_A49_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK49S BKK49S GZE GZFL GZRM GZRR HDF LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV TW
              Z49S hget0_siteS note_siteGS.
    unfold S_A49.S_A49_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 49%N
             flush_S_core BK49S BKK49S).
  Qed.
End ArmS49.

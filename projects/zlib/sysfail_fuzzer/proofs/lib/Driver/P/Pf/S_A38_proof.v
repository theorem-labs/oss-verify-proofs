(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
Import -(notations) GzStateS.
From Stdlib Require Import Strings.String.    
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzRepsC GzCallConcP GzSetparamsS GzCloseS GzqStmtPS GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError GzErrorS GzWriteRun GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS hget0_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A38.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model PA_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzWrErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitErrnoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import HStoreKitS S_A38_walk.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzRunFacts GzSetparamsM GzSetparamsRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunPf GzBoundS GzBoundS_proof GzWriteRunPf GzErrorRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSRefileP ZliftSExitP SysCellsP GzInHeapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzArmCallP GzArmCallPf GzRefileMachS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Lemma sd_pc_same38 : forall (d : DS), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma sd_pc_sd_pc38 : forall (d : DS) x y, sd_pc (sd_pc d x) y = sd_pc d y.
Proof. intros d x y. destruct d. reflexivity. Qed.
Lemma vm_rel_sd_pc38 : forall hp PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
Proof. intros hp PAY CFG d c x R. destruct d. unfold vm_rel in *. cbn in *. tauto. Qed.
Lemma vm_wf_sd_pc38 : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma cells_size_map_C8_38 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; cbn [map cells_size csize length]; [reflexivity| rewrite IH; lia]. Qed.

 
Lemma choice_state38 : forall (dd : DS) c', mv_pc c' = d_pc dd -> mv_frame_end c' = d_fe dd ->
  (if d_fe dd <=? d_pc dd then dd else sd_pc dd (d_pc dd + 1)) = sd_pc dd (u8_pc c').
Proof.
  intros dd c' E3 E5. unfold u8_pc. rewrite E3, E5.
  destruct (Z.leb_spec (d_fe dd) (d_pc dd)); destruct (Z.ltb_spec (d_pc dd) (d_fe dd)); try lia;
    [rewrite sd_pc_same38; reflexivity | reflexivity].
Qed.
Lemma choice_pc38 : forall (dd : DS) c', mv_pc c' = d_pc dd -> mv_frame_end c' = d_fe dd -> vm_wf dd ->
  d_op_off dd <= u8_pc c' <= d_fe dd /\ d_pc dd <= u8_pc c'.
Proof.
  intros dd c' E3 E5 WF. pose proof (vw_cur _ WF) as CUR. unfold u8_pc. rewrite E3, E5.
  destruct (Z.ltb_spec (d_pc dd) (d_fe dd)); lia.
Qed.
Lemma choice_val38 : forall (dd : DS) c', mv_pc c' = d_pc dd -> mv_frame_end c' = d_fe dd -> vm_wf dd ->
  u8_val c' (to_bytes (d_prog dd)) = (if d_fe dd <=? d_pc dd then 0 else znth (d_prog dd) (d_pc dd)).
Proof.
  intros dd c' E3 E5 WF. pose proof WF as WFc. destruct WFc as [WP _ WPL _ WCUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
  unfold u8_val. rewrite E3, E5.
  destruct (Z.ltb_spec (d_pc dd) (d_fe dd)); destruct (Z.leb_spec (d_fe dd) (d_pc dd)); try lia; try reflexivity.
  apply PA_fr_lib.zbyte_at_to_bytes; [exact WP | lia].
Qed.

Section Pres38.
  Context {rc : runConstT}.
   
  Lemma presS_mono38 : forall F (W W' : Z -> Prop) m m', presS F W m m' -> (forall a, W a -> W' a) -> presS F W' m m'.
  Proof using.
    intros F W W' m m' H S a Ha HC. apply H; [exact Ha|].
    unfold pclientS in *. destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2; apply S; exact X] | right; exact HC].
  Qed.
   
  Lemma presS_V_of_munch38 : forall F st L (Wl : list (Z * Z)) m m',
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_sp F - S_DS_FRAME ->
    munch Wl m m' -> wmono psegsS m m' -> Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> winVS F a) Wl ->
    presS F (winVS F) m m'.
  Proof using.
    intros F st L Wl m m' HP SPA MU WM FW a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, ~ winVS F x -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. apply Hx. apply F1. exact R. }
    apply OUT. unfold pclientS, winVS, PRELRO_LO, GLOBALS_TOP, S_V_OFF, S_DS_FRAME in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [exact H2| |].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - lia.
  Qed.
End Pres38.

 
Lemma mbind_ret_inv38 : forall {A B} (m : Prog.M A) (f : A -> Prog.M B) b,
  Prog.mbind m f = Prog.MRet b -> exists a, m = Prog.MRet a /\ f a = Prog.MRet b.
Proof.
  intros A B m f b H. destruct m as [a| bs k| c| k]; cbn in H;
    [exists a; split; [reflexivity| exact H]| discriminate H| discriminate H| discriminate H].
Qed.

 
Lemma gzsp_ret38 : forall g lv st (gh gh' : ZHooksS.zgS) r g',
  GzSetparamsM.gzsetparams_m (ZHooksS.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0))
    StrError.strerror_m g lv st gh = Prog.MRet ((r, g'), gh') ->
  r = Z_STREAM_ERROR \/ r = Z_OK \/ r = GzStateS.gz_err g'.
Proof.
  intros g lv st gh gh' r g' H. unfold GzSetparamsM.gzsetparams_m in H.
  match type of H with context [if ?c then _ else _] => destruct c end.
  { cbv [ZIface.sret] in H. injection H as E1 E2 E3. left. symmetry. exact E1. }
  cbv [ZIface.sbind] in H. apply mbind_ret_inv38 in H as ([g1 s1] & _ & H). cbn [fst snd] in H.
  match type of H with context [if ?c then _ else _] => destruct c end.
  { cbv [ZIface.sret] in H. injection H as E1 E2 E3. right. left. symmetry. exact E1. }
  apply mbind_ret_inv38 in H as ([[r1 g2] s2] & _ & H). cbn [fst snd] in H.
  match type of H with context [if ?c then _ else _] => destruct c end.
  { cbv [ZIface.sret] in H. injection H as E1 E2 E3. subst. right. right. reflexivity. }
  apply mbind_ret_inv38 in H as ([[r2 g3] s3] & _ & H). cbn [fst snd] in H.
  match type of H with context [if ?c then _ else _] => destruct c end;
    cbv [ZIface.sret] in H; injection H as E1 E2 E3; subst; [right; right; reflexivity | right; left; reflexivity].
Qed.

 
Lemma ztinv_t38 : forall (d : DS) sy e, ZtInvU.ztinv d -> GzRdErrno.erange e ->
  ZtInvU.ztinv (sd_t d (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) sy) e)).
Proof. intros d sy e Z HE. destruct d. destruct d_t. destruct Z as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & _). exact (conj Z1 (conj Z2 (conj Z3 (conj Z4 (conj Z5 (conj Z6 (conj Z7 (conj Z8 (conj Z9 (conj Z10 (conj Z11 (conj Z12 HE)))))))))))). Qed.

 
Lemma mf_zexit38 : forall (d d' : DS) hs k, ZliftSExitP.zexit_shape d d' ->
  d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + k -> d_pc d <= d_fe d -> 0 <= k -> mf k d (sd_h d' hs).
Proof.
  intros d d' hs k E A P K. rewrite E. destruct d. cbn in *.
  constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity).
Qed.

Lemma dinv_sd_pc38 : forall (d : DS) x, dinv d -> vm_wf (sd_pc d x) -> dinv (sd_pc d x).
Proof. intros d x [W L A H B I] W'. destruct d. constructor; cbn in *; assumption. Qed.

Lemma arm_room_sd_pc38 : forall (d : DS) x, arm_room d -> x <= d_fe d -> arm_room (sd_pc d x).
Proof. intros d x R X. destruct d. unfold arm_room in *. cbn in *. lia. Qed.

 
Lemma bv_signed_small38 : forall x, -2 <= x < 14 -> bv_signed (Z_to_bv 64 x) = x.
Proof.
  assert (H : forallb (fun k => Z.eqb (bv_signed (Z_to_bv 64 (Z.of_nat k - 2))) (Z.of_nat k - 2)) (seq 0 16) = true)
    by (vm_compute; reflexivity).
  intros x Hx. rewrite forallb_forall in H. specialize (H (Z.to_nat (x + 2)) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in H by lia. replace (x + 2 - 2) with x in H by lia. apply Z.eqb_eq. exact H.
Qed.

 
Module SpB38.
  Import -(notations) ZIface GzStateS.

  Definition spb38 (g : gzst) (r : Z * gzst) (kept : list N) : Prop :=
    (GzBoundS.gz_lowU g -> GzBoundS.gz_lowU (snd r)) /\ GzBoundS.gz_sum (snd r) <= GzBoundS.gz_sum g.

  Lemma spb_of38 : forall g h (r : Z * gzst) (k : list N),
    (GzBoundS.gz_lowU g -> GzBoundS.gz_lowU h) -> GzBoundS.gz_sum h <= GzBoundS.gz_sum g ->
    gz_pos (snd r) = gz_pos h -> gz_skip (snd r) = gz_skip h -> gz_have (snd r) = gz_have h -> spb38 g r k.
  Proof.
    intros g h r k L S P K H. unfold spb38, GzBoundS.gz_lowU, GzBoundS.gz_sum in *.
    rewrite P, K, H. split; [exact L | exact S].
  Qed.

  Lemma params_step_psh38 : forall g lv st,
    gz_pos (GzSetparamsM.params_step g lv st) = gz_pos g /\ gz_skip (GzSetparamsM.params_step g lv st) = gz_skip g
    /\ gz_have (GzSetparamsM.params_step g lv st) = gz_have g.
  Proof.
    intros g lv st. unfold GzSetparamsM.params_step.
    destruct (gz_strm g) as [|z ds|z st0]; [split; [|split]; reflexivity | | split; [|split]; reflexivity].
    match goal with |- context [DeflateGz.deflateParams_pm ?a ?b ?c ?d ?e] =>
      destruct (DeflateGz.deflateParams_pm a b c d e) as [ds' zr] end.
    split; [|split]; reflexivity.
  Qed.

  Lemma ZB5_38 : 0 <= Z_BLOCK <= 5.
  Proof. unfold Z_BLOCK. lia. Qed.

   
  Ltac spb_tail38 g g2 kk lv st W2 P2 L2 S2 :=
    destruct (gz_size g2 =? 0) eqn:SZ;
    [ eapply (GzWriteRunPf.gz_runL_bindN 0 0 0 0) with (R1 := fun a k' => a = (0, g2) /\ k' = kk);
        [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |];
      intros ? ? (-> & ->); cbv beta iota; replace (0 =? -1) with false by reflexivity;
      apply GzRunFacts.gz_runL_ret;
        [lia | lia | apply (spb_of38 g g2); [exact L2 | exact S2 | reflexivity | reflexivity | reflexivity]]
    | destruct (gz_avail_in g2 =? 0) eqn:AV;
      [ eapply (GzWriteRunPf.gz_runL_bindN 0 0 0 0)
          with (R1 := fun a k' => a = (0, GzSetparamsM.params_step g2 lv st) /\ k' = kk);
          [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |];
        intros ? ? (-> & ->); cbv beta iota; replace (0 =? -1) with false by reflexivity;
        apply GzRunFacts.gz_runL_ret;
          [lia | lia | apply (spb_of38 g g2);
             [exact L2 | exact S2 | exact (proj1 (params_step_psh38 g2 lv st))
             | exact (proj1 (proj2 (params_step_psh38 g2 lv st))) | exact (proj2 (proj2 (params_step_psh38 g2 lv st)))]]
      | eapply (GzWriteRunPf.gz_runL_bindN 1 1 0 0) with (R1 := spb38 g);
          [lia | lia | lia | |];
        [ eapply (GzWriteRunPf.gz_runL_bindN 1 1 0 0) with (R1 := spb38 g2); [lia | lia | lia | |];
          [ apply (GzRunFacts.gz_runL_perm 1 1 ZHooksD.G0 _ (gz_blks g2) kk (spb38 g2));
              [exact P2 | intros ? ? ? _ HH; exact HH |];
            apply (GzRunFacts.gz_runL_weaken 1 1 1 1 _ _ _ (GzWriteRun.wrel_b g2));
              [lia | lia | intros ? ? (_ & HL & HS); exact (conj HL HS) |
               apply GzCompRunPf.gz_comp_run_bufs_b; [exact W2 | exact ZB5_38 | apply Z.eqb_neq; exact SZ]]
          | let r2 := fresh "r2" in let g3 := fresh "g3" in let k3 := fresh "k3" in
            let L3 := fresh "L3" in let S3 := fresh "S3" in
            intros [r2 g3] k3 (L3 & S3); cbn [snd] in L3, S3; cbv beta iota;
            apply GzRunFacts.gz_runL_ret; [lia | lia |];
            destruct (r2 =? -1);
            [ apply (spb_of38 g g3);
                [intros HH; exact (L3 (L2 HH)) | clear - S2 S3; lia | reflexivity | reflexivity | reflexivity]
            | apply (spb_of38 g g3);
                [intros HH; exact (L3 (L2 HH)) | clear - S2 S3; lia
                | exact (proj1 (params_step_psh38 g3 lv st)) | exact (proj1 (proj2 (params_step_psh38 g3 lv st)))
                | exact (proj2 (proj2 (params_step_psh38 g3 lv st)))] ] ]
        | let r2 := fresh "r2" in let g4 := fresh "g4" in let k4 := fresh "k4" in
          let L4 := fresh "L4" in let S4 := fresh "S4" in
          intros [r2 g4] k4 (L4 & S4); cbn [snd] in L4, S4; cbv beta iota;
          destruct (r2 =? -1); apply GzRunFacts.gz_runL_ret;
          [lia | lia | apply (spb_of38 g g4); [exact L4 | exact S4 | reflexivity | reflexivity | reflexivity]
          | lia | lia | apply (spb_of38 g g4); [exact L4 | exact S4 | reflexivity | reflexivity | reflexivity]] ] ] ].

   
  Lemma gzsp_run_b38 : forall g lv st, (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    GzBoundS.gz_bndU g -> gz_u32 (gz_have g) ->
    GzRunFacts.gz_runL 9 9 ZHooksD.G0
      (fun hk => GzSetparamsM.gzsetparams_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g lv st)
      (gz_blks g) (spb38 g).
  Proof.
    intros g lv st WOK BND HU. unfold GzSetparamsM.gzsetparams_m.
    destruct (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0)) || negb (gz_direct g =? 0))
      eqn:C.
    { apply GzRunFacts.gz_runL_ret;
        [lia | lia | apply (spb_of38 g g); [exact (fun H => H) | lia | reflexivity | reflexivity | reflexivity]]. }
    assert (MW : gz_mode g = GZ_WRITE).
    { apply orb_false_iff in C as [C _]. apply orb_false_iff in C as [C _]. apply negb_false_iff, Z.eqb_eq in C. exact C. }
    pose proof (WOK MW) as W. pose proof W as (WK & XA & XB & XC).
    eapply (GzWriteRunPf.gz_runL_bindN 0 0 9 9);
      [lia | lia | lia | exact (GzErrorRun.gz_error_none_runL ZHooksD.G0 g Z_OK (gz_blks g) XA (Permutation_refl _)) |].
    intros g1 k1 (P1 & E1). subst g1.
    pose proof (GzErrorRun.gz_error_m_wokw g Z_OK None None W) as W1.
    destruct (GzErrorRun.gz_error_m_errmsg g Z_OK None None) as (e & mm & EM & _).
    assert (Q1 : gz_pos (gz_error_m g Z_OK None None) = gz_pos g /\ gz_skip (gz_error_m g Z_OK None None) = gz_skip g
                 /\ gz_have (gz_error_m g Z_OK None None) = gz_have g)
      by (rewrite EM; split; [|split]; reflexivity).
    set (g1 := gz_error_m g Z_OK None None) in *.
    destruct Q1 as (QP & QK & QH).
    assert (L1 : GzBoundS.gz_lowU g -> GzBoundS.gz_lowU g1)
      by (unfold GzBoundS.gz_lowU; rewrite QP, QK, QH; exact (fun H => H)).
    assert (S1 : GzBoundS.gz_sum g1 <= GzBoundS.gz_sum g) by (unfold GzBoundS.gz_sum; rewrite QP, QK, QH; lia).
    destruct ((lv =? gz_level g1) && (st =? gz_strategy g1)).
    { apply GzRunFacts.gz_runL_ret;
        [lia | lia | apply (spb_of38 g g1); [exact L1 | exact S1 | reflexivity | reflexivity | reflexivity]]. }
    destruct (gz_skip g1 =? 0) eqn:SK.
    -  
      eapply (GzWriteRunPf.gz_runL_bindN 0 0 1 1) with (R1 := fun a k => a = (0, g1) /\ k = k1);
        [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |].
      intros a k (-> & ->). cbv beta iota. replace (0 =? -1) with false by reflexivity.
      eapply GzRunFacts.gz_runL_weaken with (n := if gz_size g1 =? 0 then 0 else 1) (j := 1);
        [destruct (gz_size g1 =? 0); lia | lia | intros a k HR; exact HR |].
      spb_tail38 g g1 k1 lv st W1 P1 L1 S1.
    -  
      pose proof W1 as ((_ & _ & _ & _ & SK1 & _) & _).
      assert (BND1 : GzBoundS.gz_bndU g1).
      { destruct BND as [BL BS]. split; [exact (L1 BL) | clear - S1 BS; lia]. }
      assert (HU1 : gz_u32 (gz_have g1)) by (rewrite QH; exact HU).
      eapply (GzRunFacts.gz_runLd_bind (fun r => if gz_size (snd r) =? 0 then 7 else 8)
                (fun r => if gz_size (snd r) =? 0 then 0 else 1) 8 1 9);
        [lia | intros a; destruct (gz_size (snd a) =? 0); lia | |].
      + eapply GzRunFacts.gz_runLd_perm with (R := GzWriteRun.wrel_b g1); [exact P1 | |].
        * intros a k k' Pk ((Wa & Pa & Sa & Ea) & Ba).
          split; [split; [exact Wa | split; [eapply Permutation_trans; [exact Pa | exact Pk] | split; [exact Sa | exact Ea]]]
                 | exact Ba].
        * apply GzCompRunPf.gz_zero_run_fine_b; [exact W1 | apply Z.eqb_neq in SK; lia | exact BND1 | exact HU1].
      + intros [r1 g2] k2 ((W2 & P2 & _ & _) & L2 & S2). cbv beta iota. cbn [snd] in W2, P2, L2, S2 |- *.
        assert (L2' : GzBoundS.gz_lowU g -> GzBoundS.gz_lowU g2) by (intros H; exact (L2 (L1 H))).
        assert (S2' : GzBoundS.gz_sum g2 <= GzBoundS.gz_sum g) by (clear - S1 S2; lia).
        destruct (r1 =? -1).
        * apply GzRunFacts.gz_runL_ret; [destruct (gz_size g2 =? 0); lia | lia |
            apply (spb_of38 g g2); [exact L2' | exact S2' | reflexivity | reflexivity | reflexivity]].
        * spb_tail38 g g2 k2 lv st W2 P2 L2' S2'.
  Qed.
End SpB38.

 
Lemma gzsp_le_at_walk38 : 0 <= 32 + 20480 <= ArmStmtS.ARM_STACK_S.
Proof. unfold ArmStmtS.ARM_STACK_S. lia. Qed.

Section ArmS38.
  Context {rc : runConstT}.
   
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable librep    : mem -> dstate bptr DslZlibS.zt DslZlibS.zobj -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
   
  Variable GZSETPARAMS_STACK_S : Z.

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
   
  Hypothesis TW : towrite_stmt.
   
  Hypothesis Z38 : zstepS 38%N = GzCfgArmsS.op_gz_setparams raw_malloc raw_free ps_so set_so_ps StrError.strerror_m
                                   (@GzErrorS.gz_error_h).
  Hypothesis BK38 : bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 38%N.
  Hypothesis BKK38 : blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 38%N.
   
  Hypothesis HG0 : hget0_siteS.hget0_siteS_stmt.
  Hypothesis NOTE : note_siteGS.note_siteGS_stmt.
  Hypothesis GZE : GzqStmtPS.gzerror_stmtPS.
   
  Hypothesis GZSP : @GzSetparamsS.gzsetparams_stmtP rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
                      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
                      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_bmap
                      GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC StrError.strerror_m AddrPS.f_gzsetparams
                      GZSETPARAMS_STACK_S.
  Hypothesis GZSP_LE : 0 <= GZSETPARAMS_STACK_S <= ArmStmtS.ARM_STACK_S.
  

  Hypothesis RUNM : GzSetparamsRun.gzsetparams_run_mode_stmt.

   
  Lemma S_ARM_ENTRY_38 : S_ARM_ENTRY 38%N = (addr! (AddrPS.f_dsl_step + 0x1a7c)).
  Proof using. reflexivity. Qed.

  Lemma arm38_x : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 38%N.
  Proof using GZE GZSP GZSP_LE HG0 LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV NOTE RUNM TW Z38.
    unfold arm_stmtSx.
    intros F d s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
      AOK MI DI AR NB LSV SVC LOC Egp Etp FC FS GZROOM XK.
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e].
    unfold z_stepS. cbn [N.eqb N.leb Pos.eqb Pos.leb Pos.compare].
    replace ((28 <=? 38)%N) with true by reflexivity.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge SysState.FILE_MAX (SysState.sysm_file_size (zt_sys (d_t d)))) (proj1 (FS ltac:(lia)))).
    rewrite Z38. unfold GzCfgArmsS.op_gz_setparams.
    destruct MI as [c MC].
     
    rewrite S_ARM_ENTRY_38. unfold wz.
    apply PA_fr_lib.implM_prefix'.
    zstep. zstep. zstep. zstep.
    apply evt_done.
     
    eapply implMD_bind.
    { eapply (HG0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp LR_FRAME LR_VM LR_KINDS
                LR_HP_NZ F d s m c K_GZ);
        [exact AOK | exact MC | cbn; tauto]. }
    intros w d1 s1 ms1 HPO.
    destruct HPO as (y13 & y14 & y15 & y16 & m1 & -> & -> & ED & MC1 & A0R & FOUND & MU1 & WM1 & PR1).
    cbn [fst snd] in ED, MC1, A0R, FOUND |- *.
     
    set (b0 := if d_fe d1 <=? d_pc d1 then 0 else znth (d_prog d1) (d_pc d1)).
    set (d2 := if d_fe d1 <=? d_pc d1 then d1 else sd_pc d1 (d_pc d1 + 1)).
    unfold dsl_choice.
    match goal with |- implM _ _ _ _ ?MS0 =>
      eapply implMD_bind with (Q1 := fun r s' ms' => r = ((Z.to_N b0 mod 14)%N, d2) /\ s' = s /\ ms' = MS0);
      [ eapply implMD_bind with (Q1 := fun r s' ms' => r = (b0, d2) /\ s' = s /\ ms' = MS0);
        [ unfold dsl_u8; apply implMD_pure; apply evt_done; split; [| split; reflexivity];
          unfold b0, d2; destruct (d_fe d1 <=? d_pc d1); reflexivity
        | intros a d' s' ms' (EA & -> & ->); injection EA as -> ->;
          apply implMD_ret; apply evt_done; split; [reflexivity | split; reflexivity] ]
      | ] end.
    intros lvn d2' s2' ms2 (ES & -> & ->). injection ES as -> ->.
    set (b1 := if d_fe d2 <=? d_pc d2 then 0 else znth (d_prog d2) (d_pc d2)).
    set (d3 := if d_fe d2 <=? d_pc d2 then d2 else sd_pc d2 (d_pc d2 + 1)).
    match goal with |- implM _ _ _ _ ?MS0 =>
      eapply implMD_bind with (Q1 := fun r s' ms' => r = ((Z.to_N b1 mod 9)%N, d3) /\ s' = s /\ ms' = MS0);
      [ eapply implMD_bind with (Q1 := fun r s' ms' => r = (b1, d3) /\ s' = s /\ ms' = MS0);
        [ unfold dsl_u8; apply implMD_pure; apply evt_done; split; [| split; reflexivity];
          unfold b1, d3; destruct (d_fe d2 <=? d_pc d2); reflexivity
        | intros a d' s' ms' (EA & -> & ->); injection EA as -> ->;
          apply implMD_ret; apply evt_done; split; [reflexivity | split; reflexivity] ]
      | ] end.
    intros svn d3' s3' ms3 (ES & -> & ->). injection ES as -> ->.
    cbv zeta.
     
    pose proof MC1 as (LA & LBL & V1 & REL1 & WF1 & CH1 & SCR1 & HP1 & CB1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB1 & IB2 & IB3
                       & ERR1 & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1 & AUX1 & _).
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof REL1 as (E1 & E2 & E3 & E4 & E5 & _).
    set (c1 := set_pc c (hget0_siteS.hget0_pcS d)) in *.
    set (P := to_bytes (d_prog d1)).
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    destruct (PA_lib.u8_pre_ofA hp F d1 s m1 c1 LA LBL AOK V1 REL1 WF1 CH1 HP1 IB1 IB2 IB3) as (WFC1 & PRE & _ & _).
    assert (PB : u8ro psegsS m1 (mv_prog c1) P) by (unfold u8ro; rewrite E1; exact PAY1).
     
    replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x1a8c)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x1a8c)))
      by (apply bv_eq; vm_compute; reflexivity).
    unfold wz.
    apply PA_fr_lib.implM_prefix'.
    eapply (seg38_c1 _ (ac_sp F + S_V_OFF) c1 P m1); [exact V1 | exact PB | exact MEMI1 | exact PRE |].
    intros m2 z12 z13 z14 V2 MI2 MU2 WM2.
    assert (D1E : d_pc d1 = hget0_siteS.hget0_pcS d /\ d_fe d1 = d_fe d) by (rewrite ED; destruct d; split; reflexivity).
    assert (D2E : d2 = sd_pc d1 (u8_pc c1)) by (unfold d2; exact (choice_state38 d1 c1 E3 E5)).
    pose proof (choice_pc38 d1 c1 E3 E5 WF1) as UPC.
    assert (U8V : u8_val c1 P = b0) by (unfold P, b0; exact (choice_val38 d1 c1 E3 E5 WF1)).
    clearbody d2. subst d2.
    set (c2 := set_pc c1 (u8_pc c1)).
    assert (MC2 : MemInvSc librep hp F (sd_pc d1 (u8_pc c1)) s m2 c2).
    { refine (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d1 (sd_pc d1 (u8_pc c1)) s m1 m2
                [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] c1 c2
                AOK MC1 MU2 WM2 _ MI2 _ V2 (vm_rel_sd_pc38 _ _ _ _ _ _ REL1) _ eq_refl eq_refl _ _ _ _ _ _ _ _ _);
        try (destruct d1; reflexivity); try (destruct d1; apply Z.le_refl).
      - unfold PA_fr_lib.wbelow. apply Forall_cons; [| apply Forall_nil].
        cbn. unfold ARM_STACK_S, S_DS_FRAME, S_V_OFF in *. lia.
      - eapply (stk_transport_disjoint psegsS); [exact ST1 | exact MU2 | exact WM2 |].
        eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
          [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia | unfold S_V_OFF; lia].
      - apply vm_wf_sd_pc38; [exact WF1 | lia]. }
     
    pose proof MC2 as (LA2 & LBL2 & V2' & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB21 & IB22
                       & IB23 & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & _).
    pose proof REL2 as (E21 & E22 & E23 & E24 & E25 & _).
    assert (P2E : to_bytes (d_prog (sd_pc d1 (u8_pc c1))) = P) by (unfold P; destruct d1; reflexivity).
    destruct (PA_lib.u8_pre_ofA hp F _ s m2 c2 LA2 LBL2 AOK V2' REL2 WF2 CH2 HP2 IB21 IB22 IB23) as (WFC2 & PRE2 & _ & _).
    rewrite P2E in PRE2.
    assert (PB2 : u8ro psegsS m2 (mv_prog c2) P) by (unfold u8ro; rewrite E21; rewrite <- P2E; exact PAY2).
    eapply (seg38_c2 _ (ac_sp F + S_V_OFF) c2 P m2); [exact V2' | exact PB2 | exact MEMI2 | exact PRE2 |].
    intros m3 z10 z11 z12' V3 MI3 MU3 WM3.
    pose proof WF2 as WF2c. destruct WF2c as [WP2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL2 WH2 _ _ _ _].
    assert (D3E : d3 = sd_pc (sd_pc d1 (u8_pc c1)) (u8_pc c2)) by (unfold d3; exact (choice_state38 _ c2 E23 E25)).
    pose proof (choice_pc38 _ c2 E23 E25 WF2) as UPC2.
    assert (U8V2 : u8_val c2 P = b1) by (rewrite <- P2E; unfold b1; exact (choice_val38 _ c2 E23 E25 WF2)).
    clearbody d3. subst d3.
    set (c3 := set_pc c2 (u8_pc c2)).
    set (d3 := sd_pc (sd_pc d1 (u8_pc c1)) (u8_pc c2)) in *.
    assert (MC3 : MemInvSc librep hp F d3 s m3 c3).
    { refine (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F (sd_pc d1 (u8_pc c1)) d3 s m2 m3
                [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] c2 c3
                AOK MC2 MU3 WM3 _ MI3 _ V3 (vm_rel_sd_pc38 _ _ _ _ _ _ REL2) _ eq_refl eq_refl _ _ _ _ _ _ _ _ _);
        try (unfold d3; destruct d1; reflexivity); try (unfold d3; destruct d1; apply Z.le_refl).
      - unfold PA_fr_lib.wbelow. apply Forall_cons; [| apply Forall_nil].
        cbn. unfold ARM_STACK_S, S_DS_FRAME, S_V_OFF in *. lia.
      - eapply (stk_transport_disjoint psegsS); [exact ST2 | exact MU3 | exact WM3 |].
        eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
          [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia | unfold S_V_OFF; lia].
      - unfold d3. apply vm_wf_sd_pc38; [exact WF2 | lia]. }
     
    assert (MU13 : munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] m1 m3).
    { intros x Hx. rewrite (MU3 x Hx). exact (MU2 x Hx). }
    pose proof (wmono_trans psegsS _ _ _ WM2 WM3) as WM13.
    assert (TR : forall A cs, rw_cells psegsS m A cs -> A + Z.of_nat (cells_size cs) <= ac_sp F -> rw_cells psegsS m3 A cs).
    { intros A cs H HA.
      eapply (rw_cells_transport psegsS); [| exact MU13 | exact WM13 |].
      - eapply (rw_cells_transport psegsS); [exact H | exact MU1 | exact WM1 |].
        eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
          [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia | unfold S_V_OFF; lia].
      - eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
          [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia | unfold S_V_OFF; lia]. }
    assert (SV3 : rw_cells psegsS m3 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv))
      by (apply TR; [exact SVC | rewrite cells_size_map_C8_38, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF; lia]).
    assert (LOC3 : rw_cells psegsS m3 (ac_sp F - S_DS_FRAME) [CB 232 loc])
      by (apply TR; [exact LOC | cbn; unfold S_DS_FRAME; lia]).
    assert (PRA3 : presS F (winArmS F) m m3).
    { apply (PA_fr_lib.presS_trans F (winArmS F) m m1 m3).
      - eapply presS_mono38; [exact PR1 | intros a Ha; left; exact Ha].
      - eapply presS_mono38; [| intros a Ha; left; exact Ha].
        eapply (presS_V_of_munch38 F s (LA ++ LBL) _ m1 m3); [exact HP1 | | exact MU13 | exact WM13 |].
        + unfold ARM_STACK_S, S_DS_FRAME in *. lia.
        + apply Forall_cons; [| apply Forall_nil].
          cbn. intros x38 Hx38. unfold winVS, S_V_OFF in *. lia. }
    assert (PCB : d_pc d <= u8_pc c2 <= d_fe d).
    { destruct D1E as [DP DF].
      assert (d_pc d <= hget0_siteS.hget0_pcS d) by (unfold hget0_siteS.hget0_pcS; destruct (d_pc d <? d_fe d); lia).
      change (d_fe (sd_pc d1 (u8_pc c1))) with (d_fe d1) in UPC2.
      change (d_pc (sd_pc d1 (u8_pc c1))) with (u8_pc c1) in UPC2. lia. }
    assert (ED3 : d3 = sd_pc d (u8_pc c2)) by (unfold d3; rewrite ED, !sd_pc_sd_pc38; reflexivity).
    assert (MF3 : mf 0 d d3) by (rewrite ED3; apply mf_sd_pc37; exact PCB).
    pose proof AR as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    subst gp tp.
     
    eapply (seg38_br _ (hget0_siteS.hget0_a0S c w) m3); [exact A0R | |].
    -  
      intros A0Z.
      destruct w as [[slot e]|].
      { exfalso. destruct FOUND as (_ & _ & _ & _ & _ & POS). lia. }
      apply evt_done. cbn iota. apply implMD_ret. apply evt_done.
      unfold arm_postS. do 27 eexists. exists FR, fc, m3, loc.
      split; [reflexivity|]. split; [exact FC|]. split; [unfold DSL_SKIP; lia|].
      split; [exists c3; exact MC3|]. split; [exact SV3|]. split; [exact LOC3|]. split; [exact PRA3|].
      eapply mf_arm_frame; [exact MF3 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
    -  
      intros A0NZ.
      destruct w as [[slot e]|]; [| exfalso; apply A0NZ; reflexivity].
      destruct FOUND as (SL & EE & EK & EP & HPP & POS).
      destruct (proj1 (MemInvSc_NL librep hp F _ s m3 c3) MC3) as (LA3 & LBL3 & NL3 & LR3).
      pose proof NL3 as (V3' & REL3 & WF3 & CH3 & SCR3 & HP3 & CB3 & AEF3 & SO3 & PAY3 & CFG3 & IB31 & IB32 & IB33 & ERR3
                         & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & GB3).
      lazymatch type of GB3 with _ /\ _ => destruct GB3 as [GB3 ASTRm] | _ => idtac end.
      pose proof WF3 as WF30. destruct WF30 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL3 WH3 _ _ _ _].
      assert (DH3 : d_h d3 = d_h d) by (rewrite ED3; destruct d; reflexivity).
      assert (EN : nthN slot (d_h d3) h_empty = e) by (rewrite DH3; symmetry; exact EE).
      assert (EIN : In e (d_h d3)) by (rewrite <- EN, nthN_nth; apply nth_In; rewrite WHL3; lia).
      destruct (LR_KINDS m3 _ (pws c3) LA3 LBL3 LR3) as (KE & KG & _).
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ EK) as (g & HPG).
      assert (HPG3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite EN; exact HPG).
      pose proof (KG slot g SL HPG3) as GHI.
      set (pv := nthN slot (pws c3) 0) in *.
      change (hget0_siteS.hget0_a0S c (Some (slot, e))) with pv in *.
      pose proof GHI as (GR & GRD & GWR).
      pose proof (gzrep_cells37 GzRepsC.gz_defrepC GzRepsC.gz_infrepC m3 _ pv g GR)
        as (CM & CS & CW & CE & (ma & CMSG) & BIS & P0 & P248 & GRG & GMODE).
      pose proof BIS as (k0 & Hk0 & HA0 & Hn0).
      assert (K0L : In k0 LBL3) by exact (LibBlkMap.bmap_In _ _ _ _ Hk0).
      assert (K0F : In k0 (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; right; exact K0L).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 K0F) as (KR1 & _ & KR3 & KR4 & KR5).
      assert (PVA : pv + 248 <= ATOP) by (clear - KR4 HA0 Hn0; lia).
      assert (SPA : ATOP <= ac_sp F - S_DS_FRAME) by (clear - ALO ARS; unfold ARM_STACK_S in ARS; lia).
      assert (SPH : ac_sp F + S_TR_FRAME <= 2^47) by (clear - ATR AB47; lia).
      pose proof (LR_BLKS m3 _ (pws c3) LA3 LBL3 LR3) as (PB3 & LBR3).
      assert (DI3 : dinv d3) by (rewrite ED3; apply dinv_sd_pc38; [exact DI | rewrite <- ED3; exact WF3]).
      pose proof (di_ids _ DI3) as [LT3 ND3].
      assert (AR3 : arm_room d3) by (rewrite ED3; apply arm_room_sd_pc38; [exact AR | lia]).
      assert (NDL3 : List.NoDup (map blk_id LBL3)).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND. rewrite !map_app in ND.
        exact (nodup_app_r37 _ _ (nodup_app_r37 _ _ ND)). }
       
      eapply seg38_call. apply evt_done.
       
      cbv iota. rewrite HPG. cbv iota zeta.
      pose proof (u8_val_range c1 P) as UV1. rewrite U8V in UV1.
      pose proof (u8_val_range c2 P) as UV2. rewrite U8V2 in UV2.
      assert (LVE : Z.of_N (Z.to_N b0 mod 14) - 2 = b0 mod 14 - 2) by (rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity).
      assert (STE : Z.of_N (Z.to_N b1 mod 9) - 2 = b1 mod 9 - 2) by (rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity).
      rewrite LVE, STE, U8V, U8V2.
      set (lvl := b0 mod 14 - 2) in *. set (stg := b1 mod 9 - 2) in *.
      assert (LVR : -2 <= lvl <= 11) by (unfold lvl; pose proof (Z.mod_pos_bound b0 14 ltac:(lia)); lia).
      assert (STR : -2 <= stg <= 6) by (unfold stg; pose proof (Z.mod_pos_bound b1 9 ltac:(lia)); lia).
       
      assert (SW3 : SysState.sys_wf (DslZlibS.zt_sys (d_t d3))) by exact (SysCellsP.sys_cells_wf _ _ _ _ SYS3).
      assert (WOK : gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) by (intros MW; exact (proj1 (proj2 (GWR MW)))).
      pose proof (RUNM g lvl stg WOK) as RUN.
      

      assert (BG : GzBoundS.gz_runU (d_steps d - 1) g).
      { destruct GZROOM as (_ & GRM). apply (GRM slot g SL). rewrite <- EE. exact HPG. }
      assert (STP : 0 <= d_steps d - 1 <= GzBoundS.GZ_STEPS_MAX).
      { pose proof (di_wf _ DI) as WFd. pose proof (vw_steps _ WFd) as STV1. pose proof (vw_budget _ WFd) as STV2.
        pose proof (vw_step_max _ WFd) as STV3. destruct GZROOM as (STV0 & _).
        unfold GzBoundS.GZ_STEPS_MAX. clear - STV0 STV1 STV2 STV3. lia. }
      pose proof (SpB38.gzsp_run_b38 g lvl stg WOK (GzBoundS_proof.gz_runU_bnd _ g STP BG) (proj1 GRG)) as RUNB.
      destruct (RUN (ZHooksS.gs0 d3) SW3) as (a & gh' & es & E & _ & _ & _ & _ & TK & NT & _ & _ & _ & HR).
      destruct (RUNB (ZHooksS.gs0 d3) SW3) as (ab & ghb & esb & EB & _ & _ & _ & _ & _ & _ & _ & _ & _ & HB).
      cbv beta in E, EB. rewrite E in EB. injection EB as EAB EGB. subst ab ghb.
      destruct a as [r g'].
      pose proof (gzsp_ret38 g lvl stg _ _ r g' E) as RCASE.
      destruct HR as ((PKG & SELF') & GM). cbn [snd] in PKG, SELF', GM.
      destruct HB as (BLW & BSM). cbn [snd] in BLW, BSM.
       
      eapply implMD_bind.
      { refine (@ZliftSRefileP.zliftS_refile _ raw_malloc raw_free psegsS _ ZHooksD.G0 _ snd (GzSetparamsRun.sprel_m g) 9 9 d3
                  slot g s _ _ RUN _ SW3 HPG3 PB3 ND3 LT3 _ _ _).
        - intros ax kept ((PK0 & _) & _). exact PK0.
        - pose proof (vw_alloc_n _ WF3) as WA. lia.
        - destruct AR3 as (_ & AR32 & _). unfold ARM_TICKS_MAX in AR32. lia.
        - refine (ZliftSExitErrnoP.zliftS_exit_implM_errno psegsS _ ZHooksD.G0 _ d3 (r, g') gh' s _ _ E _).
           
          assert (OUTV : forall a, ExitKitP.exit_kit_cellsP a -> outside [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] a).
          { intros a Ha. pose proof (ExitKitP.exit_kit_cells_imgP a Ha) as (I1 & _).
            pose proof (@ATOP_range rc) as ARG. unfold ATOP_MIN, ATOP_MAX in ARG.
            cbn. split; [| exact I]. unfold S_V_OFF.
            clear - I1 ARG ALO ARS. unfold ARM_STACK_S, S_DS_FRAME in ARS. lia. }
          pose proof (ExitKitP.exit_kitP_munch _ m2 m3 MU3
                        WM3 OUTV (ExitKitP.exit_kitP_munch _ m1 m2 MU2 WM2 OUTV
                                    (ExitKitP.exit_kitP_munch _ m m1 MU1 WM1 OUTV XK))) as XK3.
          pose proof (proj2 (proj2 XK3)) as LOC3'.
          assert (DR : 0 <= GZSETPARAMS_STACK_S <= ARM_STACK_S) by exact GZSP_LE.
          destruct (GzArmCallP.gzarm_sp_room F GZSETPARAMS_STACK_S AOK DR) as (DLO & SP16).
          refine (GZSP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m3 s d3 (ac_lb F ++ LA3) LBL3 pv g lvl stg
                    (ac_lo F) (ac_ab F) _ POS _ _ _ _ _ _).
          + apply unsigned_lit. lia.
          + apply bv_signed_small38. lia.
          + unfold gz_s32. lia.
          + apply bv_signed_small38. lia.
          + unfold gz_s32. lia.
          + split; [exact GHI | exact (GzInHeapS.gz_in_heap_slotS d3 [] LBL3 slot g HPG3 ND3 PB3 LBR3 NDL3)].
          + refine (GzArmCallP.minv_gz_call_pre librep hp F d3 s m3 c3 LA3 LBL3 (GzArmCallP.gzarm_sp F) GZSETPARAMS_STACK_S
                      GzSetparamsS.GZSETPARAMS_TICKS _ fc AOK NL3 LR3 LR_BLKS DI3 AR3 _ DLO _ SP16 _ _ FC LOC3').
            * lia.
            * lia.
            * unfold GzSetparamsS.GZSETPARAMS_TICKS, ARM_TICKS_MAX. lia.
            * rewrite unsigned_lit by lia. reflexivity. }
       
      intros rg d' s' ms' ((POST & FA & ZX & TKD & SO' & EZ') & RF).
      cbn [fst snd] in FA, ZX, TKD, RF, EZ'. subst rg.
      unfold GzSetparamsS.gzsetparams_post in POST. cbv beta iota in POST |- *.
      destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' & LBL'
                        & -> & GPOST & BK & LK & GH').
      pose proof GPOST as ((MI' & STK' & AUX' & RH' & LRB' & RP' & SYSC' & ERRC' & SCH' & KEEP') & XP' & NDB' & IDS').
      assert (ALN : 0 <= d_alloc_n d' < 2^31).
      { rewrite TKD, TK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        pose proof (vw_alloc_n _ WF3) as WA. destruct AR3 as (_ & AR32 & _). unfold ARM_TICKS_MAX in AR32.
        clear - WA AR32 NT.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
      assert (SPR : ac_lo F <= GzArmCallP.gzarm_sp F <= GzArmCallP.gzarm_sp F)
        by (unfold GzArmCallP.gzarm_sp, ARM_STACK_S in *; lia).
      assert (XIN : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d3) LBL3) pv g a -> in_block LBL3 a).
      { intros a [Ha|(b & k & Hb & _ & Hk & Hr)].
        - exists k0. split; [exact K0L | clear - Ha HA0 Hn0; lia].
        - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk) | exact Hr]. }
      destruct (GzArmCallPf.minv_of_gz_call_post hp F d3 d' s s' m3 m' c3 LA3 LBL3 LBL' _ (GzArmCallP.gzarm_sp F) fc'
                  AOK SPR NL3 GPOST XIN ZX ALN SO') as (NL' & PRC & MAG & FRM' & NDB'' & IDS'').
       
      cbn [snd] in RF.
      pose proof RF as (FB & nb & INCF & EB' & DH' & PERM' & NDB3 & FRESH).
      assert (NDL' : List.NoDup (map blk_id LBL')).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH') as ND. rewrite !map_app in ND.
        exact (nodup_app_r37 _ _ ND). }
      destruct (ZliftSRefileP.refile_lbl d3 d' FB nb LBL3 LBL' EB' LBR3 LRB' ND3 NDB' NDL' LK) as (NL & EL' & LRNB).
      destruct (GzRefileMachS.refile_mach hp F d3 d' s s' m3 m' c3 LA3 LBL3 LBL' (GzArmCallP.gzarm_sp F) fc' slot g g' 9
                  AOK SPR NL3 GPOST SL HPG3 BIS PB3 ND3 LBR3 RF) as (M2 & M3).
      set (HE4 := {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |} : handle DslZlibS.zobj).
      set (HS4 := set_nthN slot (d_h d') HE4).
      set (d4 := sd_h d' HS4).
      assert (ET' : d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d3) (DslZlibS.zt_sys (d_t d')))
                                                   (DslZlibS.zt_errno (d_t d'))) by exact (f_equal d_t ZX).
      assert (EA' : d_arena d' = d_arena d3) by exact (f_equal d_arena ZX).
      assert (OB' : d_out_bytes d' = d_out_bytes d3) by exact (f_equal d_out_bytes ZX).
      assert (PC4 : d_pc d4 <= d_fe d4).
      { change (d_pc d4 <= d_fe d4) with (d_pc d' <= d_fe d'). rewrite ZX. exact (proj1 AR3). }
      assert (ALB : d_alloc_n d3 <= d_alloc_n d' <= d_alloc_n d3 + 9).
      { rewrite TKD, TK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        pose proof (vw_alloc_n _ WF3) as WA. destruct AR3 as (_ & AR32 & _). unfold ARM_TICKS_MAX in AR32.
        clear - WA AR32 NT.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
      assert (ER' : GzRdErrno.erange (DslZlibS.zt_errno (d_t d'))).
      { rewrite EZ'. refine (GzWrErrno.gzsetparams_m_errno ZHooksD.G0 g lvl stg (ZHooksS.gs0 d3) _ gh' _ E).
        pose proof (LR_ZTINV _ _ _ _ _ LR3) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ERZ3). exact ERZ3. }
      assert (ZT4 : ZtInvU.ztinv d4).
      { pose proof (ztinv_t38 d3 (DslZlibS.zt_sys (d_t d')) (DslZlibS.zt_errno (d_t d')) (LR_ZTINV _ _ _ _ _ LR3) ER') as ZT3.
        refine (ztinv_refile37 _ d4 slot HE4 ZT3 _ _ _ _ _).
        - change (d_t d4) with (d_t d'). rewrite ET'. reflexivity.
        - change (d_h d4) with HS4. unfold HS4. rewrite DH'. reflexivity.
        - intros z ds H. unfold HE4 in H. discriminate H.
        - intros z st0 H. unfold HE4 in H. discriminate H.
        - intros g0 Hp. unfold HE4 in Hp. cbn [h_p] in Hp. injection Hp as Eg0. subst g0.
          unfold HE4. cbn [h_n].
          pose proof (LR_ZTINV _ _ _ _ _ LR3) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZSM & _).
          destruct (ZSM e g EIN HPG) as [[MM NN]|[MM NN]]; [left | right]; (split; [rewrite GM; exact MM | exact NN]). }
      assert (LR4 : librep m' d4 (pws c3) LA3 LBL').
      { refine (LR_REFILE_GZ m3 m' d3 d4 (pws c3) LA3 LBL3 LBL' slot g g' (DslZlibS.zt_sys (d_t d')) (DslZlibS.zt_errno (d_t d'))
                  FB nb NL LR3 SL HPG3 _ _ _ INCF _ EL' LRNB ND3 _ _ ZT4 _ M2 M3).
        - change (d_h d4) with HS4. unfold HS4, HE4. rewrite DH', EN. reflexivity.
        - change (d_t d4) with (d_t d'). exact ET'.
        - change (d_arena d4) with (d_arena d'). exact EA'.
        - change (d_blocks d4) with (d_blocks d'). exact EB'.
        - change (d_blocks d4) with (d_blocks d'). exact NDB'.
        - change (d_blocks d4) with (d_blocks d'). change (d_h d4) with HS4.
          unfold HS4, HE4. rewrite DH'. unfold ZliftSRefileP.gz_refile_h in PERM'. rewrite EN in PERM'. exact PERM'.
        - exact (proj1 GH'). }
       
      pose proof NL' as (V' & REL' & WF' & _ & _ & HP' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI' & ST' & _).
      pose proof WF' as WF'0. destruct WF'0 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL' WH' _ _ _ _].
      assert (HSR' : hs_rel hp (d_h d') (mv_h c3)).
      { pose proof REL' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                            & _ & _ & H & _). exact H. }
      assert (EN' : nthN slot (d_h d') h_empty = e) by (rewrite DH'; exact EN).
      assert (HSR4 : hs_rel hp HS4 (mv_h c3)).
      { unfold HS4. rewrite set_nthN_set_nth. apply (hs_rel_set_nth37 hp _ _ _ HE4 h_empty HSR').
        intros [[k p] n] HR. rewrite <- nthN_nth, EN' in HR. unfold HE4. cbn in HR |- *.
        destruct HR as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ.
        split; [rewrite Hk; exact EK|]. split; [apply LR_HP_SOME; clear - PNZ Hp; lia|]. split; [exact Hp | exact Hn]. }
      assert (WF4 : vm_wf d4).
      { apply vm_wf_sd_h37; [exact WF' | unfold HS4; rewrite length_set_nthN; exact WHL' |].
        unfold HS4. rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.Forall_set_nth; [exact WH' |].
        assert (EIN' : In e (d_h d')) by (rewrite DH'; exact EIN).
        pose proof (proj1 (Forall_forall _ _) WH' e EIN') as (W1 & W2). cbv beta in W1, W2 |- *. unfold HE4.
        cbn [h_kind h_n]. rewrite <- EK. split; [exact W1 | exact W2]. }
      

      assert (SS3 : d_steps d3 = d_steps d) by (rewrite ED3; destruct d; reflexivity).
      assert (SS' : d_steps d' = d_steps d3) by exact (f_equal d_steps ZX).
      assert (GB4 : forall i g0, (i < 16)%N -> h_p (nthN i (d_h (sd_h d' HS4)) h_empty) = Some (ZO_gz g0) ->
                      GzBoundS.gz_runU (d_steps (sd_h d' HS4)) g0).
      { intros i g0 Hi Hg0. change (d_h (sd_h d' HS4)) with HS4 in Hg0. change (d_steps (sd_h d' HS4)) with (d_steps d').
        rewrite SS', SS3. unfold HS4 in Hg0. rewrite set_nthN_set_nth, nthN_nth in Hg0.
        destruct (N.eq_dec i slot) as [->|NE].
        - rewrite nth_set_nth_same in Hg0 by (rewrite WHL'; clear - SL; lia).
          unfold HE4 in Hg0. cbn [h_p] in Hg0. injection Hg0 as <-.
          apply (GzBoundS_proof.gz_runU_mono (d_steps d - 1)); [clear; lia |].
          split; [exact (BLW (proj1 BG)) | eapply Z.le_trans; [exact BSM | exact (proj2 BG)]].
        - rewrite nth_set_nth_other in Hg0 by (intros HH; apply NE; apply N2Nat.inj; exact HH).
          rewrite <- nthN_nth, DH' in Hg0. rewrite <- SS3. exact (GB3 i g0 Hi Hg0). }
      pose proof (minvnl_hstore37 hp F d' HS4 s' m' m' c3 LA3 LBL' _ [] AOK NL' (munch_refl [] m') (wmono_refl psegsS m') MEMI'
                    (Forall_nil _) (vm_rel_sd_h37 _ _ _ _ _ _ REL' HSR4) WF4 GB4) as NL4.
      assert (MC4 : MemInvSc librep hp F d4 s' m' c3) by (apply MemInvSc_NL; exists LA3, LBL'; split; [exact NL4 | exact LR4]).
       
      apply PA_fr_lib.implM_prefix'.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x265c)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x265c)))
        by (apply bv_eq; vm_compute; reflexivity).
      assert (LOC' : rw_cells psegsS m' (ac_sp F - S_DS_FRAME) [CB 232 loc]).
      { eapply DrvAgree.rw_cells_magree; [exact MAG | exact LOC3 |]. intros a Ha. unfold GzArmCallP.gzarm_sp. clear - Ha. lia. }
      eapply (seg38_err _ (ac_sp F - S_DS_FRAME) loc m'); [exact LOC' | exact MI' |].
      intros m4 C4a C112 MU4 WM4 MI4.
       
      pose proof (proj1 GH') as (GR' & _ & _).
      pose proof (gzrep_cells37 GzRepsC.gz_defrepC GzRepsC.gz_infrepC m' _ pv g' GR')
        as (CM' & CS' & CW' & CE' & (ma' & CMSG') & BIS' & P0' & P248' & GRG' & GMODE').
      pose proof GRG' as (_ & _ & RMODE' & _ & RSIZE' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RERR' & _ & _).
      assert (TRH : forall A cs, rw_cells psegsS m' A cs -> A + Z.of_nat (cells_size cs) <= pv + 248 -> rw_cells psegsS m4 A cs).
      { intros A cs H H2. eapply rw_cells_transport; [exact H | exact MU4 | exact WM4 |].
        cbn [disjoint_from]. split; [| exact I]. left. clear - H2 PVA SPA. lia. }
      assert (STT : GzqLeaf.gzerror_stores pv (gz_mode g') (ac_sp F - S_DS_FRAME + 112) = true).
      { unfold GzqLeaf.gzerror_stores, GzqLeaf.gz_mode_ok.
        rewrite (proj2 (Z.eqb_neq pv 0)) by (clear - POS; lia).
        rewrite (proj2 (Z.eqb_neq (ac_sp F - S_DS_FRAME + 112) 0)) by (clear - SPA AL; lia).
        destruct GMODE' as [E0|E0]; rewrite E0; reflexivity. }
       
      eapply (GZE _ pv (ac_sp F - S_DS_FRAME + 112) (gz_mode g') (gz_err g') (ma' mod 2^64) m4).
      + exact MI4.
      + right. unfold GzqLeaf.gzerror_cells.
        split; [clear - POS; lia|]. split; [exact P248'|]. split; [exact RMODE'|]. split; [exact RERR'|].
        split; [apply Z.mod_pos_bound; lia|].
        split; [exact (TRH _ _ CM' ltac:(cbn [cells_size csize GzStateP.c4 GzStateP.c8]; clear - P0'; lia))|].
        split; [exact (TRH _ _ CE' ltac:(cbn [cells_size csize GzStateP.c4 GzStateP.c8]; clear - P0'; lia))|].
        rewrite Z_to_bv_mod64.
        exact (TRH _ _ CMSG' ltac:(cbn [cells_size csize GzStateP.c4 GzStateP.c8]; clear - P0'; lia)).
      + right. split; [clear - SPA AL; lia|].
        split; [clear - SPH; unfold S_TR_FRAME, S_DS_FRAME in *; lia|].
        split; [exists (Z_to_bv 64 0); exact C112|]. right. clear - PVA SPA. lia.
      + intros w11 w12 w13 HNS. exfalso. rewrite STT in HNS. discriminate HNS.
      + intros m5 w11 w12 w13 HS CQ MU5 WM5 MI5.
         
        replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2670)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2670)))
          by (apply bv_eq; vm_compute; reflexivity).
        eapply (seg38_note _ (ac_sp F - S_DS_FRAME) (gz_err g') m5); [exact CQ |].
        apply evt_done. cbv beta.
         
        apply PA_fr_lib.implMD_modify_bind. cbv beta.
        change (sd_h d' (set_nthN slot (d_h d') HE4)) with d4.
         
        assert (MU45 : munch [(ac_sp F - S_DS_FRAME + 112, ac_sp F - S_DS_FRAME + 116)] m4 m5).
        { intros x [Hx _]. apply MU5. split; [clear - Hx; lia | exact I]. }
        pose proof (munch_trans _ _ _ _ MU4 MU45) as MU35.
        pose proof (wmono_trans psegsS _ _ _ WM4 WM5) as WM35.
        assert (V5 : VAT psegsS m5 (ac_sp F + S_V_OFF) c3).
        { unfold VAT in *. eapply rw_cells_transport; [exact V' | exact MU35 | exact WM35 |]. rewrite vcells_size.
          cbn [disjoint_from]. split; [| exact I]. right. clear - A16. unfold S_V_OFF, S_DS_FRAME. lia. }
        assert (ST5 : stk psegsS m5 (ac_lo F) (ac_sp F)).
        { destruct (stk_split psegsS m' _ (ac_sp F - S_DS_FRAME + 112) _ ST'
                      ltac:(clear - ARS; unfold ARM_STACK_S, S_DS_FRAME in *; lia)) as [SA SBC].
          destruct (stk_split psegsS m' _ (ac_sp F - S_DS_FRAME + 116) _ SBC
                      ltac:(clear - ARS; unfold ARM_STACK_S, S_DS_FRAME in *; lia)) as [_ SC].
          pose proof (stk_of_rw_cells psegsS m5 _ _ CQ) as SB5.
          cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SB5.
          replace (ac_sp F - S_DS_FRAME + 112 + 4) with (ac_sp F - S_DS_FRAME + 116) in SB5 by (clear; lia).
          eapply (stk_merge psegsS m5 _ (ac_sp F - S_DS_FRAME + 112)); [| | clear - ARS; unfold ARM_STACK_S, S_DS_FRAME in *; lia].
          - eapply stk_transport_disjoint; [exact SA | exact MU35 | exact WM35 |].
            cbn [disjoint_from]. split; [| exact I]. left. clear; lia.
          - eapply (stk_merge psegsS m5 _ (ac_sp F - S_DS_FRAME + 116)); [exact SB5 | |
                                                                        clear - ARS; unfold ARM_STACK_S, S_DS_FRAME in *; lia].
            eapply stk_transport_disjoint; [exact SC | exact MU35 | exact WM35 |].
            cbn [disjoint_from]. split; [| exact I]. right. clear; lia. }
        assert (MC5 : MemInvSc librep hp F d4 s' m5 c3).
        { refine (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F _ _ s' m' m5
                    [(ac_sp F - S_DS_FRAME + 112, ac_sp F - S_DS_FRAME + 116)] c3 c3
                    AOK MC4 MU35 WM35 _ MI5 ST5 V5 (vm_rel_sd_h37 _ _ _ _ _ _ REL' HSR4) WF4
                    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (Z.le_refl _)).
          unfold PA_fr_lib.wbelow. apply Forall_cons; [| apply Forall_nil]. cbn.
          clear - ARS. unfold ARM_STACK_S, S_DS_FRAME, S_V_OFF in *. lia. }
         
        assert (FR5 : rw_cells psegsS m5 (ac_sp F - S_DS_FRAME)
                        [CB 112 (firstn 112 loc); C4 (Z_to_bv 64 (gz_err g')); CB 116 (skipn 116 loc)]).
        { apply (rw_cells_mid_set37 m4 m5 _ [CB 112 (firstn 112 loc)] (C4 (Z_to_bv 64 0)) (C4 (Z_to_bv 64 (gz_err g')))
                   [CB 116 (skipn 116 loc)] [(ac_sp F - S_DS_FRAME + 112, ac_sp F - S_DS_FRAME + 116)]);
            [exact C4a | exact MU45 | exact WM5 | | | exact CQ | reflexivity];
            cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; split; try exact I;
            clear - A16; lia. }
        change (DslBytes.s "gz_setparams lvl=" ++ sdecZ lvl ++ DslBytes.s " st=" ++ sdecZ stg ++ DslBytes.s " rc=" ++ sdecZ r
                ++ DslBytes.s " err=" ++ sdecZ (gz_err g') ++ [10]) with (line38 lvl stg r (gz_err g')).
        assert (RVR : -2^31 <= r < 2^31).
        { destruct RCASE as [ER|[ER|ER]]; rewrite ER;
            [ (try unfold ZIface.Z_STREAM_ERROR); lia | (try unfold ZIface.Z_OK); lia | exact RERR' ]. }
        eapply implMD_bind.
        { eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - S_DS_FRAME) _ s' m5 c3 FMT38 (line38 lvl stg r (gz_err g'))
                    [PA_i lvl; PA_i stg; PA_i r; PA_i (gz_err g')] AddrPS.a_dsl_step_60 []
                    [CB 112 (firstn 112 loc); C4 (Z_to_bv 64 (gz_err g')); CB 116 (skipn 116 loc)]);
            first [ exact AOK | exact MC5 | exact FR5 | exact FRM'
                  | (cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold S_DS_FRAME; clear; lia)
                  | (unfold S_DS_FRAME; rewrite Zminus_mod, A16; reflexivity)
                  | (clear; lia)
                  | (clear - ARS; unfold ARM_STACK_S, S_DS_FRAME, S_VNOTE_DEPTH in *; lia)
                  | (apply bytes_at_nil; clear - SPA SPH AL; unfold S_TR_FRAME, S_DS_FRAME in *; lia)
                  | (match goal with |- note_siteGS.fmt_static_S _ _ = true => vm_compute; reflexivity end)
                  | (match goal with |- note_siteGS.args_static_S _ _ => idtac end;
                     cbn [note_siteGS.args_static_S Pf_iface.args_static Pf_iface.arg_static app];
                     split; [split; [clear - LVR; lia | rewrite unsigned_lit_wrap; apply mod64_mod32_37] |];
                     split; [split; [clear - STR; lia | rewrite unsigned_lit_wrap; apply mod64_mod32_37] |];
                     split; [split; [clear - RVR; lia | rewrite unsigned_lit_wrap; apply mod64_mod32_37] |];
                     split; [| exact I]; split; [exact RERR' |];
                     rewrite F_fmt_fp_lib.sx32_lit by exact RERR'; rewrite Z_to_bv_unsigned; apply mod64_mod32_37)
                  | (apply line38_renders; [clear - LVR; lia | clear - STR; lia | clear - RVR; lia | exact RERR'])
                  | (match goal with |- fp_calls _ _ _ = [] => vm_compute; reflexivity end)
                  | apply line38_len | apply line38_bytes
                  | (match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF, S_DS_FRAME;
                     clear; lia)
                  | (match goal with |- d_out_bytes ?x + 239 < 2^63 => change (d_out_bytes x) with (d_out_bytes d') end;
                     rewrite OB', ED3; cbn [d_out_bytes sd_pc]; clear - RM3; lia)
                  | (match goal with |- ?G => idtac "S38_NOTE_LEFT" G end; fail 1) ]. }
         
        cbv beta. intros [] d5 st5 ms5 PO5.
        destruct PO5 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FRM6
                         & Ed5 & MC6 & FC6 & PR6 & MU6 & WM6).
        cbn [snd] in Ed5, MC6. subst d5.
        apply implMD_ret.
        replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2690)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2690)))
          by (apply bv_eq; vm_compute; reflexivity).
        eapply (seg38_tail _ r m6); [clear - RVR; lia |]. apply evt_done.
        assert (MF4 : mf 9 d3 d4) by (exact (mf_zexit38 d3 d' HS4 9 ZX ALB (proj1 AR3) ltac:(clear; lia))).
        pose proof (line38_len lvl stg r (gz_err g')) as LL.
        unfold arm_postS. do 27 eexists.
        exists FR6, fc6, m6, (cells_bytes [CB 112 (firstn 112 loc); C4 (Z_to_bv 64 (gz_err g')); CB 116 (skipn 116 loc)]).
        split; [reflexivity|].
        split; [exact FRM6|].
        split; [match goal with |- context [if ?c then _ else _] => destruct c end; unfold DSL_OK, DSL_LIBERR; clear; lia|].
        split; [eexists; exact MC6|].
        split.
        {  
          assert (SVM : rw_cells psegsS m' (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
          { eapply DrvAgree.rw_cells_magree; [exact MAG | exact SV3 |]. intros a Ha.
            unfold GzArmCallP.gzarm_sp, S_DS_SAVES_OFF in *. clear - Ha. lia. }
          assert (SV5 : rw_cells psegsS m5 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
          { eapply rw_cells_transport; [exact SVM | exact MU35 | exact WM35 |].
            cbn [disjoint_from]. split; [| exact I]. right. clear. unfold S_DS_SAVES_OFF. lia. }
          eapply (rw_cells_presS37 F (winVS F)); [exact SV5 | exact PR6 | unfold S_DS_SAVES_OFF; clear; lia |].
          intros q Hq X. rewrite cells_size_map_C8_38, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF, S_DS_FRAME in *.
          clear - Hq X; lia. }
        split.
        {  
          pose proof (rw_cells_merge37 _ _ _ FC6) as M. cbn [cells_size csize Nat.add] in M. exact M. }
        split.
        {  
          apply (PA_fr_lib.presS_trans F (winArmS F) m m3 m6); [exact PRA3|].
          apply (PA_fr_lib.presS_trans F (winArmS F) m3 m' m6); [exact PRC|].
          apply (PA_fr_lib.presS_trans F (winArmS F) m' m5 m6).
          + eapply (presS_win37 F (winArmS F) s' (LA3 ++ LBL') _ m' m5); [exact HP' | exact SPA | exact MU35 | exact WM35 |].
            apply Forall_cons; [| apply Forall_nil]. cbn. intros a Ha.
            split; [right; unfold winDS, S_DS_SAVES_OFF; clear - Ha; lia | clear - Ha; lia].
          + eapply presS_mono38; [exact PR6 | intros a Ha; left; exact Ha]. }
         
        pose proof (mf_trans 0 9 _ _ _ MF3 MF4 ltac:(clear; lia) ltac:(clear; lia)) as MF5.
        pose proof (mf_trans _ 1 _ _ _ MF5 (PA_model.vnote_d_mf true (line38 lvl stg r (gz_err g')) _ ltac:(clear - LL; lia) PC4)
                      ltac:(clear; lia) ltac:(clear; lia)) as MF6.
        exact (mf_arm_frame _ _ _ MF6 ltac:(unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia)).
  Qed.

  Theorem S_A38_proof : S_A38.S_A38_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK38 BKK38 GZE GZSP GZSP_LE HG0 LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV NOTE
              RUNM TW Z38.
    exact (arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 38%N arm38_x BK38 BKK38). Qed.
End ArmS38.

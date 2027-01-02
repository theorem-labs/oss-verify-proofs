(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDSA.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LayoutA StackA StdioFilesA TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 U_u32 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_u32 A_u32F A_vop_libA A_u16f AFpZoneSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LawsGlueA ShzArithA A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA ASpKitSA ASpCloseSA DsFrameSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteSA A_zallocA ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_take.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_uwhookA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_take ShadowKitA MinvcSysSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A28_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Plan28CallEnvSA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS A_rkzsiteS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_S11_X_proof.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation in_ablk3 L a := (exists b, In b L /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
Lemma sd_pc_sameA : forall (d : dstate aptrA zt zobj), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d. reflexivity. Qed.

Lemma choice_state28A : forall (dd : dstate aptrA zt zobj) c', mv_pc c' = d_pc dd -> mv_frame_end c' = d_fe dd ->
  snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA dd)
  = sd_pc dd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c').
Proof.
  intros dd c' E3 E5. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc. rewrite E3, E5.
  destruct (Z.leb_spec (d_fe dd) (d_pc dd)); destruct (Z.ltb_spec (d_pc dd) (d_fe dd)); try lia; cbn [snd];
    first [reflexivity | (rewrite sd_pc_sameA; reflexivity)].
Qed.

Lemma choice_pc28A : forall (dd : dstate aptrA zt zobj) c', mv_pc c' = d_pc dd -> mv_frame_end c' = d_fe dd ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf dd ->
  d_op_off dd <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c' <= d_fe dd
  /\ d_pc dd <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c'.
Proof.
  intros dd c' E3 E5 WF. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_cur _ WF) as CUR.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc. rewrite E3, E5.
  destruct (Z.ltb_spec (d_pc dd) (d_fe dd)); lia.
Qed.

Lemma vm_rel_sd_pc28A : forall hp' PAY CFG (d : dstate aptrA zt zobj) c x,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_rel hp' PAY CFG d c ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_rel hp' PAY CFG (sd_pc d x) (set_pc c x).
Proof.
  intros hp' PAY CFG d c x R. destruct d. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_rel in *. cbn in *. tauto.
Qed.

Lemma vm_wf_sd_pc28A : forall (d : dstate aptrA zt zobj) x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf d ->
  d_op_off d <= x <= d_fe d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
 
Lemma dinv_sd_pc28A : forall (d : dstate aptrA zt zobj) x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d ->
  d_op_off d <= x <= d_fe d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv (sd_pc d x).
Proof.
  intros d x DI R. destruct DI as [W L A H0 B I]. constructor.
  - apply vm_wf_sd_pc28A; [exact W| exact R].
  - destruct d; exact L.
  - destruct d; exact A.
  - destruct d; exact H0.
  - destruct d; exact B.
  - destruct d; exact I.
Qed.

 
Lemma cells_size_map_C8_28A : forall (l : list word), Z.of_nat (cells_size (map C8 l)) = 8 * Z.of_nat (length l).
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [map cells_size length]. rewrite Nat2Z.inj_add, IH. cbn [csize]. lia.
Qed.


Lemma arm_frame_pcA : forall (d d' : dstate aptrA zt zobj) x y,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_frame (sd_pc d x) d' -> d_pc d <= x ->
  d_pc d' <= y <= d_fe d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_frame d (sd_pc d' y).
Proof.
  intros d d' x y AF H1 H2. destruct d, d'. destruct AF. constructor; cbn in *; first [assumption | lia].
Qed.



Local Ltac img_below :=
  match goal with
  | VIM : AddrAS.img_hi <= V_A ?F |- ?a + ?n <= V_A ?F =>
      assert (a + n <= AddrAS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity); lia
  end.

 


 
 
Lemma rw_cells_CB8_C8_28A : forall (m : word -> option byte) A pre bs post,
  rw_cells psegsAS m A (pre ++ CB 8 bs :: post) -> rw_cells psegsAS m A (pre ++ C8 (le_bytes_to_word bs) :: post).
Proof.
  intros m A pre bs post [[Hwf Hb] Hw].
  assert (L : length bs = 8%nat).
  { apply cells_wf_app in Hwf. destruct Hwf as [_ [H _]]. exact H. }
  split; [split|].
  - apply cells_wf_app in Hwf. destruct Hwf as [H1 [_ H3]]. apply cells_wf_app. split; [exact H1|]. split; [exact I| exact H3].
  - rewrite cells_bytes_app in *. cbn [cells_bytes cbytes] in *. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABytes.le8_of_bytes bs L). exact Hb.
  - rewrite cells_size_app in *. cbn [cells_size csize] in *. exact Hw.
Qed.

Definition dframe_pre28A (FB : Z) (lo j0 : list byte) : list cell :=
  [CB 88 lo; C8 (Z_to_bv 64 FB); C8 (Z_to_bv 64 FB); CB 8 j0].

 
Lemma dframe_oc28A : forall {rc : runConstT} (F : actxA) FB lo mid sv (m : word -> option byte),
  dframeA F FB lo mid sv m ->
  exists (j0 : list byte) (wj : word),
    rw_cells psegsAS m (ac_s1 F) (dframe_pre28A FB lo j0 ++ [C8 wj] ++ map C8 sv).
Proof.
  intros rc F FB lo mid sv m DFR. unfold dframeA in DFR.
  pose proof (rw_cells_split_CB psegsAS m _ [CB 88 lo; C8 (Z_to_bv 64 FB); C8 (Z_to_bv 64 FB)] 16 mid (map C8 sv)
                [8%nat; 8%nat] DFR eq_refl) as LS.
  cbn [mk_CB_cells app] in LS.
  lazymatch type of LS with rw_cells _ _ _ (_ :: _ :: _ :: CB _ ?x0 :: CB _ ?x1 :: _) =>
    exists x0, (le_bytes_to_word x1);
    exact (rw_cells_CB8_C8_28A m _ [CB 88 lo; C8 (Z_to_bv 64 FB); C8 (Z_to_bv 64 FB); CB 8 x0] x1 (map C8 sv) LS)
  end.
Qed.

 
Lemma dframe_pack28A : forall {rc : runConstT} (F : actxA) FB lo j0 (w : word) sv (m : word -> option byte),
  rw_cells psegsAS m (ac_s1 F) (dframe_pre28A FB lo j0 ++ [C8 w] ++ map C8 sv) ->
  exists mid', dframeA F FB lo mid' sv m.
Proof.
  intros rc F FB lo j0 w sv m H.
  exists (cells_bytes [CB 8 j0; C8 w]). unfold dframeA.
  exact (rw_cells_merge psegsAS m _ [CB 88 lo; C8 (Z_to_bv 64 FB); C8 (Z_to_bv 64 FB)] [CB 8 j0; C8 w] (map C8 sv) H).
Qed.

 
 
 
Lemma d_pc_sd_pc28A : forall (d : dstate aptrA zt zobj) x, d_pc (sd_pc d x) = x.
Proof. intros d x. destruct d. reflexivity. Qed.
Lemma d_fe_sd_pc28A : forall (d : dstate aptrA zt zobj) x, d_fe (sd_pc d x) = d_fe d.
Proof. intros d x. destruct d. reflexivity. Qed.
Lemma d_op_off_sd_pc28A : forall (d : dstate aptrA zt zobj) x, d_op_off (sd_pc d x) = d_op_off d.
Proof. intros d x. destruct d. reflexivity. Qed.
Lemma sd_pc_sd_pc28A : forall (d : dstate aptrA zt zobj) x y, sd_pc (sd_pc d x) y = sd_pc d y.
Proof. intros d x y. destruct d. reflexivity. Qed.

Lemma sd_pc_via28A : forall (d d2 : dstate aptrA zt zobj) X, d2 = sd_pc d (d_pc d2) -> sd_pc d2 X = sd_pc d X.
Proof. intros d d2 X E. rewrite E. apply sd_pc_sd_pc28A. Qed.

Lemma u8DA_sdpc28A : forall (d : dstate aptrA zt zobj),
  snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA d)
  = sd_pc d (d_pc (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA d))).
Proof.
  intros d. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA.
  destruct (d_fe d <=? d_pc d); cbn [snd]; destruct d; reflexivity.
Qed.

Lemma takeDA_sdpc28A : forall cap (d : dstate aptrA zt zobj),
  snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.takeDA cap d)
  = sd_pc d (d_pc (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.takeDA cap d))).
Proof.
  intros cap d.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.takeDA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.boundedDA,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.u16DA.
  pose proof (u8DA_sdpc28A d) as E1.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA d) as [a d1]. cbn [snd] in E1.
  pose proof (u8DA_sdpc28A d1) as E2.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA d1) as [b d2]. cbn [snd] in E2 |- *.
  rewrite d_pc_sd_pc28A. apply sd_pc_via28A.
  rewrite (sd_pc_via28A d d1 (d_pc d2) E1) in E2. exact E2.
Qed.

 
 
 
Lemma bytes_at_firstn28A : forall (mm : word -> option byte) A bs n,
  bytes_at psegsAS mm A bs -> bytes_at psegsAS mm A (firstn n bs).
Proof.
  intros mm A bs n H. rewrite <- (firstn_skipn n bs) in H.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_app in H. exact (proj1 H).
Qed.

Lemma bytes_at_skipn28A : forall (mm : word -> option byte) A bs n,
  bytes_at psegsAS mm A bs -> bytes_at psegsAS mm (A + Z.of_nat (Nat.min n (length bs))) (skipn n bs).
Proof.
  intros mm A bs n H. rewrite <- (firstn_skipn n bs) in H.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_app in H. destruct H as [_ H].
  rewrite length_firstn in H. exact H.
Qed.

 


 
Lemma vm_rel_sd_t28A : forall hp' PAY CFG (d : dstate aptrA zt zobj) c t,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_rel hp' PAY CFG d c ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_rel hp' PAY CFG (sd_t d t) c.
Proof. intros hp' PAY CFG d c t R. destruct d. exact R. Qed.

Lemma vm_wf_sd_t28A : forall (d : dstate aptrA zt zobj) t, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf (sd_t d t).
Proof. intros d t W. destruct d. destruct W. constructor; cbn in *; assumption. Qed.

Lemma zt_errno_same28A : forall (t : zt) s', zt_set_errno (zt_set_sys t s') (zt_errno t) = zt_set_sys t s'.
Proof. intros t s'. destruct t. reflexivity. Qed.

Lemma to_bytes_unsigned28A : forall l, Forall (fun b => 0 <= b < 256) l -> map bv_unsigned (to_bytes l) = l.
Proof.
  induction l as [|x l IH]; intros H; [reflexivity|].
  apply Forall_cons_iff in H as [Hx Hl]. unfold to_bytes in *. cbn [map].
  rewrite IH by exact Hl. f_equal.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. apply Z.mod_small. exact Hx.
Qed.

 
Lemma scratch_okA_sys28A : forall (m : word -> option byte) (d : dstate aptrA zt zobj) LA s',
  scratch_okA m d LA -> scratch_okA m (sd_t d (zt_set_sys (d_t d) s')) LA.
Proof.
  intros m d LA s' H. unfold scratch_okA in *.
  assert (ET : d_t (sd_t d (zt_set_sys (d_t d) s')) = zt_set_sys (d_t d) s') by (destruct d; reflexivity).
  rewrite ET. clear ET.
  assert (EO : zt_in_ok (zt_set_sys (d_t d) s') = zt_in_ok (d_t d) /\ zt_out_ok (zt_set_sys (d_t d) s') = zt_out_ok (d_t d)
               /\ zt_dict_ok (zt_set_sys (d_t d) s') = zt_dict_ok (d_t d)
               /\ zt_win_ok (zt_set_sys (d_t d) s') = zt_win_ok (d_t d))
    by (destruct (d_t d); repeat split; reflexivity).
  destruct EO as (E1 & E2 & E3 & E4). rewrite E1, E2, E3, E4. exact H.
Qed.



Lemma d_out_bytes_plan28A : forall (d : dstate aptrA zt zobj) x y T,
  d_out_bytes (sd_t (sd_pc (sd_pc d x) y) T) = d_out_bytes d.
Proof. intros d x y T. destruct d. reflexivity. Qed.

Lemma arm_frame_plan28A : forall (l : list Z) (d : dstate aptrA zt zobj) x y T,
  zlength l <= 239 -> d_pc d <= y <= d_fe d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_frame d
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteS.vnote_dA true l (sd_t (sd_pc (sd_pc d x) y) T)).
Proof.
  intros l d x y T HL HY.
  assert (HL0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteS.vnote_dA. destruct d.
  cbn in *.
  repeat match goal with |- context [if ?b then _ else _] => destruct b eqn:? end;
    repeat match goal with H : (_ <? _) = false |- _ => apply Z.ltb_ge in H end;
    (constructor; cbn; try reflexivity;
     try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_OUT_MAX,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_NOTES_MAX; lia);
     try lia; try (exists []; reflexivity); try (exists [l]; reflexivity);
     try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia)).
Qed.

 
Module AH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.
Module AHS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.
Module AKM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.
Module AZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.
Module IK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.
Module EF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.
Module W28 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A28_walk.
Module U8 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.

Section ArmA28.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : zt -> Z -> list Z.
  Variable librep : (word -> option byte) -> dstate aptrA zt zobj -> list Z ->
    list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis Z28SA : zstepS 28%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysArmsS.op_sys_plan psa_so set_so_psa.
   
  Hypothesis PLAN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.tramp_sysm_planSA_stmt.
   
  Hypothesis MINVC_SYS28 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.MinvcSysSA.minvc_sysGA_stmt librep hp AI.
   
  Hypothesis LR_TSYS28 :
    forall (m m' : word -> option byte) (d d' : dstate aptrA zt zobj) (ps : list Z) (LA LBL : list (aptrA * Z * Z))
           (s' : SysState.sysS) (e' : Z),
      librep m d ps LA LBL -> d_h d' = d_h d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
      d_t d' = zt_set_errno (zt_set_sys (d_t d) s') e' ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.keepsA m m'
        (fun a => (exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
                  \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
                  \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.statics_rngA a
                      \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.ihdr_rangeA a)
                  \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)
                                  \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b))
                                 /\ a = shadow_of a')) ->
      - 2 ^ 31 <= e' < 2 ^ 31 ->
      librep m' d' ps LA LBL.
   
  Hypothesis REPORT28 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_rkzsiteS.report_siteA_stmt librep hp AI.
   
  Hypothesis LR_ERRNO28 : forall (m : word -> option byte) (d : dstate aptrA zt zobj) (ps : list Z)
      (LA LBL : list (aptrA * Z * Z)), librep m d ps LA LBL -> - 2 ^ 31 <= zt_errno (d_t d) < 2 ^ 31.
   
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAS m (Mem.wa a) <> None -> wview psegsAS m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAS m (Mem.wa (shadow_of a)) <> None -> wview psegsAS m' (Mem.wa (shadow_of a)) <> None)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.glob_shzSA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= AddrAS.d___stdout_FILE /\ AddrAS.d___stdout_FILE + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= (addr! (AddrAS.d_stdout__buf + 0x8))
                                  /\ (addr! (AddrAS.d_stdout__buf + 0x8)) + 1024 <= snd iv.
   
  Lemma prog_rngA : forall F (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : dstate aptrA zt zobj) s m c,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> 0 < zlength (d_prog d) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (mv_prog c) (mv_prog_len c)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))).
  Proof.
    intros F RNG d s m c AOK MIc PLP.
    pose proof MIc as MIc0. apply MemInvAc_iff in MIc0. destruct MIc0 as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk Ab (Ab + nb) /\ Ab + nb <= ATOP /\ Ab mod 16 = 0
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG Ab nb
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad Ab)
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (nb + 7))).
    { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
      assert (INH : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pb) Ab nb)
                       (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH)
        as (NB & (ABK & N0 & ATP & AL16) & BRNG & BSRNG & _).
      exists Ab, nb. exact (conj eq_refl (conj eq_refl (conj ABK (conj ATP (conj AL16 (conj BRNG BSRNG)))))). }
    destruct BUFF as (Ab & nb & EAb & Enb & ABK & ATP & AL16 & BRNG & BSRNG).
    rewrite EAb in IB1, IB3. rewrite Enb in IB3.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in ABK.
    unfold Prelim.zlength in IB2, IB3, E2, PLP.
    split.
    - rewrite E1, E2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact BRNG| clear - IB1 IB2 IB3; lia].
    - rewrite E1, E2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact BSRNG|].
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.nshz_val by lia.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen, SHB.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  Qed.

  

  Lemma minv_u8_stepA : forall F (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : dstate aptrA zt zobj)
      s m m' c,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> 0 < zlength (d_prog d) ->
    munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    VAT psegsAS m' (V_A F) (set_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c)) ->
    MemInvAc librep hp AI F RNG (sd_pc d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c)) s m'
      (set_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c)).
  Proof.
    intros F RNG d s m m' c AOK MIc PLP MU WM MI' V'.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.rd_pre_ofA librep hp AI F RNG d s m c AOK MIc PLP)
      as (WFC & PRE & RO & SHB0 & SZV0 & SZP0 & RV & RP & VIM & PLP').
    pose proof MIc as MIc0. apply MemInvAc_iff in MIc0. destruct MIc0 as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB & ASTR).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size]
      in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKF.
    assert (VLO : V_A F + SA_V_SIZE <= ac_lo F) by (unfold V_A, SA_V_OFF, SA_V_SIZE in *; lia).
    destruct (choice_pc28A d c E3 E5 WF) as (XR & XP).
    set (x := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc c) in *.
    assert (ET : d_t (sd_pc d x) = d_t d) by (destruct d; reflexivity).
     
    assert (HW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs F (ac_sp F) [(V_A F + 16, V_A F + 24)]).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs.
      apply Forall_cons; [left; cbn [fst snd]; unfold SA_V_SIZE; lia| apply Forall_nil]. }
    assert (WA : warmA F [(V_A F + 16, V_A F + 24)] [])
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpCloseSA.warmA_of_vsSA; [exact HW| unfold ARM_STACK_A in *; lia]).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (HA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_amem [(V_A F + 16, V_A F + 24)]).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs_amem;
        [exact HW| exact RVA| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in *; unfold ARM_STACK_A in *; lia
        | unfold ARM_STACK_A in *; lia]. }
    assert (DJI : forall A n, A + n <= V_A F -> disjoint_from [(V_A F + 16, V_A F + 24)] A n).
    { intros A n H1. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.disjoint_from_vs;
        [exact HW| left; exact H1| left; unfold SA_V_SIZE in VLO; unfold ARM_STACK_A in *; lia]. }
     
    assert (STK' : stk psegsAS m' (ac_lo F) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsAS); [exact STK| exact MU| exact WM|].
      cbn [disjoint_from]. split; [right; unfold SA_V_SIZE in VLO; lia| exact I]. }
    assert (SO' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StdioFilesA.stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.stdout_file_munchA; [exact SO| exact MU| apply DJI| apply DJI];
        first [ (unfold V_A, SA_V_OFF; lia) | img_below ]. }
    assert (SZ0' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_shz0 in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.shz0_munch_band; [exact SZ0| exact MU| exact HA| | |];
        unfold ARM_STACK_A in *; lia. }
    assert (SCR' : scratch_okA m' (sd_pc d x) LA).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.scratch_okA_munchD;
        [exact SCR| exact ET| exact MU| apply DJI; first [ (unfold V_A, SA_V_OFF; lia) | img_below ]..|].
      intros b Hb. assert (HbL2 : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (V_apart_blk AI F 0 RNG s LA LBL m HP AOK b HbL2) as VB.
      pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m b HP HbL2) as (_ & _ & BR).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.disjoint_from_vs; [exact HW| lia| left; unfold ARM_STACK_A in *; lia]. }
    assert (SYS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (zt_sys (d_t (sd_pc d x)))).
    { rewrite ET. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sys_cells_imgSA; [exact SYSC| exact MU|].
      apply DJI. lia. }
    assert (SB' : sbufs_cellsA m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sbufs_cellsA_img; [exact SBUF| exact MU|]. apply DJI. lia. }
    refine (minvc_close_armA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG d (sd_pc d x) s s m m'
              [(V_A F + 16, V_A F + 24)] [] c (set_pc c x)
              LA LBL errv MO AOK MU WM WA SI MI' STK' SO' eq_refl SZ0' SCR' V'
              (vm_rel_sd_pc28A hp (ac_pay F) (ac_cfg F) d c x REL) (vm_wf_sd_pc28A d x WF XR)
              _ _ _ _ _ _ _ _ _ _ SYS' SB' _).
    all: first [ reflexivity | (destruct c; reflexivity) | (destruct d; reflexivity)
               | (intros i0 g0 Hi Hg; exact (GZB i0 g0 Hi Hg)) ].
  Qed.

   
  Lemma v_belowA : forall F, actx_siteA F -> V_A F + SA_V_SIZE <= ac_lo F.
  Proof.
    intros F AOK.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size]
      in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKF.
    unfold V_A, SA_V_OFF, SA_V_SIZE in *; lia.
  Qed.

   
  Lemma prog_belowA : forall F (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : dstate aptrA zt zobj) s m c,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> mv_prog c + mv_prog_len c <= ac_lo F.
  Proof.
    intros F RNG d s m c AOK MIc.
    pose proof MIc as MIc0. apply MemInvAc_iff in MIc0. destruct MIc0 as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb /\ Ab + nb <= ATOP).
    { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
      assert (INH : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pb) Ab nb)
                       (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH)
        as (NB & (ABK & N0 & ATP & AL16) & BRNG & BSRNG & _).
      exists Ab, nb. exact (conj eq_refl (conj eq_refl ATP)). }
    destruct BUFF as (Ab & nb & EAb & Enb & ATP).
    rewrite EAb in IB1, IB3. rewrite Enb in IB3.
    unfold Prelim.zlength in IB2, IB3, E2.
    assert (LATOP : ATOP <= ac_lo F) by lia.
    rewrite E1, E2. lia.
  Qed.

  

  Lemma minv_callstepA : forall F (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : dstate aptrA zt zobj)
      s m m' c x sp k,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> 0 < zlength (d_prog d) ->
    d_op_off d <= x <= d_fe d -> 0 <= k -> ac_lo F + 4096 <= sp - k -> sp <= ac_sp F ->
    munch [(V_A F + 16, V_A F + 24); (sp - k, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    stk psegsAS m' (ac_lo F) sp -> VAT psegsAS m' (V_A F) (set_pc c x) ->
    MemInvAc librep hp AI F RNG (sd_pc d x) s m' (set_pc c x).
  Proof.
    intros F RNG d s m m' c x sp k AOK MIc PLP XR K0 LK SPT MU WM MI' STL' V'.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.rd_pre_ofA librep hp AI F RNG d s m c AOK MIc PLP)
      as (WFC & PRE & RO & SHB0 & SZV0 & SZP0 & RV & RP & VIM & PLP').
    pose proof MIc as MIc0. apply MemInvAc_iff in MIc0. destruct MIc0 as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB & ASTR).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (v_belowA F AOK) as VLO.
    assert (ET : d_t (sd_pc d x) = d_t d) by (destruct d; reflexivity).
    destruct (stk_split psegsAS m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as (STL & STH).
     
    assert (HW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs F (sp - k)
                   [(V_A F + 16, V_A F + 24); (sp - k, sp)]).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs.
      apply Forall_cons; [left; cbn [fst snd]; unfold SA_V_SIZE; lia|].
      apply Forall_cons; [right; cbn [fst snd]; lia|]. apply Forall_nil. }
    assert (WA : warmA F [(V_A F + 16, V_A F + 24); (sp - k, sp)] [])
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpCloseSA.warmA_of_vsSA; [exact HW| exact LK]).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (HA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_amem [(V_A F + 16, V_A F + 24); (sp - k, sp)]).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs_amem;
        [exact HW| exact RVA| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in *; unfold ARM_STACK_A in *; lia
        | unfold ARM_STACK_A in *; lia]. }
    assert (DJI : forall A n, A + n <= V_A F -> disjoint_from [(V_A F + 16, V_A F + 24); (sp - k, sp)] A n).
    { intros A n H1. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.disjoint_from_vs;
        [exact HW| left; exact H1| left; unfold SA_V_SIZE in VLO; lia]. }
     
    assert (STH' : stk psegsAS m' sp (ac_sp F)).
    { eapply (stk_transport_disjoint psegsAS); [exact STH| exact MU| exact WM|].
      cbn [disjoint_from]. split; [right; unfold SA_V_SIZE in VLO; lia| split; [right; lia| exact I]]. }
    assert (STK' : stk psegsAS m' (ac_lo F) (ac_sp F)) by (eapply stk_merge; [exact STL'| exact STH'| lia]).
    assert (SO' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StdioFilesA.stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.stdout_file_munchA; [exact SO| exact MU| apply DJI| apply DJI];
        first [ (unfold V_A, SA_V_OFF; lia) | img_below ]. }
    assert (SZ0' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_shz0 in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.shz0_munch_band; [exact SZ0| exact MU| exact HA| | |];
        unfold ARM_STACK_A in *; lia. }
    assert (SCR' : scratch_okA m' (sd_pc d x) LA).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.scratch_okA_munchD;
        [exact SCR| exact ET| exact MU| apply DJI; first [ (unfold V_A, SA_V_OFF; lia) | img_below ]..|].
      intros b Hb. assert (HbL2 : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (V_apart_blk AI F 0 RNG s LA LBL m HP AOK b HbL2) as VB.
      pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m b HP HbL2) as (_ & _ & BR).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.disjoint_from_vs; [exact HW| lia| left; unfold ARM_STACK_A in *; lia]. }
    assert (SYS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (zt_sys (d_t (sd_pc d x)))).
    { rewrite ET. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sys_cells_imgSA; [exact SYSC| exact MU|].
      apply DJI. lia. }
    assert (SB' : sbufs_cellsA m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sbufs_cellsA_img; [exact SBUF| exact MU|]. apply DJI. lia. }
    refine (minvc_close_armA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG d (sd_pc d x) s s m m'
              [(V_A F + 16, V_A F + 24); (sp - k, sp)] [] c (set_pc c x)
              LA LBL errv MO AOK MU WM WA SI MI' STK' SO' eq_refl SZ0' SCR' V'
              (vm_rel_sd_pc28A hp (ac_pay F) (ac_cfg F) d c x REL) (vm_wf_sd_pc28A d x WF XR)
              _ _ _ _ _ _ _ _ _ _ SYS' SB' _).
    all: first [ reflexivity | (destruct c; reflexivity) | (destruct d; reflexivity)
               | (intros i0 g0 Hi Hg; exact (GZB i0 g0 Hi Hg)) ].
  Qed.

  

  Lemma presF_vsA : forall F (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : dstate aptrA zt zobj) s m m' c
      W LOW,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs F LOW W -> ac_lo F + 4096 <= LOW ->
    munch W m m' -> wmono psegsAS m m' -> presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG d s m m' c W LOW AOK MIc HW HL MU WM.
    apply MemInvAc_iff in MIc. destruct MIc as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    assert (WA : warmA F W [])
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpCloseSA.warmA_of_vsSA; [exact HW| exact HL]).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    exact (presF_armA AI F RNG s LA LBL m m' W [] HP AOK MU WM WA SI).
  Qed.

   
  Lemma presF_callA : forall F (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : dstate aptrA zt zobj) s m m'
      c sp k,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> 0 <= k -> ac_lo F + 4096 <= sp - k -> sp <= ac_sp F ->
    munch [(V_A F + 16, V_A F + 24); (sp - k, sp)] m m' -> wmono psegsAS m m' -> presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG d s m m' c sp k AOK MIc K0 LK SPT MU WM.
    eapply (presF_vsA F RNG d s m m' c _ (sp - k) AOK MIc); [| exact LK| exact MU| exact WM].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs.
    apply Forall_cons; [left; cbn [fst snd]; unfold SA_V_SIZE; lia|].
    apply Forall_cons; [right; cbn [fst snd]; lia|]. apply Forall_nil.
  Qed.

   
  Lemma presF_u8A : forall F (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : dstate aptrA zt zobj) s m m' c,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c ->
    munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' -> presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG d s m m' c AOK MIc MU WM.
    pose proof AOK as (A32 & ALO & ALS & _).
    eapply (presF_vsA F RNG d s m m' c _ (ac_sp F) AOK MIc); [| unfold ARM_STACK_A in *; lia| exact MU| exact WM].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs.
    apply Forall_cons; [left; cbn [fst snd]; unfold SA_V_SIZE; lia| apply Forall_nil].
  Qed.

  

  Lemma dfk_presA : forall (F : actxA) (FB : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) st
      (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock) (m0 m m' : word -> option byte),
    actx_okA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG st
                    (LB ++ ac_fk (arm_ctxA F FB)) m0 ->
    presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' -> dfkA FB m -> dfkA FB m'.
  Proof.
    intros F FB RNG st LB m0 m m' AOK HA H (HD & (bs & HL) & HS).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DsFrameSA.ds_fk_apartSA AI F FB RNG st LB m0 HA AOK) as (ST & DJ).
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DsFrameSA.ds_fk_fsizeSA as FS.
    pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (cf & INc & VS) & _).
    assert (INB : In (ds_fkblkA FB) (ac_fk (arm_ctxA F FB))) by (unfold arm_ctxA, push_fkA; cbn [ac_fk]; left; reflexivity).
    assert (NV : forall a, FB <= a < FB + 1024 -> ~ winVA (arm_ctxA F FB) a).
    { intros a Ha WV. change (winVA F a) in WV. unfold winVA, V_A, SA_V_OFF in WV. unfold SA_V_OFF in VS.
      destruct (DJ _ INc) as [D|D];
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size]
          in D; lia. }
    assert (CL : forall a, FB <= a < FB + 1024 -> aclientA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) a).
    { intros a Ha. unfold aclientA. right; right; left. exists (ds_fkblkA FB). split; [exact INB|].
      unfold ds_fkblkA.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size].
      split; [lia| exact (NV a Ha)]. }
    split; [|split].
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.rw_cells_presFA AI); [exact H| exact HD|].
      intros a Ha. match type of Ha with _ <= _ < _ + ?n => assert (SZ : n = 24) by reflexivity; rewrite SZ in Ha; clear SZ end.
      apply CL. lia.
    - exists bs. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.rw_cells_presFA AI); [exact H| exact HL|].
      intros a Ha. match type of Ha with _ <= _ < _ + ?n => assert (SZ : n = 832) by reflexivity; rewrite SZ in Ha; clear SZ end.
      apply CL. unfold SA_DS_LOC in Ha. lia.
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.rw_cells_presFA AI); [exact H| exact HS|].
      intros a Ha. match type of Ha with _ <= _ < _ + ?n => assert (SZ : n = 108) by reflexivity; rewrite SZ in Ha; clear SZ end.
      unfold shadow_of in Ha. rewrite Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
      assert (RA : FB <= 8 * (a - SHB) + FB mod 8 < FB + 1024) by (Z.div_mod_to_equations; lia).
      unfold aclientA. right; right; right; right. exists (8 * (a - SHB) + FB mod 8). split; [|split].
      + right. exists (ds_fkblkA FB). split; [exact INB|]. unfold ds_fkblkA.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size]. lia.
      + exact (NV _ RA).
      + unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  Qed.

  

  Lemma sa28A_core : arm_stmtSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI 28%N.
  Proof.
    unfold arm_stmtSA.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
      AOK SPEQ ABLK FP MI LSV DFR DFK DI AR NB RSV GPE TPE FC FS GZR.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_stepS.
    cbn [N.eqb N.leb Pos.eqb Pos.leb Pos.compare].
    try (replace ((28 <=? 28)%N) with true by reflexivity).
     
    apply (AH.implMDA_run_bind RNG _ (fun d0 : dstate aptrA zt zobj => (d_t d0, d0))); [intros s0; reflexivity|].
    cbn [fst snd].
     
    rewrite (proj2 (Z.ltb_ge SysState.FILE_MAX (SysState.sysm_file_size (zt_sys (d_t d)))) (proj1 (FS ltac:(lia)))).
    rewrite Z28SA. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysArmsS.op_sys_plan.
    destruct MI as [c MC].
    rewrite <- W28.sa28_entry_arm.
    assert (ASITE : actx_siteA (arm_ctxA F FB)) by exact (actx_site_pushA F FB AOK ABLK).
    unfold arm_regsSA.
    unfold bindD.
     
    match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA _ _ _ _ ?MS0 =>
      eapply (IK.implMDA_bind RNG _ _ s
                (fun p s' RNG' ms' => p = AH.choiceDA 7 d /\ s' = s /\ RNG' = RNG /\ ms' = MS0));
      [ apply (AH.implMDA_run RNG _ (AH.choiceDA 7) d);
        [ intros s0; apply AKM.dsl_choice_runAg
        | apply EF.evtF_done; repeat split ]
      | ] end.
    intros p s' RNG' ms' (-> & -> & -> & ->). cbv beta.
     
    assert (PLP : 0 < zlength (d_prog d)) by exact (proj2 AR).
    pose proof (AKM.rd_pre_ofA librep hp AI (arm_ctxA F FB) RNG d s m c ASITE MC PLP)
      as (WFC & PRE & RO & SHB0 & SZV & SZP & RV & RP & VIM & PLP').
    pose proof MC as MCo. apply MemInvAc_iff in MCo. destruct MCo as (LA & LBL & errv & MO).
    pose proof MO as (V0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    destruct (prog_rngA (arm_ctxA F FB) RNG d s m c ASITE MC PLP) as (RPR & RPS).
    apply AZ.implMDA_prefix.
    eapply (W28.sa28_choice _ RNG (V_A F) c (to_bytes (d_prog d)) m);
      [ exact V0 | exact RO | exact MEMI | exact PRE | exact PLP' | exact SZV | exact SZP | exact RV | exact RP
      | exact FP6 | exact FP7 | exact RPR | exact RPS | ].
    intros m1 z10 z11 z12 z13 V1 RO1 MI1 SZV1 SZP1 MU1 WM1.
    apply EF.evtF_done.
     
    pose proof MO as (_ & REL & WF & _).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    assert (D1E : snd (AH.choiceDA 7 d) = sd_pc d (U8.u8_pc c)).
    { unfold AH.choiceDA. rewrite <- (choice_state28A d c E3 E5). destruct (AHS.u8DA d) as [b0 d2]. reflexivity. }
    assert (MC1 : MemInvAc librep hp AI (arm_ctxA F FB) RNG (sd_pc d (U8.u8_pc c)) s m1 (set_pc c (U8.u8_pc c))).
    { eapply (minv_u8_stepA (arm_ctxA F FB) RNG d s m m1 c ASITE MC PLP); [exact MU1 | exact WM1 | exact MI1 | exact V1]. }
    rewrite D1E.
     
    set (c1 := set_pc c (U8.u8_pc c)) in *.
    set (d1 := sd_pc d (U8.u8_pc c)) in *.
    assert (PLP1 : 0 < zlength (d_prog d1)) by exact PLP.
    pose proof (AKM.rd_pre_ofA librep hp AI (arm_ctxA F FB) RNG d1 s m1 c1 ASITE MC1 PLP1)
      as (WFC1 & PRE1 & RO1b & SHB1 & SZV1b & SZP1b & RV1 & RP1 & VIM1 & PLP1').
    pose proof MC1 as MC1o. apply MemInvAc_iff in MC1o. destruct MC1o as (LA1 & LBL1 & errv1 & MO1).
    pose proof MO1 as (V1b & REL1 & WF1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI1 & STK1 & _ & _ & SZ01 & _).
    destruct (prog_rngA (arm_ctxA F FB) RNG d1 s m1 c1 ASITE MC1 PLP1) as (RPR1 & RPS1).
    pose proof (prog_belowA (arm_ctxA F FB) RNG d1 s m1 c1 ASITE MC1) as SEPP1.
    assert (VLO1 : V_A F + SA_V_SIZE <= ac_lo (arm_ctxA F FB)) by exact (v_belowA (arm_ctxA F FB) ASITE).
    pose proof ASITE as (SA32 & SALO & SALS & SAAB & SAB47 & SFR32 & SINB & STOPA & SFKR & SFKA & (scf & SINF & SVSZ) & SUZ2
                         & SUZ1 & SRVA & SVIMA & SVAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPT1 : ac_sp (arm_ctxA F FB) = ac_s1 F + 224) by (change (ac_sp (arm_ctxA F FB)) with (ac_sp F); unfold SA_DS_FRAME in SPEQ; lia).
    assert (LATOP1 : ATOP <= ac_lo (arm_ctxA F FB))
      by first [ lia | (unfold ARM_STACK_A in *; lia) | (idtac "S28_LATOP1"; fail 1) ].
    assert (L64 : ac_lo (arm_ctxA F FB) + 4096 <= ac_s1 F - 64)
      by first [ (unfold ARM_STACK_A in *; lia) | (idtac "S28_L64"; fail 1) ].
    assert (S16 : ac_s1 F mod 16 = 0).
    { change (ac_sp (arm_ctxA F FB)) with (ac_sp F) in SA32. rewrite SPEQ in SA32. unfold SA_DS_FRAME in SA32.
      Z.div_mod_to_equations. lia. }
    assert (S1R : 0 <= ac_s1 F < 2^47)
      by first [ (unfold ARM_STACK_A in *; lia) | (idtac "S28_S1R"; fail 1) ].
    destruct (stk_split psegsAS m1 (ac_lo (arm_ctxA F FB)) (ac_s1 F) (ac_sp (arm_ctxA F FB)) STK1 ltac:(lia)) as (STL1 & STH1).
     
    assert (FPG : fpA (arm_ctxA F FB) RNG) by exact FP.
    pose proof FPG as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
    assert (RLO1 : EF.rng RNG (ac_lo (arm_ctxA F FB)) (ac_s1 F - ac_lo (arm_ctxA F FB)))
      by (eapply EF.rng_sub'; [exact G1| unfold SA_DS_FRAME, ARM_STACK_A in *; lia]).
     
    destruct (dframe_oc28A F FB lo mid sv m DFR) as (j0 & wj & FRo).
    assert (FRo1 : rw_cells psegsAS m1 (ac_s1 F) (dframe_pre28A FB lo j0 ++ [C8 wj] ++ map C8 sv)).
    { eapply (rw_cells_transport psegsAS); [exact FRo| exact MU1| exact WM1|].
      cbn [disjoint_from]. unfold SA_V_SIZE, ARM_STACK_A in *.
      first [ lia | (split; [right; lia| exact I]) | (idtac "S28_FRo1"; fail 1) ]. }
    pose proof (proj1 (rw_cells_app psegsAS _ _ (dframe_pre28A FB lo j0) _) FRo1) as [FA1 FRo1'].
    pose proof (proj1 (rw_cells_app psegsAS _ _ [C8 wj] _) FRo1') as [OC1 FC1].
    change (Z.of_nat (cells_size (dframe_pre28A FB lo j0))) with 112 in OC1, FC1.
    change (Z.of_nat (cells_size [C8 wj])) with 8 in FC1.
     
    assert (SZO1 : shz0 psegsAS m1 (ac_s1 F + 112) 8).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_shz0 in SZ01.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub psegsAS m1 _ _ (ac_s1 F + 112) 8).
      6: exact SZ01.
      all: first [ (unfold ARM_STACK_A in *; lia) | (match goal with |- ?G => idtac "S28_SZO1" G end; fail 1) ]. }
    assert (ROA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.amem_rng (ac_s1 F + 112) 8)
      by first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.amem_rng, SHB,
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO, ARM_STACK_A in *; lia)
               | (match goal with |- ?G => idtac "S28_ROA" G end; fail 1) ].
    assert (FO1 : EF.rng RNG (ac_s1 F + 112) 8)
      by first [ (eapply EF.rng_sub'; [exact G1| unfold SA_DS_FRAME, ARM_STACK_A in *; lia])
               | (match goal with |- ?G => idtac "S28_FO1" G end; fail 1) ].
    assert (FOS1 : EF.rng RNG (shadow_of (ac_s1 F + 112)) 1).
    { first [ (eapply EF.rng_sub'; [exact G2|];
               rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div;
               unfold SA_DS_FRAME, ARM_STACK_A in *; Z.div_mod_to_equations; lia)
            | (match goal with |- ?G => idtac "S28_FOS1" G end; fail 1) ]. }
     
    apply AZ.implMDA_prefix.
    eapply (W28.sa28_s0 _ RNG (ac_s1 F)); [exact S1R|].
    change (Z_to_bv 64 AddrAS.f_dsl_take) with (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_take.A_DSL_TAKE).
    eapply EF.evtF_mono.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_take.dsl_take_specA RNG (ac_s1 F) (V_A F) (ac_s1 F + 112) c1
                (to_bytes (d_prog d)) 256 (ac_lo (arm_ctxA F FB)) wj m1);
        first [ exact V1 | exact RO1 | exact MI1 | exact PRE1 | exact OC1 | exact STL1 | exact LATOP1 | exact SEPP1 | exact PLP1'
              | exact SHB1 | exact SZV1 | exact SZP1 | exact SZO1 | exact RV1 | exact RP1 | exact ROA | exact VIM1 | exact RLO1
              | exact G3 | exact G6 | exact G7 | exact RPR1 | exact RPS1 | exact FO1 | exact FOS1
              | (clear - S16; Z.div_mod_to_equations; lia)
              | (right; unfold VSIZE, SA_V_SIZE, ARM_STACK_A in *; lia)
              | (unfold VSIZE, SA_V_SIZE, ARM_STACK_A in *; lia)
              | (match goal with |- ?G => idtac "S28_TAKE_LEFT" G end; fail 1) ]. }
    intros ms2 POST2. cbv beta.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_take.dsl_take_postA in POST2.
    destruct POST2 as (x1' & x11' & x12' & x13' & x14' & x15' & x16' & x17' & m2 & EMS2 & MU2 & WM2 & MI2 & V2 & RO2 & STL2 & OC2
                       & SHB2 & SZV2 & SZP2 & SZO2).
    subst ms2.
    assert (RPE1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc (Z_to_bv 64 W28.SA28_RET_TAKE)
                   = Z_to_bv 64 W28.SA28_RET_TAKE).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even; unfold W28.SA28_RET_TAKE;
        [split; [apply Z.leb_le| apply Z.ltb_lt] | apply Z.eqb_eq]; vm_compute; reflexivity. }
    rewrite RPE1.
     
    change (Z.to_N SysState.PLAN_MAX) with 256%N.
    match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA _ _ _ _ ?MS0 =>
      eapply (IK.implMDA_bind RNG _ _ s
                (fun p s' RNG' ms' => p = AKM.takeDA 256 d1 /\ s' = s /\ RNG' = RNG /\ ms' = MS0));
      [ apply (AH.implMDA_run RNG _ (AKM.takeDA 256) d1);
        [ intros s0; apply AKM.dsl_take_runA
        | apply EF.evtF_done; repeat split ]
      | ] end.
    intros p s' RNG' ms' (-> & -> & -> & ->). cbv beta.
     
    pose proof (AKM.take_sim hp (ac_pay (arm_ctxA F FB)) (ac_cfg (arm_ctxA F FB)) 256%N d1 c1 REL1 WF1 ltac:(lia))
      as (SBY & SR & SW & SK).
    set (x2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_pc c1 (to_bytes (d_prog d1))
               + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_take.take_w c1 (to_bytes (d_prog d1)) 256) in *.
    pose proof SR as (T1 & T2 & T3 & _).
    assert (X2E : d_pc (snd (AKM.takeDA 256 d1)) = x2)
      by first [ (rewrite <- T3; reflexivity) | (idtac "S28_X2E"; fail 1) ].
    assert (D2E : snd (AKM.takeDA 256 d1) = sd_pc d1 x2) by (rewrite <- X2E; apply takeDA_sdpc28A).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_cur _ SW) as CUR2.
    rewrite D2E in CUR2. rewrite ?d_pc_sd_pc28A, ?d_fe_sd_pc28A, ?d_op_off_sd_pc28A in CUR2.
    assert (X2R : d_op_off d1 <= x2 <= d_fe d1)
      by first [ exact CUR2 | (unfold d1; rewrite ?d_fe_sd_pc28A, ?d_op_off_sd_pc28A; lia) | lia
               | (match type of CUR2 with ?T => idtac "S28_X2R" T end; fail 1) ].
     
    assert (FA2 : rw_cells psegsAS m2 (ac_s1 F) (dframe_pre28A FB lo j0)).
    { eapply (rw_cells_transport psegsAS); [exact FA1| exact MU2| exact WM2|].
      change (Z.of_nat (cells_size (dframe_pre28A FB lo j0))) with 112.
      cbn [disjoint_from]. unfold SA_V_SIZE, ARM_STACK_A in *.
      first [ lia | (match goal with |- ?G => idtac "S28_FA2" G end; fail 1) ]. }
    assert (FC2 : rw_cells psegsAS m2 (ac_s1 F + 112 + 8) (map C8 sv)).
    { eapply (rw_cells_transport psegsAS); [exact FC1| exact MU2| exact WM2|].
      cbn [disjoint_from]. unfold SA_V_SIZE, ARM_STACK_A in *.
      first [ lia | (match goal with |- ?G => idtac "S28_FC2" G end; fail 1) ]. }
    assert (ST120 : stk psegsAS m2 (ac_lo (arm_ctxA F FB)) (ac_s1 F + 120)).
    { pose proof (stk_of_rw_cells psegsAS m2 _ _ FA2) as XA.
      change (Z.of_nat (cells_size (dframe_pre28A FB lo j0))) with 112 in XA.
      pose proof (stk_of_rw_cells psegsAS m2 _ _ OC2) as XO. cbn [cells_size csize Nat.add] in XO.
      change (Z.of_nat 8) with 8 in XO. replace (ac_s1 F + 112 + 8) with (ac_s1 F + 120) in XO by lia.
      refine (stk_merge psegsAS m2 _ (ac_s1 F) _ STL2 (stk_merge psegsAS m2 _ (ac_s1 F + 112) _ XA XO ltac:(lia)) ltac:(lia)). }
    assert (MU2w : munch [(V_A F + 16, V_A F + 24); (ac_s1 F + 120 - 184, ac_s1 F + 120)] m1 m2).
    { refine (munch_weaken _ _ _ _ _ MU2). intros x Hx. cbn [outside] in Hx |- *.
      destruct Hx as (X1 & X2 & _). split; [exact X1| split; [lia| split; [lia| exact I]]]. }
    assert (MC2 : MemInvAc librep hp AI (arm_ctxA F FB) RNG (sd_pc d1 x2) s m2 (set_pc c1 x2)).
    { eapply (minv_callstepA (arm_ctxA F FB) RNG d1 s m1 m2 c1 x2 (ac_s1 F + 120) 184 ASITE MC1 PLP1 X2R);
        [ lia | (unfold ARM_STACK_A in *; lia) | lia | exact MU2w | exact WM2 | exact MI2 | exact ST120 | exact V2 ]. }
    rewrite D2E.
    

    set (d2 := sd_pc d1 x2) in *.
    match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA _ _ _ _ ?MS0 =>
      eapply (IK.implMDA_bind RNG _ _ s
                (fun p s' RNG' ms' => p = (d_t d2, d2) /\ s' = s /\ RNG' = RNG /\ ms' = MS0));
      [ apply (AH.implMDA_run RNG _ (fun d0 : dstate aptrA zt zobj => (d_t d0, d0)) d2);
        [ intros s0; reflexivity
        | apply EF.evtF_done; repeat split ]
      | ] end.
    intros p s' RNG' ms' (-> & -> & -> & ->). cbv beta. cbn [fst snd].
    set (e := fst (AKM.takeDA 256 d1)) in *.
    set (kz := Z.of_N (fst (AH.choiceDA 7 d))) in *.
    set (sPl := SysState.sysm_plan (zt_sys (d_t d2)) kz e (Z.of_nat (length e)) false) in *.
    set (d3 := sd_t d2 (zt_set_sys (d_t d2) sPl)) in *.
    match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA _ _ _ _ ?MS0 =>
      eapply (IK.implMDA_bind RNG _ _ s
                (fun p s' RNG' ms' => p = (tt, d3) /\ s' = s /\ RNG' = RNG /\ ms' = MS0));
      [ apply (AH.implMDA_run RNG _ (fun d0 : dstate aptrA zt zobj => (tt, sd_t d0 (zt_set_sys (d_t d2) sPl))) d2);
        [ intros s0; reflexivity
        | apply EF.evtF_done; repeat split ]
      | ] end.
    intros p s' RNG' ms' (-> & -> & -> & ->). cbv beta. cbn [fst snd].
     
    apply AZ.implMDA_prefix.
    eapply (W28.sa28_s1 _ RNG (ac_s1 F) _ m2); [exact S1R | exact MI2 | exact OC2 | exact FO1 |].
     
    subst gp tp.
    assert (U0 : 0 <= U8.u8_val c (to_bytes (d_prog d)) < 256).
    { unfold U8.u8_val. destruct (mv_pc c <? mv_frame_end c); [| lia].
      first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.zbyte_at_range
            | (match goal with |- ?G => idtac "S28_U0" G end; fail 1) ]. }
    assert (KZE : kz = U8.u8_val c (to_bytes (d_prog d)) mod 7).
    { unfold kz, AH.choiceDA.
      pose proof (AH.u8_simA hp (ac_pay (arm_ctxA F FB)) (ac_cfg (arm_ctxA F FB)) d c REL WF) as (UV & _).
      destruct (AHS.u8DA d) as [b0 dd]. cbn [fst] in UV |- *. change (b0 = U8.u8_val c (to_bytes (d_prog d))) in UV. rewrite UV.
      change ((7 =? 0)%N) with false. cbv iota.
      rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. }
    assert (KZR : 0 <= kz < 7) by (rewrite KZE; apply Z.mod_pos_bound; lia).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.Plan28CallEnvSA.plan28_call_environment librep hp AI F FB RNG d2 s m2
                  AOK SPEQ FP (ex_intro _ (set_pc c1 x2) MC2)) as ENV.
    cbv zeta in ENV. destruct ENV as (SPRE & SICPT & RIMG & RLOW).
     
    pose proof PRE1 as (WFc1 & ALc1 & VPc1 & VBc1 & PLc1 & PCFE1 & FEPL1 & PPc1 & SEPc1).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_bounds (mv_frame_end c1) (to_bytes (d_prog d)) (mv_pc c1)
                  ltac:(lia)) as (U16R & U16P).
    set (pc1 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_pc c1 (to_bytes (d_prog d))) in *.
    assert (PC1R : mv_pc c1 <= pc1 <= mv_frame_end c1)
      by first [ (unfold pc1, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_pc; lia)
               | (match type of U16P with ?T => idtac "S28_PC1R" T end; fail 1) ].
    set (w := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_take.take_w c1 (to_bytes (d_prog d)) 256) in *.
    assert (WR : 0 <= w <= 256 /\ (0 < w -> pc1 + w <= mv_frame_end c1)).
    { unfold w, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_take.take_w. cbv zeta. fold pc1.
      destruct (Z.ltb_spec pc1 (mv_frame_end c1)); [| lia].
      pose proof (Z.mod_pos_bound (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_val c1 (to_bytes (d_prog d))) (256 + 1)
                    ltac:(lia)). lia. }
    set (pt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_take.take_ptrA c1 (to_bytes (d_prog d))) in *.
    assert (PTE : 0 < w -> pt = mv_prog c1 + pc1).
    { intros WP. unfold pt, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_take.take_ptrA. cbv zeta. fold pc1.
      destruct (Z.ltb_spec pc1 (mv_frame_end c1)); [reflexivity|]. exfalso. destruct WR as (_ & WR2). specialize (WR2 WP). lia. }
     
    assert (ENTS : 0 < w -> bytes_at psegsAS m2 pt (to_bytes e)).
    { intros WP. rewrite (PTE WP). rewrite SBY.
      pose proof (wf_pc c1 WFc1) as Rpc1. unfold zu64 in Rpc1.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_stage.take_src. cbn [fst].
      apply bytes_at_firstn28A.
       
      pose proof (bytes_at_skipn28A m2 (mv_prog c1) (to_bytes (d_prog d1)) (Z.to_nat pc1) RO2) as SK1.
      assert (EM : Z.of_nat (Nat.min (Z.to_nat pc1) (length (to_bytes (d_prog d1)))) = pc1)
        by first [ lia | (unfold VSIZE in *; lia)
                 | (match type of PLc1 with ?T => idtac "S28_ENTS_PL" T end;
                    match type of FEPL1 with ?T => idtac "S28_ENTS_FE" T end; fail 1) ].
      rewrite EM in SK1.
      first [ exact SK1 | (match type of SK1 with ?T => idtac "S28_ENTS" T end; fail 1) ]. }
     
    pose proof (wf_pc c1 WFc1) as Rpc1. unfold zu64 in Rpc1.
    pose proof MC2 as MC2o. apply MemInvAc_iff in MC2o. destruct MC2o as (LA2 & LBL2 & errv2 & MO2).
    pose proof MO2 as (_ & REL2 & WF2 & _ & _ & HP2 & _ & _ & _ & _ & _ & IB12 & IB22 & IB32 & _).
    assert (BUFF : exists pb Ab nb, ac_buf (arm_ctxA F FB) = (pb, Ab, nb)
                   /\ In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pb) Ab nb)
                         (map to_ablock (ac_lb (arm_ctxA F FB) ++ LA2 ++ LBL2) ++ ac_fk (arm_ctxA F FB))).
    { assert (HbL2 : In (ac_buf (arm_ctxA F FB)) (ac_lb (arm_ctxA F FB) ++ LA2 ++ LBL2)) by (apply in_or_app; left; exact SINB).
      destruct (ac_buf (arm_ctxA F FB)) as [[pb Ab] nb] eqn:EB. exists pb, Ab, nb. split; [reflexivity|].
      apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity| exact HbL2]. }
    destruct BUFF as (pb & Ab & nb & EB & INH).
    rewrite EB in IB12, IB32. unfold ab3_addr, ab3_size in IB12, IB32. cbn [fst snd] in IB12, IB32.
    change (d_prog d2) with (d_prog d1) in *.
    pose proof REL1 as (Q1 & Q2 & _).
    assert (ZC2 : 0 <= zlength (d_cfg d2)) by (unfold Prelim.zlength; lia).
    assert (SLB : 0 < w -> Ab <= pt /\ pt + w <= Ab + nb).
    { intros WP. rewrite (PTE WP). destruct WR as (_ & WR2). specialize (WR2 WP).
      first [ lia | (unfold Prelim.zlength in *; lia)
            | (match type of IB32 with ?T => idtac "S28_SLB_IB3" T end;
               match type of Q2 with ?T => idtac "S28_SLB_Q2" T end;
               match type of FEPL1 with ?T => idtac "S28_SLB_FE" T end; fail 1) ]. }
    assert (SZS : 0 < w -> shz psegsAS m2 pt w).
    { intros WP. destruct (SLB WP) as (S1 & S2).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_uwhookA.shz_blkU; [exact HP2| exact INH| exact S1| exact S2| exact WP]. }
    assert (AWS : 0 < w -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m2 pt w).
    { intros WP. destruct (SLB WP) as (S1 & S2).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_uwhookA.asan_win_blkU; [exact HP2| exact INH| exact S1| exact S2| lia]. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP2 INH)
      as (NBb & (ABKb & N0b & ATPb & AL16b) & BRNGb & BSRNGb & _).
    assert (RSL : 0 < w -> EF.rng RNG pt w).
    { intros WP. destruct (SLB WP) as (S1 & S2). eapply EF.rng_sub'; [exact BRNGb| lia]. }
     
    assert (WSR : 0 < w -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG pt w).
    { intros WP. destruct (SLB WP) as (S1 & S2).
      eapply (AZ.win_shad_rng_blk AI _ _ _ _ _ pb Ab nb pt w HP2 INH); [exact S1| exact S2| lia]. }
    assert (PTB : 0 < pt < 2^64).
    { unfold pt, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_take.take_ptrA. cbv zeta. fold pc1.
      destruct (Z.ltb_spec pc1 (mv_frame_end c1)).
      - pose proof ABKb as ABKc.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in ABKc.
        first [ lia | (unfold Prelim.zlength in *; lia)
              | (match type of ABKc with ?T => idtac "S28_PTB" T end; fail 1) ].
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_take.A_EMPTY_STR.
        first [ lia | (split; [apply Z.ltb_lt| apply Z.ltb_lt]; vm_compute; reflexivity) | (idtac "S28_PTB_EMPTY"; fail 1) ]. }
    assert (PTU : bv_unsigned (Z_to_bv 64 pt) = pt) by (apply unsigned_lit; lia).
    assert (SPU : bv_unsigned (Z_to_bv 64 (ac_s1 F)) = ac_s1 F) by (apply unsigned_lit; lia).
    assert (LENE : length (to_bytes e) = Z.to_nat w).
    { rewrite SBY. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_stage.take_src. cbn [fst].
      rewrite length_firstn, length_skipn.
      assert (EW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_take.take_w c1 (to_bytes (d_prog d1)) (Z.of_N 256) = w)
        by reflexivity.
      assert (EPC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_pc c1 (to_bytes (d_prog d1)) = pc1) by reflexivity.
      first [ (rewrite EW, EPC; destruct WR as (WR1 & WR2); destruct (Z.eq_dec w 0) as [W0|WN];
               [rewrite W0; reflexivity| specialize (WR2 ltac:(lia)); lia])
            | (match goal with |- ?G => idtac "S28_LENE" G end; fail 1) ]. }
     
    assert (EA : errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.RATP_A)
                 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.RERRNO_A).
    { first [unfold errno_addr| idtac].
      rewrite (unsigned_lit OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.RATP_A)
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.RATP_A; lia).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.RATP_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.RERRNO_A.
      reflexivity. }
    assert (ZM : SysState.zmin w SysState.PLAN_MAX = w)
      by (unfold SysState.zmin, SysState.PLAN_MAX; destruct WR as (WR1 & _); destruct (Z.ltb_spec w 256); lia).
    assert (E0 : w = 0 -> to_bytes e = []) by (intros W0; apply length_zero_iff_nil; rewrite LENE, W0; reflexivity).
    pose proof SPRE as SPREc. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.sys_pre in SPREc.
    destruct SPREc as (_ & _ & LODx & _). rewrite SPU in LODx.
    change (ac_lo (arm_ctxA F FB)) with (ac_lo F) in SEPP1.
    pose proof ABKb as ABKc.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in ABKc.
    eapply EF.evtF_mono.
    { pose proof PLAN as G. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.tramp_sysm_planSA_stmt in G.
      eapply G with (RNG := RNG) (s := zt_sys (d_t d2)) (kind := U8.u8_val c (to_bytes (d_prog d)) mod 7) (n := w)
                    (lo := ac_lo F) (ents := to_bytes e); clear G.
      - first [ exact SPRE | (match goal with |- ?G => idtac "S28_CALL_1" G end; fail 1) ].
      - reflexivity.
      - pose proof (Z.mod_pos_bound (U8.u8_val c (to_bytes (d_prog d))) 7 ltac:(lia)). lia.
      - reflexivity.
      - destruct WR as (WR1 & _). lia.
      - intros _. rewrite PTU, ZM. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.buf_apart.
        destruct (Z.eq_dec w 0) as [W0|WN].
        + rewrite (E0 W0). split; [| split; [rewrite W0; reflexivity| left; exact W0]].
          first [ (cbn; split; [lia|]; split; [cbn [length Z.of_nat]; lia|]; intros i Hi; exfalso; cbn [length] in Hi; lia)
                | (match goal with |- ?G => idtac "S28_CALL_NIL" G end; fail 1) ].
        + assert (WP : 0 < w) by (destruct WR as (WR1 & _); lia).
          split; [exact (ENTS WP)|]. split; [exact LENE|]. right.
          destruct (SLB WP) as (S1 & S2). destruct WR as (_ & WR2). specialize (WR2 WP).
          rewrite (PTE WP) in S1, S2. rewrite SPU, EA, (PTE WP).
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.RERRNO_A.
          first [ (split; [right; lia| split; [left; lia| right; lia]])
                | (match goal with |- ?G => idtac "S28_CALL_APART" G end; fail 1) ].
      - first [ exact SICPT | (match goal with |- ?G => idtac "S28_CALL_7" G end; fail 1) ].
      - intros _. rewrite PTU, ZM. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.buf_asanA.
        destruct (Z.eq_dec w 0) as [W0|WN]; [left; exact W0| right].
        split; [apply SZS; lia|]. split; [apply AWS; lia|]. split; [apply WSR; lia| apply RSL; lia].
      - exact RIMG.
      - rewrite SPU. exact RLOW. }
     
    cbv beta. intros ms3 (r3 & POST3).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.sys_postA in POST3.
    destruct POST3 as (u5 & u6 & u7 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u28 & u29 & u30 & u31 & m3
                       & EMS3 & MU3 & WM3 & MI3 & STK3 & SZ3 & SYS3).
    subst ms3.
    assert (RPE2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc (Z_to_bv 64 W28.SA28_RET_PLAN)
                   = Z_to_bv 64 W28.SA28_RET_PLAN).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even; unfold W28.SA28_RET_PLAN;
        [split; [apply Z.leb_le| apply Z.ltb_lt] | apply Z.eqb_eq]; vm_compute; reflexivity. }
    rewrite RPE2.
    rewrite ?SPU in MU3, STK3, SZ3. rewrite ?PTU in SYS3.
     
    pose proof (AKM.takeD_bytes 256 d1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_prog _ WF1)) as FBI.
    assert (LW : Z.of_nat (length e) = w).
    { first [ solve [ pose proof LENE as X; unfold to_bytes in X; rewrite length_map in X; destruct WR as (WR1 & _); lia ]
            | (match type of LENE with ?T => idtac "S28_LW" T end; fail) ]. }
    assert (SYS3s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m3 sPl).
    { first [ solve [ rewrite (to_bytes_unsigned28A e FBI) in SYS3;
                      replace (pt =? 0) with false in SYS3 by (symmetry; apply Z.eqb_neq; clear - PTB; lia);
                      rewrite <- KZE, <- LW in SYS3; exact SYS3 ]
            | (match type of FBI with ?T => idtac "S28_FBI" T end;
               match goal with |- ?G => idtac "S28_SYS3s" G end; fail) ]. }
     
    pose proof MO2 as (V2q & REL2q & WF2q & CH2q & SCR2q & HP2q & LR2q & AEF2q & SO2q & PAY2q & CFG2q & IB1q & IB2q & IB3q
                       & ERR2q & SPC2q & MEMI2q & STK2q & AUX2q & RTC2q & SZ02q & SW2q & SHZV2q & GLOB2q & VHU2q & PENA2q
                       & ERRV2q & SYSC2q & SBUF2q & GZB2q & ASTR2q).
    assert (ELO : ac_lo (arm_ctxA F FB) = ac_lo F) by reflexivity.
    assert (ESP : ac_sp (arm_ctxA F FB) = ac_sp F) by reflexivity.
    assert (EVA : V_A (arm_ctxA F FB) = V_A F) by reflexivity.
    pose proof SICPT as SICq. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.sys_icpt_preA in SICq.
    destruct SICq as (IHLO & HMLO & S47 & _). rewrite ?SPU in HMLO, S47.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.stk_shadow_ivlA in MU3. rewrite ?SPU in MU3.
     
    let v := eval vm_compute in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.PLAN_DEPTH_A in
      assert (DPE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.PLAN_DEPTH_A = v) by (vm_compute; reflexivity).
    set (DP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.PLAN_DEPTH_A) in *.
    match type of MU3 with munch ([_; (?pt0, ?se0); _] ++ _) _ _ =>
      assert (NUM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.img_hi <= SHB
                    /\ se0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.img_hi /\ 0 <= pt0 /\ pt0 <= se0 /\ 0 <= SHB
                    /\ se0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI)
        by first [ solve [ repeat split; apply Z.leb_le; vm_compute; reflexivity ]
                 | (idtac "S28_NUM"; fail) ];
      set (PT0 := pt0) in *; set (SE0 := se0) in *
    end.
    destruct NUM as (N1 & N2 & N3 & N4 & N5 & N6).
    assert (S18 : ac_s1 F mod 8 = 0) by (clear - S16; Z.div_mod_to_equations; lia).
    assert (LK3 : ac_lo F + 4096 <= ac_s1 F - DP).
    { first [ solve [ clear - SALS SPT1 ELO ESP DPE L64 LODx; unfold ARM_STACK_A in *; lia ]
            | solve [ unfold ARM_STACK_A in *; lia ]
            | ((let v := eval vm_compute in ARM_STACK_A in idtac "S28_ARMSTK" v);
               match type of DPE with ?T => idtac "S28_LK3" T end; fail) ]. }
    set (shl := shadow_of (ac_s1 F - DP)) in *.
    set (shn := Z.of_nat (nshz (ac_s1 F - DP) DP)) in *.
    assert (SHL : shl = (ac_s1 F - DP) / 8 + SHB)
      by (subst shl; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div).
    assert (SHN : shn = ac_s1 F / 8 - (ac_s1 F - DP) / 8).
    { first [ solve [ subst shn; clear - S18 DPE LK3 LATOP1 ELO AL;
                      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.nshz_val by lia;
                      Z.div_mod_to_equations; lia ]
            | (idtac "S28_SHN"; fail) ]. }
    assert (SHS : shl + shn = shadow_of (ac_s1 F))
      by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div, SHL, SHN; clear; lia).
     
    assert (DA3 : forall A n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.amem_rng A n ->
                    (A + n <= ac_s1 F - DP \/ ac_s1 F <= A) -> (A + n <= PT0 \/ SE0 <= A) ->
                    disjoint_from ([(ac_s1 F - DP, ac_s1 F); (PT0, SE0); (shl, shl + shn)] ++ []) A n).
    { intros A n RA H1 H2. cbn [disjoint_from app]. split; [exact H1|]. split; [exact H2|]. split; [| exact I].
      rewrite SHS. subst shl.
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.amem_apart_stk_shadow A n (ac_s1 F - DP) (ac_s1 F) RA);
        first [ (clear - LK3 LATOP1 ELO AL S47; lia) | (match goal with |- ?G => idtac "S28_DA3" G end; fail) ]. }
     
    assert (DX3 : forall A n, 0 <= A -> 0 <= n -> A + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.img_hi ->
                    (A + n <= PT0 \/ SE0 <= A) ->
                    disjoint_from ([(ac_s1 F - DP, ac_s1 F); (PT0, SE0); (shl, shl + shn)] ++ []) A n).
    { intros A n A0 N0 AT AP. apply DA3; [| left; clear - AT IHLO LK3; lia| exact AP].
      first [ solve [ clear - A0 N0 AT N1 N5;
                      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.amem_rng,
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO, SHB in *; lia ]
            | (match goal with |- ?G => idtac "S28_DX3" G end; fail) ]. }
     
    assert (DB3 : forall b, In b (ac_lb (arm_ctxA F FB) ++ LA2 ++ LBL2) ->
                    disjoint_from ([(ac_s1 F - DP, ac_s1 F); (PT0, SE0); (shl, shl + shn)] ++ []) (ab3_addr b) (ab3_size b)).
    { intros b Hb.
      pose proof (blkA_range AI (ac_L (arm_ctxA F FB)) RNG (psa_m s) (arm_ctxA F FB) LA2 LBL2 m2 b HP2q Hb) as (BK & BS & BT).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in BK.
      apply DA3; [| left; clear - BT LATOP1 ELO LK3; lia| right; clear - BK BS N2 N6 AL; lia].
      first [ solve [ clear - BK BS BT AH AL N1 N5;
                      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.amem_rng,
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO, SHB,
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in *; lia ]
            | (match type of BK with ?T => idtac "S28_DB3_BK" T end;
               match goal with |- ?G => idtac "S28_DB3" G end; fail) ]. }
    assert (MU3w : munch ([(ac_s1 F - DP, ac_s1 F); (shl, shl + shn)]
                            ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.MinvcSysSA.sys_winSA) m2 m3).
    { refine (munch_weaken _ _ _ _ _ MU3). intros x Hx.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.MinvcSysSA.sys_winSA in Hx. cbn [outside app] in Hx |- *.
      destruct Hx as (X1 & X2 & X3 & _).
      first [ exact (conj X1 (conj X3 (conj X2 I)))
            | (match goal with |- ?G => idtac "S28_MU3w" G end; fail) ]. }
    assert (WA3 : warmA (arm_ctxA F FB) [(ac_s1 F - DP, ac_s1 F); (shl, shl + shn)] []).
    { apply warmA_cons_stk; [clear - ELO LK3; lia| clear - SPT1 ESP; lia|]. apply warmA_cons_stksh; [| | apply warmA_nil].
      - first [ solve [ rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div, SHL;
                        clear - ELO LK3; Z.div_mod_to_equations; lia ]
              | (match goal with |- ?G => idtac "S28_WA3a" G end; fail) ].
      - first [ solve [ rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div, SHL, SHN;
                        clear - SPT1 ESP; Z.div_mod_to_equations; lia ]
              | (match goal with |- ?G => idtac "S28_WA3b" G end; fail) ]. }
    assert (SI3 : scr_ivsA LA2 []) by (intros iv []).
     
    destruct (stk_split psegsAS m2 (ac_lo (arm_ctxA F FB)) (ac_s1 F) (ac_sp (arm_ctxA F FB)) STK2q
                ltac:(clear - ELO LK3 SPT1 ESP DPE; lia)) as (_ & STH2q).
    assert (STH3 : stk psegsAS m3 (ac_s1 F) (ac_sp (arm_ctxA F FB))).
    { eapply (stk_transport_disjoint psegsAS); [exact STH2q| exact MU3| exact WM3|].
      apply DA3; [| right; clear; lia| right; clear - N2 IHLO LK3 DPE; lia].
      first [ solve [ clear - HMLO SAAB SAB47 SPT1 ESP DPE;
                      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.amem_rng,
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO, SHB in *; lia ]
            | (match goal with |- ?G => idtac "S28_STH3" G end; fail) ]. }
    assert (STK3f : stk psegsAS m3 (ac_lo (arm_ctxA F FB)) (ac_sp (arm_ctxA F FB)))
      by (eapply stk_merge; [exact STK3| exact STH3| clear - ELO LK3 SPT1 ESP DPE; lia]).
     
    assert (SO3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StdioFilesA.stdout_file m3 (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.stdout_file_munchA; [exact SO2q| exact MU3| |];
        first [ solve [ apply DX3; [apply Z.leb_le; vm_compute; reflexivity ..
                                   | first [left; apply Z.leb_le; vm_compute; reflexivity
                                           | right; apply Z.leb_le; vm_compute; reflexivity] ] ]
              | (match goal with |- ?G => idtac "S28_SO3" G end; fail) ]. }
    assert (SCR3 : scratch_okA m3 d3 LA2).
    { apply scratch_okA_sys28A.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.scratch_okA_munchD _ m2 m3 d2 d2 LA2 SCR2q eq_refl MU3).
      1-4: first [ solve [ apply DX3; [apply Z.leb_le; vm_compute; reflexivity ..
                                      | first [left; apply Z.leb_le; vm_compute; reflexivity
                                              | right; apply Z.leb_le; vm_compute; reflexivity] ] ]
                 | (match goal with |- ?G => idtac "S28_SCR3" G end; fail) ].
      intros b Hb. apply DB3. apply in_or_app; right; apply in_or_app; left; exact Hb. }
    assert (V3 : VAT psegsAS m3 (V_A (arm_ctxA F FB)) (set_pc c1 x2)).
    { first [ solve [ unfold VAT in V2q |- *; eapply (rw_cells_transport psegsAS); [exact V2q| exact MU3| exact WM3|];
                      rewrite vcells_size; apply DA3;
                      [ clear - SRVA; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.amem_rng, SA_V_SIZE, VSIZE in *; lia
                      | left; clear - VLO1 LK3 ELO EVA; unfold SA_V_SIZE, VSIZE in *; lia
                      | right; clear - SVIMA N2 EVA; lia ] ]
            | (match type of V2q with ?T => idtac "S28_V3" T end;
               match type of SRVA with ?T => idtac "S28_V3_SRVA" T end;
               match type of SVIMA with ?T => idtac "S28_V3_SVIMA" T end; fail) ]. }
    assert (ERR3 : rw_cells psegsAS m3 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.RERRNO_A
                     [C4 (Z_to_bv 64 (zt_errno (d_t d2)))]).
    { rewrite <- ERRV2q. eapply (rw_cells_transport psegsAS); [exact ERR2q| exact MU3| exact WM3|].
      first [ solve [ apply DX3; [apply Z.leb_le; vm_compute; reflexivity ..
                                 | first [left; apply Z.leb_le; vm_compute; reflexivity
                                         | right; apply Z.leb_le; vm_compute; reflexivity] ] ]
            | (match goal with |- ?G => idtac "S28_ERR3" G end; fail) ]. }
    assert (SBUF3 : sbufs_cellsA m3).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sbufs_cellsA_munch; [exact SBUF2q| exact MU3| | | |];
      first [ solve [ apply DX3; [apply Z.leb_le; vm_compute; reflexivity ..
                                 | first [left; apply Z.leb_le; vm_compute; reflexivity
                                         | right; apply Z.leb_le; vm_compute; reflexivity] ] ]
            | (match goal with |- ?G => idtac "S28_SBUF3" G end; fail) ]. }
     
    assert (SZ03 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_shz0 psegsAS m3 (ac_sp (arm_ctxA F FB)) ARM_STACK_A).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_shz0 in SZ02q, SZ3 |- *.
      assert (ZJ3 : shz0 psegsAS m3 (ac_s1 F - (ARM_STACK_A - 224)) ((ARM_STACK_A - 224) + (ac_sp F - ac_s1 F))).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_S11_X_proof.shz0_join3_xSA _ m2 m3 (ac_s1 F) (ac_sp F)
                  (ARM_STACK_A - 224) DP);
          [| | | | | | | | | | exact MU3| | | exact SZ3].
        1-8: first [ solve [ clear - DPE S18 SPT1 ESP SAAB SAB47 SALS ELO LATOP1 AL LK3;
                             unfold ARM_STACK_A in *; first [lia | (Z.div_mod_to_equations; lia)] ]
                   | (match goal with |- ?G => idtac "S28_ZJ3_num" G end; fail) ].
        - first [ solve [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ02q];
                          clear - DPE S18 SPT1 ESP SAAB SAB47 SALS ELO LATOP1 AL LK3; unfold ARM_STACK_A in *; lia ]
                | (match goal with |- ?G => idtac "S28_ZJ3_lo" G end; fail) ].
        - first [ solve [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ02q];
                          clear - DPE S18 SPT1 ESP SAAB SAB47 SALS ELO LATOP1 AL LK3; unfold ARM_STACK_A in *; lia ]
                | (match goal with |- ?G => idtac "S28_ZJ3_hi" G end; fail) ].
        - first [ solve [ cbn [disjoint_from app];
                          clear - DPE S18 SPT1 ESP SAAB SAB47 SALS ELO LATOP1 AL LK3 SHL SHN HMLO IHLO N1 N2 N3 N4 N5 S47;
                          rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div,
                            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.nshz_val by (unfold ARM_STACK_A in *; lia);
                          rewrite SHL;
                          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO, SHB, ARM_STACK_A in *;
                          repeat split; try exact I; Z.div_mod_to_equations; lia ]
                | (match goal with |- ?G => idtac "S28_ZJ3_d1" G end; fail) ].
        - first [ solve [ cbn [disjoint_from app];
                          clear - DPE S18 SPT1 ESP SAAB SAB47 SALS ELO LATOP1 AL LK3 SHL SHN HMLO IHLO N1 N2 N3 N4 N5 S47;
                          rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div,
                            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.nshz_val by (unfold ARM_STACK_A in *; lia);
                          rewrite SHL, SHN;
                          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO, SHB, ARM_STACK_A in *;
                          repeat split; try exact I; Z.div_mod_to_equations; lia ]
                | (match goal with |- ?G => idtac "S28_ZJ3_d2" G end; fail) ]. }
      first [ solve [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub; [| | | | | exact ZJ3];
                      clear - DPE S18 SPT1 ESP SAAB SAB47 SALS ELO LATOP1 AL LK3; unfold ARM_STACK_A in *; lia ]
            | (match goal with |- ?G => idtac "S28_SZ03" G end; fail) ]. }
     
    assert (OBK : forall lo0 hi0 x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk lo0 hi0 -> lo0 <= x < hi0 ->
                    outside ([(ac_s1 F - DP, ac_s1 F); (PT0, SE0); (shl, shl + shn)] ++ []) x
                    /\ outside ([(ac_s1 F - DP, ac_s1 F); (PT0, SE0); (shl, shl + shn)] ++ []) (shadow_of x)).
    { intros lo0 hi0 x BK Hx.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in BK.
      cbn [outside app].
      first [ solve [ clear - Hx BK LATOP1 ELO LK3 N1 N2 N3 N4 N5 N6 SHL SHN S47 AL AH HMLO IHLO DPE S18;
                      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div, SHL, SHN;
                      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO, SHB,
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in *;
                      repeat split; try exact I; Z.div_mod_to_equations; lia ]
            | (match type of BK with ?T => idtac "S28_OBK_BK" T end;
               match goal with |- ?G => idtac "S28_OBK" G end; fail) ]. }
    assert (OB : forall b x, In b (ac_lb (arm_ctxA F FB) ++ LA2 ++ LBL2) -> ab3_addr b <= x < ab3_addr b + ab3_size b ->
                   outside ([(ac_s1 F - DP, ac_s1 F); (PT0, SE0); (shl, shl + shn)] ++ []) x
                   /\ outside ([(ac_s1 F - DP, ac_s1 F); (PT0, SE0); (shl, shl + shn)] ++ []) (shadow_of x)).
    { intros b x Hb Hx.
      pose proof (blkA_range AI (ac_L (arm_ctxA F FB)) RNG (psa_m s) (arm_ctxA F FB) LA2 LBL2 m2 b HP2q Hb) as (BK & _ & _).
      exact (OBK _ _ x BK Hx). }
     
    assert (LR3 : librep m3 d3 (pws (set_pc c1 x2)) LA2 LBL2).
    { apply (LR_TSYS28 m2 m3 d2 d3 (pws (set_pc c1 x2)) LA2 LBL2 sPl (zt_errno (d_t d2)) LR2q);
        [ reflexivity | reflexivity | reflexivity
        | first [ (symmetry; apply zt_errno_same28A)
                | (match goal with |- ?G => idtac "S28_LR3_t" G end; fail) ]
        | | exact (LR_ERRNO28 _ _ _ _ _ LR2q) ].
      intros a Ha HC. split; [| apply WM3]. apply MU3.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by lia.
      destruct HC as [(b & Hb & Hr)|[(b & Hb & Hr)|[HS|(a' & HB' & ->)]]].
      - exact (proj1 (OB b a (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror Hb)))) Hr)).
      - exact (proj1 (OB b a (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (In_lib_arenaA _ _ Hb))))) Hr)).
      - first [ solve [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.statics_rngA,
                          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.ihdr_rangeA in HS;
                        cbn [outside app]; rewrite SHL, SHN;
                        clear - HS Ha LK3 LATOP1 ELO AL IHLO HMLO S47 S18 DPE N1 N5;
                        subst PT0 SE0;
                        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB,
                          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END,
                          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO, SHB in *;
                        repeat split; try exact I; Z.div_mod_to_equations; lia ]
              | (match type of HS with ?T => idtac "S28_LR3_st" T end;
                 match goal with |- ?G => idtac "S28_LR3_stG" G end; fail) ].
      - destruct HB' as [(b & Hb & Hr)|(b & Hb & Hr)].
        + exact (proj2 (OB b a' (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror Hb)))) Hr)).
        + exact (proj2 (OB b a' (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (In_lib_arenaA _ _ Hb))))) Hr)). }
    assert (MC3 : MemInvAc librep hp AI (arm_ctxA F FB) RNG d3 s m3 (set_pc c1 x2)).
    { refine (MINVC_SYS28 false (arm_ctxA F FB) 0 RNG d2 d3 s m2 m3 [(ac_s1 F - DP, ac_s1 F); (shl, shl + shn)] []
                (set_pc c1 x2) (set_pc c1 x2) LA2 LBL2 errv2 sPl (zt_errno (d_t d2)) MO2 ASITE _ MU3w WM3 WA3 SI3 MI3 STK3f
                SO3 SZ03 SCR3 V3 (vm_rel_sd_t28A hp _ _ d2 _ _ REL2q) (vm_wf_sd_t28A d2 _ WF2q)
                _ _ _ _ _ _ _ _ _ _ _ SYS3s ERR3 SBUF3 LR3).
      all: first [ reflexivity | (intros X; discriminate X) | (symmetry; apply zt_errno_same28A)
                 | (match goal with |- ?G => idtac "S28_MC3_LEFT" G end; fail) ]. }
     
    assert (ZLE : zlength e = w) by (unfold zlength; exact LW).
    pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SMF0q & SMF3q & _).
    assert (SMFa : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free (ac_L (arm_ctxA F FB))
                     (ac_fk (arm_ctxA F FB)) 0).
    { first [ exact (push_sm_free_neqA F FB 0 SA_DS_FKC ltac:(unfold SA_DS_FKC; lia) SMF0q)
            | (match type of SMF0q with ?T => idtac "S28_SMFa" T end; fail) ]. }
    assert (SMFb : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free (ac_L (arm_ctxA F FB))
                     (ac_fk (arm_ctxA F FB)) 3).
    { first [ (destruct SMF3q as (p31 & p32 & P31 & _ & _ & N31 & _);
               exact (push_sm_free_neqA F FB 3 SA_DS_FKC ltac:(unfold SA_DS_FKC; lia) (ex_intro _ p31 (conj P31 N31))))
            | (match type of SMF3q with ?T => idtac "S28_SMFb" T end; fail) ]. }
    assert (EO3 : d_out_bytes d3 = d_out_bytes d).
    { first [ apply d_out_bytes_plan28A | (unfold d3, d2; apply d_out_bytes_plan28A)
            | (unfold d3, d2, d1; apply d_out_bytes_plan28A) | (idtac "S28_EO3"; fail) ]. }
    assert (OB3 : d_out_bytes d3 + 239 < 2 ^ 63).
    { first [ solve [ rewrite EO3; destruct AR as ((_ & _ & RM) & _);
                      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_OUT_MAX,
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_NOTES_MAX in RM; clear - RM; lia ]
            | (match type of AR with ?T => idtac "S28_OB3" T end; fail) ]. }
     
    pose proof (DB3 _ (in_or_app _ _ _ (or_introl SINB))) as BUFD. rewrite EB in BUFD.
    unfold ab3_addr, ab3_size in BUFD. cbn [fst snd] in BUFD.
    assert (EMP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_take.A_EMPTY_STR + 16 <= 2 ^ 47
                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_take.A_EMPTY_STR
                     <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.img_hi)
      by first [ solve [split; apply Z.leb_le; vm_compute; reflexivity] | (idtac "S28_EMP"; fail) ].
    assert (PT47 : pt + w + 16 <= 2 ^ 47 /\ pt + w <= ac_lo F).
    { destruct (Z.eq_dec w 0) as [W0|WN].
      - rewrite W0. unfold pt, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_take.take_ptrA. cbv zeta. fold pc1.
        destruct (Z.ltb_spec pc1 (mv_frame_end c1)) as [HLT|HGE].
        + first [ solve [ clear - HLT IB32 Q1 Q2 FEPL1 ATPb AH LATOP1 ELO PC1R Rpc1; unfold Prelim.zlength in *; lia ]
                | (match goal with |- ?G => idtac "S28_PT47_buf" G end; fail) ].
        + first [ solve [ clear - EMP IHLO; lia ]
                | (match goal with |- ?G => idtac "S28_PT47_empty" G end; fail) ].
      - assert (WP : 0 < w) by (destruct WR as (WR1 & _); lia). destruct (SLB WP) as (S1 & S2).
        first [ solve [ clear - S2 ATPb AH LATOP1 ELO; lia ]
              | (match goal with |- ?G => idtac "S28_PT47_pos" G end; fail) ]. }
    assert (U3 : u8ro psegsAS m3 pt (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb e)).
    { first [ solve [
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb e) with (to_bytes e); unfold u8ro;
        destruct (Z.eq_dec w 0) as [W0|WN];
        [ rewrite (E0 W0); cbn; split; [lia|]; split; [cbn [length Z.of_nat]; lia|]; intros i Hi; exfalso;
          cbn [length] in Hi; lia
        | assert (WP : 0 < w) by (destruct WR as (WR1 & _); lia);
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.bytes_at_munchD; [exact (ENTS WP)| exact MU3|];
          rewrite LENE, Z2Nat.id by lia; destruct (SLB WP) as (S1 & S2);
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.disjoint_from_sub; [exact BUFD| exact S1| exact S2] ] ]
      | (match goal with |- ?G => idtac "S28_U3" G end; fail) ]. }
     
    rewrite <- KZE, <- ZLE.
    apply AZ.implMDA_prefix.
    eapply W28.sa28_s2. apply EF.evtF_done. cbv beta.
    eapply (IK.implMDA_bind RNG _ _ s).
    { pose proof REPORT28 as G. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_rkzsiteS.report_siteA_stmt in G.
      eapply (G (arm_ctxA F FB) RNG d3 s m3 (set_pc c1 x2)); clear G;
        first [ exact ASITE | exact FPG | exact MC3 | exact SMFa | exact SMFb | exact S16 | exact FBI | exact U3 | exact OB3
              | exact FC | exact (proj1 PTB)
              | (match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteS.strs_hasA _ _ = true =>
                   vm_compute; reflexivity end)
              | (match goal with |- (length _ <= 64)%nat => apply Nat.leb_le; vm_compute; reflexivity end)
              | (match goal with |- 0 < zlength _ -> EF.rng _ (shadow_of _) _ =>
                   intros WP0; rewrite ZLE in WP0 |- *; destruct (SLB WP0) as (S1 & S2);
                   first [ solve [ eapply EF.rng_sub'; [exact BSRNGb|];
                                   unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
                                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
                                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
                                   rewrite !Z.shiftr_div_pow2 by (clear; lia); change (2 ^ 3) with 8;
                                   rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div,
                                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.nshz_val by (clear - PTB WP0; lia);
                                   clear - S1 S2 WP0 PTB AL16b N0b NBb; unfold SHB; Z.div_mod_to_equations; lia ]
                         | (eapply EF.rng_sub'; [exact BSRNGb|];
                            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen;
                            match goal with |- ?G => idtac "S28_REP_SHRNG" G end; fail) ] end)
              | (match goal with |- 0 < zlength _ -> EF.rng _ _ _ =>
                   intros WP0; rewrite ZLE in WP0 |- *; exact (RSL WP0) end)
              | (match goal with |- 0 < zlength _ -> shz _ _ _ _ =>
                   intros WP0; rewrite ZLE in WP0 |- *;
                   first [ (pose proof (SZS WP0) as SZq; unfold shz in SZq |- *; destruct SZq as (rq & ROq & RBq); exists rq;
                            split; [exact ROq|]; unfold u8ro in RBq |- *;
                            eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.bytes_at_munchD; [exact RBq| exact MU3|])
                         | (match goal with |- ?G => idtac "S28_REP_SHZ_early" G end;
                            match type of (SZS WP0) with ?T => idtac "S28_REP_SHZ_SZS" T end; fail) ];
                   first [ solve [ destruct (SLB WP0) as (S1 & S2);
                     match goal with |- disjoint_from _ _ (Z.of_nat (length (shz_bytes pt w ?r0))) =>
                       assert (LEN : Z.of_nat (length (shz_bytes pt w r0)) = Z.of_nat (nshz pt w))
                         by (unfold shz_bytes; rewrite length_app, repeat_length; cbn [length];
                             pose proof (nshz_pos pt w ltac:(clear - PTB; lia) WP0) as NPq; clear - NPq; lia) end;
                     rewrite LEN, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.nshz_val by (clear - PTB WP0; lia);
                     cbn [disjoint_from app];
                     rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div, SHL, SHN;
                     clear - S1 S2 WP0 PTB PT47 LK3 N1 N2 N3 N4 N5 HMLO S47 S18 DPE;
                     unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO, SHB in *;
                     repeat split; try exact I; Z.div_mod_to_equations; lia ]
                         | (match goal with |- ?G => idtac "S28_REP_SHZ" G end; fail) ] end)
              | (rewrite ?ZLE; clear - KZR PT47 PTB WR SPT1 ESP ELO SALS;
                 unfold ARM_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteS.NOTE_STACK_A in *; lia)
              | (match goal with |- ?G => idtac "S28_REP_LEFT" G end; fail) ]. }
     
    cbv beta. intros [u4 d4] s4 RNG4 ms4 (FPK4 & PO4).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteS.note_postA in PO4.
    destruct PO4 as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR4 & fc4 & m4
                     & EMS4 & FRM4 & ED4 & MC4 & PRES4 & MU4 & WM4 & KEEP4).
    cbn [snd] in ED4, MC4 |- *. subst ms4 d4.
    assert (RPE3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc (Z_to_bv 64 W28.SA28_RET_REP)
                   = Z_to_bv 64 W28.SA28_RET_REP).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even; unfold W28.SA28_RET_REP;
        [split; [apply Z.leb_le| apply Z.ltb_lt] | apply Z.eqb_eq]; vm_compute; reflexivity. }
    rewrite RPE3.
    lazymatch type of MC4 with
    | MemInvAc _ _ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteS.vnote_dA true ?l4 _) _ _ _ =>
        set (line4 := l4) in *
    end.
     
    assert (AFF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_frame d
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteS.vnote_dA true line4 d3)).
    { first [ apply arm_frame_plan28A | (unfold d3, d2; apply arm_frame_plan28A)
            | (unfold d3, d2, d1; apply arm_frame_plan28A) | (idtac "S28_AFF_form"; fail) ].
      - first [ solve [ unfold line4, zlength; rewrite length_firstn; lia ]
              | (match goal with |- ?G => idtac "S28_AFF_len" G end; fail) ].
      - first [ solve [ destruct (choice_pc28A d c E3 E5 WF) as (_ & XPq);
                        assert (MPC1 : mv_pc c1 = U8.u8_pc c) by first [reflexivity | (unfold c1; destruct c; reflexivity)];
                        assert (X2S : x2 = pc1 + w) by reflexivity;
                        destruct WR as (WR1 & _); clear - XPq MPC1 X2S WR1 PC1R CUR2; lia ]
              | (match goal with |- ?G => idtac "S28_AFF_pc" G end;
                 match type of PC1R with ?T => idtac "S28_AFF_PC1R" T end;
                 match type of E3 with ?T => idtac "S28_AFF_E3" T end;
                 match type of X2R with ?T => idtac "S28_AFF_X2R" T end; fail) ]. }
     
    assert (FRK : forall A cs, rw_cells psegsAS m2 A cs -> ac_s1 F <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F ->
                    rw_cells psegsAS m4 A cs).
    { intros A cs H HA HB.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.rw_cells_eqon m3 m4);
        [| intros a Ha'; split; [apply KEEP4; clear - Ha' HA HB SAAB SAB47 ESP; lia| apply WM4] ].
      eapply (rw_cells_transport psegsAS); [exact H| exact MU3| exact WM3|].
      apply DA3; [| right; exact HA| right; clear - HA N2 IHLO LK3 DPE; lia].
      first [ solve [ clear - HA HB HMLO SAAB SAB47 ESP DPE;
                      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.amem_rng,
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO, SHB in *; lia ]
            | (match goal with |- ?G => idtac "S28_FRK" G end; fail) ]. }
    assert (FRALL4 : rw_cells psegsAS m4 (ac_s1 F) (dframe_pre28A FB lo j0 ++ [C8 (Z_to_bv 64 w)] ++ map C8 sv)).
    { first [ solve [
        apply (proj2 (rw_cells_app psegsAS _ _ (dframe_pre28A FB lo j0) _)); split;
        [ apply (FRK _ _ FA2); [lia| change (Z.of_nat (cells_size (dframe_pre28A FB lo j0))) with 112; clear - SPT1 ESP; lia]
        | change (rw_cells psegsAS m4 (ac_s1 F + 112) ([C8 (Z_to_bv 64 w)] ++ map C8 sv));
          apply (proj2 (rw_cells_app psegsAS _ _ [C8 (Z_to_bv 64 w)] _)); split;
          [ apply (FRK _ _ OC2); [lia| cbn [cells_size csize Nat.add]; clear - SPT1 ESP; lia]
          | change (rw_cells psegsAS m4 (ac_s1 F + 112 + 8) (map C8 sv));
            apply (FRK _ _ FC2); [lia| rewrite cells_size_map_C8_28A, LSV; clear - SPT1 ESP; lia] ] ] ]
      | (match goal with |- ?G => idtac "S28_FRALL4" G end; fail) ]. }
    destruct (dframe_pack28A F FB lo j0 (Z_to_bv 64 w) sv m4 FRALL4) as (mid4 & DFR4).
     
    assert (PR01 : presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m1)
      by first [ exact (presF_u8A (arm_ctxA F FB) RNG d s m m1 c ASITE MC MU1 WM1) | (idtac "S28_PR01"; fail) ].
    assert (PR12 : presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m1 m2)
      by first [ exact (presF_callA (arm_ctxA F FB) RNG d1 s m1 m2 c1 (ac_s1 F + 120) 184 ASITE MC1 ltac:(lia) ltac:(lia)
                          ltac:(lia) MU2w WM2)
               | (idtac "S28_PR12"; fail) ].
    assert (NDS : A_DSLC_LO <= PT0 /\ SE0 <= A_DSLC_HI
                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI <= SHB)
      by first [ solve [repeat split; apply Z.leb_le; vm_compute; reflexivity] | (idtac "S28_NDS"; fail) ].
    assert (PR23 : presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m2 m3).
    { intros a Ha HC. split; [| apply WM3]. apply MU3.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by lia.
      destruct HC as [(HC1 & HW)|[(b & Hb & Hr)|[(b & Hb & Hr & HW)|[((iv & Hiv & Hr) & HNL)|(a' & HA' & HW & ->)]]]].
      - cbn [outside app].
        first [ solve [ rewrite SHL, SHN; clear - HC1 SPT1 ESP N1 N2 N5 IHLO LK3 HMLO DPE S18 S47;
                        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO, SHB in *;
                        repeat split; try exact I; Z.div_mod_to_equations; lia ]
              | (match goal with |- ?G => idtac "S28_PR23_stk" G end; fail) ].
      - exact (proj1 (OB b a (in_or_app _ _ _ (or_introl Hb)) Hr)).
      - exact (proj1 (OBK _ _ a (SFKA b Hb) Hr)).
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HI0.
        unfold alib_w in HNL. destruct NDS as (ND1 & ND2 & ND3). cbn [outside app].
        first [ solve [ rewrite SHL, SHN; clear - Hr HI1 HI0 HNL ND1 ND2 ND3 N1 N2 N5 IHLO LK3 HMLO DPE S18 S47;
                        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO, SHB,
                          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in *;
                        repeat split; try exact I; Z.div_mod_to_equations; lia ]
              | (match type of HI1 with ?T => idtac "S28_PR23_img_HI1" T end;
                 match type of HI0 with ?T => idtac "S28_PR23_img_HI0" T end;
                 match goal with |- ?G => idtac "S28_PR23_img" G end; fail) ].
      - destruct HA' as [XX|(b & Hb & Hr)]; [| exact (proj2 (OBK _ _ a' (SFKA b Hb) Hr))].
        cbn [outside app].
        first [ solve [ rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div, SHL, SHN;
                        clear - XX SPT1 ESP N1 N2 N5 IHLO LK3 HMLO DPE S18 S47;
                        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO, SHB in *;
                        repeat split; try exact I; Z.div_mod_to_equations; lia ]
              | (match goal with |- ?G => idtac "S28_PR23_shstk" G end; fail) ]. }
    assert (PALL : presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m4).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.presFA_trans; [exact PR01|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.presFA_trans; [exact PR12|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.presFA_trans; [exact PR23| exact PRES4]. }
    assert (PRESARM : presFA AI (arm_ctxA F FB) (winArmSA F FB) m m4).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.presFA_weaken; [exact PALL|].
      intros a Ha. right. exact Ha. }
    pose proof MO as (_ & _ & _ & _ & _ & HP0 & _).
    assert (DFK4 : dfkA FB m4)
      by first [ exact (dfk_presA F FB RNG _ _ m m m4 AOK HP0 PALL DFK) | (idtac "S28_DFK4"; fail) ].
     
    apply AZ.implMDA_prefix.
    eapply W28.sa28_s3. apply EF.evtF_done. cbv beta.
    first [ apply AZ.implMDA_retD | apply AH.implMDA_retD'
          | (apply (AH.implMDA_run RNG4 _ (fun d0 : dstate aptrA zt zobj => (DSL_OK, d0))); [intros s0; reflexivity|]) ].
    apply EF.evtF_done. cbv beta.
    split; [exact FPK4|].
    unfold arm_postSA. cbv beta iota zeta.
    do 27 eexists.
    split; [first [reflexivity | (unfold arm_regsSA; reflexivity)
                  | (match goal with |- ?G => idtac "S28_POST_regs" G end; fail)]|].
    split; [exact FRM4|].
    split; [first [ (unfold DSL_OK; lia) | (match goal with |- ?G => idtac "S28_POST_rc" G end; fail) ]|].
    split; [first [ (eexists; exact MC4) | (match goal with |- ?G => idtac "S28_POST_minv" G end; fail) ]|].
    split; [first [ exact DFR4 | (match goal with |- ?G => idtac "S28_POST_dfr" G end; fail) ]|].
    split; [exact DFK4|].
    split; [exact PRESARM| exact AFF].
  Qed.

   
  Variable exit_kitA : (word -> option byte) -> Prop.
  Theorem sa28A : arm_stmtSAx RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA 28%N.
  Proof. apply arm_stmtSAx_of. exact sa28A_core. Qed.
End ArmA28.

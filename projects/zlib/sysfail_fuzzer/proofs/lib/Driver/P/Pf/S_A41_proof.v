(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require InspectPlain.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzRepsC GzCallConcP GzRdOpsP GzCloseS GzqStmtPS GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError GzErrorS GzReadM GzReadFuel GzRdOpsM GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS hget0_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A41.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import HStoreKitS S_A41_walk S_A41_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSRefileP ZliftSExitP SysCellsP GzInHeapS GzReadFrameP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzArmCallP GzArmCallPf GzRefileMachS GzRdOpsNrP GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP SchedRepS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdSFuel GzRdWBridge GzReadRun GzCloseRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzEAKeepLoad GzReadSzPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk GzArmRdF2 GzRdErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitErrnoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdRunW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzBoundS_proof GzGrowS GzGrowS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdDinvS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Lemma sd_pc_same41 : forall (d : DS), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma sd_pc_sd_pc41 : forall (d : DS) x y, sd_pc (sd_pc d x) y = sd_pc d y.
Proof. intros d x y. destruct d. reflexivity. Qed.
Lemma vm_rel_sd_pc41 : forall hp PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
Proof. intros hp PAY CFG d c x R. destruct d. unfold vm_rel in *. cbn in *. tauto. Qed.
Lemma vm_wf_sd_pc41 : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma cells_size_map_C8_41 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; cbn [map cells_size csize length]; [reflexivity| rewrite IH; lia]. Qed.

 
Lemma choice_state41 : forall (dd : DS) c', mv_pc c' = d_pc dd -> mv_frame_end c' = d_fe dd ->
  (if d_fe dd <=? d_pc dd then dd else sd_pc dd (d_pc dd + 1)) = sd_pc dd (u8_pc c').
Proof.
  intros dd c' E3 E5. unfold u8_pc. rewrite E3, E5.
  destruct (Z.leb_spec (d_fe dd) (d_pc dd)); destruct (Z.ltb_spec (d_pc dd) (d_fe dd)); try lia;
    [rewrite sd_pc_same41; reflexivity | reflexivity].
Qed.
Lemma choice_pc41 : forall (dd : DS) c', mv_pc c' = d_pc dd -> mv_frame_end c' = d_fe dd -> vm_wf dd ->
  d_op_off dd <= u8_pc c' <= d_fe dd /\ d_pc dd <= u8_pc c'.
Proof.
  intros dd c' E3 E5 WF. pose proof (vw_cur _ WF) as CUR. unfold u8_pc. rewrite E3, E5.
  destruct (Z.ltb_spec (d_pc dd) (d_fe dd)); lia.
Qed.
Lemma choice_val41 : forall (dd : DS) c', mv_pc c' = d_pc dd -> mv_frame_end c' = d_fe dd -> vm_wf dd ->
  u8_val c' (to_bytes (d_prog dd)) = (if d_fe dd <=? d_pc dd then 0 else znth (d_prog dd) (d_pc dd)).
Proof.
  intros dd c' E3 E5 WF. pose proof WF as WFc. destruct WFc as [WP _ WPL _ WCUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
  unfold u8_val. rewrite E3, E5.
  destruct (Z.ltb_spec (d_pc dd) (d_fe dd)); destruct (Z.leb_spec (d_fe dd) (d_pc dd)); try lia; try reflexivity.
  apply PA_fr_lib.zbyte_at_to_bytes; [exact WP | lia].
Qed.

Section Pres41.
  Context {rc : runConstT}.
  Lemma presS_mono41 : forall F (W W' : Z -> Prop) m m', presS F W m m' -> (forall a, W a -> W' a) -> presS F W' m m'.
  Proof using.
    intros F W W' m m' H S a Ha HC. apply H; [exact Ha|].
    unfold pclientS in *. destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2; apply S; exact X] | right; exact HC].
  Qed.
  Lemma presS_V_of_munch41 : forall F st L (Wl : list (Z * Z)) m m',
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
End Pres41.

Lemma dinv_sd_pc41 : forall (d : DS) x, dinv d -> vm_wf (sd_pc d x) -> dinv (sd_pc d x).
Proof. intros d x [W L A H B I] W'. destruct d. constructor; cbn in *; assumption. Qed.
Lemma arm_room_sd_pc41 : forall (d : DS) x, arm_room d -> x <= d_fe d -> arm_room (sd_pc d x).
Proof. intros d x R X. destruct d. unfold arm_room in *. cbn in *. lia. Qed.

 
Lemma zliftS_at41 : forall {A} (m1 m2 : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (d : DS),
  m1 (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = m2 (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) ->
  ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d = ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m2 d.
Proof.
  intros A m1 m2 d H. unfold ZHooksS.zliftS, bindD, getD, Monad.mbind, Monad.mret.
  cbn [ebind ITree.bind fst snd]. rewrite H. reflexivity.
Qed.



Lemma zliftS_exit_nolog41 : forall (segs : list Segment) {A} (garb : Z -> Z -> Z)
    (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (d0 : DS) (a : A) (g : ZHooksS.zgS) (s0 : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  m (ZHooksS.hooksS garb) (ZHooksS.gs0 d0) = Prog.MRet (a, g) -> ZHooksS.gs_log g = [] ->
  implM segs (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m d0) s0 Q ms ->
  implM segs (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m d0) s0
    (fun r s' ms' => Q r s' ms' /\ d_blocks (snd r) = d_blocks d0) ms.
Proof.
  intros segs A garb m d0 a g s0 Q ms E L H.
  pose proof (ZliftSExitP.implMD_tallP segs _ (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m) d0 s0 _ Q ms H
                (ZliftSExitP.zliftS_exit A garb m d0 a g s0 E)) as H2.
  eapply implM_mono; [exact H2|]. intros [a' d'] s' ms' [HQ (_ & (ps & _ & Ed) & _)]. cbn [fst snd] in *.
  split; [exact HQ|]. rewrite Ed, L. reflexivity.
Qed.

Lemma ztinv_t41 : forall (d : DS) sy e, ZtInvU.ztinv d -> GzRdErrno.erange e ->
  ZtInvU.ztinv (sd_t d (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) sy) e)).
Proof.
  intros d sy e Z ER. destruct d. destruct d_t.
  destruct Z as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & _).
  exact (conj Z1 (conj Z2 (conj Z3 (conj Z4 (conj Z5 (conj Z6 (conj Z7 (conj Z8 (conj Z9 (conj Z10 (conj Z11
           (conj Z12 ER)))))))))))).
Qed.

 
Lemma zterr41 : forall (d : DS), ZtInvU.ztinv d -> - 2^31 <= DslZlibS.zt_errno (d_t d) < 2^31.
Proof. intros d (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ER). exact ER. Qed.

 
Lemma mf_zexit41 : forall (d d' : DS) hs k, ZliftSExitP.zexit_shape d d' ->
  d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + k -> d_pc d <= d_fe d -> 0 <= k -> mf k d (sd_h d' hs).
Proof.
  intros d d' hs k E A P K. rewrite E. destruct d. cbn in *.
  constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity).
Qed.



Lemma runU_refile41 : forall (d0 d' : DS) (slot : N) (he : handle DslZlibS.zobj) (g1 : GzStateS.gzst),
  d_h d' = d_h d0 -> d_steps d' = d_steps d0 -> (slot < 16)%N -> length (d_h d') = 16%nat ->
  (forall i g, (i < 16)%N -> h_p (nthN i (d_h d0) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d0) g) ->
  h_p he = Some (ZO_gz g1) -> GzBoundS.gz_runU (d_steps d0) g1 ->
  forall i g, (i < 16)%N -> h_p (nthN i (d_h (sd_h d' (set_nthN slot (d_h d') he))) h_empty) = Some (ZO_gz g) ->
    GzBoundS.gz_runU (d_steps (sd_h d' (set_nthN slot (d_h d') he))) g.
Proof.
  intros d0 d' slot he g1 DH DS SL LN GB HP1 GB1 i g Hi Hg.
  change (d_h (sd_h d' (set_nthN slot (d_h d') he))) with (set_nthN slot (d_h d') he) in Hg.
  change (d_steps (sd_h d' (set_nthN slot (d_h d') he))) with (d_steps d').
  rewrite DS. rewrite set_nthN_set_nth, nthN_nth in Hg.
  destruct (N.eq_dec i slot) as [->|NE].
  - rewrite nth_set_nth_same in Hg by (rewrite LN; clear - SL; lia).
    rewrite HP1 in Hg. injection Hg as E1. subst g. exact GB1.
  - rewrite nth_set_nth_other in Hg by (intros HH; apply NE; apply N2Nat.inj; exact HH).
    rewrite <- nthN_nth, DH in Hg. exact (GB i g Hi Hg).
Qed.

Lemma s64_small41 : forall x, - 2 ^ 63 <= x < 2 ^ 63 -> SysState.s64 x = x.
Proof.
  intros x R. unfold SysState.s64, SysState.m64.
  destruct (Z.leb_spec 0 x) as [P|N].
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec x (2 ^ 63)); lia.
  - rewrite <- (Z.mod_add x 1 (2 ^ 64)) by lia. rewrite Z.mod_small by lia.
    destruct (Z.ltb_spec (x + 1 * 2 ^ 64) (2 ^ 63)); lia.
Qed.

 
Lemma runU_take1_41 : forall s g, 0 <= s <= GzBoundS.GZ_STEPS_MAX -> GzBoundS.gz_runU s g ->
  0 < GzStateS.gz_have g < 2 ^ 32 -> GzBoundS.gz_runU s (GzRdOpsM.gz_take1 g).
Proof.
  intros s g S (L & B) H. unfold GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_STEP, GzBoundS.GZ_STEPS_MAX in *.
  unfold GzRdOpsM.gz_take1, GzStateS.gz_set_x, GzStateS.gz_set_pos, GzStateS.gz_set_next, GzStateS.gz_set_have.
  unfold GzBoundS.gz_runU, GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_STEP.
  cbn [GzStateS.gz_pos GzStateS.gz_skip GzStateS.gz_have].
  rewrite s64_small41 by lia. lia.
Qed.



Lemma gzgetc_sz41 : forall garb (f : nat) fuel sfuel ffuel g, GzReadSzPf.SZ0 g -> 0 < GzStateS.gz_want g ->
  GzReadSzPf.pk (fun r => GzReadSzPf.SZ0 (snd r))
    (GzRdOpsM.gzgetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
       (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS garb) fuel sfuel ffuel g).
Proof.
  intros garb f fuel sfuel ffuel g Z0 W. unfold GzRdOpsM.gzgetc_m.
  match goal with |- GzReadSzPf.pk _ (if ?c then _ else _) => destruct c end;
    [apply GzReadSzPf.pk_ret; exact Z0|].
  match goal with |- GzReadSzPf.pk _ (if ?c then _ else _) => destruct c end;
    [apply GzReadSzPf.pk_ret; exact Z0|].
  apply (GzReadSzPf.pk_bind (fun g1 => GzReadSzPf.SZ0 g1 /\ 0 < GzStateS.gz_want g1)).
  - unfold GzRdOpsM.gz_again_clear.
    match goal with |- GzReadSzPf.pk _ (if ?c then _ else _) => destruct c end.
    + eapply GzReadSzPf.pk_mono; [apply GzReadSzPf.er_fr4 |].
      intros g1 ((S1 & W1) & H1 & A1). unfold GzReadSzPf.SZ0 in *.
      split; [rewrite S1, H1, A1; exact Z0 | rewrite W1; exact W].
    + apply GzReadSzPf.pk_ret. split; [exact Z0 | exact W].
  - intros g1 (Z1 & W1).
    match goal with |- GzReadSzPf.pk _ (if ?c then _ else _) => destruct c end.
    + apply GzReadSzPf.pk_ret. exact Z1.
    + apply (GzReadSzPf.pk_bind (fun r => GzReadSzPf.szr g1 (snd r))); [apply GzReadSzPf.read_sz; [exact Z1 | exact W1] |].
      intros r (Zr & _). destruct (fst r) as [|b t]; apply GzReadSzPf.pk_ret; exact Zr.
Qed.



Lemma rhinvC_of_rdW41 : forall m L p g, GzReadM.gz_rhinv g -> GzReadRun.gz_rdW g ->
  (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0) ->
  (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0) ->
  GzEAKeepLoad.gz_ea g -> GzRepsC.gz_rhinvC m L p g.
Proof.
  intros m L p g RH (WB & WQ & UI) CP0 SZ0 EA. cbv [GzRepsC.gz_rhinvC].
  repeat (apply conj; [assumption |]). assumption.
Qed.

Section ArmS41.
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
   
  Variable GZGETC_DEPTH : Z.

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
   
  Hypothesis TW : towrite_stmt.
   
  Hypothesis Z41S : zstepS 41%N = @GzRdArmsS.op_gz_getc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m
                                    (@GzErrorS.gz_error_h) (fun G => @GzReadFuel.rd_look StrError.strerror_m G)
                                    (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G).
  Hypothesis BK41S : bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 41%N.
  Hypothesis BKK41S : blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 41%N.
   
  Hypothesis HG0 : hget0_siteS.hget0_siteS_stmt.
  Hypothesis NOTE : note_siteGS.note_siteGS_stmt.
  Hypothesis GZGETC_LE : 0 <= GZGETC_DEPTH <= GzCloseS.GZCLOSE_STACK_S.
   
  Hypothesis GZG : @GzRdOpsP.gzgetc_stmtWRK rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
                     GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
                     GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_bmap
                     GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gzgetc GZGETC_DEPTH.
  Hypothesis GZGNR : @GzRdOpsP.gzgetc_nr_stmtPK rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
                       GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
                       GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_bmap
                       GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gzgetc GZGETC_DEPTH.
   
  Hypothesis RUNK : GzRdRunW.gzgetc_runK_stmt.
  

  Hypothesis GZEA : forall m L p g, GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC
                      GzRepsC.gz_whinvC m L p g -> GzStateS.gz_mode g = GzStateS.GZ_READ ->
                      (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 ->
                       GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0).
   
  Hypothesis GZOK : forall m L p g, GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC
                      GzRepsC.gz_whinvC m L p g -> List.NoDup (GzStateS.gz_blks g) -> GzCloseRunS.gzclose_ok g.
  Hypothesis GZWQ : forall m L p g, GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC
                      GzRepsC.gz_whinvC m L p g -> GzStateS.gz_mode g = GzStateS.GZ_READ ->
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.WQ g.
  Hypothesis GZUI : forall m L p g, GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC
                      GzRepsC.gz_whinvC m L p g -> GzStateS.gz_mode g = GzStateS.GZ_READ ->
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzUI g.
  Hypothesis GZRH : forall m L p g, GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC
                      GzRepsC.gz_whinvC m L p g -> GzStateS.gz_mode g = GzStateS.GZ_READ -> GzReadM.gz_rhinv g.
  Hypothesis GZWB : forall m L p g, GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC
                      GzRepsC.gz_whinvC m L p g -> GzStateS.gz_mode g = GzStateS.GZ_READ ->
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzWB g.
  Hypothesis GZCP0 : forall m L p g, GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC
                       GzRepsC.gz_whinvC m L p g -> GzStateS.gz_mode g = GzStateS.GZ_READ ->
                       (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0).
   
  Hypothesis GZSZ0 : forall m L p g, GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC
                       GzRepsC.gz_whinvC m L p g -> GzStateS.gz_mode g = GzStateS.GZ_READ ->
                       (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0).

   
  Lemma S_ARM_ENTRY_41 : S_ARM_ENTRY 41%N = (addr! (AddrPS.f_dsl_step + 0xf80)).
  Proof using. reflexivity. Qed.

  

  Lemma tail41 : forall F (d : DS) m sv (loc : list byte) fc FR s (d4 : DS) m3 c2 pv g' c0 (v : N) (k : Z)
      (x1 t0 t1 t2 x10 x11 x12 x13 x14 x15 x16 x17 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    sactx_ok F -> frm0 fc -> length sv = 13%nat ->
    MemInvSc librep hp F d4 s m3 c2 -> mem_inv psegsS m3 ->
    (exists L, GzStateP.gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m3 L pv g') ->
    0 < pv -> pv + 248 <= ATOP ->
    rw_cells psegsS m3 (ac_sp F - S_DS_FRAME) [CB 232 loc] ->
    rw_cells psegsS m3 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) ->
    presS F (winArmS F) m m3 ->
    mf k d d4 -> 0 <= k <= 9 -> d_pc d4 <= d_fe d4 -> d_out_bytes d4 + 239 < 2^63 ->
    -2^31 <= c0 < 2^31 -> (v = 0%N \/ v = 1%N) ->
    implM psegsS
      ((znote ps_so set_so_ps
          (DslBytes.s "gz_getc v="%string ++ udecN v ++ DslBytes.s " c="%string ++ sdecZ c0 ++
           DslBytes.s " err="%string ++ sdecZ (GzRdArmsS.gz_errS g') ++ DslBytes.s " eof="%string ++
           sdecZ (GzRdArmsS.gz_eofS g') ++ [10]);;;
        ret (if c0 <? 0 then DSL_LIBERR else DSL_OK)) d4)
      s (arm_postS librep hp F 41 d m sv (wz (ac_gp F)) (wz RATP))
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (Z_to_bv 64 (ac_sp F + S_V_OFF))
              (Z_to_bv 64 c0) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) (Z_to_bv 64 (Z.of_N v))
              s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2cec))) fc None m3 (seg_rom psegsS)).
  Proof using LR_FRAME LR_VM NOTE TW.
    intros F d m sv loc fc FR s d4 m3 c2 pv g' c0 v k x1 t0 t1 t2 x10 x11 x12 x13 x14 x15 x16 x17 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 AOK FC LSV MC4 MI3 [L4 GR4] POS PVA LOC3 SV3 PRA3 MF4 KB PC4 OB CR VB.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof ATOP_lo as AL.
    destruct (proj1 (MemInvSc_NL librep hp F _ s m3 c2) MC4) as (LA4 & LBL4 & NL4 & LR4).
    pose proof NL4 as (V4 & REL4 & WF4 & _ & _ & HP4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST4 & _).
    assert (SPA : ATOP <= ac_sp F - S_DS_FRAME) by (clear - ALO ARS; unfold ARM_STACK_S in ARS; lia).
    assert (SPH : ac_sp F + S_TR_FRAME <= 2^47) by (clear - ATR AB47; lia).
     
    apply PA_fr_lib.implM_prefix'.
    eapply (seg41_err _ (ac_sp F - S_DS_FRAME) loc m3); [exact LOC3 | exact MI3 |].
    intros m4 C4a C112 MU4 WM4 MI4.
     
    pose proof (gzrep_cells37 GzRepsC.gz_defrepC GzRepsC.gz_infrepC m3 _ pv g' GR4)
      as (CM' & CS' & CW' & CE' & (ma' & CMSG') & BIS' & P0' & P248' & GRG' & GMODE').
    pose proof GRG' as (_ & _ & RMODE' & _ & _ & _ & _ & _ & _ & _ & _ & _ & RPAST' & _ & _ & _ & _ & _ & RERR'
                        & _ & _ & _ & _).
    assert (TRH : forall A cs, rw_cells psegsS m3 A cs -> A + Z.of_nat (cells_size cs) <= pv + 248 -> rw_cells psegsS m4 A cs).
    { intros A cs HC HB. eapply rw_cells_transport; [exact HC | exact MU4 | exact WM4 |].
      cbn [disjoint_from]. split; [| exact I]. left. clear - HB PVA SPA. lia. }
    assert (STT : GzqLeaf.gzerror_stores pv (gz_mode g') (ac_sp F - S_DS_FRAME + 112) = true).
    { unfold GzqLeaf.gzerror_stores, GzqLeaf.gz_mode_ok.
      rewrite (proj2 (Z.eqb_neq pv 0)) by (clear - POS; lia).
      rewrite (proj2 (Z.eqb_neq (ac_sp F - S_DS_FRAME + 112) 0)) by (clear - SPA AL; lia).
      destruct GMODE' as [E0|E0]; rewrite E0; reflexivity. }
     
    eapply (InspectPlain.error _ pv (ac_sp F - S_DS_FRAME + 112) (gz_mode g') (gz_err g') (ma' mod 2^64) m4).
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
    + intros w14 w15 w16 HNS. exfalso. rewrite STT in HNS. discriminate HNS.
    + intros m5 w14 w15 w16 HS CQ MU5 WM5 MI5.
       
      replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2cfc)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2cfc)))
        by (apply bv_eq; vm_compute; reflexivity).
      eapply (seg41_eof _ (ac_sp F - S_DS_FRAME) (gz_err g') m5); [exact CQ |].
      assert (MU45 : munch [(ac_sp F - S_DS_FRAME + 112, ac_sp F - S_DS_FRAME + 116)] m4 m5).
      { intros x [Hx _]. apply MU5. split; [clear - Hx; lia | exact I]. }
      pose proof (munch_trans _ _ _ _ MU4 MU45) as MU35.
      pose proof (wmono_trans psegsS _ _ _ WM4 WM5) as WM35.
      assert (TR35 : forall A cs, rw_cells psegsS m3 A cs -> A + Z.of_nat (cells_size cs) <= pv + 248 ->
                     rw_cells psegsS m5 A cs).
      { intros A cs HC HB. eapply rw_cells_transport; [exact HC | exact MU35 | exact WM35 |].
        cbn [disjoint_from]. split; [| exact I]. left. clear - HB PVA SPA. lia. }
      pose proof (GzqRepCellsP.gzrep_gzeof_cells psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m3 _ pv g' GR4
                    ltac:(clear - POS; lia)) as (EF1 & EF2 & EF3 & EF4 & EF5 & EF6).
       
      eapply (InspectPlain.eof _ pv (gz_mode g') (gz_past g') m5).
      * exact MI5.
      * right. unfold GzqLeaf.gzeof_cells. split; [exact EF1|]. split; [exact EF2|]. split; [exact EF3|].
        split; [exact EF4|].
        split; [exact (TR35 _ _ EF5 ltac:(cbn [cells_size csize]; lia)) | exact (TR35 _ _ EF6 ltac:(cbn [cells_size csize]; lia))].
      * intros y11 y12.
         
        replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2d08)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2d08)))
          by (apply bv_eq; vm_compute; reflexivity).
        eapply seg41_note.
        apply evt_done. cbv beta.
         
        unfold GzRdArmsS.gz_errS, GzRdArmsS.gz_eofS.
        set (ef := if gz_mode g' =? GZ_READ then gz_past g' else 0).
        assert (EOFV : GzqLeaf.gzeof_val pv (gz_mode g') (gz_past g') = ef)
          by (unfold GzqLeaf.gzeof_val, ef; rewrite (proj2 (Z.eqb_neq pv 0)) by (clear - POS; lia); reflexivity).
        rewrite EOFV.
        assert (EFR : -2^31 <= ef < 2^31) by (unfold ef; destruct (gz_mode g' =? GZ_READ); [exact EF4 | lia]).
         
        assert (V5 : VAT psegsS m5 (ac_sp F + S_V_OFF) c2).
        { unfold VAT in *. eapply rw_cells_transport; [exact V4 | exact MU35 | exact WM35 |]. rewrite vcells_size.
          cbn [disjoint_from]. split; [| exact I]. right. clear - A16. unfold S_V_OFF, S_DS_FRAME. lia. }
        assert (ST5 : stk psegsS m5 (ac_lo F) (ac_sp F)).
        { destruct (stk_split psegsS m3 _ (ac_sp F - S_DS_FRAME + 112) _ ST4
                      ltac:(clear - ARS; unfold ARM_STACK_S, S_DS_FRAME in *; lia)) as [SA SBC].
          destruct (stk_split psegsS m3 _ (ac_sp F - S_DS_FRAME + 116) _ SBC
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
        assert (MC5 : MemInvSc librep hp F d4 s m5 c2).
        { refine (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F _ _ s m3 m5
                    [(ac_sp F - S_DS_FRAME + 112, ac_sp F - S_DS_FRAME + 116)] c2 c2
                    AOK MC4 MU35 WM35 _ MI5 ST5 V5 REL4 WF4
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
        eapply implMD_bind.
        { eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - S_DS_FRAME) _ s m5 c2 Fmt41.FMT41
                    (Fmt41.line41 v c0 (gz_err g') ef)
                    [PA_u (Z.of_N v); PA_i c0; PA_i (gz_err g'); PA_i ef] AddrPS.a_dsl_step_74 []
                    [CB 112 (firstn 112 loc); C4 (Z_to_bv 64 (gz_err g')); CB 116 (skipn 116 loc)]);
            first [ exact AOK | exact MC5 | exact FR5 | exact FC | exact OB
                  | (cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold S_DS_FRAME; clear; lia)
                  | (unfold S_DS_FRAME; rewrite Zminus_mod, A16; reflexivity)
                  | (clear; lia)
                  | (clear - ARS; unfold ARM_STACK_S, S_DS_FRAME, S_VNOTE_DEPTH in *; lia)
                  | (apply bytes_at_nil; clear - SPA SPH AL; unfold S_TR_FRAME, S_DS_FRAME in *; lia)
                  | (match goal with |- note_siteGS.fmt_static_S _ _ = true => vm_compute; reflexivity end)
                  | (match goal with |- note_siteGS.args_static_S _ _ => idtac end;
                     cbn [note_siteGS.args_static_S Pf_iface.args_static Pf_iface.arg_static app];
                     split; [destruct VB as [-> | ->]; (split; [cbn; lia | vm_compute; reflexivity]) |];
                     split; [split; [clear - CR; lia | rewrite unsigned_lit_wrap; apply mod64_mod32_37] |];
                     split; [split; [exact RERR' | rewrite F_fmt_fp_lib.sx32_lit by exact RERR'; rewrite Z_to_bv_unsigned;
                                                  apply mod64_mod32_37] |];
                     split; [| exact I]; split; [exact EFR | rewrite unsigned_lit_wrap; apply mod64_mod32_37])
                  | (apply Fmt41.line41_renders;
                     [destruct VB as [-> | ->]; cbn; lia | clear - CR; lia | exact RERR' | exact EFR])
                  | (match goal with |- fp_calls _ _ _ = [] => vm_compute; reflexivity end)
                  | (apply line41_len; destruct VB as [-> | ->]; vm_compute; lia)
                  | (apply line41_bytes; destruct VB as [-> | ->]; apply Forall_forall; intros ch Hch; vm_compute in Hch;
                     destruct Hch as [<-|[]]; lia)
                  | (match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF, S_DS_FRAME;
                     clear; lia)
                  | (match goal with |- ?G => idtac "S41_NOTE_LEFT" G end; fail 1) ]. }
         
        cbv beta. intros [] d5 st5 ms5 PO5.
        destruct PO5 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FRM6
                         & Ed5 & MC6 & FC6 & PR6 & MU6 & WM6).
        cbn [snd] in Ed5, MC6. subst d5.
        apply implMD_ret.
        replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2d28)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2d28)))
          by (apply bv_eq; vm_compute; reflexivity).
        eapply (seg41_tail _ c0 m6); [clear - CR; lia |]. apply evt_done.
        pose proof (line41_len v c0 (gz_err g') ef ltac:(destruct VB as [-> | ->]; vm_compute; lia)) as LL.
        unfold arm_postS. do 27 eexists.
        exists FR6, fc6, m6, (cells_bytes [CB 112 (firstn 112 loc); C4 (Z_to_bv 64 (gz_err g')); CB 116 (skipn 116 loc)]).
        split; [reflexivity|].
        split; [exact FRM6|].
        split; [match goal with |- context [if ?c then _ else _] => destruct c end; unfold DSL_OK, DSL_LIBERR; clear; lia|].
        split; [eexists; exact MC6|].
        split.
        {  
          assert (SV5 : rw_cells psegsS m5 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
          { eapply rw_cells_transport; [exact SV3 | exact MU35 | exact WM35 |].
            cbn [disjoint_from]. split; [| exact I]. right. clear. unfold S_DS_SAVES_OFF. lia. }
          eapply (rw_cells_presS37 F (winVS F)); [exact SV5 | exact PR6 | unfold S_DS_SAVES_OFF; clear; lia |].
          intros q Hq X. rewrite cells_size_map_C8_41, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF, S_DS_FRAME in *.
          clear - Hq X; lia. }
        split.
        {  
          pose proof (rw_cells_merge37 _ _ _ FC6) as M. cbn [cells_size csize Nat.add] in M. exact M. }
        split.
        {  
          apply (PA_fr_lib.presS_trans F (winArmS F) m m3 m6); [exact PRA3|].
          apply (PA_fr_lib.presS_trans F (winArmS F) m3 m5 m6).
          + eapply (presS_win37 F (winArmS F) s (LA4 ++ LBL4) _ m3 m5); [exact HP4 | exact SPA | exact MU35 | exact WM35 |].
            apply Forall_cons; [| apply Forall_nil]. cbn. intros a Ha.
            split; [right; unfold winDS, S_DS_SAVES_OFF; clear - Ha; lia | clear - Ha; lia].
          + eapply presS_mono41; [exact PR6 | intros a Ha; left; exact Ha]. }
         
        pose proof (mf_trans _ 1 _ _ _ MF4 (PA_model.vnote_d_mf true (Fmt41.line41 v c0 (gz_err g') ef) _
                      ltac:(clear - LL; lia) PC4) ltac:(clear - KB; lia) ltac:(clear; lia)) as MF6.
        exact (mf_arm_frame _ _ _ MF6 ltac:(unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear - KB; lia)).
  Qed.

  

  Lemma call41 : forall F (d : DS) m sv (loc : list byte) fc FR s (d2 : DS) m2 c2 (slot : N)
      (e : handle DslZlibS.zobj) g (v : N) (RA : Z)
      (x9 x11 x12 x13 x14 x15 x16 x17 x19 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 t3 t4 t5 t6 : word),
    sactx_ok F -> frm0 fc -> length sv = 13%nat -> dinv d -> arm_room d ->
    SysState.sysm_file_size (DslZlibS.zt_sys (d_t d)) <= SysState.FILE_MAX /\
      SysAbsentOk.sys_absent_ok (DslZlibS.zt_sys (d_t d)) -> gz_roomS d ->
    (exists x, d2 = sd_pc d x /\ d_pc d <= x <= d_fe d) ->
    MemInvSc librep hp F d2 s m2 c2 -> ExitKitP.exit_kitP m2 ->
    rw_cells psegsS m2 (ac_sp F - S_DS_FRAME) [CB 232 loc] ->
    rw_cells psegsS m2 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) ->
    presS F (winArmS F) m m2 ->
    (slot < 16)%N -> nthN slot (d_h d2) h_empty = e -> h_kind e = K_GZ -> h_p e = Some (ZO_gz g) ->
    0 < nthN slot (pws c2) 0 ->
    ((v = 1%N /\ RA = addr! (AddrPS.f_dsl_step + 0xfd4)) \/ (v = 0%N /\ RA = addr! (AddrPS.f_dsl_step + 0x2ce4))) ->
    implM psegsS
      ((' (c, g') <-
          ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
            (fun hk => GzRdOpsM.gzgetc_m StrError.strerror_m (@GzErrorS.gz_error_h)
                         (fun G => @GzReadFuel.rd_look StrError.strerror_m G)
                         (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G)
                         hk GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL g);;
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore slot K_GZ (ZO_gz g') (h_n e);;;
        znote ps_so set_so_ps
          (DslBytes.s "gz_getc v="%string ++ udecN v ++ DslBytes.s " c="%string ++ sdecZ c ++
           DslBytes.s " err="%string ++ sdecZ (GzRdArmsS.gz_errS g') ++ DslBytes.s " eof="%string ++
           sdecZ (GzRdArmsS.gz_eofS g') ++ [10]);;;
        ret (if c <? 0 then DSL_LIBERR else DSL_OK)) d2)
      s (arm_postS librep hp F 41 d m sv (wz (ac_gp F)) (wz RATP))
      (MS (mkR (Z_to_bv 64 RA) (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) (wz (ac_gp F)) (wz RATP) t0 t1 t2
              (Z_to_bv 64 (ac_sp F + S_V_OFF)) x9 (Z_to_bv 64 (nthN slot (pws c2) 0)) x11 x12 x13 x14 x15 x16 x17
              (Z_to_bv 64 (nthN slot (pws c2) 0)) x19 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrPS.f_gzgetc) fc None m2 (seg_rom psegsS)).
  Proof using GZCP0 GZEA GZG GZGETC_LE GZGNR GZOK GZRH GZUI GZWB GZWQ LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME
              LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV NOTE RUNK TW GZSZ0.
    intros F d m sv loc fc FR s d2 m2 c2 slot e g v RA x9 x11 x12 x13 x14 x15 x16 x17 x19 s4 s5 s6 s7 s8 s9 s10 s11
      t0 t1 t2 t3 t4 t5 t6 AOK FC LSV DI AR FS GZROOM (xx & ED2 & PCB) MC2 XK2 LOC2 SV2 PRA2 SL EN EK HPG POS VRA.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AR as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    set (pv := nthN slot (pws c2) 0) in *.
    assert (DT2 : d_t d2 = d_t d) by (rewrite ED2; destruct d; reflexivity).
    assert (DH2 : d_h d2 = d_h d) by (rewrite ED2; destruct d; reflexivity).
    assert (SS2 : d_steps d2 = d_steps d) by (rewrite ED2; destruct d; reflexivity).
    destruct (proj1 (MemInvSc_NL librep hp F _ s m2 c2) MC2) as (LA2 & LBL2 & NL2 & LR2).
    pose proof NL2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & AEF2 & SO2 & PAY2 & CFG2 & IB21 & IB22 & IB23 & ERR2
                       & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GB2).
     
    lazymatch type of GB2 with
    | _ /\ _ => let G := fresh "GBr" in destruct GB2 as [G _]; rename G into GB2
    | _ => idtac
    end.
    pose proof WF2 as WF20. destruct WF20 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL2 WH2 _ _ _ _].
    assert (EIN : In e (d_h d2)) by (rewrite <- EN, nthN_nth; apply nth_In; rewrite WHL2; lia).
    assert (HPG2 : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_gz g)) by (rewrite EN; exact HPG).
     
    assert (STP : 0 <= d_steps d - 1 <= GzBoundS.GZ_STEPS_MAX).
    { pose proof (di_wf _ DI) as WFd. pose proof (vw_steps _ WFd) as STV1. pose proof (vw_budget _ WFd) as STV2.
      pose proof (vw_step_max _ WFd) as STV3. destruct GZROOM as (STV0 & _).
      unfold GzBoundS.GZ_STEPS_MAX. clear - STV0 STV1 STV2 STV3. lia. }
    destruct (LR_KINDS m2 _ (pws c2) LA2 LBL2 LR2) as (KE & KG & _).
    pose proof (KG slot g SL HPG2) as GHI.
    pose proof GHI as (GR & GRD & GWR).
    pose proof (gzrep_cells37 GzRepsC.gz_defrepC GzRepsC.gz_infrepC m2 _ pv g GR)
      as (CM & CS & CW & CE & (ma & CMSG) & BIS & P0 & P248 & GRG & GMODE).
    pose proof BIS as (k0 & Hk0 & HA0 & Hn0).
    assert (K0L : In k0 LBL2) by exact (LibBlkMap.bmap_In _ _ _ _ Hk0).
    assert (K0F : In k0 (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; right; exact K0L).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 K0F) as (KR1 & _ & KR3 & KR4 & KR5).
    assert (PVA : pv + 248 <= ATOP) by (clear - KR4 HA0 Hn0; lia).
    assert (SPA : ATOP <= ac_sp F - S_DS_FRAME) by (clear - ALO ARS; unfold ARM_STACK_S in ARS; lia).
    pose proof (LR_BLKS m2 _ (pws c2) LA2 LBL2 LR2) as (PB2 & LBR2).
    assert (DI2 : dinv d2) by (rewrite ED2; apply dinv_sd_pc41; [exact DI | rewrite <- ED2; exact WF2]).
    pose proof (di_ids _ DI2) as [LT2 ND2].
    assert (AR2 : arm_room d2) by (rewrite ED2; apply arm_room_sd_pc41; [exact AR | lia]).
    assert (NDL2 : List.NoDup (map blk_id LBL2)).
    { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP2) as ND. rewrite !map_app in ND.
      exact (nodup_app_r37 _ _ (nodup_app_r37 _ _ ND)). }
    assert (SW2 : SysState.sys_wf (DslZlibS.zt_sys (d_t d2))) by exact (SysCellsP.sys_cells_wf _ _ _ _ SYS2).
    assert (DR : 0 <= GZGETC_DEPTH <= ARM_STACK_S)
      by (pose proof GzArmCallP.gz_room_close as RC; clear - GZGETC_LE RC; lia).
    destruct (GzArmCallP.gzarm_sp_room F GZGETC_DEPTH AOK DR) as (DLO & SP16).
    pose proof (proj2 (proj2 XK2)) as LOCK2.
    assert (RAE : bv_unsigned (Z_to_bv 64 RA) mod 2 = 0)
      by (destruct VRA as [[_ ->]|[_ ->]]; rewrite unsigned_lit by lia; reflexivity).
    destruct GMODE as [MR|MW].
    2: {  
      assert (MNR : gz_mode g <> GZ_READ) by (rewrite MW; unfold GZ_READ, GZ_WRITE; discriminate).
      assert (MNRb : (gz_mode g =? GZ_READ) = false) by (apply Z.eqb_neq; exact MNR).
      assert (NDG : List.NoDup (gz_blks g)).
      { pose proof (Permutation_NoDup PB2 ND2) as NDS.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks in NDS.
        pose proof (GzInHeapS.nodup_flat_map_in _ _
                      (fun e0 => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p e0)) _ e EIN NDS)
          as H. cbv beta in H. rewrite HPG in H. exact H. }
      pose proof (GZOK m2 _ pv g GHI NDG) as OKG.
      assert (ENT : GzRdDinvS.rd_entry g) by (split; [exact OKG | intros MR'; exfalso; exact (MNR MR')]).
      destruct (RUNK g ENT) as (j & RUNL).
      destruct (RUNL (ZHooksS.gs0 d2) SW2) as (a & gh' & es & E & _ & _ & _ & _ & TK & NT & _ & _ & _ & HR).
      cbv beta in E, HR. unfold GzRdDinvS.GZGETC_RUN_TICKS in NT.
      assert (RNR : a = (-1, g) /\ gh' = ZHooksS.gs0 d2).
      { pose proof E as E'. unfold GzRdOpsM.gzgetc_m in E'. rewrite MNRb in E'. cbn [negb] in E'.
        unfold ZIface.sret in E'. injection E' as E1 E2. split; symmetry; assumption. }
      destruct RNR as [-> ->].
      eapply implMD_bind.
      { refine (@ZliftSRefileP.zliftS_refile _ raw_malloc raw_free psegsS _ ZHooksD.G0 _ snd
                  (fun r kept => Permutation (gz_blks (snd r)) kept) 9 j d2 slot g s _ _ RUNL _ SW2 HPG2 PB2 ND2 LT2 _ _ _).
        - intros ax kept PK. exact PK.
        - pose proof (vw_alloc_n _ WF2) as WA. lia.
        - destruct AR2 as (_ & AR22 & _). unfold ARM_TICKS_MAX in AR22. lia.
        - refine (ZliftSExitErrnoP.zliftS_exit_implM_errno psegsS _ ZHooksD.G0 _ d2 (-1, g) (ZHooksS.gs0 d2) s _ _ E _).
          eapply (zliftS_exit_nolog41 psegsS ZHooksD.G0 _ d2 (-1, g) (ZHooksS.gs0 d2) s); [exact E | reflexivity |].
          erewrite (zliftS_at41 _
            (fun hk => GzRdOpsM.gzgetc_m StrError.strerror_m (@GzErrorS.gz_error_h)
                         (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m 0) hk 0 0 0 g) d2)
            by (cbv beta; unfold GzRdOpsM.gzgetc_m; rewrite MNRb; reflexivity).
          refine (GZGNR pv g d2 s (ac_lb F ++ LA2) LBL2 m2
                    _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _ _  _
                    FR fc (ac_lo F) (ac_ab F) _ _ _ _ _ _ _).
          + apply unsigned_lit. lia.
          + refine (GzArmCallP.minv_gz_call_pre librep hp F d2 s m2 c2 LA2 LBL2 (GzArmCallP.gzarm_sp F) GZGETC_DEPTH
                      0 _ fc AOK NL2 LR2 LR_BLKS DI2 AR2 _ DLO _ SP16 _ RAE FC LOCK2).
            * lia.
            * lia.
            * unfold ARM_TICKS_MAX. lia.
          + exact GR.
          + exact (GzInHeapS.gz_in_heap_slotS d2 (ac_lb F ++ LA2) LBL2 slot g HPG2 ND2 PB2 LBR2 NDL2).
          + exact MNR.
          + exact I.
          + intros a0 []. }
       
      intros [c0 g'] d' s' ms' (((POST & DB0) & FA & ZX & TKD & SO' & ZE) & RF).
      cbn [fst snd] in FA, ZX, TKD, ZE, RF, DB0.
       
      assert (ERD : GzRdErrno.erange (DslZlibS.zt_errno (d_t d'))).
      { rewrite ZE. pose proof (zterr41 d2 (LR_ZTINV _ _ _ _ _ LR2)) as ER2.
        first [exact ER2 | (cbn [ZHooksS.gs_errno ZHooksS.gs0]; exact ER2)]. }
      injection FA as -> ->.
      cbv beta iota in POST |- *.
      destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' & LBL'
                        & -> & GPOST & ELB & _ & _ & REP' & WK').
      cbn [fst snd] in REP', WK'.
      pose proof GPOST as ((MI' & STK' & AUX' & RH'' & LRB' & RP' & SYSC' & ERRC' & SCH' & KEEP') & XP' & NDB' & IDS').
      assert (ALN : 0 <= d_alloc_n d' < 2^31).
      { rewrite TKD, TK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        pose proof (vw_alloc_n _ WF2) as WA. destruct AR2 as (_ & AR22 & _). unfold ARM_TICKS_MAX in AR22.
        clear - WA AR22 NT.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
      assert (SPR : ac_lo F <= GzArmCallP.gzarm_sp F <= GzArmCallP.gzarm_sp F)
        by (unfold GzArmCallP.gzarm_sp, ARM_STACK_S in *; lia).
      assert (XIN : forall a, (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d2) LBL2) pv g a \/ GzReadP.no_buf a) ->
                              in_block LBL2 a).
      { intros a [[Ha|(b & k & Hb & _ & Hk & Hr)]|[]].
        - exists k0. split; [exact K0L | clear - Ha HA0 Hn0; lia].
        - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk) | exact Hr]. }
      destruct (GzArmCallPf.minv_of_gz_call_post hp F d2 d' s s' m2 m' c2 LA2 LBL2 LBL' _ (GzArmCallP.gzarm_sp F) fc'
                  AOK SPR NL2 GPOST XIN ZX ALN SO') as (NL' & PRC & MAG & FRM' & NDB'' & IDS'').
      cbn [snd] in RF.
      pose proof RF as (FB & nb & INCF & EB' & DH' & PERM' & NDB3 & FRESH).
      match type of GPOST with
      | GzCallP.gz_call_post ?s1 ?s2 ?s3 ?s4 ?s5 ?s6 ?s7 ?s8 ?sp ?tp ?LB ?LBL _ ?lo ?mm ?st ?dd ?mm' ?LL ?ff ?BB =>
          assert (GPOST2 : GzCallP.gz_call_post s1 s2 s3 s4 s5 s6 s7 s8 sp tp LB LBL
                             (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d2) LBL2) pv g) lo mm st dd mm' LL ff BB)
      end.
      { destruct GPOST as ((G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10) & G11 & G12 & G13).
        refine (conj (conj G1 (conj G2 (conj G3 (conj G4 (conj G5 (conj _ (conj G7 (conj G8 (conj G9 _)))))))))
                     (conj G11 (conj G12 G13))).
        - eapply PSpPres.rpres_weaken; [exact G6 | apply Z.le_refl | intros b0 Hb0; exact Hb0 |].
          intros a [[Ha|[]]|Ha]; [left; exact Ha | right; exact Ha].
        - intros k Hk. destruct (G10 k Hk) as [Hk'|Hk']; [left; exact Hk' | right].
          intros a Ha. destruct (Hk' a Ha) as [Hx|[]]. exact Hx. }
      destruct (GzRefileMachS.refile_mach hp F d2 d' s s' m2 m' c2 LA2 LBL2 LBL' (GzArmCallP.gzarm_sp F) fc' slot g g 9
                  AOK SPR NL2 GPOST2 SL HPG2 BIS PB2 ND2 LBR2 RF) as (M2 & M3).
      set (HE4 := {| h_kind := K_GZ; h_p := Some (ZO_gz g); h_n := h_n e |} : handle DslZlibS.zobj).
      set (HS4 := set_nthN slot (d_h d') HE4).
      set (d4 := sd_h d' HS4).
      assert (ET' : d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d2) (DslZlibS.zt_sys (d_t d')))
                                                   (DslZlibS.zt_errno (d_t d'))) by exact (f_equal d_t ZX).
      assert (EA' : d_arena d' = d_arena d2) by exact (f_equal d_arena ZX).
      assert (OB' : d_out_bytes d' = d_out_bytes d2) by exact (f_equal d_out_bytes ZX).
      assert (PC4 : d_pc d4 <= d_fe d4).
      { change (d_pc d4 <= d_fe d4) with (d_pc d' <= d_fe d'). rewrite ZX. exact (proj1 AR2). }
      assert (ALB : d_alloc_n d2 <= d_alloc_n d' <= d_alloc_n d2 + 9).
      { rewrite TKD, TK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        pose proof (vw_alloc_n _ WF2) as WA. destruct AR2 as (_ & AR22 & _). unfold ARM_TICKS_MAX in AR22.
        clear - WA AR22 NT.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
      assert (EN' : nthN slot (d_h d') h_empty = e) by (rewrite DH'; exact EN).
      assert (ZT4 : ZtInvU.ztinv d4).
      { pose proof (ztinv_t41 d2 (DslZlibS.zt_sys (d_t d')) (DslZlibS.zt_errno (d_t d')) (LR_ZTINV _ _ _ _ _ LR2) ERD) as ZT3.
        refine (ztinv_refile37 _ d4 slot HE4 ZT3 _ _ _ _ _).
        - change (d_t d4) with (d_t d'). rewrite ET'. reflexivity.
        - change (d_h d4) with HS4. unfold HS4. rewrite DH'. reflexivity.
        - intros z ds H. unfold HE4 in H. discriminate H.
        - intros z st0 H. unfold HE4 in H. discriminate H.
        - intros g0 Hp. unfold HE4 in Hp. cbn [h_p] in Hp. injection Hp as Eg0. subst g0.
          unfold HE4. cbn [h_n].
          pose proof (LR_ZTINV _ _ _ _ _ LR2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZSM & _).
          destruct (ZSM e g EIN HPG) as [[MM NN]|[MM NN]]; [left | right]; (split; [exact MM | exact NN]). }
      assert (HINV : GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC
                       GzRepsC.gz_whinvC m' (LibBlkMap.bmap (d_blocks d4) LBL') pv g).
      { split; [exact REP'|]. split.
        - intros MR'. exfalso. exact (MNR MR').
        - intros _. destruct (GWR MW) as (HV0 & WH0). split; [exact HV0 | exact (WK' WH0)]. }
      assert (LR4 : librep m' d4 (pws c2) LA2 LBL').
      { refine (LR_REFILE_GZ m2 m' d2 d4 (pws c2) LA2 LBL2 LBL' slot g g (DslZlibS.zt_sys (d_t d'))
                  (DslZlibS.zt_errno (d_t d')) [] [] [] LR2 SL HPG2 _ _ _ _ _ _ _ ND2 NDB' _ ZT4 HINV M2 M3).
        - change (d_h d4) with HS4. unfold HS4, HE4. rewrite DH', EN. reflexivity.
        - change (d_t d4) with (d_t d'). exact ET'.
        - change (d_arena d4) with (d_arena d'). exact EA'.
        - intros ? [].
        - change (d_blocks d4) with (d_blocks d'). rewrite DB0. reflexivity.
        - rewrite ELB. reflexivity.
        - first [exact I | constructor | reflexivity].
        - change (d_blocks d4) with (d_blocks d'). change (d_h d4) with HS4.
          unfold HS4, HE4. rewrite DH'. unfold ZliftSRefileP.gz_refile_h in PERM'. rewrite EN in PERM'. exact PERM'. }
      pose proof NL' as (V' & REL' & WF' & _ & _ & HP' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI' & ST' & _).
      pose proof WF' as WF'0. destruct WF'0 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL' WH' _ _ _ _].
      assert (HSR' : hs_rel hp (d_h d') (mv_h c2)).
      { pose proof REL' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                            & _ & _ & H & _). exact H. }
      assert (HSR4 : hs_rel hp HS4 (mv_h c2)).
      { unfold HS4. rewrite set_nthN_set_nth. apply (hs_rel_set_nth37 hp _ _ _ HE4 h_empty HSR').
        intros [[k p] n] HRS. rewrite <- nthN_nth, EN' in HRS. unfold HE4. cbn in HRS |- *.
        destruct HRS as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ.
        split; [rewrite Hk; exact EK|]. split; [apply LR_HP_SOME; clear - PNZ Hp; lia|]. split; [exact Hp | exact Hn]. }
      assert (WF4 : vm_wf d4).
      { apply vm_wf_sd_h37; [exact WF' | unfold HS4; rewrite length_set_nthN; exact WHL' |].
        unfold HS4. rewrite set_nthN_set_nth.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.Forall_set_nth; [exact WH' |].
        assert (EIN' : In e (d_h d')) by (rewrite DH'; exact EIN).
        pose proof (proj1 (Forall_forall _ _) WH' e EIN') as (W1 & W2). cbv beta in W1, W2 |- *. unfold HE4.
        cbn [h_kind h_n]. rewrite <- EK. split; [exact W1 | exact W2]. }
       
      assert (GB4 : forall i g0, (i < 16)%N -> h_p (nthN i (d_h (sd_h d' HS4)) h_empty) = Some (ZO_gz g0) ->
                      GzBoundS.gz_runU (d_steps (sd_h d' HS4)) g0)
        by exact (runU_refile41 d2 d' slot HE4 g DH' (f_equal d_steps ZX) SL WHL' GB2 eq_refl (GB2 slot g SL HPG2)).
      pose proof (minvnl_hstore37 hp F d' HS4 s' m' m' c2 LA2 LBL' _ [] AOK NL' (munch_refl [] m') (wmono_refl psegsS m')
                    MEMI' (Forall_nil _) (vm_rel_sd_h37 _ _ _ _ _ _ REL' HSR4) WF4 GB4) as NL4.
      assert (MC4 : MemInvSc librep hp F d4 s' m' c2) by (apply MemInvSc_NL; exists LA2, LBL'; split; [exact NL4 | exact LR4]).
      apply PA_fr_lib.implMD_modify_bind. cbv beta.
      change (sd_h d' (set_nthN slot (d_h d') HE4)) with d4.
      assert (LOC' : rw_cells psegsS m' (ac_sp F - S_DS_FRAME) [CB 232 loc]).
      { eapply DrvAgree.rw_cells_magree; [exact MAG | exact LOC2 |]. intros a Ha. unfold GzArmCallP.gzarm_sp. clear - Ha. lia. }
      assert (SVM : rw_cells psegsS m' (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply DrvAgree.rw_cells_magree; [exact MAG | exact SV2 |]. intros a Ha.
        unfold GzArmCallP.gzarm_sp, S_DS_SAVES_OFF in *. clear - Ha. lia. }
      assert (PRA3 : presS F (winArmS F) m m') by exact (PA_fr_lib.presS_trans F (winArmS F) m m2 m' PRA2 PRC).
      assert (MF2 : mf 0 d d2) by (rewrite ED2; apply mf_sd_pc37; exact PCB).
      pose proof (mf_trans 0 9 _ _ _ MF2 (mf_zexit41 d2 d' HS4 9 ZX ALB (proj1 AR2) ltac:(clear; lia))
                    ltac:(clear; lia) ltac:(clear; lia)) as MF4.
      assert (OB4 : d_out_bytes d4 + 239 < 2^63).
      { change (d_out_bytes d4) with (d_out_bytes d'). rewrite OB', ED2. clear - RM3. destruct d. cbn in *. lia. }
      apply PA_fr_lib.implM_prefix'.
      destruct VRA as [[-> ->]|[-> ->]].
      - replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xfd4)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xfd4)))
          by (apply bv_eq; vm_compute; reflexivity).
        eapply seg41_r1. apply evt_done.
        eapply (tail41 F d m sv loc fc' F' s' d4 m' c2 pv g (-1) 1%N 9);
          [exact AOK | exact FRM' | exact LSV | exact MC4 | exact MI' | eexists; exact REP' | exact POS | exact PVA
          | exact LOC' | exact SVM | exact PRA3 | exact MF4 | lia | exact PC4 | exact OB4 | lia | right; reflexivity].
      - replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2ce4)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2ce4)))
          by (apply bv_eq; vm_compute; reflexivity).
        eapply seg41_r0. eapply seg41_s3z. apply evt_done.
        eapply (tail41 F d m sv loc fc' F' s' d4 m' c2 pv g (-1) 0%N 9);
          [exact AOK | exact FRM' | exact LSV | exact MC4 | exact MI' | eexists; exact REP' | exact POS | exact PVA
          | exact LOC' | exact SVM | exact PRA3 | exact MF4 | lia | exact PC4 | exact OB4 | lia | left; reflexivity]. }
     
    pose proof (GZRH m2 _ pv g GHI MR) as RH.
    pose proof (GZWQ m2 _ pv g GHI MR) as RWQ.
    pose proof (GZUI m2 _ pv g GHI MR) as UI.
    pose proof (GZWB m2 _ pv g GHI MR) as WB.
    pose proof (GZCP0 m2 _ pv g GHI MR) as CP0.
    pose proof (GZEA m2 _ pv g GHI MR) as EAQ.
    assert (NDG : List.NoDup (gz_blks g)).
    { pose proof (Permutation_NoDup PB2 ND2) as NDS.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks in NDS.
      pose proof (GzInHeapS.nodup_flat_map_in _ _
                    (fun e0 => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p e0)) _ e EIN NDS)
        as H. cbv beta in H. rewrite HPG in H. exact H. }
    pose proof (GZOK m2 _ pv g GHI NDG) as OKG.
    pose proof OKG as (_ & _ & _ & MSGOK).
    pose proof (GzRdWBridge.gz_rdW_of_oi g RWQ UI WB) as RDW.
    assert (ENT : GzRdDinvS.rd_entry g) by (split; [exact OKG | intros _; exact (conj RWQ (conj UI WB))]).
    destruct (RUNK g ENT) as (j & RUNL).
    destruct (RUNL (ZHooksS.gs0 d2) SW2) as (a & gh' & es & E & _ & _ & _ & _ & TK & NT & _ & _ & _ & HR).
    cbv beta in E, HR. unfold GzRdDinvS.GZGETC_RUN_TICKS in NT.
    destruct a as [c0 g'].
    

    assert (BG : GzBoundS.gz_runU (d_steps d - 1) g).
    { destruct GZROOM as (_ & GRM). apply (GRM slot g SL). rewrite <- DH2, EN. exact HPG. }
    pose proof (GzBoundS_proof.gz_runU_bnd _ g STP BG) as BNDG.
    pose proof (GzGrowS_proof.gzgetc_grow g GzReadM.GZ_RD_FUEL GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g)
                  (ZHooksS.gs0 d2) (c0, g') gh' ENT BNDG SW2 E) as GRW.
    destruct (GRW (proj1 BG)) as (LW' & SM').
    assert (GB1 : GzBoundS.gz_runU (d_steps d2) g').
    { rewrite SS2. replace (d_steps d) with (d_steps d - 1 + 1) by lia.
      apply (GzBoundS_proof.gz_runU_step (d_steps d - 1) g g'); [lia | exact BG | exact LW' |].
      cbn [snd] in SM'. unfold GzGrowS.GZ_B2, GzBoundS.GZ_STEP in *. lia. }
    

    assert (FS2 : SysState.sysm_file_size (zt_sys (d_t d2)) <= SysState.FILE_MAX /\
                  SysAbsentOk.sys_absent_ok (zt_sys (d_t d2))) by (rewrite DT2; exact FS).
    pose proof (zterr41 d2 (LR_ZTINV _ _ _ _ _ LR2)) as ER2.
    assert (ERG : GzRdErrno.erange (ZHooksS.gs_errno gh')).
    { refine (GzRdErrno.gzgetc_errno ZHooksD.G0 GzReadM.GZ_RD_FUEL GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g)
                GzReadM.GZ_RD_FUEL g (ZHooksS.gs0 d2) (c0, g') gh' _ E).
      first [exact ER2 | (cbn [ZHooksS.gs_errno ZHooksS.gs0]; exact ER2)]. }
    eapply implMD_bind.
    { refine (@ZliftSRefileP.zliftS_refile _ raw_malloc raw_free psegsS _ ZHooksD.G0 _ snd
                (fun r kept => Permutation (gz_blks (snd r)) kept) 9 j d2 slot g s _ _ RUNL _ SW2 HPG2 PB2 ND2 LT2 _ _ _).
      - intros ax kept PK. exact PK.
      - pose proof (vw_alloc_n _ WF2) as WA. lia.
      - destruct AR2 as (_ & AR22 & _). unfold ARM_TICKS_MAX in AR22. lia.
      - refine (ZliftSExitErrnoP.zliftS_exit_implM_errno psegsS _ ZHooksD.G0 _ d2 (c0, g') gh' s _ _ E _).
        refine (GZG pv g GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) (le_n _) (le_n _) d2 s (ac_lb F ++ LA2) LBL2 m2
                  _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _ _  _
                  FR fc (ac_lo F) (ac_ab F) _ _ _ _ _
                  (conj (GzArmRdF2.rd_f2_of_guard (zt_sys (d_t d2)) (GzStateS.gz_fd g) (proj1 FS2) (proj2 FS2))
                        (conj SW2 ER2)) _ _).
        + split; [apply unsigned_lit; lia | exact POS].
        + refine (GzArmCallP.minv_gz_call_pre librep hp F d2 s m2 c2 LA2 LBL2 (GzArmCallP.gzarm_sp F) GZGETC_DEPTH
                    GzRdOpsP.GZGETC_TICKS_W _ fc AOK NL2 LR2 LR_BLKS DI2 AR2 _ DLO _ SP16 _ RAE FC LOCK2).
          * lia.
          * lia.
          * unfold GzRdOpsP.GZGETC_TICKS_W, ARM_TICKS_MAX. lia.
        + exact GR.
        + exact (GzInHeapS.gz_in_heap_slotS d2 (ac_lb F ++ LA2) LBL2 slot g HPG2 ND2 PB2 LBR2 NDL2).
        + split; [exact RH | split; [exact RDW | split; [exact MSGOK | split; [exact CP0 | split; [exact EAQ |
            split; [exact (GZSZ0 m2 _ pv g GHI MR) | exact BNDG]]]]]].
        + exact I.
        + intros a0 [].
    }
     
    intros rg d' s' ms' ((POST & FA & ZX & TKD & SO' & ZE) & RF).
    cbn [fst snd] in FA, ZX, TKD, ZE, RF. subst rg.
    assert (ERD : GzRdErrno.erange (DslZlibS.zt_errno (d_t d'))) by (rewrite ZE; exact ERG).
    cbv beta iota in POST |- *.
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' & LBL'
                      & -> & GPOST & LK & (REP' & RH' & RDW' & CP0') & CR).
    cbn [fst snd] in REP', RH', RDW', CP0', CR.
    pose proof GPOST as ((MI' & STK' & AUX' & RH'' & LRB' & RP' & SYSC' & ERRC' & SCH' & KEEP') & XP' & NDB' & IDS').
    assert (ALN : 0 <= d_alloc_n d' < 2^31).
    { rewrite TKD, TK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
      pose proof (vw_alloc_n _ WF2) as WA. destruct AR2 as (_ & AR22 & _). unfold ARM_TICKS_MAX in AR22.
      clear - WA AR22 NT.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
    assert (SPR : ac_lo F <= GzArmCallP.gzarm_sp F <= GzArmCallP.gzarm_sp F)
      by (unfold GzArmCallP.gzarm_sp, ARM_STACK_S in *; lia).
    assert (XIN : forall a, (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d2) LBL2) pv g a \/ GzReadP.no_buf a) ->
                            in_block LBL2 a).
    { intros a [[Ha|(b & k & Hb & _ & Hk & Hr)]|[]].
      - exists k0. split; [exact K0L | clear - Ha HA0 Hn0; lia].
      - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk) | exact Hr]. }
    destruct (GzArmCallPf.minv_of_gz_call_post hp F d2 d' s s' m2 m' c2 LA2 LBL2 LBL' _ (GzArmCallP.gzarm_sp F) fc'
                AOK SPR NL2 GPOST XIN ZX ALN SO') as (NL' & PRC & MAG & FRM' & NDB'' & IDS'').
     
    cbn [snd] in RF.
    pose proof RF as (FB & nb & INCF & EB' & DH' & PERM' & NDB3 & FRESH).
    assert (NDL' : List.NoDup (map blk_id LBL')).
    { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH'') as ND. rewrite !map_app in ND.
      exact (nodup_app_r37 _ _ ND). }
    destruct (ZliftSRefileP.refile_lbl d2 d' FB nb LBL2 LBL' EB' LBR2 LRB' ND2 NDB' NDL' LK) as (NL & EL' & LRNB).
     
    match type of GPOST with
    | GzCallP.gz_call_post ?s1 ?s2 ?s3 ?s4 ?s5 ?s6 ?s7 ?s8 ?sp ?tp ?LB ?LBL _ ?lo ?mm ?st ?dd ?mm' ?LL ?ff ?BB =>
        assert (GPOST2 : GzCallP.gz_call_post s1 s2 s3 s4 s5 s6 s7 s8 sp tp LB LBL
                           (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d2) LBL2) pv g) lo mm st dd mm' LL ff BB)
    end.
    { destruct GPOST as ((G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10) & G11 & G12 & G13).
      refine (conj (conj G1 (conj G2 (conj G3 (conj G4 (conj G5 (conj _ (conj G7 (conj G8 (conj G9 _)))))))))
                   (conj G11 (conj G12 G13))).
      - eapply PSpPres.rpres_weaken; [exact G6 | apply Z.le_refl | intros b0 Hb0; exact Hb0 |].
        intros a [[Ha|[]]|Ha]; [left; exact Ha | right; exact Ha].
      - intros k Hk. destruct (G10 k Hk) as [Hk'|Hk']; [left; exact Hk' | right].
        intros a Ha. destruct (Hk' a Ha) as [Hx|[]]. exact Hx. }
    destruct (GzRefileMachS.refile_mach hp F d2 d' s s' m2 m' c2 LA2 LBL2 LBL' (GzArmCallP.gzarm_sp F) fc' slot g g' 9
                AOK SPR NL2 GPOST2 SL HPG2 BIS PB2 ND2 LBR2 RF) as (M2 & M3).
    set (HE4 := {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |} : handle DslZlibS.zobj).
    set (HS4 := set_nthN slot (d_h d') HE4).
    set (d4 := sd_h d' HS4).
    assert (ET' : d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d2) (DslZlibS.zt_sys (d_t d')))
                                                 (DslZlibS.zt_errno (d_t d'))) by exact (f_equal d_t ZX).
    assert (EA' : d_arena d' = d_arena d2) by exact (f_equal d_arena ZX).
    assert (OB' : d_out_bytes d' = d_out_bytes d2) by exact (f_equal d_out_bytes ZX).
    assert (PC4 : d_pc d4 <= d_fe d4).
    { change (d_pc d4 <= d_fe d4) with (d_pc d' <= d_fe d'). rewrite ZX. exact (proj1 AR2). }
    assert (ALB : d_alloc_n d2 <= d_alloc_n d' <= d_alloc_n d2 + 9).
    { rewrite TKD, TK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
      pose proof (vw_alloc_n _ WF2) as WA. destruct AR2 as (_ & AR22 & _). unfold ARM_TICKS_MAX in AR22.
      clear - WA AR22 NT.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
    assert (EN' : nthN slot (d_h d') h_empty = e) by (rewrite DH'; exact EN).
    assert (GM : gz_mode g' = gz_mode g) by (rewrite MR; exact (proj1 RH')).
     
    pose proof (gzgetc_sz41 ZHooksD.G0 GzReadM.GZ_RD_FUEL GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL g
                  (GZSZ0 m2 _ pv g GHI MR) (GzReadSzPf.rhinv_want g RH) _ _ _ E) as SZR.
    cbn [snd] in SZR.
    pose proof (GzEAKeepLoad.gzgetc_m_ear GzStateS.GZ_READ StrError.strerror_m GzReadM.GZ_RD_FUEL (ZHooksS.hooksS ZHooksD.G0)
                  GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL g _ _ _ (fun _ => EAQ) E (proj1 RH'))
      as EAR.
    cbn [snd] in EAR.
    assert (ZT4 : ZtInvU.ztinv d4).
    { pose proof (ztinv_t41 d2 (DslZlibS.zt_sys (d_t d')) (DslZlibS.zt_errno (d_t d')) (LR_ZTINV _ _ _ _ _ LR2) ERD) as ZT3.
      refine (ztinv_refile37 _ d4 slot HE4 ZT3 _ _ _ _ _).
      - change (d_t d4) with (d_t d'). rewrite ET'. reflexivity.
      - change (d_h d4) with HS4. unfold HS4. rewrite DH'. reflexivity.
      - intros z ds H. unfold HE4 in H. discriminate H.
      - intros z st0 H. unfold HE4 in H. discriminate H.
      - intros g0 Hp. unfold HE4 in Hp. cbn [h_p] in Hp. injection Hp as Eg0. subst g0.
        unfold HE4. cbn [h_n].
        pose proof (LR_ZTINV _ _ _ _ _ LR2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZSM & _).
        destruct (ZSM e g EIN HPG) as [[MM NN]|[MM NN]]; [left | right]; (split; [rewrite GM; exact MM | exact NN]). }
    assert (LR4 : librep m' d4 (pws c2) LA2 LBL').
    { refine (LR_REFILE_GZ m2 m' d2 d4 (pws c2) LA2 LBL2 LBL' slot g g' (DslZlibS.zt_sys (d_t d'))
                (DslZlibS.zt_errno (d_t d')) FB nb NL LR2 SL HPG2 _ _ _ INCF _ EL' LRNB ND2 _ _ ZT4 _ M2 M3).
      - change (d_h d4) with HS4. unfold HS4, HE4. rewrite DH', EN. reflexivity.
      - change (d_t d4) with (d_t d'). exact ET'.
      - change (d_arena d4) with (d_arena d'). exact EA'.
      - change (d_blocks d4) with (d_blocks d'). exact EB'.
      - change (d_blocks d4) with (d_blocks d'). exact NDB'.
      - change (d_blocks d4) with (d_blocks d'). change (d_h d4) with HS4.
        unfold HS4, HE4. rewrite DH'. unfold ZliftSRefileP.gz_refile_h in PERM'. rewrite EN in PERM'. exact PERM'.
      - split; [exact REP'|]. split.
        + intros _. exact (rhinvC_of_rdW41 _ _ _ _ RH' RDW' CP0' SZR EAR).
        + intros MW'. exfalso. change (gz_mode g' = GZ_WRITE) in MW'. rewrite (proj1 RH') in MW'.
          unfold GZ_READ, GZ_WRITE in MW'. discriminate MW'. }
     
    pose proof NL' as (V' & REL' & WF' & _ & _ & HP' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI' & ST' & _).
    pose proof WF' as WF'0. destruct WF'0 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL' WH' _ _ _ _].
    assert (HSR' : hs_rel hp (d_h d') (mv_h c2)).
    { pose proof REL' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                          & _ & _ & H & _). exact H. }
    assert (HSR4 : hs_rel hp HS4 (mv_h c2)).
    { unfold HS4. rewrite set_nthN_set_nth. apply (hs_rel_set_nth37 hp _ _ _ HE4 h_empty HSR').
      intros [[k p] n] HRS. rewrite <- nthN_nth, EN' in HRS. unfold HE4. cbn in HRS |- *.
      destruct HRS as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ.
      split; [rewrite Hk; exact EK|]. split; [apply LR_HP_SOME; clear - PNZ Hp; lia|]. split; [exact Hp | exact Hn]. }
    assert (WF4 : vm_wf d4).
    { apply vm_wf_sd_h37; [exact WF' | unfold HS4; rewrite length_set_nthN; exact WHL' |].
      unfold HS4. rewrite set_nthN_set_nth.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.Forall_set_nth; [exact WH' |].
      assert (EIN' : In e (d_h d')) by (rewrite DH'; exact EIN).
      pose proof (proj1 (Forall_forall _ _) WH' e EIN') as (W1 & W2). cbv beta in W1, W2 |- *. unfold HE4.
      cbn [h_kind h_n]. rewrite <- EK. split; [exact W1 | exact W2]. }
     
    assert (GB4 : forall i g0, (i < 16)%N -> h_p (nthN i (d_h (sd_h d' HS4)) h_empty) = Some (ZO_gz g0) ->
                    GzBoundS.gz_runU (d_steps (sd_h d' HS4)) g0)
      by exact (runU_refile41 d2 d' slot HE4 g' DH' (f_equal d_steps ZX) SL WHL' GB2 eq_refl GB1).
    pose proof (minvnl_hstore37 hp F d' HS4 s' m' m' c2 LA2 LBL' _ [] AOK NL' (munch_refl [] m') (wmono_refl psegsS m')
                  MEMI' (Forall_nil _) (vm_rel_sd_h37 _ _ _ _ _ _ REL' HSR4) WF4 GB4) as NL4.
    assert (MC4 : MemInvSc librep hp F d4 s' m' c2) by (apply MemInvSc_NL; exists LA2, LBL'; split; [exact NL4 | exact LR4]).
     
    apply PA_fr_lib.implMD_modify_bind. cbv beta.
    change (sd_h d' (set_nthN slot (d_h d') HE4)) with d4.
     
    assert (LOC' : rw_cells psegsS m' (ac_sp F - S_DS_FRAME) [CB 232 loc]).
    { eapply DrvAgree.rw_cells_magree; [exact MAG | exact LOC2 |]. intros a Ha. unfold GzArmCallP.gzarm_sp. clear - Ha. lia. }
    assert (SVM : rw_cells psegsS m' (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply DrvAgree.rw_cells_magree; [exact MAG | exact SV2 |]. intros a Ha.
      unfold GzArmCallP.gzarm_sp, S_DS_SAVES_OFF in *. clear - Ha. lia. }
    assert (PRA3 : presS F (winArmS F) m m') by exact (PA_fr_lib.presS_trans F (winArmS F) m m2 m' PRA2 PRC).
    assert (MF2 : mf 0 d d2) by (rewrite ED2; apply mf_sd_pc37; exact PCB).
    pose proof (mf_trans 0 9 _ _ _ MF2 (mf_zexit41 d2 d' HS4 9 ZX ALB (proj1 AR2) ltac:(clear; lia))
                  ltac:(clear; lia) ltac:(clear; lia)) as MF4.
    assert (OB4 : d_out_bytes d4 + 239 < 2^63).
    { change (d_out_bytes d4) with (d_out_bytes d'). rewrite OB', ED2. clear - RM3. destruct d. cbn in *. lia. }
     
    apply PA_fr_lib.implM_prefix'.
    destruct VRA as [[-> ->]|[-> ->]].
    - replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xfd4)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xfd4)))
        by (apply bv_eq; vm_compute; reflexivity).
      eapply seg41_r1. apply evt_done.
      eapply (tail41 F d m sv loc fc' F' s' d4 m' c2 pv g' c0 1%N 9);
        [exact AOK | exact FRM' | exact LSV | exact MC4 | exact MI' | eexists; exact REP' | exact POS | exact PVA
        | exact LOC' | exact SVM | exact PRA3 | exact MF4 | lia | exact PC4 | exact OB4 | clear - CR; lia | right; reflexivity].
    - replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2ce4)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2ce4)))
        by (apply bv_eq; vm_compute; reflexivity).
      eapply seg41_r0. eapply seg41_s3z. apply evt_done.
      eapply (tail41 F d m sv loc fc' F' s' d4 m' c2 pv g' c0 0%N 9);
        [exact AOK | exact FRM' | exact LSV | exact MC4 | exact MI' | eexists; exact REP' | exact POS | exact PVA
        | exact LOC' | exact SVM | exact PRA3 | exact MF4 | lia | exact PC4 | exact OB4 | clear - CR; lia | left; reflexivity].
  Qed.

  Lemma arm41_x : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 41%N.
  Proof using GZCP0 GZEA GZG GZGETC_LE GZGNR GZOK GZRH GZUI GZWB GZWQ HG0 LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME
              LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV NOTE RUNK TW Z41S GZSZ0.
    unfold arm_stmtSx.
    intros F d s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
      AOK MI DI AR NB LSV SVC LOC Egp Etp FC FS GZROOM XK.
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e].
    unfold z_stepS. cbn [N.eqb N.leb Pos.eqb Pos.leb Pos.compare].
    replace ((28 <=? 41)%N) with true by reflexivity.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge SysState.FILE_MAX (SysState.sysm_file_size (zt_sys (d_t d)))) (proj1 (FS ltac:(lia)))).
    rewrite Z41S. unfold GzRdArmsS.op_gz_getc.
    destruct MI as [c MC].
     
    rewrite S_ARM_ENTRY_41. unfold wz.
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
      eapply implMD_bind with (Q1 := fun r s' ms' => r = ((Z.to_N b0 mod 2)%N, d2) /\ s' = s /\ ms' = MS0);
      [ eapply implMD_bind with (Q1 := fun r s' ms' => r = (b0, d2) /\ s' = s /\ ms' = MS0);
        [ unfold dsl_u8; apply implMD_pure; apply evt_done; split; [| split; reflexivity];
          unfold b0, d2; destruct (d_fe d1 <=? d_pc d1); reflexivity
        | intros a d' s' ms' (EA & -> & ->); injection EA as -> ->;
          apply implMD_ret; apply evt_done; split; [reflexivity | split; reflexivity] ]
      | ] end.
    intros vn d2' s2' ms2 (ES & -> & ->). injection ES as -> ->.
    cbv zeta.
     
    pose proof MC1 as (LA & LBL & V1 & REL1 & WF1 & CH1 & SCR1 & HP1 & CB1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB1 & IB2 & IB3
                       & ERR1 & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1 & AUX1).
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof REL1 as (E1 & E2 & E3 & E4 & E5 & _).
    set (c1 := set_pc c (hget0_siteS.hget0_pcS d)) in *.
    set (P := to_bytes (d_prog d1)).
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    destruct (PA_lib.u8_pre_ofA hp F d1 s m1 c1 LA LBL AOK V1 REL1 WF1 CH1 HP1 IB1 IB2 IB3) as (WFC1 & PRE & _ & _).
    assert (PB : u8ro psegsS m1 (mv_prog c1) P) by (unfold u8ro; rewrite E1; exact PAY1).
     
    replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xf90)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xf90)))
      by (apply bv_eq; vm_compute; reflexivity).
    unfold wz.
    apply PA_fr_lib.implM_prefix'.
    eapply (seg41_c _ (ac_sp F + S_V_OFF) (hget0_siteS.hget0_a0S c w) c1 P m1); [exact V1 | exact PB | exact MEMI1 | exact PRE
                                                                                | exact A0R |].
    intros m2 z10 z11 z12 V2 MI2 MU2 WM2.
    assert (D1E : d_pc d1 = hget0_siteS.hget0_pcS d /\ d_fe d1 = d_fe d) by (rewrite ED; destruct d; split; reflexivity).
    assert (D2E : d2 = sd_pc d1 (u8_pc c1)) by (unfold d2; exact (choice_state41 d1 c1 E3 E5)).
    pose proof (choice_pc41 d1 c1 E3 E5 WF1) as UPC.
    assert (U8V : u8_val c1 P = b0) by (unfold P, b0; exact (choice_val41 d1 c1 E3 E5 WF1)).
    clearbody d2. subst d2.
    set (c2 := set_pc c1 (u8_pc c1)).
    set (d2 := sd_pc d1 (u8_pc c1)) in *.
    assert (MC2 : MemInvSc librep hp F d2 s m2 c2).
    { refine (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d1 d2 s m1 m2
                [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] c1 c2
                AOK MC1 MU2 WM2 _ MI2 _ V2 (vm_rel_sd_pc41 _ _ _ _ _ _ REL1) _ eq_refl eq_refl _ _ _ _ _ _ _ _ _);
        try (unfold d2; destruct d1; reflexivity); try (unfold d2; destruct d1; apply Z.le_refl).
      - unfold PA_fr_lib.wbelow. apply Forall_cons; [| apply Forall_nil].
        cbn. unfold ARM_STACK_S, S_DS_FRAME, S_V_OFF in *. lia.
      - eapply (stk_transport_disjoint psegsS); [exact ST1 | exact MU2 | exact WM2 |].
        eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
          [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia | unfold S_V_OFF; lia].
      - unfold d2. apply vm_wf_sd_pc41; [exact WF1 | lia]. }
     
    assert (MU12 : munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] m1 m2) by exact MU2.
    assert (TR : forall A cs, rw_cells psegsS m A cs -> A + Z.of_nat (cells_size cs) <= ac_sp F -> rw_cells psegsS m2 A cs).
    { intros A cs H HA.
      eapply (rw_cells_transport psegsS); [| exact MU2 | exact WM2 |].
      - eapply (rw_cells_transport psegsS); [exact H | exact MU1 | exact WM1 |].
        eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
          [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia | unfold S_V_OFF; lia].
      - eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
          [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia | unfold S_V_OFF; lia]. }
    assert (SV2 : rw_cells psegsS m2 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv))
      by (apply TR; [exact SVC | rewrite cells_size_map_C8_41, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF; lia]).
    assert (LOC2 : rw_cells psegsS m2 (ac_sp F - S_DS_FRAME) [CB 232 loc])
      by (apply TR; [exact LOC | cbn; unfold S_DS_FRAME; lia]).
    assert (PRA2 : presS F (winArmS F) m m2).
    { apply (PA_fr_lib.presS_trans F (winArmS F) m m1 m2).
      - eapply presS_mono41; [exact PR1 | intros a Ha; left; exact Ha].
      - eapply presS_mono41; [| intros a Ha; left; exact Ha].
        eapply (presS_V_of_munch41 F s (LA ++ LBL) _ m1 m2); [exact HP1 | | exact MU2 | exact WM2 |].
        + unfold ARM_STACK_S, S_DS_FRAME in *. lia.
        + apply Forall_cons; [| apply Forall_nil].
          cbn. intros x41 Hx41. unfold winVS, S_V_OFF in *. lia. }
    assert (PCB : d_pc d <= u8_pc c1 <= d_fe d).
    { destruct D1E as [DP DF].
      assert (d_pc d <= hget0_siteS.hget0_pcS d) by (unfold hget0_siteS.hget0_pcS; destruct (d_pc d <? d_fe d); lia).
      lia. }
    assert (ED2 : d2 = sd_pc d (u8_pc c1)) by (unfold d2; rewrite ED, !sd_pc_sd_pc41; reflexivity).
    assert (MF2 : mf 0 d d2) by (rewrite ED2; apply mf_sd_pc37; exact PCB).
     
    assert (OUTV : forall a, ExitKitP.exit_kit_cellsP a -> outside [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] a).
    { intros a Ha. pose proof (ExitKitP.exit_kit_cells_imgP a Ha) as (I1 & _).
      pose proof (@ATOP_range rc) as ARG. unfold ATOP_MIN, ATOP_MAX in ARG.
      cbn. split; [| exact I]. unfold S_V_OFF.
      clear - I1 ARG ALO ARS. unfold ARM_STACK_S, S_DS_FRAME in ARS. lia. }
    pose proof (ExitKitP.exit_kitP_munch _ m1 m2 MU2 WM2 OUTV (ExitKitP.exit_kitP_munch _ m m1 MU1 WM1 OUTV XK)) as XK2.
    pose proof AR as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    subst gp tp.
    split; [| split].
    -  
      intros A0Z.
      destruct w as [[slot e]|].
      { exfalso. destruct FOUND as (_ & _ & _ & _ & _ & POS). lia. }
      apply evt_done. cbn iota. apply implMD_ret. apply evt_done.
      unfold arm_postS. do 27 eexists. exists FR, fc, m2, loc.
      split; [reflexivity|]. split; [exact FC|]. split; [unfold DSL_SKIP; lia|].
      split; [exists c2; exact MC2|]. split; [exact SV2|]. split; [exact LOC2|]. split; [exact PRA2|].
      eapply mf_arm_frame; [exact MF2 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
    -  
      intros A0NZ VB1.
      destruct w as [[slot e]|]; [| exfalso; apply A0NZ; reflexivity].
      destruct FOUND as (SL & EE & EK & EP & HPP & POS).
      destruct (proj1 (MemInvSc_NL librep hp F _ s m2 c2) MC2) as (LA2 & LBL2 & NL2 & LR2).
      assert (DH2 : d_h d2 = d_h d) by (rewrite ED2; destruct d; reflexivity).
      assert (EN : nthN slot (d_h d2) h_empty = e) by (rewrite DH2; symmetry; exact EE).
      pose proof NL2 as (V2' & REL2 & WF2 & _).
      pose proof WF2 as WF20. destruct WF20 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL2 WH2 _ _ _ _].
      assert (EIN : In e (d_h d2)) by (rewrite <- EN, nthN_nth; apply nth_In; rewrite WHL2; lia).
      destruct (LR_KINDS m2 _ (pws c2) LA2 LBL2 LR2) as (KE & KG & _).
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ EK) as (g & HPG).
      unfold GzRdArmsS.gz_of. cbv iota. rewrite HPG. cbv iota zeta.
      pose proof (u8_val_range c1 P) as UV1. rewrite U8V in UV1.
      assert (B1M : b0 mod 2 = 1) by (rewrite <- U8V; exact VB1).
      assert (VN1 : (Z.to_N b0 mod 2 =? 0)%N = false).
      { apply N.eqb_neq. intros HE. apply (f_equal Z.of_N) in HE. rewrite N2Z.inj_mod, Z2N.id in HE by lia.
        cbn in HE. lia. }
      rewrite VN1. cbv beta iota.
      assert (VZ1 : (Z.to_N b0 mod 2)%N = 1%N) by (apply N2Z.inj; rewrite N2Z.inj_mod, Z2N.id by lia; exact B1M).
      rewrite VZ1.
      eapply seg41_call1. apply evt_done.
      eapply (call41 F d m sv loc fc FR s d2 m2 c2 slot e g 1%N (addr! (AddrPS.f_dsl_step + 0xfd4)));
        [exact AOK | exact FC | exact LSV | exact DI | exact AR | exact (FS ltac:(lia)) | exact GZROOM
        | exists (u8_pc c1); split; [exact ED2 | exact PCB] | exact MC2 | exact XK2 | exact LOC2 | exact SV2 | exact PRA2
        | exact SL | exact EN | exact EK | exact HPG | exact POS | left; split; reflexivity].
    -  
      intros A0NZ VB0.
      destruct w as [[slot e]|]; [| exfalso; apply A0NZ; reflexivity].
      destruct FOUND as (SL & EE & EK & EP & HPP & POS).
      destruct (proj1 (MemInvSc_NL librep hp F _ s m2 c2) MC2) as (LA2 & LBL2 & NL2 & LR2).
      pose proof NL2 as (V2' & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & AEF2 & SO2 & PAY2 & CFG2 & IB21 & IB22 & IB23 & ERR2
                         & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GB2).
       
      lazymatch type of GB2 with
      | _ /\ _ => let G := fresh "GBr" in destruct GB2 as [G _]; rename G into GB2
      | _ => idtac
      end.
      pose proof WF2 as WF20. destruct WF20 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL2 WH2 _ _ _ _].
      assert (DH2 : d_h d2 = d_h d) by (rewrite ED2; destruct d; reflexivity).
      assert (SS2 : d_steps d2 = d_steps d) by (rewrite ED2; destruct d; reflexivity).
      assert (EN : nthN slot (d_h d2) h_empty = e) by (rewrite DH2; symmetry; exact EE).
      assert (EIN : In e (d_h d2)) by (rewrite <- EN, nthN_nth; apply nth_In; rewrite WHL2; lia).
      destruct (LR_KINDS m2 _ (pws c2) LA2 LBL2 LR2) as (KE & KG & _).
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ EK) as (g & HPG).
      assert (HPG2 : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_gz g)) by (rewrite EN; exact HPG).
      pose proof (KG slot g SL HPG2) as GHI.
      set (pv := nthN slot (pws c2) 0) in *.
      change (hget0_siteS.hget0_a0S c (Some (slot, e))) with pv in *.
      pose proof GHI as (GR & GRD & GWR).
      pose proof (gzrep_cells37 GzRepsC.gz_defrepC GzRepsC.gz_infrepC m2 _ pv g GR)
        as (CM & CS & CW & CE & (ma & CMSG) & BIS & P0 & P248 & GRG & GMODE).
       
      unfold GzRdArmsS.gz_of. cbv iota. rewrite HPG. cbv iota zeta.
      pose proof (u8_val_range c1 P) as UV1. rewrite U8V in UV1.
      assert (B0M : b0 mod 2 = 0) by (rewrite <- U8V; exact VB0).
      assert (VN0 : (Z.to_N b0 mod 2 =? 0)%N = true).
      { apply N.eqb_eq. apply N2Z.inj. rewrite N2Z.inj_mod, Z2N.id by lia. exact B0M. }
      rewrite VN0. unfold GzRdOpsM.gzgetc_macro_m. cbv beta iota.
      destruct (Z.eqb_spec (gz_have g) 0) as [H0|H0].
      {  
        cbn [negb].
        assert (VZ0 : (Z.to_N b0 mod 2)%N = 0%N) by (apply N.eqb_eq; exact VN0).
        rewrite VZ0.
        pose proof (have_cell41 _ _ _ _ _ _ GR) as HC0. rewrite H0 in HC0.
        eapply (seg41_mac0 _ pv m2); [exact HC0 |]. intros zh0.
        eapply seg41_call0. apply evt_done.
        eapply (call41 F d m sv loc fc FR s d2 m2 c2 slot e g 0%N (addr! (AddrPS.f_dsl_step + 0x2ce4)));
          [exact AOK | exact FC | exact LSV | exact DI | exact AR | exact (FS ltac:(lia)) | exact GZROOM
          | exists (u8_pc c1); split; [exact ED2 | exact PCB] | exact MC2 | exact XK2 | exact LOC2 | exact SV2 | exact PRA2
          | exact SL | exact EN | exact EK | exact HPG | exact POS | right; split; reflexivity]. }
       
      assert (MR : gz_mode g = GZ_READ) by (destruct GMODE as [MR|MW]; [exact MR | exfalso; exact (H0 (proj1 (GWR MW)))]).
      pose proof (GZRH m2 _ pv g GHI MR) as RH.
      pose proof (GZWQ m2 _ pv g GHI MR) as RWQ.
       
      assert (RDW1 : GzReadRun.gz_rdW (GzRdOpsM.gz_take1 g))
        by exact (GzRdWBridge.gz_rdW_of_oi g RWQ (GZUI m2 _ pv g GHI MR) (GZWB m2 _ pv g GHI MR)).
      assert (CP01 : gz_how (GzRdOpsM.gz_take1 g) = COPY -> gz_avail_in (GzRdOpsM.gz_take1 g) = 0)
        by exact (GZCP0 m2 _ pv g GHI MR).
       
      assert (SZ01 : gz_size (GzRdOpsM.gz_take1 g) = 0 ->
                     gz_how (GzRdOpsM.gz_take1 g) = LOOK /\ gz_again (GzRdOpsM.gz_take1 g) = 0)
        by exact (GZSZ0 m2 _ pv g GHI MR).
      assert (EA01 : GzEAKeepLoad.gz_ea (GzRdOpsM.gz_take1 g)) by exact (GZEA m2 _ pv g GHI MR).
      assert (HRB : forall b k, In b (gz_blks g) -> LibBlkMap.bmap (d_blocks d2) LBL2 b = Some k ->
                    0 <= blk_addr k /\ blk_addr k + blk_size k <= 2^64).
      { intros b k _ Hk. pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KL.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror KL))))) as (R1 & _ & R3 & R4 & _).
        pose proof (@ATOP_hi rc) as AHk. clear - R1 R3 R4 AHk. lia. }
      assert (HPOS : 0 < gz_have g) by (destruct RH as (_ & _ & _ & RH4 & _); lia).
      destruct (mac41_rep _ _ m2 _ pv g GzReadFrameP.gz_defrepC_heap_frame GzReadFrameP.gz_infrepC_heap_frame
                  GR RH HPOS HRB) as (HV31 & MH & MP & nxv & MN & MB & MDJ & MREP).
      pose proof (out_byte41 g (gz_next g) (ranges_bytes41 g GRG)) as CR.
      cbn [negb].
       
      eapply (seg41_mac _ pv (gz_have g) nxv (gz_pos g) (Z_to_bv 8 (GzRdOpsM.gz_out_at g (gz_next g))) m2);
        [exact MH | exact MN | exact MP | exact MB | exact MDJ | lia | exact MI2 | intros E; exfalso; lia |].
      intros _ m3 w10 w11 w12 w13 H1 H2 H3 MU3 WM3 MI3.
      rewrite (u8_small41 _ CR).
      eapply seg41_s3z.
      apply evt_done.
       
      set (c0 := GzRdOpsM.gz_out_at g (gz_next g)) in *.
      set (g' := GzRdOpsM.gz_take1 g) in *.
      match goal with |- implM _ _ _ _ ?MS0 =>
        eapply implMD_bind with (Q1 := fun r s' ms' => r = ((c0, g'), d2) /\ s' = s /\ ms' = MS0);
        [ apply (GzRdOpsNrP.nr_implM _ _ (c0, g')); [reflexivity | apply evt_done; split; [reflexivity | split; reflexivity]]
        | ] end.
      intros r0 d3 s3' ms3 (ER & -> & ->). injection ER as -> ->. cbv beta iota zeta.
       
      set (HE4 := {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |} : handle DslZlibS.zobj).
      set (HS4 := set_nthN slot (d_h d2) HE4).
      set (d4 := sd_h d2 HS4).
      apply PA_fr_lib.implMD_modify_bind. cbv beta.
      change (sd_h d2 (set_nthN slot (d_h d2) HE4)) with d4.
       
      pose proof BIS as (k0 & Hk0 & HA0 & Hn0).
      assert (K0L : In k0 LBL2) by exact (LibBlkMap.bmap_In _ _ _ _ Hk0).
      pose proof (LR_BLKS m2 _ (pws c2) LA2 LBL2 LR2) as (PB2 & LBR2).
      assert (DI2 : dinv d2) by (rewrite ED2; apply dinv_sd_pc41; [exact DI | rewrite <- ED2; exact WF2]).
      pose proof (di_ids _ DI2) as [LT2 ND2].
      assert (APA : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d2) LBL2) pv g a ->
                    ~ in_block (LibBlkMap.lrems (gz_blks g) (d_blocks d2) LBL2) a /\ ~ in_block (lib_arena LA2) a
                    /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88))
        by exact (refile41_apart s (ac_lb F) LA2 LBL2 m2 (d_blocks d2) pv g HP2 LBR2 ND2 BIS).
      assert (M2 : forall a, in_block (LibBlkMap.lrems (gz_blks g) (d_blocks d2) LBL2) a \/ in_block (lib_arena LA2) a
                      \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m3 (wa a) = m2 (wa a)).
      { intros a HA. pose proof (refile41_range s (ac_lb F) LA2 LBL2 m2 (d_blocks d2) g a HP2 LBR2 HA) as RA.
        assert (NX : ~ (pv <= a < pv + 248)).
        { intros R. destruct (APA a (or_introl R)) as (N1 & N2 & N3).
          destruct HA as [HA|[HA|HA]]; [exact (N1 HA) | exact (N2 HA) | exact (N3 HA)]. }
        apply MU3. rewrite wa_unsigned by lia. cbn [outside]. split; [lia | split; [lia | exact I]]. }
      assert (GR4 : GzStateP.gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m3 (LibBlkMap.bmap (d_blocks d2) LBL2) pv g')
        by exact (MREP m3 MU3 WM3 H1 H2 H3).
      assert (GHI4 : GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC
                       m3 (LibBlkMap.bmap (d_blocks d4) LBL2) pv g').
      { split; [exact GR4|]. split.
        - intros _. exact (rhinvC_of_rdW41 _ _ _ _ (rhinv_take1_41 g RH HPOS) RDW1 CP01 SZ01 EA01).
        - intros MW. exfalso. change (gz_mode g = GZ_WRITE) in MW. rewrite MR in MW. unfold GZ_READ, GZ_WRITE in MW.
          discriminate MW. }
      assert (PERM4 : Permutation (map fst (d_blocks d4))
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d4))).
      { change (d_blocks d4) with (d_blocks d2). change (d_h d4) with HS4.
        unfold HS4, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks.
        rewrite set_nthN_set_nth. rewrite (flat_map_set_nth41 _ (d_h d2) (N.to_nat slot) HE4 h_empty).
        - exact PB2.
        - rewrite WHL2. lia.
        - rewrite <- nthN_nth, EN. unfold HE4. cbn [h_p]. rewrite HPG. reflexivity. }
      assert (ZT4 : ZtInvU.ztinv d4).
      { refine (ztinv_refile37 _ d4 slot HE4 (LR_ZTINV _ _ _ _ _ LR2) _ _ _ _ _).
        - reflexivity.
        - reflexivity.
        - intros z ds H. unfold HE4 in H. discriminate H.
        - intros z st0 H. unfold HE4 in H. discriminate H.
        - intros g0 Hp. unfold HE4 in Hp. cbn [h_p] in Hp. injection Hp as Eg0. subst g0.
          unfold HE4. cbn [h_n].
          pose proof (LR_ZTINV _ _ _ _ _ LR2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZSM & _).
          destruct (ZSM e g EIN HPG) as [[MM NN]|[MM NN]]; [left | right]; (split; [exact MM | exact NN]). }
      assert (LR4 : librep m3 d4 (pws c2) LA2 LBL2).
      { refine (LR_REFILE_GZ m2 m3 d2 d4 (pws c2) LA2 LBL2 LBL2 slot g g' (DslZlibS.zt_sys (d_t d2))
                  (DslZlibS.zt_errno (d_t d2)) [] [] [] LR2 SL HPG2 _ _ _ (incl_nil_l _) _ _ _ ND2 ND2 PERM4 ZT4 GHI4 M2 _).
        - change (d_h d4) with HS4. unfold HS4, HE4. rewrite EN. reflexivity.
        - change (d_t d4) with (d_t d2). symmetry. apply zt_eta37.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - first [exact I | reflexivity | constructor].
        - intros a Ha. exact (APA a Ha). }
       
      pose proof NL2 as (_ & REL2' & _).
      assert (HSR2 : hs_rel hp (d_h d2) (mv_h c2)).
      { pose proof REL2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                            & _ & _ & H & _). exact H. }
      assert (HSR4 : hs_rel hp HS4 (mv_h c2)).
      { unfold HS4. rewrite set_nthN_set_nth. apply (hs_rel_set_nth37 hp _ _ _ HE4 h_empty HSR2).
        intros [[k p] n] HR. rewrite <- nthN_nth, EN in HR. unfold HE4. cbn in HR |- *.
        destruct HR as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ.
        split; [rewrite Hk; exact EK|]. split; [apply LR_HP_SOME; clear - PNZ Hp; lia|]. split; [exact Hp | exact Hn]. }
      assert (WF4 : vm_wf d4).
      { apply vm_wf_sd_h37; [exact WF2 | unfold HS4; rewrite length_set_nthN; exact WHL2 |].
        unfold HS4. rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.Forall_set_nth;
          [exact WH2 |].
        pose proof (proj1 (Forall_forall _ _) WH2 e EIN) as (W1 & W2). cbv beta in W1, W2 |- *. unfold HE4.
        cbn [h_kind h_n]. rewrite <- EK. split; [exact W1 | exact W2]. }
      assert (FW : Forall (fun iv : Z * Z => exists k, In k LBL2 /\ blk_addr k <= fst iv /\ snd iv <= blk_addr k + blk_size k)
                     [(pv, pv + 4); (pv + 8, pv + 24)]).
      { apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; cbv beta; exists k0;
          (split; [exact K0L|]); cbn [fst snd]; clear - HA0 Hn0; lia. }
      

      assert (STP2 : 0 <= d_steps d2 <= GzBoundS.GZ_STEPS_MAX).
      { rewrite SS2. pose proof (di_wf _ DI) as WFd. pose proof (vw_steps _ WFd) as STV1. pose proof (vw_budget _ WFd) as STV2.
        pose proof (vw_step_max _ WFd) as STV3. destruct GZROOM as (STV0 & _).
        unfold GzBoundS.GZ_STEPS_MAX. clear - STV0 STV1 STV2 STV3. lia. }
      assert (HU32 : 0 < gz_have g < 2 ^ 32).
      { pose proof GRG as (GU & _). unfold GzStateS.gz_u32 in GU. clear - GU HPOS. lia. }
      pose proof (runU_take1_41 (d_steps d2) g STP2 (GB2 slot g SL HPG2) HU32) as GB1.
      assert (GB4 : forall i g0, (i < 16)%N -> h_p (nthN i (d_h (sd_h d2 HS4)) h_empty) = Some (ZO_gz g0) ->
                      GzBoundS.gz_runU (d_steps (sd_h d2 HS4)) g0)
        by exact (runU_refile41 d2 d2 slot HE4 g' eq_refl eq_refl SL WHL2 GB2 eq_refl GB1).
      pose proof (minvnl_hstore37 hp F d2 HS4 s m2 m3 c2 LA2 LBL2 _ _ AOK NL2 MU3 WM3 MI3 FW
                    (vm_rel_sd_h37 _ _ _ _ _ _ REL2 HSR4) WF4 GB4) as NL4.
      assert (MC4 : MemInvSc librep hp F d4 s m3 c2) by (apply MemInvSc_NL; exists LA2, LBL2; split; [exact NL4 | exact LR4]).
       
      pose proof NL4 as (V4 & REL4 & _ & _ & _ & HP4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST4 & _).
      assert (K0F : In k0 (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; right; exact K0L).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 K0F) as (KR1 & _ & KR3 & KR4 & KR5).
      assert (PVA : pv + 248 <= ATOP) by (clear - KR4 HA0 Hn0; lia).
      assert (SPA : ATOP <= ac_sp F - S_DS_FRAME) by (clear - ALO ARS; unfold ARM_STACK_S in ARS; lia).
      assert (SPH : ac_sp F + S_TR_FRAME <= 2^47) by (clear - ATR AB47; lia).
      assert (TR23 : forall A cs, rw_cells psegsS m2 A cs -> pv + 24 <= A -> rw_cells psegsS m3 A cs).
      { intros A cs H HA. eapply rw_cells_transport; [exact H | exact MU3 | exact WM3 |].
        cbn [disjoint_from]. split; [right; lia | split; [right; lia | exact I]]. }
      assert (LOC3 : rw_cells psegsS m3 (ac_sp F - S_DS_FRAME) [CB 232 loc])
        by (apply TR23; [exact LOC2 | clear - PVA SPA; lia]).
      assert (SV3 : rw_cells psegsS m3 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv))
        by (apply TR23; [exact SV2 | clear - PVA SPA; unfold S_DS_SAVES_OFF; lia]).
       
      assert (PRA3 : presS F (winArmS F) m m3).
      { apply (PA_fr_lib.presS_trans F (winArmS F) m m2 m3); [exact PRA2|].
        exact (presS_heap37 F (winArmS F) s LA2 LBL2 m2 m3 _ HP2 AOK MU3 WM3 FW). }
      assert (MF4 : mf 0 d d4) by (unfold d4; rewrite ED2; apply mf_sd_pc_h37; exact PCB).
      assert (PC4 : d_pc d4 <= d_fe d4) by (unfold d4; rewrite ED2; clear - PCB; destruct d; cbn in *; lia).
      assert (OB : d_out_bytes d4 + 239 < 2^63) by (unfold d4; rewrite ED2; clear - RM3; destruct d; cbn in *; lia).
      assert (VZ : (Z.to_N b0 mod 2)%N = 0%N) by (apply N.eqb_eq; exact VN0).
      rewrite VZ.
      eapply (tail41 F d m sv loc fc FR s d4 m3 c2 pv g' c0 0%N 0);
        [exact AOK | exact FC | exact LSV | exact MC4 | exact MI3 | eexists; exact GR4 | exact POS | exact PVA
        | exact LOC3 | exact SV3 | exact PRA3 | exact MF4 | lia | exact PC4 | exact OB | clear - CR; lia | left; reflexivity].
  Qed.

  Theorem S_A41_proof : S_A41.S_A41_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK41S BKK41S GZCP0 GZEA GZG GZGETC_LE GZGNR GZOK GZRH GZUI GZWB GZWQ HG0 LR_BLKS LR_FRAME LR_HP_NZ
              LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV NOTE RUNK TW Z41S GZSZ0.
    exact (arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 41%N arm41_x
             BK41S BKK41S).
  Qed.
End ArmS41.

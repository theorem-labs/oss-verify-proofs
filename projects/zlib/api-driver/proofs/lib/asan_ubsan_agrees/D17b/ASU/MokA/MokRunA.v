(*                      (MokTopA driver walk, part 1, DEV                  ): the VM's own frames and the frame loop
   of target_runD at zlib_targetD over amallocD RESV / afreeD, on        's kit (MokPrimA: DB with a frame fact F, VMP
   over every vmeq-stable F) and MokLogicA r6 (ARM_T carries CAPS Xdrv and the tick headroom; TICK_T per arm).
   - VMP for the VM's private steps: frame_hdrD, the op-255 checker dsl_vopD (vop_checkD, dsl_snapD), accountD and the
     counter / cursor updates; the serializer z_serD is VMP, its refusal (patch 13x) never returns;
   - frame_iter_T: one frame from DB (c + 8) to DB c at the frame FCt (CAPS Xdrv and 0 <= d_alloc_n <= t), a step
     through        's D17b.ASU.MokA.MokTickA.step_TT (ARM_T 8 and TICK_T; arm 27 is op_mutateD by ZArmsGen.op_mutate_hand): t to
     t + 64;
   - run_frames_T: fuel frames from DB (c + 8 * fuel) at t to DB c at t + 64 * fuel.
   Section hypotheses: the kit's IO_RULE / OWNA_so, CAPS_vm (vmeq-stable CAPS: flaws' fl_vm), ARMS, TICKS.
   r2 (r1 on the kit r2 / MokLogicA r4; r2 adds the tick bound). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState DeflateApi2.
Import -(notations) ZIface DeflateState Deflate InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA MokPrimA MokTickA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState DslMonad DslPrimD DslRunD ZHooksD ZArmsD ZArmsGen DslZlibD.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section RunA.
  Variable NMAX : nat.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
  Variable CAPS : list (aptr * Z) -> dstate aptr zt zobj -> Prop.
  Variables (zser_def : zt -> Z -> zstrm -> deflate_state -> list Z) (zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z).

  #[local] Notation DS := (dstate aptr zt zobj).
  #[local] Notation MD := (DslMonad.MD PStateA aptr zt zobj).
  #[local] Notation dspecT := (D17b.ASU.MokA.MokLogicA.dspecT NMAX).
  #[local] Notation DB := (D17b.ASU.MokA.MokPrimA.DB NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Notation VMP := (D17b.ASU.MokA.MokPrimA.VMP NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Notation IKP := (D17b.ASU.MokA.MokPrimA.IKP NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Notation DMAL := (amallocD RESV).
  #[local] Notation ZSTEP := (z_stepD_all DMAL afreeD psa_so set_so_psa).
  #[local] Notation TGT := (zlib_targetD DMAL psa_so set_so_psa ZSTEP (zkillD_def DMAL afreeD) (zkillD_inf DMAL afreeD)
                               zser_def zser_inf).

  Hypothesis IOR : D17b.ASU.MokA.MokLogicA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis OWNA_so : forall X s v mo, OWNA X s mo -> OWNA X (set_so_psa v s) mo.
  Hypothesis CAPS_vm : forall Xdrv, D17b.ASU.MokA.MokPrimA.vstable (CAPS Xdrv).
  (** every arm (        0 / 1 / 2 / 25 / 26 / 27,         3-8,           9-13,         14-19,            20-24) *)
  Hypothesis ARMS : forall k, (k < 28)%N -> D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP k.
  (** r2: every arm's tick frame (MokLogicA r6's TICK_T;        's TK combinators) *)
  Hypothesis TICKS : forall k, (k < 28)%N -> D17b.ASU.MokA.MokLogicA.TICK_T ZSTEP k.

  Ltac vmeq_tac := unfold D17b.ASU.MokA.MokPrimA.vmeq; repeat split; reflexivity.

  Lemma VMP_ret0 {X} (a : X) : VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret a).
  Proof. apply D17b.ASU.MokA.MokPrimA.VMP_ret'. Qed.
  Lemma VMP_bind0 {X Y} (m : MD X) (f : X -> MD Y) : VMP m -> (forall x, VMP (f x)) -> VMP (bindD m f).
  Proof. apply D17b.ASU.MokA.MokPrimA.VMP_bind. Qed.
  Lemma VMP_mod0 (f : DS -> DS) : (forall d, D17b.ASU.MokA.MokPrimA.vmeq d (f d)) -> VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify f).
  Proof. intros Hv. apply D17b.ASU.MokA.MokPrimA.VMP_modify'. exact Hv. Qed.
  Lemma VMP_pure0 {X} (f : DS -> X * DS) : (forall d, D17b.ASU.MokA.MokPrimA.vmeq d (snd (f d))) -> VMP (pureD f).
  Proof. intros Hv. apply D17b.ASU.MokA.MokPrimA.VMP_pure. exact Hv. Qed.
  Lemma VMP_get0 : VMP getD.
  Proof. apply D17b.ASU.MokA.MokPrimA.VMP_get. Qed.
  Lemma VMP_vnote0 : forall L line, VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) psa_so set_so_psa L line).
  Proof. intros L line. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote. eapply D17b.ASU.MokA.MokPrimA.VMP_vnote; eassumption. Qed.
  Lemma VMP_u8_0 : VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8 (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj)).
  Proof. apply D17b.ASU.MokA.MokPrimA.VMP_u8. Qed.
  Lemma VMP_u32_0 : VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u32 (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj)).
  Proof. apply D17b.ASU.MokA.MokPrimA.VMP_u32. Qed.
  Lemma VMP_u64_0 : VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u64 (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj)).
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u64. apply VMP_bind0; [exact VMP_u32_0| intros lo; apply VMP_bind0; [exact VMP_u32_0| intros hi; apply VMP_ret0]]. Qed.
  Lemma VMP_tget0 : VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj)).
  Proof. apply D17b.ASU.MokA.MokPrimA.VMP_tget. Qed.

  (** refuseD: the exit never returns *)
  Lemma IKP_exit : forall code, IKP (Driver.exit_model (Driver.io_S psa_so set_so_psa) code).
  Proof.
    intros code. unfold Driver.exit_model. cbn [Driver.io_exit Driver.io_S].
    eapply D17b.ASU.MokA.MokPrimA.IKP_bind.
    - unfold stdout_exit_flush. eapply D17b.ASU.MokA.MokPrimA.IKP_bind; [eapply D17b.ASU.MokA.MokPrimA.IKP_rd_so; eassumption|].
      intros so. lazymatch goal with |- context [if ?b then _ else _] => destruct b end;
        [eapply D17b.ASU.MokA.MokPrimA.IKP_writefn; eassumption| apply D17b.ASU.MokA.MokPrimA.IKP_ret].
    - intros u. eapply D17b.ASU.MokA.MokPrimA.IKP_sys; first [eassumption| exact I| (intros ?; exact I)].   (*                 item 3: the exit node's guard is True *)
  Qed.
  Lemma refuse_T {Y} Xdrv kb c F (Q : Y -> DS -> D17b.ASU.MokA.MokLogicA.tassn) : D17b.ASU.MokA.MokPrimA.vstable F ->
    dspecT (DB Xdrv kb c F) (refuseD (ptr:=aptr) psa_so set_so_psa) Q.
  Proof.
    intros HF. unfold refuseD. eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (D17b.ASU.MokA.MokPrimA.VMP_liftP NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA); [apply IKP_exit| exact HF]|].
    intros [].
  Qed.
  Lemma VMP_refuse0 {Y} : VMP (refuseD (ptr:=aptr) (A:=Y) psa_so set_so_psa).
  Proof. intros Xdrv kb c F HF. apply refuse_T. exact HF. Qed.

  (** one step by the head symbol (no search: a wrong [apply] here unfolds the monad) *)
  Ltac vmp1 :=
    lazymatch goal with
    | |- VMP (bindD _ _) => apply VMP_bind0; [| intros ?]
    | |- VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret _) => apply VMP_ret0
    | |- VMP getD => apply VMP_get0
    | |- VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify _) => apply VMP_mod0; intros ?; vmeq_tac
    | |- VMP (if ?b then _ else _) => destruct b
    | |- VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote _ _ _ _) => apply VMP_vnote0
    | |- VMP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8 => apply VMP_u8_0
    | |- VMP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u32 => apply VMP_u32_0
    | |- VMP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u64 => apply VMP_u64_0
    | |- VMP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget => apply VMP_tget0
    | |- VMP (refuseD _ _) => apply VMP_refuse0
    end.
  Ltac vmpg := repeat vmp1.

  (** the VM's private steps *)
  Lemma VMP_frame_hdr : VMP (frame_hdrD (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj)).
  Proof. unfold frame_hdrD. apply VMP_pure0. intros d. cbv beta. destruct (hdrZ _ _) as [[? ?] ?]. cbn [snd]. vmeq_tac. Qed.

  Lemma VMP_serialize : forall kind p n, VMP (z_serD (ptr:=aptr) psa_so set_so_psa zser_def zser_inf kind p n).
  Proof. intros kind p n. unfold z_serD. destruct p as [o|]; [destruct o|]; cbv beta iota; vmpg. Qed.

  Lemma VMP_handle_at : forall slot, VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.handle_at (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) slot).
  Proof. intros slot. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.handle_at. apply VMP_pure0. intros d. cbn [snd]. vmeq_tac. Qed.

  Lemma VMP_fr_avail : VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.fr_avail (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj)).
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.fr_avail. apply VMP_pure0. intros d. cbn [snd]. vmeq_tac. Qed.

  Lemma VMP_mrep_aux : forall {A} k i (f : N -> MD A) acc, (forall i, VMP (f i)) -> VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep_aux k i f acc).
  Proof.
    intros A k; induction k as [|k IH]; intros i f acc Hf; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep_aux]; [apply VMP_ret0|].
    apply VMP_bind0; [apply Hf| intros y; apply IH; exact Hf].
  Qed.
  Lemma VMP_mrep : forall {A} n (f : N -> MD A), (forall i, VMP (f i)) -> VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep n f).
  Proof. intros A n f Hf. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep. apply VMP_mrep_aux. exact Hf. Qed.

  Ltac vmp2 :=
    lazymatch goal with
    | |- VMP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.fr_avail => apply VMP_fr_avail
    | |- VMP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.handle_at _) => apply VMP_handle_at
    | |- VMP (match ?e with Some _ => _ | None => _ end) => destruct e
    | |- VMP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_enter => unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_enter
    | |- VMP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_fail => unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_fail
    | |- _ => vmp1
    end.

  Lemma VMP_snap_slot : forall i, VMP (snap_slotD psa_so set_so_psa TGT i).
  Proof.
    intros i. unfold snap_slotD. repeat (first [vmp2 | (cbn [dtD_serialize zlib_targetD]; apply VMP_serialize)]).
  Qed.
  Lemma VMP_snap : VMP (dsl_snapD psa_so set_so_psa TGT).
  Proof.
    unfold dsl_snapD. apply VMP_bind0; [apply VMP_get0| intros d]. apply VMP_bind0; [apply VMP_vnote0| intros u].
    apply VMP_bind0; [apply VMP_mrep; exact VMP_snap_slot| intros l]. apply VMP_ret0.
  Qed.

  Lemma VMP_vop_check : forall sub, VMP (vop_checkD psa_so set_so_psa TGT sub).
  Proof.
    intros sub. unfold vop_checkD. cbv zeta. repeat (first [vmp2 | (cbn [dtD_serialize zlib_targetD]; apply VMP_serialize)]).
  Qed.

  Lemma VMP_vop : VMP (dsl_vopD psa_so set_so_psa TGT).
  Proof.
    unfold dsl_vopD. repeat (lazymatch goal with
      | |- VMP (dsl_snapD _ _ _) => apply VMP_snap
      | |- VMP (vop_checkD _ _ _ _) => apply VMP_vop_check
      | |- _ => first [vmp2| apply VMP_snap| apply VMP_vop_check]
      end).
  Qed.

  Lemma VMP_account : forall opn r, VMP (accountD (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) opn r).
  Proof.
    intros opn r. unfold accountD. apply VMP_mod0. intros d. cbv zeta.
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; vmeq_tac.
  Qed.

  (** r2: the frame carries the tick counter's bound t: CAPS Xdrv and 0 <= d_alloc_n <= t (VM-private steps keep the
      counter: vmeq) *)
  Definition FCt (Xdrv : list (aptr * Z)) (t : Z) (d : DS) : Prop := CAPS Xdrv d /\ 0 <= d_alloc_n d <= t.
  Lemma FCt_vm : forall Xdrv t, D17b.ASU.MokA.MokPrimA.vstable (FCt Xdrv t).
  Proof.
    intros Xdrv t d d' [HC Ht] Hv. split; [exact (CAPS_vm Xdrv _ _ HC Hv)|].
    destruct Hv as (_ & _ & _ & _ & Hn & _). rewrite Hn. exact Ht.
  Qed.
  Lemma FCt_le : forall Xdrv t t' d, t <= t' -> FCt Xdrv t d -> FCt Xdrv t' d.
  Proof. intros Xdrv t t' d Ht [HC Hd]. split; [exact HC| lia]. Qed.

  (** budget-consuming steps, at the frame FCt *)
  Lemma VMP_weakT {X} (m : MD X) Xdrv kb c c' t t' : VMP m -> c' <= c -> t <= t' ->
    dspecT (DB Xdrv kb c (FCt Xdrv t)) m (fun _ => DB Xdrv kb c' (FCt Xdrv t')).
  Proof.
    intros Hm Hc Ht. eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [exact (Hm Xdrv kb c _ (FCt_vm Xdrv t))| intros; assumption|].
    intros x d s mo RNG A k (HD & Hf & H1 & H2). split; [exact HD| split; [exact (FCt_le Xdrv t t' d Ht Hf)| lia]].
  Qed.
  Lemma VMP_modT (f : DS -> DS) Xdrv kb c t : (forall d, D17b.ASU.MokA.MokPrimA.vmeq d (f d)) ->
    dspecT (DB Xdrv kb c (FCt Xdrv t)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify f) (fun _ => DB Xdrv kb c (FCt Xdrv t)).
  Proof. intros Hv. exact (VMP_mod0 f Hv Xdrv kb c _ (FCt_vm Xdrv t)). Qed.

  (** one step through its arm's contract and its tick frame (op 27 is op_mutateD = ZSTEP 27 by
      ZArmsGen.op_mutate_hand):        's D17b.ASU.MokA.MokTickA.step_TT *)
  Lemma step_T : forall opn Xdrv kb c t, (opn < 28)%N -> 0 <= c -> kb <= K_SEC -> t + 64 < 2 ^ 31 ->
    dspecT (DB Xdrv kb (c + 8) (FCt Xdrv t)) (dtD_step TGT opn) (fun _ => DB Xdrv kb c (FCt Xdrv (t + 64))).
  Proof.
    intros opn Xdrv kb c t Hop Hc Hkb Ht. cbn [dtD_step zlib_targetD]. unfold z_stepD.
    pose proof (D17b.ASU.MokA.MokTickA.step_TT NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP opn (ARMS opn Hop) (TICKS opn Hop)
                  Xdrv (kb - c) t) as A.
    destruct (opn =? 27)%N eqn:E; [apply N.eqb_eq in E; subst opn|];
      (eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [exact A| |]);
      [ intros d s mo RNG A0 k (HD & (HC & Ht0) & H1 & H2);
        split; [exact HD| split; [exact HC| split; [lia| split; [lia| split; [exact Ht0| exact Ht]]]]]
      | intros a d s mo RNG A0 k (HD & HC & H1 & Ht1); split; [exact HD| split; [split; [exact HC| exact Ht1]| lia]]
      | intros d s mo RNG A0 k (HD & (HC & Ht0) & H1 & H2);
        split; [exact HD| split; [exact HC| split; [lia| split; [lia| split; [exact Ht0| exact Ht]]]]]
      | intros a d s mo RNG A0 k (HD & HC & H1 & Ht1); split; [exact HD| split; [split; [exact HC| exact Ht1]| lia]] ].
  Qed.

  (** one frame: from DB (c + 8) at tick bound t to DB c at t + 64 *)
  Lemma frame_iter_T : forall Xdrv kb c t, 0 <= c -> kb <= K_SEC -> t + 64 < 2 ^ 31 ->
    dspecT (DB Xdrv kb (c + 8) (FCt Xdrv t)) (frame_iterD psa_so set_so_psa TGT)
           (fun _ => DB Xdrv kb c (FCt Xdrv (t + 64))).
  Proof.
    intros Xdrv kb c t Hc Hkb Ht. unfold frame_iterD.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [exact (VMP_frame_hdr Xdrv kb (c + 8) _ (FCt_vm Xdrv t))| intros raw].
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply VMP_modT; intros d; vmeq_tac| intros u].
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb c (FCt Xdrv (t + 64))).
    - destruct (raw =? DSL_OP_VM).
      + apply VMP_weakT; [exact VMP_vop| lia| lia].
      + eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply VMP_modT; intros d; vmeq_tac| intros u'].
        cbv zeta.
        eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply step_T; [apply N.mod_lt; cbn; lia| exact Hc| exact Hkb| exact Ht]| intros r].
        exact (VMP_account _ _ Xdrv kb c _ (FCt_vm Xdrv (t + 64))).
    - intros u'. apply VMP_modT; intros d; vmeq_tac.
  Qed.

  (** the frame loop: fuel frames from DB (c + 8 * fuel) at t to DB c at t + 64 * fuel *)
  Lemma run_frames_T : forall fuel Xdrv kb c t, 0 <= c -> kb <= K_SEC -> t + 64 * Z.of_nat fuel < 2 ^ 31 ->
    dspecT (DB Xdrv kb (c + 8 * Z.of_nat fuel) (FCt Xdrv t)) (run_framesD psa_so set_so_psa TGT fuel)
           (fun _ => DB Xdrv kb c (FCt Xdrv (t + 64 * Z.of_nat fuel))).
  Proof.
    induction fuel as [|f IH]; intros Xdrv kb c t Hc Hkb Ht; cbn [run_framesD].
    - eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [exact (VMP_get0 Xdrv kb (c + 8 * Z.of_nat 0) _ (FCt_vm Xdrv t))| intros d].
      destruct (loop_live d).
      + apply D17b.ASU.MokA.MokLogicA.dspecT_unr. intros d' s mo RNG A k HB.
        exact (D17b.ASU.MokA.MokPrimA.DB_acct NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ _ _ _ _ _ _ _ HB).
      + apply VMP_weakT; [apply VMP_ret0| lia| lia].
    - eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [exact (VMP_get0 Xdrv kb (c + 8 * Z.of_nat (S f)) _ (FCt_vm Xdrv t))| intros d].
      destruct (loop_live d).
      + eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
        * eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (frame_iter_T Xdrv kb (c + 8 * Z.of_nat f) t); [lia| exact Hkb| lia]| |].
          -- intros d' s mo RNG A k HB. rewrite Nat2Z.inj_succ in HB.
             replace (c + 8 * Z.succ (Z.of_nat f)) with (c + 8 * Z.of_nat f + 8) in HB by lia. exact HB.
          -- intros a d' s mo RNG A k HB. exact HB.
        * intros u. eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (IH Xdrv kb c (t + 64)); [exact Hc| exact Hkb| lia]| |].
          -- intros d' s mo RNG A k HB. exact HB.
          -- intros a d' s mo RNG A k HB. rewrite Nat2Z.inj_succ.
             replace (t + 64 * Z.succ (Z.of_nat f)) with (t + 64 + 64 * Z.of_nat f) by lia. exact HB.
      + apply VMP_weakT; [apply VMP_ret0| lia| lia].
  Qed.
End RunA.

(* [comment removed for export]









 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState ITree Nodes Decode Image InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP MPaths STree Malloc Stdio Driver
  PState Prog StepB KLink KEv KEvP ModelInv EquivShared EquivProg RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg DPImgFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require DUImg DUImgFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ProgD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZTopDsl. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ModelOKD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import RSimD.
(* J3 (e) (d): side 1's own logic for the conjunctions (RSimD.Inv1LawsZ, the driver's entry facts), named in full *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts VmRep DslLogic DslPrimDFacts DriverDFacts SpinePure SpineFactsP MutateFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require ModelInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import OldShims.                   
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import NodesEvs.                   
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require OpenSafeR DecodeR2.                   
Import DecodeR2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

(* ===================================================================== *)
(** ** The instance: node semantics, lens, relation *)
(* ===================================================================== *)
Lemma sub1 : forall n mo r mo' e, ~ nf_node n -> nstep n mo r mo' e -> nstep n mo r mo' e. Proof. auto. Qed.
Lemma same1 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> nstep n mo r mo e. Proof. auto. Qed.
Lemma io1 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> nstep n mo r mo' e. Proof. auto. Qed.
Lemma MI1_pres : forall n mo rsp mo' evs, nstep n mo rsp mo' evs -> io_node n -> minv mo -> m_halted mo = None -> minv mo' /\ m_halted mo' = None.
Proof.
  (*        sp1: the #2049 minv_preserved needs nsafe; the io nodes are the plain ones *)
  intros n mo rsp mo' evs Hst Hio Hmi Hh.
  (*        or2: io_node holds NOpenR (not NOpen); its minv by DecodeR2.minv_preserved_openr *)
  destruct n; cbn in Hio; try contradiction.
  all: first [ (destruct (minv_preserved_openr _ _ _ _ _ Hmi Hh Hst) as [Hh' Hmi']; auto)
             | (destruct (minv_preserved_plain2 _ _ _ _ _ Hmi Hh Hst I) as [Hh' Hmi']; auto) ].
Qed.

Lemma p_get_set : forall v s, ps_so (set_so_ps v s) = v. Proof. intros v [? ? ? ?]; reflexivity. Qed.
Lemma p_set_set : forall v w s, set_so_ps v (set_so_ps w s) = set_so_ps v s. Proof. intros v w [? ? ? ?]; reflexivity. Qed.
Lemma p_set_get : forall s, set_so_ps (ps_so s) s = s. Proof. intros [? ? ? ?]; reflexivity. Qed.

Definition GT : PState -> Model -> Prop := fun _ _ => True.
Lemma frame_ok_GT : frame_ok GT. Proof. intros ? ? ? ? _ _ _ _; exact I. Qed.

#[local] Notation triple := (bptr * bptr * Z)%type.
Definition pX (X : list triple) : list bptr := map (fun b => fst (fst b)) X.
Definition qX (X : list triple) : list bptr := map (fun b => snd (fst b)) X.

(** THE relation of the two runs between allocator calls: each side owns its projection of the paired live blocks,
    the stdout models agree, the fd tables and file systems agree *)
Definition RXP (X : list triple) : rel PState PState := fun s1 mo1 s2 mo2 =>
  OWN (pX X) GT s1 mo1 /\ OWN (qX X) GT s2 mo2 /\ ps_so s1 = ps_so s2 /\ m_fds mo1 = m_fds mo2 /\ m_fsys mo1 = m_fsys mo2.

Lemma OWN_minv X s mo : OWN X GT s mo -> minv mo /\ m_halted mo = None.
Proof. intros [(L & _ & HK & _) _]. split; [exact (kl_minv _ _ _ HK)| exact (kl_halt _ _ _ HK)]. Qed.
Lemma OWN_fds X s mo f : OWN X GT s mo -> minv (with_fds f mo) -> m_halted (with_fds f mo) = None -> OWN X GT s (with_fds f mo).
Proof.
  intros [(L & Hc & HK & Hi) [Hnd _]] Hmi Hh. split; [|split; [exact Hnd| exact I]].
  exists L. split; [exact Hc|]. split; [| exact Hi]. eapply KL_fds; [exact HK| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.ModelInv.m_vmmaps_with_fds| exact Hmi| exact Hh].
Qed.
Lemma OWN_vm X s mo mo' : OWN X GT s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> OWN X GT s mo'.
Proof.
  intros [(L & Hc & HK & Hi) [Hnd _]] Hvm Hmi Hh. split; [|split; [exact Hnd| exact I]].
  exists L. split; [exact Hc|]. split; [| exact Hi]. eapply KL_fds; [exact HK| exact Hvm| exact Hmi| exact Hh].
Qed.

Lemma RXP_get : forall X s1 mo1 s2 mo2, RXP X s1 mo1 s2 mo2 -> ps_so s1 = ps_so s2.
Proof. intros X s1 mo1 s2 mo2 (_ & _ & H & _). exact H. Qed.
Lemma RXP_set : forall X s1 mo1 s2 mo2 v, RXP X s1 mo1 s2 mo2 -> RXP X (set_so_ps v s1) mo1 (set_so_ps v s2) mo2.
Proof.
  intros X s1 mo1 s2 mo2 v (H1 & H2 & Hso & Hfd & Hfs). unfold RXP. splits; [| | rewrite !p_get_set; reflexivity| exact Hfd| exact Hfs].
  - eapply OWN_other; [exact H1| destruct s1; reflexivity| destruct s1; reflexivity| exact I].
  - eapply OWN_other; [exact H2| destruct s2; reflexivity| destruct s2; reflexivity| exact I].
Qed.
Lemma RXP_perm : forall X Y s1 mo1 s2 mo2, Permutation X Y -> RXP X s1 mo1 s2 mo2 -> RXP Y s1 mo1 s2 mo2.
Proof.
  intros X Y s1 mo1 s2 mo2 HP (H1 & H2 & Hr). unfold RXP. split; [| split; [| exact Hr]].
  - eapply OWN_perm; [| exact H1]. unfold pX. apply Permutation_map. exact HP.
  - eapply OWN_perm; [| exact H2]. unfold qX. apply Permutation_map. exact HP.
Qed.
Lemma RXP_models : forall X s1 mo1 s2 mo2, RXP X s1 mo1 s2 mo2 ->
  minv mo1 /\ minv mo2 /\ m_halted mo1 = None /\ m_halted mo2 = None /\ m_fds mo1 = m_fds mo2 /\ m_fsys mo1 = m_fsys mo2.
Proof.
  intros X s1 mo1 s2 mo2 (H1 & H2 & Hso & Hfd & Hfs). destruct (OWN_minv _ _ _ H1) as [M1 K1]. destruct (OWN_minv _ _ _ H2) as [M2 K2]. splits; auto.
Qed.
Lemma RXP_tables : forall X s1 mo1 s2 mo2 mo1' mo2', RXP X s1 mo1 s2 mo2 ->
  m_vmmaps mo1' = m_vmmaps mo1 -> m_vmmaps mo2' = m_vmmaps mo2 ->
  minv mo1' -> minv mo2' -> m_halted mo1' = None -> m_halted mo2' = None ->
  m_fds mo1' = m_fds mo2' -> m_fsys mo1' = m_fsys mo2' -> RXP X s1 mo1' s2 mo2'.
Proof.
  (*        sp1: Spec/RSimProg's general Rtables *)
  intros X s1 mo1 s2 mo2 mo1' mo2' (H1 & H2 & Hso & _ & _) V1 V2 M1 M2 K1 K2 Hfd Hfs. unfold RXP.
  splits; [exact (OWN_vm _ _ _ _ H1 V1 M1 K1)| exact (OWN_vm _ _ _ _ H2 V2 M2 K2)| exact Hso| exact Hfd| exact Hfs].
Qed.

(* ===================================================================== *)
(** ** The two allocator pairs: silent and total on both sides (Spec/PTotal) *)
(* ===================================================================== *)
#[local] Notation rsimP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSim.rsim nstep nstep nexit nexit PhiP PhiP).
#[local] Notation rsimeqP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSimProg.rsimeq nstep nstep PhiP PhiP).

Lemma size_overflows_REQMAX n : 0 <= n <= REQMAXD -> size_overflows n = false.
Proof. intros Hn. unfold size_overflows, REQMAXD in *. apply Z.leb_gt. lia. Qed.

(** the result relation asked by DslSpec/RSimD ([QM]) and by Spec/RSimProg's driver section ([Qm], freshness trivialised) at once *)
Lemma malloc_pair : forall X n s10 s20, 0 <= n <= REQMAXD ->
  rsimP (fun s1 mo1 s2 mo2 => s1 = s10 /\ s2 = s20 /\ RXP X s1 mo1 s2 mo2) (raw_malloc n) (raw_malloc n)
        (fun r1 r2 s1 mo1 s2 mo2 => match r1, r2 with
                                    | Some p, Some q => RXP ((p, q, n) :: X) s1 mo1 s2 mo2 /\ n < 2^63
                                    | _, _ => False
                                    end).
Proof.
  intros X n s10 s20 Hn. apply rsim_silent. intros s1 mo1 s2 mo2 (-> & -> & (H1 & H2 & Hso & Hfd & Hfs)) G1 G2.
  eexists _, _. split; [| split].
  - apply (raw_malloc_STOT (pX X) GT n s10 mo1 frame_ok_GT H1 ltac:(lia) (size_overflows_REQMAX n Hn) G1).
  - apply (raw_malloc_STOT (qX X) GT n s20 mo2 frame_ok_GT H2 ltac:(lia) (size_overflows_REQMAX n Hn) G2).
  - intros a s1' mo1' b s2' mo2' (p & -> & HO1 & Hn63 & Hso1 & _ & Hfd1 & Hfs1) (q & -> & HO2 & _ & Hso2 & _ & Hfd2 & Hfs2). cbn beta iota.
    split; [| exact Hn63]. unfold RXP. cbn [pX qX map fst snd]. splits; [exact HO1| exact HO2| congruence| congruence| congruence].
Qed.

Lemma malloc_pairQ : forall X n, 0 <= n <= REQMAXD -> rsimP (RXP X) (raw_malloc n) (raw_malloc n) (QM RXP X n).
Proof.
  intros X n Hn. apply rsim_pointwise. intros s1 mo1 s2 mo2 HR.
  eapply rsim_conseq; [apply (malloc_pair X n s1 s2 Hn)| intros ? ? ? ? (-> & -> & -> & ->); auto|].
  intros [p|] [q|] ? ? ? ? HQ; cbn [QM]; try exact HQ. exact (proj1 HQ).
Qed.

Lemma free_pair : forall X p q n, rsimP (RXP ((p, q, n) :: X)) (raw_free p) (raw_free q) (fun _ _ => RXP X).
Proof.
  intros X p q n. apply rsim_silent. intros s1 mo1 s2 mo2 (H1 & H2 & Hso & Hfd & Hfs) G1 G2.
  eexists _, _. split; [| split].
  - apply (raw_free_STOT (pX X) GT p s1 mo1 frame_ok_GT H1 G1).
  - apply (raw_free_STOT (qX X) GT q s2 mo2 frame_ok_GT H2 G2).
  - intros a s1' mo1' b s2' mo2' (HO1 & Hso1 & _ & Hfd1 & Hfs1) (HO2 & Hso2 & _ & Hfd2 & Hfs2).
    unfold RXP. splits; [exact HO1| exact HO2| congruence| congruence| congruence].
Qed.

(** J3 (e): DslSpec/RSimD's capacity predicates at this instance carry nothing (the U / P allocators are total over every
    request [REQMAXD] admits), so its capacity laws ([RSimD.CapLaws]) hold trivially *)
Definition RXcapP : list triple -> Z -> Prop := fun _ _ => True.
Definition CAPP : Z -> list triple -> list (N * triple) -> list triple -> Prop := fun _ _ _ _ => True.
Definition LROOMP : nat -> Z -> Prop := fun _ _ => True.
Lemma malloc_pairC : forall X n, 0 <= n <= REQMAXD -> RXcapP X n -> rsimP (RXP X) (raw_malloc n) (raw_malloc n) (QM RXP X n).
Proof. intros X n Hn _. exact (malloc_pairQ X n Hn). Qed.
Lemma CL_P : CapLaws RXcapP CAPP LROOMP.
Proof. split; intros; exact I. Qed.

(** the start-up node (set_tid_address) on both sides *)
Lemma startup_pair : forall X, rsimP (RXP X) startup startup (fun _ _ => RXP X).
Proof.
  intros X. apply rsim_silent. intros s1 mo1 s2 mo2 (H1 & H2 & Hso & Hfd & Hfs) G1 G2.
  destruct (OWN_minv _ _ _ H1) as [Hmi1 Hh1]. destruct (OWN_minv _ _ _ H2) as [Hmi2 Hh2].
  eexists _, _. split; [apply (startup_STOT s1 mo1 Hmi1 Hh1)| split; [apply (startup_STOT s2 mo2 Hmi2 Hh2)|]].
  intros [] s1' mo1' [] s2' mo2' (-> & Hvm1 & Hfd1 & Hfs1 & Hmi1' & Hh1') (-> & Hvm2 & Hfd2 & Hfs2 & Hmi2' & Hh2').
  unfold RXP. splits; [exact (OWN_vm _ _ _ _ H1 Hvm1 Hmi1' Hh1')| exact (OWN_vm _ _ _ _ H2 Hvm2 Hmi2' Hh2')| exact Hso| congruence| congruence].
Qed.

(* ===================================================================== *)
(** ** The D-level judgement at the instance; the M2 premise record *)
(* ===================================================================== *)
Definition RSDP {A} (m1 m2 : MD PState bptr zt zobj A) : Prop := RSD (CAP:=CAPP) nstep nstep PhiP PhiP RXP m1 m2.
(** J3 (e) (d): the arm interface field at this instance (RSimD's Zlib [HA] at [LROOMP]: the room premise is True, the
    streams' value facts remain) *)
Definition RSDPo {A} (m1 m2 : MD PState bptr zt zobj A) : Prop :=
  forall E w, OKH (d_h w) -> RSDat (CAP:=CAPP) nstep nstep PhiP PhiP RXP E w m1 m2 eqA.
Lemma RSDPo_of {A} (m1 m2 : MD PState bptr zt zobj A) : RSDP m1 m2 -> RSDPo m1 m2.
Proof. intros H E w _. exact (H E w). Qed.

(** J3 (e) (d), for the arm-atom conjunction (RSimD.RSDat_conj1): side 1's pruned logic (Spec/MSafeP) holds on the
    lockstep's paths, since under the global facts PhiP every nstep is an nstepP (PhiP carries NF) *)
Lemma twfP_glob_tpath {R} (t : itree node R) mo (P : R -> Model -> Prop) :
  tglob nstep PhiP t mo -> twfP t mo P -> forall tr r mo', tpath nstep t mo tr r mo' -> P r mo'.
Proof.
  revert mo P. induction t as [r0|n k IH]; intros mo P HG HW tr r mo' Hp; cbn in HG, HW, Hp.
  - destruct Hp as (<- & -> & ->). exact HW.
  - destruct HG as [HPhi HGk]. destruct HW as [_ HWk]. destruct Hp as (rsp & mo1 & evs & tr' & Hst & Hp & ->).
    exact (IH rsp mo1 P (HGk _ _ _ Hst) (HWk _ _ _ (nstepP_of_NF _ _ _ _ _ (proj2 (proj2 (proj2 HPhi))) Hst)) tr' r mo' Hp).
Qed.
Lemma mspecP_glob_tpath {A} (P : assn PState) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PState A)
    (Q : A -> assn PState) s mo :
  mspecP P m Q -> P s mo -> tglob nstep PhiP (m s) mo ->
  forall tr a s' mo', tpath nstep (m s) mo tr (Ok (a, s')) mo' -> Q a s' mo'.
Proof.
  intros HMs HP HG tr a s' mo' Hp. pose proof (HMs s mo HP) as HW. unfold etwfP in HW.
  exact (twfP_glob_tpath _ _ _ HG HW tr (Ok (a, s')) mo' Hp).
Qed.
(** ... a pointwise pruned triple of the D level, read on side 1's lockstep paths (RSimD.PATHS1), its post weakened *)
Lemma dspecP_paths1 {A} (P : dstate bptr zt zobj -> assn PState) (m : MD PState bptr zt zobj A)
    (Q : A -> dstate bptr zt zobj -> assn PState) (Q' : A -> dstate bptr zt zobj -> PState -> Model -> Prop) d s mo :
  DslLogic.dspecP P m Q -> P d s mo -> (forall a d' s' mo', Q a d' s' mo' -> Q' a d' s' mo') -> PATHS1 nstep PhiP m d s mo Q'.
Proof.
  intros Hm HP HQ HG tr a d' s' mo' Hp. apply HQ.
  exact (mspecP_glob_tpath _ (m d) (fun r => Q (fst r) (snd r)) s mo (Hm d) HP HG tr (a, d') s' mo' Hp).
Qed.

(* ===================================================================== *)
(** ** J3 (e) (d): side 1's invariant laws (RSimD.Inv1LawsZ) at side 1 = P, from the spine's pruned-logic facts *)
(* ===================================================================== *)
(** one discharge for both tops: side 1 is the P build in each. The ROOM the arm interface asks comes from side 1's
    library invariant through [LIBINV_ROOM] (U / P: [LROOMP] is True; the ASan top: LIB_CAP + ARM_ROOM <= LIBB), the
    streams' value facts through [LIBINV_OKH] (          FIT        (b): one name, discharged where libinv is fixed) *)
Section Inv1P.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable libinv : dstate bptr zt zobj -> Prop.
  Hypothesis AM : arm_model zstepD zkill_def zkill_inf libinv.
  Context {LROOM : nat -> Z -> Prop}.
  Hypothesis LIBINV_ROOM : forall d, dinv d -> libinv d -> LROOM (length (d_blocks d)) ARM_ROOM.
  Hypothesis LIBINV_OKH : forall d, libinv d -> OKH (d_h d).
  (** [X]: the caller's blocks (cli.c's input buffer) on side 1 *)
  Variables (X : list bptr) (config payload : list Z).

  #[local] Notation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Notation H27 := (MutateFacts.mutate_specP zstepD zkill_def zkill_inf libinv AM).
  #[local] Notation REP := (rp_repeats config).
  #[local] Notation TERSE := (rp_terse config).
  #[local] Notation SMAX := (rp_step_max Lz config).

  (** at every frame: the spine's loop invariant, side 1 owning its blocks with so_ok *)
  Definition IFP (d : dstate bptr zt zobj) (s : PState) (mo : Model) : Prop :=
    exists nb, SpinePure.LI libinv nb d /\ GI (DslPrimDFacts.dheld d ++ X) s mo.
  (** at a repeat head with [k] repeats left: the spine's [ginv] with the tick room of [k] more repeats *)
  Definition IKP (k : nat) (d : dstate bptr zt zobj) (s : PState) (mo : Model) : Prop :=
    exists nb, SpinePure.ginv libinv nb d /\ d_arena d = [] /\ nb + 2^22 * Z.of_nat k + 2^23 <= SpinePure.NB_MAX
               /\ GI (DslPrimDFacts.dheld d ++ X) s mo.
  (** after that head's re-initialisation *)
  Definition IRP (k : nat) (d : dstate bptr zt zobj) (s : PState) (mo : Model) : Prop :=
    exists nb0 nb, SpinePure.rinit_post libinv nb0 config payload REP TERSE SMAX d /\ nb0 <= nb
                   /\ nb + 2^22 * Z.of_nat (S k) + 2^23 <= SpinePure.NB_MAX /\ GI (DslPrimDFacts.dheld d ++ X) s mo.

  Lemma rp_repeats_range : 1 <= REP <= 4.
  Proof. unfold rp_repeats. pose proof (Z.mod_pos_bound (nth 0%nat config 0) 4 ltac:(lia)). lia. Qed.

  Hypothesis IO : SpinePure.inputs_ok config payload.

  (** THE DISCHARGE: each law is one spine fact (rinitD_G / frame_iterD_G / rbodyD_G) read on side 1's paths *)
  Theorem Inv1LawsP :
    @Inv1LawsZ PState bptr nstep PhiP ps_so set_so_ps raw_malloc raw_free LROOM zstepD zkill_def zkill_inf zser_def zser_inf
               config payload IKP IRP IFP.
  Proof.
    pose proof rp_repeats_range as Hrep. pose proof (SpinePure.step_max_of_scale (nth 0%nat config 0)) as Hsm.
    unfold Inv1LawsZ. constructor.
    - (* il_pre *)
      intros d s mo (nb & HLI & _). split.
      + exact (LIBINV_ROOM d (SpinePure.li_dinv _ _ _ HLI) (SpinePure.li_lib _ _ _ HLI)).
      + exact (LIBINV_OKH d (SpinePure.li_lib _ _ _ HLI)).
    - (* il_frame *)
      intros d s mo (nb & HLI & HG) Hlive.
      eapply dspecP_paths1; [exact (SpineFactsP.frame_iterD_G zstepD zkill_def zkill_inf zser_def zser_inf libinv AM H27 nb X d HLI Hlive)
                            | split; [reflexivity| exact HG]|].
      intros _ d' s' mo' [(L' & _) HG']. exists nb. split; [exact L'| exact HG'].
    - (* il_entry *)
      intros k d s mo (nb0 & nb & (HLI & _) & _ & _ & HG). exists nb0. split; [exact HLI| exact HG].
    - (* il_init *)
      intros k d s mo (nb & G & Har & Hroom & HG).
      eapply dspecP_paths1; [exact (SpineFactsP.rinitD_G zstepD zkill_def zkill_inf zser_def zser_inf libinv AM nb X d config payload
                                      REP TERSE SMAX IO Hrep Hsm G Har)
                            | split; [reflexivity| exact HG]|].
      intros _ d' s' mo' [HR HG']. exists (d_alloc_n d), nb.
      split; [exact HR|]. split; [exact (proj2 (SpinePure.gi_alloc_n _ _ _ G))|]. split; [exact Hroom| exact HG'].
    - (* il_body *)
      intros k rep d s mo (nb0 & nb & HR & Hle & Hroom & HG).
      eapply dspecP_paths1; [exact (SpineFactsP.rbodyD_G zstepD zkill_def zkill_inf zser_def zser_inf libinv AM H27 nb0 X d config payload
                                      REP TERSE SMAX rep HR)
                            | split; [reflexivity| exact HG]|].
      intros _ d' s' mo' [(Hd' & Hl' & HE' & Har' & HA') HG'].
      pose proof (di_wf _ Hd') as W'. pose proof (VmRep.vw_sched32 _ W') as S32. pose proof (VmRep.vw_alloc_n _ W') as A0.
      pose proof (SpinePure.li_nb _ _ _ (proj1 HR)) as Hnb0. rewrite SpinePure.ARM_TICKS_rep in HA'.
      exists (nb + 2^22). split; [| split; [exact Har'| split; [| exact HG']]].
      + constructor; [exact Hl'| exact HE'| exact S32| lia| unfold SpinePure.NB_MAX in *; lia].
      + unfold SpinePure.NB_MAX in *. lia.
  Qed.

  (** the entry: target_run's initial D-state, [repeats] repeats left, nothing held but [X] *)
  Lemma IKP_init bitmap s mo : 0 <= bitmap < 2^32 -> GI X s mo -> IKP (Z.to_nat REP) (init_dstate TGT bitmap config payload) s mo.
  Proof.
    intros Hbm HG. pose proof rp_repeats_range as Hrep. exists 0. split; [| split; [reflexivity| split]].
    - unfold init_dstate. constructor; cbn; [| reflexivity| lia| lia| unfold SpinePure.NB_MAX; lia].
      apply (li_init _ _ _ _ AM); cbn; [| reflexivity].
      rewrite KitFacts.repeatN_repeat. apply Forall_forall. intros e He. apply repeat_spec in He. subst e. reflexivity.
    - rewrite Z2Nat.id by lia. unfold SpinePure.NB_MAX. lia.
    - unfold DslPrimDFacts.dheld, DslPrimDFacts.held, init_dstate. cbn. exact HG.
  Qed.
End Inv1P.

(** what M2 proves of its instantiation of the three D-level actions, with DslSpec/RSimD's rules: each runs in [rsim]-lockstep
    with itself over the paired witness (same Gallina code on both sides: a malloc is a PAIR [malloc_pairQ], a free of a held
    block a PAIR [free_pair], everything else pointer-free) *)
Record arm_rsim (zstepD : N -> MD PState bptr zt zobj Z)
                (zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit)
                (zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit) : Prop := mkArmRsim {
  ar_step : forall k, (k < 28)%N -> k <> 27%N -> RSDPo (zstepD k) (zstepD k);   (* J3 (e) (d): the interface field *)
  ar_kill_def : forall z ds, RSDP (zkill_def z ds) (zkill_def z ds);
  ar_kill_inf : forall z st, RSDP (zkill_inf z st) (zkill_inf z st)
}.

Section EquivD.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable libinv : dstate bptr zt zobj -> Prop.
  Hypothesis AM : arm_model zstepD zkill_def zkill_inf libinv.     (* the model record of the P-/L-logic passes: the trees' global facts *)
  Hypothesis AR : arm_rsim zstepD zkill_def zkill_inf.            (* the lockstep record *)
  (** J3 (e) (d): the streams' value facts from the library invariant (          FIT        (b): one name; discharged
      where libinv is fixed, ZWant.libinvZ_OKH) *)
  Hypothesis LIBINV_OKH : forall d, libinv d -> OKH (d_h d).

  #[local] Notation RUN := (runDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Notation PROG := (prog_withD zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Notation TREE := (progDsl zstepD zkill_def zkill_inf zser_def zser_inf).

  (** the VM in lockstep (DslSpec/RSimD at the instance), entered with side 1 owning the caller's blocks with so_ok
      (J3 (e) (d): side 1's invariant at entry, [Inv1LawsP] / [IKP_init]) *)
  Lemma runDP_R : forall E bitmap config payload, SpinePure.inputs_ok config payload -> 0 <= bitmap < 2^32 ->
    rsimP (fun s1 mo1 s2 mo2 => RXP E s1 mo1 s2 mo2 /\ GI (pX E) s1 mo1) (RUN bitmap config payload) (RUN bitmap config payload)
          (fun r1 r2 s1 mo1 s2 mo2 => r1 = r2 /\ exists X, RXP (X ++ E) s1 mo1 s2 mo2).
  Proof.
    intros E bitmap config payload IO Hbm. unfold runDP, runD_zlibP.
    eapply rsim_pre.
    - apply (runD_zlib_R nstep nstep PhiP PhiP sub1 same1 io1 sub1 same1 io1 ps_so set_so_ps ps_so set_so_ps raw_malloc raw_malloc raw_free raw_free
               RXP RXP_get RXP_set (fun X s1 mo1 s2 mo2 HR => proj2 (proj2 (RXP_models X s1 mo1 s2 mo2 HR)))   (*             the refusal's exit *)
               malloc_pairC CL_P   (* J3 (e) *)
               free_pair zstepD zstepD zkill_def zkill_def zkill_inf zkill_inf zser_def zser_inf
               (fun k Hk Hne E' w _ HO => ar_step _ _ _ AR k Hk Hne E' w HO) (ar_kill_def _ _ _ AR) (ar_kill_inf _ _ _ AR)
               E bitmap config payload _ _ _
               (@Inv1LawsP zstepD zkill_def zkill_inf zser_def zser_inf libinv AM LROOMP (fun _ _ _ => I) LIBINV_OKH (pX E) config payload IO)).
      exact I.
    - intros s1 mo1 s2 mo2 [HR HG]. split; [exact HR|]. exact (IKP_init zstepD zkill_def zkill_inf zser_def zser_inf libinv AM (pX E) config payload bitmap s1 mo1 Hbm HG).
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** the driver: Spec/RSimProg's pieces at the instance (cost / request-count indices trivialised) *)
  Definition RXc (C k : Z) (X : list triple) : rel PState PState := RXP X.

  Lemma diag_pair : forall C k X d, diag_short d -> rsimeqP (RXc C k X) (io_diag io d) (io_diag io d) (fun _ => RXc C k X).
  Proof. intros C k X d _. cbn [io io_diag io_S]. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSimProg.s_diag_sim nstep nstep PhiP PhiP sub1 same1 sub1 same1). Qed.
  Lemma open_pair : forall C k X path, rsimeqP (RXc C k X) (msys (NOpenR path) dec_open) (msys (NOpenR path) dec_open) (fun _ => RXc C k X).   (*        or2: NOpenR *)
  Proof. intros C k X path. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSimProg.open_sim nstep nstep PhiP PhiP sub1 io1 sub1 io1 minv minv MI1_pres MI1_pres (RXP X) (RXP_models X) (RXP_tables X)). Qed.
  Lemma close_pair : forall C k X fd, rsimeqP (RXc C k X) (msys (NClose fd) dec_close) (msys (NClose fd) dec_close) (fun _ => RXc C k X).
  Proof. intros C k X fd. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSimProg.close_sim nstep nstep PhiP PhiP sub1 io1 sub1 io1 minv minv MI1_pres MI1_pres (RXP X) (RXP_models X) (RXP_tables X)). Qed.
  Lemma read_pair : forall C k X fd buf1 buf2 cnt, 0 <= cnt < 2^64 ->
    rsimeqP (RXc C k X) (msys (NRead fd buf1 cnt) (dec_read buf1 cnt)) (msys (NRead fd buf2 cnt) (dec_read buf2 cnt))
            (fun a => match a with RdData bs => fun s1 mo1 s2 mo2 => RXc C k X s1 mo1 s2 mo2 /\ zlength bs <= cnt | RdErr _ => RXc C k X end).
  Proof. intros C k X fd buf1 buf2 cnt Hcnt. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSimProg.read_sim nstep nstep PhiP PhiP sub1 io1 sub1 io1 minv minv MI1_pres MI1_pres (RXP X) (RXP_models X) (RXP_tables X)). exact Hcnt. Qed.
  Lemma ioexit_pair : forall X, rsimeqP (RXP X) (io_exit io) (io_exit io) (fun _ => RXP X).
  Proof.
    intros X. cbn [io io_exit io_S].
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSimProg.stdout_exit_flush_sim nstep nstep PhiP PhiP sub1 same1 io1 sub1 same1 io1 ps_so set_so_ps ps_so set_so_ps (RXP X) (RXP_get X) (RXP_set X)).
  Qed.
  Lemma exitnode_pair : forall X c (Q : Empty_set -> Empty_set -> rel PState PState), rsimP (RXP X) (msys (NExit c) dec_exit) (msys (NExit c) dec_exit) Q.
  Proof. intros X c Q. apply (exit_node_sim nstep nstep PhiP PhiP sub1 sub1 minv minv (RXP X) (RXP_models X)). Qed.

  Definition PCMAX : Z := CDONE 0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Driver.MAX_INPUT + 0 + 0.
  Lemma mallocc_pair : forall C k X n s10 s20, 0 <= n <= REQMAX -> SizeHist.HISTOK (n :: map snd X) -> FreshIface.FPRE (xsz X) k n -> C + n + 0 <= PCMAX ->
    rsimP (fun s1 mo1 s2 mo2 => s1 = s10 /\ s2 = s20 /\ RXc C k X s1 mo1 s2 mo2) (raw_malloc n) (raw_malloc n)
          (Qm RXc 0 (fun _ _ _ => true) (fun _ _ _ => true) C k X n s10 s20).
  Proof.
    intros C k X n s10 s20 Hn _ _ _. eapply rsim_post; [apply (malloc_pair X n s10 s20 ltac:(pose proof REQMAX_le_D; lia))|].
    intros [p|] [q|] ? ? ? ? HQ; cbn [Qm]; try exact HQ. destruct HQ as [HR H63]. unfold RXc. auto.
  Qed.
  Lemma freec_pair : forall C k X p q n, rsimP (RXc C k ((p, q, n) :: X)) (raw_free p) (raw_free q) (fun _ _ => RXc C k X).
  Proof. intros C k X p q n. apply free_pair. Qed.
  Lemma RXc_perm : forall C k X Y s1 mo1 s2 mo2, Permutation X Y -> RXc C k X s1 mo1 s2 mo2 -> RXc C k Y s1 mo1 s2 mo2.
  Proof. intros C k X Y s1 mo1 s2 mo2. apply RXP_perm. Qed.
  Lemma RXc_mono : forall C C' k k' X s1 mo1 s2 mo2, C <= C' -> k <= k' -> RXc C k X s1 mo1 s2 mo2 -> RXc C' k' X s1 mo1 s2 mo2.
  Proof. intros; assumption. Qed.

  (** cli.c's [read_all] on both sides: Spec/RSimProg [read_all_sim] *)
  Lemma read_all_pair : forall rs1 rs2 path, zlength path <= PIECE_MAX ->
    rsimP (RXP []) (read_all io raw_malloc raw_free rs1 path) (read_all io raw_malloc raw_free rs2 path) (QR RXc 0).
  Proof.
    intros rs1 rs2 path Hpath.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSimProg.read_all_sim nstep nstep PhiP PhiP io io raw_malloc raw_malloc raw_free raw_free (fun _ _ _ => true) (fun _ _ _ => true) rs1 rs2 RXc 0 PCMAX 0
             (Z.le_refl 0) (Z.le_refl 0) (Z.le_refl _) mallocc_pair freec_pair RXc_perm RXc_mono diag_pair open_pair close_pair read_pair path Hpath).
  Qed.

  (** DslSpec/DriverD [main_modelD] on both sides, entered with side 1 owning nothing with so_ok (J3 (e) (d): side 1's own
      read_all fact, conjoined with the lockstep, gives the VM's entry premise: the buffer owned with so_ok, the content
      bytes) *)
  (*        or2 (statement change): side 1 also has a free descriptor, and argv[1]'s name facts (read_allD_specP) *)
  Lemma main_modelD_pair : forall rs1 rs2 argv, Forall (fun a => zlength a <= ARG_MAX_LEN) argv ->
    OpenSafeR.argok (map (Z_to_bv 8) (nth 1 argv [])) ->
    rsimeqP (fun s1 mo1 s2 mo2 => RXP [] s1 mo1 s2 mo2 /\ GI [] s1 mo1 /\ lowest_fd_none (m_fds mo1) = false)
            (main_modelD io raw_malloc raw_free rs1 RUN argv) (main_modelD io raw_malloc raw_free rs2 RUN argv)
            (fun _ s1 mo1 s2 mo2 => exists X, RXP X s1 mo1 s2 mo2).
  Proof.
    intros rs1 rs2 argv Hargv Hok. unfold main_modelD.
    assert (HnthA : forall i, zlength (nth i argv []) <= ARG_MAX_LEN).
    { intros i. destruct (nth_in_or_default i argv []) as [Hin| ->]; [exact (proj1 (Forall_forall _ _) Hargv _ Hin)| unfold zlength, ARG_MAX_LEN; cbn; lia]. }
    assert (Hnth : forall i, zlength (nth i argv []) <= PIECE_MAX) by (intros i; pose proof (HnthA i); unfold ARG_MAX_LEN, PIECE_MAX in *; lia).
    assert (HR0 : ModelInvC.RDX (@nil (bptr * Z))) by (unfold ModelInvC.RDX; split; [| split]; reflexivity).
    apply rsimeq_if; intros _.
    { apply rsimeq_pre with (R := RXP []); [| intros s1 mo1 s2 mo2 [Ho _]; exact Ho].
      eapply rsimeq_seq; [apply (diag_pair 0 0 []); cbn; apply Hnth|]. intros _. apply rsimeq_ret. intros s1 mo1 s2 mo2 Ho. exists []. exact Ho. }
    eapply rsimeq_bind_r.
    { eapply (rsim_conj1 nstep nstep PhiP PhiP); [eapply rsim_pre; [apply read_all_pair; apply Hnth| intros s1 mo1 s2 mo2 [Ho _]; exact Ho]|].
      intros s1 mo1 s2 mo2 [_ HG] HG1 tr a s1' mo1' Hp.
      exact (mspecP_glob_tpath _ _ _ s1 mo1 (DriverDFacts.read_allD_specP rs1 [] _ (HnthA 1%nat) HR0 Hok) HG HG1 tr a s1' mo1' Hp). }
    intros [|buf1 c1] [|buf2 c2]; cbn beta iota;
      [| apply rsimeq_pre with (R := fun _ _ _ _ => False); [split; intros ? ? ? ? []| intros ? ? ? ? [[] _]]
       | apply rsimeq_pre with (R := fun _ _ _ _ => False); [split; intros ? ? ? ? []| intros ? ? ? ? [[] _]] |].
    { apply rsimeq_ret. intros s1 mo1 s2 mo2 [(C' & k' & X' & Ho) _]. exists X'. exact Ho. }
    apply rsimeq_pre with (R := fun s1 mo1 s2 mo2 => (exists cap, RXP [(buf1, buf2, cap)] s1 mo1 s2 mo2 /\ GI [buf1] s1 mo1)
                                                    /\ (c2 = c1 /\ zlength c1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Driver.MAX_INPUT
                                                        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DriverDFacts.bytes_ok c1)).
    2: { intros s1 mo1 s2 mo2 [[(cap & Ho & _) [E Hlen]] (j & _ & HG & _ & HB)].
         split; [exists cap; split; [exact Ho| exact HG]| split; [exact E| split; [exact Hlen| exact HB]]]. }
    apply rsimeq_pure_r. intros (-> & Hlen & HB). apply rsimeq_exI. intros cap.
    apply rsimeq_if; intros C1.
    { apply rsimeq_pre with (R := RXP [(buf1, buf2, cap)]); [| intros s1 mo1 s2 mo2 [Ho _]; exact Ho].
      eapply rsimeq_seq; [apply (diag_pair 0 0); exact I|]. intros _. eapply rsimeq_seq_r; [apply (freec_pair 0 0)|]. intros _ _.
      apply rsimeq_ret. intros s1 mo1 s2 mo2 Ho. exists []. exact Ho. }
    apply rsimeq_if; intros C2.
    { apply rsimeq_pre with (R := RXP [(buf1, buf2, cap)]); [| intros s1 mo1 s2 mo2 [Ho _]; exact Ho].
      eapply rsimeq_seq; [apply (diag_pair 0 0); exact I|]. intros _. eapply rsimeq_seq_r; [apply (freec_pair 0 0)|]. intros _ _.
      apply rsimeq_ret. intros s1 mo1 s2 mo2 Ho. exists []. exact Ho. }
    eapply rsimeq_bind_r.
    { apply (runDP_R [(buf1, buf2, cap)]).
      match goal with |- SpinePure.inputs_ok (hdr_config (Z.land ?cw ?m) _) _ =>
        pose proof (DriverDFacts.land_7fff_range cw) as Hcl; destruct (DriverDFacts.hdr_config_ok _ c1 HB Hcl) as [HC1 HC2];
        destruct (DriverDFacts.hdr_payload_ok (Z.land cw m) c1 HB Hlen) as [HP1 HP2] end.
      - constructor; try assumption; lia.
      - apply DriverDFacts.hdr_bitmap_ok. exact HB. }
    intros [st1 n1] [st2 n2]. cbn beta iota. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSimProg.rsimeq. apply rsim_pure. intros E12. injection E12 as <- <-.
    apply rsim_exI. intros X.
    eapply rsim_pre; [| intros s1 mo1 s2 mo2 Ho; apply (RXP_perm (X ++ [(buf1, buf2, cap)]) ((buf1, buf2, cap) :: X)); [apply Permutation_sym; apply Permutation_cons_append| exact Ho]].
    eapply rsim_bind; [apply free_pair|]. intros [] []. apply rsim_ret. intros s1 mo1 s2 mo2 Ho. split; [reflexivity|]. exists X. exact Ho.
  Qed.

  (** the exit path *)
  Lemma exit_modelD_pair : forall code (Q : Empty_set -> Empty_set -> rel PState PState),
    rsimP (fun s1 mo1 s2 mo2 => exists X, RXP X s1 mo1 s2 mo2)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Driver.exit_model io code)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Driver.exit_model io code) Q.
  Proof.
    intros code Q. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Driver.exit_model. apply rsim_exI. intros X.
    eapply rsim_bind; [apply ioexit_pair|]. intros ? ?. apply rsim_pure. intros _. apply exitnode_pair.
  Qed.

  (** THE WHOLE PROGRAM in lockstep with itself over the two images' read-stage addresses, side 1 starting with so_ok
      (J3 (e) (d): carried over the start-up node by side 1's own fact, startup_GI) *)
  (*        or2 (statement change): side 1 also starts with a free descriptor (carried over the start-up node by
     startup_GI_fd), and argv[1]'s name facts *)
  Theorem prog_withD_pair : forall rs1 rs2 argv (Q : Empty_set -> Empty_set -> rel PState PState),
    Forall (fun a => zlength a <= ARG_MAX_LEN) argv -> OpenSafeR.argok (map (Z_to_bv 8) (nth 1 argv [])) ->
    rsimP (fun s1 mo1 s2 mo2 => RXP [] s1 mo1 s2 mo2 /\ GI [] s1 mo1 /\ lowest_fd_none (m_fds mo1) = false)
          (PROG rs1 argv) (PROG rs2 argv) Q.
  Proof.
    intros rs1 rs2 argv Q Hargv Hok. unfold prog_withD.
    eapply rsim_bind.
    { eapply (rsim_conj1 nstep nstep PhiP PhiP); [eapply rsim_pre; [apply startup_pair| intros s1 mo1 s2 mo2 [Ho _]; exact Ho]|].
      intros s1 mo1 s2 mo2 [_ HG] HG1 tr a s1' mo1' Hp.
      exact (mspecP_glob_tpath _ _ _ s1 mo1 (mspec_mspecP _ _ _ (startup_GI_fd [])) HG HG1 tr a s1' mo1' Hp). }
    intros [] [].
    eapply rsim_bind; [apply (main_modelD_pair rs1 rs2 argv Hargv Hok)|]. intros c1 c2.
    apply rsim_pure. intros <-. apply exit_modelD_pair.
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** the trees: the program followed by an (unreachable) match on [Empty_set] *)
  Lemma ttrace_after_empty {S} (t : itree node (exc (Empty_set * S))) (f : Empty_set * S -> itree node (exc unit)) mo tr :
    ttrace nstep nexit (ebind t f) mo tr <-> ttrace nstep nexit t mo tr.
  Proof.
    rewrite !ttrace_split, texit_ebind. split.
    - intros [[Hx|(tr1 & [[] ?] & _)]|(r & mo' & Hp)]; [left; exact Hx|].
      apply tpath_ebind in Hp as [[Hp ->]|(tr1 & [[] ?] & _)]. right. exists Unr, mo'. exact Hp.
    - intros [Hx|(r & mo' & Hp)]; [left; left; exact Hx|]. right. destruct r as [|[[] ?]]. exists Unr, mo'. apply tpath_ebind. left. auto.
  Qed.
  Lemma tglob_after_empty {S} Phi (t : itree node (exc (Empty_set * S))) (f : Empty_set * S -> itree node (exc unit)) mo :
    tglob nstep Phi (ebind t f) mo <-> tglob nstep Phi t mo.
  Proof. split; [apply tglob_ebind_l|]. intros H. apply tglob_ebind; [exact H|]. intros tr [[] ?] mo' _. Qed.


  (** the global facts of each tree (Model invariant, node coverage, never forced), from DslSpec/ModelOKD *)
  Lemma tglob_tree : forall segs pc ph rs lim en inp,
    0 < reserved_top (segments_reserved segs) ->
    reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
    reserved_top (segments_reserved segs) + brk_aslr_max + 2^34 + 8 * PGSZ <= Gap.FLOOR ->
    live_bytes (segments_reserved segs) <= 2^30 -> 2^31 <= lim ->
    valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
    reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 -> (*                APPENDED, as row 14's 727 LB_Main *)
    tglob nstep PhiP (TREE segs rs inp en) (mo0 segs lim en inp).
  Proof.
    intros segs pc ph rs lim en inp Hpos Hceil Hfloor Hresv Hlim He Hi Hlow. apply tglob_PhiP_intro.
    - (*        sp1: #2049 mo0_minv takes valid_image; the conjuncts by name *)
      apply (mo0_minv segs pc ph); [exact He| apply valid_input_either_va_size; exact Hi| exact (vie_reader _ Hi)| exact (vie_image _ Hi)].
    - apply mo0_not_halted.
    - exact (proj2 (model_okD zstepD zkill_def zkill_inf zser_def zser_inf libinv AM segs pc ph rs Hpos Hceil Hfloor Hresv Hlow lim en inp Hlim He Hi)).
    - exact (proj2 (never_forced_DSL zstepD zkill_def zkill_inf zser_def zser_inf libinv AM segs pc ph rs lim en inp Hpos Hceil Hfloor Hresv Hlim He Hi Hlow)).
  Qed.

  (** the initial relation: nothing held, both stdout models pristine, the same fd table and file system; side 1 also
      owns nothing with so_ok (J3 (e) (d): the start of side 1's conjunction) *)
  Lemma RXP_init : forall segs1 segs2 lim1 lim2 en1 en2 inp pc1 ph1 pc2 ph2,
    valid_entry (mkImage segs1 pc1 ph1) en1 inp -> valid_entry (mkImage segs2 pc2 ph2) en2 inp -> valid_input_either inp ->
    0 < reserved_top (segments_reserved segs1) -> reserved_top (segments_reserved segs1) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
    0 < reserved_top (segments_reserved segs2) -> reserved_top (segments_reserved segs2) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
    reserved_top (segments_reserved segs1) + brk_aslr_max <= 2 ^ 33 -> (*                the 727 GI_init's launch bound, as row 14's ModelInvC *)
    reserved_top (segments_reserved segs2) + brk_aslr_max <= 2 ^ 33 ->
    RXP [] (ps_init (reservedZ segs1) (entry_atop en1)) (mo0 segs1 lim1 en1 inp) (ps_init (reservedZ segs2) (entry_atop en2)) (mo0 segs2 lim2 en2 inp)
    /\ GI [] (ps_init (reservedZ segs1) (entry_atop en1)) (mo0 segs1 lim1 en1 inp).
  Proof.
    intros segs1 segs2 lim1 lim2 [sp1 brk1 mb1 dr1] [sp2 brk2 mb2 dr2] inp pc1 ph1 pc2 ph2 He1 He2 Hi Hpos1 Hceil1 Hpos2 Hceil2 Hlow1 Hlow2.
    assert (Hrd : in_channel_reader inp = true) by exact (vie_reader _ Hi).   (*        sp1: #2049 conjuncts *)
    assert (Hvim : valid_image inp) by exact (vie_image _ Hi).
    rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hi) in He1. destruct He1 as ((Hsp1 & Hsp1' & _) & Hbrk1 & (Hmb1 & _) & _).
    rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hi) in He2. destruct He2 as ((Hsp2 & Hsp2' & _) & Hbrk2 & (Hmb2 & _) & _).
    unfold RXP, mo0, entry_atop. cbn [en_brk en_mmap_base en_sp pX qX map]. splits.
    - eapply OWN_weakG; [apply (GI_init segs1 brk1 mb1 sp1 lim1 inp _ _ Hbrk1 Hpos1 ltac:(split; [exact Hsp1| exact Hsp1']) eq_refl Hceil1 Hlow1 Hmb1 Hrd Hvim)| intros _; exact I].
    - eapply OWN_weakG; [apply (GI_init segs2 brk2 mb2 sp2 lim2 inp _ _ Hbrk2 Hpos2 ltac:(split; [exact Hsp2| exact Hsp2']) eq_refl Hceil2 Hlow2 Hmb2 Hrd Hvim)| intros _; exact I].
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - apply (GI_init segs1 brk1 mb1 sp1 lim1 inp _ _ Hbrk1 Hpos1 ltac:(split; [exact Hsp1| exact Hsp1']) eq_refl Hceil1 Hlow1 Hmb1 Hrd Hvim).
  Qed.

  Lemma argv_Z_pieces : forall argv, valid_argv argv -> Forall (fun a => zlength a <= PIECE_MAX) (argv_Z argv).
  Proof.
    intros argv Hv. eapply Forall_impl; [|apply (argv_Z_short argv Hv)]. intros a Ha. unfold ARG_MAX_LEN, PIECE_MAX in *. lia.
  Qed.

  (** THE THEOREM, GENERIC IN THE TWO IMAGES AND THE TWO BUDGETS (                 , the     's release of       ; seat
      B's INDEP): ONE model's run tree, placed at any two images whose layouts have the four facts rl's DPImgFacts /
      DUImgFacts state (top_pos / ceil / floor / resv), at any two budgets of at least 2^31 bytes and any two valid
      entries, has the same trace set. The proof is [equivD]'s of before, with the images' names replaced by the
      variables. NOT stated with TopLevel.trees_equiv: that definition has the two shipped budgets written in *)
  Theorem equivD_gen : forall (segs1 : list Segment) (pc1 : N) (ph1 : PhdrInfo) (rs1 lim1 : Z)
                              (segs2 : list Segment) (pc2 : N) (ph2 : PhdrInfo) (rs2 lim2 : Z),
    0 < reserved_top (segments_reserved segs1) ->
    reserved_top (segments_reserved segs1) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
    reserved_top (segments_reserved segs1) + brk_aslr_max + 2^34 + 8 * PGSZ <= Gap.FLOOR ->
    live_bytes (segments_reserved segs1) <= 2^30 ->
    0 < reserved_top (segments_reserved segs2) ->
    reserved_top (segments_reserved segs2) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
    reserved_top (segments_reserved segs2) + brk_aslr_max + 2^34 + 8 * PGSZ <= Gap.FLOOR ->
    live_bytes (segments_reserved segs2) <= 2^30 ->
    reserved_top (segments_reserved segs1) + brk_aslr_max <= 2 ^ 33 -> (*                APPENDED, as row 14's 727 LB_Main *)
    reserved_top (segments_reserved segs2) + brk_aslr_max <= 2 ^ 33 ->
    2^31 <= lim1 -> 2^31 <= lim2 ->
    forall (enS enT : ExecEntry) (inp : ProcInput),
      valid_entry (mkImage segs1 pc1 ph1) enS inp -> valid_entry (mkImage segs2 pc2 ph2) enT inp ->
      valid_input_either inp ->
      trace_equiv (tree_traces (TREE segs1 rs1 inp enS) (mo0 segs1 lim1 enS inp))
                  (tree_traces (TREE segs2 rs2 inp enT) (mo0 segs2 lim2 enT inp)).
  Proof.
    intros segs1 pc1 ph1 rs1 lim1 segs2 pc2 ph2 rs2 lim2 Hpos1 Hceil1 Hfloor1 Hresv1 Hpos2 Hceil2 Hfloor2 Hresv2 Hlow1 Hlow2 Hlim1 Hlim2
           enS enT inp HeS HeT Hi.
    apply trees_equiv_of_ttrace. intros tr.
    unfold progDsl, progD_itree. rewrite !ttrace_after_empty.
    pose proof Hi as (Hargv & _).
    pose proof (tglob_tree segs1 pc1 ph1 rs1 lim1 enS inp Hpos1 Hceil1 Hfloor1 Hresv1 Hlim1 HeS Hi Hlow1) as G1.
    pose proof (tglob_tree segs2 pc2 ph2 rs2 lim2 enT inp Hpos2 Hceil2 Hfloor2 Hresv2 Hlim2 HeT Hi Hlow2) as G2.
    pose proof (proj1 (model_okD zstepD zkill_def zkill_inf zser_def zser_inf libinv AM segs1 pc1 ph1 rs1
                         Hpos1 Hceil1 Hfloor1 Hresv1 Hlow1 lim1 enS inp Hlim1 HeS Hi)) as NL.
    unfold progDsl, progD_itree in G1, G2, NL. apply tglob_after_empty in G1. apply tglob_after_empty in G2.
    (*        or2: + side 1's free descriptor at the launch (the three channels) and argv[1]'s name facts *)
    pose proof (RXP_init segs1 segs2 lim1 lim2 enS enT inp pc1 ph1 pc2 ph2 HeS HeT Hi Hpos1 Hceil1 Hpos2 Hceil2 Hlow1 Hlow2) as [HX0 HG0].
    assert (Hfd0 : lowest_fd_none (m_fds (mo0 segs1 lim1 enS inp)) = false) by (vm_compute; reflexivity).
    destruct (rsim_ttrace nstep nstep nexit nexit PhiP PhiP
                (fun s1 mo1 s2 mo2 => RXP [] s1 mo1 s2 mo2 /\ GI [] s1 mo1 /\ lowest_fd_none (m_fds mo1) = false)
                (PROG rs1 (argv_Z (in_argv inp))) (PROG rs2 (argv_Z (in_argv inp)))
                (fun _ _ _ _ _ _ => False) (ps_init (reservedZ segs1) (entry_atop enS)) (mo0 segs1 lim1 enS inp)
                (ps_init (reservedZ segs2) (entry_atop enT)) (mo0 segs2 lim2 enT inp)
                (prog_withD_pair _ _ _ _ (argv_Z_short _ Hargv) (argok_argv_Z _ Hargv))
                (conj HX0 (conj HG0 Hfd0))
                G1 G2) as [EQ _].
    - intros tr' r mo' Hp. destruct r as [|[[] ?]]. apply (NL tr' Unr mo'). apply tpath_ebind. left. split; [exact Hp| reflexivity].
    - exact (EQ tr).
  Qed.

  (** THE THEOREM: the two DSL run trees have the same trace sets — ZTopDsl's [EQV]. The instance of [equivD_gen] at
      the patched plain / UBSan pair and the two shipped budgets (statement unchanged) *)
  Theorem equivD : equivD_stmt zstepD zkill_def zkill_inf zser_def zser_inf.
  Proof.
    unfold equivD_stmt, trees_equiv. intros enS enT inp HeS HeT Hi. unfold tP, tU.
    exact (equivD_gen DPImg.psegs DPImg.p_init_pc DPImg.p_phdrs DPImg.PREAD_STAGE source_alloc_limit
             DUImg.usegs DUImg.u_init_pc DUImg.u_phdrs DUImg.UREAD_STAGE target_alloc_limit
             DPImgFacts.top_pos_dslP DPImgFacts.ceil_dslP DPImgFacts.floor_dslP DPImgFacts.resv_dslP
             DUImgFacts.top_pos_dslU DUImgFacts.ceil_dslU DUImgFacts.floor_dslU DUImgFacts.resv_dslU
             DPImgFacts.low_dslP DUImgFacts.low_dslU
             lim_src lim_tgt enS enT inp HeS HeT Hi).
  Qed.
End EquivD.


(* ===================================================================== *)
(** ** The issued statement with ALL MODEL-LEVEL ingredients discharged: what remains are the two machine refinements
    and M2's two records (the model record [arm_model] of the logic passes, the lockstep record [arm_rsim]) *)
(* ===================================================================== *)
Theorem zc_dsl_ubsan_M :
  forall (zstepD : N -> MD PState bptr zt zobj Z)
         (zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit)
         (zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit)
         (zser_def : zt -> Z -> zstrm -> deflate_state -> list Z)
         (zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z)
         (libinv : dstate bptr zt zobj -> Prop),
    arm_model zstepD zkill_def zkill_inf libinv ->
    arm_rsim zstepD zkill_def zkill_inf ->
    (forall d, libinv d -> OKH (d_h d)) ->   (* J3 (e) (d): LIBINV_OKH *)
    plainD_impl_stmt zstepD zkill_def zkill_inf zser_def zser_inf ->
    ubsanD_impl_stmt zstepD zkill_def zkill_inf zser_def zser_inf ->
    strong_universal_error_free_T_scfg_budgets alloc_forced_cfg ShippedBudgets.lim_source ShippedBudgets.lim_target
      (mkImage DPImg.psegs DPImg.p_init_pc DPImg.p_phdrs) (mkImage DUImg.usegs DUImg.u_init_pc DUImg.u_phdrs).
Proof.
  intros zstepD zkill_def zkill_inf zser_def zser_inf libinv AM AR LIBINV_OKH PIMPL UIMPL.
  exact (zc_dsl_ubsan zstepD zkill_def zkill_inf zser_def zser_inf PIMPL UIMPL
           (model_okD_P zstepD zkill_def zkill_inf zser_def zser_inf libinv AM)
           (model_okD_U zstepD zkill_def zkill_inf zser_def zser_inf libinv AM)
           (equivD zstepD zkill_def zkill_inf zser_def zser_inf libinv AM AR LIBINV_OKH)).
Qed.

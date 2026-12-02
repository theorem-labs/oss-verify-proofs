(* g-residue            (C2 / J3-C, DEV): the zlib DSL VM in lockstep at side 1 = P and side 2 = the ASan model:
   DslSpec/RSimD.runD_zlib_R at the instance, as DslSpec/EquivD.runDP_R does it at (P, P).
   - side 1: Spec/PState over mallocng (raw_malloc / raw_free, ps_so), guard PtTotal.PhiP;
   - side 2: DUA/ModelA's PStateA over the ASan allocator (amallocD RESV / afreeD, psa_so), guard DUA/J3/PhiPA.PhiPA
     (minv after strip: side 2 keeps the start-up's lazy shadow maps); both at Lib/Nodes.nstep (J3NstepA.rsim_toA moves
     side 2 to nstepA at the top);
   - the relation: DUA/PairA.RXP_A at DUA/OwnA.OWN_A with J3CapSites' caps; HM / HF: DUA/PairAInst; CL: DUA/J3CapLaws.CL_A;
   - side 1's invariant laws: EquivD.Inv1LawsP at LROOM_A, its room from the library's block cap (ArmSpec.lf_count:
     LIB_CAP blocks) and J3CapLaws.LROOM_A_arm.
   The arm and destructor lockstep facts at (P, ASan) are Section hypotheses here (J3-B, pc-inflate's DUA/J3/ZArmsA).
   NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe Stdio StepB KEv ModelInv RSim RSimProg
  PTotal AsanCtrl AsanCtrlProps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec RSimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require EquivD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require CapsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA PairA OwnA OwnALaws PairAInst J3CapSites J3CapLaws.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.J3 Require Import PhiPA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

(** J3CapSites.caps_ok_A's class-carving cap *)
Definition ALLOC_CAP_A : Z := UWIN - 2 * K_USER_MAP - 64.
Lemma caps_ok_AJ : caps_okA PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A.
Proof. exact caps_ok_A. Qed.

Section RunDA. Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Notation OWNJ := (OWN_A RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A).
  #[local] Notation RXA := (RXP_A OWNJ).

  (** RSimD's relation laws at RXA *)
  Lemma RXA_get : forall X s1 mo1 s2 mo2, RXA X s1 mo1 s2 mo2 -> ps_so s1 = psa_so s2.
  Proof. intros X s1 mo1 s2 mo2 (_ & _ & H & _). exact H. Qed.
  Lemma RXA_set : forall X s1 mo1 s2 mo2 v, RXA X s1 mo1 s2 mo2 -> RXA X (set_so_ps v s1) mo1 (set_so_psa v s2) mo2.
  Proof.
    intros X s1 mo1 s2 mo2 v (H1 & H2 & Hso & Hfd & Hfs).
    destruct (own_a_laws_inst RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A) as (_ & LS & _).
    unfold RXP_A. split; [| split; [exact (LS _ _ _ v H2)| split; [| split; assumption]]].
    - eapply OWN_other; [exact H1| destruct s1; reflexivity| destruct s1; reflexivity| exact I].
    - rewrite EquivD.p_get_set, psa_get_set. reflexivity.
  Qed.
  Lemma RXA_models : forall X s1 mo1 s2 mo2, RXA X s1 mo1 s2 mo2 ->
    m_halted mo1 = None /\ m_halted mo2 = None /\ m_fds mo1 = m_fds mo2 /\ m_fsys mo1 = m_fsys mo2.
  Proof.
    intros X s1 mo1 s2 mo2 (H1 & H2 & _ & Hfd & Hfs).
    destruct (own_a_laws_inst RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A) as (LM & _ & _).
    destruct (EquivD.OWN_minv _ _ _ H1) as [_ K1]. destruct (LM _ _ _ H2) as [_ K2]. auto.
  Qed.

  (** HM / HF at the instance (DUA/PairAInst under J3CapSites' caps) *)
  Lemma HM_A : forall X n, 0 <= n <= REQMAXD -> RXcapA X n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSim.rsim nstep nstep nexit nexit PhiP PhiPA (RXA X) (raw_malloc n) (amallocD RESV n) (QM RXA X n).
  Proof. exact (malloc_pairQ_A_inst RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A caps_ok_AJ). Qed.
  Lemma HF_A : forall X p q n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSim.rsim nstep nstep nexit nexit PhiP PhiPA (RXA ((p, q, n) :: X)) (raw_free p) (afreeD q) (fun _ _ => RXA X).
  Proof. exact (free_pair_A_inst RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A caps_ok_AJ). Qed.

  (** the D-level judgement at the instance *)
  Definition RSDA {A} (m1 : MD PState bptr zt zobj A) (m2 : MD PStateA aptr zt zobj A) : Prop :=
    RSD (CAP:=CAP_A) nstep nstep PhiP PhiPA RXA m1 m2.

  Section Zlib.
    (** side 1's library (EquivD's Variables) *)
    Variable zstepD : N -> MD PState bptr zt zobj Z.
    Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
    Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
    Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
    Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
    Variable libinv : dstate bptr zt zobj -> Prop.
    Hypothesis AM : arm_model zstepD zkill_def zkill_inf libinv.
    (** the library holds at most LIB_CAP blocks (ArmSpec.lib_facts' lf_count; LibInvD.LI_facts_ok at libinvD) *)
    Hypothesis LIBINV_CAP : forall d, dinv d -> libinv d -> Z.of_nat (length (d_blocks d)) <= CapsD.LIB_CAP.
    Hypothesis LIBINV_OKH : forall d, libinv d -> OKH (d_h d).
    (** side 2's library *)
    Variable zstepA : N -> MD PStateA aptr zt zobj Z.
    Variable zkdA : zstrm -> deflate_state -> MD PStateA aptr zt zobj unit.
    Variable zkiA : zstrm -> inflate_state -> MD PStateA aptr zt zobj unit.
    (** J3-B (pc-inflate's DUA/J3/ZArmsA): every library arm and both destructors in lockstep at (P, ASan) *)
    Hypothesis HA : forall k, (k < 28)%N -> k <> 27%N ->
      forall E w, LROOM_A (length (d_blocks w)) ARM_ROOM -> OKH (d_h w) ->
        RSDat (CAP:=CAP_A) nstep nstep PhiP PhiPA RXA E w (zstepD k) (zstepA k) eqA.
    Hypothesis HKd : forall z ds, RSDA (zkill_def z ds) (zkdA z ds).
    Hypothesis HKi : forall z st, RSDA (zkill_inf z st) (zkiA z st).

    Lemma LIBINV_ROOM_A : forall d, dinv d -> libinv d -> LROOM_A (length (d_blocks d)) ARM_ROOM.
    Proof. intros d Hd Hl. apply LROOM_A_arm. exact (LIBINV_CAP d Hd Hl). Qed.

    (** THE VM in lockstep at (P, ASan), entered with side 1 owning the caller's blocks with so_ok, and the caller's
        blocks within CAP_A (at most one secondary: cli.c's input buffer) *)
    Theorem runDA_R : forall E bitmap config payload, SpinePure.inputs_ok config payload -> 0 <= bitmap < 2^32 ->
      CAP_A 0 [] [] E ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSim.rsim nstep nstep nexit nexit PhiP PhiPA (fun s1 mo1 s2 mo2 => RXA E s1 mo1 s2 mo2 /\ GI (pXA E) s1 mo1)
           (runD_zlib raw_malloc raw_free ps_so set_so_ps zstepD zkill_def zkill_inf zser_def zser_inf bitmap config payload)
           (runD_zlib (amallocD RESV) afreeD psa_so set_so_psa zstepA zkdA zkiA zser_def zser_inf bitmap config payload)
           (fun r1 r2 s1 mo1 s2 mo2 => r1 = r2 /\ exists X, RXA (X ++ E) s1 mo1 s2 mo2).
    Proof.
      intros E bitmap config payload IO Hbm HC0.
      eapply rsim_pre.
      - apply (runD_zlib_R nstep nstep PhiP PhiPA EquivD.sub1 EquivD.same1 EquivD.io1 EquivD.sub1 EquivD.same1 EquivD.io1
                 ps_so set_so_ps psa_so set_so_psa raw_malloc (amallocD RESV) raw_free afreeD
                 RXA RXA_get RXA_set RXA_models HM_A CL_A HF_A
                 zstepD zstepA zkill_def zkdA zkill_inf zkiA zser_def zser_inf
                 HA HKd HKi E bitmap config payload _ _ _
                 (@EquivD.Inv1LawsP zstepD zkill_def zkill_inf zser_def zser_inf libinv AM LROOM_A LIBINV_ROOM_A LIBINV_OKH
                    (pXA E) config payload IO)).
        exact HC0.
      - intros s1 mo1 s2 mo2 [HR HG]. split; [exact HR|].
        exact (EquivD.IKP_init zstepD zkill_def zkill_inf zser_def zser_inf libinv AM (pXA E) config payload bitmap s1 mo1 Hbm HG).
    Qed.
  End Zlib.
End RunDA.

(* SPDX-License-Identifier: MIT *)
(*             (          ,               section 2 /     item 2): the GHOST-FDS forms of MokLogicA's allocator rules,
   NEW beside MokLogicA (whose AMALLOC_RULE / AFREE_RULE and their consumers stay as they are), and the read-only open's
   run invariant at the ASan model.
   - AMALLOC_FDS / AFREE_FDS: AMALLOC_RULE / AFREE_RULE with a ghost [G] on the kernel model, any predicate kept by
     every memory step (Lib/Nodes.vm_only): G in the pre gives G in the post. The ruled ghost-fds form
     (m_fds mo = fds in the pre, m_fds mo' = fds in the post) is G := fun mo => m_fds mo = fds; the read loop takes
     G := OpenSafeR.MX (the launch clauses on the file system and no device descriptor; OpenSafeR.MX_vm_only).
   - amalloc_rule_of_fds / afree_rule_of_fds: each old rule follows (G := True).
   - OPENG path mo: what the api driver's read_all needs at its open of argv[1]: MX, the model invariant, the name's
     argok facts, a free descriptor. MX_after_openrA: the open keeps MX at the ASan model (DecodeR2.MX_after_openr at
     the model's strip, through Iface/NodesIO.orel0x_frame). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require OpenSafeR DecodeR2 OpenShort.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Iface Require NodesIO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ModelX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokA MokInvA MokLogicA.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section MokLogicFdsA.
  Variable NMAX : nat.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
  #[local] Notation mspecT := (MokLogicA.mspecT NMAX).
  #[local] Notation INV := (MokLogicA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).

  (** a ghost on the kernel model that every memory step keeps *)
  Definition vm_stable (G : Model -> Prop) : Prop := forall mo mo', vm_only mo mo' -> G mo -> G mo'.

  Definition AMALLOC_FDS : Prop :=
    forall (G : Model -> Prop), vm_stable G ->
    forall X n kb so, REQOK X n ->
      mspecT (fun s mo RNG A k => (INV X s mo RNG A k /\ psa_so s = so /\ k + MokLogicA.kinc n <= kb /\ kb <= K_SEC)
                                  /\ G mo)
             (amallocD RESV n)
             (fun r s' mo' RNG' A' k' => (exists p, r = Some p /\ INV ((p, n) :: X) s' mo' RNG' A' k' /\ k' <= kb
                                                    /\ psa_so s' = so) /\ G mo').

  Definition AFREE_FDS : Prop :=
    forall (G : Model -> Prop), vm_stable G ->
    forall X p n so k0,
      mspecT (fun s mo RNG A k => (INV ((p, n) :: X) s mo RNG A k /\ psa_so s = so /\ k = k0) /\ G mo)
             (afreeD p)
             (fun _ s' mo' RNG' A' k' => (INV X s' mo' RNG' A' k' /\ psa_so s' = so /\ k' = k0) /\ G mo').

  Lemma vm_stable_true : vm_stable (fun _ => True).
  Proof. intros mo mo' _ _. exact I. Qed.

  Lemma amalloc_rule_of_fds : AMALLOC_FDS -> MokLogicA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Proof.
    intros HF X n kb so HR s mo RNG A k HP.
    eapply tsafeQ_epost_mono; [exact (HF (fun _ => True) vm_stable_true X n kb so HR s mo RNG A k (conj HP I))|].
    intros r RNG' A' mo' _ (k' & Hk' & HQ & _). exists k'. split; [exact Hk'| exact HQ].
  Qed.

  Lemma afree_rule_of_fds : AFREE_FDS -> MokLogicA.AFREE_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Proof.
    intros HF X p n so k0 s mo RNG A k HP.
    eapply tsafeQ_epost_mono; [exact (HF (fun _ => True) vm_stable_true X p n so k0 s mo RNG A k (conj HP I))|].
    intros r RNG' A' mo' _ (k' & Hk' & HQ & _). exists k'. split; [exact Hk'| exact HQ].
  Qed.
End MokLogicFdsA.

(** the ghost the read loop carries *)
Lemma vm_stable_MX : vm_stable OpenSafeR.MX.
Proof. intros mo mo' Hv HM. exact (OpenSafeR.MX_vm_only mo mo' Hv HM). Qed.

(** the read-only open of argv[1], at its node (the api driver's read_all) *)
Definition OPENG (path : list Z) (mo : Model) : Prop :=
  OpenSafeR.MX mo /\ minvA mo /\ OpenSafeR.argok (map (Z_to_bv 8) path) /\ lowest_fd_none (m_fds mo) = false.

Lemma OPENG_nsafe : forall path mo, OPENG path mo -> nsafe (NOpenR (map (Z_to_bv 8) path)) mo.
Proof. intros path mo (HM & _ & Hok & Hf). exact (OpenSafeR.openr_nsafe_MX mo _ HM Hok Hf). Qed.

(** the open keeps MX at the ASan model: DecodeR2.MX_after_openr at the model's strip *)
Lemma MX_after_openrA : forall path mo rsp mo' evs,
  minvA mo -> OpenSafeR.MX mo -> OpenSafeR.argok path -> nstepA (NOpenR path) mo rsp mo' evs -> OpenSafeR.MX mo'.
Proof.
  intros path mo rsp mo' evs HmA HM Hok Hst. cbn [nstepA nstep] in Hst. destruct Hst as [Hev Ho].
  assert (Ho' : OpenShort.orel0x path (ModelX.strip mo) rsp (ModelX.strip mo')).
  { apply (NodesIO.orel0x_frame ModelX.strip (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
             (fun _ _ => eq_refl) (fun _ _ => eq_refl)).
    exists mo'. split; [exact Ho| reflexivity]. }
  pose proof (OpenSafeR.MX_frame mo (ModelX.strip mo) eq_refl eq_refl eq_refl HM) as HMs.
  pose proof (DecodeR2.MX_after_openr path (ModelX.strip mo) rsp (ModelX.strip mo') evs (minvA_minv mo HmA) HMs Hok
                (conj Hev Ho')) as HMs'.
  exact (OpenSafeR.MX_frame (ModelX.strip mo') mo' eq_refl eq_refl eq_refl HMs').
Qed.

(** a read of a descriptor of an MX model is safe *)
Lemma MX_nreadA : forall fd buf cnt mo, OpenSafeR.MX mo -> nsafe (NRead fd buf cnt) mo.
Proof. exact OpenSafeR.MX_nread. Qed.

(** a read keeps MX *)
Lemma MX_after_readA : forall fd buf cnt mo rsp mo' evs,
  OpenSafeR.MX mo -> nstepA (NRead fd buf cnt) mo rsp mo' evs -> OpenSafeR.MX mo'.
Proof. intros fd buf cnt mo rsp mo' evs HM Hst. exact (OpenSafeR.MX_after_read fd buf cnt mo rsp mo' evs HM Hst). Qed.

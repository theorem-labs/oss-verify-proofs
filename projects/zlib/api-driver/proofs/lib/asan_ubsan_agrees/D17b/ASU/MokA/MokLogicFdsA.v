                                  
                                                                                                                      
                                                                                                                        
                                   
                                                                                                                   
                                                                                                      
                                                                                                                   
                                                                                                              
                                                                                
                                                                                                                    
                                                                                                                     
                                                               
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require OpenSafeR DecodeR2 OpenShort.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Iface Require NodesIO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ModelX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA MokInvA MokLogicA.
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
  #[local] Notation mspecT := (D17b.ASU.MokA.MokLogicA.mspecT NMAX).
  #[local] Notation INV := (D17b.ASU.MokA.MokLogicA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).

                                                                 
  Definition vm_stable (G : Model -> Prop) : Prop := forall mo mo', vm_only mo mo' -> G mo -> G mo'.

  Definition AMALLOC_FDS : Prop :=
    forall (G : Model -> Prop), vm_stable G ->
    forall X n kb so, REQOK X n ->
      mspecT (fun s mo RNG A k => (INV X s mo RNG A k /\ psa_so s = so /\ k + D17b.ASU.MokA.MokLogicA.kinc n <= kb /\ kb <= K_SEC)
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

  Lemma amalloc_rule_of_fds : AMALLOC_FDS -> D17b.ASU.MokA.MokLogicA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Proof.
    intros HF X n kb so HR s mo RNG A k HP.
    eapply tsafeQ_epost_mono; [exact (HF (fun _ => True) vm_stable_true X n kb so HR s mo RNG A k (conj HP I))|].
    intros r RNG' A' mo' _ (k' & Hk' & HQ & _). exists k'. split; [exact Hk'| exact HQ].
  Qed.

  Lemma afree_rule_of_fds : AFREE_FDS -> D17b.ASU.MokA.MokLogicA.AFREE_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Proof.
    intros HF X p n so k0 s mo RNG A k HP.
    eapply tsafeQ_epost_mono; [exact (HF (fun _ => True) vm_stable_true X p n so k0 s mo RNG A k (conj HP I))|].
    intros r RNG' A' mo' _ (k' & Hk' & HQ & _). exists k'. split; [exact Hk'| exact HQ].
  Qed.
End MokLogicFdsA.

                                      
Lemma vm_stable_MX : vm_stable OpenSafeR.MX.
Proof. intros mo mo' Hv HM. exact (OpenSafeR.MX_vm_only mo mo' Hv HM). Qed.

                                                                             
Definition OPENG (path : list Z) (mo : Model) : Prop :=
  OpenSafeR.MX mo /\ minvA mo /\ OpenSafeR.argok (map (Z_to_bv 8) path) /\ lowest_fd_none (m_fds mo) = false.

Lemma OPENG_nsafe : forall path mo, OPENG path mo -> nsafe (NOpenR (map (Z_to_bv 8) path)) mo.
Proof. intros path mo (HM & _ & Hok & Hf). exact (OpenSafeR.openr_nsafe_MX mo _ HM Hok Hf). Qed.

                                                                                        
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

                                                    
Lemma MX_nreadA : forall fd buf cnt mo, OpenSafeR.MX mo -> nsafe (NRead fd buf cnt) mo.
Proof. exact OpenSafeR.MX_nread. Qed.

                      
Lemma MX_after_readA : forall fd buf cnt mo rsp mo' evs,
  OpenSafeR.MX mo -> nstepA (NRead fd buf cnt) mo rsp mo' evs -> OpenSafeR.MX mo'.
Proof. intros fd buf cnt mo rsp mo' evs HM Hst. exact (OpenSafeR.MX_after_read fd buf cnt mo rsp mo' evs HM Hst). Qed.

                                                                                                                   
                                                                                                                   
                                                                                   
                                                                                                                     
                                                                                 
                                                                                                
                                                                                                              
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DState DslMonad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Keeps.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

                                                                    
Lemma tsafeQ_tall : forall nstep nsafe fstep astep acct {R} RNG A (t : itree node (exc R)) mo
    (Q : R -> footprint -> alw -> Model -> Prop) (P : R -> Prop),
  tsafeQ node nstep nsafe fstep astep acct RNG A t mo (eQ Q) -> Keeps.tall P t ->
  tsafeQ node nstep nsafe fstep astep acct RNG A t mo (eQ (fun r RNG' A' mo' => Q r RNG' A' mo' /\ P r)).
Proof.
  intros nstep nsafe fstep astep acct R RNG A t; revert RNG A.
  induction t as [r|n k IH]; intros RNG A mo Q P HT HP.
  - destruct r as [|r]; cbn in HT, HP |- *.
    + exact HT.
    + destruct HT as [Ha Hq]. split; [exact Ha| split; [exact Hq| exact HP]].
  - cbn in HT, HP |- *. destruct HT as (Ha & Hs & Hk). split; [exact Ha|]. split; [exact Hs|].
    intros rsp mo' evs Hst. destruct (Hk rsp mo' evs Hst) as (RNG' & A' & HF & HA & HT').
    exists RNG', A'. split; [exact HF|]. split; [exact HA|]. exact (IH rsp RNG' A' mo' Q P HT' (HP rsp)).
Qed.

Section Tick.
  Variable NMAX : nat.
  Context {rc : runConstT}.
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
  Context {T Hd : Type}.
  #[local] Notation DS := (DState.dstate aptr T Hd).
  #[local] Notation MD := (DslMonad.MD PStateA aptr T Hd).
  Variable CAPS : list (aptr * Z) -> DS -> Prop.
  #[local] Notation tassn := D17b.ASU.MokA.MokLogicA.tassn.
  #[local] Notation dspecT := (D17b.ASU.MokA.MokLogicA.dspecT NMAX).
  #[local] Notation DINV := (D17b.ASU.MokA.MokLogicA.DINV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA (T:=T) (Hd:=Hd)).

                                                                                   
  Lemma dspecT_tall {X} (m : MD X) (P : DS -> tassn) (Q : X -> DS -> tassn) (TP : DS -> X * DS -> Prop) :
    dspecT P m Q ->
    (forall d s mo RNG A k, P d s mo RNG A k -> Keeps.tall (fun p => TP d (fst p)) (m d s)) ->
    forall d0, dspecT (fun d s mo RNG A k => d = d0 /\ P d s mo RNG A k) m
                      (fun x d' s mo RNG A k => Q x d' s mo RNG A k /\ TP d0 (x, d')).
  Proof.
    intros Hm Ht d0 d s mo RNG A k (Ed & HP). subst d.
    eapply tsafeQ_epost_mono; [exact (tsafeQ_tall _ _ _ _ _ _ _ _ _ _ _ (Hm d0 s mo RNG A k HP) (Ht _ _ _ _ _ _ HP))|].
    intros [[x d'] s'] RNG' A' mo' _ ((k' & Hk & Hq) & Htp). cbn [fst snd] in *.
    exists k'. split; [exact Hk|]. split; [exact Hq| exact Htp].
  Qed.

                                                                             
  Lemma step_TT : forall KS (zstep : N -> MD Z) k,
    D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS KS zstep k -> D17b.ASU.MokA.MokLogicA.TICK_T zstep k ->
    forall Xdrv kb t,
      dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS <= kb
                 /\ kb <= K_SEC /\ 0 <= DState.d_alloc_n d <= t /\ t + 64 < 2 ^ 31)
             (zstep k)
             (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ CAPS Xdrv d'
                 /\ kk' <= kb /\ 0 <= DState.d_alloc_n d' <= t + 64).
  Proof.
    intros KS zstep k HA HT Xdrv kb t.
    assert (HP : dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS <= kb
                           /\ kb <= K_SEC /\ 0 <= DState.d_alloc_n d <= t /\ t + 64 < 2 ^ 31)
                        (zstep k)
                        (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ CAPS Xdrv d' /\ kk' <= kb)).
    { eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [exact (HA Xdrv kb)| |intros a d1 s mo RNG A kk Hq; exact Hq].
      intros d1 s mo RNG A kk (HD & HC & Hk & Hkb & Ht & Ht64). repeat split; auto; lia. }
    pose proof (dspecT_tall (zstep k) _ _
                  (fun d1 p => DState.d_alloc_n d1 <= DState.d_alloc_n (snd p) <= DState.d_alloc_n d1 + 64) HP
                  ltac:(intros d1 s mo RNG A kk (_ & _ & _ & _ & Ht & Ht64); apply (HT d1 s); lia)) as HJ.
    intros d s mo RNG A kk Hpre. pose proof Hpre as (_ & _ & _ & _ & Ht & Ht64).
    eapply tsafeQ_epost_mono; [exact (HJ d d s mo RNG A kk (conj eq_refl Hpre))|].
    intros [[u d'] s'] RNG' A' mo' _ (k' & Hk' & ((HD & HC & Hkb) & Htk)). cbn [fst snd] in *.
    exists k'. split; [exact Hk'|]. split; [exact HD|]. split; [exact HC|]. split; [exact Hkb| lia].
  Qed.
End Tick.

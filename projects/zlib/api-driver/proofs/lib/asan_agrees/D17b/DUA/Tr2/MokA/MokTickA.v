(*                    (MokTopA driver walk, the tick join; g-residue's        note, item 2; DEV r0, on MokLogicA r6
   3c2fce4c): the arms' tick frame (MokLogicA.TICK_T, a property of the step's tree alone) joined to their contract
   (MokLogicA.ARM_T r6), so the frame loop carries the tick headroom across a step.
   - (a) tsafeQ_tall: a tsafeQ over an exception tree and Keeps.tall give the conjoined post (induction on the tree);
   - (b) dspecT_tall: the same at MokLogicA's dspecT, with the start state named;
   - (c) step_TT: ARM_T r6 + TICK_T from d_alloc_n <= t (t + 64 < 2^31) to d_alloc_n' <= t + 64.
   (b) and (c) are stated over any DSL statics / payloads (T, Hd); the walk takes DslZlib's zt / zobj. NEW. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokLogicA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require DState DslMonad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Keeps.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** (a) a tsafeQ post and a tall property, joined at every Ok end *)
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
  #[local] Notation tassn := MokLogicA.tassn.
  #[local] Notation dspecT := (MokLogicA.dspecT NMAX).
  #[local] Notation DINV := (MokLogicA.DINV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA (T:=T) (Hd:=Hd)).

  (** (b) at dspecT: the start state named, the tree's tall property in the post *)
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

  (** (c) the step the frame loop takes: ARM_T r6 and the arm's tick frame *)
  Lemma step_TT : forall KS (zstep : N -> MD Z) k,
    MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS KS zstep k -> MokLogicA.TICK_T zstep k ->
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
    { eapply MokLogicA.dspecT_conseq; [exact (HA Xdrv kb)| |intros a d1 s mo RNG A kk Hq; exact Hq].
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

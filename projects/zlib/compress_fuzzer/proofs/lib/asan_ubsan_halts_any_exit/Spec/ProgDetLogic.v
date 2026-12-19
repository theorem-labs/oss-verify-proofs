(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/Spec/ProgDetLogic.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad Prog ProgDetIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ProgDetLogic () := "I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node00I4ELinuxProcessSemantics?LinuxProcessSem5State5Model00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5ITree4respI47Corelib4Init9Datatypes4list00I4ELinuxProcessSemantics?LinuxProcessSem5State5event00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetIface9no_enomemC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes5nstepC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgDetLogic6ans_okI47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node01K47Corelib4Init5Logic4True01K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node02K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node03K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node04K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node05K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node06K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node07K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node08K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node09I47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec4Prog;MAP_FIXED_ZK47Corelib7Numbers7BinNums1Z01K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node0:K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Nodes4node0;".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Definition Pn (n : node) (mo : Model) : Prop := nsafe n mo /\ no_enomem n mo /\ minv mo /\ m_halted mo = None.

Definition ans_ok (n : node) (rsp : resp) : Prop :=
  match n with
  | NMmap _ _ _ flags => Z.land flags MAP_FIXED_Z = 0%Z -> errno_of (eff_ret rsp) = None
  | NMprotect _ _ _ => errno_of (eff_ret rsp) = None
  | _ => True
  end.

Definition openable_b (p : list byte) (fs : Fs) : bool :=
  if (path_max <=? length p)%nat then false
  else match p with
       | [] => false
       | _ :: _ => if path_eqb p dot_path then true
                   else match fs_lookup fs p with None => false | Some _ => true end
       end.

Definition fd_free_b (fds : list (word * FdEntry)) : bool :=
  match fd_lookup fds (alloc_fd fds) with None => true | Some _ => false end.

Definition open_admits (p : list byte) (mo : Model) : bool := openable_b p (m_fs mo) && fd_free_b (m_fds mo).

Definition osel (sel : option bool) (n : node) (mo : Model) (rsp : resp) : Prop :=
  match sel, n with
  | Some b, NOpen p =>
      if b && open_admits p mo then errno_of (eff_ret rsp) = None else errno_of (eff_ret rsp) <> None
  | _, _ => True
  end.

Definition stepR (sel : option bool) (n : node) (mo : Model) (rsp : resp) (mo' : Model) (evs : list event) : Prop :=
  Pn n mo /\ nstep n mo rsp mo' evs /\ osel sel n mo rsp.

Definition nprog (sel : option bool) (n : node) (mo : Model) : Prop :=
  Pn n mo -> (exists rsp mo' evs, stepR sel n mo rsp mo' evs) \/ (exists code mo', nexit n mo code mo').

Lemma texit_stepR_nstep : forall sel {R} (t : itree node R) mo tr,
  texit (stepR sel) nexit t mo tr -> texit nstep nexit t mo tr.
Proof.
  intros sel R t. induction t as [r0|n k IH]; intros mo tr H; cbn in *; [exact H|].
  destruct H as [Hx|(rsp & mo1 & evs & tr' & (_ & Hst & _) & Hp & ->)]; [left; exact Hx|].
  right. exists rsp, mo1, evs, tr'. split; [exact Hst|]. split; [eapply IH; exact Hp| reflexivity].
Qed.

Lemma ans_ok_of_no_enomem : forall n mo rsp mo' evs, no_enomem n mo -> nstep n mo rsp mo' evs -> ans_ok n rsp.
Proof.
  ltac2:(KReplay.run1 (kr_t_ProgDetLogic ()) [] "p%1p'2g0000S10g001GS11g002=Q11g003RS12g0042O1g004hS13f4f3O2g006JS14f5f4f3f2f1O5Q10Q13f0f6O2Q14f1f7f6f5f4O5g007`S15f2f7O2i203HstpB1120i212HnpB1121f6g009?S16Q12Q12g009]g00:@g00:^S17Q17Q17g00;CO1O1O1O1O1O1S18O1Q13g00;hS19f1f0O2f9O2Q14Q19f2f1O2f:f9f8f7O5g00=?S1:Q15Q19f3f2O2f:O2epB0120pB0121i224bufspB0122i232fdpB0123f1f0O2Q18Q13g00=[S1;f0O1f7O2Q14Q1;f1O1f8f7f6f5O5Q1:Q15Q1;f2O1f8O2epB0120pB0121i244pathpB0124f0O1Q16Q16Q16Q13g00?2S1<f2f1f0O3f;O2Q14Q1<f3f2f1O3f<f;f:f9O5Q1:Q15Q1<f4f3f2O3f<O2epB0120pB0121i255countpB0125i263bufpB0126pB0123f2f1f0O3Q16Q13g00@IS1=f0O1f7O2Q14Q1=f1O1f8f7f6f5O5Q1:Q15Q1=f2O1f8O2epB0120pB0121pB0123f0O1Q16Q16Q13g00A`S1>f1f0O2f9O2Q14Q1>f2f1O2f:f9f8f7O5Q1:Q15Q1>f3f2O2f:O2epB0120pB0121i273reqpB0127pB0123f1f0O2Q13g00C7S1?f5O2Q14Q1?f6f5f4f3O5Q1:Q15Q1?f6O2epB0120pB0121Q16Q13g00DNS1@f0O1f7O2Q14Q1@f1O1f8f7f6f5O5Q1:Q15Q1@f2O1f8O2epB0120pB0121i284codepB0128f0O1Q16Q13g00EeS1Af0O1f7O2Q14Q1Af1O1f8f7f6f5O5Q1:Q15Q1Af2O1f8O2epB0120pB0121pB0127f0O1Q16Q16Q16Q16Q13g00G<S1Bf3f2f1f0O4f=O2Q14Q1Bf4f3f2f1O4f>f=f<f;O5g00HSQ16g00Hmf2g00IKO2g00JgO3f2f0f?f>f=f1O5i292HfpB0129Q15Q1Bf5f4f3f2O4f>O2epB0120pB0121i2:5flagspB012:i2;4protpB012;i2<3lenpB012<i2=4addrpB012=f3f2f1f0O4Q16Q16Q13g00KES1Cf1f0O2f9O2Q14Q1Cf2f1O2f:f9f8f7O5Q1:Q15Q1Cf3f2O2f:O2epB0120pB0121pB012<pB012=f1f0O2Q16Q16Q16Q13g00L\S1Df2f1f0O3f;O2Q14Q1Df3f2f1O3f<f;f:f9O5f1f<f;f:f0O4Q15Q1Df4f3f2O3f<O2epB0120pB0121pB012;pB012<pB012=f2f1f0O3i2>1nn0112>000;20123122101243012312612510123201231270010128101274012=12<12;12:2012=12<3012=12<12;f1f0O2pB0120pB0121i2?3evspB012?i2@3mo'pB012@i2A3rsppB012Ai2B2mopB012BpB012>o").
Qed.

Lemma stepR_ans_ok : forall sel n mo rsp mo' evs, stepR sel n mo rsp mo' evs -> ans_ok n rsp.
Proof. intros sel n mo rsp mo' evs ((_ & Hn & _) & Hst & _). eapply ans_ok_of_no_enomem; eassumption. Qed.

Lemma texit_nstep_stepR : forall {R} (t : itree node R) mo tr,
  tsafe nstep Pn t mo -> texit nstep nexit t mo tr -> texit (stepR None) nexit t mo tr.
Proof.
  intros R t. induction t as [r0|n k IH]; intros mo tr Hs H; cbn in *; [exact H|].
  destruct Hs as [Hn Hk].
  destruct H as [Hx|(rsp & mo1 & evs & tr' & Hst & Hp & ->)]; [left; exact Hx|].
  right. exists rsp, mo1, evs, tr'. split; [split; [exact Hn| split; [exact Hst| exact I]]|].
  split; [eapply IH; [eapply Hk; exact Hst| exact Hp]| reflexivity].
Qed.

Lemma tsafe_Pn : forall {R} (t : itree node R) mo,
  tsafe nstep nsafe t mo -> tsafe nstep no_enomem t mo -> minv mo -> m_halted mo = None -> tsafe nstep Pn t mo.
Proof.
  intros R t. induction t as [r0|n k IH]; intros mo H1 H2 Hmi Hh; cbn in *; [exact I|].
  destruct H1 as [Hs1 Hk1]. destruct H2 as [Hs2 Hk2]. split; [split; [exact Hs1| split; [exact Hs2| split; assumption]]|].
  intros rsp mo' evs Hst. destruct (minv_preserved n mo rsp mo' evs Hmi Hh Hs1 Hst) as [Hh' Hmi'].
  apply IH; eauto.
Qed.

Section Logic.
Variable sel : option bool.
Variable X : list event -> Prop.

Fixpoint twfE {R} (t : itree node (exc R)) (mo : Model) (tr : list event)
    (P : R -> Model -> list event -> Prop) : Prop :=
  match t with
  | Ret r => match r with Unr => True | Ok a => P a mo tr end
  | Vis n k => nprog sel n mo
             /\ (forall code mo', nexit n mo code mo' -> X (tr ++ [ExitEv code (m_fs mo')]))
             /\ (forall rsp mo' evs, stepR sel n mo rsp mo' evs -> twfE (k rsp) mo' (tr ++ evs) P)
  end.

Lemma twfE_mono : forall {R} (t : itree node (exc R)) mo tr (P P' : R -> Model -> list event -> Prop),
  twfE t mo tr P -> (forall r mo1 tr1, P r mo1 tr1 -> P' r mo1 tr1) -> twfE t mo tr P'.
Proof.
  intros R t. induction t as [r|n k IH]; intros mo tr P P' H HP; cbn in *.
  - destruct r; [exact I| apply HP; exact H].
  - destruct H as (Hp & Hx & Hk). split; [exact Hp|]. split; [exact Hx|].
    intros rsp mo' evs Hst. eapply IH; [apply Hk; exact Hst| exact HP].
Qed.

Lemma twfE_ebind : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) mo tr P,
  twfE t mo tr (fun a mo1 tr1 => twfE (f a) mo1 tr1 P) -> twfE (ebind t f) mo tr P.
Proof.
  intros A B t. induction t as [r|n k IH]; intros f mo tr P H; cbn in *.
  - destruct r; [exact I| exact H].
  - destruct H as (Hp & Hx & Hk). split; [exact Hp|]. split; [exact Hx|].
    intros rsp mo' evs Hst. apply IH. apply Hk. exact Hst.
Qed.

Lemma twfE_texit : forall {R} (t : itree node (exc R)) mo tr0 P tr,
  twfE t mo tr0 P -> texit (stepR sel) nexit t mo tr -> X (tr0 ++ tr).
Proof.
  intros R t. induction t as [r0|n k IH]; intros mo tr0 P tr H Hx; cbn in *; [destruct Hx|].
  destruct H as (_ & HX & Hk). destruct Hx as [(code & mo' & Hex & ->)|(rsp & mo1 & evs & tr' & Hst & Hx & ->)].
  - exact (HX _ _ Hex).
  - rewrite app_assoc. eapply IH; [apply Hk; exact Hst| exact Hx].
Qed.

Lemma twfE_exists : forall {R} (t : itree node (exc R)) mo tr0 P,
  twfE t mo tr0 P -> tsafe nstep Pn t mo -> leaves_unreachable_m nstep t mo ->
  exists tr, texit (stepR sel) nexit t mo tr.
Proof.
  intros R t. induction t as [r0|n k IH]; intros mo tr0 P H Hs Hl.
  - exfalso. apply (Hl [] r0 mo). cbn. repeat split; reflexivity.
  - cbn in H. destruct H as (Hp & _ & Hk). destruct Hs as [(Hsf & Hne & Hmi & Hh) Hks].
    destruct (Hp (conj Hsf (conj Hne (conj Hmi Hh)))) as [(rsp & mo' & evs & Hst)|(code & mo' & Hex)].
    + destruct (IH rsp mo' (tr0 ++ evs) P (Hk _ _ _ Hst) (Hks _ _ _ (proj1 (proj2 Hst)))
                  (leaves_unreachable_m_step _ _ n k mo rsp mo' evs Hl (proj1 (proj2 Hst)))) as (tr' & Hx).
      exists (evs ++ tr'). cbn. right. exists rsp, mo', evs, tr'. split; [exact Hst|]. split; [exact Hx| reflexivity].
    + exists [ExitEv code (m_fs mo')]. cbn. left. exists code, mo'. split; [exact Hex| reflexivity].
Qed.

Section MSpecE.
Context {St : Type}.

Definition assnE : Type := St -> Model -> list event -> Prop.

Definition mspecE {A} (P : assnE) (m : M St A) (Q : A -> assnE) : Prop :=
  forall s mo tr, P s mo tr -> twfE (m s) mo tr (fun p mo' tr' => Q (fst p) (snd p) mo' tr').

Lemma mspecE_ret {A} (a : A) (P : assnE) (Q : A -> assnE) :
  (forall s mo tr, P s mo tr -> Q a s mo tr) -> mspecE P (mret a) Q.
Proof. intros H s mo tr HP. cbn. apply H. exact HP. Qed.

Lemma mspecE_bind {A B} (m : M St A) (f : A -> M St B) (P : assnE) (Q1 : A -> assnE) (Q : B -> assnE) :
  mspecE P m Q1 -> (forall a, mspecE (Q1 a) (f a) Q) -> mspecE P (mbind m f) Q.
Proof.
  intros Hm Hf s mo tr HP. unfold mbind. apply twfE_ebind.
  eapply twfE_mono; [exact (Hm s mo tr HP)|]. intros [a s1] mo1 tr1 H1. cbn in *. exact (Hf a s1 mo1 tr1 H1).
Qed.

Lemma mspecE_seq {A B} (m : M St A) (f : A -> M St B) (P R : assnE) (Q : B -> assnE) :
  mspecE P m (fun _ => R) -> (forall a, mspecE R (f a) Q) -> mspecE P (mbind m f) Q.
Proof. intros Hm Hf. eapply mspecE_bind; [exact Hm|]. intros a. apply Hf. Qed.

Lemma mspecE_conseq {A} (m : M St A) (P P' : assnE) (Q Q' : A -> assnE) :
  mspecE P m Q -> (forall s mo tr, P' s mo tr -> P s mo tr) ->
  (forall a s mo tr, Q a s mo tr -> Q' a s mo tr) -> mspecE P' m Q'.
Proof.
  intros Hm HP HQ s mo tr HP'. eapply twfE_mono; [exact (Hm s mo tr (HP _ _ _ HP'))|].
  intros [a s1] mo1 tr1; cbn; auto.
Qed.

Lemma mspecE_pre {A} (m : M St A) (P P' : assnE) (Q : A -> assnE) :
  mspecE P m Q -> (forall s mo tr, P' s mo tr -> P s mo tr) -> mspecE P' m Q.
Proof. intros Hm HP. eapply mspecE_conseq; eauto. Qed.

Lemma mspecE_post {A} (m : M St A) (P : assnE) (Q Q' : A -> assnE) :
  mspecE P m Q -> (forall a s mo tr, Q a s mo tr -> Q' a s mo tr) -> mspecE P m Q'.
Proof. intros Hm HQ. eapply mspecE_conseq; eauto. Qed.

Lemma mspecE_munr {A} (P : assnE) (Q : A -> assnE) : mspecE P munr Q.
Proof. intros s mo tr _. exact I. Qed.

Lemma mspecE_get (P : assnE) (Q : St -> assnE) :
  (forall s mo tr, P s mo tr -> Q s s mo tr) -> mspecE P mget Q.
Proof. intros H s mo tr HP. cbn. apply H. exact HP. Qed.

Lemma mspecE_upd (P : assnE) (f : St -> St) (Q : unit -> assnE) :
  (forall s mo tr, P s mo tr -> Q tt (f s) mo tr) -> mspecE P (mupd f) Q.
Proof. intros H s mo tr HP. cbn. apply H. exact HP. Qed.

Lemma mspecE_if {A} (b : bool) (m1 m2 : M St A) (P : assnE) Q :
  (b = true -> mspecE P m1 Q) -> (b = false -> mspecE P m2 Q) -> mspecE P (if b then m1 else m2) Q.
Proof. intros H1 H2. destruct b; auto. Qed.

Lemma mspecE_pure {A} (P : assnE) (phi : Prop) (m : M St A) (Q : A -> assnE) :
  (phi -> mspecE P m Q) -> mspecE (fun s mo tr => P s mo tr /\ phi) m Q.
Proof. intros H s mo tr [HP Hphi]. exact (H Hphi s mo tr HP). Qed.

Lemma mspecE_pointwise {A} (P : assnE) (m : M St A) (Q : A -> assnE) :
  (forall s mo tr, P s mo tr -> mspecE (fun s' mo' tr' => s' = s /\ mo' = mo /\ tr' = tr) m Q) -> mspecE P m Q.
Proof. intros H s mo tr HP. apply (H s mo tr HP). auto. Qed.

Lemma mspecE_loop {Y R} (body : Y -> M St (Y + R)) (I : Y -> assnE) (Q : R -> assnE) :
  (forall y, mspecE (I y) (body y) (fun r => match r with inl y' => I y' | inr v => Q v end)) ->
  forall fuel y, mspecE (I y) (mloop fuel body y) Q.
Proof.
  intros Hb fuel. induction fuel as [|fuel IH]; intros y.
  - apply mspecE_munr.
  - cbn [mloop]. eapply mspecE_bind; [apply Hb|]. intros [y'|v]; [apply IH| apply mspecE_ret; auto].
Qed.

Lemma mspecE_sys {A} (n : node) (dec : resp -> option A) (P : assnE) (Q : A -> assnE) :
  (forall s mo tr, P s mo tr ->
     nprog sel n mo
     /\ (forall code mo', nexit n mo code mo' -> X (tr ++ [ExitEv code (m_fs mo')]))
     /\ (forall rsp mo' evs a, stepR sel n mo rsp mo' evs -> dec rsp = Some a -> Q a s mo' (tr ++ evs))) ->
  mspecE P (msys n dec) Q.
Proof.
  intros H s mo tr HP. destruct (H s mo tr HP) as (Hp & Hx & Hk). unfold msys, enode. cbn.
  split; [exact Hp|]. split; [exact Hx|]. intros rsp mo' evs Hst.
  specialize (Hk rsp mo' evs). destruct (dec rsp) as [a|]; [exact (Hk a Hst eq_refl)| exact I].
Qed.

End MSpecE.
End Logic.

Arguments assnE St : clear implicits.

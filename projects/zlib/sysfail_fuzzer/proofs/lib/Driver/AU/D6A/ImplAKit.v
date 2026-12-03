(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate ImplAKit to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/AUri_kit.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad STree AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
Import ITree.Exc.
Local Open Scope Z_scope.

Section ImplAKit. Context {rc : runConstT}.

Lemma implS_bind_cong : forall {A B C} RNG (t : itree node A) (f : A -> itree node B) (g : A -> itree node C)
    (Q : B -> footprint -> machine_state -> Prop) (Q' : C -> footprint -> machine_state -> Prop) ms,
  implS psegsAUS RNG (bind node t f) Q ms ->
  (forall a RNG' ms', implS psegsAUS RNG' (f a) Q ms' -> implS psegsAUS RNG' (g a) Q' ms') ->
  implS psegsAUS RNG (bind node t g) Q' ms.
Proof.
  intros A B C RNG t; revert RNG. induction t as [r|n k IH]; intros RNG f g Q Q' ms H Hfg; cbn [bind] in H |- *.
  - exact (Hfg r RNG ms H).
  - cbn in H |- *. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp RNG' HF. eapply IH; [exact (Hk rsp RNG' HF)| exact Hfg].
Qed.

Lemma implS_ebind_cong : forall {A B C} RNG (t : itree node (exc A)) (f : A -> itree node (exc B)) (g : A -> itree node (exc C))
    (Q : B -> footprint -> machine_state -> Prop) (Q' : C -> footprint -> machine_state -> Prop) ms,
  implS psegsAUS RNG (ebind t f) (epostF Q) ms ->
  (forall a RNG' ms', implS psegsAUS RNG' (f a) (epostF Q) ms' -> implS psegsAUS RNG' (g a) (epostF Q') ms') ->
  implS psegsAUS RNG (ebind t g) (epostF Q') ms.
Proof.
  intros A B C RNG t f g Q Q' ms H Hfg. unfold ebind in *. eapply implS_bind_cong; [exact H|].
  intros [|a] RNG' ms' H'.
  - apply implF_ret_unr.
  - exact (Hfg a RNG' ms' H').
Qed.

Lemma implS_amembed : forall {R} RNG (t : AM R) (s : PStateA) (Q : R * PStateA -> footprint -> machine_state -> Prop) ms,
  implS psegsAUS RNG (aembed ATOP t) (epostF (fun r RNG' ms' => Q (r, s) RNG' ms')) ms ->
  implS psegsAUS RNG (amembed t s) (epostF Q) ms.
Proof.
  intros R RNG t s Q. revert RNG. induction t as [r|e k IH]; intros RNG ms H; cbn [aembed amembed] in H |- *.
  - exact H.
  - eapply implS_ebind_cong; [exact H|]. intros z RNG' ms' Hz. apply IH. exact Hz.
Qed.

Lemma implMDA_ret : forall {A} RNG (a : A) (s : PStateA) (Q : A -> PStateA -> footprint -> machine_state -> Prop) ms,
  evtF psegsAUS RNG (Q a s RNG) ms -> implMDA RNG (mret a) s Q ms.
Proof. intros A RNG a s Q ms H. unfold implMDA, mret. apply implF_ret_ok. exact H. Qed.

Lemma implMDA_unr : forall {A} RNG (s : PStateA) (Q : A -> PStateA -> footprint -> machine_state -> Prop) ms,
  implMDA RNG (munr (A:=A)) s Q ms.
Proof. intros. unfold implMDA, munr. apply implF_ret_unr. Qed.

Lemma implMDA_get : forall RNG (s : PStateA) (Q : PStateA -> PStateA -> footprint -> machine_state -> Prop) ms,
  evtF psegsAUS RNG (Q s s RNG) ms -> implMDA RNG mget s Q ms.
Proof. intros. unfold implMDA, mget. apply implF_ret_ok. exact H. Qed.

Lemma implMDA_upd : forall RNG f (s : PStateA) (Q : unit -> PStateA -> footprint -> machine_state -> Prop) ms,
  evtF psegsAUS RNG (Q tt (f s) RNG) ms -> implMDA RNG (mupd f) s Q ms.
Proof. intros. unfold implMDA, mupd. apply implF_ret_ok. exact H. Qed.

Lemma implMDA_bind : forall {A B} RNG (ma : Monad.M PStateA A) (f : A -> Monad.M PStateA B) (s : PStateA)
    (Q1 : A -> PStateA -> footprint -> machine_state -> Prop) (Q : B -> PStateA -> footprint -> machine_state -> Prop) ms,
  implMDA RNG ma s Q1 ms ->
  (forall a s' RNG' ms', Q1 a s' RNG' ms' -> implMDA RNG' (f a) s' Q ms') ->
  implMDA RNG (mbind ma f) s Q ms.
Proof.
  intros A B RNG ma f s Q1 Q ms Hm Hf. unfold implMDA, mbind in *.
  eapply implF_ebind; [exact Hm|]. intros [a s'] RNG' ms' H. cbn in *. apply Hf. exact H.
Qed.

Lemma implMDA_mono : forall {A} RNG (ma : Monad.M PStateA A) (s : PStateA) (Q Q' : A -> PStateA -> footprint -> machine_state -> Prop) ms,
  implMDA RNG ma s Q ms -> (forall a s' RNG' ms', Q a s' RNG' ms' -> Q' a s' RNG' ms') -> implMDA RNG ma s Q' ms.
Proof.
  intros A RNG ma s Q Q' ms H HQ. unfold implMDA in *. eapply implF_epost_mono; [exact H|]. intros [a s'] RNG' ms'; cbn; auto.
Qed.

Lemma implMDA_amalloc : forall (RESV : list (Z * Z)) RNG n (s : PStateA)
    (Q : option aptr -> PStateA -> footprint -> machine_state -> Prop) ms,
  implS psegsAUS RNG (aembed ATOP (amalloc ATOP RESV (psa_m s) n))
        (epostF (fun (r : astate * option aptr) RNG' ms' =>
                   match snd r with Some p => Q (Some p) (set_ma (fst r) s) RNG' ms' | None => True end)) ms ->
  implMDA RNG (amallocD RESV n) s Q ms.
Proof.
  intros RESV RNG n s Q ms H. unfold amallocD.
  eapply (implMDA_bind RNG mget _ s (fun s0 s' RNG' ms' => s0 = s /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
  { apply implMDA_get. apply evtF_done. repeat split; reflexivity. }
  cbv beta. intros s0 s1 RNG1 ms1 (-> & -> & -> & ->).
  eapply (implMDA_bind RNG (amembed _) _ s
            (fun (x : astate * option aptr) s' RNG' ms' => s' = s
               /\ match snd x with Some p => Q (Some p) (set_ma (fst x) s) RNG' ms' | None => True end)).
  { unfold implMDA. apply implS_amembed. eapply implF_epost_mono; [exact H|]. cbv beta. intros r RNG' ms' Hr.
    split; [reflexivity| exact Hr]. }
  cbv beta. intros [st' r] s2 RNG2 ms2 [-> H2]. cbn [fst snd] in H2.
  eapply (implMDA_bind RNG2 (mupd _) _ s (fun _ s' RNG' ms' => s' = set_ma st' s /\ RNG' = RNG2 /\ ms' = ms2)).
  { apply implMDA_upd. apply evtF_done. repeat split; reflexivity. }
  cbv beta. intros [] s3 RNG3 ms3 (-> & -> & ->).
  destruct r as [p|].
  - apply implMDA_ret. apply evtF_done. exact H2.
  - apply implMDA_unr.
Qed.

End ImplAKit.

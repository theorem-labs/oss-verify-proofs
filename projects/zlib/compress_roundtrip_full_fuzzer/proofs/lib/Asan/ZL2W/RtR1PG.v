(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtR1PG (unit-d,           ; R1P_PLAIN's prog_free,           s5). NEW.
    ZL2/RtMProg's round-trip program, GENERIC in its monad, as ZL2W/RtExit02G, but with the DESCRIPTORS tracked:
    for any judgment [OK Q m] with the rules of a "no bad node, every value in Q" reading, where
    - open's value is negative or a descriptor in [FDOK] (3 .. 4096, Lib/Decode's dec_open range), and
    - read and close are allowed ONLY at a descriptor in [FDOK],
    every program piece satisfies its [OK], and LLVMFuzzerTestOneInput's model [rt_fuzz_one] satisfies
    [OK (fun r => r = 0)].  The descriptor a run compares against (its [m_es]'s MFile) is in FDOK all along
    ([ESOK]).  ZL2W/RtPlainR1P instantiates [OK] at "every node is one lps always answers". *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
Import ListNotations.
Local Open Scope Z_scope.

Create HintDb okfdb.

Definition FDOK (fd : Z) : Prop := 3 <= fd <= 4096.

Section G.
Context {M : Type -> Type} {ptr : Type}.
Variable e : rt_eff M ptr.
Variable z : rt_zc M ptr.
Variable OK : forall A : Type, (A -> Prop) -> M A -> Prop.

Hypothesis OK_ret : forall A (Q : A -> Prop) (a : A), Q a -> OK A Q (e_ret e a).
Hypothesis OK_bind : forall A B (m : M A) (f : A -> M B) (Q1 : A -> Prop) (Q2 : B -> Prop),
  OK A Q1 m -> (forall a, Q1 a -> OK B Q2 (f a)) -> OK B Q2 (e_bind e m f).
Hypothesis OK_unr : forall A (Q : A -> Prop), OK A Q (e_unr e).
Hypothesis OK_abort : forall A (Q : A -> Prop), OK A Q (e_abort e).
Hypothesis OK_malloc : forall n, OK _ (fun _ => True) (e_malloc e n).
Hypothesis OK_free : forall p, OK _ (fun _ => True) (e_free e p).
Hypothesis OK_open : forall nm, OK _ (fun v => v < 0 \/ FDOK v) (e_open e nm).
Hypothesis OK_read : forall fd b w, FDOK fd -> OK _ (fun _ => True) (e_read e fd b w).
Hypothesis OK_close : forall fd, FDOK fd -> OK _ (fun _ => True) (e_close e fd).
(*         (        G3,           ): the v6 harness's file pass (ZL2/RtMProg.mstream_file) also calls fstat, at
   an opened descriptor, and getcwd (as ZL2W/RtExit02G's OK_fstat / OK_getcwd) *)
Hypothesis OK_fstat : forall fd, FDOK fd -> OK _ (fun _ => True) (e_fstat e fd).
Hypothesis OK_getcwd : OK _ (fun _ => True) (e_getcwd e).
Hypothesis OK_dinit : forall a b c d, OK _ (fun _ => True) (zc_dinit z a b c d).
Hypothesis OK_dcall : forall d i r f, OK _ (fun _ => True) (zc_dcall z d i r f).
Hypothesis OK_dend : forall d, OK _ (fun _ => True) (zc_dend z d).
Hypothesis OK_iinit : forall w, OK _ (fun _ => True) (zc_iinit z w).
Hypothesis OK_icall : forall i inb ao fl, OK _ (fun _ => True) (zc_icall z i inb ao fl).
Hypothesis OK_iend : forall i, OK _ (fun _ => True) (zc_iend z i).
Hypothesis OK_compress2 : forall s r l, OK _ (fun _ => True) (zc_compress2 z s r l).
Hypothesis OK_uncompress2 : forall s r, OK _ (fun _ => True) (zc_uncompress2 z s r).

(** the compared descriptor is in range *)
Definition ESOK (r : mrun z) : Prop := match m_es z r with MFile fd _ _ => FDOK fd | MWhole _ _ => True end.

Lemma ESOK_whole : forall r exp off, ESOK (mset_es z r (MWhole exp off)).
Proof. intros. exact I. Qed.
Lemma ESOK_file : forall r fd eb buf, FDOK fd -> ESOK (mset_es z r (MFile fd eb buf)).
Proof. intros. exact H. Qed.
Lemma ESOK_din : forall r x, ESOK r -> ESOK (mset_din z r x).
Proof. intros. exact H. Qed.
Lemma ESOK_iin : forall r x, ESOK r -> ESOK (mset_iin z r x).
Proof. intros. exact H. Qed.
Lemma ESOK_ds_din : forall r d x, ESOK r -> ESOK (mset_ds_din z r d x).
Proof. intros. exact H. Qed.

Lemma OK_bindT : forall A B (m : M A) (f : A -> M B) (Q2 : B -> Prop),
  OK A (fun _ => True) m -> (forall a, OK B Q2 (f a)) -> OK B Q2 (e_bind e m f).
Proof. intros A B m f Q2 H1 H2. apply (OK_bind A B m f (fun _ => True) Q2 H1). intros a _. exact (H2 a). Qed.

Lemma OK_retT : forall A (a : A), OK A (fun _ => True) (e_ret e a).
Proof. intros. apply OK_ret. exact I. Qed.

Local Ltac okstep :=
  first
  [ solve [eauto with okfdb]
  | apply OK_bindT; [| intros ?; cbv beta]
  | apply OK_retT
  | solve [apply OK_ret; first [exact I| reflexivity| assumption]]
  | apply OK_unr | apply OK_abort
  | apply OK_malloc | apply OK_free
  | solve [apply OK_read; assumption] | solve [apply OK_close; assumption]
  | solve [apply OK_fstat; assumption] | apply OK_getcwd
  | apply OK_dinit | apply OK_dcall | apply OK_dend | apply OK_iinit | apply OK_icall | apply OK_iend
  | apply OK_compress2 | apply OK_uncompress2
  | progress (cbv beta iota zeta)
  | match goal with |- context [match ?x with _ => _ end] => destruct x end ].
Local Ltac okt := repeat okstep.

Lemma OK_xmalloc : forall n, OK _ (fun _ => True) (xmalloc e n).
Proof. intros n. unfold xmalloc. okt. Qed.
#[local] Hint Resolve OK_xmalloc : okfdb.

Lemma OK_mchk : forall r a b c, OK _ (fun _ => True) (mchk e r a b c).
Proof. intros. unfold mchk. okt. Qed.
#[local] Hint Resolve OK_mchk : okfdb.

Section P.
Variable pl : rt_plan.
Local Ltac dif := match goal with |- OK _ _ (if ?c then _ else _) => destruct c end.

Lemma OK_mexpect_file : forall fuel r q, ESOK r -> OK _ (fun p => ESOK (snd p)) (mexpect_file e z fuel r q).
Proof.
  intros fuel. induction fuel as [|fuel IH]; intros r q Hr; cbn [mexpect_file].
  - apply OK_unr.
  - destruct q as [|x q']; cbv beta iota; [apply OK_ret; exact Hr|].
    pose proof Hr as Hr'. unfold ESOK in Hr'. revert Hr'.
    destruct (m_es z r) as [exp off|fd eb buf]; intros Hr'; cbv beta iota; [apply OK_ret; exact Hr|].
    destruct buf as [|b buf']; cbv beta iota zeta.
    + apply OK_bindT; [apply OK_read; exact Hr'|]. intros [bs|]; cbv beta iota.
      * dif; [apply OK_abort|]. apply IH. apply ESOK_file. exact Hr'.
      * apply OK_ret. exact Hr.
    + dif; [| apply OK_abort]. apply IH. apply ESOK_file. exact Hr'.
Qed.

Lemma OK_mexpect : forall fuel r q, ESOK r -> OK _ (fun p => ESOK (snd p)) (mexpect e z fuel r q).
Proof.
  intros fuel r q Hr. unfold mexpect. pose proof Hr as Hr'. unfold ESOK in Hr'. revert Hr'.
  destruct (m_es z r) as [exp off|fd eb buf]; intros Hr'; cbv beta iota.
  - dif; [apply OK_abort|]. dif; [| apply OK_abort]. apply OK_ret. exact I.
  - apply OK_mexpect_file. exact Hr.
Qed.

Lemma OK_minflate_call : forall fuel r, ESOK r -> OK _ (fun p => ESOK (snd p)) (minflate_call e z pl fuel r).
Proof.
  intros fuel r Hr. unfold minflate_call. cbv zeta.
  apply OK_bindT; [apply OK_icall|]. intros [[[rc is1] used] outb]. cbv beta iota.
  apply OK_bindT; [apply OK_mchk|]. intros _.
  apply (OK_bind _ _ _ _ (fun p => ESOK (snd p))); [apply OK_mexpect; exact Hr|].
  intros [go r2] H2. cbv beta iota. apply OK_ret. exact H2.
Qed.

Lemma OK_minflate_feed : forall fuel r rest stall last, ESOK r ->
  OK _ (fun p => ESOK (snd p)) (minflate_feed e z pl fuel r rest stall last).
Proof.
  intros fuel. induction fuel as [|fuel IH]; intros r rest stall last Hr; cbn [minflate_feed].
  - apply OK_unr.
  - destruct (m_iin z r) as [|x l]; [destruct rest as [|y rest']|]; cbv beta iota zeta;
      dif; try (apply OK_ret; exact Hr);
      dif; try apply OK_abort;
      (apply (OK_bind _ _ _ _ (fun p => ESOK (snd p))); [apply OK_minflate_call; exact Hr|]);
      intros [[go moved] r'] H'; cbv beta iota zeta;
      dif; try (apply OK_ret; exact H');
      dif; try apply OK_abort;
      apply IH; exact H'.
Qed.

Lemma OK_minflate_drain : forall fuel r stall, ESOK r ->
  OK _ (fun p => ESOK (snd p)) (minflate_drain e z pl fuel r stall).
Proof.
  intros fuel. induction fuel as [|fuel IH]; intros r stall Hr; cbn [minflate_drain].
  - apply OK_unr.
  - dif.
    + dif; [apply OK_abort|].
      apply (OK_bind _ _ _ _ (fun p => ESOK (snd p))); [apply OK_minflate_call; exact Hr|].
      intros [[go moved] r'] H'. cbv beta iota zeta.
      dif; [apply OK_ret; exact H'|].
      dif; [apply OK_abort|]. apply IH. exact H'.
    + dif; [apply OK_ret; exact Hr| apply OK_abort].
Qed.

Lemma OK_mdloop : forall fuel r fl room stall, ESOK r ->
  OK _ (fun p => ESOK (snd p)) (mdloop e z pl fuel r fl room stall).
Proof.
  intros fuel. induction fuel as [|fuel IH]; intros r fl room stall Hr; cbn [mdloop].
  - apply OK_unr.
  - apply OK_bindT; [apply OK_dcall|]. intros [[[rc ds1] used] made]. cbv beta iota.
    apply OK_bindT; [apply OK_mchk|]. intros _. cbv zeta.
    apply (OK_bind _ _ _ _ (fun p => ESOK (snd p))); [apply OK_minflate_feed; apply ESOK_ds_din; exact Hr|].
    intros [go r2] H2. cbv beta iota zeta.
    dif; [apply OK_ret; exact H2|].
    dif; [apply OK_ret; exact H2|].
    dif; [apply OK_ret; exact H2|].
    dif; [apply OK_abort|]. apply IH. exact H2.
Qed.

Lemma OK_mdeflate_step : forall fuel r p fl room, ESOK r ->
  OK _ (fun q => ESOK (snd q)) (mdeflate_step e z pl fuel r p fl room).
Proof.
  intros fuel r p fl room Hr. unfold mdeflate_step.
  apply (OK_bind _ _ _ _ (fun q => ESOK (snd q))); [apply OK_mdloop; apply ESOK_din; exact Hr|].
  intros [x r'] H'. cbv beta iota.
  destruct x; cbv beta iota; try (apply OK_ret; exact H').
  dif; [apply OK_minflate_drain; exact H'| apply OK_ret; exact H'].
Qed.

Lemma OK_mstream_done : forall r total, OK _ (fun _ => True) (mstream_done e z r total).
Proof. intros. unfold mstream_done. okt. Qed.
#[local] Hint Resolve OK_mstream_done : okfdb.

Lemma OK_mrun_init : OK _ ESOK (mrun_init e z pl).
Proof.
  unfold mrun_init. cbv zeta.
  apply OK_bindT; [apply OK_dinit|]. intros [dret ds0]. cbv beta iota.
  apply OK_bindT; [apply OK_mchk|]. intros _.
  apply OK_bindT; [apply OK_iinit|]. intros [iret is0]. cbv beta iota.
  apply OK_bindT; [apply OK_mchk|]. intros _.
  apply OK_bindT; [apply OK_xmalloc|]. intros cb.
  apply OK_bindT; [apply OK_xmalloc|]. intros ob.
  apply OK_ret. exact I.
Qed.

Lemma OK_mrun_end : forall r finished, OK _ (fun _ => True) (mrun_end e z r finished).
Proof. intros. unfold mrun_end. okt. Qed.
#[local] Hint Resolve OK_mrun_end : okfdb.

Lemma OK_moneshot : forall data, OK _ (fun _ => True) (moneshot e z pl data).
Proof. intros. unfold moneshot. okt. Qed.
#[local] Hint Resolve OK_moneshot : okfdb.

Lemma OK_mmem_loop : forall fuel r data off dk finished, ESOK r ->
  OK _ (fun p => ESOK (fst (fst p))) (mmem_loop e z pl fuel r data off dk finished).
Proof.
  intros fuel. induction fuel as [|fuel IH]; intros r data off dk finished Hr; cbn [mmem_loop].
  - apply OK_unr.
  - cbv zeta. dif; [| apply OK_ret; exact Hr].
    apply (OK_bind _ _ _ _ (fun q => ESOK (snd q))); [apply OK_mdeflate_step; exact Hr|].
    intros [x r'] H'. cbv beta iota. apply IH. exact H'.
Qed.

Lemma OK_mstream_mem : forall fuel data, OK _ (fun _ => True) (mstream_mem e z pl fuel data).
Proof.
  intros fuel data. unfold mstream_mem.
  apply (OK_bind _ _ _ _ ESOK); [apply OK_mrun_init|]. intros r0 H0.
  apply (OK_bind _ _ _ _ (fun p => ESOK (fst (fst p)))); [apply OK_mmem_loop; exact I|].
  intros [[r1 dk] finished] H1. cbv beta iota. cbn [fst] in H1.
  apply (OK_bind _ _ _ _ ESOK).
  { destruct finished; [apply OK_ret; exact H1|].
    apply (OK_bind _ _ _ _ (fun q => ESOK (snd q))); [apply OK_mdeflate_step; exact H1|].
    intros [x r] H. cbv beta iota. apply OK_ret. exact H. }
  intros r2 H2. okt.
Qed.

Lemma OK_mfile_loop : forall fuel r fd1 rbuf total dk, ESOK r -> FDOK fd1 ->
  OK _ (fun p => ESOK (snd (fst p))) (mfile_loop e z pl fuel r fd1 rbuf total dk).
Proof.
  intros fuel. induction fuel as [|fuel IH]; intros r fd1 rbuf total dk Hr Hfd; cbn [mfile_loop].
  - apply OK_unr.
  - cbv zeta. apply OK_bindT; [apply OK_read; exact Hfd|]. intros [bs|]; cbv beta iota.
    + dif.
      * apply (OK_bind _ _ _ _ (fun q => ESOK (snd q))); [apply OK_mdeflate_step; exact Hr|].
        intros [go r2] H2. cbv beta iota. apply OK_ret. exact H2.
      * dif; [apply OK_abort|].
        apply (OK_bind _ _ _ _ (fun q => ESOK (snd q))); [apply OK_mdeflate_step; exact Hr|].
        intros [go r2] H2. cbv beta iota.
        destruct go; [apply IH; [exact H2| exact Hfd]| apply OK_ret; exact H2].
    + apply OK_ret. exact Hr.
Qed.

Lemma OK_mfile_tail : forall r total, ESOK r -> OK _ (fun p => ESOK (snd p)) (mfile_tail e z r total).
Proof.
  intros r total Hr. unfold mfile_tail. apply OK_bindT; [apply OK_mstream_done|]. intros _.
  pose proof Hr as Hr'. unfold ESOK in Hr'. revert Hr'.
  destruct (m_es z r) as [exp off|fd eb buf]; intros Hr'; cbv beta iota; [apply OK_ret; exact Hr|].
  dif; [apply OK_abort|].
  apply OK_bindT; [apply OK_read; exact Hr'|]. intros [bs|]; cbv beta iota.
  - dif; [apply OK_abort| apply OK_ret; exact Hr].
  - apply OK_ret. exact Hr.
Qed.

Lemma OK_mstream_file : forall fuel name, OK _ (fun _ => True) (mstream_file e z pl fuel name).
Proof.
  intros fuel name. unfold mstream_file.
  dif; [apply OK_retT|].
  apply OK_bindT; [destruct (rt_sysproc name); [apply OK_getcwd| apply OK_retT]|]. intros cw. cbv beta.
  destruct (negb cw); [apply OK_retT|].
  apply OK_bindT; [apply OK_xmalloc|]. intros path. cbv beta.
  apply (OK_bind _ _ _ _ (fun v => v < 0 \/ FDOK v)); [apply OK_open|]. intros fd1 H1. cbv beta.
  destruct (fd1 <? 0) eqn:E1; [apply OK_free|].
  assert (F1 : FDOK fd1) by (destruct H1 as [H1|H1]; [apply Z.ltb_ge in E1; lia| exact H1]).
  apply OK_bindT; [apply OK_fstat; exact F1|]. intros st1. cbv beta.
  destruct (negb st1).
  { apply OK_bindT; [apply OK_close; exact F1|]. intros _. apply OK_free. }
  apply (OK_bind _ _ _ _ (fun v => v < 0 \/ FDOK v)); [apply OK_open|]. intros fd2 H2. cbv beta.
  apply OK_bindT; [apply OK_free|]. intros _. cbv beta.
  destruct (fd2 <? 0) eqn:E2; [apply OK_close; exact F1|].
  assert (F2 : FDOK fd2) by (destruct H2 as [H2|H2]; [apply Z.ltb_ge in E2; lia| exact H2]).
  apply OK_bindT; [apply OK_fstat; exact F2|]. intros st2. cbv beta.
  destruct (negb st2).
  { apply OK_bindT; [apply OK_close; exact F1|]. intros _. apply OK_close. exact F2. }
  apply (OK_bind _ _ _ _ ESOK); [apply OK_mrun_init|]. intros r0 H0.
  apply OK_bindT; [apply OK_xmalloc|]. intros rbuf.
  apply OK_bindT; [apply OK_xmalloc|]. intros eb.
  apply (OK_bind _ _ _ _ (fun p => ESOK (snd (fst p)))); [apply OK_mfile_loop; [apply ESOK_file; exact F2| exact F1]|].
  intros [[go r1] total] Hr1. cbv beta iota. cbn [fst snd] in Hr1.
  apply (OK_bind _ _ _ _ (fun p => ESOK (snd p))).
  { destruct go; [apply OK_mfile_tail; exact Hr1| apply OK_ret; exact Hr1]. }
  intros [finished r2] _. cbv beta iota.
  apply OK_bindT; [apply OK_mrun_end|]. intros _.
  apply OK_bindT; [apply OK_free|]. intros _.
  apply OK_bindT; [apply OK_free|]. intros _.
  apply OK_bindT; [apply OK_close; exact F1|]. intros _.
  apply OK_close. exact F2.
Qed.
End P.

(** LLVMFuzzerTestOneInput's model returns 0, every read and close at an opened descriptor *)
Theorem OKF_rt_fuzz_one : forall fuel d, OK _ (fun r => r = 0) (rt_fuzz_one e z fuel d).
Proof using M ptr e z OK OK_ret OK_bind OK_unr OK_abort OK_malloc OK_free OK_open OK_read OK_close OK_fstat OK_getcwd OK_dinit OK_dcall OK_dend OK_iinit OK_icall OK_iend OK_compress2 OK_uncompress2.
  intros fuel d. unfold rt_fuzz_one. destruct (plan_decode d) as [pl rest]. cbv beta iota.
  apply OK_bindT.
  - destruct (p_file pl); [apply OK_mstream_file|].
    apply OK_bindT; [apply OK_moneshot|]. intros _. apply OK_mstream_mem.
  - intros _. apply OK_ret. reflexivity.
Qed.

End G.

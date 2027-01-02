(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtExit02G (unit-d,           ; route (A),           s1). NEW.
    ZL2/RtMProg's round-trip program, GENERIC in its monad: for any judgment [OK Q m] on that monad with the rules
    of a "no bad node, every value in Q" reading (return, bind, the two dead ends, and one rule per effect and per
    zlib call, each at the post True), every program piece satisfies [OK True], and LLVMFuzzerTestOneInput's model
    [rt_fuzz_one] satisfies [OK (fun r => r = 0)]: it returns 0. ZL2W/RtExit02 instantiates [OK] at "no exit node". *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
Import ListNotations.
Local Open Scope Z_scope.

Create HintDb okdb.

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
Hypothesis OK_open : forall nm, OK _ (fun _ => True) (e_open e nm).
Hypothesis OK_read : forall fd b w, OK _ (fun _ => True) (e_read e fd b w).
Hypothesis OK_close : forall fd, OK _ (fun _ => True) (e_close e fd).
Hypothesis OK_fstat : forall fd, OK _ (fun _ => True) (e_fstat e fd).
Hypothesis OK_getcwd : OK _ (fun _ => True) (e_getcwd e).
Hypothesis OK_dinit : forall a b c d, OK _ (fun _ => True) (zc_dinit z a b c d).
Hypothesis OK_dcall : forall d i r f, OK _ (fun _ => True) (zc_dcall z d i r f).
Hypothesis OK_dend : forall d, OK _ (fun _ => True) (zc_dend z d).
Hypothesis OK_iinit : forall w, OK _ (fun _ => True) (zc_iinit z w).
Hypothesis OK_icall : forall i inb ao fl, OK _ (fun _ => True) (zc_icall z i inb ao fl).
Hypothesis OK_iend : forall i, OK _ (fun _ => True) (zc_iend z i).
Hypothesis OK_compress2 : forall s r l, OK _ (fun _ => True) (zc_compress2 z s r l).
Hypothesis OK_uncompress2 : forall s r, OK _ (fun _ => True) (zc_uncompress2 z s r).

Lemma OK_bindT : forall A B (m : M A) (f : A -> M B) (Q2 : B -> Prop),
  OK A (fun _ => True) m -> (forall a, OK B Q2 (f a)) -> OK B Q2 (e_bind e m f).
Proof. intros A B m f Q2 H1 H2. apply (OK_bind A B m f (fun _ => True) Q2 H1). intros a _. exact (H2 a). Qed.

Lemma OK_retT : forall A (a : A), OK A (fun _ => True) (e_ret e a).
Proof. intros. apply OK_ret. exact I. Qed.

Local Ltac okstep :=
  first
  [ solve [eauto with okdb]
  | apply OK_bindT; [| intros ?; cbv beta]
  | apply OK_retT
  | solve [apply OK_ret; first [exact I| reflexivity]]
  | apply OK_unr | apply OK_abort
  | apply OK_malloc | apply OK_free | apply OK_open | apply OK_read | apply OK_close
  | apply OK_fstat | apply OK_getcwd
  | apply OK_dinit | apply OK_dcall | apply OK_dend | apply OK_iinit | apply OK_icall | apply OK_iend
  | apply OK_compress2 | apply OK_uncompress2
  | progress (cbv beta iota zeta)
  | match goal with |- context [match ?x with _ => _ end] => destruct x end ].
Local Ltac okt := repeat okstep.

Lemma OK_xmalloc : forall n, OK _ (fun _ => True) (xmalloc e n).
Proof. intros n. unfold xmalloc. okt. Qed.
#[local] Hint Resolve OK_xmalloc : okdb.

Lemma OK_mchk : forall r a b c, OK _ (fun _ => True) (mchk e r a b c).
Proof. intros. unfold mchk. okt. Qed.
#[local] Hint Resolve OK_mchk : okdb.

Section P.
Variable pl : rt_plan.

Lemma OK_mexpect_file : forall fuel r q, OK _ (fun _ => True) (mexpect_file e z fuel r q).
Proof. intros fuel. induction fuel as [|fuel IH]; intros r q; cbn [mexpect_file]; okt. Qed.
#[local] Hint Resolve OK_mexpect_file : okdb.

Lemma OK_mexpect : forall fuel r q, OK _ (fun _ => True) (mexpect e z fuel r q).
Proof. intros. unfold mexpect. okt. Qed.
#[local] Hint Resolve OK_mexpect : okdb.

Lemma OK_minflate_call : forall fuel r, OK _ (fun _ => True) (minflate_call e z pl fuel r).
Proof. intros. unfold minflate_call. okt. Qed.
#[local] Hint Resolve OK_minflate_call : okdb.

Lemma OK_minflate_feed : forall fuel r rest stall last, OK _ (fun _ => True) (minflate_feed e z pl fuel r rest stall last).
Proof. intros fuel. induction fuel as [|fuel IH]; intros r rest stall last; cbn [minflate_feed]; okt. Qed.
#[local] Hint Resolve OK_minflate_feed : okdb.

Lemma OK_minflate_drain : forall fuel r stall, OK _ (fun _ => True) (minflate_drain e z pl fuel r stall).
Proof. intros fuel. induction fuel as [|fuel IH]; intros r stall; cbn [minflate_drain]; okt. Qed.
#[local] Hint Resolve OK_minflate_drain : okdb.

Lemma OK_mdloop : forall fuel r fl room stall, OK _ (fun _ => True) (mdloop e z pl fuel r fl room stall).
Proof. intros fuel. induction fuel as [|fuel IH]; intros r fl room stall; cbn [mdloop]; okt. Qed.
#[local] Hint Resolve OK_mdloop : okdb.

Lemma OK_mdeflate_step : forall fuel r p fl room, OK _ (fun _ => True) (mdeflate_step e z pl fuel r p fl room).
Proof. intros. unfold mdeflate_step. okt. Qed.
#[local] Hint Resolve OK_mdeflate_step : okdb.

Lemma OK_mstream_done : forall r total, OK _ (fun _ => True) (mstream_done e z r total).
Proof. intros. unfold mstream_done. okt. Qed.
#[local] Hint Resolve OK_mstream_done : okdb.

Lemma OK_mrun_init : OK _ (fun _ => True) (mrun_init e z pl).
Proof. unfold mrun_init. okt. Qed.
#[local] Hint Resolve OK_mrun_init : okdb.

Lemma OK_mrun_end : forall r finished, OK _ (fun _ => True) (mrun_end e z r finished).
Proof. intros. unfold mrun_end. okt. Qed.
#[local] Hint Resolve OK_mrun_end : okdb.

Lemma OK_moneshot : forall data, OK _ (fun _ => True) (moneshot e z pl data).
Proof. intros. unfold moneshot. okt. Qed.
#[local] Hint Resolve OK_moneshot : okdb.

Lemma OK_mmem_loop : forall fuel r data off dk finished,
  OK _ (fun _ => True) (mmem_loop e z pl fuel r data off dk finished).
Proof. intros fuel. induction fuel as [|fuel IH]; intros r data off dk finished; cbn [mmem_loop]; okt. Qed.
#[local] Hint Resolve OK_mmem_loop : okdb.

Lemma OK_mstream_mem : forall fuel data, OK _ (fun _ => True) (mstream_mem e z pl fuel data).
Proof. intros. unfold mstream_mem. okt. Qed.
#[local] Hint Resolve OK_mstream_mem : okdb.

Lemma OK_mfile_loop : forall fuel r fd1 rbuf total dk, OK _ (fun _ => True) (mfile_loop e z pl fuel r fd1 rbuf total dk).
Proof. intros fuel. induction fuel as [|fuel IH]; intros r fd1 rbuf total dk; cbn [mfile_loop]; okt. Qed.
#[local] Hint Resolve OK_mfile_loop : okdb.

Lemma OK_mfile_tail : forall r total, OK _ (fun _ => True) (mfile_tail e z r total).
Proof. intros. unfold mfile_tail. okt. Qed.
#[local] Hint Resolve OK_mfile_tail : okdb.

Lemma OK_mstream_file : forall fuel name, OK _ (fun _ => True) (mstream_file e z pl fuel name).
Proof. intros. unfold mstream_file. okt. Qed.
#[local] Hint Resolve OK_mstream_file : okdb.
End P.
#[local] Hint Resolve OK_moneshot OK_mstream_mem OK_mstream_file : okdb.

(** LLVMFuzzerTestOneInput's model returns 0 *)
Theorem OK_rt_fuzz_one : forall fuel d, OK _ (fun r => r = 0) (rt_fuzz_one e z fuel d).
Proof using M ptr e z OK OK_ret OK_bind OK_unr OK_abort OK_malloc OK_free OK_open OK_read OK_close OK_fstat OK_getcwd OK_dinit OK_dcall OK_dend OK_iinit OK_icall OK_iend OK_compress2 OK_uncompress2. intros. unfold rt_fuzz_one. okt. Qed.

End G.

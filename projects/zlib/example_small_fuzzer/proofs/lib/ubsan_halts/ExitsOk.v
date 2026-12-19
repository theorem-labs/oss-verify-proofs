(* SPDX-License-Identifier: MIT *)
(** * ubsan_halts.ExitsOk: every exit node of the UBSan program tree has status 0 or 2

    The halting tree of [ubsan_halts_any_exit] ([Spec.Prog.prog]) ends only in [NExit code] nodes, and only
    [Spec.Driver.exit_model] makes them, with the value [Spec.Driver.main_model] returns.  That value is 2 (the driver
    refused the input) or the harness status: [ZTarget.target_run] returns 2 or (if rc =? 0 then 0 else 1), where rc is
    the last return of [ZTarget.fuzz_one], the constant 0 on every branch; in counting mode the driver returns
    [Prog.alloc_count] = [mret 0].  So every [NExit] node carries 0 or 2.

    The proof is syntactic and covers every branch of the (INDUCTIVE) tree, reachable or not:
    - [tgood P Q t]: every node of [t] satisfies [P] and every leaf satisfies [Q];
    - [mgood P Q m]: [tgood] of [m s] for every state [s], [Q] on the value of every [Ok] leaf;
    - closure lemmas (ret, unreachable, bind, sys, loop) and one lemma per spec function;
    - the ZTarget functions are proved ONCE for any [ops] that meets the closure hypotheses of [GoodOps]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib Require MState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib Require MState Mem Exec ITree Nodes Decode.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.MState.PropExec OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.MState OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.Mem OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.Exec OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.ITree OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.Nodes OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.Decode.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.plain_halts_any_exit.Spec Require Import MallocCtrl.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import ZApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.plain_halts_any_exit.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import ZTarget.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Target Driver Prog.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation tbind := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib.ITree.bind.
Local Notation OKR := OSSVerify.Core.Shapes.Exits.ok_or_refused.

(** ** The node predicate: an exit node's masked status is 0 or 2 *)
Definition Pok (n : node) : Prop :=
  match n with
  | NExit c => In (bv_and (Z_to_bv 64 c) (Z_to_bv 64 255)) OKR
  | _ => True
  end.

Lemma Pok_exit0 : Pok (NExit 0).
Proof. cbn [Pok]. unfold OSSVerify.Core.Shapes.Exits.ok_or_refused. left. apply bv_eq. reflexivity. Qed.

Lemma Pok_exit2 : Pok (NExit 2).
Proof. cbn [Pok]. unfold OSSVerify.Core.Shapes.Exits.ok_or_refused. right. left. apply bv_eq. reflexivity. Qed.

(** ** [tgood]: every node and every leaf of a tree *)
Fixpoint tgood {R} (P : node -> Prop) (Q : R -> Prop) (t : itree node R) : Prop :=
  match t with
  | Ret r => Q r
  | Vis n k => P n /\ forall rsp, tgood P Q (k rsp)
  end.

Lemma tgood_mono : forall {R} P (Q Q' : R -> Prop) t, tgood P Q t -> (forall r, Q r -> Q' r) -> tgood P Q' t.
Proof.
  intros R P Q Q' t. induction t as [r|n k IH]; intros H HQ; cbn [tgood] in *.
  - apply HQ, H.
  - destruct H as [Hn Hk]. split; [exact Hn|]. intros rsp. apply IH; auto.
Qed.

Lemma tgood_bind : forall {A B} P (Q1 : A -> Prop) (Q2 : B -> Prop) (t : itree node A) (f : A -> itree node B),
  tgood P Q1 t -> (forall r, Q1 r -> tgood P Q2 (f r)) -> tgood P Q2 (tbind node t f).
Proof.
  intros A B P Q1 Q2 t f. revert f. induction t as [r|n k IH]; intros f Ht Hf; cbn [tbind tgood] in *.
  - apply Hf, Ht.
  - destruct Ht as [Hn Hk]. split; [exact Hn|]. intros rsp. apply IH; auto.
Qed.

Definition eQ {A} (Q : A -> Prop) : exc A -> Prop :=
  fun e => match e with Unr => True | Ok a => Q a end.

Lemma tgood_ebind : forall {A B} P (Q1 : A -> Prop) (Q2 : B -> Prop) (t : itree node (exc A)) (f : A -> itree node (exc B)),
  tgood P (eQ Q1) t -> (forall a, Q1 a -> tgood P (eQ Q2) (f a)) -> tgood P (eQ Q2) (ebind t f).
Proof.
  intros A B P Q1 Q2 t f Ht Hf. unfold ebind. eapply tgood_bind; [exact Ht|].
  intros [|a] Ha; cbn [eQ] in *; [exact I|]. apply Hf, Ha.
Qed.

(** The tree fact the halting proof needs, as a [tsafe] over the strengthened node predicate. *)
Lemma tsafe_and_tgood : forall {R} nsafe (Q : R -> Prop) (t : itree node R) mo,
  tsafe nstep nsafe t mo -> tgood Pok Q t -> tsafe nstep (fun n mo => nsafe n mo /\ Pok n) t mo.
Proof.
  intros R nsafe Q t. induction t as [r|n k IH]; intros mo Hs Hg; cbn [tsafe tgood] in *; [exact I|].
  destruct Hs as [Hn Hk]. destruct Hg as [Hp Hg]. split; [split; assumption|].
  intros rsp mo' evs Hst. apply IH; [exact (Hk _ _ _ Hst) | exact (Hg rsp)].
Qed.

(** ** [mgood]: a spec computation, from every state *)
Section MGood.
Context {St : Type}.
Variable P : node -> Prop.

Definition mgood {A} (Q : A -> Prop) (m : Monad.M St A) : Prop :=
  forall s, tgood P (eQ (fun p : A * St => Q (fst p))) (m s).

Lemma mgood_ret : forall {A} (Q : A -> Prop) a, Q a -> mgood Q (mret a).
Proof. intros A Q a H s. exact H. Qed.

Lemma mgood_unr : forall {A} (Q : A -> Prop), mgood Q (@munr St A).
Proof. intros A Q s. exact I. Qed.

Lemma mgood_get : forall (Q : St -> Prop), (forall s, Q s) -> mgood Q mget.
Proof. intros Q H s. apply H. Qed.

Lemma mgood_put : forall s', mgood (fun _ => True) (@mput St s').
Proof. intros s' s. exact I. Qed.

Lemma mgood_upd : forall f, mgood (fun _ => True) (@mupd St f).
Proof. intros f s. exact I. Qed.

Lemma mgood_sys : forall {A} n (dec : resp -> option A), P n -> mgood (fun _ => True) (@msys St A n dec).
Proof.
  intros A n dec Hn s. cbv beta delta [msys enode]. cbn [tgood]. split; [exact Hn|].
  intros rsp. destruct (dec rsp); exact I.
Qed.

Lemma mgood_mono : forall {A} (Q Q' : A -> Prop) m, mgood Q m -> (forall a, Q a -> Q' a) -> mgood Q' m.
Proof.
  intros A Q Q' m H HQ s. eapply tgood_mono; [exact (H s)|]. intros [|[a s']]; cbn [eQ fst]; auto.
Qed.

Lemma mgood_bind : forall {A B} (Q1 : A -> Prop) (Q : B -> Prop) (m : Monad.M St A) (f : A -> Monad.M St B),
  mgood Q1 m -> (forall a, Q1 a -> mgood Q (f a)) -> mgood Q (mbind m f).
Proof.
  intros A B Q1 Q m f Hm Hf s. unfold mbind.
  eapply tgood_ebind with (Q1 := fun p : A * St => Q1 (fst p)); [exact (Hm s)|].
  intros [a s'] Ha. exact (Hf a Ha s').
Qed.

Lemma mgood_bind_T : forall {A B} (Q : B -> Prop) (m : Monad.M St A) (f : A -> Monad.M St B),
  mgood (fun _ => True) m -> (forall a, mgood Q (f a)) -> mgood Q (mbind m f).
Proof. intros A B Q m f Hm Hf. eapply mgood_bind; [exact Hm|]. intros a _. apply Hf. Qed.

Lemma mgood_loop : forall {X R} (Q : R -> Prop) fuel (body : X -> Monad.M St (X + R)) x,
  (forall x, mgood (fun r => match r with inl _ => True | inr v => Q v end) (body x)) ->
  mgood Q (mloop fuel body x).
Proof.
  intros X R Q fuel. induction fuel as [|f IH]; intros body x Hb; cbn [mloop].
  - apply mgood_unr.
  - eapply mgood_bind; [exact (Hb x)|]. intros [x'|v] Hv.
    + apply IH, Hb.
    + apply mgood_ret, Hv.
Qed.

End MGood.

Create HintDb mgdb_u.

(** The generic step tactic.  A bind keeps only [True] about its intermediate value; a value that matters is
    carried by a lemma stated with its own [Q] and applied through the hint base [mgdb_u] or by hand. *)
Ltac mg_norm := cbv beta zeta.
Ltac mg_step :=
  match goal with
  | |- mgood _ _ _ => solve [eauto with mgdb_u]
  | |- mgood _ _ (mbind _ _) => apply mgood_bind_T; [|intro; mg_norm]
  | |- mgood _ _ (mret _) => apply mgood_ret; cbv beta; first [exact I | assumption | reflexivity | lia]
  | |- mgood _ _ munr => apply mgood_unr
  | |- mgood _ _ mget => apply mgood_get; intro; exact I
  | |- mgood _ _ (mput _) => apply mgood_put
  | |- mgood _ _ (mupd _) => apply mgood_upd
  | |- mgood _ _ (msys _ _) => apply mgood_sys; cbn [Pok]; exact I
  | |- mgood _ _ (mloop _ _ _) => apply mgood_loop; intro
  | |- mgood _ _ (let _ := _ in _) => mg_norm
  | |- mgood _ _ (if ?b then _ else _) => destruct b
  | |- mgood _ _ (match ?x with _ => _ end) => destruct x
  end.
Ltac mg := repeat mg_step.

(** ** The stdio model (Spec.Stdio): no exit node *)
Section Stdio.
Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

Lemma mg_upd_so : forall f, mgood Pok (fun _ => True) (upd_so get_so set_so f).
Proof. intros f. unfold upd_so. mg. Qed.
Local Hint Resolve mg_upd_so : mgdb_u.
Lemma mg_rd_so : mgood Pok (fun _ => True) (rd_so get_so).
Proof. unfold rd_so. mg. Qed.
Local Hint Resolve mg_rd_so : mgdb_u.
Lemma mg_stdio_writev : forall fd buf s, mgood Pok (fun _ => True) (@stdio_writev St fd buf s).
Proof. intros fd buf s. unfold stdio_writev. apply mgood_loop. intros iovs. unfold wv_body. mg. Qed.
Local Hint Resolve mg_stdio_writev : mgdb_u.
Lemma mg_stdout_stdio_write : forall s, mgood Pok (fun _ => True) (stdout_stdio_write get_so set_so s).
Proof. intros s. unfold stdout_stdio_write. mg. Qed.
Local Hint Resolve mg_stdout_stdio_write : mgdb_u.
Lemma mg_stdout_writefn : forall s, mgood Pok (fun _ => True) (stdout_writefn get_so set_so s).
Proof. intros s. unfold stdout_writefn. mg. Qed.
Local Hint Resolve mg_stdout_writefn : mgdb_u.
Lemma mg_stdout_towrite : mgood Pok (fun _ => True) (stdout_towrite get_so set_so).
Proof. unfold stdout_towrite. mg. Qed.
Local Hint Resolve mg_stdout_towrite : mgdb_u.
Lemma mg_stdout_fwritex : forall s, mgood Pok (fun _ => True) (stdout_fwritex get_so set_so s).
Proof. intros s. unfold stdout_fwritex. mg_norm. mg. Qed.
Local Hint Resolve mg_stdout_fwritex : mgdb_u.
Lemma mg_out_pieces : forall ps, mgood Pok (fun _ => True) (out_pieces get_so set_so ps).
Proof. intros ps. induction ps as [|p ps IH]; cbn [out_pieces]; mg. Qed.
Local Hint Resolve mg_out_pieces : mgdb_u.
Lemma mg_stdout_vprintf : forall ps, mgood Pok (fun _ => True) (stdout_vprintf get_so set_so ps).
Proof. intros ps. unfold stdout_vprintf. mg. Qed.
Lemma mg_stdout_exit_flush : mgood Pok (fun _ => True) (stdout_exit_flush get_so set_so).
Proof. unfold stdout_exit_flush. mg. Qed.
Lemma mg_stderr_pieces : forall ps buf, mgood Pok (fun _ => True) (@stderr_pieces St buf ps).
Proof. intros ps. induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; mg. Qed.
Local Hint Resolve mg_stderr_pieces : mgdb_u.
Lemma mg_stderr_fprintf : forall ps, mgood Pok (fun _ => True) (@stderr_fprintf St ps).
Proof. intros ps. unfold stderr_fprintf. mg. Qed.
Lemma mg_stderr_fwrite : forall s, mgood Pok (fun _ => True) (@stderr_fwrite St s).
Proof. intros s. unfold stderr_fwrite. mg. Qed.
End Stdio.
#[export] Hint Resolve mg_upd_so mg_rd_so mg_stdio_writev mg_stdout_stdio_write mg_stdout_writefn mg_stdout_towrite
  mg_stdout_fwritex mg_out_pieces mg_stdout_vprintf mg_stdout_exit_flush mg_stderr_pieces mg_stderr_fprintf
  mg_stderr_fwrite : mgdb_u.

(** ** ZTarget, once for any operations that keep [mgood] *)
(** The closure facts of an operations record, as ONE record, so that every ZTarget lemma below takes exactly one
    hypothesis (a list of section hypotheses would keep only the ones each proof happens to use). *)
Record good_ops {St ptr : Type} (ops : ZTarget.target_ops (Monad.M St) ptr) : Prop := {
  go_ret : forall A (Q : A -> Prop) a, Q a -> mgood Pok Q (ZTarget.ret ops a);
  go_bind : forall A B (Q1 : A -> Prop) (Q : B -> Prop) (m : Monad.M St A) (f : A -> Monad.M St B),
    mgood Pok Q1 m -> (forall a, Q1 a -> mgood Pok Q (f a)) -> mgood Pok Q (ZTarget.bind ops m f);
  go_unr : forall A (Q : A -> Prop), mgood Pok Q (ZTarget.unreachable ops (A:=A));
  go_malloc : forall n, mgood Pok (fun _ => True) (ZTarget.lib_malloc ops n);
  go_free : forall p, mgood Pok (fun _ => True) (ZTarget.lib_free ops p);
  go_err : forall bs, mgood Pok (fun _ => True) (ZTarget.out_stderr ops bs);
  go_out : forall bs, mgood Pok (fun _ => True) (ZTarget.out_stdout ops bs);
  go_msg : forall bs, mgood Pok (fun _ => True) (ZTarget.msg_store ops bs);
  go_errfw : forall bs, mgood Pok (fun _ => True) (ZTarget.out_stderr_fw ops bs)
}.

Section GoodOps.
Context {St ptr : Type}.
Variable ops : ZTarget.target_ops (Monad.M St) ptr.
Variable za : zapi.
Hypothesis G : good_ops ops.
Lemma Hret : forall A (Q : A -> Prop) a, Q a -> mgood Pok Q (ZTarget.ret ops a).
Proof. exact (@go_ret _ _ _ G). Qed.
Lemma Hbind_Q : forall A B (Q1 : A -> Prop) (Q : B -> Prop) (m : Monad.M St A) (f : A -> Monad.M St B),
  mgood Pok Q1 m -> (forall a, Q1 a -> mgood Pok Q (f a)) -> mgood Pok Q (ZTarget.bind ops m f).
Proof. exact (@go_bind _ _ _ G). Qed.
Lemma Hunr : forall A (Q : A -> Prop), mgood Pok Q (ZTarget.unreachable ops (A:=A)).
Proof. exact (@go_unr _ _ _ G). Qed.
Lemma Hmalloc : forall n, mgood Pok (fun _ => True) (ZTarget.lib_malloc ops n).
Proof. exact (@go_malloc _ _ _ G). Qed.
Lemma Hfree : forall p, mgood Pok (fun _ => True) (ZTarget.lib_free ops p).
Proof. exact (@go_free _ _ _ G). Qed.
Lemma Hout1 : forall bs, mgood Pok (fun _ => True) (ZTarget.out_stderr ops bs).
Proof. exact (@go_err _ _ _ G). Qed.
Lemma Hout2 : forall bs, mgood Pok (fun _ => True) (ZTarget.out_stdout ops bs).
Proof. exact (@go_out _ _ _ G). Qed.
Lemma Hout4 : forall bs, mgood Pok (fun _ => True) (ZTarget.out_stderr_fw ops bs).
Proof. exact (@go_errfw _ _ _ G). Qed.

Lemma Hbind : forall A B (Q : B -> Prop) (m : Monad.M St A) (f : A -> Monad.M St B),
  mgood Pok (fun _ => True) m -> (forall a, mgood Pok Q (f a)) -> mgood Pok Q (ZTarget.bind ops m f).
Proof. intros A B Q m f Hm Hf. eapply Hbind_Q; [exact Hm|]. intros a _. apply Hf. Qed.

Create HintDb ogdb_u.
Ltac og_step :=
  match goal with
  | |- mgood _ _ _ => solve [eauto with ogdb_u]
  | |- mgood _ _ (ZTarget.bind _ _ _) => apply Hbind; [|intro; mg_norm]
  | |- mgood _ _ (ZTarget.ret _ _) => apply Hret; cbv beta; first [exact I | assumption | reflexivity | lia]
  | |- mgood _ _ (ZTarget.unreachable _) => apply Hunr
  | |- mgood _ _ (ZTarget.lib_malloc _ _) => apply Hmalloc
  | |- mgood _ _ (ZTarget.lib_free _ _) => apply Hfree
  | |- mgood _ _ (ZTarget.out_stderr _ _) => apply Hout1
  | |- mgood _ _ (ZTarget.out_stdout _ _) => apply Hout2
  | |- mgood _ _ (ZTarget.out_stderr_fw _ _) => apply Hout4
  | |- mgood _ _ (let _ := _ in _) => mg_norm
  | |- mgood _ _ (if ?b then _ else _) => destruct b
  | |- mgood _ _ (match ?x with _ => _ end) => destruct x
  end.
Ltac og := repeat og_step.

Lemma og_deflate_init : mgood Pok (fun _ => True) (deflate_init ops za).
Proof. unfold deflate_init. og. Qed.
Local Hint Resolve og_deflate_init : ogdb_u.
Lemma og_deflate_end : forall blk, mgood Pok (fun _ => True) (deflate_end ops blk).
Proof. intros [[[[sp wp] pp] hp] bp]. unfold deflate_end. og. Qed.
Local Hint Resolve og_deflate_end : ogdb_u.
Lemma og_test_deflate : forall d8 cl, mgood Pok (fun _ => True) (test_deflate ops za d8 cl).
Proof. intros d8 cl. unfold test_deflate. og. Qed.
Local Hint Resolve og_test_deflate : ogdb_u.
Lemma og_iloop : forall fuel comprc size cl is uc w, mgood Pok (fun _ => True) (iloop ops za fuel comprc size cl is uc w).
Proof.
  intros fuel. induction fuel as [|f IH]; intros comprc size cl is uc w; cbn [iloop]; mg_norm; [og|].
  og. all: apply IH.
Qed.
Local Hint Resolve og_iloop : ogdb_u.
Lemma og_test_inflate : forall d8 comprc size cl, mgood Pok (fun _ => True) (test_inflate ops za d8 comprc size cl).
Proof. intros d8 comprc size cl. unfold test_inflate. og. Qed.
Local Hint Resolve og_test_inflate : ogdb_u.
Lemma og_fuzz_one : forall d, mgood Pok (fun z => z = 0) (fuzz_one ops za d).
Proof. intros d. unfold fuzz_one. mg_norm. og. Qed.
Lemma og_run_calls : forall d n, mgood Pok (fun z => z = 0) (run_calls ops za d n 0).
Proof.
  intros d n. induction n as [|n IH]; cbn [run_calls]; [og|].
  eapply Hbind_Q; [apply og_fuzz_one|]. intros rc' Hrc. cbv beta in Hrc. subst rc'.
  apply Hbind; [og|]. intros _. exact IH.
Qed.
Lemma og_target_run : forall d cfg, mgood Pok (fun z => z = 0 \/ z = 2) (ZTarget.target_run ops za d cfg).
Proof.
  intros d cfg. unfold ZTarget.target_run. mg_norm.
  apply Hbind; [og|]. intros a.
  destruct a as [owned|]; [|apply Hret; cbv beta; right; reflexivity].
  eapply Hbind_Q; [apply og_run_calls|]. intros rc Hrc. cbv beta in Hrc. subst rc.
  apply Hbind; [og|]. intros _. apply Hret. cbv beta. left. reflexivity.
Qed.
End GoodOps.

(** ** The UBSan program (Spec.Prog of the UBSan library), every branch *)
Section Prog.
Context {CE__ : Ceiling}.

Lemma mg_ev_step : forall e, mgood Pok (fun _ => True) (ev_step e).
Proof. intros e. destruct e; unfold ev_step; mg. Qed.
Local Hint Resolve mg_ev_step : mgdb_u.

Lemma mg_membed : forall {R} (t : stree ev Z R), mgood Pok (fun _ => True) (membed t).
Proof. intros R t. induction t as [r|e k IH]; cbn [membed]; mg. Qed.
Local Hint Resolve mg_membed : mgdb_u.

Lemma mg_raw_malloc : forall n, mgood Pok (fun _ => True) (raw_malloc n).
Proof. intros n. unfold raw_malloc. mg. Qed.
Local Hint Resolve mg_raw_malloc : mgdb_u.

Lemma mg_raw_free : forall p, mgood Pok (fun _ => True) (raw_free p).
Proof. intros p. unfold raw_free. mg. Qed.
Local Hint Resolve mg_raw_free : mgdb_u.

(** The plain program's operations record keeps [mgood]: each field by conversion to the [Spec.Prog] function. *)
Lemma good_target_ops : good_ops (Target.ops raw_malloc raw_free ps_so set_so_ps).
Proof.
  constructor.
  - intros A Q a H. exact (mgood_ret Pok Q a H).
  - intros A B Q1 Q m f Hm Hf. exact (mgood_bind Pok Q1 Q m f Hm Hf).
  - intros A Q. exact (mgood_unr Pok Q).
  - intros n. exact (mg_raw_malloc n).
  - intros [q|]; [exact (mg_raw_free q) | exact (mgood_ret Pok (fun _ => True) tt I)].
  - intros bs. cbn [ZTarget.out_stderr Target.ops]. eapply mg_stderr_fprintf; try exact ps_so; try exact set_so_ps.
  - intros bs. cbn [ZTarget.out_stdout Target.ops]. eapply mg_stdout_vprintf; try exact ps_so; try exact set_so_ps.
  - intros bs. exact (mgood_ret Pok (fun _ => True) tt I).
  - intros bs. cbn [ZTarget.out_stderr_fw Target.ops]. eapply mg_stderr_fwrite; try exact ps_so; try exact set_so_ps.
  (* the Stdio lemmas may carry the section's get_so / set_so as arguments their conclusion does not fix *)
  Unshelve. all: first [exact ps_so | exact set_so_ps].
Qed.

Lemma mg_run : forall cfg payload, mgood Pok (fun z => z = 0 \/ z = 2) (run cfg payload).
Proof.
  intros cfg payload. unfold run, Target.target_run.
  exact (og_target_run _ _ good_target_ops payload [cfg]).
Qed.

Lemma mg_diag : forall d, mgood Pok (fun _ => True) (io_diag io d).
Proof.
  intros d. unfold io, io_S. cbn [io_diag]. unfold s_diag.
  destruct d; first [eapply mg_stderr_fprintf | eapply mg_stderr_fwrite].
  Unshelve. all: first [exact ps_so | exact set_so_ps].
Qed.
Local Hint Resolve mg_diag : mgdb_u.

Lemma mg_read_all : forall rstage path, mgood Pok (fun _ => True) (read_all io raw_malloc raw_free rstage path).
Proof.
  intros rstage path. unfold read_all. mg_norm.
  repeat first [ progress mg
               | match goal with |- mgood _ _ (read_loop_body _ _ _ _ _ _ _) => unfold read_loop_body; mg_norm end ].
Qed.
Local Hint Resolve mg_read_all : mgdb_u.

(** The value the driver hands to [exit_model]: 0 or 2. *)
Lemma mg_main : forall rstage argv,
  mgood Pok (fun z => z = 0 \/ z = 2) (main_model io raw_malloc raw_free rstage alloc_init run alloc_count argv).
Proof.
  intros rstage argv. unfold main_model. mg_norm.
  (* the binds whose value reaches the exit status are taken first; every other step is [mg_step] *)
  let rec mm_step :=
    match goal with
    | |- mgood _ _ (mbind (run _ _) _) =>
        eapply mgood_bind; [apply mg_run|let H := fresh "Hst" in intros ? H; cbv beta in H; mg_norm]
    | |- mgood _ _ (mbind alloc_count _) =>
        eapply mgood_bind with (Q1 := fun n : Z => n = 0);
        [unfold alloc_count; apply mgood_ret; reflexivity
        |let H := fresh "Hn" in intros ? H; cbv beta in H; subst; cbn]
    | |- mgood _ _ (mbind (if _ then _ else _) _) =>
        eapply mgood_bind with (Q1 := fun z : Z => z = 0 \/ z = 2);
        [|let H := fresh "Hz" in intros ? H; cbv beta in H; mg_norm]
    | |- mgood _ _ (mbind (alloc_init _) _) =>
        apply mgood_bind_T; [unfold alloc_init; apply mgood_ret; exact I|intro; mg_norm]
    | _ => mg_step
    end in
  repeat mm_step.
Qed.

Lemma mg_exit_model : forall code, code = 0 \/ code = 2 -> mgood Pok (fun _ => True) (exit_model io code).
Proof.
  intros code Hc. unfold exit_model. apply mgood_bind_T; [unfold io, io_S; cbn [io_exit]; apply mg_stdout_exit_flush|].
  intros _ s. cbv beta delta [msys enode]. cbn [tgood]. split.
  - destruct Hc as [->| ->]; [exact Pok_exit0 | exact Pok_exit2].
  - intros rsp. destruct (dec_exit rsp); exact I.
Qed.

Lemma mg_prog_with : forall rstage argv, mgood Pok (fun _ => True) (prog_with rstage argv).
Proof.
  intros rstage argv. unfold prog_with.
  apply mgood_bind_T; [unfold startup; mg|]. intros _.
  eapply mgood_bind; [apply mg_main|]. intros code Hc. apply mg_exit_model, Hc.
Qed.

(** The tree the halting proof walks: every [NExit] node has status 0 or 2. *)
Theorem tgood_prog : forall segs rstage argv,
  tgood Pok (fun _ => True) (@prog CE__ segs rstage argv).
Proof.
  intros segs rstage argv. unfold prog.
  eapply tgood_mono with (Q := eQ (fun _ : unit => True)); [|intros; exact I].
  eapply tgood_ebind with (Q1 := fun p : Empty_set * PState => True).
  - exact (mg_prog_with rstage (argv_Z argv) (ps_init (reservedZ segs))).
  - intros [[] _].
Qed.
End Prog.

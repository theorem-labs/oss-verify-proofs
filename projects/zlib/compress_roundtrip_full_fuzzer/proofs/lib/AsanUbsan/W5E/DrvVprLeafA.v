(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5E/DrvVprLeafA.v from live W5D/DrvVprLeafA.v, md5                                  *)
(** * W5E.DrvVprLeafA — DRAFT r0 (      ,           ; the ASan driver walk (b), form (ii)).  NEW, in             

    MODEL-ONLY facts the driver's loop reads at the model's leaves (Lib/ITreeLeaf's [implM_reach]):
    - [mleaf]: a model program's reachable Ok leaf (result and state), with the bind / ret / sys / upd / loop rules;
    - [vpr_leaf]: the emit of "0\n" (Spec/Stdio's [stdout_vprintf ps_so set_so_ps pieces_emit_0]) moves the model's
      stdout from [so] to W5A's [emit0_next so] at every leaf, for [so] = stdout_init (the first emit: line-buffered,
      the "\n" piece flushes through writev, the TIOCGWINSZ       answers an error) or a buffered [so_lines k], k < 500
      (all pieces append).  VPR's implM post (DrvContractsA r4) keeps the model state abstract; the loop needs the
      stdout's shape for EXIT (exit_implA reads stdout_init or so_lines k, k < 500). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Exec ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes
  ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.ITreeLeaf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio Asan.Spec.Canon ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

(** ** 1. Leaves of a model program *)
Section Leaf.
Context {St : Type}.

Definition mleaf {A} (c : @M St A) (s : St) (a : A) (s' : St) : Prop := tleaf (c s) (Ok (a, s')).

Lemma tleaf_bind' {A B} (t : itree node A) (f : A -> itree node B) r :
  tleaf (ITree.bind _ t f) r -> exists x, tleaf t x /\ tleaf (f x) r.
Proof.
  induction t as [a|n k IH|k IH]; cbn; intros H.
  - exists a. split; [reflexivity| exact H].
  - destruct H as [rsp H]. destruct (IH rsp H) as (x & Hx & Hf). exists x. split; [exists rsp; exact Hx| exact Hf].
  - destruct H as [bs H]. destruct (IH bs H) as (x & Hx & Hf). exists x. split; [exists bs; exact Hx| exact Hf].
Qed.

Lemma mleaf_bind {A B} (c : @M St A) (f : A -> @M St B) s b s' :
  mleaf (mbind c f) s b s' -> exists a s1, mleaf c s a s1 /\ mleaf (f a) s1 b s'.
Proof.
  unfold mleaf, mbind, ebind. intros H. destruct (tleaf_bind' _ _ _ H) as (x & Hx & Hf).
  destruct x as [|[a s1]]; [cbn in Hf; discriminate Hf|]. exists a, s1. split; [exact Hx| exact Hf].
Qed.

Lemma mleaf_ret {A} (a : A) s b s' : mleaf (mret a) s b s' -> b = a /\ s' = s.
Proof. unfold mleaf, mret. cbn. intros H. inversion H. auto. Qed.

Lemma mleaf_munr {A} s (b : A) s' : mleaf munr s b s' -> False.
Proof. unfold mleaf, munr. cbn. intros H. discriminate H. Qed.

Lemma mleaf_mupd (f : St -> St) s u s' : mleaf (mupd f) s u s' -> s' = f s.
Proof. unfold mleaf, mupd. cbn. intros H. inversion H. reflexivity. Qed.

Lemma mleaf_mget s a s' : mleaf mget s a s' -> a = s /\ s' = s.
Proof. unfold mleaf, mget. cbn. intros H. inversion H. auto. Qed.

Lemma mleaf_msys {A} n (dec : resp -> option A) s a s' : mleaf (msys n dec) s a s' -> s' = s.
Proof.
  unfold mleaf, msys, enode. cbn. intros [rsp H]. destruct (dec rsp); cbn in H; [| discriminate H].
  inversion H. reflexivity.
Qed.

Lemma mleaf_mloop_pres {X R} (body : X -> @M St (X + R)) :
  (forall x s y s', mleaf (body x) s y s' -> s' = s) ->
  forall fuel x s r s', mleaf (mloop fuel body x) s r s' -> s' = s.
Proof.
  intros HB fuel. induction fuel as [|fuel IH]; intros x s r s' H; cbn [mloop] in H.
  - exact (False_ind _ (mleaf_munr _ _ _ H)).
  - apply mleaf_bind in H as (y & s1 & H1 & H2). apply HB in H1. subst s1.
    destruct y as [x'|r']; [exact (IH _ _ _ _ H2)| exact (proj2 (mleaf_ret _ _ _ _ H2))].
Qed.
End Leaf.

(** [mlb H L s1]: split the leaf [H] of a bind into the first part's leaf [L] (reaching state [s1]) and the rest *)
Local Ltac mlb H L s1 := let a := fresh "a" in
  apply mleaf_bind in H; destruct H as (a & s1 & L & H); cbv beta in H.

Local Ltac zl := unfold zlength in *; repeat rewrite length_app; cbn [length] in *; lia.

(** the record projections of Prog's state and of the stdout state, and the stdout setter *)
Local Ltac psr_in H := cbn [ps_m ps_brk ps_fa ps_so set_so_ps so_active so_buf so_lbf_nl so_first] in H.

(** ** 2. The stdout model at Prog's state *)
Lemma upd_so_leaf : forall (f : stdout_st -> stdout_st) s u s',
  mleaf (upd_so ps_so set_so_ps f) s u s' -> s' = set_so_ps (f (ps_so s)) s.
Proof. intros f s u s' H. unfold upd_so in H. exact (mleaf_mupd _ _ _ _ H). Qed.

Lemma rd_so_leaf : forall s so s', mleaf (rd_so ps_so) s so s' -> so = ps_so s /\ s' = s.
Proof.
  intros s so s' H. unfold rd_so in H. mlb H L1 s1. apply mleaf_mget in L1 as [-> ->]. apply mleaf_ret in H as [-> ->]. auto.
Qed.

Lemma writev_leaf : forall fd buf str s u s', mleaf (stdio_writev fd buf str : @M PState unit) s u s' -> s' = s.
Proof.
  intros fd buf str s u s' H. unfold stdio_writev in H. revert H. apply mleaf_mloop_pres.
  intros x s0 y s1 H. unfold wv_body in H. mlb H L1 s2. apply mleaf_msys in L1. subst.
  lazymatch type of H with context [if ?c then _ else _] => destruct c end; apply mleaf_ret in H as [_ ->]; reflexivity.
Qed.

(** a piece that appends: the buffer has room, and either full buffering or no newline in the piece *)
Lemma fwritex_app : forall p mm b fa buf lbf first u s',
  mleaf (stdout_fwritex ps_so set_so_ps p) (mkPS mm b fa (mkStdout true buf lbf first)) u s' ->
  (lbf = false \/ after_last_nl p = 0) -> zlength buf + zlength p <= 1024 ->
  s' = mkPS mm b fa (mkStdout true (buf ++ p) lbf first).
Proof.
  intros p mm b fa buf lbf first u s' H HN HZ. unfold stdout_fwritex, stdout_towrite in H.
  mlb H L1 s1. apply upd_so_leaf in L1. psr_in L1. subst s1.
  mlb H L2 s2. apply rd_so_leaf in L2 as [-> ->]. psr_in H.
  rewrite (proj2 (Z.ltb_ge (STDOUT_BUFSIZ - zlength buf) (zlength p))) in H by (unfold STDOUT_BUFSIZ; lia).
  destruct lbf.
  - destruct HN as [HN|HN]; [discriminate HN|]. cbv zeta in H. rewrite HN in H.
    replace (0 <? 0) with false in H by reflexivity. cbv iota in H.
    mlb H L3 s3. apply mleaf_ret in L3 as [_ ->]. apply upd_so_leaf in H. subst s'. reflexivity.
  - cbv iota in H. apply upd_so_leaf in H. subst s'. reflexivity.
Qed.

(** the first write: the TIOCGWINSZ       (an error answer: not a terminal, so full buffering), then writev *)
Lemma writefn_first : forall str mm b fa act buf lbf u s',
  mleaf (stdout_writefn ps_so set_so_ps str) (mkPS mm b fa (mkStdout act buf lbf true)) u s' ->
  s' = mkPS mm b fa (mkStdout true [] false false).
Proof.
  intros str mm b fa act buf lbf u s' H. unfold stdout_writefn in H.
  mlb H L1 s1. apply rd_so_leaf in L1 as [-> ->]. psr_in H.
  mlb H L2 s2. mlb L2 L3 s3. apply upd_so_leaf in L3. psr_in L3. subst s3.
  mlb L2 L4 s4. apply mleaf_msys in L4. subst s4.
  lazymatch type of L2 with mleaf _ _ _ _ =>
    match goal with r : sret |- _ => destruct r as [e|v] end end.
  - apply upd_so_leaf in L2. psr_in L2. subst s2.
    unfold stdout_stdio_write in H.
    mlb H L5 s5. apply rd_so_leaf in L5 as [-> ->].
    mlb H L6 s6. apply writev_leaf in L6. subst s6.
    apply upd_so_leaf in H. subst s'. reflexivity.
  - exact (False_ind _ (mleaf_munr _ _ _ L2)).
Qed.

(** the "\n" piece on a line-buffered, never-written stdout: the line goes out, the buffer empties *)
Lemma fwritex_flush_first : forall mm b fa buf u s',
  mleaf (stdout_fwritex ps_so set_so_ps [10]) (mkPS mm b fa (mkStdout true buf true true)) u s' ->
  zlength buf + 1 <= 1024 -> s' = mkPS mm b fa (mkStdout true [] false false).
Proof.
  intros mm b fa buf u s' H HZ. unfold stdout_fwritex, stdout_towrite in H.
  mlb H L1 s1. apply upd_so_leaf in L1. psr_in L1. subst s1.
  mlb H L2 s2. apply rd_so_leaf in L2 as [-> ->]. psr_in H.
  rewrite (proj2 (Z.ltb_ge (STDOUT_BUFSIZ - zlength buf) (zlength [10]))) in H by (unfold STDOUT_BUFSIZ; zl).
  cbv zeta in H. replace (after_last_nl [10]) with 1 in H by reflexivity.
  replace (0 <? 1) with true in H by reflexivity. cbv iota in H.
  mlb H L3 s3. apply writefn_first in L3. subst s3.
  apply upd_so_leaf in H. subst s'. reflexivity.
Qed.

Lemma zlength_zeros_out' : forall k, zlength (zeros_out k) = 2 * Z.of_nat k.
Proof.
  intros k. unfold zlength, zeros_out. induction k as [|k IH]; [reflexivity|].
  change (concat (repeat [48; 10] (S k))) with ([48; 10] ++ concat (repeat [48; 10] k)).
  rewrite length_app, Nat2Z.inj_add, IH. cbn [length]. lia.
Qed.

Lemma zeros_out_snoc' : forall k, zeros_out k ++ [48; 10] = zeros_out (S k).
Proof.
  intros k. unfold zeros_out. induction k as [|k IH]; [reflexivity|].
  change (concat (repeat [48; 10] (S k))) with ([48; 10] ++ concat (repeat [48; 10] k)).
  change (concat (repeat [48; 10] (S (S k)))) with ([48; 10] ++ concat (repeat [48; 10] (S k))).
  rewrite <- app_assoc, IH. reflexivity.
Qed.

Lemma emit0_next_init : emit0_next stdout_init = so_lines 0.
Proof. reflexivity. Qed.

Lemma emit0_next_lines' : forall k, emit0_next (so_lines k) = so_lines (S k).
Proof. intros k. unfold emit0_next, so_lines. cbn [so_first so_buf]. rewrite zeros_out_snoc'. reflexivity. Qed.

(** ** 3. The emit of "0\n" *)
Lemma vpr_init_leaf : forall s u s', ps_so s = stdout_init ->
  mleaf (stdout_vprintf ps_so set_so_ps pieces_emit_0) s u s' -> ps_so s' = so_lines 0.
Proof.
  intros [mm b fa so] u s' HS H. cbn [ps_so] in HS. subst so.
  unfold stdout_vprintf, pieces_emit_0, stdout_towrite in H. cbn [out_pieces] in H.
  mlb H L1 s1. apply upd_so_leaf in L1. cbn in L1. subst s1.
  mlb H L2 s2. pose proof (fwritex_app _ _ _ _ _ _ _ _ _ L2 (or_intror eq_refl) ltac:(zl)) as E2. subst s2.
  mlb H L3 s3. pose proof (fwritex_app _ _ _ _ _ _ _ _ _ L3 (or_intror eq_refl) ltac:(zl)) as E3. subst s3.
  mlb H L4 s4. pose proof (fwritex_app _ _ _ _ _ _ _ _ _ L4 (or_intror eq_refl) ltac:(zl)) as E4. subst s4.
  mlb H L5 s5. pose proof (fwritex_app _ _ _ _ _ _ _ _ _ L5 (or_intror eq_refl) ltac:(zl)) as E5. subst s5.
  mlb H L6 s6. pose proof (fwritex_flush_first _ _ _ _ _ _ L6 ltac:(zl)) as E6. subst s6.
  apply mleaf_ret in H as [_ ->]. reflexivity.
Qed.

Lemma vpr_lines_leaf : forall s u s' k, (k < 500)%nat -> ps_so s = so_lines k ->
  mleaf (stdout_vprintf ps_so set_so_ps pieces_emit_0) s u s' -> ps_so s' = so_lines (S k).
Proof.
  intros [mm b fa so] u s' k Hk HS H. cbn [ps_so] in HS. subst so. unfold so_lines in *.
  pose proof (zlength_zeros_out' k) as ZL.
  unfold stdout_vprintf, pieces_emit_0, stdout_towrite in H. cbn [out_pieces] in H.
  mlb H L1 s1. apply upd_so_leaf in L1. psr_in L1. subst s1.
  mlb H L2 s2. pose proof (fwritex_app _ _ _ _ _ _ _ _ _ L2 (or_introl eq_refl) ltac:(zl)) as E2. subst s2.
  mlb H L3 s3. pose proof (fwritex_app _ _ _ _ _ _ _ _ _ L3 (or_introl eq_refl) ltac:(zl)) as E3. subst s3.
  mlb H L4 s4. pose proof (fwritex_app _ _ _ _ _ _ _ _ _ L4 (or_introl eq_refl) ltac:(zl)) as E4. subst s4.
  mlb H L5 s5. pose proof (fwritex_app _ _ _ _ _ _ _ _ _ L5 (or_introl eq_refl) ltac:(zl)) as E5. subst s5.
  mlb H L6 s6. pose proof (fwritex_app _ _ _ _ _ _ _ _ _ L6 (or_introl eq_refl) ltac:(zl)) as E6. subst s6.
  apply mleaf_ret in H as [_ ->]. cbn [ps_so].
  rewrite !app_nil_r, <- app_assoc. cbn [app]. rewrite zeros_out_snoc'. reflexivity.
Qed.

Theorem vpr_leaf : forall s u s', (ps_so s = stdout_init \/ exists k, (k < 500)%nat /\ ps_so s = so_lines k) ->
  mleaf (stdout_vprintf ps_so set_so_ps pieces_emit_0) s u s' -> ps_so s' = emit0_next (ps_so s).
Proof.
  intros s u s' [HS|(k & Hk & HS)] H.
  - rewrite (vpr_init_leaf s u s' HS H), HS. reflexivity.
  - rewrite (vpr_lines_leaf s u s' k Hk HS H), HS. symmetry. apply emit0_next_lines'.
Qed.

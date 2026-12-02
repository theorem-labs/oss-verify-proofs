(* SPDX-License-Identifier: MIT *)
(** * GzR.PRead — gz_read's contract on the read handle's paths

    [GzReadContracts.gz_read_stmt] on gzio's 1.4 image, from the segments of [GzR.RRead], memcpy's machine contract
    ([P.F_memcpy.memcpy_spec]), gz_fetch's contract ([GzReadContracts.gz_fetch_stmt], proved in [GzR.PFetch]),
    gz_error's ([GzContracts.gz_error_stmt]) and gz_decomp's ([GzR.PDecomp.gz_decomp_stmt]).  Under the empty-read
    invariant ([gz_er]: how LOOK or GZIP, [avail_in = 0]) the COPY arm never runs; bytes pushed back by gzungetc are
    copied out by memcpy, a pending skip is skipped first; at the end of the input inside a gzip member 1.4 records
    "unexpected end of file"; for GZIP and a large len gz_decomp writes the caller's buffer directly (nothing, on the
    empty file).
    Beyond [env_laws] and the section hypotheses of [GzR.PLook], [GzEnvLaws.client_laws]: a call keeps the caller's
    own memory and that memory is not free stack (memcpy writes the caller's buffer before later calls). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import F_memcpy.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzRFrame RLook RDecomp14 RFetch RRead PAvail
  PDecomp PFetch.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(* ------------------------------------------------------------------------- *)
(* Byte ranges                                                               *)
(* ------------------------------------------------------------------------- *)

Lemma pr_bytes_sub : forall (m : mem) a (l : list byte) off k,
  bytes_at psegs m a l -> 0 <= off -> 0 <= k -> off + k <= Z.of_nat (length l) ->
  bytes_at psegs m (a + off) (firstn (Z.to_nat k) (skipn (Z.to_nat off) l)).
Proof.
  intros m a l off k H Ho Hk Hl.
  rewrite <- (firstn_skipn (Z.to_nat off) l) in H. apply bytes_at_app in H. destruct H as [_ H].
  rewrite length_firstn in H. replace (Z.of_nat (Nat.min (Z.to_nat off) (length l))) with off in H by lia.
  rewrite <- (firstn_skipn (Z.to_nat k) (skipn (Z.to_nat off) l)) in H. apply bytes_at_app in H. exact (proj1 H).
Qed.

Lemma pr_wr_at_split : forall (m : mem) a n k, wr_at psegs m a n -> 0 <= k <= n ->
  wr_at psegs m a k /\ wr_at psegs m (a + k) (n - k).
Proof.
  intros m a n k (H0 & H1 & H) Hk. split.
  - split; [lia|]. split; [lia|]. intros i Hi. apply H. lia.
  - split; [lia|]. split; [lia|]. intros i Hi. replace (a + k + i) with (a + (k + i)) by lia. apply H. lia.
Qed.

(** The first [k] bytes of an array as a cell for memcpy, and the rest. *)
Lemma pr_u8arr_split : forall (m : mem) a (l : list byte) k, u8arr psegs m a l -> 0 <= k <= Z.of_nat (length l) ->
  rw_cells psegs m a [CB (Z.to_nat k) (firstn (Z.to_nat k) l)] /\ u8arr psegs m (a + k) (skipn (Z.to_nat k) l).
Proof.
  intros m a l k [Hb Hw] Hk.
  rewrite <- (firstn_skipn (Z.to_nat k) l) in Hb. apply bytes_at_app in Hb. destruct Hb as [Hb1 Hb2].
  rewrite length_firstn in Hb2. replace (Z.of_nat (Nat.min (Z.to_nat k) (length l))) with k in Hb2 by lia.
  destruct (pr_wr_at_split m a _ k Hw Hk) as [Hw1 Hw2].
  split.
  - replace (Z.to_nat k) with (length (firstn (Z.to_nat k) l)) at 1 by (rewrite length_firstn; lia).
    apply rw_cells_of_u8arr. split; [exact Hb1|]. rewrite length_firstn. replace (Z.of_nat _) with k by lia.
    exact Hw1.
  - split; [exact Hb2|]. rewrite length_skipn. replace (Z.of_nat (length l - Z.to_nat k)) with (Z.of_nat (length l) - k)
      by lia. exact Hw2.
Qed.

Lemma pr_wr_at_app : forall (m : mem) a n1 n2, 0 <= n1 -> 0 <= n2 -> wr_at psegs m a n1 -> wr_at psegs m (a + n1) n2 ->
  wr_at psegs m a (n1 + n2).
Proof.
  intros m a n1 n2 H1 H2 (Ha & Hb & Hc) (Ha' & Hb' & Hc'). split; [lia|]. split; [lia|].
  intros i Hi. destruct (Z_lt_le_dec i n1) as [L|L]; [apply Hc; lia|].
  replace (a + i) with (a + n1 + (i - n1)) by lia. apply Hc'. lia.
Qed.

Lemma pr_u8arr_app : forall (m : mem) a (l1 l2 : list byte), u8arr psegs m a l1 ->
  u8arr psegs m (a + Z.of_nat (length l1)) l2 -> u8arr psegs m a (l1 ++ l2).
Proof.
  intros m a l1 l2 [B1 W1] [B2 W2]. split.
  - apply bytes_at_app. split; assumption.
  - rewrite length_app, Nat2Z.inj_add. apply pr_wr_at_app; [lia| lia| exact W1| exact W2].
Qed.

Lemma pr_u8arr_nil : forall (m : mem) a, 0 <= a <= 2 ^ 64 -> u8arr psegs m a [].
Proof.
  intros m a H. split; [apply bytes_at_nil; exact H|]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
Qed.

Lemma pr_zlen_app : forall (l1 l2 : list Z), zlen (l1 ++ l2) = zlen l1 + zlen l2.
Proof. intros l1 l2. unfold zlen. rewrite length_app. lia. Qed.

Lemma pr_lsub_len : forall (l : list Z) off k, 0 <= off -> 0 <= k -> off + k <= zlen l -> zlen (lsub l off k) = k.
Proof. intros l off k H1 H2 H3. unfold lsub, zlen in *. rewrite length_firstn, length_skipn. lia. Qed.

(* ------------------------------------------------------------------------- *)
(* The handles                                                               *)
(* ------------------------------------------------------------------------- *)

Section Handles.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.

Ltac pr_rec g :=
  destruct g as [gself [gh gn gp] gmode gfd gpath gsize gwant gin gout gdirect gjunk ghow gagain gstart geof gpast glevel
                 gstrategy greset gskip gseek gerr gmsg [gsrc gain gnout gaout gz]];
  cbn [set_pos set_have set_xnext set_x set_seek set_skip set_skip14 set_past set_aout set_strm g_self g_x g_mode g_fd
       g_path g_size g_want g_in g_out g_direct g_junk g_how g_again g_start g_eof g_past g_level g_strategy g_reset
       g_skip g_seek g_err g_msg g_strm s_src s_ain s_nout s_aout s_z x_have x_next x_pos] in *.

(** A copy of [k] bytes out of [out] (gz_read's copy arm). *)
Definition pr_upd (g : G) (k : Z) : G :=
  set_pos (x_pos (g_x g) + k) (set_have (x_have (g_x g) - k) (set_xnext (x_next (g_x g) + k) g)).

(** A skip of [k] bytes out of [out] (1.4's gz_skip_have). *)
Definition ps_upd (g : G) (k : Z) : G :=
  set_skip14 (g_skip g - k)
    (set_pos (x_pos (g_x g) + k) (set_xnext (x_next (g_x g) + k) (set_have (x_have (g_x g) - k) g))).

Lemma pr_skip_have_eq : forall g : G, gz_skip_have g = ps_upd g (Z.min (g_skip g) (x_have (g_x g))).
Proof.
  intros g. unfold gz_skip_have, ps_upd.
  replace (if x_have (g_x g) >? g_skip g then g_skip g else x_have (g_x g)) with (Z.min (g_skip g) (x_have (g_x g)))
    by (destruct (Z.gtb_spec (x_have (g_x g)) (g_skip g)); lia).
  reflexivity.
Qed.

(** The end of the input in the skip loop: past = 1, skip = 0. *)
Definition ps_end (g : G) : G := set_past 1 (set_skip14 0 g).

Lemma pr_upd_ok : forall (g : G) k, gz_ok g -> (x_have (g_x g) <> 0 -> x_next (g_x g) + x_have (g_x g) = 2 * g_size g) ->
  0 < k <= x_have (g_x g) -> x_pos (g_x g) + k <= POS_MAX -> gz_ok (pr_upd g k).
Proof.
  intros g k H Hhv Hk Hp. specialize (Hhv ltac:(lia)).
  unfold gz_ok, pr_upd in *. pr_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
  refine (conj _ (conj _ (conj _ (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))); unfold POS_MAX in *; lia.
Qed.

Lemma pr_upd_er : forall (g : G) k, gz_er (Some g) -> g_mode g = GZ_READ -> 0 < k <= x_have (g_x g) ->
  gz_er (Some (pr_upd g k)).
Proof.
  intros g k H Hm Hk g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
  clear H. unfold pr_upd. pr_rec g.
  specialize (H5 ltac:(lia)).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj _ (conj H6 (conj H7 (conj H8 (conj H9
         (conj H10 (conj H11 (conj H12 (conj H13 (conj H14 H15)))))))))))))). intros _. lia.
Qed.

Lemma pr_upd_fields : forall (g : G) k inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  0 < k <= x_have (g_x g) ->
  gz_fields addr (pr_upd g k) inp outp (nxt + k) start skip ni no how eof past rst ao.
Proof.
  intros g k inp outp nxt start skip ni no how eof past rst ao H Hm Hk.
  unfold gz_fields, out_live, comp_live, pr_upd in *. pr_rec g.
  destruct H as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  refine (conj F1 (conj F2 (conj _ (conj F4 (conj F5 (conj F6 (conj F7 (conj F8 F9)))))))).
  intros Hol _. rewrite (F3 Hol (fun _ => ltac:(lia))). lia.
Qed.

Lemma ps_upd_ok : forall (g : G) k, gz_ok g -> (x_have (g_x g) <> 0 -> x_next (g_x g) + x_have (g_x g) = 2 * g_size g) ->
  0 < k <= x_have (g_x g) -> k <= g_skip g -> x_pos (g_x g) + k <= POS_MAX -> gz_ok (ps_upd g k).
Proof.
  intros g k H Hhv Hk Hks Hp. specialize (Hhv ltac:(lia)).
  unfold gz_ok, ps_upd in *. pr_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
  refine (conj _ (conj _ (conj _ (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj _ (conj _ (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))); unfold POS_MAX in *;
    first [lia | reflexivity].
Qed.

Lemma ps_upd_er : forall (g : G) k, gz_er (Some g) -> g_mode g = GZ_READ -> 0 < k <= x_have (g_x g) ->
  gz_er (Some (ps_upd g k)).
Proof.
  intros g k H Hm Hk g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
  clear H. unfold ps_upd. pr_rec g.
  specialize (H5 ltac:(lia)).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj _ (conj H6 (conj H7 (conj H8 (conj H9
         (conj H10 (conj H11 (conj H12 (conj H13 (conj H14 H15)))))))))))))). intros _. lia.
Qed.

Lemma ps_upd_fields : forall (g : G) k inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  0 < k <= x_have (g_x g) ->
  gz_fields addr (ps_upd g k) inp outp (nxt + k) start (skip - k) ni no how eof past rst ao.
Proof.
  intros g k inp outp nxt start skip ni no how eof past rst ao H Hm Hk.
  unfold gz_fields, out_live, comp_live, ps_upd in *. pr_rec g.
  destruct H as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  refine (conj F1 (conj F2 (conj _ (conj F4 (conj F5 (conj _ (conj F7 (conj F8 F9)))))))).
  - intros Hol _. rewrite (F3 Hol (fun _ => ltac:(lia))). lia.
  - rewrite F6. reflexivity.
Qed.

Lemma ps_end_ok : forall g : G, gz_ok g -> gz_ok (ps_end g).
Proof.
  intros g H. unfold gz_ok, ps_end, out_live, in_int in *. pr_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj _ (conj H13 (conj H14 (conj H15 (conj _ (conj _ (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))); first [lia | reflexivity].
Qed.

Lemma ps_end_er : forall g : G, gz_er (Some g) -> gz_er (Some (ps_end g)).
Proof. intros g H g1 E Hm. injection E as <-. unfold ps_end in *. pr_rec g. exact (H _ eq_refl Hm). Qed.

Lemma ps_end_fields : forall (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (ps_end g) inp outp nxt start 0 ni no how eof 1 rst ao.
Proof.
  intros g inp outp nxt start skip ni no how eof past rst ao H Hm.
  unfold gz_fields, out_live, comp_live, ps_end in *. pr_rec g.
  destruct H as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  refine (conj F1 (conj F2 (conj F3 (conj _ (conj _ (conj eq_refl (conj F7 (conj F8 F9)))))))).
  - intros Hm'. destruct (F4 Hm') as (E1 & E2 & E3 & _). exact (conj E1 (conj E2 (conj E3 eq_refl))).
  - intros Hm'. exfalso. exact (Hm' Hm).
Qed.

Lemma pr_past_ok : forall g : G, gz_ok g -> gz_ok (set_past 1 g).
Proof.
  intros g H. unfold gz_ok, out_live, in_int in *. pr_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj _ (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))); lia.
Qed.

Lemma pr_past_er : forall g : G, gz_er (Some g) -> gz_er (Some (set_past 1 g)).
Proof. intros g H g1 E Hm. injection E as <-. pr_rec g. exact (H _ eq_refl Hm). Qed.

Lemma pr_past_fields : forall (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (set_past 1 g) inp outp nxt start skip ni no how eof 1 rst ao.
Proof.
  intros g inp outp nxt start skip ni no how eof past rst ao H Hm.
  unfold gz_fields, out_live, comp_live in *. pr_rec g.
  destruct H as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  refine (conj F1 (conj F2 (conj F3 (conj _ (conj _ (conj F6 (conj F7 (conj F8 F9)))))))).
  - intros Hm'. destruct (F4 Hm') as (E1 & E2 & E3 & _). exact (conj E1 (conj E2 (conj E3 eq_refl))).
  - intros Hm'. exfalso. exact (Hm' Hm).
Qed.

(** gz_read's direct GZIP arm: avail_out = the caller's count (next_out the caller's buffer). *)
Lemma pr_aout_ok : forall (g : G) k, gz_ok g -> g_mode g = GZ_READ -> 0 <= k < 2 ^ 32 -> gz_ok (set_aout k g).
Proof.
  intros g k H Hm Hk. unfold gz_ok in *. pr_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj _
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))).
  split; [exact Hk| intros N; exfalso; exact (N Hm)].
Qed.

Lemma pr_aout_er : forall (g : G) k, gz_er (Some g) -> gz_er (Some (set_aout k g)).
Proof. intros g k H g1 E Hm. injection E as <-. pr_rec g. exact (H _ eq_refl Hm). Qed.

Lemma pr_aout_fields : forall (g : G) k inp outp nxt start skip ni no how eof past rst ao no' ao',
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (set_aout k g) inp outp nxt start skip ni no' how eof past rst ao'.
Proof.
  intros g k inp outp nxt start skip ni no how eof past rst ao no' ao' (H1 & H2 & H3 & H4 & H5 & H6 & H7 & _ & H9) Hm.
  unfold gz_fields, out_live, comp_live in *. pr_rec g.
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj _ H9)))))))).
  intros (_ & Hc & _). exfalso. rewrite Hm in Hc. unfold GZ_READ, GZ_WRITE in Hc. lia.
Qed.

(** After gz_decomp produced nothing: x.have stays 0, so gz_read's x.have = 0 / x.pos += 0 change nothing. *)
Lemma pr_dec0 : forall g : G, x_have (g_x g) = 0 -> set_pos (x_pos (g_x g) + x_have (g_x g)) (set_have 0 g) = g.
Proof.
  intros g H. pr_rec g. subst gh. rewrite Z.add_0_r. reflexivity.
Qed.

End Handles.

(* ------------------------------------------------------------------------- *)
(* The model                                                                 *)
(* ------------------------------------------------------------------------- *)

Section ReadS.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Hypothesis Hs128 : 128 <= stack_of FGz_read.
Hypothesis Hsf : 112 + stack_of FGz_fetch <= stack_of FGz_read.
Hypothesis Hse : 112 + stack_of FGz_error <= stack_of FGz_read.
Hypothesis Hsd : 112 + stack_of FGz_decomp <= stack_of FGz_read.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> 0x60000 <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis zrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d.
Hypothesis zri_keeps : forall m m' S i, zri m S i ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
(** A call keeps the caller's own memory ([GzEnvLaws.client_laws]): [client] survives the call's state change,
    the call writes none of it outside its client footprint, and that memory is not free stack. *)
Hypothesis CLAWS : client_laws env frame client.
Hypothesis FETCHC :
  gz_fetch_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Hypothesis ERR : gz_error_stmt psegs gops gzio_pc stack_of addr env frame.
Hypothesis DECOMP :
  gz_decomp_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof.

Lemma client_frame : forall c s s' m m' sp X E n, frame c s s' m m' sp X -> client c s sp E n -> client c s' sp E n.
Proof. exact (proj1 CLAWS). Qed.

Lemma client_keep : forall c s s' m m' sp X E n (x : word), frame c s s' m m' sp X -> client c s sp E n ->
  E <= bv_unsigned x < E + n -> outside X (bv_unsigned x) -> m' x = m x.
Proof. exact (proj1 (proj2 CLAWS)). Qed.

Lemma client_stack : forall c s m O sp tp lo E n, env c s m O sp tp lo -> client c s sp E n ->
  E + n <= lo \/ bv_unsigned sp <= E.
Proof. exact (proj2 (proj2 CLAWS)). Qed.

Local Notation gzh := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).

Lemma pr_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM psegs x s (fun a s' ms' => implM psegs (f a) s' Q ms') ms -> implM psegs (gbind gops x f) s Q ms.
Proof. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pr_implM_gret : forall {A} (a : A) s Q ms, evt psegs (Q a s) ms -> implM psegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

Lemma pr_implM_gunr : forall {A} s (Q : A -> St -> machine_state -> Prop) ms, implM psegs (gunr gops (A:=A)) s Q ms.
Proof. intros A s Q ms. rewrite gunr_munr. apply implM_unr. Qed.

Lemma pr_implM_of_evt : forall {A} (x : @M St A) s Q ms, evt psegs (fun ms' => implM psegs x s Q ms') ms ->
  implM psegs x s Q ms.
Proof. intros A x s Q ms H. eapply implM_evt; [exact H|]. intros ms' H'. exact H'. Qed.

Ltac laws :=
  let L := fresh "L" in
  pose proof LAWS as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

(** gz_read's result from its loop's: [past] set when bytes were still wanted at the end of the file. *)
Definition pr_fin (x : G * list Z * Z) : G * list Z :=
  (if negb (snd x =? 0) && negb (g_eof (fst (fst x)) =? 0) then set_past 1 (fst (fst x)) else fst (fst x),
   snd (fst x)).

(** The copy loop's arms. *)
Lemma pr_read_have : forall n (g : G) len acc s Q ms, 0 < len < 2 ^ 31 -> x_have (g_x g) <> 0 ->
  (if (len - Z.min len (x_have (g_x g)) =? 0) || negb (g_err g =? Z_OK)
   then evt psegs (Q (pr_upd g (Z.min len (x_have (g_x g))),
                      acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min len (x_have (g_x g))),
                      len - Z.min len (x_have (g_x g))) s) ms
   else implM psegs (gz_read_loop gops gfuel n (pr_upd g (Z.min len (x_have (g_x g))))
                       (len - Z.min len (x_have (g_x g)))
                       (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min len (x_have (g_x g))))) s Q ms) ->
  implM psegs (gz_read_loop gops gfuel (S n) g len acc) s Q ms.
Proof.
  intros n g len acc s Q ms Hl Hh H. cbn [gz_read_loop].
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  replace (negb (x_have (g_x g) =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hh); reflexivity).
  cbv beta iota zeta. unfold pr_upd in H. cbn [g_err set_pos set_have set_xnext set_x].
  revert H. destruct ((len - Z.min len (x_have (g_x g)) =? 0) || negb (g_err g =? Z_OK)); intros H;
    [apply pr_implM_gret; exact H| exact H].
Qed.

Lemma pr_read_end : forall n (g : G) len acc s Q ms, x_have (g_x g) = 0 -> g_eof g <> 0 -> s_ain (g_strm g) = 0 ->
  implM psegs (if (g_how g =? GZIP) && (g_err g =? Z_OK) then gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)
               else gret gops g) s
    (fun g' s' ms' => evt psegs (Q (g', acc, len) s') ms') ms ->
  implM psegs (gz_read_loop gops gfuel (S n) g len acc) s Q ms.
Proof.
  intros n g len acc s Q ms Hh He Ha H. cbn [gz_read_loop].
  rewrite Hh, Ha. replace (negb (g_eof g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) He); reflexivity).
  cbn [negb andb orb Z.eqb]. cbv beta iota zeta.
  apply pr_implM_gbind'. eapply implM_mono; [exact H|]. intros g' s' ms' H'. apply pr_implM_gret. exact H'.
Qed.

Lemma pr_read_fetch : forall n (g : G) len acc s Q ms, 0 < len < 2 ^ 31 -> x_have (g_x g) = 0 -> g_eof g = 0 ->
  (g_how g = LOOK \/ len < g_size g * 2) ->
  implM psegs (gz_fetch gops gfuel g) s
    (fun r s' ms' => if (snd r =? -1) && (x_have (g_x (fst r)) =? 0) then evt psegs (Q (fst r, acc, len) s') ms'
                     else implM psegs (gz_read_loop gops gfuel n (fst r) len acc) s' Q ms') ms ->
  implM psegs (gz_read_loop gops gfuel (S n) g len acc) s Q ms.
Proof.
  intros n g len acc s Q ms Hl Hh He Hw H. cbn [gz_read_loop].
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  rewrite Hh, He. cbn [negb andb orb Z.eqb].
  replace ((g_how g =? LOOK) || (len <? g_size g * 2)) with true
    by (destruct Hw as [E|E]; [rewrite E; reflexivity| symmetry; apply orb_true_iff; right; apply Z.ltb_lt; exact E]).
  cbv beta iota.
  apply pr_implM_gbind'. eapply implM_mono; [exact H|]. intros [g1 r1] s' ms' H'. cbn [fst snd] in H'.
  cbv beta iota. destruct ((r1 =? -1) && (x_have (g_x g1) =? 0)); [apply pr_implM_gret; exact H'| exact H'].
Qed.

Lemma pr_read_gzip : forall n (g : G) len acc s Q ms, 0 < len < 2 ^ 31 -> x_have (g_x g) = 0 -> g_eof g = 0 ->
  g_how g <> LOOK -> g_how g <> COPY -> g_size g * 2 <= len ->
  implM psegs (gz_decomp gops gfuel (set_aout len g) true) s
    (fun r s' ms' =>
       if (len - x_have (g_x (fst (fst r))) =? 0) || (snd r =? -1)
       then evt psegs (Q (set_pos (x_pos (g_x (fst (fst r))) + x_have (g_x (fst (fst r))))
                            (set_have 0 (fst (fst r))), acc ++ snd (fst r), len - x_have (g_x (fst (fst r)))) s') ms'
       else implM psegs (gz_read_loop gops gfuel n
                           (set_pos (x_pos (g_x (fst (fst r))) + x_have (g_x (fst (fst r)))) (set_have 0 (fst (fst r))))
                           (len - x_have (g_x (fst (fst r)))) (acc ++ snd (fst r))) s' Q ms') ms ->
  implM psegs (gz_read_loop gops gfuel (S n) g len acc) s Q ms.
Proof.
  intros n g len acc s Q ms Hl Hh He Hw Hc Hs H. cbn [gz_read_loop].
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  rewrite Hh, He. cbn [negb andb orb Z.eqb].
  replace ((g_how g =? LOOK) || (len <? g_size g * 2)) with false
    by (symmetry; apply orb_false_iff; split; [apply Z.eqb_neq; exact Hw| apply Z.ltb_ge; lia]).
  replace (g_how g =? COPY) with false by (symmetry; apply Z.eqb_neq; exact Hc).
  cbv beta iota.
  apply pr_implM_gbind'. eapply implM_mono; [exact H|]. intros [[g1 got] r1] s' ms' H'. cbn [fst snd] in H'.
  cbv beta iota zeta.
  destruct ((len - x_have (g_x g1) =? 0) || (r1 =? -1)); [apply pr_implM_gret; exact H'| exact H'].
Qed.

(** The skip loop's arms. *)
Lemma pr_skip_have : forall n (g : G) s Q ms, x_have (g_x g) <> 0 ->
  (if g_skip (gz_skip_have g) =? 0 then evt psegs (Q (gz_skip_have g, 0) s) ms
   else implM psegs (gz_skip_loop gops gfuel n (gz_skip_have g)) s Q ms) ->
  implM psegs (gz_skip_loop gops gfuel (S n) g) s Q ms.
Proof.
  intros n g s Q ms Hh H. cbn [gz_skip_loop].
  replace (negb (x_have (g_x g) =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hh); reflexivity).
  cbv iota. apply pr_implM_gbind'. apply pr_implM_gret. apply evt_done. cbv beta iota.
  destruct (g_skip (gz_skip_have g) =? 0); [apply pr_implM_gret; exact H| exact H].
Qed.

Lemma pr_skip_end : forall n (g : G) s Q ms, x_have (g_x g) = 0 -> g_eof g <> 0 -> s_ain (g_strm g) = 0 ->
  implM psegs (if (g_how g =? GZIP) && (g_err g =? Z_OK) then gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)
               else gret gops g) s
    (fun g' s' ms' => evt psegs (Q (ps_end g', 0) s') ms') ms ->
  implM psegs (gz_skip_loop gops gfuel (S n) g) s Q ms.
Proof.
  intros n g s Q ms Hh He Ha H. cbn [gz_skip_loop].
  rewrite Hh, Ha. replace (negb (g_eof g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) He); reflexivity).
  cbn [negb andb orb Z.eqb]. cbv beta iota zeta.
  apply pr_implM_gbind'. apply pr_implM_gbind'. eapply implM_mono; [exact H|]. intros g' s' ms' H'.
  apply pr_implM_gret. apply evt_done. cbv beta iota. apply pr_implM_gret. exact H'.
Qed.

Lemma pr_skip_fetch : forall n (g : G) s Q ms, x_have (g_x g) = 0 -> g_eof g = 0 ->
  implM psegs (gz_fetch gops gfuel g) s
    (fun r s' ms' => if (snd r =? -1) && (x_have (g_x (fst r)) =? 0) then evt psegs (Q (fst r, -1) s') ms'
                     else if g_skip (fst r) =? 0 then evt psegs (Q (fst r, 0) s') ms'
                     else implM psegs (gz_skip_loop gops gfuel n (fst r)) s' Q ms') ms ->
  implM psegs (gz_skip_loop gops gfuel (S n) g) s Q ms.
Proof.
  intros n g s Q ms Hh He H. cbn [gz_skip_loop].
  rewrite Hh, He. cbn [negb andb orb Z.eqb]. cbv beta iota zeta.
  apply pr_implM_gbind'. apply pr_implM_gbind'. eapply implM_mono; [exact H|]. intros [g1 r1] s' ms' H'.
  cbn [fst snd] in H'. cbv beta iota.
  destruct ((r1 =? -1) && (x_have (g_x g1) =? 0)).
  - apply pr_implM_gret. apply evt_done. cbv beta iota. apply pr_implM_gret. exact H'.
  - apply pr_implM_gret. apply evt_done. cbv beta iota.
    destruct (g_skip g1 =? 0); [apply pr_implM_gret; exact H'| exact H'].
Qed.

Lemma pr_model_read : forall (g : G) len s Q ms, len <> 0 ->
  implM psegs (gz_skip_pending gops gfuel g) s
    (fun r s' ms' => if snd r =? -1 then evt psegs (Q (fst r, []) s') ms'
                     else implM psegs (gz_read_loop gops gfuel gfuel (fst r) len []) s'
                            (fun x s'' ms'' => evt psegs (Q (pr_fin x) s'') ms'') ms') ms ->
  implM psegs (gz_read gops gfuel g len) s Q ms.
Proof.
  intros g len s Q ms Hl H. unfold gz_read.
  replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hl). cbv iota.
  apply pr_implM_gbind'. eapply implM_mono; [exact H|]. intros [g1 r1] s' ms' H'. cbn [fst snd] in H'.
  cbv beta iota. destruct (r1 =? -1); [apply pr_implM_gret; exact H'|].
  apply pr_implM_gbind'. eapply implM_mono; [exact H'|]. intros [[g2 got] lft] s'' ms'' H''.
  cbv beta iota. apply pr_implM_gret. exact H''.
Qed.

(* ------------------------------------------------------------------------- *)
(* The handle after head writes                                              *)
(* ------------------------------------------------------------------------- *)

Lemma pr_rd_same : forall (g g' : G) st, rd_ok rd_eof (Some g) st -> g_fd g' = g_fd g -> g_mode g' = g_mode g ->
  rd_ok rd_eof (Some g') st.
Proof.
  intros g g' st H Efd Em g1 E Hm1. injection E as <-. rewrite Efd. rewrite Em in Hm1. exact (H g eq_refl Hm1).
Qed.

Lemma pr_used0 : forall g : G, g_seek g = 0 -> gz_used g = x_pos (g_x g).
Proof. intros g H. unfold gz_used. rewrite H. cbn [Z.eqb]. lia. Qed.

(** The head and stream-head cells change (inside [(A, A + 184)]) to those of [g']: the handle is [g']. *)
Lemma pr_rel_hd : forall (st : St) (m m' : mem) (g g' : G) A nxt nxt' inp outp start skip skip' ni no no' ti to how eof
    past past' rst ao ao' pad0 pad1 p1 p2,
  A = addr (g_self g) -> gz_ok g' -> 0 < A -> A + GZ_STATE_SIZE < 2 ^ 63 ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem psegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate psegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  munch [(A, A + 184)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' A
    (gz_head (x_have (g_x g')) nxt' (x_pos (g_x g')) (g_mode g') (g_fd g') (addr (fst (g_path g')))
             (g_size g') (g_want g') inp outp (g_direct g') how start eof past'
             (g_level g') (g_strategy g') rst skip' (g_seek g') (g_err g') (msg_addr addr g') (pad0_14 g' pad0) pad1) ->
  rw_cells psegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g')) ti no' ao' to p1 p2) ->
  gz_fields addr g' inp outp nxt' start skip' ni no' how eof past' rst ao' ->
  s_ain (g_strm g') = 0 ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g ->
  g_msg g' = g_msg g -> s_z (g_strm g') = s_z (g_strm g) ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g -> gz_live g' = gz_live g ->
  gzh st m' A (Some g').
Proof.
  intros st m m' g g' A nxt nxt' inp outp start skip skip' ni no no' ti to how eof past past' rst ao ao' pad0 pad1 p1 p2
         Hfile Hok' HA HA63 Hf Hmem Hz Hdisj Hrng MU WM GH Hzs Hf' Eain' Eself Ein Eout Epath Emsg Ez Esize Emode
         Edir Elive.
  split; [split; [rewrite Eself; exact Hfile|]|].
  2: { intros g1 E. injection E as <-. exact (conj Hok' (conj HA HA63)). }
  rewrite Hfile in GH, Hzs, Hz, MU |- *.
  refine (gz_rel_hz psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
            m m' g g' nxt' inp outp start skip' ni ni no' ti to how eof past' rst ao' pad0 pad1 p1 p2
            nxt start skip no how eof past rst ao Hf Hmem Hz Hdisj Hrng _ WM GH Hzs Hf' Eain' Eself Ein Eout Epath Emsg Ez
            Esize Emode Edir Elive).
  eapply munch_weaken; [|exact MU]. intros x Hx. unfold hz_iv in Hx. cbn [outside] in Hx |- *.
  destruct Hx as [Hx _]. split; [unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx; lia| exact I].
Qed.

(** next_out / avail_out as their own cells (gz_decomp's precondition). *)
Lemma pr_zs_out : forall (m : mem) S ni ai ti no ao to p1 p2,
  rw_cells psegs m S (zs_head ni ai ti no ao to p1 p2) -> rw_cells psegs m (S + 24) [C8 (wz no); C4 (wz ao)].
Proof.
  intros m S ni ai ti no ao to p1 p2 H. unfold zs_head in H.
  change [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to)]
    with ([C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)] ++ [C8 (wz no); C4 (wz ao)] ++ [CB 4 p2; C8 (wz to)]) in H.
  apply GzContractsRs.rw_cells_app_rs in H. destruct H as [_ H]. apply GzContractsRs.rw_cells_app_rs in H.
  destruct H as [H _]. exact H.
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_read's paths                                                           *)
(* ------------------------------------------------------------------------- *)

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g0 : G).
Variables (A Bf len0 : Z).
Hypothesis HenvE : env c sE mE (own (Some g0)) sp tp lo.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGz_read.
Hypothesis HspE : bv_unsigned sp mod 16 = 0.
Hypothesis Hlo0 : 0x60000 <= lo.
Hypothesis Hsp63 : bv_unsigned sp < 2 ^ 63.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis HA0 : 0 < A.
Hypothesis HBf : 0 < Bf.
Hypothesis HBf63 : Bf + len0 < 2 ^ 63.
Hypothesis Hlen0 : 0 < len0 < 2 ^ 31.
Hypothesis HBfs : Bf + len0 <= lo \/ bv_unsigned sp <= Bf.

Local Notation Q := (gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c sE mE lo
                       [(Bf, Bf + len0)] [] (fun r : G * list Z => own (Some (fst r)))
                       (fun r s' m' a0' => a0' = wz (zlen (snd r))
                          /\ rd_after psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof A
                               (Some (fst r)) s' m'
                          /\ bytes_at psegs m' Bf (gz_bytes (snd r))
                          /\ g_mode (fst r) = GZ_READ /\ gz_used (fst r) <= gz_used g0 + len0 /\ zlen (snd r) <= len0
                          /\ rd_arr psegs m' Bf len0 /\ g_fd (fst r) = g_fd g0
                          /\ x_pos (g_x g0) <= x_pos (g_x (fst r)))).
Hypothesis HB : gz_used g0 + len0 <= POS_MAX.

Lemma pr_sp' : bv_unsigned (wz (bv_unsigned sp + -112)) = bv_unsigned sp - 112.
Proof. rewrite unsigned_lit; lia. Qed.

Lemma pr_sp_mod : bv_unsigned (wz (bv_unsigned sp + -112)) mod 16 = 0.
Proof.
  rewrite pr_sp'. rewrite <- (Z.mod_add (bv_unsigned sp - 112) 7 16) by lia.
  replace (bv_unsigned sp - 112 + 7 * 16) with (bv_unsigned sp) by lia. exact HspE.
Qed.

(** At gz_read's loops and calls: what the gz layer owns at the frame's sp, the client framed since the
    entry, the frame, the handle, the caller's buffer its own. *)
Definition pr_inv (st : St) (m : mem) (g : G) : Prop :=
  env c st m (own (Some g)) (wz (bv_unsigned sp + -112)) tp lo /\ frame c sE st mE m sp [(Bf, Bf + len0)]
  /\ grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 /\ gzh st m A (Some g) /\ gz_er (Some g)
  /\ g_mode g = GZ_READ /\ rd_ok rd_eof (Some g) st /\ client c st sp Bf len0.

Lemma pr_stk : forall st m g, pr_inv st m g -> stk psegs m lo (bv_unsigned sp + -112) /\ mem_inv psegs m.
Proof.
  intros st m g (Henv & _). laws. split.
  - pose proof (Lstk _ _ _ _ _ _ _ Henv) as S. rewrite pr_sp' in S.
    replace (bv_unsigned sp - 112) with (bv_unsigned sp + -112) in S by lia. exact S.
  - exact (Lmi _ _ _ _ _ _ _ Henv).
Qed.

(** [env] at gz_read's entry sp (its frame is stack again). *)
Lemma pr_env_sp : forall st m g, pr_inv st m g -> env c st m (own (Some g)) sp tp lo.
Proof.
  intros st m g Hinv. destruct (pr_stk st m g Hinv) as [STK _]. destruct Hinv as (Henv & _ & [j FR] & _). laws.
  pose proof (pf_frame_stk m lo (bv_unsigned sp) 112 _ STK FR eq_refl ltac:(lia)) as STKt.
  exact (Lpop c st m _ sp (wz (bv_unsigned sp + -112)) tp lo sE mE _ Henv HenvE ltac:(rewrite pr_sp'; lia)
           ltac:(rewrite pr_sp'; exact STKt)).
Qed.

(** What the handle owns misses the caller's buffer. *)
Lemma pr_sep : forall st m g, pr_inv st m g ->
  Forall (fun iv => Bf + len0 <= fst iv \/ snd iv <= Bf) (gz_fp addr dblocks iblocks g).
Proof.
  intros st m g Hinv. pose proof (pr_env_sp st m g Hinv) as Hsp. destruct Hinv as (_ & _ & _ & _ & _ & _ & _ & Hcl).
  laws. exact (Lcsep _ _ _ _ _ _ _ _ _ Hsp Hcl).
Qed.

(** The caller's buffer misses the state block. *)
Lemma pr_sepA : forall st m g, pr_inv st m g -> Bf + len0 <= A \/ A + GZ_STATE_SIZE <= Bf.
Proof.
  intros st m g Hinv. pose proof (pr_sep st m g Hinv) as Hsep. destruct Hinv as (_ & _ & _ & [[Hfile _] _] & _).
  rewrite Forall_forall in Hsep. pose proof (Hsep _ (in_gzfp_self addr dblocks iblocks g)) as D. cbn [fst snd] in D.
  rewrite <- Hfile in D. exact D.
Qed.

(** A call (writing none of the caller's memory) returned: the invariant for its handle, the caller's buffer
    untouched. *)
Lemma pr_call_ret : forall st st' m m' g g',
  pr_inv st m g -> frame c st st' m m' (wz (bv_unsigned sp + -112)) [] ->
  env c st' m' (own (Some g')) (wz (bv_unsigned sp + -112)) tp lo ->
  gzh st' m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st' ->
  pr_inv st' m' g' /\ (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m' x = m x).
Proof.
  intros st st' m m' g g' (Henv & Hfr & [j FR] & _ & _ & _ & _ & Hcl) Hfr' Henv' Hgf' Her' Hm' Hrok'. laws.
  pose proof (Lmono c st st' m m' sp (wz (bv_unsigned sp + -112)) [] [] Hfr' ltac:(rewrite pr_sp'; lia) (fun x H => H))
    as Fr0.
  split; [|intros x Hx; exact (client_keep c st st' m m' sp [] Bf len0 x Fr0 Hcl Hx I)].
  refine (conj Henv' (conj _ (conj _ (conj Hgf' (conj Her' (conj Hm' (conj Hrok' _))))))).
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st' m m' sp (wz (bv_unsigned sp + -112)) [] [(Bf, Bf + len0)] Hfr'
                                            ltac:(rewrite pr_sp'; lia) (fun x _ => I))).
  - exists j. eapply pa_rw_cells_eq; [exact FR|]. intros x Hx. eapply Labove; [exact Hfr'| rewrite pr_sp'; lia| exact I].
  - exact (client_frame c st st' m m' sp [] Bf len0 Fr0 Hcl).
Qed.

(** A write inside the caller's buffer: [env] and the client framed. *)
Lemma pr_cpy_env : forall st m m' g E n, pr_inv st m g -> munch [(E, E + n)] m m' -> wmono psegs m m' ->
  mem_inv psegs m' -> Bf <= E -> E + n <= Bf + len0 ->
  env c st m' (own (Some g)) (wz (bv_unsigned sp + -112)) tp lo /\ frame c sE st mE m' sp [(Bf, Bf + len0)].
Proof.
  intros st m m' g E n Hinv MU WM MI H1 H2. pose proof (pr_env_sp st m g Hinv) as Hsp.
  destruct Hinv as (_ & Hfr & _ & _ & _ & _ & _ & Hcl). laws.
  assert (MU' : munch [(Bf, Bf + len0)] m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [lia| exact I]. }
  destruct (Lcw c st m m' _ sp tp lo Bf len0 Hsp Hcl MU' WM MI) as [Henv1 Hfr1].
  split.
  - eapply Lpush; [exact Henv1| rewrite pr_sp'; lia| apply munch_refl| apply wmono_refl| exact MI].
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1).
Qed.

Lemma pr_munch_head : forall m m' g, A = addr (g_self g) -> munch [(A, A + 184)] m m' ->
  forall o, munch ((lo, o) :: fp_of addr (own (Some g))) m m'.
Proof.
  intros m m' g Hfile MU o. eapply munch_weaken; [|exact MU]. intros x Hx.
  cbn [outside fp_of map owned gz_allocs fst snd] in Hx |- *. destruct Hx as [_ [Hx _]]. rewrite <- Hfile in Hx.
  split; [unfold GZ_STATE_SIZE in Hx; lia| exact I].
Qed.

Lemma pr_munch_A : forall (m m' : mem) a b, A <= a -> b <= A + 184 -> munch [(a, b)] m m' -> munch [(A, A + 184)] m m'.
Proof.
  intros m m' a b Ha Hb MU. eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *.
  destruct Hx as [Hx _]. split; [lia| exact I].
Qed.

(** A head write between calls: the invariant for the new handle. *)
Lemma pr_inv_head : forall st m m' g g', pr_inv st m g -> munch [(A, A + 184)] m m' -> wmono psegs m m' ->
  mem_inv psegs m' -> grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  gzh st m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st ->
  own (Some g') = own (Some g) -> pr_inv st m' g'.
Proof.
  intros st m m' g g' (Henv & Hfr & _ & Hgf & _ & _ & _ & Hcl) MU WM MI FR Hgf' Her' Hm' Hrok' Eo. laws.
  destruct Hgf as [[Hfile _] _].
  destruct (Lown c st m m' _ _ tp lo Henv (pr_munch_head m m' g Hfile MU _) WM MI) as [Henv1 Hfr1].
  refine (conj _ (conj _ (conj FR (conj Hgf' (conj Her' (conj Hm' (conj Hrok' Hcl))))))).
  - rewrite Eo. exact Henv1.
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp (wz (bv_unsigned sp + -112)) [] [(Bf, Bf + len0)] Hfr1
                                            ltac:(rewrite pr_sp'; lia) (fun x _ => I))).
Qed.

(** gz_read's return (after a head write or none): the contract's post. *)
Lemma pr_exit : forall st m m' g g' got (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pr_inv st m g -> munch [(A, A + 184)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  gzh st m' A (Some g') -> gz_er (Some g') -> rd_ok rd_eof (Some g') st -> own (Some g') = own (Some g) ->
  bytes_at psegs m' Bf (gz_bytes got) -> g_mode g' = GZ_READ -> gz_used g' <= gz_used g0 + len0 ->
  zlen got <= len0 -> rd_arr psegs m' Bf len0 -> g_fd g' = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g') -> frm0 fc ->
  Q (g', got) st (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (zlen got)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                          t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom psegs)).
Proof.
  intros st m m' g g' got t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hinv MU WM MI Hgf' Her' Hrok' Eo Hb Hm' Hused
    Hgl Hall Hfd' Hp' Hfc.
  pose proof (pr_env_sp st m g Hinv) as Hsp. destruct Hinv as (_ & Hfr & _ & Hgf & _). laws.
  destruct Hgf as [[Hfile _] _].
  destruct (Lown c st m m' _ sp tp lo Hsp (pr_munch_head m m' g Hfile MU _) WM MI) as [Henv1 Hfr1].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [cbn [fst]; rewrite Eo; exact Henv1|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp sp [] [(Bf, Bf + len0)] Hfr1 ltac:(lia)
                                                  (fun x _ => I)))|].
  split; [apply keeps_nil|].
  cbn [fst snd]. split; [reflexivity|].
  split; [|split; [exact Hb| split; [exact Hm'| split; [exact Hused| split; [exact Hgl| split; [exact Hall| split; [exact Hfd'| exact Hp']]]]]]].
  unfold rd_after. exact (conj Hgf' (conj Her' Hrok')).
Qed.

(** Bytes in [out]: memcpy copies [k = min(len, have)] of them to the caller's buffer. *)
Lemma pr_cpy : forall (P : machine_state -> Prop) (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pr_inv st m g -> x_have (g_x g) <> 0 -> zlen acc < len0 ->
  u8arr psegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc ->
  u8arr psegs m (Bf + zlen acc) rest ->
  (forall (m1 : mem) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
     pr_inv st m1 g ->
     u8arr psegs m1 Bf
       (gz_bytes (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (len0 - zlen acc) (x_have (g_x g))))) ->
     u8arr psegs m1 (Bf + zlen acc + Z.min (len0 - zlen acc) (x_have (g_x g)))
       (skipn (Z.to_nat (Z.min (len0 - zlen acc) (x_have (g_x g)))) rest) ->
     P (MS (mkR (wz PC_GRD_MCPY) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (len0 - zlen acc))
                a0 a1 a2 a3 a4 a5 a6 a7 (wz (Bf + zlen acc)) (wz (zlen acc))
                (wz (Z.min (len0 - zlen acc) (x_have (g_x g)))) (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                (wz (Z.min (len0 - zlen acc) (x_have (g_x g)))) (wz (len0 - zlen acc)) x27 t3 t4 t5 t6)
           F (wz PC_GRD_MCPY) fc None m1 (seg_rom psegs))) ->
  evt psegs P
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (len0 - zlen acc)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (Bf + zlen acc)) (wz (zlen acc)) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom psegs)).
Proof.
  intros P g st m acc rest ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 F fc Hinv Hh Hacc Hb Hrl Hu K.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pr_stk st m g Hinv) as [STK MI].
  pose proof (pr_sep st m g Hinv) as Hsep.
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _ & Hhv & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & _ & _ & Ok6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                      Ok23 & _).
  specialize (Hhv Hh).
  assert (Hol : out_live g) by (split; [lia| left; exact Hm]).
  pose proof Hfields as (_ & Fout & Fnxt & _).
  destruct (Fout Hol) as (po & Eout & Eoutp).
  pose proof (Fnxt Hol (fun _ => Hh)) as Enxt.
  pose proof Hmem as (_ & Hmout & _).
  pose proof (Hmout Hol) as Hob.
  pose proof (Ok23 Hol) as Hlo_out. rewrite Hm, Z.eqb_refl in Hlo_out.
  assert (Hpo : In (addr po, addr po + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
  { change (In (addr po, addr po + zlen (b_data (g_out g)))
               ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
    right. apply (in_fp addr _ (po, zlen (b_data (g_out g)))). apply in_owned_out; [exact (proj1 Hol)| exact Eout]. }
  rewrite Forall_forall in Hsep, Hrng.
  pose proof (Hsep _ Hpo) as Dpo. pose proof (Hrng _ Hpo) as Rpo. cbn [fst snd] in Dpo, Rpo.
  set (k := Z.min (len0 - zlen acc) (x_have (g_x g))) in *.
  assert (Ek : k = Z.min (len0 - zlen acc) (x_have (g_x g))) by reflexivity.
  destruct (pr_u8arr_split m (Bf + zlen acc) rest k Hu ltac:(lia)) as [Hdst Hrest].
  assert (Hsrc : bytes_at psegs m nxt (gz_bytes (lsub (b_data (g_out g)) (x_next (g_x g)) k))).
  { rewrite Enxt. unfold lsub, gz_bytes. rewrite <- firstn_map, <- skipn_map.
    apply pr_bytes_sub; [exact (proj1 Hob)| lia| lia|]. rewrite length_map. unfold zlen in Hlo_out. lia. }
  assert (Hsl : length (gz_bytes (lsub (b_data (g_out g)) (x_next (g_x g)) k)) = Z.to_nat k).
  { unfold gz_bytes, lsub. rewrite length_map, length_firstn, length_skipn. unfold zlen in Hlo_out. lia. }
  (* memcpy(buf, next, k) *)
  eapply evt_cut.
  { eapply grm_to_memcpy with (A := A) (have := x_have (g_x g)) (nxt := nxt) (got := zlen acc)
      (len := len0 - zlen acc) (buf := Bf + zlen acc);
      first [exact HAlo | exact Hhead | lia]. }
  intros ms1 (u0 & u1 & u2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & ->).
  unfold GI_MEMCPY.
  eapply evt_cut.
  { eapply memcpy_spec with (src := gz_bytes (lsub (b_data (g_out g)) (x_next (g_x g)) k))
      (junk := firstn (Z.to_nat k) rest).
    - rewrite unsigned_lit by lia. exact Hsrc.
    - rewrite unsigned_lit by lia. exact Hsl.
    - rewrite !unsigned_lit by lia. exact Hdst.
    - rewrite !unsigned_lit by lia. lia.
    - exact MI. }
  intros ms2 (v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m1 & -> & MU1 & WM1 & MI1 & Hc1 & _).
  rewrite ret_pc_even by (unfold PC_GRD_MCPY; lia).
  rewrite !unsigned_lit in MU1, Hc1 by lia.
  destruct (pr_cpy_env st m m1 g (Bf + zlen acc) k Hinv MU1 WM1 MI1 ltac:(lia) ltac:(lia)) as [Henv1 Hfr1].
  apply evt_done. apply K.
  - refine (conj Henv1 (conj Hfr1 (conj _ (conj _ (conj Her (conj Hm (conj Hrok Hcl))))))).
    + exists j. eapply rw_cells_transport; [exact FR| exact MU1| exact WM1|].
      cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I].
    + eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU1| exact WM1|].
      apply Forall_forall. intros [x y] Hxy. pose proof (Hsep _ Hxy) as D. cbn [fst snd] in D |- *.
      cbn [disjoint_from]. split; [lia| exact I].
  - unfold gz_bytes. rewrite map_app. apply pr_u8arr_app.
    + eapply u8arr_transport; [exact Hb| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [|exact I].
      unfold gz_bytes. rewrite length_map. unfold zlen in *. lia.
    + rewrite length_map. exact (u8arr_of_rw_cells psegs m1 _ _ _ Hc1).
  - eapply u8arr_transport; [exact Hrest| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [lia| exact I].
Qed.

(** The exit with [lft] bytes left: past = 1 when bytes were still wanted at the end of the file, then the return
    with [got = zlen acc]. *)
Lemma pr_exit_at : forall (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte) (lft : Z)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  pr_inv st m g -> lft = len0 - zlen acc -> 0 <= lft ->
  u8arr psegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = lft -> u8arr psegs m (Bf + zlen acc) rest ->
  x_pos (g_x g) + lft <= gz_used g0 + len0 -> g_seek g = 0 -> g_fd g = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g) ->
  frm0 fc ->
  evt psegs (Q (pr_fin (g, acc, lft)) st)
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz lft) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (Bf + zlen acc)) (wz (zlen acc)) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_EXIT) fc None m (seg_rom psegs)).
Proof.
  intros g st m acc rest lft ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 F fc
    Hinv Elft Hl0 Hb Hrl Hu Hpos Hseek Hfd Hp0 Hfc.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof (pr_sepA st m g Hinv) as DA.
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pr_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  pose proof Hgok as (_ & _ & Ok3 & _ & _ & _ & _ & _ & _ & _ & Ok11 & _).
  unfold in_int in Ok11.
  pose proof Hfields as (_ & _ & _ & Frd & _). destruct (Frd Hm) as (_ & _ & Eef & _). subst eof.
  assert (Hrd : rd_arr psegs m Bf len0 -> True) by (intros; exact I).
  unfold pr_fin. cbn [fst snd].
  destruct (Z.eq_dec lft 0) as [L0|L0]; [|destruct (Z.eq_dec (g_eof g) 0) as [E0|E0]].
  - (* nothing left: no past *)
    replace (negb (lft =? 0) && negb (g_eof g =? 0)) with false by (rewrite L0; reflexivity). cbv iota.
    eapply evt_mono.
    { eapply grm_exit_nopast with (A := A) (have := x_have (g_x g)) (nxt := nxt) (len := lft) (got := zlen acc);
        first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 & -> & MU2 & WM2 & MI2 & STK2 & GH2).
    assert (MU2' : munch [(A, A + 184)] m m2) by (eapply munch_weaken; [|exact MU2]; intros x _; exact I).
    eapply (pr_exit st m m2 g g acc); [exact Hinv| exact MU2'| exact WM2| exact MI2| | exact Her| exact Hrok| reflexivity|
                                       | exact Hm| rewrite (pr_used0 g Hseek); lia| lia| | exact Hfd| exact Hp0| exact Hfc].
    + eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU2| exact WM2|
                           apply Forall_forall; intros iv _; exact I].
    + eapply bytes_at_transport; [exact (proj1 Hb)| exact MU2| exact I].
    + exists (gz_bytes acc ++ rest).
      split; [unfold gz_bytes; rewrite length_app, length_map; unfold zlen in *; lia|].
      apply pr_u8arr_app.
      * eapply u8arr_transport; [exact Hb| exact MU2| exact WM2| exact I].
      * unfold gz_bytes. rewrite length_map. eapply u8arr_transport; [exact Hu| exact MU2| exact WM2| exact I].
  - (* not at the end: no past *)
    replace (negb (lft =? 0) && negb (g_eof g =? 0)) with false by (rewrite E0; destruct (lft =? 0); reflexivity).
    cbv iota.
    eapply evt_mono.
    { eapply grm_exit_nopast with (A := A) (have := x_have (g_x g)) (nxt := nxt) (len := lft) (got := zlen acc);
        first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 & -> & MU2 & WM2 & MI2 & STK2 & GH2).
    assert (MU2' : munch [(A, A + 184)] m m2) by (eapply munch_weaken; [|exact MU2]; intros x _; exact I).
    eapply (pr_exit st m m2 g g acc); [exact Hinv| exact MU2'| exact WM2| exact MI2| | exact Her| exact Hrok| reflexivity|
                                       | exact Hm| rewrite (pr_used0 g Hseek); lia| lia| | exact Hfd| exact Hp0| exact Hfc].
    + eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU2| exact WM2|
                           apply Forall_forall; intros iv _; exact I].
    + eapply bytes_at_transport; [exact (proj1 Hb)| exact MU2| exact I].
    + exists (gz_bytes acc ++ rest).
      split; [unfold gz_bytes; rewrite length_app, length_map; unfold zlen in *; lia|].
      apply pr_u8arr_app.
      * eapply u8arr_transport; [exact Hb| exact MU2| exact WM2| exact I].
      * unfold gz_bytes. rewrite length_map. eapply u8arr_transport; [exact Hu| exact MU2| exact WM2| exact I].
  - (* bytes wanted at the end: past = 1 *)
    replace (negb (lft =? 0) && negb (g_eof g =? 0)) with true
      by (rewrite (proj2 (Z.eqb_neq _ _) L0), (proj2 (Z.eqb_neq _ _) E0); reflexivity).
    cbv iota.
    eapply evt_mono.
    { eapply grm_exit_past with (A := A) (have := x_have (g_x g)) (nxt := nxt) (len := lft) (got := zlen acc);
        first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 & -> & MU2 & WM2 & MI2 & STK2 & GH2).
    assert (MU2' : munch [(A, A + 184)] m m2) by (exact (pr_munch_A m m2 A (A + 136) ltac:(lia) ltac:(lia) MU2)).
    eapply (pr_exit st m m2 g (set_past 1 g) acc); [exact Hinv| exact MU2'| exact WM2| exact MI2| |
                                                   exact (pr_past_er g Her)|
                                                   exact (pr_rd_same g (set_past 1 g) st Hrok eq_refl eq_refl)| reflexivity|
                                                   | exact Hm| rewrite (pr_used0 (set_past 1 g) Hseek);
                                                   cbn [set_past g_x x_pos]; lia| lia| | exact Hfd| exact Hp0| exact Hfc].
    + refine (pr_rel_hd st m m2 g (set_past 1 g) A nxt nxt inp outp start skip skip ni no no ti to how (g_eof g)
                past 1 rst ao ao pad0 pad1 p1 p2 Hfile (pr_past_ok g Hgok) HA' HA63 Hfields Hmem Hz Hdisj Hrng MU2' WM2
                GH2 _ (pr_past_fields addr g inp outp nxt start skip ni no how (g_eof g) past rst ao Hfields Hm)
                Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      change (s_ain (g_strm (set_past 1 g))) with (s_ain (g_strm g)).
      eapply rw_cells_transport; [exact Hzs| exact MU2| exact WM2|].
      cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia.
    + eapply bytes_at_transport; [exact (proj1 Hb)| exact MU2|]. cbn [disjoint_from]. split; [|exact I].
      unfold gz_bytes. rewrite length_map. unfold zlen in *. unfold GZ_STATE_SIZE in DA. lia.
    + exists (gz_bytes acc ++ rest).
      split; [unfold gz_bytes; rewrite length_app, length_map; unfold zlen in *; lia|].
      apply pr_u8arr_app.
      * eapply u8arr_transport; [exact Hb| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [|exact I].
        unfold gz_bytes. rewrite length_map. unfold zlen in *. unfold GZ_STATE_SIZE in DA. lia.
      * unfold gz_bytes. rewrite length_map. eapply u8arr_transport; [exact Hu| exact MU2| exact WM2|].
        cbn [disjoint_from]. split; [|exact I]. unfold zlen in *. unfold GZ_STATE_SIZE in DA. lia.
Qed.

(** gz_error(state, Z_BUF_ERROR, "unexpected end of file") at the end of the input, returning to [R] inside gz_read's
    frame: the handle [pd_ge g 0 e mg], the caller's buffer untouched. *)
Lemma pr_err : forall (R : Z) (g : G) (st : St) (m : mem)
    (s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (K : G -> St -> machine_state -> Prop),
  pr_inv st m g -> g_how g = GZIP -> g_eof g = 1 -> x_have (g_x g) = 0 -> frm0 fc -> 0 <= R < 2 ^ 64 -> R mod 2 = 0 ->
  (forall (h e : Z) (mg : option (ptr * list Z)) (st1 : St) (m1 : mem)
          (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F1 : bvmap 5 word) (fc1 : bv 32),
     pr_inv st1 m1 (pd_ge g h e mg) -> frm0 fc1 -> h = 0 -> (e = Z_BUF_ERROR \/ e = Z_MEM_ERROR) ->
     (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m1 x = m x) ->
     K (pd_ge g h e mg) st1
       (MS (mkR (wz R) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7
                s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6) F1 (wz R) fc1 None m1 (seg_rom psegs))) ->
  implM psegs (gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)) st K
    (MS (mkR (wz R) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) s1v (wz A) (wz (-5)) (wz GDC_MSG_EOF)
             a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6) F (wz GZ_ERROR_FN) fc None m
        (seg_rom psegs)).
Proof.
  laws. intros R g st m s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc K
    INV Ehow Heof1 Hhv0 Hfc HR64 HR KK.
  pose proof INV as (Henv & Hfr & [j FR] & Hgz & Her & Hm & Hrok & Hcl).
  destruct (pr_stk st m g INV) as [STK MI].
  pose proof pr_sp' as Hspi. pose proof pr_sp_mod as Hsp112.
  pose proof Hgz as Hgz0. destruct Hgz as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct (Her g eq_refl Hm) as (EL & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & Hob &
                                  Hjk & Hbuf).
  assert (Hsz : g_size g <> 0).
  { destruct EL as [E|(_ & _ & S)]; [|exact S]. rewrite Ehow in E. unfold GZIP, LOOK in E. lia. }
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  assert (Hsrc : s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) by (intros N; contradiction).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hinterr & _ & _ & _ & _ & _ &
                      Hpc & Hplen & _).
  pose proof (pd_own_err_perm dblocks iblocks g Hsz) as HOperm.
  assert (Hpin : In (fst (g_path g), zlen (snd (g_path g)) + 1) (pd_own_err dblocks iblocks g)).
  { unfold pd_own_err. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  pose proof (pd_own_err_sep addr dblocks iblocks g Hsz Hdisj) as HOdisj.
  assert (Hmsgr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs Em.
    pose proof (proj1 (Forall_forall _ _) Hrng (addr p, addr p + (zlen bs + 1))
                  (in_gzfp_owned addr dblocks iblocks g _
                     (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs Em))))
      as H.
    cbn [fst snd] in H. unfold zlen in H. lia. }
  assert (Hpath : cstr psegs m (addr (fst (g_path g))) (snd (g_path g))).
  { pose proof Hmem as (_ & _ & _ & Hp & _). split; [exact (proj1 Hp)| exact Hpc]. }
  pose proof (ERR g Z_BUF_ERROR (Some msg_unexpected_eof) GDC_MSG_EOF (pd_own_err dblocks iblocks g) nxt inp outp start
                skip how eof past rst pad0 pad1 ltac:(unfold in_int, Z_BUF_ERROR; lia) Hinterr
                ltac:(rewrite <- Hfile; exact HA') ltac:(rewrite <- Hfile; exact HA63) Hplen Hpin HOdisj Hmok Hmsgr) as GE.
  cbv zeta in GE. unfold call_contract in GE.
  change (wz GZ_ERROR_FN) with (wz (gzio_pc FGz_error)).
  assert (Henv' : env c st m ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ pd_own_err dblocks iblocks g)
                    (wz (bv_unsigned sp + -112)) tp lo).
  { eapply Lperm; [exact HOperm| exact Henv]. }
  destruct (pd_lit_eof m MI) as (Lc & Lro & Lsl).
  eapply implM_mono.
  { eapply GE; [exact Henv' | | rewrite Hspi; lia | exact Hsp112 | exact Hfc].
    cbv beta. split; [|split; [|split; [|split]]].
    - rewrite <- Hfile. exact Hhead.
    - exact Hpath.
    - rewrite <- Hfile. reflexivity.
    - rewrite pa_gzw_wz. reflexivity.
    - split; [exact Lc|]. split; [exact Lro|]. split; [vm_compute; discriminate|]. split; [reflexivity| intros _; exact Lsl]. }
  intros g' s' ms' Hp. unfold gz_post in Hp.
  destruct Hp as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F' & fc' & m' & -> &
                  Hfc' & Henv2 & Hfr2 & Hk2 & (Her2 & Hmok2 & Hhead2 & Hmsg2)).
  rewrite (ret_pc_even R HR64 HR).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  destruct Her2 as (h & e' & mg & Eg' & He' & Hh'). subst g'.
  change (set_msg mg (set_err e' (set_have h g))) with (pd_ge g h e' mg) in *.
  assert (Eh0 : h = 0) by (destruct Hh' as [E|E]; [exact E| rewrite E; exact Hhv0]).
  assert (KA : In (A + GZ_OFF_STRM, A + GZ_STATE_SIZE)
                  ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE)
                   :: fp_of addr (pd_own_err dblocks iblocks g)))
    by (left; rewrite Hfile; reflexivity).
  assert (KPe : keeps psegs (pd_kept addr dblocks iblocks g) m m').
  { eapply keeps_sub; [exact Hk2|]. apply not_outside_sub. constructor.
    + exists (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
      cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    + apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). right. apply in_fp.
      unfold pd_own_err. apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; exact Hpn|].
      apply in_or_app. right. apply in_or_app. right. exact Hpn. }
  pose proof Hfields as (_ & Hfo & _). destruct (Hfo (conj Hsz (or_introl Hm))) as (po' & Epo' & Eoutp).
  assert (Hout_e : In (po', zlen (b_data (g_out g))) (pd_own_err dblocks iblocks g)).
  { unfold pd_own_err, buf_allocs. rewrite Epo'. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
  pose proof (in_fp addr _ _ Hout_e) as Hoi. cbn [fst snd] in Hoi.
  assert (U2 : u8arr psegs m' outp (gz_bytes (b_data (g_out g)))).
  { pose proof Hmem as (_ & Hou & _). specialize (Hou (conj Hsz (or_introl Hm))).
    apply (GzCall.u8arr_agree psegs m m' _ _ Hou).
    eapply keeps_agree_iv; [exact Hk2| right; exact Hoi| lia|].
    unfold gz_bytes, zlen. rewrite length_map. lia. }
  assert (ZP2 : rw_cells psegs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { rewrite <- Hfile. eapply pa_keeps_cells; [exact Hzs| exact Hk2| exact KA| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  rewrite Hfile in Hz.
  pose proof (Lmono c st s' m m' sp (wz (bv_unsigned sp + -112)) [] [] Hfr2 ltac:(rewrite Hspi; lia) (fun x H => H))
    as Fr0.
  assert (T2 : pr_inv s' m' (pd_ge g h e' mg)).
  { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj Hm (conj _ _))))))).
    - eapply Lperm; [exact (pd_ge_perm dblocks iblocks g h e' mg Hsz)| exact Henv2].
    - eapply Ltrans; [exact Hfr| eapply Lmono; [exact Hfr2| rewrite Hspi; lia| intros x Hx; exact I]].
    - exists j. apply (pa_rw_cells_eq psegs m m' _ _ FR). intros x Hx. eapply Labove; [exact Hfr2| rewrite Hspi; lia| exact I].
    - split.
      + split; [exact Hfile|]. rewrite Hfile.
        refine (pd_ge_rel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_keeps zri_keeps m m' g h e' mg nxt
                  inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 Hh' Hfields Hmem Hz Hdisj Hrng ZP2 Hm
                  Hsz Hsrc KPe U2 Hhead2 _).
        intros p bs Em. exact (Hmsg2 p bs Em).
      + intros g1 E. injection E as <-. split; [| split; assumption].
        apply pd_ge_ok; [exact Hgok| exact Hh'|]. destruct He' as [-> | ->]; unfold in_int, Z_BUF_ERROR, Z_MEM_ERROR; lia.
    - intros g1 E Hm1. injection E as <-.
      exact (pd_ge_er g h e' mg (Her g eq_refl) Hm He' (fun _ => conj Heof1 Ehow) Hh' Hmok2 Hm1).
    - intros g1 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok g eq_refl Hm)).
    - exact (client_frame c st s' m m' sp [] Bf len0 Fr0 Hcl). }
  eapply KK; [exact T2| exact Hfc'| exact Eh0| exact He'|].
  intros x Hx. exact (client_keep c st s' m m' sp [] Bf len0 x Fr0 Hcl Hx I).
Qed.

(** gz_decomp(state) into the caller's buffer [Bo] for [k] bytes: the handle it returns, nothing produced, the caller's
    buffer untouched. *)
Lemma pr_dec : forall (g : G) (st : St) (m : mem) (Bo k : Z)
    (s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (K : G * list Z * Z -> St -> machine_state -> Prop),
  pr_inv st m g -> g_how g = GZIP -> x_have (g_x g) = 0 -> s_aout (g_strm g) = k -> 0 <= k < 2 ^ 31 ->
  0 <= Bo < 2 ^ 63 -> rw_cells psegs m (A + GZ_OFF_STRM + 24) [C8 (wz Bo); C4 (wz k)] -> frm0 fc ->
  (forall (g1 : G) (r : Z) (st1 : St) (m1 : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
          (F1 : bvmap 5 word) (fc1 : bv 32),
     pr_inv st1 m1 g1 -> frm0 fc1 -> same_pos g g1 -> (r = 0 \/ r = -1) -> (r = 0 -> g_eof g1 = 1) ->
     (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m1 x = m x) ->
     K (g1, [], r) st1
       (MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) s1v (wz r) a1 a2 a3 a4 a5 a6 a7
                s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6) F1 (wz PC_GRD_MDEC) fc1 None m1 (seg_rom psegs))) ->
  implM psegs (gz_decomp gops gfuel g true) st K
    (MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) s1v (wz A) a1 a2 a3 a4 a5 a6 a7
             s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6) F (wz GDC_DECOMP) fc None m (seg_rom psegs)).
Proof.
  intros g st m Bo k s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc K
    INV Ehow Hhv0 Eao Hk HBo Hc Hfc KK.
  pose proof INV as (Henv & Hfr & FR & Hgz & Her & Hm & Hrok & Hcl).
  pose proof Hgz as Hgz0. destruct Hgz as [[Hfile _] _].
  pose proof (DECOMP g A Bo true Ehow Hhv0 ltac:(lia) HBo) as DC. unfold gz_contract, call_contract in DC.
  eapply implM_mono.
  { change (wz GDC_DECOMP) with (wz (gzio_pc FGz_decomp)).
    eapply DC; [exact Henv| | rewrite pr_sp'; lia| exact pr_sp_mod| exact Hfc].
    cbv beta. split; [unfold rd_live; exact (conj (conj Hgz0 eq_refl) (conj Hm (conj Her Hrok)))|].
    rewrite Eao. exact Hc. }
  intros [[g1 got] r] st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
  destruct Hres as [[(Ec0 & Hr & Hm1 & Hgf1 & Her1 & Hrok1) [Hpos1 _]] [Heof1 Hgot]].
  cbn [fst snd] in Ec0, Hr, Hm1, Hgf1, Her1, Hrok1, Hpos1, Heof1, Hgot.
  rewrite ret_pc_even by (unfold PC_GRD_MDEC; lia).
  destruct (pr_call_ret st st2 m m2 g g1 INV Hfr2 Henv2 Hgf1 Her1 Hm1 Hrok1) as [Hinv2 Hagree].
  subst got c0. rewrite pa_gzw_wz.
  eapply KK; [exact Hinv2| exact Hfc2| exact Hpos1| exact Hr| exact Heof1| exact Hagree].
Qed.

(** The handle's cells and relation inside the invariant. *)
Lemma pr_rel : forall st m g, pr_inv st m g ->
  exists nxt inp outp skip ni no ti to rst ao pad0 pad1 p1 p2,
    rw_cells psegs m A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                          (g_size g) (g_want g) inp outp (g_direct g) (g_how g) (g_start g) (g_eof g) (g_past g)
                          (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g)
                          (pad0_14 g pad0) pad1)
    /\ rw_cells psegs m (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2)
    /\ gz_fields addr g inp outp nxt (g_start g) skip ni no (g_how g) (g_eof g) (g_past g) rst ao
    /\ gz_mem psegs addr dblocks iblocks m g inp outp ni
    /\ gz_zstate psegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to
    /\ ivs_disjoint (gz_fp addr dblocks iblocks g)
    /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g)
    /\ A = addr (g_self g) /\ gz_ok g /\ A + GZ_STATE_SIZE < 2 ^ 63 /\ s_ain (g_strm g) = 0 /\ skip = g_skip g.
Proof.
  intros st m g (_ & _ & _ & Hgz & Her & Hm & _).
  destruct Hgz as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as (Hgok & H0 & H1).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  pose proof Hf as (_ & _ & _ & Hfrd & _ & Hsk & _). destruct (Hfrd Hm) as (Est & Ehw & Eef & Eps).
  subst start how eof past.
  rewrite Eain in Hzs.
  exists nxt, inp, outp, skip, ni, no, ti, to, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead|]. split; [exact Hzs|]. split; [exact Hf|]. split; [exact Hmem|]. split; [exact Hz|].
  split; [exact Hdisj|]. split; [exact Hrng|]. split; [exact Hfile|]. split; [exact Hgok|].
  split; [exact H1|]. split; [exact Eain| exact Hsk].
Qed.

(** The copy loop. *)
Lemma pr_main : forall n (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte) (len buf got : Z)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  len = len0 - zlen acc -> buf = Bf + zlen acc -> got = zlen acc ->
  pr_inv st m g -> 0 < len ->
  u8arr psegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len -> u8arr psegs m buf rest ->
  x_pos (g_x g) + len <= gz_used g0 + len0 -> g_seek g = 0 -> g_fd g = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g) ->
  frm0 fc ->
  implM psegs (gz_read_loop gops gfuel n g len acc) st (fun x s' ms' => evt psegs (Q (pr_fin x) s') ms')
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom psegs)).
Proof.
  induction n as [|n IH]; intros g st m acc rest len buf got ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27
    t3 t4 t5 t6 F fc Elen Ebuf Egot Hinv Hl Hb Hrl Hu Hpos Hseek Hfd Hp0 Hfc.
  { cbn [gz_read_loop]. apply pr_implM_gunr. }
  subst len buf got.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof (pr_sepA st m g Hinv) as DA.
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pr_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0.
  destruct (pr_rel st m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA63 & Eain & Esk).
  destruct (Her g eq_refl Hm) as (Ehow & _ & _ & Heof & Hhv & Hsize & Hwant & _ & Herr & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & _ & _ & Ok6 & _ & _ & Ok9 & _ & Ok11 & _ & _ & _ & _ & Ok16 & Ok17 & Ok18 & _ &
                      _ & _ & _ & Ok23 & _).
  unfold in_int in Ok9, Ok11, Ok18. pose proof HB as HB'. unfold POS_MAX in Ok3, HB'.
  assert (Hsk0 : g_skip g = 0) by (rewrite Hseek in Ok17; destruct (Z.eqb_spec (g_skip g) 0); [exact e| discriminate]).
  assert (Hbuf_away : forall m', munch [(A, A + 184)] m m' -> wmono psegs m m' ->
            u8arr psegs m' Bf (gz_bytes acc) /\ u8arr psegs m' (Bf + zlen acc) rest).
  { intros m' MU WM. split.
    - eapply u8arr_transport; [exact Hb| exact MU| exact WM|]. cbn [disjoint_from]. split; [|exact I].
      unfold gz_bytes. rewrite length_map. unfold zlen in *. unfold GZ_STATE_SIZE in DA. lia.
    - eapply u8arr_transport; [exact Hu| exact MU| exact WM|]. cbn [disjoint_from]. split; [|exact I].
      unfold GZ_STATE_SIZE in DA. lia. }
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Hh0|Hh].
  - pose proof Hhead as GH0. rewrite Hh0 in GH0.
    destruct (Z.eq_dec (g_eof g) 0) as [He0|He].
    + rewrite He0 in GH0.
      assert (Hsel : (g_how g = LOOK \/ len0 - zlen acc < g_size g * 2)
                     \/ (g_how g <> LOOK /\ g_size g * 2 <= len0 - zlen acc)).
      { destruct (Z.eq_dec (g_how g) LOOK) as [E|E]; [left; left; exact E|].
        destruct (Z_lt_le_dec (len0 - zlen acc) (g_size g * 2)) as [L|L]; [left; right; exact L| right; split; assumption]. }
      destruct Hsel as [Hsmall|[Hlk Hbg]].
      { (* how LOOK or a small len: gz_fetch, then the loop again or the exit *)
        apply pr_read_fetch; [lia| exact Hh0| exact He0| exact Hsmall|].
        eapply implM_evt.
        { eapply grm_to_fetch with (A := A) (len := len0 - zlen acc) (buf := Bf + zlen acc) (got := zlen acc);
            first [exact HAlo | exact GH0 | (unfold LOOK in Hsmall; lia) | lia]. }
        intros ms1 (b1 & y25 & y26 & y27 & ->).
        pose proof (FETCHC g A Hh0) as FC. unfold gz_contract, call_contract in FC.
        eapply implM_mono.
        { change (wz GZ_FETCH) with (wz (gzio_pc FGz_fetch)).
          eapply FC; [exact Henv| cbv beta; unfold rd_live; exact (conj (conj Hgf0 eq_refl) (conj Hm (conj Her Hrok)))|
                      rewrite pr_sp'; lia| exact pr_sp_mod| exact Hfc]. }
        intros [g1 r1] st2 ms2 Hpost. unfold gz_post in Hpost.
        destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                           -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
        destruct Hres as [(Ec0 & Hr & Hm1 & Hgf1 & Her1 & Hrok1) [Hpos1 _]].
        cbn [fst snd] in Ec0, Hr, Hm1, Hgf1, Her1, Hrok1, Hpos1.
        rewrite ret_pc_even by (unfold PC_GRD_MFETCH; lia).
        destruct (pr_call_ret st st2 m m2 g g1 Hinv Hfr2 Henv2 Hgf1 Her1 Hm1 Hrok1) as [Hinv2 Hagree].
        assert (Hb2 : u8arr psegs m2 Bf (gz_bytes acc)).
        { eapply (GzCall.u8arr_agree psegs); [exact Hb|]. intros x Hx. apply Hagree.
          unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
        assert (Hu2 : u8arr psegs m2 (Bf + zlen acc) rest).
        { eapply (GzCall.u8arr_agree psegs); [exact Hu|]. intros x Hx. apply Hagree. lia. }
        destruct Hpos1 as (P1 & P2 & P3 & P4 & P5). rewrite Hh0 in P4.
        subst c0. rewrite pa_gzw_wz. cbv beta. cbn [fst snd].
        destruct (pr_rel st2 m2 g1 Hinv2) as (nxt2 & inp2 & outp2 & skip2 & ni2 & no2 & ti2 & to2 & rst2 & ao2 & q0 & q1 &
          r1' & r2' & Hhead2 & _).
        pose proof Hhead2 as GH2. rewrite P4 in GH2.
        destruct Hr as [Er|Er]; subst r1.
        * replace ((0 =? -1) && (x_have (g_x g1) =? 0)) with false by reflexivity. cbv iota.
          eapply implM_evt; [eapply grm_fetch_ok with (A := A) (r := 0); first [exact Hhead2 | (left; reflexivity) | lia]|].
          intros ms3 (a0' & ->).
          eapply IH; [reflexivity| reflexivity| reflexivity| exact Hinv2| lia| exact Hb2| exact Hrl| exact Hu2|
                      rewrite P1; exact Hpos| rewrite P2; exact Hseek| rewrite P5; exact Hfd| rewrite P1; exact Hp0|
                      exact Hfc2].
        * replace ((-1 =? -1) && (x_have (g_x g1) =? 0)) with true by (rewrite P4; reflexivity). cbv iota.
          eapply evt_mono; [eapply grm_fetch_m1 with (A := A); first [exact GH2 | lia]|].
          intros ms3 (a0' & ->).
          eapply (pr_exit_at g1 st2 m2 acc rest); [exact Hinv2| reflexivity| lia| exact Hb2| exact Hrl| exact Hu2|
                                                  rewrite P1; exact Hpos| rewrite P2; exact Hseek| rewrite P5; exact Hfd|
                                                  rewrite P1; exact Hp0| exact Hfc2]. }
      { (* how GZIP, a large len: gz_decomp into the caller's buffer *)
        assert (Egz : g_how g = GZIP /\ g_size g <> 0) by (destruct Ehow as [E|(E & _ & S)]; [contradiction| exact (conj E S)]).
        destruct Egz as [Egz Hsz].
        apply pr_read_gzip; [lia| exact Hh0| exact He0| exact Hlk| rewrite Egz; unfold GZIP, COPY; lia| lia|].
        assert (Hsz' : 0 <= g_size g < 2 ^ 30) by (destruct Hsize as [E|E]; rewrite E; lia).
        eapply implM_evt.
        { eapply grm_to_gzip with (A := A) (len := len0 - zlen acc) (buf := Bf + zlen acc) (got := zlen acc);
            first [exact HAlo | exact GH0 | exact Hzs | exact MI | (rewrite Egz; unfold GZIP; lia) | lia]. }
        intros ms1 (b1 & m1 & -> & GH1 & ZP1 & MU1 & WM1 & MI1).
        assert (MU1' : munch [(A, A + 184)] m m1) by (exact (pr_munch_A m m1 (A + 136) (A + 184) ltac:(lia) ltac:(lia) MU1)).
        assert (FR1 : grd_frame m1 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
        { exists j. eapply rw_cells_transport; [exact FR| exact MU1| exact WM1|].
          cbn [disjoint_from cells_size csize Nat.add]. split; [|exact I]. unfold GZ_STATE_SIZE in HAlo. lia. }
        set (ga := set_aout (len0 - zlen acc) g).
        assert (Hgfa : gzh st m1 A (Some ga)).
        { refine (pr_rel_hd st m m1 g ga A nxt nxt inp outp (g_start g) skip skip ni no (Bf + zlen acc) ti to (g_how g)
                    (g_eof g) (g_past g) (g_past g) rst ao (len0 - zlen acc) pad0 pad1 p1 p2 Hfile
                    (pr_aout_ok g (len0 - zlen acc) Hgok Hm ltac:(lia)) HA0 HA63 Hfields Hmem Hz Hdisj Hrng MU1' WM1 _ _
                    (pr_aout_fields addr g (len0 - zlen acc) inp outp nxt (g_start g) skip ni no (g_how g) (g_eof g)
                       (g_past g) rst ao (Bf + zlen acc) (len0 - zlen acc) Hfields Hm)
                    Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
          - unfold ga. cbn [set_aout set_strm g_x x_have x_pos g_mode g_fd g_path g_size g_want g_direct g_seek g_err
                            g_self g_msg].
            rewrite Hh0, He0. exact GH1.
          - change (s_ain (g_strm ga)) with (s_ain (g_strm g)). rewrite Eain. exact ZP1. }
        pose proof (pr_inv_head st m m1 g ga Hinv MU1' WM1 MI1 FR1 Hgfa (pr_aout_er g _ Her) Hm
                      (pr_rd_same g ga st Hrok eq_refl eq_refl) eq_refl) as Hinva.
        destruct (Hbuf_away m1 MU1' WM1) as [Hb1 Hu1].
        eapply (pr_dec ga st m1 (Bf + zlen acc) (len0 - zlen acc)); [exact Hinva| exact Egz| exact Hh0| reflexivity| lia|
                                                                   lia| exact (pr_zs_out m1 _ _ _ _ _ _ _ _ _ ZP1)| exact Hfc|].
        intros g1 r st1 m2 v0 v1 v2 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 F1 fc1 Hinv1 Hfc1 Hpos1 Hr Heof1 Hagree.
        destruct Hpos1 as (P1 & P2 & P3 & P4 & P5). unfold ga in P1, P2, P3, P4, P5.
        cbn [set_aout set_strm g_x x_have x_pos g_seek g_skip g_fd] in P1, P2, P3, P4, P5.
        rewrite Hh0 in P4. cbv beta. cbn [fst snd].
        rewrite (pr_dec0 g1 P4). rewrite P4, Z.sub_0_r, app_nil_r.
        assert (Hb2 : u8arr psegs m2 Bf (gz_bytes acc)).
        { eapply (GzCall.u8arr_agree psegs); [exact Hb1|]. intros x Hx. apply Hagree.
          unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
        assert (Hu2 : u8arr psegs m2 (Bf + zlen acc) rest).
        { eapply (GzCall.u8arr_agree psegs); [exact Hu1|]. intros x Hx. apply Hagree. lia. }
        pose proof Hinv1 as (_ & _ & FR2 & _ & Her1 & Hm1 & Hrok1 & _).
        destruct (pr_stk st1 m2 g1 Hinv1) as [STK2 MI2].
        destruct (pr_rel st1 m2 g1 Hinv1) as (nxt1 & inp1 & outp1 & skip1 & ni1 & no1 & ti1 & to1 & rst1 & ao1 & q0 & q1 &
          r1 & r2 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1 & Hfile1 & Hgok1 & HA631 & Eain1 & Esk1).
        assert (GHd : rw_cells psegs m2 A
                  (gz_head 0 nxt1 (x_pos (g_x g1)) (g_mode g1) (g_fd g1) (addr (fst (g_path g1))) (g_size g1) (g_want g1)
                           inp1 outp1 (g_direct g1) (g_how g1) (g_start g1) (g_eof g1) (g_past g1) (g_level g1)
                           (g_strategy g1) rst1 skip1 (g_seek g1) (g_err g1) (msg_addr addr g1) (pad0_14 g1 q0) q1))
          by (rewrite <- P4; exact Hhead1).
        pose proof Hgok1 as (_ & _ & Ok3' & _ & _ & _ & _ & _ & _ & _ & Ok11' & _ & _ & _ & _ & _ & _ & Ok18' & _).
        unfold in_int in Ok11', Ok18'. unfold POS_MAX in Ok3'.
        assert (Hpd : forall m3, munch [(A, A + 136)] m2 m3 -> wmono psegs m2 m3 -> mem_inv psegs m3 ->
                  grd_frame m3 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
                  rw_cells psegs m3 A
                    (gz_head 0 nxt1 (x_pos (g_x g1) + 0) (g_mode g1) (g_fd g1) (addr (fst (g_path g1))) (g_size g1)
                             (g_want g1) inp1 outp1 (g_direct g1) (g_how g1) (g_start g1) (g_eof g1) (g_past g1)
                             (g_level g1) (g_strategy g1) rst1 skip1 (g_seek g1) (g_err g1) (msg_addr addr g1)
                             (pad0_14 g1 q0) q1) ->
                  pr_inv st1 m3 g1 /\ u8arr psegs m3 Bf (gz_bytes acc) /\ u8arr psegs m3 (Bf + zlen acc) rest).
        { intros m3 MU3 WM3 MI3 FR3 GH3. rewrite Z.add_0_r in GH3.
          assert (MU3' : munch [(A, A + 184)] m2 m3) by (exact (pr_munch_A m2 m3 A (A + 136) ltac:(lia) ltac:(lia) MU3)).
          assert (Hgf3 : gzh st1 m3 A (Some g1)).
          { refine (pr_rel_hd st1 m2 m3 g1 g1 A nxt1 nxt1 inp1 outp1 (g_start g1) skip1 skip1 ni1 no1 no1 ti1 to1
                      (g_how g1) (g_eof g1) (g_past g1) (g_past g1) rst1 ao1 ao1 q0 q1 r1 r2 Hfile1 Hgok1 HA0 HA631 Hfields1
                      Hmem1 Hz1 Hdisj1 Hrng1 MU3' WM3 _ _ Hfields1 Eain1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
                      eq_refl eq_refl eq_refl eq_refl).
            - rewrite P4. exact GH3.
            - rewrite Eain1. eapply rw_cells_transport; [exact Hzs1| exact MU3| exact WM3|].
              cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
          split; [exact (pr_inv_head st1 m2 m3 g1 g1 Hinv1 MU3' WM3 MI3 FR3 Hgf3 Her1 Hm1 Hrok1 eq_refl)|].
          pose proof (pr_sepA st1 m2 g1 Hinv1) as DA1.
          split.
          - eapply u8arr_transport; [exact Hb2| exact MU3| exact WM3|]. cbn [disjoint_from]. split; [|exact I].
            unfold gz_bytes. rewrite length_map. unfold zlen in *. unfold GZ_STATE_SIZE in DA1. lia.
          - eapply u8arr_transport; [exact Hu2| exact MU3| exact WM3|]. cbn [disjoint_from]. split; [|exact I].
            unfold GZ_STATE_SIZE in DA1. lia. }
        destruct Hr as [-> | ->].
        * (* 0: the copy loop again (at the end of the input now) *)
          replace ((len0 - zlen acc =? 0) || (0 =? -1)) with false by (symmetry; apply orb_false_iff; split; apply Z.eqb_neq; lia).
          cbv iota. apply pr_implM_of_evt.
          eapply evt_mono.
          { eapply grm_dec_more with (A := A) (k := 0) (len := len0 - zlen acc) (buf := Bf + zlen acc) (got := zlen acc);
              first [exact HAlo | exact FR2 | exact STK2 | exact GHd | exact MI2 | lia]. }
          intros ms3 (ra3 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y25 & y26 & y27 & y3 & y4 & y5 & y6 &
                      m3 & -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
          destruct (Hpd m3 MU3 WM3 MI3 FR3 GH3) as (Hinv3 & Hb3 & Hu3).
          rewrite Z.sub_0_r, !Z.add_0_r.
          eapply (IH g1 st1 m3 acc rest); [reflexivity| reflexivity| reflexivity| exact Hinv3| lia| exact Hb3| exact Hrl|
                                          exact Hu3| rewrite P1; exact Hpos| rewrite P2; exact Hseek| rewrite P5; exact Hfd|
                                          rewrite P1; exact Hp0| exact Hfc1].
        * (* -1: the exit *)
          replace ((len0 - zlen acc =? 0) || (-1 =? -1)) with true by (symmetry; apply orb_true_iff; right; reflexivity).
          cbv iota.
          eapply evt_mono.
          { eapply grm_dec_exit with (A := A) (k := 0) (r := -1) (len := len0 - zlen acc) (buf := Bf + zlen acc)
              (got := zlen acc);
              first [exact HAlo | exact FR2 | exact STK2 | exact GHd | exact MI2 | lia]. }
          intros ms3 (ra3 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 &
                      y27 & y3 & y4 & y5 & y6 & m3 & -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
          destruct (Hpd m3 MU3 WM3 MI3 FR3 GH3) as (Hinv3 & Hb3 & Hu3).
          rewrite Z.sub_0_r, !Z.add_0_r.
          eapply (pr_exit_at g1 st1 m3 acc rest); [exact Hinv3| reflexivity| lia| exact Hb3| exact Hrl| exact Hu3|
                                                  rewrite P1; exact Hpos| rewrite P2; exact Hseek| rewrite P5; exact Hfd|
                                                  rewrite P1; exact Hp0| exact Hfc1]. }
    + (* at the end of the input *)
      apply pr_read_end; [exact Hh0| exact He| exact Eain|].
      destruct ((g_how g =? GZIP) && (g_err g =? Z_OK)) eqn:Ege; cbv iota.
      * apply andb_true_iff in Ege. destruct Ege as [Ege1 Ege2]. apply Z.eqb_eq in Ege1. apply Z.eqb_eq in Ege2.
        assert (Heof1 : g_eof g = 1) by lia.
        pose proof GH0 as GHe. rewrite Ege2 in GHe.
        eapply implM_evt.
        { eapply grm_eof_err with (A := A) (len := len0 - zlen acc) (buf := Bf + zlen acc) (got := zlen acc);
            first [exact HAlo | exact GHe | exact Hzs | exact Ege1 | lia]. }
        intros ms1 (u0 & u1 & u2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & ->).
        eapply (pr_err PC_GRD_EXIT g st m); [exact Hinv| exact Ege1| exact Heof1| exact Hh0| exact Hfc|
                                            unfold PC_GRD_EXIT; lia| unfold PC_GRD_EXIT; reflexivity|].
        intros h e mg st1 m1 v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 F1 fc1 Hinv1 Hfc1 Eh He' Hagree.
        apply evt_done.
        assert (Hb1 : u8arr psegs m1 Bf (gz_bytes acc)).
        { eapply (GzCall.u8arr_agree psegs); [exact Hb|]. intros x Hx. apply Hagree.
          unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
        assert (Hu1 : u8arr psegs m1 (Bf + zlen acc) rest).
        { eapply (GzCall.u8arr_agree psegs); [exact Hu|]. intros x Hx. apply Hagree. lia. }
        eapply (pr_exit_at (pd_ge g h e mg) st1 m1 acc rest); [exact Hinv1| reflexivity| lia| exact Hb1| exact Hrl|
                                                            exact Hu1| exact Hpos| exact Hseek| exact Hfd| exact Hp0|
                                                            exact Hfc1].
      * apply pr_implM_gret. apply evt_done.
        assert (Hne : g_how g <> 2 \/ g_err g <> 0).
        { apply andb_false_iff in Ege. destruct Ege as [E|E]; apply Z.eqb_neq in E; [left| right]; exact E. }
        eapply evt_mono.
        { eapply grm_eof_skip with (A := A) (len := len0 - zlen acc) (buf := Bf + zlen acc) (got := zlen acc);
            first [exact HAlo | exact GH0 | exact Hzs | exact Hne | lia]. }
        intros ms1 (u0 & u1 & u2 & u3 & ->).
        eapply (pr_exit_at g st m acc rest); [exact Hinv| reflexivity| lia| exact Hb| exact Hrl| exact Hu| exact Hpos|
                                             exact Hseek| exact Hfd| exact Hp0| exact Hfc].
  - (* bytes in [out]: copy *)
    apply pr_read_have; [lia| exact Hh|].
    specialize (Hhv Hh).
    assert (Hol : out_live g) by (split; [lia| left; exact Hm]).
    pose proof (Ok23 Hol) as Hlo_out. rewrite Hm, Z.eqb_refl in Hlo_out.
    set (k := Z.min (len0 - zlen acc) (x_have (g_x g))) in *.
    assert (Ek : k = Z.min (len0 - zlen acc) (x_have (g_x g))) by reflexivity.
    assert (Hlb : zlen (lsub (b_data (g_out g)) (x_next (g_x g)) k) = k) by (apply pr_lsub_len; lia).
    match goal with |- (if ?cc then evt psegs ?X ?ms0 else implM psegs ?Y ?s0 ?Z ?ms0) =>
      cut (evt psegs (fun ms' => if cc then X ms' else implM psegs Y s0 Z ms') ms0);
      [destruct cc; [exact (fun H => H)| intros H; apply pr_implM_of_evt; exact H]|] end.
    eapply pr_cpy; [exact Hinv| exact Hh| lia| exact Hb| exact Hrl| exact Hu|].
    intros m1 w0 w1 w2 b0 b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 Hinv1 Hb1 Hu1. cbv beta.
    fold k in Hb1, Hu1 |- *.
    pose proof Hinv1 as (Henv1 & Hfr1 & FR1 & Hgf1 & _).
    destruct (pr_stk st m1 g Hinv1) as [STK1 MI1].
    destruct (pr_rel st m1 g Hinv1) as (nxt1 & inp1 & outp1 & skip1 & ni1 & no1 & ti1 & to1 & rst1 & ao1 & q0 & q1 &
      r1 & r2 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1 & _ & _ & _ & _ & Esk1).
    pose proof Hfields1 as (_ & Fout1 & Fnxt1 & _).
    destruct (Fout1 Hol) as (po1 & Eout1 & Eoutp1).
    pose proof (Fnxt1 Hol (fun _ => Hh)) as Enxt1.
    assert (Hpo1 : In (addr po1, addr po1 + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
    { change (In (addr po1, addr po1 + zlen (b_data (g_out g)))
                 ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. apply (in_fp addr _ (po1, zlen (b_data (g_out g)))). apply in_owned_out; [exact (proj1 Hol)| exact Eout1]. }
    pose proof Hrng1 as Hrng1'. rewrite Forall_forall in Hrng1'. pose proof (Hrng1' _ Hpo1) as Rpo1. cbn [fst snd] in Rpo1.
    assert (Hgf2 : forall m2, munch [(A, A + 136)] m1 m2 -> wmono psegs m1 m2 ->
              rw_cells psegs m2 A
                (gz_head (x_have (g_x g) - k) (nxt1 + k) (x_pos (g_x g) + k) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                         (g_size g) (g_want g) inp1 outp1 (g_direct g) (g_how g) (g_start g) (g_eof g) (g_past g)
                         (g_level g) (g_strategy g) rst1 skip1 (g_seek g) (g_err g) (msg_addr addr g)
                         (pad0_14 g q0) q1) ->
              gzh st m2 A (Some (pr_upd g k))).
    { intros m2 MU2 WM2 GH2.
      assert (MU2' : munch [(A, A + 184)] m1 m2) by (exact (pr_munch_A m1 m2 A (A + 136) ltac:(lia) ltac:(lia) MU2)).
      refine (pr_rel_hd st m1 m2 g (pr_upd g k) A nxt1 (nxt1 + k) inp1 outp1 (g_start g) skip1 skip1 ni1 no1 no1 ti1 to1
                (g_how g) (g_eof g) (g_past g) (g_past g) rst1 ao1 ao1 q0 q1 r1 r2 Hfile
                (pr_upd_ok g k Hgok (fun _ => Hhv) ltac:(lia) ltac:(lia)) HA0 HA63 Hfields1 Hmem1 Hz1 Hdisj1 Hrng1 MU2' WM2
                GH2 _ (pr_upd_fields addr g k inp1 outp1 nxt1 (g_start g) skip1 ni1 no1 (g_how g) (g_eof g) (g_past g) rst1
                         ao1 Hfields1 Hm ltac:(lia))
                Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      change (s_ain (g_strm (pr_upd g k))) with (s_ain (g_strm g)). rewrite Eain.
      eapply rw_cells_transport; [exact Hzs1| exact MU2| exact WM2|].
      cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
    pose proof (pr_sepA st m1 g Hinv1) as DA1.
    assert (Hcond : forall m2, munch [(A, A + 136)] m1 m2 -> wmono psegs m1 m2 ->
              u8arr psegs m2 Bf (gz_bytes (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k))
              /\ u8arr psegs m2 (Bf + zlen (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k)) (skipn (Z.to_nat k) rest)).
    { intros m2 MU2 WM2. rewrite pr_zlen_app, Hlb. split.
      - eapply u8arr_transport; [exact Hb1| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [|exact I].
        unfold gz_bytes. rewrite length_map.
        pose proof (pr_zlen_app acc (lsub (b_data (g_out g)) (x_next (g_x g)) k)) as Ez.
        unfold zlen in Ez, Hlb, Hl, Ek |- *. unfold GZ_STATE_SIZE in DA1. lia.
      - replace (Bf + (zlen acc + k)) with (Bf + zlen acc + k) by lia.
        eapply u8arr_transport; [exact Hu1| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [|exact I].
        rewrite length_skipn. unfold GZ_STATE_SIZE in DA1. lia. }
    destruct ((len0 - zlen acc - k =? 0) || negb (g_err g =? Z_OK)) eqn:Ec.
    + (* the last copy, or a deferred error: the exit *)
      assert (Hx : len0 - zlen acc - k = 0 \/ g_err g <> 0).
      { apply orb_true_iff in Ec. destruct Ec as [E|E]; [left; apply Z.eqb_eq; exact E|].
        right. apply negb_true_iff in E. apply Z.eqb_neq in E. exact E. }
      eapply evt_cut.
      { eapply grm_cpy_exit with (A := A) (have := x_have (g_x g)) (nxt := nxt1) (len := len0 - zlen acc)
          (buf := Bf + zlen acc) (got := zlen acc) (k := k);
          first [exact HAlo | exact FR1 | exact STK1 | exact Hhead1 | exact Hx | exact MI1 | lia]. }
      intros ms3 (ra3 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 &
                  y3 & y4 & y5 & y6 & m2 & -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2).
      pose proof (Hgf2 m2 MU2 WM2 GH2) as Hgf3.
      assert (MU2' : munch [(A, A + 184)] m1 m2) by (exact (pr_munch_A m1 m2 A (A + 136) ltac:(lia) ltac:(lia) MU2)).
      pose proof (pr_inv_head st m1 m2 g (pr_upd g k) Hinv1 MU2' WM2 MI2 FR2 Hgf3 (pr_upd_er g k Her Hm ltac:(lia)) Hm
                    (pr_rd_same g (pr_upd g k) st Hrok eq_refl eq_refl) eq_refl) as Hinv3.
      destruct (Hcond m2 MU2 WM2) as [Hb3 Hu3].
      replace (zlen acc + k) with (zlen (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k)) by (rewrite pr_zlen_app, Hlb; lia).
      replace (Bf + zlen acc + k) with (Bf + zlen (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k))
        by (rewrite pr_zlen_app, Hlb; lia).
      eapply (pr_exit_at (pr_upd g k) st m2 (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k) (skipn (Z.to_nat k) rest));
        [exact Hinv3| rewrite pr_zlen_app, Hlb; lia| lia| exact Hb3| rewrite length_skipn; lia| exact Hu3|
         unfold pr_upd; cbn [set_pos set_have set_xnext set_x g_x x_pos]; lia| exact Hseek| exact Hfd|
         unfold pr_upd; cbn [set_pos set_have set_xnext set_x g_x x_pos]; lia| exact Hfc].
    + (* a copy, then the loop again *)
      assert (Hx : len0 - zlen acc - k <> 0 /\ g_err g = 0).
      { apply orb_false_iff in Ec. destruct Ec as [E1 E2]. apply Z.eqb_neq in E1. apply negb_false_iff in E2.
        apply Z.eqb_eq in E2. exact (conj E1 E2). }
      destruct Hx as [Hx1 Hx2]. rewrite Hx2 in Hhead1.
      eapply implM_evt.
      { eapply grm_cpy_more with (A := A) (have := x_have (g_x g)) (nxt := nxt1) (len := len0 - zlen acc)
          (buf := Bf + zlen acc) (got := zlen acc) (k := k);
          first [exact HAlo | exact FR1 | exact STK1 | exact Hhead1 | exact MI1 | lia]. }
      intros ms2 (ra2 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y25 & y26 & y27 & y3 & y4 & y5 & y6 &
                  m2 & -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2).
      rewrite <- Hx2 in GH2.
      pose proof (Hgf2 m2 MU2 WM2 GH2) as Hgf3.
      assert (MU2' : munch [(A, A + 184)] m1 m2) by (exact (pr_munch_A m1 m2 A (A + 136) ltac:(lia) ltac:(lia) MU2)).
      pose proof (pr_inv_head st m1 m2 g (pr_upd g k) Hinv1 MU2' WM2 MI2 FR2 Hgf3 (pr_upd_er g k Her Hm ltac:(lia)) Hm
                    (pr_rd_same g (pr_upd g k) st Hrok eq_refl eq_refl) eq_refl) as Hinv3.
      destruct (Hcond m2 MU2 WM2) as [Hb3 Hu3].
      eapply (IH (pr_upd g k) st m2 (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k) (skipn (Z.to_nat k) rest));
        [rewrite pr_zlen_app, Hlb; lia| rewrite pr_zlen_app, Hlb; lia| rewrite pr_zlen_app, Hlb; lia| exact Hinv3| lia|
         exact Hb3| rewrite length_skipn; lia| | unfold pr_upd; cbn [set_pos set_have set_xnext set_x g_x x_pos]; lia|
         exact Hseek| exact Hfd| unfold pr_upd; cbn [set_pos set_have set_xnext set_x g_x x_pos]; lia| exact Hfc].
      replace (Bf + zlen acc + k) with (Bf + zlen (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k))
        by (rewrite pr_zlen_app, Hlb; lia).
      exact Hu3.
Qed.

(** The skip loop's continuation: -1 returns 0 bytes, else the copy loop. *)
Local Notation Ks :=
  (fun (r : G * Z) s' ms' => if snd r =? -1 then evt psegs (Q (fst r, []) s') ms'
                             else implM psegs (gz_read_loop gops gfuel gfuel (fst r) len0 []) s'
                                    (fun x s'' ms'' => evt psegs (Q (pr_fin x) s'') ms'') ms').

(** The skip loop, then the copy loop. *)
Lemma pr_skip : forall n (g : G) (st : St) (m : mem) (bs0 : list byte)
    (ra' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  pr_inv st m g -> 0 < g_skip g -> Z.of_nat (length bs0) = len0 -> u8arr psegs m Bf bs0 ->
  x_pos (g_x g) + g_skip g + len0 <= gz_used g0 + len0 -> g_fd g = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g) ->
  frm0 fc ->
  implM psegs (gz_skip_loop gops gfuel n g) st Ks
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len0) (wz (g_skip g)) a1 a2 a3 a4 a5 a6 a7
             (wz Bf) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_SKIP) fc None m (seg_rom psegs)).
Proof.
  induction n as [|n IH]; intros g st m bs0 ra' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6
    F fc Hinv Hsk Hbl Hbs Hpos Hfd Hp0 Hfc.
  { cbn [gz_skip_loop]. apply pr_implM_gunr. }
  pose proof (pr_sepA st m g Hinv) as DA.
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pr_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0.
  destruct (pr_rel st m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA63 & Eain & Esk).
  subst skip.
  destruct (Her g eq_refl Hm) as (Ehow & _ & _ & Heof & Hhv & Hsize & Hwant & _ & Herr & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & _ & _ & Ok6 & _ & _ & Ok9 & _ & Ok11 & _ & _ & _ & _ & Ok16 & Ok17 & Ok18 & _ &
                      _ & _ & _ & Ok23 & _).
  unfold in_int in Ok9, Ok11, Ok18. pose proof HB as HB'. unfold POS_MAX in Ok3, HB'.
  assert (Hseek1 : g_seek g = 1) by (rewrite Ok17; destruct (Z.eqb_spec (g_skip g) 0); [lia| reflexivity]).
  assert (Hbs_away : forall m', munch [(A, A + 184)] m m' -> wmono psegs m m' -> u8arr psegs m' Bf bs0).
  { intros m' MU WM. eapply u8arr_transport; [exact Hbs| exact MU| exact WM|]. cbn [disjoint_from]. split; [|exact I].
    unfold GZ_STATE_SIZE in DA. lia. }
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Hh0|Hh].
  - pose proof Hhead as GH0. rewrite Hh0 in GH0.
    destruct (Z.eq_dec (g_eof g) 0) as [He0|He].
    + (* gz_fetch *)
      rewrite He0 in GH0.
      apply pr_skip_fetch; [exact Hh0| exact He0|].
      eapply implM_evt.
      { eapply grs_to_fetch with (A := A); first [exact HAlo | exact GH0]. }
      intros ms1 (b1 & ->).
      pose proof (FETCHC g A Hh0) as FC. unfold gz_contract, call_contract in FC.
      eapply implM_mono.
      { change (wz GZ_FETCH) with (wz (gzio_pc FGz_fetch)).
        eapply FC; [exact Henv| cbv beta; unfold rd_live; exact (conj (conj Hgf0 eq_refl) (conj Hm (conj Her Hrok)))|
                    rewrite pr_sp'; lia| exact pr_sp_mod| exact Hfc]. }
      intros [g1 r1] st2 ms2 Hpost. unfold gz_post in Hpost.
      destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                         -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
      destruct Hres as [(Ec0 & Hr & Hm1 & Hgf1 & Her1 & Hrok1) [Hpos1 _]].
      cbn [fst snd] in Ec0, Hr, Hm1, Hgf1, Her1, Hrok1, Hpos1.
      rewrite ret_pc_even by (unfold PC_GRD_SFETCH; lia).
      destruct (pr_call_ret st st2 m m2 g g1 Hinv Hfr2 Henv2 Hgf1 Her1 Hm1 Hrok1) as [Hinv2 Hagree].
      assert (Hbs2 : u8arr psegs m2 Bf bs0).
      { eapply (GzCall.u8arr_agree psegs); [exact Hbs|]. intros x Hx. apply Hagree. lia. }
      destruct Hpos1 as (P1 & P2 & P3 & P4 & P5). rewrite Hh0 in P4.
      subst c0. rewrite pa_gzw_wz. cbv beta. cbn [fst snd].
      destruct (pr_stk st2 m2 g1 Hinv2) as [STK2 MI2]. pose proof Hinv2 as (_ & _ & FR2 & _).
      destruct (pr_rel st2 m2 g1 Hinv2) as (nxt2 & inp2 & outp2 & skip2 & ni2 & no2 & ti2 & to2 & rst2 & ao2 & q0 & q1 &
        r1' & r2' & Hhead2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Esk2).
      subst skip2.
      pose proof Hhead2 as GH2. rewrite P4 in GH2.
      destruct Hr as [Er|Er]; subst r1.
      * (* 0: the skip loop again *)
        replace ((0 =? -1) && (x_have (g_x g1) =? 0)) with false by reflexivity. cbv iota.
        replace (g_skip g1 =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite P3; lia). cbv iota.
        eapply implM_evt.
        { eapply grs_fetch_loop with (A := A) (r := 0) (have := x_have (g_x g1));
            first [exact HAlo | exact FR2 | exact STK2 | exact Hhead2 | (left; reflexivity) | exact MI2 | lia]. }
        intros ms3 (ra3 & y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 &
                    y3 & y4 & y5 & y6 & m3 & -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
        assert (MU3' : munch [(A, A + 184)] m2 m3) by (eapply munch_weaken; [|exact MU3]; intros x _; exact I).
        assert (Hgf3 : gzh st2 m3 A (Some g1)).
        { eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf1| | exact MU3| exact WM3|
                               apply Forall_forall; intros iv _; exact I].
          destruct (Her1 g1 eq_refl Hm1) as (_ & _ & E & _). exact E. }
        pose proof (pr_inv_head st2 m2 m3 g1 g1 Hinv2 MU3' WM3 MI3 FR3 Hgf3 Her1 Hm1 Hrok1 eq_refl) as Hinv3.
        eapply IH; [exact Hinv3| rewrite P3; lia| exact Hbl| | rewrite P1, P3; exact Hpos| rewrite P5; exact Hfd|
                    rewrite P1; exact Hp0| exact Hfc2].
        eapply u8arr_transport; [exact Hbs2| exact MU3| exact WM3| exact I].
      * (* -1 with [out] empty: gz_read returns 0 *)
        replace ((-1 =? -1) && (x_have (g_x g1) =? 0)) with true by (rewrite P4; reflexivity). cbv iota.
        eapply evt_mono; [eapply grs_fetch_m1 with (A := A); first [exact HAlo | exact FR2 | exact STK2 | exact GH2 |
                                                                     exact MI2 | lia]|].
        intros ms3 (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MU3 & WM3 & MI3 & STK3 & _).
        cbv beta. cbn [fst snd]. replace (-1 =? -1) with true by reflexivity. cbv iota.
        apply evt_done.
        assert (MU3' : munch [(A, A + 184)] m2 m3) by (eapply munch_weaken; [|exact MU3]; intros x _; exact I).
        eapply (pr_exit st2 m2 m3 g1 g1 []); [exact Hinv2| exact MU3'| exact WM3| exact MI3| | exact Her1| exact Hrok1|
                                              reflexivity| unfold gz_bytes; cbn [map]; apply bytes_at_nil; lia| exact Hm1|
                                              | unfold zlen; cbn; lia| | rewrite P5; exact Hfd| rewrite P1; exact Hp0|
                                              exact Hfc2].
        -- eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf1| | exact MU3| exact WM3|
                                apply Forall_forall; intros iv _; exact I].
           destruct (Her1 g1 eq_refl Hm1) as (_ & _ & E & _). exact E.
        -- replace (gz_used g1) with (x_pos (g_x g) + g_skip g)
             by (unfold gz_used; rewrite P1, P2, P3, Hseek1; reflexivity). lia.
        -- exists bs0. split; [exact Hbl|]. eapply u8arr_transport; [exact Hbs2| exact MU3| exact WM3| exact I].
    + (* at the end of the input: past = 1, skip = 0, the copy loop *)
      apply pr_skip_end; [exact Hh0| exact He| exact Eain|].
      destruct ((g_how g =? GZIP) && (g_err g =? Z_OK)) eqn:Ege; cbv iota.
      * apply andb_true_iff in Ege. destruct Ege as [Ege1 Ege2]. apply Z.eqb_eq in Ege1. apply Z.eqb_eq in Ege2.
        assert (Heof1 : g_eof g = 1) by lia.
        pose proof GH0 as GHe. rewrite Ege2 in GHe.
        eapply implM_evt.
        { eapply grs_eof_err with (A := A); first [exact HAlo | exact GHe | exact Hzs | exact Ege1 | lia]. }
        intros ms1 (u0 & u1 & u2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & ->).
        eapply (pr_err PC_GRD_SERR g st m); [exact Hinv| exact Ege1| exact Heof1| exact Hh0| exact Hfc|
                                            unfold PC_GRD_SERR; lia| unfold PC_GRD_SERR; reflexivity|].
        intros h e mg st1 m1 v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 F1 fc1 Hinv1 Hfc1 Eh He' Hagree.
        subst h. set (g1 := pd_ge g 0 e mg).
        cbv beta. cbn [fst snd]. replace (0 =? -1) with false by reflexivity. cbv iota.
        pose proof Hinv1 as (_ & _ & FR1 & _ & Her1 & Hm1 & Hrok1 & _).
        destruct (pr_stk st1 m1 g1 Hinv1) as [STK1 MI1].
        destruct (pr_rel st1 m1 g1 Hinv1) as (nxt1 & inp1 & outp1 & skip1 & ni1 & no1 & ti1 & to1 & rst1 & ao1 & q0 & q1 &
          r1 & r2 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1 & Hfile1 & Hgok1 & HA631 & Eain1 & Esk1).
        eapply evt_mono.
        { eapply grs_past with (A := A); first [exact HAlo | exact FR1 | exact STK1 | exact Hhead1 | exact MI1 | lia]. }
        intros ms2 (ra2 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y25 & y26 & y27 & y3 & y4 & y5 & y6 &
                    m2 & -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2).
        assert (MU2' : munch [(A, A + 184)] m1 m2) by (exact (pr_munch_A m1 m2 A (A + 136) ltac:(lia) ltac:(lia) MU2)).
        assert (Hgf2 : gzh st1 m2 A (Some (ps_end g1))).
        { refine (pr_rel_hd st1 m1 m2 g1 (ps_end g1) A nxt1 nxt1 inp1 outp1 (g_start g1) skip1 0 ni1 no1 no1 ti1 to1
                    (g_how g1) (g_eof g1) (g_past g1) 1 rst1 ao1 ao1 q0 q1 r1 r2 Hfile1 (ps_end_ok g1 Hgok1) HA0 HA631
                    Hfields1 Hmem1 Hz1 Hdisj1 Hrng1 MU2' WM2 GH2 _
                    (ps_end_fields addr g1 inp1 outp1 nxt1 (g_start g1) skip1 ni1 no1 (g_how g1) (g_eof g1) (g_past g1) rst1
                       ao1 Hfields1 Hm1)
                    Eain1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
          change (s_ain (g_strm (ps_end g1))) with (s_ain (g_strm g1)). rewrite Eain1.
          eapply rw_cells_transport; [exact Hzs1| exact MU2| exact WM2|].
          cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
        pose proof (pr_inv_head st1 m1 m2 g1 (ps_end g1) Hinv1 MU2' WM2 MI2 FR2 Hgf2 (ps_end_er g1 Her1) Hm1
                      (pr_rd_same g1 (ps_end g1) st1 Hrok1 eq_refl eq_refl) eq_refl) as Hinv2.
        assert (Hbs1 : u8arr psegs m1 Bf bs0).
        { eapply (GzCall.u8arr_agree psegs); [exact Hbs|]. intros x Hx. apply Hagree. lia. }
        pose proof (pr_sepA st1 m1 g1 Hinv1) as DA1.
        eapply (pr_main gfuel (ps_end g1) st1 m2 [] bs0 len0 Bf 0); [unfold zlen; cbn; lia| unfold zlen; cbn; lia|
          reflexivity| exact Hinv2| lia| unfold gz_bytes; cbn [map]; apply pr_u8arr_nil; lia| exact Hbl| |
          unfold ps_end, g1, pd_ge; cbn; lia| reflexivity| exact Hfd| unfold ps_end, g1, pd_ge; cbn; lia| exact Hfc1].
        eapply u8arr_transport; [exact Hbs1| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [|exact I].
        unfold GZ_STATE_SIZE in DA1. lia.
      * apply pr_implM_gret. apply evt_done.
        assert (Hne : g_how g <> 2 \/ g_err g <> 0).
        { apply andb_false_iff in Ege. destruct Ege as [E|E]; apply Z.eqb_neq in E; [left| right]; exact E. }
        eapply evt_mono.
        { eapply grs_eof_skip with (A := A); first [exact HAlo | exact GH0 | exact Hzs | exact Hne | lia]. }
        intros ms1 (u0 & u1 & ->).
        cbv beta. cbn [fst snd]. replace (0 =? -1) with false by reflexivity. cbv iota.
        eapply implM_evt.
        { eapply grs_past with (A := A); first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI |
                                                lia]. }
        intros ms2 (ra2 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y25 & y26 & y27 & y3 & y4 & y5 & y6 &
                    m2 & -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2).
        assert (MU2' : munch [(A, A + 184)] m m2) by (exact (pr_munch_A m m2 A (A + 136) ltac:(lia) ltac:(lia) MU2)).
        assert (Hgf2 : gzh st m2 A (Some (ps_end g))).
        { refine (pr_rel_hd st m m2 g (ps_end g) A nxt nxt inp outp (g_start g) (g_skip g) 0 ni no no ti to
                    (g_how g) (g_eof g) (g_past g) 1 rst ao ao pad0 pad1 p1 p2 Hfile (ps_end_ok g Hgok) HA0 HA63
                    Hfields Hmem Hz Hdisj Hrng MU2' WM2 GH2 _
                    (ps_end_fields addr g inp outp nxt (g_start g) (g_skip g) ni no (g_how g) (g_eof g) (g_past g) rst ao
                       Hfields Hm)
                    Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
          change (s_ain (g_strm (ps_end g))) with (s_ain (g_strm g)). rewrite Eain.
          eapply rw_cells_transport; [exact Hzs| exact MU2| exact WM2|].
          cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
        pose proof (pr_inv_head st m m2 g (ps_end g) Hinv MU2' WM2 MI2 FR2 Hgf2 (ps_end_er g Her) Hm
                      (pr_rd_same g (ps_end g) st Hrok eq_refl eq_refl) eq_refl) as Hinv2.
        eapply (pr_main gfuel (ps_end g) st m2 [] bs0 len0 Bf 0); [unfold zlen; cbn; lia| unfold zlen; cbn; lia|
          reflexivity| exact Hinv2| lia| unfold gz_bytes; cbn [map]; apply pr_u8arr_nil; lia| exact Hbl|
          exact (Hbs_away m2 MU2' WM2)| unfold ps_end; cbn; lia| reflexivity| exact Hfd| unfold ps_end; cbn; lia|
          exact Hfc].
  - (* bytes in [out]: skip in them *)
    apply pr_skip_have; [exact Hh|].
    rewrite pr_skip_have_eq.
    specialize (Hhv Hh).
    assert (Hol : out_live g) by (split; [lia| left; exact Hm]).
    pose proof Hfields as (_ & Fout & Fnxt & _).
    destruct (Fout Hol) as (po & Eout & Eoutp).
    pose proof (Fnxt Hol (fun _ => Hh)) as Enxt.
    assert (Hpo : In (addr po, addr po + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
    { change (In (addr po, addr po + zlen (b_data (g_out g)))
                 ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. apply (in_fp addr _ (po, zlen (b_data (g_out g)))). apply in_owned_out; [exact (proj1 Hol)| exact Eout]. }
    pose proof Hrng as Hrng'. rewrite Forall_forall in Hrng'. pose proof (Hrng' _ Hpo) as Rpo. cbn [fst snd] in Rpo.
    pose proof (Ok23 Hol) as Hlo_out. rewrite Hm, Z.eqb_refl in Hlo_out.
    destruct (Z_le_gt_dec (g_skip g) (x_have (g_x g))) as [Hle|Hgt].
    + (* the skip ends in [out]: the copy loop *)
      replace (Z.min (g_skip g) (x_have (g_x g))) with (g_skip g) by lia.
      replace (g_skip (ps_upd g (g_skip g)) =? 0) with true
        by (unfold ps_upd; cbn [set_skip14 set_seek set_skip g_skip]; rewrite Z.sub_diag; reflexivity).
      cbv beta iota. cbn [fst snd]. replace (0 =? -1) with false by reflexivity. cbv iota.
      eapply evt_mono.
      { eapply grs_done with (A := A) (have := x_have (g_x g)) (nxt := nxt) (rem := g_skip g);
          first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
      intros ms2 (ra2 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y25 & y26 & y27 & y3 & y4 & y5 & y6 &
                  m2 & -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2).
      assert (MU2' : munch [(A, A + 184)] m m2) by (exact (pr_munch_A m m2 A (A + 136) ltac:(lia) ltac:(lia) MU2)).
      pose proof (ps_upd_fields addr g (g_skip g) inp outp nxt (g_start g) (g_skip g) ni no (g_how g) (g_eof g) (g_past g)
                    rst ao Hfields Hm ltac:(lia)) as Hf2.
      rewrite Z.sub_diag in Hf2.
      assert (Hgf2 : gzh st m2 A (Some (ps_upd g (g_skip g)))).
      { refine (pr_rel_hd st m m2 g (ps_upd g (g_skip g)) A nxt (nxt + g_skip g) inp outp (g_start g) (g_skip g) 0 ni no no
                  ti to (g_how g) (g_eof g) (g_past g) (g_past g) rst ao ao pad0 pad1 p1 p2 Hfile
                  (ps_upd_ok g (g_skip g) Hgok (fun _ => Hhv) ltac:(lia) ltac:(lia) ltac:(unfold POS_MAX; lia)) HA0 HA63
                  Hfields Hmem Hz Hdisj Hrng MU2' WM2 GH2 _ Hf2
                  Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
        change (s_ain (g_strm (ps_upd g (g_skip g)))) with (s_ain (g_strm g)). rewrite Eain.
        eapply rw_cells_transport; [exact Hzs| exact MU2| exact WM2|].
        cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
      pose proof (pr_inv_head st m m2 g (ps_upd g (g_skip g)) Hinv MU2' WM2 MI2 FR2 Hgf2
                    (ps_upd_er g (g_skip g) Her Hm ltac:(lia)) Hm
                    (pr_rd_same g (ps_upd g (g_skip g)) st Hrok eq_refl eq_refl) eq_refl) as Hinv2.
      eapply (pr_main gfuel (ps_upd g (g_skip g)) st m2 [] bs0 len0 Bf 0); [unfold zlen; cbn; lia| unfold zlen; cbn; lia|
        reflexivity| exact Hinv2| lia| unfold gz_bytes; cbn [map]; apply pr_u8arr_nil; lia| exact Hbl|
        exact (Hbs_away m2 MU2' WM2)| unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos]; lia|
        unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_seek]; rewrite Z.sub_diag; reflexivity|
        exact Hfd| unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos]; lia| exact Hfc].
    + (* all of [out] skipped: the skip loop again *)
      replace (Z.min (g_skip g) (x_have (g_x g))) with (x_have (g_x g)) by lia.
      replace (g_skip (ps_upd g (x_have (g_x g))) =? 0) with false
        by (unfold ps_upd; cbn [set_skip14 set_seek set_skip g_skip]; symmetry; apply Z.eqb_neq; lia).
      cbv iota.
      eapply implM_evt.
      { eapply grs_more with (A := A) (have := x_have (g_x g)) (nxt := nxt) (rem := g_skip g);
          first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
      intros ms2 (ra2 & y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 &
                  y3 & y4 & y5 & y6 & m2 & -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2).
      assert (MU2' : munch [(A, A + 184)] m m2) by (exact (pr_munch_A m m2 A (A + 136) ltac:(lia) ltac:(lia) MU2)).
      assert (Hgf2 : gzh st m2 A (Some (ps_upd g (x_have (g_x g))))).
      { refine (pr_rel_hd st m m2 g (ps_upd g (x_have (g_x g))) A nxt (nxt + x_have (g_x g)) inp outp (g_start g) (g_skip g)
                  (g_skip g - x_have (g_x g)) ni no no ti to (g_how g) (g_eof g) (g_past g) (g_past g) rst ao ao pad0 pad1 p1
                  p2 Hfile (ps_upd_ok g (x_have (g_x g)) Hgok (fun _ => Hhv) ltac:(lia) ltac:(lia) ltac:(unfold POS_MAX; lia))
                  HA0 HA63 Hfields Hmem Hz Hdisj Hrng MU2' WM2 GH2 _
                  (ps_upd_fields addr g (x_have (g_x g)) inp outp nxt (g_start g) (g_skip g) ni no (g_how g) (g_eof g)
                     (g_past g) rst ao Hfields Hm ltac:(lia))
                  Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
        change (s_ain (g_strm (ps_upd g (x_have (g_x g))))) with (s_ain (g_strm g)). rewrite Eain.
        eapply rw_cells_transport; [exact Hzs| exact MU2| exact WM2|].
        cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
      pose proof (pr_inv_head st m m2 g (ps_upd g (x_have (g_x g))) Hinv MU2' WM2 MI2 FR2 Hgf2
                    (ps_upd_er g (x_have (g_x g)) Her Hm ltac:(lia)) Hm
                    (pr_rd_same g (ps_upd g (x_have (g_x g))) st Hrok eq_refl eq_refl) eq_refl) as Hinv2.
      eapply IH; [exact Hinv2| unfold ps_upd; cbn [set_skip14 set_seek set_skip g_skip]; lia| exact Hbl|
                  exact (Hbs_away m2 MU2' WM2)|
                  unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos g_skip]; lia|
                  exact Hfd| unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos]; lia|
                  exact Hfc].
Qed.

(** gz_read's entry with [len0 <> 0]: a pending skip (the skip loop), then the copy loop. *)
Lemma pr_entry : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (bs : list byte),
  gzh sE mE A (Some g0) -> gz_er (Some g0) -> g_mode g0 = GZ_READ -> rd_ok rd_eof (Some g0) sE ->
  client c sE sp Bf len0 -> Z.of_nat (length bs) = len0 -> u8arr psegs mE Bf bs -> gz_room (Some g0) len0 ->
  frm0 fc ->
  implM psegs (gz_skip_pending gops gfuel g0) sE Ks
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz Bf) (wz len0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GZ_RD) fc None mE (seg_rom psegs)).
Proof.
  intros t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc bs Hgf Her Hm Hrok Hcl Hbl Hbs Hroom Hfc. laws.
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g0 eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g0 eq_refl Hm) as (_ & _ & Eain & _).
  pose proof Hfields as (_ & _ & _ & _ & _ & Esk & _). subst skip.
  pose proof Hgok as (_ & _ & Ok3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & Ok17 & _).
  unfold POS_MAX in Ok3.
  pose proof (gz_room_ok g0 len0 Hgok Hroom) as Hroom'. unfold POS_MAX in Hroom'.
  pose proof (Lstk _ _ _ _ _ _ _ HenvE) as STK. pose proof (Lmi _ _ _ _ _ _ _ HenvE) as MI.
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hbelow.
  change (fp_of addr (own (Some g0))) with (gz_fp addr dblocks iblocks g0) in Hbelow.
  (* the frame push: the invariant at the frame's sp, the buffer untouched *)
  assert (Hpush : forall m1, munch [(lo, bv_unsigned sp)] mE m1 -> wmono psegs mE m1 -> mem_inv psegs m1 ->
            grd_frame m1 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> pr_inv sE m1 g0 /\ u8arr psegs m1 Bf bs).
  { intros m1 MU WM MI1 FR1.
    assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g0))) mE m1).
    { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    split.
    - refine (conj _ (conj (Lloc c sE mE m1 sp [(Bf, Bf + len0)] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia]))
                       (conj FR1 (conj _ (conj Her (conj Hm (conj Hrok Hcl))))))).
      + exact (Lpush c sE mE m1 _ sp (wz (bv_unsigned sp + -112)) tp lo HenvE ltac:(rewrite pr_sp'; lia) MU' WM MI1).
      + eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU| exact WM|].
        eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
        split; [lia| exact I].
    - eapply u8arr_transport; [exact Hbs| exact MU| exact WM|]. cbn [disjoint_from]. split; [lia| exact I]. }
  destruct (Z.eq_dec (g_skip g0) 0) as [Ek0|Ek].
  - (* no skip pending: the copy loop *)
    assert (Es0 : g_seek g0 = 0) by (rewrite Ok17, Ek0; reflexivity).
    unfold gz_skip_pending. rewrite Ek0. cbn [negb Z.eqb].
    apply pr_implM_gret. cbv beta. cbn [fst snd]. replace (0 =? -1) with false by reflexivity. cbv iota.
    pose proof Hhead as GH0. rewrite Ek0 in GH0.
    eapply evt_mono.
    { eapply grd_noskip with (A := A) (have := x_have (g_x g0)) (nxt := nxt) (len := len0) (buf := Bf);
        first [exact HAlo | exact STK | exact GH0 | exact MI | lia]. }
    intros ms1 H1.
    destruct H1 as (ra1 & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y20 & y25 & y26 & y27 & u3 & u4 & u5 & u6 &
                    m1 & -> & FR1 & STK1 & _ & MU1 & WM1 & MI1).
    destruct (Hpush m1 MU1 WM1 MI1 FR1) as [Hinv1 Hbs1].
    eapply (pr_main gfuel g0 sE m1 [] bs len0 Bf 0); [unfold zlen; cbn; lia| unfold zlen; cbn; lia| reflexivity|
      exact Hinv1| lia| unfold gz_bytes; cbn [map]; apply pr_u8arr_nil; lia| exact Hbl| exact Hbs1|
      rewrite (gz_used_ok g0 Hgok), Ek0; lia| exact Es0| reflexivity| lia| exact Hfc].
  - (* a skip pending: the skip loop *)
    unfold gz_skip_pending, gz_skip.
    replace (negb (g_skip g0 =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Ek); reflexivity). cbv iota.
    apply pr_implM_of_evt.
    eapply evt_mono.
    { eapply grd_toskip with (A := A) (have := x_have (g_x g0)) (nxt := nxt) (len := len0) (buf := Bf);
        first [exact HAlo | exact STK | exact Hhead | exact MI | lia]. }
    intros ms1 (ra1 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 &
                u3 & u4 & u5 & u6 & m1 & -> & FR1 & STK1 & _ & MU1 & WM1 & MI1).
    destruct (Hpush m1 MU1 WM1 MI1 FR1) as [Hinv1 Hbs1].
    eapply (pr_skip gfuel g0 sE m1 bs); [exact Hinv1| lia| exact Hbl| exact Hbs1|
      rewrite (gz_used_ok g0 Hgok); lia| reflexivity| lia| exact Hfc].
Qed.

End Paths.

Theorem gz_read_ok :
  gz_read_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client
    rd_eof.
Proof.
  unfold gz_read_stmt, gz_contract, call_contract. intros g file Bf len Hlen Hroom.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (Hlive & Ha1 & Ha2 & HBf0 & HBf63 & Hcl & bs & Hbl & Hbs).
  destruct Hlive as ([Hf Ha0] & Hmode & Her & Hrok).
  subst a1 a2. laws.
  change (wz (gzio_pc FGz_read)) with (wz GZ_RD).
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  pose proof (client_stack c s m _ sp tp lo Bf len Henv Hcl) as HBfs.
  destruct (Z.eq_dec len 0) as [E0|Hl0].
  - (* len = 0: 0 at once *)
    rewrite E0. unfold gz_read. replace (0 =? 0) with true by reflexivity. cbv iota. apply pr_implM_gret.
    pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
    eapply evt_mono; [eapply grd_len0; first [exact HAlo | exact STK | exact MI | lia]|].
    intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & STK' & _).
    assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m').
    { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    destruct (Lown c s m m' _ sp tp lo Henv MU' WM MI') as [Henv' Hfr'].
    destruct (Her g eq_refl Hmode) as (_ & _ & Eain & _).
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv'|].
    split; [exact (Lmono c s s m m' sp sp [] _ Hfr' ltac:(lia) (fun x _ => I))|].
    split; [apply keeps_nil|].
    cbn [fst snd]. split; [reflexivity|]. split.
    + unfold rd_after. split; [|exact (conj Her Hrok)].
      eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hf0| exact Eain| exact MU| exact WM|].
      eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
      split; [lia| exact I].
    + split; [unfold gz_bytes; cbn [map]; apply bytes_at_nil; lia|]. split; [exact Hmode| split; [lia|]].
      split; [unfold zlen; cbn; lia|].
      split; [exists []; split; [reflexivity| apply pr_u8arr_nil; lia]| split; [reflexivity| lia]].
  - apply pr_model_read; [exact Hl0|].
    pose proof (gz_room_ok g len Hgok Hroom) as HB0.
    eapply (pr_entry ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g (addr (g_self g)) Bf len);
      first [exact HAlo | exact Henv | exact Hlo | exact Hsp | exact Hlo0 | exact Hsp63 | exact HAlo | exact Hnz | exact HBf0 |
             exact HBf63 | exact HBfs | exact Hf0 | exact Her | exact Hmode | exact Hrok | exact Hcl | exact Hbl |
             exact Hbs | exact Hroom | exact Hfc | (rewrite (gz_used_ok g Hgok); lia) | lia].
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_read with x.have = 0 (gzgetc's call): nothing copied                   *)
(* ------------------------------------------------------------------------- *)

(** gz_fetch and gz_decomp keep [x.have] ([same_pos]) and gz_error leaves it 0, so with [x.have = 0] at the entry
    neither loop reaches its copy arm: no byte is copied and no caller memory is written. *)
Section Paths0.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g0 : G).
Variables (A Bf len0 : Z).
Hypothesis HenvE : env c sE mE (own (Some g0)) sp tp lo.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGz_read.
Hypothesis HspE : bv_unsigned sp mod 16 = 0.
Hypothesis Hlo0 : 0x60000 <= lo.
Hypothesis Hsp63 : bv_unsigned sp < 2 ^ 63.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis HA0 : 0 < A.
Hypothesis Hlen0 : 0 < len0 < 2 ^ 31.
Hypothesis HBf0 : 0 <= Bf < 2 ^ 63.

Local Notation Q0 := (gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c sE mE lo
                        [] [] (fun r : G * list Z => own (Some (fst r)))
                        (fun r s' m' a0' => a0' = wz 0 /\ snd r = []
                           /\ rd_after psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof A
                                (Some (fst r)) s' m'
                           /\ g_mode (fst r) = GZ_READ /\ gz_used (fst r) <= gz_used g0 /\ g_fd (fst r) = g_fd g0
                           /\ x_pos (g_x g0) <= x_pos (g_x (fst r)))).

Lemma pr0_sp' : bv_unsigned (wz (bv_unsigned sp + -112)) = bv_unsigned sp - 112.
Proof. rewrite unsigned_lit; lia. Qed.

Lemma pr0_sp_mod : bv_unsigned (wz (bv_unsigned sp + -112)) mod 16 = 0.
Proof.
  rewrite pr0_sp'. rewrite <- (Z.mod_add (bv_unsigned sp - 112) 7 16) by lia.
  replace (bv_unsigned sp - 112 + 7 * 16) with (bv_unsigned sp) by lia. exact HspE.
Qed.

(** At gz_read's loops and calls, nothing pending in [out]. *)
Definition pr0_inv (st : St) (m : mem) (g : G) : Prop :=
  env c st m (own (Some g)) (wz (bv_unsigned sp + -112)) tp lo /\ frame c sE st mE m sp []
  /\ grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 /\ gzh st m A (Some g) /\ gz_er (Some g)
  /\ g_mode g = GZ_READ /\ rd_ok rd_eof (Some g) st /\ x_have (g_x g) = 0.

Lemma pr0_stk : forall st m g, pr0_inv st m g -> stk psegs m lo (bv_unsigned sp + -112) /\ mem_inv psegs m.
Proof.
  intros st m g (Henv & _). laws. split.
  - pose proof (Lstk _ _ _ _ _ _ _ Henv) as S. rewrite pr0_sp' in S.
    replace (bv_unsigned sp - 112) with (bv_unsigned sp + -112) in S by lia. exact S.
  - exact (Lmi _ _ _ _ _ _ _ Henv).
Qed.

Lemma pr0_env_sp : forall st m g, pr0_inv st m g -> env c st m (own (Some g)) sp tp lo.
Proof.
  intros st m g Hinv. destruct (pr0_stk st m g Hinv) as [STK _]. destruct Hinv as (Henv & _ & [j FR] & _). laws.
  pose proof (pf_frame_stk m lo (bv_unsigned sp) 112 _ STK FR eq_refl ltac:(lia)) as STKt.
  exact (Lpop c st m _ sp (wz (bv_unsigned sp + -112)) tp lo sE mE _ Henv HenvE ltac:(rewrite pr0_sp'; lia)
           ltac:(rewrite pr0_sp'; exact STKt)).
Qed.

Lemma pr0_call_ret : forall st st' m m' g g',
  pr0_inv st m g -> frame c st st' m m' (wz (bv_unsigned sp + -112)) [] ->
  env c st' m' (own (Some g')) (wz (bv_unsigned sp + -112)) tp lo ->
  gzh st' m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st' ->
  x_have (g_x g') = 0 -> pr0_inv st' m' g'.
Proof.
  intros st st' m m' g g' (Henv & Hfr & [j FR] & _) Hfr' Henv' Hgf' Her' Hm' Hrok' Hh'. laws.
  refine (conj Henv' (conj _ (conj _ (conj Hgf' (conj Her' (conj Hm' (conj Hrok' Hh'))))))).
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st' m m' sp (wz (bv_unsigned sp + -112)) [] [] Hfr'
                                            ltac:(rewrite pr0_sp'; lia) (fun x H => H))).
  - exists j. eapply pa_rw_cells_eq; [exact FR|]. intros x Hx. eapply Labove; [exact Hfr'| rewrite pr0_sp'; lia| exact I].
Qed.

Lemma pr0_munch_head : forall m m' g, A = addr (g_self g) -> munch [(A, A + 184)] m m' ->
  forall o, munch ((lo, o) :: fp_of addr (own (Some g))) m m'.
Proof.
  intros m m' g Hfile MU o. eapply munch_weaken; [|exact MU]. intros x Hx.
  cbn [outside fp_of map owned gz_allocs fst snd] in Hx |- *. destruct Hx as [_ [Hx _]]. rewrite <- Hfile in Hx.
  split; [unfold GZ_STATE_SIZE in Hx; lia| exact I].
Qed.

Lemma pr0_munch_A : forall (m m' : mem) a b, A <= a -> b <= A + 184 -> munch [(a, b)] m m' -> munch [(A, A + 184)] m m'.
Proof.
  intros m m' a b Ha Hb MU. eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *.
  destruct Hx as [Hx _]. split; [lia| exact I].
Qed.

Lemma pr0_inv_head : forall st m m' g g', pr0_inv st m g -> munch [(A, A + 184)] m m' -> wmono psegs m m' ->
  mem_inv psegs m' -> grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  gzh st m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st ->
  own (Some g') = own (Some g) -> x_have (g_x g') = 0 -> pr0_inv st m' g'.
Proof.
  intros st m m' g g' (Henv & Hfr & _ & Hgf & _) MU WM MI FR Hgf' Her' Hm' Hrok' Eo Hh'. laws.
  destruct Hgf as [[Hfile _] _].
  destruct (Lown c st m m' _ _ tp lo Henv (pr0_munch_head m m' g Hfile MU _) WM MI) as [Henv1 Hfr1].
  refine (conj _ (conj _ (conj FR (conj Hgf' (conj Her' (conj Hm' (conj Hrok' Hh'))))))).
  - rewrite Eo. exact Henv1.
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp (wz (bv_unsigned sp + -112)) [] [] Hfr1
                                            ltac:(rewrite pr0_sp'; lia) (fun x H => H))).
Qed.

Lemma pr0_exit : forall st m m' g g' (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pr0_inv st m g -> munch [(A, A + 184)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  gzh st m' A (Some g') -> gz_er (Some g') -> rd_ok rd_eof (Some g') st -> own (Some g') = own (Some g) ->
  g_mode g' = GZ_READ -> gz_used g' <= gz_used g0 -> g_fd g' = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g') -> frm0 fc ->
  Q0 (g', []) st (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                         t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom psegs)).
Proof.
  intros st m m' g g' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hinv MU WM MI Hgf' Her' Hrok' Eo Hm' Hused Hfd' Hp'
    Hfc.
  pose proof (pr0_env_sp st m g Hinv) as Hsp. destruct Hinv as (_ & Hfr & _ & Hgf & _). laws.
  destruct Hgf as [[Hfile _] _].
  destruct (Lown c st m m' _ sp tp lo Hsp (pr0_munch_head m m' g Hfile MU _) WM MI) as [Henv1 Hfr1].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [cbn [fst]; rewrite Eo; exact Henv1|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp sp [] [] Hfr1 ltac:(lia) (fun x H => H)))|].
  split; [apply keeps_nil|].
  cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|].
  split; [unfold rd_after; exact (conj Hgf' (conj Her' Hrok'))|].
  split; [exact Hm'| split; [exact Hused| split; [exact Hfd'| exact Hp']]].
Qed.

Lemma pr0_rel : forall st m g, pr0_inv st m g ->
  exists nxt inp outp skip ni no ti to rst ao pad0 pad1 p1 p2,
    rw_cells psegs m A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                          (g_size g) (g_want g) inp outp (g_direct g) (g_how g) (g_start g) (g_eof g) (g_past g)
                          (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g)
                          (pad0_14 g pad0) pad1)
    /\ rw_cells psegs m (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2)
    /\ gz_fields addr g inp outp nxt (g_start g) skip ni no (g_how g) (g_eof g) (g_past g) rst ao
    /\ gz_mem psegs addr dblocks iblocks m g inp outp ni
    /\ gz_zstate psegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to
    /\ ivs_disjoint (gz_fp addr dblocks iblocks g)
    /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g)
    /\ A = addr (g_self g) /\ gz_ok g /\ A + GZ_STATE_SIZE < 2 ^ 63 /\ s_ain (g_strm g) = 0 /\ skip = g_skip g.
Proof.
  intros st m g (_ & _ & _ & Hgz & Her & Hm & _).
  destruct Hgz as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as (Hgok & H0 & H1).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  pose proof Hf as (_ & _ & _ & Hfrd & _ & Hsk & _). destruct (Hfrd Hm) as (Est & Ehw & Eef & Eps).
  subst start how eof past.
  rewrite Eain in Hzs.
  exists nxt, inp, outp, skip, ni, no, ti, to, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead|]. split; [exact Hzs|]. split; [exact Hf|]. split; [exact Hmem|]. split; [exact Hz|].
  split; [exact Hdisj|]. split; [exact Hrng|]. split; [exact Hfile|]. split; [exact Hgok|].
  split; [exact H1|]. split; [exact Eain| exact Hsk].
Qed.

(** The exit with [lft] left and nothing copied. *)
Lemma pr0_exit_at : forall (g : G) (st : St) (m : mem) (lft : Z)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  pr0_inv st m g -> 0 <= lft < 2 ^ 31 ->
  x_pos (g_x g) <= gz_used g0 -> g_seek g = 0 -> g_fd g = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g) -> frm0 fc ->
  evt psegs (Q0 (pr_fin (g, [], lft)) st)
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz lft) a0 a1 a2 a3 a4 a5 a6 a7
             (wz Bf) (wz 0) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_EXIT) fc None m (seg_rom psegs)).
Proof.
  intros g st m lft ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 F fc
    Hinv Hl Hpos Hseek Hfd Hp0 Hfc.
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hh0).
  destruct (pr0_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0.
  destruct (pr0_rel st m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA63 & Eain & Esk).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok11 & _). unfold in_int in Ok11.
  unfold pr_fin. cbn [fst snd].
  destruct (Z.eq_dec lft 0) as [L0|L0]; [|destruct (Z.eq_dec (g_eof g) 0) as [E0|E0]].
  1, 2: replace (negb (lft =? 0) && negb (g_eof g =? 0)) with false
          by (first [rewrite L0; reflexivity| rewrite E0; destruct (lft =? 0); reflexivity]); cbv iota;
        eapply evt_mono;
        [eapply grm_exit_nopast with (A := A) (have := x_have (g_x g)) (nxt := nxt) (len := lft) (got := 0);
           first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]|];
        intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 & -> & MU2 & WM2 & MI2 &
                    STK2 & GH2);
        assert (MU2' : munch [(A, A + 184)] m m2) by (eapply munch_weaken; [|exact MU2]; intros x _; exact I);
        (eapply (pr0_exit st m m2 g g); [exact Hinv| exact MU2'| exact WM2| exact MI2| | exact Her| exact Hrok| reflexivity|
                                         exact Hm| rewrite (pr_used0 g Hseek); lia| exact Hfd| exact Hp0| exact Hfc]);
        eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU2| exact WM2|
                             apply Forall_forall; intros iv _; exact I].
  - replace (negb (lft =? 0) && negb (g_eof g =? 0)) with true
      by (rewrite (proj2 (Z.eqb_neq _ _) L0), (proj2 (Z.eqb_neq _ _) E0); reflexivity).
    cbv iota.
    eapply evt_mono.
    { eapply grm_exit_past with (A := A) (have := x_have (g_x g)) (nxt := nxt) (len := lft) (got := 0);
        first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 & -> & MU2 & WM2 & MI2 & STK2 & GH2).
    assert (MU2' : munch [(A, A + 184)] m m2) by (exact (pr0_munch_A m m2 A (A + 136) ltac:(lia) ltac:(lia) MU2)).
    eapply (pr0_exit st m m2 g (set_past 1 g)); [exact Hinv| exact MU2'| exact WM2| exact MI2| | exact (pr_past_er g Her)|
                                                exact (pr_rd_same g (set_past 1 g) st Hrok eq_refl eq_refl)| reflexivity|
                                                exact Hm| rewrite (pr_used0 (set_past 1 g) Hseek);
                                                cbn [set_past g_x x_pos]; lia| exact Hfd| exact Hp0| exact Hfc].
    refine (pr_rel_hd st m m2 g (set_past 1 g) A nxt nxt inp outp (g_start g) skip skip ni no no ti to (g_how g) (g_eof g)
              (g_past g) 1 rst ao ao pad0 pad1 p1 p2 Hfile (pr_past_ok g Hgok) HA0 HA63 Hfields Hmem Hz Hdisj Hrng MU2' WM2
              GH2 _ (pr_past_fields addr g inp outp nxt (g_start g) skip ni no (g_how g) (g_eof g) (g_past g) rst ao Hfields Hm)
              Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
    change (s_ain (g_strm (set_past 1 g))) with (s_ain (g_strm g)). rewrite Eain.
    eapply rw_cells_transport; [exact Hzs| exact MU2| exact WM2|].
    cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia.
Qed.

(** gz_error(state, Z_BUF_ERROR, "unexpected end of file"), returning to [R] inside gz_read's frame. *)
Lemma pr0_err : forall (R : Z) (g : G) (st : St) (m : mem)
    (s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (K : G -> St -> machine_state -> Prop),
  pr0_inv st m g -> g_how g = GZIP -> g_eof g = 1 -> frm0 fc -> 0 <= R < 2 ^ 64 -> R mod 2 = 0 ->
  (forall (h e : Z) (mg : option (ptr * list Z)) (st1 : St) (m1 : mem)
          (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F1 : bvmap 5 word) (fc1 : bv 32),
     pr0_inv st1 m1 (pd_ge g h e mg) -> frm0 fc1 -> h = 0 ->
     K (pd_ge g h e mg) st1
       (MS (mkR (wz R) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7
                s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6) F1 (wz R) fc1 None m1 (seg_rom psegs))) ->
  implM psegs (gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)) st K
    (MS (mkR (wz R) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) s1v (wz A) (wz (-5)) (wz GDC_MSG_EOF)
             a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6) F (wz GZ_ERROR_FN) fc None m
        (seg_rom psegs)).
Proof.
  laws. intros R g st m s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc K
    INV Ehow Heof1 Hfc HR64 HR KK.
  pose proof INV as (Henv & Hfr & [j FR] & Hgz & Her & Hm & Hrok & Hhv0).
  destruct (pr0_stk st m g INV) as [STK MI].
  pose proof pr0_sp' as Hspi. pose proof pr0_sp_mod as Hsp112.
  pose proof Hgz as Hgz0. destruct Hgz as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct (Her g eq_refl Hm) as (EL & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & Hob &
                                  Hjk & Hbuf).
  assert (Hsz : g_size g <> 0).
  { destruct EL as [E|(_ & _ & S)]; [|exact S]. rewrite Ehow in E. unfold GZIP, LOOK in E. lia. }
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  assert (Hsrc : s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) by (intros N; contradiction).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hinterr & _ & _ & _ & _ & _ &
                      Hpc & Hplen & _).
  pose proof (pd_own_err_perm dblocks iblocks g Hsz) as HOperm.
  assert (Hpin : In (fst (g_path g), zlen (snd (g_path g)) + 1) (pd_own_err dblocks iblocks g)).
  { unfold pd_own_err. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  pose proof (pd_own_err_sep addr dblocks iblocks g Hsz Hdisj) as HOdisj.
  assert (Hmsgr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs Em.
    pose proof (proj1 (Forall_forall _ _) Hrng (addr p, addr p + (zlen bs + 1))
                  (in_gzfp_owned addr dblocks iblocks g _
                     (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs Em))))
      as H.
    cbn [fst snd] in H. unfold zlen in H. lia. }
  assert (Hpath : cstr psegs m (addr (fst (g_path g))) (snd (g_path g))).
  { pose proof Hmem as (_ & _ & _ & Hp & _). split; [exact (proj1 Hp)| exact Hpc]. }
  pose proof (ERR g Z_BUF_ERROR (Some msg_unexpected_eof) GDC_MSG_EOF (pd_own_err dblocks iblocks g) nxt inp outp start
                skip how eof past rst pad0 pad1 ltac:(unfold in_int, Z_BUF_ERROR; lia) Hinterr
                ltac:(rewrite <- Hfile; exact HA') ltac:(rewrite <- Hfile; exact HA63) Hplen Hpin HOdisj Hmok Hmsgr) as GE.
  cbv zeta in GE. unfold call_contract in GE.
  change (wz GZ_ERROR_FN) with (wz (gzio_pc FGz_error)).
  assert (Henv' : env c st m ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ pd_own_err dblocks iblocks g)
                    (wz (bv_unsigned sp + -112)) tp lo).
  { eapply Lperm; [exact HOperm| exact Henv]. }
  destruct (pd_lit_eof m MI) as (Lc & Lro & Lsl).
  eapply implM_mono.
  { eapply GE; [exact Henv' | | rewrite Hspi; lia | exact Hsp112 | exact Hfc].
    cbv beta. split; [|split; [|split; [|split]]].
    - rewrite <- Hfile. exact Hhead.
    - exact Hpath.
    - rewrite <- Hfile. reflexivity.
    - rewrite pa_gzw_wz. reflexivity.
    - split; [exact Lc|]. split; [exact Lro|]. split; [vm_compute; discriminate|]. split; [reflexivity| intros _; exact Lsl]. }
  intros g' s' ms' Hp. unfold gz_post in Hp.
  destruct Hp as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F' & fc' & m' & -> &
                  Hfc' & Henv2 & Hfr2 & Hk2 & (Her2 & Hmok2 & Hhead2 & Hmsg2)).
  rewrite (ret_pc_even R HR64 HR).
  destruct Her2 as (h & e' & mg & Eg' & He' & Hh'). subst g'.
  change (set_msg mg (set_err e' (set_have h g))) with (pd_ge g h e' mg) in *.
  assert (Eh0 : h = 0) by (destruct Hh' as [E|E]; [exact E| rewrite E; exact Hhv0]).
  assert (KA : In (A + GZ_OFF_STRM, A + GZ_STATE_SIZE)
                  ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE)
                   :: fp_of addr (pd_own_err dblocks iblocks g)))
    by (left; rewrite Hfile; reflexivity).
  assert (KPe : keeps psegs (pd_kept addr dblocks iblocks g) m m').
  { eapply keeps_sub; [exact Hk2|]. apply not_outside_sub. constructor.
    + exists (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
      cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    + apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). right. apply in_fp.
      unfold pd_own_err. apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; exact Hpn|].
      apply in_or_app. right. apply in_or_app. right. exact Hpn. }
  pose proof Hfields as (_ & Hfo & _). destruct (Hfo (conj Hsz (or_introl Hm))) as (po' & Epo' & Eoutp).
  assert (Hout_e : In (po', zlen (b_data (g_out g))) (pd_own_err dblocks iblocks g)).
  { unfold pd_own_err, buf_allocs. rewrite Epo'. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
  pose proof (in_fp addr _ _ Hout_e) as Hoi. cbn [fst snd] in Hoi.
  assert (U2 : u8arr psegs m' outp (gz_bytes (b_data (g_out g)))).
  { pose proof Hmem as (_ & Hou & _). specialize (Hou (conj Hsz (or_introl Hm))).
    apply (GzCall.u8arr_agree psegs m m' _ _ Hou).
    eapply keeps_agree_iv; [exact Hk2| right; exact Hoi| lia|].
    unfold gz_bytes, zlen. rewrite length_map. lia. }
  assert (ZP2 : rw_cells psegs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { rewrite <- Hfile. eapply pa_keeps_cells; [exact Hzs| exact Hk2| exact KA| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  rewrite Hfile in Hz.
  assert (T2 : pr0_inv s' m' (pd_ge g h e' mg)).
  { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj Hm (conj _ _))))))).
    - eapply Lperm; [exact (pd_ge_perm dblocks iblocks g h e' mg Hsz)| exact Henv2].
    - eapply Ltrans; [exact Hfr| eapply Lmono; [exact Hfr2| rewrite Hspi; lia| intros x Hx; exact Hx]].
    - exists j. apply (pa_rw_cells_eq psegs m m' _ _ FR). intros x Hx. eapply Labove; [exact Hfr2| rewrite Hspi; lia| exact I].
    - split.
      + split; [exact Hfile|]. rewrite Hfile.
        refine (pd_ge_rel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_keeps zri_keeps m m' g h e' mg nxt
                  inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 Hh' Hfields Hmem Hz Hdisj Hrng ZP2 Hm
                  Hsz Hsrc KPe U2 Hhead2 _).
        intros p bs Em. exact (Hmsg2 p bs Em).
      + intros g1 E. injection E as <-. split; [| split; assumption].
        apply pd_ge_ok; [exact Hgok| exact Hh'|]. destruct He' as [-> | ->]; unfold in_int, Z_BUF_ERROR, Z_MEM_ERROR; lia.
    - intros g1 E Hm1. injection E as <-.
      exact (pd_ge_er g h e' mg (Her g eq_refl) Hm He' (fun _ => conj Heof1 Ehow) Hh' Hmok2 Hm1).
    - intros g1 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok g eq_refl Hm)).
    - change (h = 0). exact Eh0. }
  eapply KK; [exact T2| exact Hfc'| exact Eh0].
Qed.

(** gz_decomp(state) into [Bo] for [k] bytes: the handle it returns, nothing produced. *)
Lemma pr0_dec : forall (g : G) (st : St) (m : mem) (Bo k : Z)
    (s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (K : G * list Z * Z -> St -> machine_state -> Prop),
  pr0_inv st m g -> g_how g = GZIP -> s_aout (g_strm g) = k -> 0 <= k < 2 ^ 31 ->
  0 <= Bo < 2 ^ 63 -> rw_cells psegs m (A + GZ_OFF_STRM + 24) [C8 (wz Bo); C4 (wz k)] -> frm0 fc ->
  (forall (g1 : G) (r : Z) (st1 : St) (m1 : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
          (F1 : bvmap 5 word) (fc1 : bv 32),
     pr0_inv st1 m1 g1 -> frm0 fc1 -> same_pos g g1 -> (r = 0 \/ r = -1) -> (r = 0 -> g_eof g1 = 1) ->
     K (g1, [], r) st1
       (MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) s1v (wz r) a1 a2 a3 a4 a5 a6 a7
                s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6) F1 (wz PC_GRD_MDEC) fc1 None m1 (seg_rom psegs))) ->
  implM psegs (gz_decomp gops gfuel g true) st K
    (MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) s1v (wz A) a1 a2 a3 a4 a5 a6 a7
             s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6) F (wz GDC_DECOMP) fc None m (seg_rom psegs)).
Proof.
  intros g st m Bo k s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc K
    INV Ehow Eao Hk HBo Hc Hfc KK.
  pose proof INV as (Henv & Hfr & FR & Hgz & Her & Hm & Hrok & Hhv0).
  pose proof Hgz as Hgz0. destruct Hgz as [[Hfile _] _].
  pose proof (DECOMP g A Bo true Ehow Hhv0 ltac:(lia) HBo) as DC. unfold gz_contract, call_contract in DC.
  eapply implM_mono.
  { change (wz GDC_DECOMP) with (wz (gzio_pc FGz_decomp)).
    eapply DC; [exact Henv| | rewrite pr0_sp'; lia| exact pr0_sp_mod| exact Hfc].
    cbv beta. split; [unfold rd_live; exact (conj (conj Hgz0 eq_refl) (conj Hm (conj Her Hrok)))|].
    rewrite Eao. exact Hc. }
  intros [[g1 got] r] st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
  destruct Hres as [[(Ec0 & Hr & Hm1 & Hgf1 & Her1 & Hrok1) [Hpos1 _]] [Heof1 Hgot]].
  cbn [fst snd] in Ec0, Hr, Hm1, Hgf1, Her1, Hrok1, Hpos1, Heof1, Hgot.
  rewrite ret_pc_even by (unfold PC_GRD_MDEC; lia).
  assert (Hh1 : x_have (g_x g1) = 0) by (destruct Hpos1 as (_ & _ & _ & P4 & _); rewrite P4; exact Hhv0).
  pose proof (pr0_call_ret st st2 m m2 g g1 INV Hfr2 Henv2 Hgf1 Her1 Hm1 Hrok1 Hh1) as Hinv2.
  subst got c0. rewrite pa_gzw_wz.
  eapply KK; [exact Hinv2| exact Hfc2| exact Hpos1| exact Hr| exact Heof1].
Qed.

(** The copy loop with nothing pending in [out]. *)
Lemma pr0_main : forall n (g : G) (st : St) (m : mem)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pr0_inv st m g -> x_pos (g_x g) <= gz_used g0 -> g_seek g = 0 -> g_fd g = g_fd g0 ->
  x_pos (g_x g0) <= x_pos (g_x g) -> frm0 fc ->
  implM psegs (gz_read_loop gops gfuel n g len0 []) st (fun x s' ms' => evt psegs (Q0 (pr_fin x) s') ms')
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7
             (wz Bf) (wz 0) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom psegs)).
Proof.
  induction n as [|n IH]; intros g st m ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 F fc
    Hinv Hpos Hseek Hfd Hp0 Hfc.
  { cbn [gz_read_loop]. apply pr_implM_gunr. }
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hh0).
  destruct (pr0_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0.
  destruct (pr0_rel st m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA63 & Eain & Esk).
  destruct (Her g eq_refl Hm) as (Ehow & _ & _ & Heof & Hhv & Hsize & Hwant & _ & Herr & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & _ & _ & Ok6 & _ & _ & Ok9 & _ & Ok11 & _ & _ & _ & _ & Ok16 & Ok17 & Ok18 & _).
  unfold in_int in Ok9, Ok11, Ok18. unfold POS_MAX in Ok3.
  pose proof Hhead as GH0. rewrite Hh0 in GH0.
  destruct (Z.eq_dec (g_eof g) 0) as [He0|He].
  - rewrite He0 in GH0.
    assert (Hsel : (g_how g = LOOK \/ len0 < g_size g * 2) \/ (g_how g <> LOOK /\ g_size g * 2 <= len0)).
    { destruct (Z.eq_dec (g_how g) LOOK) as [E|E]; [left; left; exact E|].
      destruct (Z_lt_le_dec len0 (g_size g * 2)) as [L|L]; [left; right; exact L| right; split; assumption]. }
    destruct Hsel as [Hsmall|[Hlk Hbg]].
    { (* gz_fetch *)
      apply pr_read_fetch; [lia| exact Hh0| exact He0| exact Hsmall|].
      eapply implM_evt.
      { eapply grm_to_fetch with (A := A) (len := len0) (buf := Bf) (got := 0);
          first [exact HAlo | exact GH0 | (unfold LOOK in Hsmall; lia) | lia]. }
      intros ms1 (b1 & y25 & y26 & y27 & ->).
      pose proof (FETCHC g A Hh0) as FC. unfold gz_contract, call_contract in FC.
      eapply implM_mono.
      { change (wz GZ_FETCH) with (wz (gzio_pc FGz_fetch)).
        eapply FC; [exact Henv| cbv beta; unfold rd_live; exact (conj (conj Hgf0 eq_refl) (conj Hm (conj Her Hrok)))|
                    rewrite pr0_sp'; lia| exact pr0_sp_mod| exact Hfc]. }
      intros [g1 r1] st2 ms2 Hpost. unfold gz_post in Hpost.
      destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                         -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
      destruct Hres as [(Ec0 & Hr & Hm1 & Hgf1 & Her1 & Hrok1) [Hpos1 _]].
      cbn [fst snd] in Ec0, Hr, Hm1, Hgf1, Her1, Hrok1, Hpos1.
      rewrite ret_pc_even by (unfold PC_GRD_MFETCH; lia).
      destruct Hpos1 as (P1 & P2 & P3 & P4 & P5). rewrite Hh0 in P4.
      pose proof (pr0_call_ret st st2 m m2 g g1 Hinv Hfr2 Henv2 Hgf1 Her1 Hm1 Hrok1 P4) as Hinv2.
      subst c0. rewrite pa_gzw_wz. cbv beta. cbn [fst snd].
      destruct (pr0_rel st2 m2 g1 Hinv2) as (nxt2 & inp2 & outp2 & skip2 & ni2 & no2 & ti2 & to2 & rst2 & ao2 & q0 & q1 &
        r1' & r2' & Hhead2 & _).
      pose proof Hhead2 as GH2. rewrite P4 in GH2.
      destruct Hr as [Er|Er]; subst r1.
      * replace ((0 =? -1) && (x_have (g_x g1) =? 0)) with false by reflexivity. cbv iota.
        eapply implM_evt; [eapply grm_fetch_ok with (A := A) (r := 0); first [exact Hhead2 | (left; reflexivity) | lia]|].
        intros ms3 (a0' & ->).
        eapply IH; [exact Hinv2| rewrite P1; exact Hpos| rewrite P2; exact Hseek| rewrite P5; exact Hfd|
                    rewrite P1; exact Hp0| exact Hfc2].
      * replace ((-1 =? -1) && (x_have (g_x g1) =? 0)) with true by (rewrite P4; reflexivity). cbv iota.
        eapply evt_mono; [eapply grm_fetch_m1 with (A := A); first [exact GH2 | lia]|].
        intros ms3 (a0' & ->).
        eapply (pr0_exit_at g1 st2 m2 len0); [exact Hinv2| lia| rewrite P1; exact Hpos| rewrite P2; exact Hseek|
                                             rewrite P5; exact Hfd| rewrite P1; exact Hp0| exact Hfc2]. }
    { (* how GZIP, a large len: gz_decomp into the buffer *)
      assert (Egz : g_how g = GZIP /\ g_size g <> 0) by (destruct Ehow as [E|(E & _ & S)]; [contradiction| exact (conj E S)]).
      destruct Egz as [Egz Hsz].
      apply pr_read_gzip; [lia| exact Hh0| exact He0| exact Hlk| rewrite Egz; unfold GZIP, COPY; lia| lia|].
      assert (Hsz' : 0 <= g_size g < 2 ^ 30) by (destruct Hsize as [E|E]; rewrite E; lia).
      eapply implM_evt.
      { eapply grm_to_gzip with (A := A) (len := len0) (buf := Bf) (got := 0);
          first [exact HAlo | exact GH0 | exact Hzs | exact MI | (rewrite Egz; unfold GZIP; lia) | lia]. }
      intros ms1 (b1 & m1 & -> & GH1 & ZP1 & MU1 & WM1 & MI1).
      assert (MU1' : munch [(A, A + 184)] m m1) by (exact (pr0_munch_A m m1 (A + 136) (A + 184) ltac:(lia) ltac:(lia) MU1)).
      assert (FR1 : grd_frame m1 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
      { exists j. eapply rw_cells_transport; [exact FR| exact MU1| exact WM1|].
        cbn [disjoint_from cells_size csize Nat.add]. split; [|exact I]. unfold GZ_STATE_SIZE in HAlo. lia. }
      set (ga := set_aout len0 g).
      assert (Hgfa : gzh st m1 A (Some ga)).
      { refine (pr_rel_hd st m m1 g ga A nxt nxt inp outp (g_start g) skip skip ni no Bf ti to (g_how g)
                  (g_eof g) (g_past g) (g_past g) rst ao len0 pad0 pad1 p1 p2 Hfile
                  (pr_aout_ok g len0 Hgok Hm ltac:(lia)) HA0 HA63 Hfields Hmem Hz Hdisj Hrng MU1' WM1 _ _
                  (pr_aout_fields addr g len0 inp outp nxt (g_start g) skip ni no (g_how g) (g_eof g)
                     (g_past g) rst ao Bf len0 Hfields Hm)
                  Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
        - unfold ga. cbn [set_aout set_strm g_x x_have x_pos g_mode g_fd g_path g_size g_want g_direct g_seek g_err
                          g_self g_msg].
          rewrite Hh0, He0. exact GH1.
        - change (s_ain (g_strm ga)) with (s_ain (g_strm g)). rewrite Eain. exact ZP1. }
      pose proof (pr0_inv_head st m m1 g ga Hinv MU1' WM1 MI1 FR1 Hgfa (pr_aout_er g _ Her) Hm
                    (pr_rd_same g ga st Hrok eq_refl eq_refl) eq_refl Hh0) as Hinva.
      eapply (pr0_dec ga st m1 Bf len0); [exact Hinva| exact Egz| reflexivity| lia| lia|
                                         exact (pr_zs_out m1 _ _ _ _ _ _ _ _ _ ZP1)| exact Hfc|].
      intros g1 r st1 m2 v0 v1 v2 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 F1 fc1 Hinv1 Hfc1 Hpos1 Hr Heof1.
      destruct Hpos1 as (P1 & P2 & P3 & P4 & P5). unfold ga in P1, P2, P3, P4, P5.
      cbn [set_aout set_strm g_x x_have x_pos g_seek g_skip g_fd] in P1, P2, P3, P4, P5.
      rewrite Hh0 in P4. cbv beta. cbn [fst snd].
      rewrite (pr_dec0 g1 P4). rewrite P4, Z.sub_0_r. cbn [app].
      pose proof Hinv1 as (_ & _ & FR2 & _ & Her1 & Hm1 & Hrok1 & _).
      destruct (pr0_stk st1 m2 g1 Hinv1) as [STK2 MI2].
      destruct (pr0_rel st1 m2 g1 Hinv1) as (nxt1 & inp1 & outp1 & skip1 & ni1 & no1 & ti1 & to1 & rst1 & ao1 & q0 & q1 &
        r1 & r2 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1 & Hfile1 & Hgok1 & HA631 & Eain1 & Esk1).
      assert (GHd : rw_cells psegs m2 A
                (gz_head 0 nxt1 (x_pos (g_x g1)) (g_mode g1) (g_fd g1) (addr (fst (g_path g1))) (g_size g1) (g_want g1)
                         inp1 outp1 (g_direct g1) (g_how g1) (g_start g1) (g_eof g1) (g_past g1) (g_level g1)
                         (g_strategy g1) rst1 skip1 (g_seek g1) (g_err g1) (msg_addr addr g1) (pad0_14 g1 q0) q1))
        by (rewrite <- P4; exact Hhead1).
      pose proof Hgok1 as (_ & _ & Ok3' & _ & _ & _ & _ & _ & _ & _ & Ok11' & _ & _ & _ & _ & _ & _ & Ok18' & _).
      unfold in_int in Ok11', Ok18'. unfold POS_MAX in Ok3'.
      assert (Hpd : forall m3, munch [(A, A + 136)] m2 m3 -> wmono psegs m2 m3 -> mem_inv psegs m3 ->
                grd_frame m3 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
                rw_cells psegs m3 A
                  (gz_head 0 nxt1 (x_pos (g_x g1) + 0) (g_mode g1) (g_fd g1) (addr (fst (g_path g1))) (g_size g1)
                           (g_want g1) inp1 outp1 (g_direct g1) (g_how g1) (g_start g1) (g_eof g1) (g_past g1)
                           (g_level g1) (g_strategy g1) rst1 skip1 (g_seek g1) (g_err g1) (msg_addr addr g1)
                           (pad0_14 g1 q0) q1) ->
                pr0_inv st1 m3 g1).
      { intros m3 MU3 WM3 MI3 FR3 GH3. rewrite Z.add_0_r in GH3.
        assert (MU3' : munch [(A, A + 184)] m2 m3) by (exact (pr0_munch_A m2 m3 A (A + 136) ltac:(lia) ltac:(lia) MU3)).
        assert (Hgf3 : gzh st1 m3 A (Some g1)).
        { refine (pr_rel_hd st1 m2 m3 g1 g1 A nxt1 nxt1 inp1 outp1 (g_start g1) skip1 skip1 ni1 no1 no1 ti1 to1
                    (g_how g1) (g_eof g1) (g_past g1) (g_past g1) rst1 ao1 ao1 q0 q1 r1 r2 Hfile1 Hgok1 HA0 HA631 Hfields1
                    Hmem1 Hz1 Hdisj1 Hrng1 MU3' WM3 _ _ Hfields1 Eain1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
                    eq_refl eq_refl eq_refl eq_refl).
          - rewrite P4. exact GH3.
          - rewrite Eain1. eapply rw_cells_transport; [exact Hzs1| exact MU3| exact WM3|].
            cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
        exact (pr0_inv_head st1 m2 m3 g1 g1 Hinv1 MU3' WM3 MI3 FR3 Hgf3 Her1 Hm1 Hrok1 eq_refl P4). }
      destruct Hr as [-> | ->].
      * replace ((len0 =? 0) || (0 =? -1)) with false by (symmetry; apply orb_false_iff; split; apply Z.eqb_neq; lia).
        cbv iota. apply pr_implM_of_evt.
        eapply evt_mono.
        { eapply grm_dec_more with (A := A) (k := 0) (len := len0) (buf := Bf) (got := 0);
            first [exact HAlo | exact FR2 | exact STK2 | exact GHd | exact MI2 | lia]. }
        intros ms3 (ra3 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y25 & y26 & y27 & y3 & y4 & y5 & y6 &
                    m3 & -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
        pose proof (Hpd m3 MU3 WM3 MI3 FR3 GH3) as Hinv3.
        rewrite Z.sub_0_r, !Z.add_0_r.
        eapply IH; [exact Hinv3| rewrite P1; exact Hpos| rewrite P2; exact Hseek| rewrite P5; exact Hfd|
                    rewrite P1; exact Hp0| exact Hfc1].
      * replace ((len0 =? 0) || (-1 =? -1)) with true by (symmetry; apply orb_true_iff; right; reflexivity).
        cbv iota.
        eapply evt_mono.
        { eapply grm_dec_exit with (A := A) (k := 0) (r := -1) (len := len0) (buf := Bf) (got := 0);
            first [exact HAlo | exact FR2 | exact STK2 | exact GHd | exact MI2 | lia]. }
        intros ms3 (ra3 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 &
                    y27 & y3 & y4 & y5 & y6 & m3 & -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
        pose proof (Hpd m3 MU3 WM3 MI3 FR3 GH3) as Hinv3.
        rewrite Z.sub_0_r, !Z.add_0_r.
        eapply (pr0_exit_at g1 st1 m3 len0); [exact Hinv3| lia| rewrite P1; exact Hpos| rewrite P2; exact Hseek|
                                             rewrite P5; exact Hfd| rewrite P1; exact Hp0| exact Hfc1]. }
  - (* at the end of the input *)
    apply pr_read_end; [exact Hh0| exact He| exact Eain|].
    destruct ((g_how g =? GZIP) && (g_err g =? Z_OK)) eqn:Ege; cbv iota.
    + apply andb_true_iff in Ege. destruct Ege as [Ege1 Ege2]. apply Z.eqb_eq in Ege1. apply Z.eqb_eq in Ege2.
      assert (Heof1 : g_eof g = 1) by lia.
      pose proof GH0 as GHe. rewrite Ege2 in GHe.
      eapply implM_evt.
      { eapply grm_eof_err with (A := A) (len := len0) (buf := Bf) (got := 0);
          first [exact HAlo | exact GHe | exact Hzs | exact Ege1 | lia]. }
      intros ms1 (u0 & u1 & u2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & ->).
      eapply (pr0_err PC_GRD_EXIT g st m); [exact Hinv| exact Ege1| exact Heof1| exact Hfc| unfold PC_GRD_EXIT; lia|
                                           unfold PC_GRD_EXIT; reflexivity|].
      intros h e mg st1 m1 v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 F1 fc1 Hinv1 Hfc1 Eh.
      apply evt_done.
      eapply (pr0_exit_at (pd_ge g h e mg) st1 m1 len0); [exact Hinv1| lia| exact Hpos| exact Hseek| exact Hfd| exact Hp0|
                                                        exact Hfc1].
    + apply pr_implM_gret. apply evt_done.
      assert (Hne : g_how g <> 2 \/ g_err g <> 0).
      { apply andb_false_iff in Ege. destruct Ege as [E|E]; apply Z.eqb_neq in E; [left| right]; exact E. }
      eapply evt_mono.
      { eapply grm_eof_skip with (A := A) (len := len0) (buf := Bf) (got := 0);
          first [exact HAlo | exact GH0 | exact Hzs | exact Hne | lia]. }
      intros ms1 (u0 & u1 & u2 & u3 & ->).
      eapply (pr0_exit_at g st m len0); [exact Hinv| lia| exact Hpos| exact Hseek| exact Hfd| exact Hp0| exact Hfc].
Qed.

Local Notation K0s :=
  (fun (r : G * Z) s' ms' => if snd r =? -1 then evt psegs (Q0 (fst r, []) s') ms'
                             else implM psegs (gz_read_loop gops gfuel gfuel (fst r) len0 []) s'
                                    (fun x s'' ms'' => evt psegs (Q0 (pr_fin x) s'') ms'') ms').

(** The skip loop with nothing pending in [out]: gz_fetch, or the end of the input. *)
Lemma pr0_skip : forall n (g : G) (st : St) (m : mem)
    (ra' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  pr0_inv st m g -> 0 < g_skip g -> x_pos (g_x g) + g_skip g <= gz_used g0 -> g_fd g = g_fd g0 ->
  x_pos (g_x g0) <= x_pos (g_x g) -> frm0 fc ->
  implM psegs (gz_skip_loop gops gfuel n g) st K0s
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len0) (wz (g_skip g)) a1 a2 a3 a4 a5 a6 a7
             (wz Bf) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_SKIP) fc None m (seg_rom psegs)).
Proof.
  induction n as [|n IH]; intros g st m ra' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6
    F fc Hinv Hsk Hpos Hfd Hp0 Hfc.
  { cbn [gz_skip_loop]. apply pr_implM_gunr. }
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hh0).
  destruct (pr0_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0.
  destruct (pr0_rel st m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA63 & Eain & Esk).
  subst skip.
  destruct (Her g eq_refl Hm) as (Ehow & _ & _ & Heof & Hhv & Hsize & Hwant & _ & Herr & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & _ & _ & Ok6 & _ & _ & Ok9 & _ & Ok11 & _ & _ & _ & _ & Ok16 & Ok17 & Ok18 & _).
  unfold in_int in Ok9, Ok11, Ok18. unfold POS_MAX in Ok3.
  assert (Hseek1 : g_seek g = 1) by (rewrite Ok17; destruct (Z.eqb_spec (g_skip g) 0); [lia| reflexivity]).
  pose proof Hhead as GH0. rewrite Hh0 in GH0.
  destruct (Z.eq_dec (g_eof g) 0) as [He0|He].
  - (* gz_fetch *)
    rewrite He0 in GH0.
    apply pr_skip_fetch; [exact Hh0| exact He0|].
    eapply implM_evt.
    { eapply grs_to_fetch with (A := A); first [exact HAlo | exact GH0]. }
    intros ms1 (b1 & ->).
    pose proof (FETCHC g A Hh0) as FC. unfold gz_contract, call_contract in FC.
    eapply implM_mono.
    { change (wz GZ_FETCH) with (wz (gzio_pc FGz_fetch)).
      eapply FC; [exact Henv| cbv beta; unfold rd_live; exact (conj (conj Hgf0 eq_refl) (conj Hm (conj Her Hrok)))|
                  rewrite pr0_sp'; lia| exact pr0_sp_mod| exact Hfc]. }
    intros [g1 r1] st2 ms2 Hpost. unfold gz_post in Hpost.
    destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
    destruct Hres as [(Ec0 & Hr & Hm1 & Hgf1 & Her1 & Hrok1) [Hpos1 _]].
    cbn [fst snd] in Ec0, Hr, Hm1, Hgf1, Her1, Hrok1, Hpos1.
    rewrite ret_pc_even by (unfold PC_GRD_SFETCH; lia).
    destruct Hpos1 as (P1 & P2 & P3 & P4 & P5). rewrite Hh0 in P4.
    pose proof (pr0_call_ret st st2 m m2 g g1 Hinv Hfr2 Henv2 Hgf1 Her1 Hm1 Hrok1 P4) as Hinv2.
    subst c0. rewrite pa_gzw_wz. cbv beta. cbn [fst snd].
    destruct (pr0_stk st2 m2 g1 Hinv2) as [STK2 MI2]. pose proof Hinv2 as (_ & _ & FR2 & _).
    destruct (pr0_rel st2 m2 g1 Hinv2) as (nxt2 & inp2 & outp2 & skip2 & ni2 & no2 & ti2 & to2 & rst2 & ao2 & q0 & q1 &
      r1' & r2' & Hhead2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Esk2).
    subst skip2.
    pose proof Hhead2 as GH2. rewrite P4 in GH2.
    destruct Hr as [Er|Er]; subst r1.
    + (* 0: the skip loop again *)
      replace ((0 =? -1) && (x_have (g_x g1) =? 0)) with false by reflexivity. cbv iota.
      replace (g_skip g1 =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite P3; lia). cbv iota.
      eapply implM_evt.
      { eapply grs_fetch_loop with (A := A) (r := 0) (have := x_have (g_x g1));
          first [exact HAlo | exact FR2 | exact STK2 | exact Hhead2 | (left; reflexivity) | exact MI2 | lia]. }
      intros ms3 (ra3 & y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 &
                  y3 & y4 & y5 & y6 & m3 & -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
      assert (MU3' : munch [(A, A + 184)] m2 m3) by (eapply munch_weaken; [|exact MU3]; intros x _; exact I).
      assert (Hgf3 : gzh st2 m3 A (Some g1)).
      { eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf1| | exact MU3| exact WM3|
                             apply Forall_forall; intros iv _; exact I].
        destruct (Her1 g1 eq_refl Hm1) as (_ & _ & E & _). exact E. }
      pose proof (pr0_inv_head st2 m2 m3 g1 g1 Hinv2 MU3' WM3 MI3 FR3 Hgf3 Her1 Hm1 Hrok1 eq_refl P4) as Hinv3.
      eapply IH; [exact Hinv3| rewrite P3; lia| rewrite P1, P3; exact Hpos| rewrite P5; exact Hfd|
                  rewrite P1; exact Hp0| exact Hfc2].
    + (* -1: gz_read returns 0 *)
      replace ((-1 =? -1) && (x_have (g_x g1) =? 0)) with true by (rewrite P4; reflexivity). cbv iota.
      eapply evt_mono; [eapply grs_fetch_m1 with (A := A); first [exact HAlo | exact FR2 | exact STK2 | exact GH2 |
                                                                   exact MI2 | lia]|].
      intros ms3 (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MU3 & WM3 & MI3 & STK3 & _).
      cbv beta. cbn [fst snd]. replace (-1 =? -1) with true by reflexivity. cbv iota.
      apply evt_done.
      assert (MU3' : munch [(A, A + 184)] m2 m3) by (eapply munch_weaken; [|exact MU3]; intros x _; exact I).
      eapply (pr0_exit st2 m2 m3 g1 g1); [exact Hinv2| exact MU3'| exact WM3| exact MI3| | exact Her1| exact Hrok1|
                                          reflexivity| exact Hm1| | rewrite P5; exact Hfd| rewrite P1; exact Hp0| exact Hfc2].
      * eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf1| | exact MU3| exact WM3|
                             apply Forall_forall; intros iv _; exact I].
        destruct (Her1 g1 eq_refl Hm1) as (_ & _ & E & _). exact E.
      * replace (gz_used g1) with (x_pos (g_x g) + g_skip g)
          by (unfold gz_used; rewrite P1, P2, P3, Hseek1; reflexivity). lia.
  - (* at the end of the input: past = 1, skip = 0, the copy loop *)
    apply pr_skip_end; [exact Hh0| exact He| exact Eain|].
    destruct ((g_how g =? GZIP) && (g_err g =? Z_OK)) eqn:Ege; cbv iota.
    + apply andb_true_iff in Ege. destruct Ege as [Ege1 Ege2]. apply Z.eqb_eq in Ege1. apply Z.eqb_eq in Ege2.
      assert (Heof1 : g_eof g = 1) by lia.
      pose proof GH0 as GHe. rewrite Ege2 in GHe.
      eapply implM_evt.
      { eapply grs_eof_err with (A := A); first [exact HAlo | exact GHe | exact Hzs | exact Ege1 | lia]. }
      intros ms1 (u0 & u1 & u2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & ->).
      eapply (pr0_err PC_GRD_SERR g st m); [exact Hinv| exact Ege1| exact Heof1| exact Hfc| unfold PC_GRD_SERR; lia|
                                           unfold PC_GRD_SERR; reflexivity|].
      intros h e mg st1 m1 v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 F1 fc1 Hinv1 Hfc1 Eh.
      subst h. set (g1 := pd_ge g 0 e mg).
      cbv beta. cbn [fst snd]. replace (0 =? -1) with false by reflexivity. cbv iota.
      pose proof Hinv1 as (_ & _ & FR1 & _ & Her1 & Hm1 & Hrok1 & Hh1).
      destruct (pr0_stk st1 m1 g1 Hinv1) as [STK1 MI1].
      destruct (pr0_rel st1 m1 g1 Hinv1) as (nxt1 & inp1 & outp1 & skip1 & ni1 & no1 & ti1 & to1 & rst1 & ao1 & q0 & q1 &
        r1 & r2 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1 & Hfile1 & Hgok1 & HA631 & Eain1 & Esk1).
      eapply evt_mono.
      { eapply grs_past with (A := A); first [exact HAlo | exact FR1 | exact STK1 | exact Hhead1 | exact MI1 | lia]. }
      intros ms2 (ra2 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y25 & y26 & y27 & y3 & y4 & y5 & y6 &
                  m2 & -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2).
      assert (MU2' : munch [(A, A + 184)] m1 m2) by (exact (pr0_munch_A m1 m2 A (A + 136) ltac:(lia) ltac:(lia) MU2)).
      assert (Hgf2 : gzh st1 m2 A (Some (ps_end g1))).
      { refine (pr_rel_hd st1 m1 m2 g1 (ps_end g1) A nxt1 nxt1 inp1 outp1 (g_start g1) skip1 0 ni1 no1 no1 ti1 to1
                  (g_how g1) (g_eof g1) (g_past g1) 1 rst1 ao1 ao1 q0 q1 r1 r2 Hfile1 (ps_end_ok g1 Hgok1) HA0 HA631
                  Hfields1 Hmem1 Hz1 Hdisj1 Hrng1 MU2' WM2 GH2 _
                  (ps_end_fields addr g1 inp1 outp1 nxt1 (g_start g1) skip1 ni1 no1 (g_how g1) (g_eof g1) (g_past g1) rst1
                     ao1 Hfields1 Hm1)
                  Eain1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
        change (s_ain (g_strm (ps_end g1))) with (s_ain (g_strm g1)). rewrite Eain1.
        eapply rw_cells_transport; [exact Hzs1| exact MU2| exact WM2|].
        cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
      pose proof (pr0_inv_head st1 m1 m2 g1 (ps_end g1) Hinv1 MU2' WM2 MI2 FR2 Hgf2 (ps_end_er g1 Her1) Hm1
                    (pr_rd_same g1 (ps_end g1) st1 Hrok1 eq_refl eq_refl) eq_refl Hh1) as Hinv2.
      eapply (pr0_main gfuel (ps_end g1) st1 m2); [exact Hinv2| unfold ps_end, g1, pd_ge; cbn; lia| reflexivity|
        exact Hfd| unfold ps_end, g1, pd_ge; cbn; lia| exact Hfc1].
    + apply pr_implM_gret. apply evt_done.
      assert (Hne : g_how g <> 2 \/ g_err g <> 0).
      { apply andb_false_iff in Ege. destruct Ege as [E|E]; apply Z.eqb_neq in E; [left| right]; exact E. }
      eapply evt_mono.
      { eapply grs_eof_skip with (A := A); first [exact HAlo | exact GH0 | exact Hzs | exact Hne | lia]. }
      intros ms1 (u0 & u1 & ->).
      cbv beta. cbn [fst snd]. replace (0 =? -1) with false by reflexivity. cbv iota.
      eapply implM_evt.
      { eapply grs_past with (A := A); first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI |
                                              lia]. }
      intros ms2 (ra2 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y25 & y26 & y27 & y3 & y4 & y5 & y6 &
                  m2 & -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2).
      assert (MU2' : munch [(A, A + 184)] m m2) by (exact (pr0_munch_A m m2 A (A + 136) ltac:(lia) ltac:(lia) MU2)).
      assert (Hgf2 : gzh st m2 A (Some (ps_end g))).
      { refine (pr_rel_hd st m m2 g (ps_end g) A nxt nxt inp outp (g_start g) (g_skip g) 0 ni no no ti to
                  (g_how g) (g_eof g) (g_past g) 1 rst ao ao pad0 pad1 p1 p2 Hfile (ps_end_ok g Hgok) HA0 HA63
                  Hfields Hmem Hz Hdisj Hrng MU2' WM2 GH2 _
                  (ps_end_fields addr g inp outp nxt (g_start g) (g_skip g) ni no (g_how g) (g_eof g) (g_past g) rst ao
                     Hfields Hm)
                  Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
        change (s_ain (g_strm (ps_end g))) with (s_ain (g_strm g)). rewrite Eain.
        eapply rw_cells_transport; [exact Hzs| exact MU2| exact WM2|].
        cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
      pose proof (pr0_inv_head st m m2 g (ps_end g) Hinv MU2' WM2 MI2 FR2 Hgf2 (ps_end_er g Her) Hm
                    (pr_rd_same g (ps_end g) st Hrok eq_refl eq_refl) eq_refl Hh0) as Hinv2.
      eapply (pr0_main gfuel (ps_end g) st m2); [exact Hinv2| unfold ps_end; cbn; lia| reflexivity| exact Hfd|
        unfold ps_end; cbn; lia| exact Hfc].
Qed.

(** gz_read's entry with [len0 <> 0] and nothing pending in [out]. *)
Lemma pr0_entry : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzh sE mE A (Some g0) -> gz_er (Some g0) -> g_mode g0 = GZ_READ -> rd_ok rd_eof (Some g0) sE ->
  x_have (g_x g0) = 0 -> frm0 fc ->
  implM psegs (gz_skip_pending gops gfuel g0) sE K0s
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz Bf) (wz len0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GZ_RD) fc None mE (seg_rom psegs)).
Proof.
  intros t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hgf Her Hm Hrok Hh0 Hfc. laws.
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g0 eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g0 eq_refl Hm) as (_ & _ & Eain & _).
  pose proof Hfields as (_ & _ & _ & _ & _ & Esk & _). subst skip.
  pose proof Hgok as (_ & _ & Ok3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & Ok17 & _).
  unfold POS_MAX in Ok3.
  pose proof (Lstk _ _ _ _ _ _ _ HenvE) as STK. pose proof (Lmi _ _ _ _ _ _ _ HenvE) as MI.
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hbelow.
  change (fp_of addr (own (Some g0))) with (gz_fp addr dblocks iblocks g0) in Hbelow.
  assert (Hpush : forall m1, munch [(lo, bv_unsigned sp)] mE m1 -> wmono psegs mE m1 -> mem_inv psegs m1 ->
            grd_frame m1 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> pr0_inv sE m1 g0).
  { intros m1 MU WM MI1 FR1.
    assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g0))) mE m1).
    { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    refine (conj _ (conj (Lloc c sE mE m1 sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia]))
                     (conj FR1 (conj _ (conj Her (conj Hm (conj Hrok Hh0))))))).
    - exact (Lpush c sE mE m1 _ sp (wz (bv_unsigned sp + -112)) tp lo HenvE ltac:(rewrite pr0_sp'; lia) MU' WM MI1).
    - eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU| exact WM|].
      eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
      split; [lia| exact I]. }
  destruct (Z.eq_dec (g_skip g0) 0) as [Ek0|Ek].
  - assert (Es0 : g_seek g0 = 0) by (rewrite Ok17, Ek0; reflexivity).
    unfold gz_skip_pending. rewrite Ek0. cbn [negb Z.eqb].
    apply pr_implM_gret. cbv beta. cbn [fst snd]. replace (0 =? -1) with false by reflexivity. cbv iota.
    pose proof Hhead as GH0. rewrite Ek0 in GH0.
    eapply evt_mono.
    { eapply grd_noskip with (A := A) (have := x_have (g_x g0)) (nxt := nxt) (len := len0) (buf := Bf);
        first [exact HAlo | exact STK | exact GH0 | exact MI | lia]. }
    intros ms1 H1.
    destruct H1 as (ra1 & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y20 & y25 & y26 & y27 & u3 & u4 & u5 & u6 &
                    m1 & -> & FR1 & STK1 & _ & MU1 & WM1 & MI1).
    pose proof (Hpush m1 MU1 WM1 MI1 FR1) as Hinv1.
    eapply (pr0_main gfuel g0 sE m1); [exact Hinv1| rewrite (gz_used_ok g0 Hgok), Ek0; lia| exact Es0| reflexivity| lia|
                                       exact Hfc].
  - unfold gz_skip_pending, gz_skip.
    replace (negb (g_skip g0 =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Ek); reflexivity). cbv iota.
    apply pr_implM_of_evt.
    eapply evt_mono.
    { eapply grd_toskip with (A := A) (have := x_have (g_x g0)) (nxt := nxt) (len := len0) (buf := Bf);
        first [exact HAlo | exact STK | exact Hhead | exact MI | lia]. }
    intros ms1 (ra1 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 &
                u3 & u4 & u5 & u6 & m1 & -> & FR1 & STK1 & _ & MU1 & WM1 & MI1).
    pose proof (Hpush m1 MU1 WM1 MI1 FR1) as Hinv1.
    eapply (pr0_skip gfuel g0 sE m1); [exact Hinv1| lia| rewrite (gz_used_ok g0 Hgok); lia| reflexivity| lia| exact Hfc].
Qed.

End Paths0.

Theorem gz_read0_ok :
  gz_read0_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof.
Proof.
  unfold gz_read0_stmt, gz_contract, call_contract. intros g file Bf len Hlen Hh0 HBf.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (Hlive & Ha1 & Ha2).
  destruct Hlive as ([Hf Ha0] & Hmode & Her & Hrok).
  subst a1 a2. laws.
  change (wz (gzio_pc FGz_read)) with (wz GZ_RD).
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  destruct (Z.eq_dec len 0) as [E0|Hl0].
  - (* len = 0: 0 at once *)
    rewrite E0. unfold gz_read. replace (0 =? 0) with true by reflexivity. cbv iota. apply pr_implM_gret.
    pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
    eapply evt_mono; [eapply grd_len0; first [exact HAlo | exact STK | exact MI | lia]|].
    intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & STK' & _).
    assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m').
    { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    destruct (Lown c s m m' _ sp tp lo Henv MU' WM MI') as [Henv' Hfr'].
    destruct (Her g eq_refl Hmode) as (_ & _ & Eain & _).
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv'|]. split; [exact Hfr'|]. split; [apply keeps_nil|].
    cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|]. split.
    + unfold rd_after. split; [|exact (conj Her Hrok)].
      eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hf0| exact Eain| exact MU| exact WM|].
      eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
      split; [lia| exact I].
    + split; [exact Hmode| split; [lia| split; [reflexivity| lia]]].
  - apply pr_model_read; [exact Hl0|].
    eapply (pr0_entry ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g (addr (g_self g)) Bf len);
      first [exact HAlo | exact Henv | exact Hlo | exact Hsp | exact Hlo0 | exact Hsp63 | exact Hnz | exact HBf |
             exact Hf0 | exact Her | exact Hmode | exact Hrok | exact Hh0 | exact Hfc | lia].
Qed.

End ReadS.

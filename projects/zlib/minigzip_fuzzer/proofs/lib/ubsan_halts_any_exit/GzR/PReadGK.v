(** * GzR.PReadGK — the kit of gz_read's walk on a GZP of any content at zlib 1.4, plain image
(* reloc_lits: moved to the unpatched link (             ) *)
      (             S6, 2026-11-12.  Base:        's 1.4 walk of the non-G family, GzR/PRead.v of 2026-11-07 (its
      byte-range kit, its handle lemmas, its 1.4 model lemmas, its invariant and the lemmas around it), re-fitted to
      the G family ([er_rd], input pending in [in], a held file); the relation lemma [pr_rel_hd] is        's
      pg_rel_zs of the 1.3.1 GzR/PReadG.)

    What every text of the walk stands on:
    - byte ranges ([pr_bytes_sub] .. [pr_lsub_len]) and the handles after a copy, a skip, the end of the input, the
      direct arms ([pr_upd], [ps_upd], [ps_end], set_past / set_aout / set_have 0 / set_pos / set_eof: gz_ok, er_rd,
      gz_fields each);
    - [RCtx]: the context as ONE class; [laws];
    - the 1.4 model lemmas ([pr_read_have] / [_end] / [_fetch] / [_copy] / [_gzip], [pr_skip_have] / [_end] /
      [_fetch], [pr_model_read]) and [pr_rel_hd];
    - [RRun]: gz_read's entry state and the caller's buffer as ONE class; [rhyps];
    - [pr_inv] and the lemmas around it ([pr_stk], [pr_env_sp], [pr_sep], [pr_sepA], [pr_call_ret],
      [pr_call_ret_buf], [pr_cpy_env], [pr_munch_head], [pr_munch_A], [pr_inv_head], [pr_rel]);
    - [copy_arm_spec] / [copy_arm_stmt]: the direct COPY arm's interface (GzR/PReadGC proves it). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws
  GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall GzKeep GzHead14 GzErrno14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import F_memcpy.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContracts GzRFrame RLook RDecomp14 RFetch RRead PAvail PFetch
  GzReadCalls GzReadContractsG GzReadCallsG RAvail RAvailG RReadGS PAvailGL PAvailG GzReadContractsGN
  GzReadContractsGNr PFetchGM PFetchGR PFetchGS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require PDecompGS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzComp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require GzContractsRs.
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
  cbn [set_pos set_have set_xnext set_x set_seek set_skip set_skip14 set_past set_eof set_aout set_strm g_self g_x g_mode
       g_fd g_path g_size g_want g_in g_out g_direct g_junk g_how g_again g_start g_eof g_past g_level g_strategy g_reset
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

(** [er_rd]'s x.have clause, as the copy and the skip read it. *)
Lemma pr_er_have : forall g : G, gz_erG (Some g) -> g_mode g = GZ_READ -> x_have (g_x g) <> 0 ->
  0 <= x_next (g_x g) /\ x_next (g_x g) + x_have (g_x g) <= 2 * g_size g.
Proof.
  intros g H Hm Hh. destruct (H g eq_refl Hm) as (_ & _ & _ & _ & _ & _ & _ & H8 & _). exact (H8 Hh).
Qed.

Lemma pr_upd_ok : forall (g : G) k, gz_ok g -> x_next (g_x g) + x_have (g_x g) <= 2 * g_size g ->
  0 < k <= x_have (g_x g) -> x_pos (g_x g) + k <= POS_MAX -> gz_ok (pr_upd g k).
Proof.
  intros g k H Hhv Hk Hp.
  unfold gz_ok, pr_upd in *. pr_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
  refine (conj _ (conj _ (conj _ (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))); unfold POS_MAX in *; lia.
Qed.

Lemma pr_upd_er : forall (g : G) k, gz_erG (Some g) -> g_mode g = GZ_READ -> 0 < k <= x_have (g_x g) ->
  gz_erG (Some (pr_upd g k)).
Proof.
  intros g k H Hm Hk g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & HR).
  clear H. unfold pr_upd. pr_rec g.
  specialize (H8 ltac:(lia)).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj _ HR)))))))). intros _. lia.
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

Lemma ps_upd_ok : forall (g : G) k, gz_ok g -> x_next (g_x g) + x_have (g_x g) <= 2 * g_size g ->
  0 < k <= x_have (g_x g) -> k <= g_skip g -> x_pos (g_x g) + k <= POS_MAX -> gz_ok (ps_upd g k).
Proof.
  intros g k H Hhv Hk Hks Hp.
  unfold gz_ok, ps_upd in *. pr_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
  refine (conj _ (conj _ (conj _ (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj _ (conj _ (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))); unfold POS_MAX in *;
    first [lia | reflexivity].
Qed.

Lemma ps_upd_er : forall (g : G) k, gz_erG (Some g) -> g_mode g = GZ_READ -> 0 < k <= x_have (g_x g) ->
  gz_erG (Some (ps_upd g k)).
Proof.
  intros g k H Hm Hk g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & HR).
  clear H. unfold ps_upd. pr_rec g.
  specialize (H8 ltac:(lia)).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj _ HR)))))))). intros _. lia.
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

Lemma ps_end_er : forall g : G, gz_erG (Some g) -> gz_erG (Some (ps_end g)).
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

Lemma pr_past_er : forall g : G, gz_erG (Some g) -> gz_erG (Some (set_past 1 g)).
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

(** gz_read's direct GZIP arm: avail_out = the caller's count (next_out the caller's buffer) before gz_decomp,
    x.have = 0 after it. *)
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

Lemma pr_aout_er : forall (g : G) k, gz_erG (Some g) -> gz_erG (Some (set_aout k g)).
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

Lemma pr_h0_ok : forall g : G, gz_ok g -> gz_ok (set_have 0 g).
Proof.
  intros g H. unfold gz_ok, out_live, in_int in *. pr_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
  refine (conj _ (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))); lia.
Qed.

Lemma pr_h0_er : forall g : G, gz_erG (Some g) -> gz_erG (Some (set_have 0 g)).
Proof.
  intros g H g1 E Hm. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & HR).
  clear H. pr_rec g.
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj _ HR)))))))).
  intros C. exfalso. exact (C eq_refl).
Qed.

Lemma pr_h0_fields : forall (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (set_have 0 g) inp outp nxt start skip ni no how eof past rst ao.
Proof.
  intros g inp outp nxt start skip ni no how eof past rst ao H Hm.
  unfold gz_fields, out_live, comp_live in *. pr_rec g.
  destruct H as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  refine (conj F1 (conj F2 (conj _ (conj F4 (conj F5 (conj F6 (conj F7 (conj F8 F9)))))))).
  intros _ C. exfalso. exact (C Hm eq_refl).
Qed.

(** The progress update's handle ([x.pos += k]) and the end of file ([eof = 1]) of the direct COPY arm. *)
Lemma pr_pos_ok : forall (g : G) p, gz_ok g -> - POS_MAX <= p <= POS_MAX -> gz_ok (set_pos p g).
Proof.
  intros g p H Hp. unfold gz_ok, out_live, in_int in *. pr_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
  refine (conj H1 (conj H2 (conj _ (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))); lia.
Qed.

Lemma pr_pos_er : forall (g : G) p, gz_erG (Some g) -> gz_erG (Some (set_pos p g)).
Proof. intros g p H g1 E Hm. injection E as <-. pr_rec g. exact (H _ eq_refl Hm). Qed.

Lemma pr_pos_fields : forall (g : G) p inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_fields addr (set_pos p g) inp outp nxt start skip ni no how eof past rst ao.
Proof.
  intros g p inp outp nxt start skip ni no how eof past rst ao H.
  unfold gz_fields, out_live, comp_live in *. pr_rec g. exact H.
Qed.

Lemma pr_eof_ok : forall g : G, gz_ok g -> gz_ok (set_eof 1 g).
Proof.
  intros g H. unfold gz_ok, out_live, in_int in *. pr_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj _
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))); lia.
Qed.

Lemma pr_eof_er : forall g : G, gz_erG (Some g) -> gz_erG (Some (set_eof 1 g)).
Proof.
  intros g H g1 E Hm. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 &
                                H17 & H18 & HJA).
  clear H. pr_rec g.
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj (or_intror eq_refl) (conj H6 (conj H7 (conj H8 (conj H9 (conj H10
         (conj H11 (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj _ HJA)))))))))))))))))).
  intros Eb. destruct (H18 Eb) as (_ & E2 & E3). exact (conj eq_refl (conj E2 E3)).
Qed.

Lemma pr_eof_fields : forall (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (set_eof 1 g) inp outp nxt start skip ni no how 1 past rst ao.
Proof.
  intros g inp outp nxt start skip ni no how eof past rst ao H Hm.
  unfold gz_fields, out_live, comp_live in *. pr_rec g.
  destruct H as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  refine (conj F1 (conj F2 (conj F3 (conj _ (conj F5 (conj F6 (conj F7 (conj F8 F9)))))))).
  intros Hm'. destruct (F4 Hm') as (E1 & E2 & E3 & E4). exact (conj E1 (conj E2 (conj eq_refl E4))).
Qed.

End Handles.

(* ------------------------------------------------------------------------- *)
(* The context, as one class                                                 *)
(* ------------------------------------------------------------------------- *)

(** The context of gz_read's walk at zlib 1.4, as ONE class (so that the direct COPY arm, GzR/PReadGC, and the rest,
    GzR/PReadG, stand on the same kit): the model's operations and their monad laws, the stack premises of 1.4's
    112-byte frame, the relation's parameters, the environment and its laws with the client laws, the callees'
    contracts (gz_fetch, gz_decomp into the caller's buffer, read, strerror, gz_error) and the three errno laws. *)
Class RCtx {St ptr DS IS Cl : Type} : Type := {
  gops : gz_ops (@M St) ptr DS IS;
  gret_mret : forall (A : Type) (a : A), gret gops a = mret a;
  gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f;
  gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A;
  gfuel : nat;
  stack_of : gz_fn -> Z;
  Hs128 : 128 <= stack_of FGz_read;
  Hsf : 112 + stack_of FGz_fetch <= stack_of FGz_read;
  Hsg : 112 + stack_of FGz_error <= stack_of FGz_read;
  Hsd : 112 + stack_of FGz_decomp <= stack_of FGz_read;
  read_stack : Z;
  strerror_stack : Z;
  Hsr : 112 + read_stack <= stack_of FGz_read;
  Hss : 112 + strerror_stack <= stack_of FGz_read;
  addr : ptr -> Z;
  zrd : bool -> mem -> Z -> DS -> Prop;
  zri : mem -> Z -> IS -> Prop;
  d_tin : DS -> Z;
  d_tout : DS -> Z;
  i_tin : IS -> Z;
  i_tout : IS -> Z;
  dblocks : DS -> list (ptr * Z);
  iblocks : IS -> list (ptr * Z);
  env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop;
  frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop;
  client : Cl -> St -> word -> Z -> Z -> Prop;
  rd_file : St -> Z -> Prop;
  LAWS : env_laws psegs addr env frame client;
  law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> 0x5f000 <= lo /\ bv_unsigned sp < 2 ^ 63;
  law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O);
  zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
    Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
    zrd b m' S d;
  zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
    Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
    zri m' S i;
  zrd_keeps : forall b m m' S d, zrd b m S d ->
    keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d;
  zri_keeps : forall m m' S i, zri m S i ->
    keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i;
  (* a call keeps the fd reading its file *)
  rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_file s fd -> rd_file s' fd;
  (* a call keeps the caller's own memory; the caller's buffer stays the caller's below gz_read's frame, and so
     does each slice of it (the direct arms hand the rest of the buffer to read and to gz_decomp) *)
  CLAWS : client_laws env frame client;
  CLSP : law_client_sp client;
  CLSUB : forall c s sp E n E' n', client c s sp E n -> E <= E' -> 0 <= n' -> E' + n' <= E + n -> client c s sp E' n';
  (* the callees at zlib 1.4 *)
  FETCHC : gz_fetch_stmtG14 psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
             env frame rd_file;
  DECOMPC : PDecompGS.gz_decomp_half14 psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout
              dblocks iblocks env frame client rd_file true;
  errno_at : St -> mem -> Z -> Prop;
  READ : read_spec psegs gops read_stack addr env frame client rd_file errno_at;
  law_errno_cell : errno_cell_law addr env;
  law_errno : errno_write_law addr env frame;
  law_errno_at : errno_at_law env errno_at;
  STRERR : strerror_spec psegs gops strerror_stack env frame;
  GZERR : gz_error_stmt psegs gops gzio_pc stack_of addr env frame
}.

(** The environment laws, taken apart ([LAWS] is the class's; global, for the arm texts too). *)
Ltac laws :=
  let L := fresh "L" in
  pose proof LAWS as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

(* ------------------------------------------------------------------------- *)
(* The model                                                                 *)
(* ------------------------------------------------------------------------- *)

Section ReadS.
Context {St ptr DS IS Cl : Type} {X : @RCtx St ptr DS IS Cl}.
Local Notation G := (gzst ptr DS IS).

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

(** [out] empty and not at the end ([eof = 0] or input pending): the copy loop's three arms. *)
Lemma pr_notend : forall g : G, (g_eof g = 0 \/ s_ain (g_strm g) <> 0) ->
  negb (g_eof g =? 0) && (s_ain (g_strm g) =? 0) = false.
Proof.
  intros g [E|E]; [rewrite E; reflexivity|]. rewrite (proj2 (Z.eqb_neq _ _) E). apply andb_false_r.
Qed.

Lemma pr_read_fetch : forall n (g : G) len acc s Q ms, 0 < len < 2 ^ 31 -> x_have (g_x g) = 0 ->
  (g_eof g = 0 \/ s_ain (g_strm g) <> 0) -> (g_how g = LOOK \/ len < g_size g * 2) ->
  implM psegs (gz_fetch gops gfuel g) s
    (fun r s' ms' => if (snd r =? -1) && (x_have (g_x (fst r)) =? 0) then evt psegs (Q (fst r, acc, len) s') ms'
                     else implM psegs (gz_read_loop gops gfuel n (fst r) len acc) s' Q ms') ms ->
  implM psegs (gz_read_loop gops gfuel (S n) g len acc) s Q ms.
Proof.
  intros n g len acc s Q ms Hl Hh He Hw H. cbn [gz_read_loop]. cbv zeta.
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  rewrite Hh. cbn [negb Z.eqb]. rewrite (pr_notend g He).
  replace ((g_how g =? LOOK) || (len <? g_size g * 2)) with true
    by (destruct Hw as [E|E]; [rewrite E; reflexivity| symmetry; apply orb_true_iff; right; apply Z.ltb_lt; exact E]).
  cbv beta iota.
  apply pr_implM_gbind'. eapply implM_mono; [exact H|]. intros [g1 r1] s' ms' H'. cbn [fst snd] in H'.
  cbv beta iota. destruct ((r1 =? -1) && (x_have (g_x g1) =? 0)); [apply pr_implM_gret; exact H'| exact H'].
Qed.

(** [how = COPY], [len >= 2 * size]: gz_load into the caller's buffer; the bytes read count on a failure too. *)
Lemma pr_read_copy : forall n (g : G) len acc s Q ms, 0 < len < 2 ^ 31 -> x_have (g_x g) = 0 ->
  (g_eof g = 0 \/ s_ain (g_strm g) <> 0) -> g_how g = COPY -> g_size g * 2 <= len ->
  implM psegs (gz_load gops gfuel g len) s
    (fun r s' ms' =>
       if (len - zlen (snd (fst r)) =? 0) || (snd r =? -1)
       then evt psegs (Q (set_pos (x_pos (g_x (fst (fst r))) + zlen (snd (fst r))) (fst (fst r)), acc ++ snd (fst r),
                          len - zlen (snd (fst r))) s') ms'
       else implM psegs (gz_read_loop gops gfuel n (set_pos (x_pos (g_x (fst (fst r))) + zlen (snd (fst r))) (fst (fst r)))
                           (len - zlen (snd (fst r))) (acc ++ snd (fst r))) s' Q ms') ms ->
  implM psegs (gz_read_loop gops gfuel (S n) g len acc) s Q ms.
Proof.
  intros n g len acc s Q ms Hl Hh He Hw Hn H. cbn [gz_read_loop]. cbv zeta.
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  rewrite Hh. cbn [negb Z.eqb]. rewrite (pr_notend g He).
  replace ((g_how g =? LOOK) || (len <? g_size g * 2)) with false
    by (rewrite Hw, (proj2 (Z.ltb_ge _ _) Hn); reflexivity).
  replace (g_how g =? COPY) with true by (rewrite Hw; reflexivity).
  cbv beta iota.
  apply pr_implM_gbind'. eapply implM_mono; [exact H|]. intros [[g1 got] r1] s' ms' H'. cbn [fst snd] in H'.
  cbv beta iota zeta. destruct ((len - zlen got =? 0) || (r1 =? -1)); [apply pr_implM_gret; exact H'| exact H'].
Qed.

(** [how = GZIP], [len >= 2 * size]: gz_decomp into the caller's buffer; x.have = 0 after both results. *)
Lemma pr_read_gzip : forall n (g : G) len acc s Q ms, 0 < len < 2 ^ 31 -> x_have (g_x g) = 0 ->
  (g_eof g = 0 \/ s_ain (g_strm g) <> 0) -> g_how g <> LOOK -> g_how g <> COPY -> g_size g * 2 <= len ->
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
  intros n g len acc s Q ms Hl Hh He Hw Hc Hs H. cbn [gz_read_loop]. cbv zeta.
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  rewrite Hh. cbn [negb Z.eqb]. rewrite (pr_notend g He).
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

Lemma pr_skip_fetch : forall n (g : G) s Q ms, x_have (g_x g) = 0 -> (g_eof g = 0 \/ s_ain (g_strm g) <> 0) ->
  implM psegs (gz_fetch gops gfuel g) s
    (fun r s' ms' => if (snd r =? -1) && (x_have (g_x (fst r)) =? 0) then evt psegs (Q (fst r, -1) s') ms'
                     else if g_skip (fst r) =? 0 then evt psegs (Q (fst r, 0) s') ms'
                     else implM psegs (gz_skip_loop gops gfuel n (fst r)) s' Q ms') ms ->
  implM psegs (gz_skip_loop gops gfuel (S n) g) s Q ms.
Proof.
  intros n g s Q ms Hh He H. cbn [gz_skip_loop].
  rewrite Hh. cbn [negb Z.eqb]. rewrite (pr_notend g He). cbv beta iota zeta.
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


(** The head and stream-head cells change (inside [(Ag, Ag + 184)]) to those of [g'], the input kept (pending in
    [in]): the handle is [g'] (       's pg_rel_zs, with the head's next / skip / eof / past words changing too). *)
Lemma pr_rel_hd : forall (st : St) (m m' : mem) (g g' : G) Ag nxt nxt' inp outp start skip skip' ni no no' ti to how
    eof eof' past past' rst ao ao' pad0 pad1 p1 p2,
  Ag = addr (g_self g) -> gz_ok g' -> 0 < Ag -> Ag + GZ_STATE_SIZE < 2 ^ 63 ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem psegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate psegs zrd zri d_tin d_tout i_tin i_tout m (Ag + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) ->
  munch [(Ag, Ag + 184)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' Ag
    (gz_head (x_have (g_x g')) nxt' (x_pos (g_x g')) (g_mode g') (g_fd g') (addr (fst (g_path g')))
             (g_size g') (g_want g') inp outp (g_direct g') how start eof' past'
             (g_level g') (g_strategy g') rst skip' (g_seek g') (g_err g') (msg_addr addr g') (pad0_14 g' pad0) pad1) ->
  rw_cells psegs m' (Ag + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g')) ti no' ao' to p1 p2) ->
  gz_fields addr g' inp outp nxt' start skip' ni no' how eof' past' rst ao' ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g ->
  g_msg g' = g_msg g -> s_z (g_strm g') = s_z (g_strm g) -> s_ain (g_strm g') = s_ain (g_strm g) ->
  s_src (g_strm g') = s_src (g_strm g) -> g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g ->
  gz_live g' = gz_live g ->
  gzh st m' Ag (Some g').
Proof.
  intros st m m' g g' Ag nxt nxt' inp outp start skip skip' ni no no' ti to how eof eof' past past' rst ao ao' pad0 pad1
         p1 p2 Hfile Hok' HA HA63 Hf Hmem Hz Hdisj Hrng Hsrc Hmu0 Hwm Hhead' Hzs' Hf' Eself Ein Eout Epath Emsg Ez Eain
         Esrc Esize Emode Edirect Elive.
  split; [split; [rewrite Eself; exact Hfile|]|].
  2: { intros g1 E. injection E as <-. exact (conj Hok' (conj HA HA63)). }
  assert (Hmu : munch (hz_iv addr g) m m').
  { eapply munch_weaken; [|exact Hmu0]. intros x Hx. unfold hz_iv in Hx. cbn [outside] in Hx |- *.
    rewrite <- Hfile in Hx. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx. destruct Hx as [Hx _]. split; [lia| exact I]. }
  rewrite Hfile in Hhead', Hzs', Hz |- *.
  assert (Efp : gz_fp addr dblocks iblocks g' = gz_fp addr dblocks iblocks g).
  { unfold gz_fp, gz_allocs, gz_owned, z_allocs. rewrite Eself, Ein, Eout, Epath, Emsg, Ez, Esize. reflexivity. }
  assert (Eol : out_live g' -> out_live g).
  { unfold out_live. rewrite Esize, Emode, Edirect. tauto. }
  exists nxt', inp, outp, start, skip', ni, no', ti, to, how, eof', past', rst, ao', pad0, pad1, p1, p2.
  split; [exact Hhead'|].
  split; [exact Hzs'|].
  split; [exact Hf'|].
  split.
  { destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg). destruct Hf as (Hfi & Hfo & _).
    split; [|split; [|split; [|split]]].
    - intros Hs. rewrite Esize in Hs. rewrite Ein. destruct (Hfi Hs) as (p & Ep & ->).
      apply (u8arr_owned_hz psegs addr dblocks iblocks g m m' p (zlen (b_data (g_in g)))); try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen (b_data (g_in g)))). apply in_owned_in; [exact Hs| exact Ep].
      + unfold zlen. reflexivity.
      + apply Hin. exact Hs.
    - intros Hol. apply Eol in Hol. rewrite Eout. destruct (Hfo Hol) as (p & Ep & ->).
      apply (u8arr_owned_hz psegs addr dblocks iblocks g m m' p (zlen (b_data (g_out g)))); try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen (b_data (g_out g)))).
        apply in_owned_out; [exact (proj1 Hol)| exact Ep].
      + unfold zlen. reflexivity.
      + apply Hout. exact Hol.
    - rewrite Eain, Esrc. intros Ha. specialize (Huser Ha). destruct (Hsrc Ha) as [off Eoff].
      rewrite Eoff in Huser |- *. rewrite Ein. exact Huser.
    - rewrite Epath.
      apply (u8arr_owned_hz psegs addr dblocks iblocks g m m' (fst (g_path g)) (zlen (snd (g_path g)) + 1)); try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (fst (g_path g), zlen (snd (g_path g)) + 1)). apply in_owned_path.
      + rewrite <- zlen_app1. reflexivity.
    - intros p bs Em. rewrite Emsg in Em.
      apply (u8arr_owned_hz psegs addr dblocks iblocks g m m' p (zlen bs + 1)); try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g p bs Em).
      + rewrite <- zlen_app1. reflexivity.
      + apply (Hmsg p bs Em). }
  split.
  { unfold gz_zstate in Hz |- *. rewrite Ez.
    assert (Hz_sep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
              Forall (fun iv => disjoint_from (hz_iv addr g) (fst iv) (snd iv - fst iv)) (fp_of addr l)).
    { intros l Hl. apply Forall_forall. intros iv Hiv. apply (owned_sep_hz addr dblocks iblocks g iv Hdisj).
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
      apply in_fp. apply in_owned_z. apply Hl. exact Hpn. }
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ezz.
    - destruct Hz as [j Hj]. exists j. eapply rw_cells_transport; [exact Hj| exact Hmu| exact Hwm|].
      cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia|exact I].
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption]. rewrite Elive.
      eapply zrd_frame; [exact Hd| exact Hmu| exact Hwm| |].
      + cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. split; [lia|exact I].
      + apply Hz_sep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      eapply zri_frame; [exact Hi| exact Hmu| exact Hwm| |].
      + cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. split; [lia|exact I].
      + apply Hz_sep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn. }
  rewrite Efp. split; assumption.
Qed.

Lemma pr_rd_same : forall (g g' : G) st, rd_okG rd_file (Some g) st -> g_fd g' = g_fd g -> g_mode g' = g_mode g ->
  rd_okG rd_file (Some g') st.
Proof.
  intros g g' st H Efd Em g1 E Hm1. injection E as <-. rewrite Efd. rewrite Em in Hm1. exact (H g eq_refl Hm1).
Qed.

Lemma pr_used0 : forall g : G, g_seek g = 0 -> gz_used g = x_pos (g_x g).
Proof. intros g H. unfold gz_used. rewrite H. cbn [Z.eqb]. lia. Qed.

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

End ReadS.

(* ------------------------------------------------------------------------- *)
(* The run                                                                   *)
(* ------------------------------------------------------------------------- *)

(** gz_read's entry state and the caller's buffer, as ONE class (the saved registers, the client, the entry state and
    memory, the handle's address [r_A], the caller's buffer [r_Bf] of [r_len0] bytes, and the entry's facts), so that
    every text of the walk names them the same way. *)
Class RRun {St ptr DS IS Cl : Type} {X : @RCtx St ptr DS IS Cl} : Type := {
  r_ra : word; r_sp : word; r_gp : word; r_tp : word;
  r_s0 : word; r_s1 : word; r_s2 : word; r_s3 : word; r_s4 : word; r_s5 : word; r_s6 : word; r_s7 : word;
  r_s8 : word; r_s9 : word; r_s10 : word; r_s11 : word;
  r_c : Cl; r_lo : Z; r_sE : St; r_mE : mem; r_g0 : gzst ptr DS IS;
  r_A : Z; r_Bf : Z; r_len0 : Z;
  HenvE : env r_c r_sE r_mE (owned dblocks iblocks (Some r_g0)) r_sp r_tp r_lo;
  HlenE : r_lo <= bv_unsigned r_sp - stack_of FGz_read;
  HspE : bv_unsigned r_sp mod 16 = 0;
  Hlo0 : 0x5f000 <= r_lo;
  Hsp63 : bv_unsigned r_sp < 2 ^ 63;
  HAlo : r_A + GZ_STATE_SIZE <= r_lo;
  HA0 : 0 < r_A;
  HBf : 0 < r_Bf;
  HBf63 : r_Bf + r_len0 < 2 ^ 63;
  Hlen0 : 0 < r_len0 < 2 ^ 31;
  HBfs : r_Bf + r_len0 <= r_lo \/ bv_unsigned r_sp <= r_Bf;
  HBimg : rd_offimgN r_Bf r_len0;
  HB : gz_used r_g0 + r_len0 <= POS_MAX
}.

(** The class's inequalities as hypotheses of the goal, under their own names (for lia, and for [unfold .. in]). Once
    per proof. *)
Ltac rhyps :=
  pose proof Hs128 as Hs128; pose proof Hsf as Hsf; pose proof Hsg as Hsg; pose proof Hsd as Hsd;
  pose proof Hsr as Hsr; pose proof Hss as Hss;
  pose proof HlenE as HlenE; pose proof HspE as HspE; pose proof Hlo0 as Hlo0; pose proof Hsp63 as Hsp63;
  pose proof HAlo as HAlo; pose proof HA0 as HA0; pose proof HBf as HBf; pose proof HBf63 as HBf63;
  pose proof Hlen0 as Hlen0; pose proof HBfs as HBfs; pose proof HB as HB.

Section PathsK.
Context {St ptr DS IS Cl : Type} {X : @RCtx St ptr DS IS Cl} {R : @RRun St ptr DS IS Cl X}.
Local Notation G := (gzst ptr DS IS).
Local Notation gzh := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).
Local Notation ra := r_ra. Local Notation sp := r_sp. Local Notation gp := r_gp. Local Notation tp := r_tp.
Local Notation s0 := r_s0. Local Notation s1 := r_s1. Local Notation s2 := r_s2. Local Notation s3 := r_s3.
Local Notation s4 := r_s4. Local Notation s5 := r_s5. Local Notation s6 := r_s6. Local Notation s7 := r_s7.
Local Notation s8 := r_s8. Local Notation s9 := r_s9. Local Notation s10 := r_s10. Local Notation s11 := r_s11.
Local Notation c := r_c. Local Notation lo := r_lo. Local Notation sE := r_sE. Local Notation mE := r_mE.
Local Notation g0 := r_g0. Local Notation A := r_A. Local Notation Bf := r_Bf. Local Notation len0 := r_len0.

Lemma pr_sp' : bv_unsigned (wz (bv_unsigned sp + -112)) = bv_unsigned sp - 112.
Proof. rhyps. rewrite unsigned_lit; lia. Qed.

Lemma pr_sp_mod : bv_unsigned (wz (bv_unsigned sp + -112)) mod 16 = 0.
Proof.
  rhyps. rewrite pr_sp'. rewrite <- (Z.mod_add (bv_unsigned sp - 112) 7 16) by lia.
  replace (bv_unsigned sp - 112 + 7 * 16) with (bv_unsigned sp) by lia. exact HspE.
Qed.

(** At gz_read's loops and calls: what the gz layer owns at the frame's sp, the client framed since the
    entry, the frame, the handle, the caller's buffer its own. *)
Definition pr_inv (st : St) (m : mem) (g : G) : Prop :=
  env c st m (own (Some g)) (wz (bv_unsigned sp + -112)) tp lo /\ frame c sE st mE m sp [(Bf, Bf + len0)]
  /\ grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 /\ gzh st m A (Some g) /\ gz_erG (Some g)
  /\ g_mode g = GZ_READ /\ rd_okG rd_file (Some g) st /\ client c st sp Bf len0.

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
  intros st m g Hinv. rhyps. destruct (pr_stk st m g Hinv) as [STK _]. destruct Hinv as (Henv & _ & [j FR] & _). laws.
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
  gzh st' m' A (Some g') -> gz_erG (Some g') -> g_mode g' = GZ_READ -> rd_okG rd_file (Some g') st' ->
  pr_inv st' m' g' /\ (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m' x = m x).
Proof.
  intros st st' m m' g g' (Henv & Hfr & [j FR] & _ & _ & _ & _ & Hcl) Hfr' Henv' Hgf' Her' Hm' Hrok'. laws. rhyps.
  pose proof (Lmono c st st' m m' sp (wz (bv_unsigned sp + -112)) [] [] Hfr' ltac:(rewrite pr_sp'; lia) (fun x H => H))
    as Fr0.
  split; [|intros x Hx; exact (client_keep c st st' m m' sp [] Bf len0 x Fr0 Hcl Hx I)].
  refine (conj Henv' (conj _ (conj _ (conj Hgf' (conj Her' (conj Hm' (conj Hrok' _))))))).
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st' m m' sp (wz (bv_unsigned sp + -112)) [] [(Bf, Bf + len0)] Hfr'
                                            ltac:(rewrite pr_sp'; lia) (fun x _ => I))).
  - exists j. eapply pa_rw_cells_eq; [exact FR|]. intros x Hx. eapply Labove; [exact Hfr'| rewrite pr_sp'; lia| exact I].
  - exact (client_frame c st st' m m' sp [] Bf len0 Fr0 Hcl).
Qed.

(** A call that wrote the slice [(E, E + n)] of the caller's buffer returned: the invariant for its handle. *)
Lemma pr_call_ret_buf : forall st st' m m' g g' E n,
  pr_inv st m g -> frame c st st' m m' (wz (bv_unsigned sp + -112)) [(E, E + n)] ->
  env c st' m' (own (Some g')) (wz (bv_unsigned sp + -112)) tp lo ->
  gzh st' m' A (Some g') -> gz_erG (Some g') -> g_mode g' = GZ_READ -> rd_okG rd_file (Some g') st' ->
  Bf <= E -> 0 <= n -> E + n <= Bf + len0 ->
  pr_inv st' m' g'
  /\ (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> ~ (E <= bv_unsigned x < E + n) -> m' x = m x).
Proof.
  intros st st' m m' g g' E n (Henv & Hfr & [j FR] & _ & _ & _ & _ & Hcl) Hfr' Henv' Hgf' Her' Hm' Hrok' HE Hn HEn.
  laws. rhyps.
  pose proof (Lmono c st st' m m' sp (wz (bv_unsigned sp + -112)) [(E, E + n)] [(E, E + n)] Hfr'
                ltac:(rewrite pr_sp'; lia) (fun x H => H)) as Fr0.
  split.
  2: { intros x Hx Hnx. apply (client_keep c st st' m m' sp [(E, E + n)] Bf len0 x Fr0 Hcl Hx).
       cbn [outside]. split; [exact Hnx| exact I]. }
  refine (conj Henv' (conj _ (conj _ (conj Hgf' (conj Her' (conj Hm' (conj Hrok' _))))))).
  - refine (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st' m m' sp (wz (bv_unsigned sp + -112)) [(E, E + n)]
                                             [(Bf, Bf + len0)] Hfr' ltac:(rewrite pr_sp'; lia) _)).
    intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [lia| exact I].
  - exists j. eapply pa_rw_cells_eq; [exact FR|]. intros x Hx. eapply Labove; [exact Hfr'| rewrite pr_sp'; lia|].
    cbn [outside]. split; [|exact I]. cbn [cells_size csize Nat.add] in Hx. lia.
  - exact (client_frame c st st' m m' sp [(E, E + n)] Bf len0 Fr0 Hcl).
Qed.

(** A write inside the caller's buffer: [env] and the client framed. *)
Lemma pr_cpy_env : forall st m m' g E n, pr_inv st m g -> munch [(E, E + n)] m m' -> wmono psegs m m' ->
  mem_inv psegs m' -> Bf <= E -> E + n <= Bf + len0 ->
  env c st m' (own (Some g)) (wz (bv_unsigned sp + -112)) tp lo /\ frame c sE st mE m' sp [(Bf, Bf + len0)].
Proof.
  intros st m m' g E n Hinv MU WM MI H1 H2. rhyps. pose proof (pr_env_sp st m g Hinv) as Hsp.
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
  gzh st m' A (Some g') -> gz_erG (Some g') -> g_mode g' = GZ_READ -> rd_okG rd_file (Some g') st ->
  own (Some g') = own (Some g) -> pr_inv st m' g'.
Proof.
  intros st m m' g g' (Henv & Hfr & _ & Hgf & _ & _ & _ & Hcl) MU WM MI FR Hgf' Her' Hm' Hrok' Eo. laws. rhyps.
  destruct Hgf as [[Hfile _] _].
  destruct (Lown c st m m' _ _ tp lo Henv (pr_munch_head m m' g Hfile MU _) WM MI) as [Henv1 Hfr1].
  refine (conj _ (conj _ (conj FR (conj Hgf' (conj Her' (conj Hm' (conj Hrok' Hcl))))))).
  - rewrite Eo. exact Henv1.
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp (wz (bv_unsigned sp + -112)) [] [(Bf, Bf + len0)] Hfr1
                                            ltac:(rewrite pr_sp'; lia) (fun x _ => I))).
Qed.

(** The handle's cells and relation inside the invariant (input may be pending in [in]). *)
Lemma pr_rel : forall st m g, pr_inv st m g ->
  exists nxt inp outp skip ni no ti to rst ao pad0 pad1 p1 p2,
    rw_cells psegs m A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                          (g_size g) (g_want g) inp outp (g_direct g) (g_how g) (g_start g) (g_eof g) (g_past g)
                          (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g)
                          (pad0_14 g pad0) pad1)
    /\ rw_cells psegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
    /\ gz_fields addr g inp outp nxt (g_start g) skip ni no (g_how g) (g_eof g) (g_past g) rst ao
    /\ gz_mem psegs addr dblocks iblocks m g inp outp ni
    /\ gz_zstate psegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to
    /\ ivs_disjoint (gz_fp addr dblocks iblocks g)
    /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g)
    /\ A = addr (g_self g) /\ gz_ok g /\ A + GZ_STATE_SIZE < 2 ^ 63
    /\ (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) /\ skip = g_skip g
    /\ (16 <= length pad0)%nat.
Proof.
  intros st m g (_ & _ & _ & Hgz & Her & Hm & _).
  destruct Hgz as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as (Hgok & H0 & H1).
  destruct (Her g eq_refl Hm) as (_ & _ & _ & _ & _ & _ & E7 & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  pose proof Hf as (_ & _ & _ & Hfrd & _ & Hsk & _). destruct (Hfrd Hm) as (Est & Ehw & Eef & Eps).
  subst start how eof past.
  exists nxt, inp, outp, skip, ni, no, ti, to, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead|]. split; [exact Hzs|]. split; [exact Hf|]. split; [exact Hmem|]. split; [exact Hz|].
  split; [exact Hdisj|]. split; [exact Hrng|]. split; [exact Hfile|]. split; [exact Hgok|].
  split; [exact H1|].
  split; [intros N; destruct (E7 N) as (off & E & _); exists off; exact E|].
  split; [exact Hsk|]. eapply head_cells_pad0_len; exact Hhead.
Qed.

(** THE DIRECT COPY ARM'S INTERFACE (GzR/PReadGC proves it; GzR/PReadG's copy loop uses it).
    At the copy loop's head with [out] empty, not at the end, how = COPY and [len0 - zlen acc >= 2 * size]: the
    machine runs 1.4's inlined gz_load into the caller's buffer at [Bf + zlen acc] and reaches the PROGRESS UPDATE
    ([RReadGS.PC_GRP]) with the bytes read [got] counted in s9 and gz_load's result [r] (0, or -1 after a failed
    read: 1.4 counts the bytes read before the failure) in a0.  There: the invariant for gz_load's handle [g1] (the
    position not yet advanced; x.have still 0), the caller's buffer holding [acc ++ got] and then the unwritten rest,
    and [g1] at [g]'s position, seek, skip and fd.  The continuation [K] is gz_load's in the model; the progress
    update itself (x.pos += k, then the copy loop again or the exit) is the caller's. *)
Definition copy_arm_spec : Prop :=
  forall (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (K : G * list Z * Z -> St -> machine_state -> Prop),
  pr_inv st m g -> x_have (g_x g) = 0 -> (g_eof g = 0 \/ s_ain (g_strm g) <> 0) -> g_how g = COPY ->
  g_size g * 2 <= len0 - zlen acc -> zlen acc < len0 ->
  u8arr psegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc ->
  u8arr psegs m (Bf + zlen acc) rest -> x_pos (g_x g) + (len0 - zlen acc) <= POS_MAX -> frm0 fc ->
  (forall (g1 : G) (got : list Z) (r : Z) (st1 : St) (m1 : mem) (rest1 : list byte)
          (ra1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x26 x27 t3 t4 t5 t6 : word) (F1 : bvmap 5 word) (fc1 : bv 32),
     pr_inv st1 m1 g1 -> frm0 fc1 -> (r = 0 \/ r = -1) -> zlen got <= len0 - zlen acc ->
     u8arr psegs m1 Bf (gz_bytes (acc ++ got)) -> Z.of_nat (length rest1) = len0 - zlen acc - zlen got ->
     u8arr psegs m1 (Bf + zlen acc + zlen got) rest1 ->
     x_have (g_x g1) = 0 -> same_posG g g1 ->
     K (g1, got, r) st1
       (MS (mkR ra1 (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (len0 - zlen acc)) (wz r)
                a1 a2 a3 a4 a5 a6 a7 (wz (Bf + zlen acc)) (wz (zlen acc)) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                (wz (zlen got)) x26 x27 t3 t4 t5 t6)
           F1 (wz PC_GRP) fc1 None m1 (seg_rom psegs))) ->
  implM psegs (gz_load gops gfuel g (len0 - zlen acc)) st K
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (len0 - zlen acc)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (Bf + zlen acc)) (wz (zlen acc)) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27
             t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom psegs)).

End PathsK.

(** The arm's statement, closed over every context and every run: a [Prop]. *)
Definition copy_arm_stmt : Prop :=
  forall (St ptr DS IS Cl : Type) (X : @RCtx St ptr DS IS Cl) (R : @RRun St ptr DS IS Cl X), @copy_arm_spec St ptr DS IS Cl X R.

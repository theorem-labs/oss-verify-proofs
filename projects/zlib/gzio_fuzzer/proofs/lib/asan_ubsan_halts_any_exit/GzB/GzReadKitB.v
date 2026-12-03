(* SPDX-License-Identifier: MIT *)
(** * GzB.GzReadKitB — the read side's handle lemmas at the ASan image

    The lemmas of GzR.PRead / projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzR/PApi.v / PFetch / projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainE0/GzR/PGetc.v that the read side's A proofs use, without those files' cone
    (their walks are the plain image's). The model-only ones are copied as they are; the image-bound ones
    ([pr_u8arr_splitA], [pg_cb1A], [pr_rel_hdA]) take [bsegs] for [psegs]. Their proofs are unchanged. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr Frame ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require Import GzReadContracts GzRFrame.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Lemma pr_wr_at_splitA : forall (m : mem) a n k, wr_at bsegs m a n -> 0 <= k <= n ->
  wr_at bsegs m a k /\ wr_at bsegs m (a + k) (n - k).
Proof.
  intros m a n k (H0 & H1 & H) Hk. split.
  - split; [lia|]. split; [lia|]. intros i Hi. apply H. lia.
  - split; [lia|]. split; [lia|]. intros i Hi. replace (a + k + i) with (a + (k + i)) by lia. apply H. lia.
Qed.

(** The first [k] bytes of an array as a cell, and the rest. *)
Lemma pr_u8arr_splitA : forall (m : mem) a (l : list byte) k, u8arr bsegs m a l -> 0 <= k <= Z.of_nat (length l) ->
  rw_cells bsegs m a [CB (Z.to_nat k) (firstn (Z.to_nat k) l)] /\ u8arr bsegs m (a + k) (skipn (Z.to_nat k) l).
Proof.
  intros m a l k [Hb Hw] Hk.
  rewrite <- (firstn_skipn (Z.to_nat k) l) in Hb. apply bytes_at_app in Hb. destruct Hb as [Hb1 Hb2].
  rewrite length_firstn in Hb2. replace (Z.of_nat (Nat.min (Z.to_nat k) (length l))) with k in Hb2 by lia.
  destruct (pr_wr_at_splitA m a _ k Hw Hk) as [Hw1 Hw2].
  split.
  - replace (Z.to_nat k) with (length (firstn (Z.to_nat k) l)) at 1 by (rewrite length_firstn; lia).
    apply rw_cells_of_u8arr. split; [exact Hb1|]. rewrite length_firstn. replace (Z.of_nat _) with k by lia.
    exact Hw1.
  - split; [exact Hb2|]. rewrite length_skipn. replace (Z.of_nat (length l - Z.to_nat k)) with (Z.of_nat (length l) - k)
      by lia. exact Hw2.
Qed.

(** A one-byte array cell is a byte cell. *)
Lemma pg_cb1A : forall m a b, rw_cells bsegs m a [CB 1 [b]] -> rw_cells bsegs m a [C1 b].
Proof. intros m a b [[_ Hb] Hw]. split; [split; [exact (conj I I)| exact Hb]| exact Hw]. Qed.

(** The bytes of a list from [k] on. *)
Lemma pg_skipn_cons : forall (l : list Z) k, (k < length l)%nat ->
  skipn k (gz_bytes l) = Z_to_bv 8 (nth k l 0) :: skipn (S k) (gz_bytes l).
Proof.
  unfold gz_bytes. induction l as [|x l IH]; intros k Hk; cbn in Hk; [lia|].
  destruct k as [|k]; [reflexivity|]. cbn [map skipn nth]. apply IH. lia.
Qed.

(** Every element of a list of bytes is a byte (and so is the default). *)
Lemma pg_nth_byte : forall (l : list Z) k, Forall (fun c => 0 <= c < 256) l -> 0 <= nth k l 0 < 256.
Proof.
  induction l as [|x l IH]; intros k H; [destruct k; cbn; lia|].
  inversion H as [|? ? Hx Hl]; subst. destruct k as [|k]; [exact Hx| exact (IH k Hl)].
Qed.

Section ReadKitA.
Context {St ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable rd_eof : St -> Z -> Prop.
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.

Local Notation gzh := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** [not_reading g] in the code's terms. *)
Lemma pi_not_reading : forall g : G, not_reading g = true -> g_mode g <> GZ_READ \/ (g_err g <> 0 /\ g_err g <> -5).
Proof.
  intros g H. unfold not_reading in H. apply orb_true_iff in H. destruct H as [H|H].
  - left. intros E. rewrite E, Z.eqb_refl in H. discriminate H.
  - right. unfold read_blocked in H. apply andb_true_iff in H. destruct H as [H _].
    apply andb_true_iff in H. destruct H as [H _].
    apply negb_true_iff in H. apply orb_false_iff in H. destruct H as [H1 H2].
    apply Z.eqb_neq in H1, H2. unfold Z_OK, Z_BUF_ERROR in H1, H2. split; assumption.
Qed.

(** 1.4 (gzread.c's entry check, [Gz.GzRead.read_blocked]): past the check the handle reads, and is not blocked: its
    error is Z_OK / Z_BUF_ERROR, or a stall is pending ([again]), or data read before the error is still buffered
    ([x.have]).  1.3.1's text ended at the first disjunct, which 1.4 no longer implies; [pi_unblocked] splits it. *)
Lemma pi_reading : forall g : G, not_reading g = false -> g_mode g = GZ_READ /\ read_blocked g = false.
Proof.
  intros g H. unfold not_reading in H. apply orb_false_iff in H. destruct H as [H1 H2].
  apply negb_false_iff in H1. apply Z.eqb_eq in H1. split; [exact H1 | exact H2].
Qed.

Lemma pi_unblocked : forall g : G, read_blocked g = false ->
  (g_err g = 0 \/ g_err g = -5) \/ g_again g <> 0 \/ x_have (g_x g) <> 0.
Proof.
  intros g. unfold read_blocked.
  destruct (Z.eqb_spec (g_err g) Z_OK) as [E|E]; [intros _; left; left; exact E|].
  destruct (Z.eqb_spec (g_err g) Z_BUF_ERROR) as [E2|E2]; [intros _; left; right; exact E2|].
  destruct (Z.eqb_spec (g_again g) 0) as [E3|E3]; [|intros _; right; left; exact E3].
  destruct (Z.eqb_spec (x_have (g_x g)) 0) as [E4|E4]; [|intros _; right; right; exact E4].
  cbn. intros H. discriminate H.
Qed.

(** A read handle in the empty-read state meets [api_ok]. *)
Lemma pf_api_read : forall g : G, gz_er (Some g) -> g_mode g = GZ_READ -> api_ok (Some g).
Proof.
  intros g Her Hm g1 E. injection E as <-. destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  split; [intros Ha; exfalso; exact (Ha Eain)|].
  split; [intros Hw; exfalso; rewrite Hm in Hw; discriminate Hw| exact (Her g eq_refl)].
Qed.

(** A copy or skip of [k] bytes out of [out]. *)
Definition pr_upd (g : G) (k : Z) : G :=
  set_pos (x_pos (g_x g) + k) (set_have (x_have (g_x g) - k) (set_xnext (x_next (g_x g) + k) g)).

(* 1.4's gz_state (Gz/GzDefs.gzst): [g_junk] after [g_direct], [g_again] after [g_how]. *)
Ltac pr_rec g :=
  destruct g as [gself [gh gn gp] gmode gfd gpath gsize gwant gin gout gdirect gjunk ghow gagain gstart geof gpast
                 glevel gstrategy greset gskip gseek gerr gmsg [gsrc gain gnout gaout gz]];
  cbn [pr_upd set_pos set_have set_xnext set_x set_seek set_past g_self g_x g_mode g_fd g_path g_size g_want g_in g_out
       g_direct g_junk g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm
       s_src s_ain s_nout s_aout s_z x_have x_next x_pos] in *.

Lemma pr_upd_ok : forall (g : G) k, gz_ok g -> gz_er (Some g) -> g_mode g = GZ_READ ->
  0 < k <= x_have (g_x g) -> x_pos (g_x g) + k <= POS_MAX -> gz_ok (pr_upd g k).
Proof.
  intros g k H Her Hm Hk Hp. destruct (Her g eq_refl Hm) as (_ & _ & _ & _ & Hhv & _).
  unfold gz_ok, out_live in *. pr_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & Hag).
  specialize (Hhv ltac:(lia)).
  refine (conj _ (conj _ (conj _ (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 (conj H25 Hag))))))))))))))))))))))))); lia.
Qed.

Lemma pr_upd_er : forall (g : G) k, gz_er (Some g) -> g_mode g = GZ_READ -> 0 < k <= x_have (g_x g) ->
  gz_er (Some (pr_upd g k)).
Proof.
  intros g k H Hm Hk g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12). clear H. pr_rec g.
  specialize (H5 ltac:(lia)).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj _ (conj H6 (conj H7 (conj H8 (conj H9
         (conj H10 (conj H11 H12))))))))))). intros _. lia.
Qed.

Lemma pr_upd_fields : forall (g : G) k inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  0 < k <= x_have (g_x g) ->
  gz_fields addr (pr_upd g k) inp outp (nxt + k) start skip ni no how eof past rst ao.
Proof.
  intros g k inp outp nxt start skip ni no how eof past rst ao H Hm Hk.
  unfold gz_fields, out_live, comp_live in *. pr_rec g.
  destruct H as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  refine (conj F1 (conj F2 (conj _ (conj F4 (conj F5 (conj F6 (conj F7 F8))))))).
  intros Hol _. rewrite (F3 Hol (fun _ => ltac:(lia))). lia.
Qed.

Lemma pr_rd_same : forall (g g' : G) st, rd_ok rd_eof (Some g) st -> g_fd g' = g_fd g -> g_mode g' = g_mode g ->
  rd_ok rd_eof (Some g') st.
Proof.
  intros g g' st H Efd Em g1 E Hm1. injection E as <-. rewrite Efd. rewrite Em in Hm1. exact (H g eq_refl Hm1).
Qed.

(** The head cells change (inside [(A, A + 136)]) to those of [g']: the handle is [g']. *)
Lemma pr_rel_hdA : forall (st : St) (m m' : mem) (g g' : G) A nxt nxt' inp outp start skip ni no ti to how eof past past' rst ao pad0 pad1
    p1 p2,
  A = addr (g_self g) -> gz_ok g' -> 0 < A -> A + GZ_STATE_SIZE < 2 ^ 63 -> s_ain (g_strm g) = 0 ->
  rw_cells bsegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  munch [(A, A + 136)] m m' -> wmono bsegs m m' ->
  rw_cells bsegs m' A
    (gz_head (x_have (g_x g')) nxt' (x_pos (g_x g')) (g_mode g') (g_fd g') (addr (fst (g_path g')))
             (g_size g') (g_want g') inp outp (g_direct g') how start eof past'
             (g_level g') (g_strategy g') rst skip (g_seek g') (g_err g') (msg_addr addr g') (pad0_14 g' pad0) pad1) ->
  gz_fields addr g' inp outp nxt' start skip ni no how eof past' rst ao ->
  s_ain (g_strm g') = 0 ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g ->
  g_msg g' = g_msg g -> s_z (g_strm g') = s_z (g_strm g) ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g ->
  gzh st m' A (Some g').
Proof.
  intros st m m' g g' A nxt nxt' inp outp start skip ni no ti to how eof past past' rst ao pad0 pad1 p1 p2
         Hfile Hok' HA HA63 Eain Hzs Hf Hmem Hz Hdisj Hrng MU WM GH Hf' Eain' Eself Ein Eout Epath Emsg Ez Esize Emode
         Edir.
  split; [split; [rewrite Eself; exact Hfile|]|].
  2: { intros g1 E. injection E as <-. exact (conj Hok' (conj HA HA63)). }
  rewrite Hfile in GH, Hzs, Hz, MU |- *.
  refine (gz_rel_hz bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
            m m' g g' nxt' inp outp start skip ni ni no ti to how eof past' rst ao pad0 pad1 p1 p2
            nxt start skip no how eof past rst ao Hf Hmem Hz Hdisj Hrng _ WM GH _ Hf' Eain' Eself Ein Eout Epath Emsg Ez
            Esize Emode Edir ltac:(eapply gz_live_fields; [exact Hf| exact Hf'| exact Emode])).
  - eapply munch_weaken; [|exact MU]. intros x Hx. unfold hz_iv in Hx. cbn [outside] in Hx |- *.
    destruct Hx as [Hx _]. split; [unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx; lia| exact I].
  - rewrite Eain'. rewrite Eain in Hzs. eapply rw_cells_transport; [exact Hzs| exact MU| exact WM|].
    cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia.
Qed.

End ReadKitA.

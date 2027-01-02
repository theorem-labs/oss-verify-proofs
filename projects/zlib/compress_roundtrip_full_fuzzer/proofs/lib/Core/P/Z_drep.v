(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 e602b8e5d10aca13e71ce564318753db *)
                                               
                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Definition Z_ZCALLOC : Z := 0x1cafc.
Definition Z_ZCFREE : Z := 0x1cb0c.
Definition Z_SL_DESC : Z := 0x2d640.
Definition Z_SD_DESC : Z := 0x2d660.
Definition Z_SBL_DESC : Z := 0x2d680.

Notation DS_SIZE := 5968 (only parsing).
Notation DS_WIN := 65536 (only parsing).
Notation DS_NPREV := 32768 (only parsing).
Notation DS_NHEAD := 32768 (only parsing).
Notation DS_PEND := 65536 (only parsing).

(* zlib 1.4 gzio (       ): z_errmsg's ten pointers as the issued binary holds them at        ; the sixth was
   still 1.3.1's         *)
Definition Z_ERRMSG_PTRS : list Z := [0x10459; 0x106ca; 0x10368; 0x10505; 0x1041a; 0x102ff; 0x1055e; 0x10551; 0x10650; 0x10368].
Definition msg_ptr (k : Z) : Z := if k <? 0 then 0 else nth (Z.to_nat k) Z_ERRMSG_PTRS 0.

Definition cell_sim (c c' : cell) : Prop :=
  match c, c' with
  | C8 v, C8 v' => v = v'
  | C4 v, C4 v' => le4 v = le4 v'
  (* 1.4 (zl14-cmp): a word stored into a junk cell (bi_used, slid) closes it again *)
  | C4 v, CB n' bs' => n' = 4%nat /\ bs' = le4 v
  | C2 v, C2 v' => le2 v = le2 v'
  | C1 b, C1 b' => b = b'
  | CB n bs, CB n' bs' => n = n' /\ bs = bs'
  | _, _ => False
  end.
Fixpoint cells_sim (cs cs' : list cell) : Prop :=
  match cs, cs' with
  | [], [] => True
  | c :: r, c' :: r' => cell_sim c c' /\ cells_sim r r'
  | _, _ => False
  end.

Lemma cell_sim_props : forall c c', cell_sim c c' -> cbytes c' = cbytes c /\ csize c' = csize c /\ (cell_wf c -> cell_wf c').
Proof.
  intros [v|v|v|b|n bs] [v'|v'|v'|b'|n' bs'] H; unfold cell_sim in H; try (exfalso; exact H); cbn [cbytes csize cell_wf].
  - subst. auto.
  - rewrite H. auto.
  - destruct H as [-> ->]. split; [reflexivity|]. split; [reflexivity|]. intros _. apply length_le4.
  - rewrite H. auto.
  - subst. auto.
  - destruct H as [-> ->]. auto.
Qed.

Lemma cells_sim_props : forall cs cs', cells_sim cs cs' ->
  cells_bytes cs' = cells_bytes cs /\ cells_size cs' = cells_size cs /\ (cells_wf cs -> cells_wf cs').
Proof.
  induction cs as [|c cs IH]; intros [|c' cs'] H; cbn [cells_sim] in H; try (exfalso; exact H); [auto|].
  destruct H as [H1 H2]. destruct (cell_sim_props _ _ H1) as (A1 & A2 & A3). destruct (IH _ H2) as (B1 & B2 & B3).
  cbn [cells_bytes cells_size cells_wf]. rewrite A1, A2, B1, B2.
  split; [reflexivity|]. split; [reflexivity|]. intros [W1 W2]. split; [apply A3; exact W1| apply B3; exact W2].
Qed.


Record dlay : Type := mkDL {
  dl_S : Z;
  dl_As : Z;
  dl_Aw : Z;
  dl_Ap : Z;
  dl_Ah : Z;
  dl_Ab : Z;
  dl_NI : Z;
  dl_NO : Z
}.

Definition dfoot (L : dlay) : list ivl :=
  [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + DS_WIN); (dl_Ap L, dl_Ap L + 2 * DS_NPREV);
   (dl_Ah L, dl_Ah L + 2 * DS_NHEAD); (dl_Ab L, dl_Ab L + DS_PEND)].

Definition blk_ok (A n : Z) : Prop := 0 < A /\ A mod 16 = 0 /\ A + n < 2^62 /\ (A + n <= 0x10000 \/ 0x40000 <= A).
Definition apart (A n B k : Z) : Prop := A + n <= B \/ B + k <= A.

Record dlay_ok (L : dlay) : Prop := mkDLok {
  lo_s : blk_ok (dl_As L) DS_SIZE;
  lo_w : blk_ok (dl_Aw L) DS_WIN;
  lo_p : blk_ok (dl_Ap L) (2 * DS_NPREV);
  lo_h : blk_ok (dl_Ah L) (2 * DS_NHEAD);
  lo_b : blk_ok (dl_Ab L) DS_PEND;
  lo_S : 0 < dl_S L /\ dl_S L mod 8 = 0 /\ dl_S L + 112 < 2^63;
  lo_sw : apart (dl_As L) DS_SIZE (dl_Aw L) DS_WIN;
  lo_sp : apart (dl_As L) DS_SIZE (dl_Ap L) (2 * DS_NPREV);
  lo_sh : apart (dl_As L) DS_SIZE (dl_Ah L) (2 * DS_NHEAD);
  lo_sb : apart (dl_As L) DS_SIZE (dl_Ab L) DS_PEND;
  lo_wp : apart (dl_Aw L) DS_WIN (dl_Ap L) (2 * DS_NPREV);
  lo_wh : apart (dl_Aw L) DS_WIN (dl_Ah L) (2 * DS_NHEAD);
  lo_wb : apart (dl_Aw L) DS_WIN (dl_Ab L) DS_PEND;
  lo_ph : apart (dl_Ap L) (2 * DS_NPREV) (dl_Ah L) (2 * DS_NHEAD);
  lo_pb : apart (dl_Ap L) (2 * DS_NPREV) (dl_Ab L) DS_PEND;
  lo_hb : apart (dl_Ah L) (2 * DS_NHEAD) (dl_Ab L) DS_PEND;
  lo_Ss : apart (dl_S L) 112 (dl_As L) DS_SIZE;
  lo_Sw : apart (dl_S L) 112 (dl_Aw L) DS_WIN;
  lo_Sp : apart (dl_S L) 112 (dl_Ap L) (2 * DS_NPREV);
  lo_Sh : apart (dl_S L) 112 (dl_Ah L) (2 * DS_NHEAD);
  lo_Sb : apart (dl_S L) 112 (dl_Ab L) DS_PEND
}.

(* The stream (apart from the image: below         or above it, as a mallocng block may lie) is a heap block below
   the free stack [lo, hi) or lies in a caller's frame at or above hi; the input pointer is below lo or at or above
   hi; hi + 112 < 2^63 (once implied by hi <= dl_S L).  Named definitions keep [lia] contexts disjunction-free. *)
Definition dbel_S (L : dlay) (lo hi : Z) : Prop := dl_S L + 112 <= lo \/ hi <= dl_S L.
Definition dbel_NI (L : dlay) (lo hi : Z) : Prop := dl_NI L < lo \/ hi <= dl_NI L.
Definition dimg_S (L : dlay) : Prop := dl_S L + 112 <= 0x10000 \/ 0x40000 <= dl_S L.

Definition dlay_below (L : dlay) (lo hi : Z) : Prop :=
  0x40000 <= lo /\ dl_As L + DS_SIZE <= lo /\ dl_Aw L + DS_WIN <= lo /\ dl_Ap L + 2 * DS_NPREV <= lo /\ dl_Ah L + 2 * DS_NHEAD <= lo
  /\ dl_Ab L + DS_PEND <= lo /\ dimg_S L /\ hi + 112 < 2^63 /\ dbel_S L lo hi /\ dbel_NI L lo hi.

Lemma dbel_S_mono : forall L lo hi hi', dbel_S L lo hi -> hi' <= hi -> dbel_S L lo hi'.
Proof. unfold dbel_S. intros. lia. Qed.
Lemma dbel_NI_mono : forall L lo hi hi', dbel_NI L lo hi -> hi' <= hi -> dbel_NI L lo hi'.
Proof. unfold dbel_NI. intros. lia. Qed.
Lemma dlay_below_img : forall L lo hi, dlay_below L lo hi -> dimg_S L.
Proof. unfold dlay_below. tauto. Qed.
Lemma dlay_below_S : forall L lo hi, dlay_below L lo hi -> dbel_S L lo hi.
Proof. unfold dlay_below. tauto. Qed.
Lemma dlay_below_NI : forall L lo hi, dlay_below L lo hi -> dbel_NI L lo hi.
Proof. unfold dlay_below. tauto. Qed.
Lemma dlay_below_mono : forall L lo hi hi', dlay_below L lo hi -> hi' <= hi -> dlay_below L lo hi'.
Proof.
  unfold dlay_below. intros L lo hi hi' (H1 & H2 & H3 & H4 & H5 & H6 & H0 & H9 & H7 & H8) Hle.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact H0|]. split; [lia|].
  split; [eapply dbel_S_mono; eassumption| eapply dbel_NI_mono; eassumption].
Qed.

Definition RELRO_LO : Z := 0x2d550.
Definition RELRO_HI : Z := 0x2d738.
Definition relro_clean (m : mem) : Prop := forall a : word, RELRO_LO <= bv_unsigned a < RELRO_HI -> m a = None.

Lemma relro_clean_munch : forall W m m', relro_clean m -> munch W m m' -> disjoint_from W RELRO_LO (RELRO_HI - RELRO_LO) -> relro_clean m'.
Proof.
  intros W m m' H MU D a Ha. rewrite (MU a); [apply H; exact Ha|].
  eapply disjoint_outside; [exact D| lia].
Qed.

Section Groups.
Variable m : mem.
Variable L : dlay.
Variable s : deflate_state.

Definition dsA_cells (h1 h2 h3 h4 h5 : list byte) : list cell :=
  [C8 (wz (dl_S L));
   C4 (wz (ds_status s)); CB 4 h1;
   C8 (wz (dl_Ab L));
   C8 (wz (ds_pending_buf_size s));
   C8 (wz (dl_Ab L + ds_pending_out s));
   C8 (wz (ds_pending s));
   C4 (wz (ds_wrap s)); CB 4 h2;
   C8 (wz (ds_gzhead s));
   C8 (wz (ds_gzindex s));
   C1 (Z_to_bv 8 (ds_method s)); CB 3 h3;
   C4 (wz (ds_last_flush s));
   C4 (wz (ds_w_size s));
   C4 (wz (ds_w_bits s));
   C4 (wz (ds_w_mask s)); CB 4 h4;
   C8 (wz (dl_Aw L));
   C8 (wz (ds_window_size s));
   C8 (wz (dl_Ap L));
   C8 (wz (dl_Ah L));
   C4 (wz (ds_ins_h s));
   C4 (wz (ds_hash_size s));
   C4 (wz (ds_hash_bits s));
   C4 (wz (ds_hash_mask s));
   C4 (wz (ds_hash_shift s)); CB 4 h5;
   C8 (wz (ds_block_start s));
   C4 (wz (ds_match_length s));
   C4 (wz (ds_prev_match s));
   C4 (wz (ds_match_available s));
   C4 (wz (ds_strstart s));
   C4 (wz (ds_match_start s));
   C4 (wz (ds_lookahead s));
   C4 (wz (ds_prev_length s));
   C4 (wz (ds_max_chain_length s));
   C4 (wz (ds_max_lazy_match s));
   C4 (wz (ds_level s));
   C4 (wz (ds_strategy s));
   C4 (wz (ds_good_match s));
   C4 (wz (ds_nice_match s))].

Definition dsB_cells (h1 h2 h3 : list byte) : list cell :=
  [C8 (wz (dl_As L + 212));  C4 (wz (ds_l_max_code s));  CB 4 h1; C8 (wz Z_SL_DESC);
   C8 (wz (dl_As L + 2504)); C4 (wz (ds_d_max_code s));  CB 4 h2; C8 (wz Z_SD_DESC);
   C8 (wz (dl_As L + 2748)); C4 (wz (ds_bl_max_code s)); CB 4 h3; C8 (wz Z_SBL_DESC)].

Definition dsBi_cells (d1 d2 d3 d4 d5 d6 : word) (h1 h2 h3 : list byte) : list cell :=
  [C8 d1; C4 (wz (ds_l_max_code s));  CB 4 h1; C8 d2;
   C8 d3; C4 (wz (ds_d_max_code s));  CB 4 h2; C8 d4;
   C8 d5; C4 (wz (ds_bl_max_code s)); CB 4 h3; C8 d6].

Definition dsC_cells : list cell := [C4 (wz (ds_heap_len s)); C4 (wz (ds_heap_max s))].

(* 1.4 (zl14-cmp pilot): bi_used (int, 5944) and slid (int, 5960) are new; high_water moves 5944 -> 5952 and the
   struct grows 5952 -> 5968. bi_used and slid are junk here (h3, h4): no harness call reads them (deflateUsed,
   deflateCopy). The two 4-byte pads after them are zero: 1.4's deflateInit2_ zeroes the whole state. *)
Definition dsD_cells (h0 h1 h2 h3 h4 : list byte) : list cell :=
  [CB 7 h0;
   C8 (wz (dl_Ab L + ds_lit_bufsize s));
   C4 (wz (ds_lit_bufsize s));
   C4 (wz (ds_sym_next s));
   C4 (wz (ds_sym_end s)); CB 4 h1;
   C8 (wz (ds_opt_len s));
   C8 (wz (ds_static_len s));
   C4 (wz (ds_matches s));
   C4 (wz (ds_insert s));
   C2 (wz (ds_bi_buf s)); CB 2 h2;
   C4 (wz (ds_bi_valid s));
   CB 4 h3; C4 (wz 0);
   C8 (wz (ds_high_water s));
   CB 4 h4; C4 (wz 0)].


End Groups.

Record dlens (s : deflate_state) : Prop := mkDLens {
  ln_ltf : arr_len (ds_dyn_ltree_fc s) = 573; ln_ltd : arr_len (ds_dyn_ltree_dl s) = 573;
  ln_dtf : arr_len (ds_dyn_dtree_fc s) = 61;  ln_dtd : arr_len (ds_dyn_dtree_dl s) = 61;
  ln_btf : arr_len (ds_bl_tree_fc s) = 39;    ln_btd : arr_len (ds_bl_tree_dl s) = 39;
  ln_blc : arr_len (ds_bl_count s) = 16;      ln_heap : arr_len (ds_heap s) = 573;
  ln_dep : arr_len (ds_depth s) = 573;
  ln_win : arr_len (ds_window s) = DS_WIN;    ln_prev : arr_len (ds_prev s) = DS_NPREV;
  ln_head : arr_len (ds_head s) = DS_NHEAD;   ln_pend : arr_len (ds_pending_buf s) = DS_PEND
}.


Definition zs_priv_cells (L : dlay) (msg dt adler : Z) (p3 : list byte) (resv : word) : list cell :=
  [C8 (wz (msg_ptr msg)); C8 (wz (dl_As L)); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0);
   C4 (wz dt); CB 4 p3; C8 (wz adler); C8 resv].

Definition zs_call_cells (L : dlay) (c : cstrm) (p1 p2 p3 : list byte) (resv : word) : list cell :=
  [C8 (wz (dl_NI L + cs_next_in c)); C4 (wz (cs_avail_in c)); CB 4 p1; C8 (wz (cs_total_in c));
   C8 (wz (dl_NO L + Z.of_nat (length (cs_out_rev c)))); C4 (wz (cs_avail_out c)); CB 4 p2; C8 (wz (cs_total_out c))]
  ++ zs_priv_cells L (cs_msg c) (cs_data_type c) (cs_adler c) p3 resv.


Definition zb8 (l : list Z) : list byte := map (Z_to_bv 8) l.
(* With no input the pointer is never read, so [dl_NI L] may be any representative of next_in (mod 2^64). *)
Definition outv (rest0 : list byte) (c : cstrm) : list byte := zb8 (rev (cs_out_rev c)) ++ skipn (length (cs_out_rev c)) rest0.

Lemma outv_emit : forall rest0 c l, (length (cs_out_rev c) + length l <= length rest0)%nat ->
  outv rest0 (cs_emit c l)
  = firstn (length (cs_out_rev c)) (outv rest0 c) ++ zb8 l ++ skipn (length (cs_out_rev c) + length l) (outv rest0 c).
Proof.
  intros rest0 c l H. unfold outv, cs_emit. destruct c as [ci cn ca o cao cti cto cm cd cad]; cbn [cs_out_rev cset_out_rev] in *.
  set (k := length o) in *.
  assert (Lk : length (zb8 (rev o)) = k) by (unfold zb8; rewrite length_map, length_rev; reflexivity).
  rewrite rev_append_rev, rev_app_distr, rev_involutive, length_app, length_rev.
  unfold zb8 at 1. rewrite map_app. fold (zb8 (rev o)). fold (zb8 l).
  rewrite ?firstn_app, ?Lk, ?Nat.sub_diag, ?firstn_O, ?app_nil_r, ?firstn_all2 by lia.
  rewrite skipn_app, Lk, (skipn_all2 (zb8 (rev o))) by lia. cbn [app].
  replace (k + length l - k)%nat with (length l) by lia. rewrite skipn_skipn.
  subst k. rewrite <- app_assoc. reflexivity.
Qed.

Lemma zb8_length : forall l, length (zb8 l) = length l.
Proof. intros. unfold zb8. apply length_map. Qed.
Lemma outv_length : forall rest0 c, (length (cs_out_rev c) <= length rest0)%nat -> length (outv rest0 c) = length rest0.
Proof. intros rest0 c H. unfold outv. rewrite length_app, zb8_length, length_rev, length_skipn. lia. Qed.

(* A pointer into a non-empty input is a non-null address. *)

(* With [dbel_NI]: the input lies below lo or at or above the free stack's top. *)
Definition dsep_NI (L : dlay) (nin lo : Z) : Prop := dl_NI L + nin <= lo \/ lo <= dl_NI L.

Record dio_sep (L : dlay) (nin nout lo : Z) : Prop := mkDio {
  io_ni : 0 < dl_NI L /\ 0 <= nin;
  io_nlo : dsep_NI L nin lo;
  io_nhi : nin = 0 \/ dl_NI L + nin < 2^64;
  io_no : 0 < dl_NO L /\ 0 <= nout /\ dl_NO L + nout <= lo;
  io_img : dl_NO L + nout <= 0x10000 \/ 0x40000 <= dl_NO L;
  io_io : apart (dl_NI L) nin (dl_NO L) nout;
  io_is : apart (dl_NI L) nin (dl_As L) DS_SIZE;  io_iw : apart (dl_NI L) nin (dl_Aw L) DS_WIN;
  io_ip : apart (dl_NI L) nin (dl_Ap L) (2 * DS_NPREV);  io_ih : apart (dl_NI L) nin (dl_Ah L) (2 * DS_NHEAD);
  io_ib : apart (dl_NI L) nin (dl_Ab L) DS_PEND;
  io_os : apart (dl_NO L) nout (dl_As L) DS_SIZE;  io_ow : apart (dl_NO L) nout (dl_Aw L) DS_WIN;
  io_op : apart (dl_NO L) nout (dl_Ap L) (2 * DS_NPREV);  io_oh : apart (dl_NO L) nout (dl_Ah L) (2 * DS_NHEAD);
  io_ob : apart (dl_NO L) nout (dl_Ab L) DS_PEND;
  io_iS : apart (dl_NI L) nin (dl_S L) 112;
  io_oS : apart (dl_NO L) nout (dl_S L) 112
}.

Lemma dio_nhi_pos : forall L nin nout lo, dio_sep L nin nout lo -> 0 < nin -> dl_NI L + nin < 2^64.
Proof. intros L nin nout lo IO P. destruct (io_nhi _ _ _ _ IO); lia. Qed.

Lemma dio_below_NI : forall L nin nout lo hi, dio_sep L nin nout lo -> dlay_below L lo hi ->
  dl_NI L + nin <= lo \/ hi <= dl_NI L.
Proof.
  intros L nin nout lo hi IO BEL. pose proof (io_nlo _ _ _ _ IO) as A. apply dlay_below_NI in BEL.
  unfold dsep_NI, dbel_NI in *. pose proof (io_ni _ _ _ _ IO). lia.
Qed.




Section Frame.
Variables (m m' : mem) (L : dlay) (s : deflate_state).




















End Frame.



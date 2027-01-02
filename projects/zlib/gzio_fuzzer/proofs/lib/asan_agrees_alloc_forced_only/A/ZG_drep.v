(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_drep.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 323 of its 416 lines of code are new or changed and 355 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/ZG_drep.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Record dimg : Type := mkDimg {
  di_top : Z;
  di_zcalloc : Z;
  di_zcfree : Z;
  di_sl : Z;
  di_sd : Z;
  di_sbl : Z;
  di_errmsg : list Z
}.

Definition msg_ptr (I : dimg) (k : Z) : Z := if k <? 0 then 0 else nth (Z.to_nat k) (di_errmsg I) 0.

Lemma rw_cells_sim : forall segs (m : mem) A cs cs', rw_cells segs m A cs -> cells_sim cs cs' -> rw_cells segs m A cs'.
Proof.
  intros segs m A cs cs' H S. destruct (cells_sim_props _ _ S) as (B & Z & W).
  destruct H as [[Hwf Hb] Hw]. split; [split; [apply W; exact Hwf| rewrite B; exact Hb]| rewrite Z; exact Hw].
Qed.

Definition sh_apart (S X n : Z) : Prop := X + n <= shad S \/ shad S + 14 <= X.

Record dlay_okA (I : dimg) (L : dlay) : Prop := mkDLokA {

  la_s : 0 < dl_As L /\ dl_As L mod 16 = 0 /\ dl_As L + DS_SIZE <= 2^47 /\ (dl_As L + DS_SIZE <= 0x10000 \/ di_top I <= dl_As L);
  la_w : 0 < dl_Aw L /\ dl_Aw L mod 16 = 0 /\ dl_Aw L + DS_WIN <= 2^47 /\ (dl_Aw L + DS_WIN <= 0x10000 \/ di_top I <= dl_Aw L);
  la_p : 0 < dl_Ap L /\ dl_Ap L mod 16 = 0 /\ dl_Ap L + 2 * DS_NPREV <= 2^47 /\ (dl_Ap L + 2 * DS_NPREV <= 0x10000 \/ di_top I <= dl_Ap L);
  la_h : 0 < dl_Ah L /\ dl_Ah L mod 16 = 0 /\ dl_Ah L + 2 * DS_NHEAD <= 2^47 /\ (dl_Ah L + 2 * DS_NHEAD <= 0x10000 \/ di_top I <= dl_Ah L);
  la_b : 0 < dl_Ab L /\ dl_Ab L mod 16 = 0 /\ dl_Ab L + DS_PEND <= 2^47 /\ (dl_Ab L + DS_PEND <= 0x10000 \/ di_top I <= dl_Ab L);

  la_S : 0 < dl_S L /\ dl_S L mod 8 = 0 /\ dl_S L + 112 <= 2^47 /\ di_top I <= dl_S L;

  la_sw : apart (dl_As L) DS_SIZE (dl_Aw L) DS_WIN;
  la_sp : apart (dl_As L) DS_SIZE (dl_Ap L) (2 * DS_NPREV);
  la_sh : apart (dl_As L) DS_SIZE (dl_Ah L) (2 * DS_NHEAD);
  la_sb : apart (dl_As L) DS_SIZE (dl_Ab L) DS_PEND;
  la_wp : apart (dl_Aw L) DS_WIN (dl_Ap L) (2 * DS_NPREV);
  la_wh : apart (dl_Aw L) DS_WIN (dl_Ah L) (2 * DS_NHEAD);
  la_wb : apart (dl_Aw L) DS_WIN (dl_Ab L) DS_PEND;
  la_ph : apart (dl_Ap L) (2 * DS_NPREV) (dl_Ah L) (2 * DS_NHEAD);
  la_pb : apart (dl_Ap L) (2 * DS_NPREV) (dl_Ab L) DS_PEND;
  la_hb : apart (dl_Ah L) (2 * DS_NHEAD) (dl_Ab L) DS_PEND;
  la_Ss : apart (dl_S L) 112 (dl_As L) DS_SIZE;
  la_Sw : apart (dl_S L) 112 (dl_Aw L) DS_WIN;
  la_Sp : apart (dl_S L) 112 (dl_Ap L) (2 * DS_NPREV);
  la_Sh : apart (dl_S L) 112 (dl_Ah L) (2 * DS_NHEAD);
  la_Sb : apart (dl_S L) 112 (dl_Ab L) DS_PEND;

  la_zs : sh_apart (dl_S L) (dl_As L) DS_SIZE;
  la_zw : sh_apart (dl_S L) (dl_Aw L) DS_WIN;
  la_zp : sh_apart (dl_S L) (dl_Ap L) (2 * DS_NPREV);
  la_zh : sh_apart (dl_S L) (dl_Ah L) (2 * DS_NHEAD);
  la_zb : sh_apart (dl_S L) (dl_Ab L) DS_PEND;
  la_zS : sh_apart (dl_S L) (dl_S L) 112
}.

Definition dlay_below (L : dlay) (lo hi : Z) : Prop :=
  0x10000 <= lo /\ dl_As L + DS_SIZE <= lo /\ dl_Aw L + DS_WIN <= lo /\ dl_Ap L + 2 * DS_NPREV <= lo /\ dl_Ah L + 2 * DS_NHEAD <= lo
  /\ dl_Ab L + DS_PEND <= lo /\ dl_S L + 112 <= lo /\ lo <= hi.

Definition dchunks (L : dlay) : list (Z * Z) :=
  [(dl_Ab L, 65536); (dl_Ah L, 65536); (dl_Ap L, 65536); (dl_Aw L, 65536); (dl_As L, 5968)].

Definition in_dblocks (L : dlay) (a : Z) : Prop :=
  dl_As L <= a < dl_As L + DS_SIZE \/ dl_Aw L <= a < dl_Aw L + DS_WIN \/ dl_Ap L <= a < dl_Ap L + 2 * DS_NPREV
  \/ dl_Ah L <= a < dl_Ah L + 2 * DS_NHEAD \/ dl_Ab L <= a < dl_Ab L + DS_PEND.

Section Groups.
Variables (I : dimg) (segs : list Segment) (m : mem) (L : dlay) (s : deflate_state).

Definition dsA : Prop := exists h1 h2 h3 h4 h5, rw_cells segs m (dl_As L) (dsA_cells L s h1 h2 h3 h4 h5).

Definition dsB_cells (h1 h2 h3 : list byte) : list cell :=
  [C8 (wz (dl_As L + 212));  C4 (wz (ds_l_max_code s));  CB 4 h1; C8 (wz (di_sl I));
   C8 (wz (dl_As L + 2504)); C4 (wz (ds_d_max_code s));  CB 4 h2; C8 (wz (di_sd I));
   C8 (wz (dl_As L + 2748)); C4 (wz (ds_bl_max_code s)); CB 4 h3; C8 (wz (di_sbl I))].
Definition dsB : Prop := exists h1 h2 h3, rw_cells segs m (dl_As L + 2904) (dsB_cells h1 h2 h3).
Definition dsC : Prop := rw_cells segs m (dl_As L + 5300) (dsC_cells s).
Definition dsD : Prop := exists h0 h1 h2 h3 h4, rw_cells segs m (dl_As L + 5881) (dsD_cells L s h0 h1 h2 h3 h4).

Definition dlt : Prop := u16arr segs m (dl_As L + 212) (avct (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) 573).
Definition ddt : Prop := u16arr segs m (dl_As L + 2504) (avct (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s) 61).
Definition dbt : Prop := u16arr segs m (dl_As L + 2748) (avct (ds_bl_tree_fc s) (ds_bl_tree_dl s) 39).
Definition dblc : Prop := u16arr segs m (dl_As L + 2976) (av16 (ds_bl_count s) 16).
Definition dheap : Prop := u32arr segs m (dl_As L + 3008) (av32 (ds_heap s) 573).
Definition ddep : Prop := u8arr segs m (dl_As L + 5308) (av8 (ds_depth s) 573).

Definition dwin : Prop := u8arr segs m (dl_Aw L) (av8 (ds_window s) DS_WIN).
Definition dprev : Prop := u16arr segs m (dl_Ap L) (av16 (ds_prev s) DS_NPREV).
Definition dhead : Prop := u16arr segs m (dl_Ah L) (av16 (ds_head s) DS_NHEAD).
Definition dpend : Prop := u8arr segs m (dl_Ab L) (av8 (ds_pending_buf s) DS_PEND).
End Groups.

Definition dsBi (I : dimg) (segs : list Segment) (m : mem) (L : dlay) (s : deflate_state) : Prop :=
  exists d1 d2 d3 d4 d5 d6 h1 h2 h3, rw_cells segs m (dl_As L + 2904) (dsBi_cells s d1 d2 d3 d4 d5 d6 h1 h2 h3).

Record DSTx (B : dimg -> list Segment -> mem -> dlay -> deflate_state -> Prop) (I : dimg) (segs : list Segment) (m : mem) (L : dlay) (s : deflate_state) : Prop := mkDST {
  st_A : dsA segs m L s; st_B : B I segs m L s; st_C : dsC segs m L s; st_D : dsD segs m L s;
  st_lt : dlt segs m L s; st_dt : ddt segs m L s; st_bt : dbt segs m L s; st_blc : dblc segs m L s; st_heap : dheap segs m L s; st_dep : ddep segs m L s;
  st_win : dwin segs m L s; st_prev : dprev segs m L s; st_head : dhead segs m L s; st_pend : dpend segs m L s;
  st_lens : dlens s;
  st_lay : dlay_okA I L
}.
Definition DST := DSTx dsB.
Definition DSTi := DSTx dsBi.

Definition zs_priv_cells (I : dimg) (L : dlay) (msg dt adler : Z) (p3 : list byte) (resv : word) : list cell :=
  [C8 (wz (msg_ptr I msg)); C8 (wz (dl_As L)); C8 (wz (di_zcalloc I)); C8 (wz (di_zcfree I)); C8 (wz 0);
   C4 (wz dt); CB 4 p3; C8 (wz adler); C8 resv].

Definition zs_call_cells (I : dimg) (L : dlay) (c : cstrm) (p1 p2 p3 : list byte) (resv : word) : list cell :=
  [C8 (wz (dl_NI L + cs_next_in c)); C4 (wz (cs_avail_in c)); CB 4 p1; C8 (wz (cs_total_in c));
   C8 (wz (dl_NO L + Z.of_nat (length (cs_out_rev c)))); C4 (wz (cs_avail_out c)); CB 4 p2; C8 (wz (cs_total_out c))]
  ++ zs_priv_cells I L (cs_msg c) (cs_data_type c) (cs_adler c) p3 resv.
Definition dzs (I : dimg) (segs : list Segment) (m : mem) (L : dlay) (c : cstrm) : Prop :=
  exists p1 p2 p3 resv, rw_cells segs m (dl_S L) (zs_call_cells I L c p1 p2 p3 resv).

Definition dzq (I : dimg) (segs : list Segment) (m : mem) (L : dlay) (z : zstrm) : Prop :=
  exists p3 resv, rw_cells segs m (dl_S L + 48) (zs_priv_cells I L (zs_msg z) (zs_data_type z) (zs_adler z) p3 resv).

Definition din (segs : list Segment) (m : mem) (L : dlay) (inp : list Z) : Prop := bytes_at segs m (dl_NI L) (zb8 inp).
Definition dout (segs : list Segment) (m : mem) (L : dlay) (rest0 : list byte) (c : cstrm) : Prop := u8arr segs m (dl_NO L) (outv rest0 c).

(* gzio (the deflate input widening): the input is below lo, or on the client's stack at or above
   [sp], the caller's stack pointer at the call (deflate reads it there, gz_write's direct path). The disjunction is
   named, so that lia does not split on it in every context that holds io_ni; unfold it where the frame matters. *)
Definition io_low (L : dlay) (nin lo sp : Z) : Prop := dl_NI L + nin <= lo \/ sp <= dl_NI L.

(* gzio: deflate reads next_in only when avail_in
   > 0, and gz_init leaves next_in = NULL (gzwrite.c:44) while gz_write's direct path can leave a stale pointer, so
   every fact about the input sits under 0 < nin.  The old field names stay, as lemmas that take 0 < nin. *)
Definition io_inp (L : dlay) (nin nout lo sp : Z) : Prop :=
  0 < dl_NI L /\ dl_NI L + nin <= 2^47 /\ io_low L nin lo sp
  /\ apart (dl_NI L) nin (dl_NO L) nout
  /\ apart (dl_NI L) nin (dl_As L) DS_SIZE /\ apart (dl_NI L) nin (dl_Aw L) DS_WIN
  /\ apart (dl_NI L) nin (dl_Ap L) (2 * DS_NPREV) /\ apart (dl_NI L) nin (dl_Ah L) (2 * DS_NHEAD)
  /\ apart (dl_NI L) nin (dl_Ab L) DS_PEND /\ apart (dl_NI L) nin (dl_S L) 112.

Record dio_sep (I : dimg) (L : dlay) (nin nout lo sp : Z) : Prop := mkDio {
  io_in : 0 <= nin /\ (0 < nin -> io_inp L nin nout lo sp);
  io_no : 0 < dl_NO L /\ 0 <= nout /\ dl_NO L + nout <= lo;
  io_img : dl_NO L + nout <= 0x10000 \/ di_top I <= dl_NO L;
  io_os : apart (dl_NO L) nout (dl_As L) DS_SIZE;  io_ow : apart (dl_NO L) nout (dl_Aw L) DS_WIN;
  io_op : apart (dl_NO L) nout (dl_Ap L) (2 * DS_NPREV);  io_oh : apart (dl_NO L) nout (dl_Ah L) (2 * DS_NHEAD);
  io_ob : apart (dl_NO L) nout (dl_Ab L) DS_PEND;  io_oS : apart (dl_NO L) nout (dl_S L) 112;
  io_zo : sh_apart (dl_S L) (dl_NO L) nout
}.

(** With input to read, the record as it was before io_in, field by field in the old order (so a walk's positional
    [destruct] of it reads as before). *)
Record dio_full (I : dimg) (L : dlay) (nin nout lo sp : Z) : Prop := mkDioF {
  fi_ni : 0 < dl_NI L /\ 0 <= nin /\ dl_NI L + nin <= 2^47 /\ io_low L nin lo sp;
  fi_no : 0 < dl_NO L /\ 0 <= nout /\ dl_NO L + nout <= lo;
  fi_img : dl_NO L + nout <= 0x10000 \/ di_top I <= dl_NO L;
  fi_io : apart (dl_NI L) nin (dl_NO L) nout;
  fi_is : apart (dl_NI L) nin (dl_As L) DS_SIZE;  fi_iw : apart (dl_NI L) nin (dl_Aw L) DS_WIN;
  fi_ip : apart (dl_NI L) nin (dl_Ap L) (2 * DS_NPREV);  fi_ih : apart (dl_NI L) nin (dl_Ah L) (2 * DS_NHEAD);
  fi_ib : apart (dl_NI L) nin (dl_Ab L) DS_PEND;  fi_iS : apart (dl_NI L) nin (dl_S L) 112;
  fi_os : apart (dl_NO L) nout (dl_As L) DS_SIZE;  fi_ow : apart (dl_NO L) nout (dl_Aw L) DS_WIN;
  fi_op : apart (dl_NO L) nout (dl_Ap L) (2 * DS_NPREV);  fi_oh : apart (dl_NO L) nout (dl_Ah L) (2 * DS_NHEAD);
  fi_ob : apart (dl_NO L) nout (dl_Ab L) DS_PEND;  fi_oS : apart (dl_NO L) nout (dl_S L) 112;
  fi_zo : sh_apart (dl_S L) (dl_NO L) nout
}.

Section DioIn.
Variables (I : dimg) (L : dlay) (nin nout lo sp : Z).

Lemma io_nin : dio_sep I L nin nout lo sp -> 0 <= nin.
Proof. intros IO. exact (proj1 (io_in _ _ _ _ _ _ IO)). Qed.
Lemma io_ni : dio_sep I L nin nout lo sp -> 0 < nin -> 0 < dl_NI L /\ 0 <= nin /\ dl_NI L + nin <= 2^47 /\ io_low L nin lo sp.
Proof. intros IO P. destruct (io_in _ _ _ _ _ _ IO) as [N H]. destruct (H P) as (A & B & C & _). tauto. Qed.
Lemma io_io : dio_sep I L nin nout lo sp -> 0 < nin -> apart (dl_NI L) nin (dl_NO L) nout.
Proof. intros IO P. destruct (io_in _ _ _ _ _ _ IO) as [_ H]. destruct (H P) as (_ & _ & _ & X & _). exact X. Qed.
Lemma io_is : dio_sep I L nin nout lo sp -> 0 < nin -> apart (dl_NI L) nin (dl_As L) DS_SIZE.
Proof. intros IO P. destruct (io_in _ _ _ _ _ _ IO) as [_ H]. destruct (H P) as (_ & _ & _ & _ & X & _). exact X. Qed.
Lemma io_iw : dio_sep I L nin nout lo sp -> 0 < nin -> apart (dl_NI L) nin (dl_Aw L) DS_WIN.
Proof. intros IO P. destruct (io_in _ _ _ _ _ _ IO) as [_ H]. destruct (H P) as (_ & _ & _ & _ & _ & X & _). exact X. Qed.
Lemma io_ip : dio_sep I L nin nout lo sp -> 0 < nin -> apart (dl_NI L) nin (dl_Ap L) (2 * DS_NPREV).
Proof. intros IO P. destruct (io_in _ _ _ _ _ _ IO) as [_ H]. destruct (H P) as (_ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
Lemma io_ih : dio_sep I L nin nout lo sp -> 0 < nin -> apart (dl_NI L) nin (dl_Ah L) (2 * DS_NHEAD).
Proof. intros IO P. destruct (io_in _ _ _ _ _ _ IO) as [_ H]. destruct (H P) as (_ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
Lemma io_ib : dio_sep I L nin nout lo sp -> 0 < nin -> apart (dl_NI L) nin (dl_Ab L) DS_PEND.
Proof. intros IO P. destruct (io_in _ _ _ _ _ _ IO) as [_ H]. destruct (H P) as (_ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
Lemma io_iS : dio_sep I L nin nout lo sp -> 0 < nin -> apart (dl_NI L) nin (dl_S L) 112.
Proof. intros IO P. destruct (io_in _ _ _ _ _ _ IO) as [_ H]. destruct (H P) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & X). exact X. Qed.

(** The input-side facts in a form that needs no [0 < nin]: an empty input has no addresses to keep apart. *)
Lemma io_ni0 : dio_sep I L nin nout lo sp ->
  nin = 0 \/ (0 < dl_NI L /\ 0 <= nin /\ dl_NI L + nin <= 2^47 /\ io_low L nin lo sp).
Proof.
  intros IO. destruct (Z.eq_dec nin 0) as [E|E]; [left; exact E|right].
  apply (io_ni IO). pose proof (io_nin IO). lia.
Qed.
Lemma io_io0 : dio_sep I L nin nout lo sp -> nin = 0 \/ apart (dl_NI L) nin (dl_NO L) nout.
Proof.
  intros IO. destruct (Z.eq_dec nin 0) as [E|E]; [left; exact E|right].
  apply (io_io IO). pose proof (io_nin IO). lia.
Qed.
Lemma io_iw0 : dio_sep I L nin nout lo sp -> nin = 0 \/ apart (dl_NI L) nin (dl_Aw L) DS_WIN.
Proof.
  intros IO. destruct (Z.eq_dec nin 0) as [E|E]; [left; exact E|right].
  apply (io_iw IO). pose proof (io_nin IO). lia.
Qed.
Lemma io_is0 : dio_sep I L nin nout lo sp -> nin = 0 \/ apart (dl_NI L) nin (dl_As L) DS_SIZE.
Proof.
  intros IO. destruct (Z.eq_dec nin 0) as [E|E]; [left; exact E|right].
  apply (io_is IO). pose proof (io_nin IO). lia.
Qed.
Lemma io_iS0 : dio_sep I L nin nout lo sp -> nin = 0 \/ apart (dl_NI L) nin (dl_S L) 112.
Proof.
  intros IO. destruct (Z.eq_dec nin 0) as [E|E]; [left; exact E|right].
  apply (io_iS IO). pose proof (io_nin IO). lia.
Qed.

Lemma dio_full_of : dio_sep I L nin nout lo sp -> 0 < nin -> dio_full I L nin nout lo sp.
Proof.
  intros IO P. pose proof (io_ni IO P) as A. destruct IO as [[N H] B C D E F G Hh J K].
  destruct (H P) as (_ & _ & _ & X1 & X2 & X3 & X4 & X5 & X6 & X7). constructor; assumption.
Qed.

End DioIn.

(* gzio: a callee runs at a lower stack pointer. *)
Lemma dio_sep_lower : forall I L nin nout lo sp sp', sp' <= sp -> dio_sep I L nin nout lo sp -> dio_sep I L nin nout lo sp'.
Proof.
  intros I L nin nout lo sp sp' Hs H. destruct H as [IN]. constructor; try assumption.
  destruct IN as [N F]. split; [exact N|]. intros P. destruct (F P) as (A & B & C & R).
  split; [exact A|]. split; [exact B|]. split; [unfold io_low in *; lia| exact R].
Qed.

Definition DREP (I : dimg) (segs : list Segment) (m : mem) (L : dlay) (s : deflate_state) : Prop := dzs I segs m L (ds_strm s) /\ DST I segs m L s.
Definition DREPq (I : dimg) (segs : list Segment) (m : mem) (L : dlay) (s : deflate_state) (z : zstrm) : Prop := dzq I segs m L z /\ DST I segs m L s.

Ltac zlit_of_nat B := match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.

Section Frame.
Variables (I : dimg) (segs : list Segment) (m m' : mem) (L : dlay) (s : deflate_state).

Lemma dsA_agree : dsA segs m L s -> agree_iv (dl_As L) (dl_As L + 212) m m' -> dsA segs m' L s.
Proof. intros (h1 & h2 & h3 & h4 & h5 & H) AG. exists h1, h2, h3, h4, h5. apply (rw_cells_agree segs m); [exact H| exact AG]. Qed.
Lemma dsA_munch : forall W, dsA segs m L s -> munch W m m' -> disjoint_from W (dl_As L) 212 -> dsA segs m' L s.
Proof.
  intros W H MU D. apply dsA_agree; [exact H|]. destruct H as (h1 & h2 & h3 & h4 & h5 & H). pose proof (rw_cells_bound segs m _ _ H) as B. zlit_of_nat B.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma dsB_agree : dsB I segs m L s -> agree_iv (dl_As L + 2904) (dl_As L + 2904 + 72) m m' -> dsB I segs m' L s.
Proof. intros (h1 & h2 & h3 & H) AG. exists h1, h2, h3. apply (rw_cells_agree segs m); [exact H| exact AG]. Qed.
Lemma dsB_munch : forall W, dsB I segs m L s -> munch W m m' -> disjoint_from W (dl_As L + 2904) 72 -> dsB I segs m' L s.
Proof.
  intros W H MU D. apply dsB_agree; [exact H|]. destruct H as (h1 & h2 & h3 & H). pose proof (rw_cells_bound segs m _ _ H) as B. zlit_of_nat B.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma dsBi_agree : dsBi I segs m L s -> agree_iv (dl_As L + 2904) (dl_As L + 2904 + 72) m m' -> dsBi I segs m' L s.
Proof. intros (d1 & d2 & d3 & d4 & d5 & d6 & h1 & h2 & h3 & H) AG. exists d1, d2, d3, d4, d5, d6, h1, h2, h3. apply (rw_cells_agree segs m); [exact H| exact AG]. Qed.
Lemma dsBi_munch : forall W, dsBi I segs m L s -> munch W m m' -> disjoint_from W (dl_As L + 2904) 72 -> dsBi I segs m' L s.
Proof.
  intros W H MU D. apply dsBi_agree; [exact H|]. destruct H as (d1 & d2 & d3 & d4 & d5 & d6 & h1 & h2 & h3 & H).
  pose proof (rw_cells_bound segs m _ _ H) as B. zlit_of_nat B.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma dsC_agree : dsC segs m L s -> agree_iv (dl_As L + 5300) (dl_As L + 5300 + 8) m m' -> dsC segs m' L s.
Proof. intros H AG. apply (rw_cells_agree segs m); [exact H| exact AG]. Qed.
Lemma dsC_munch : forall W, dsC segs m L s -> munch W m m' -> disjoint_from W (dl_As L + 5300) 8 -> dsC segs m' L s.
Proof.
  intros W H MU D. apply dsC_agree; [exact H|]. pose proof (rw_cells_bound segs m _ _ H) as B. zlit_of_nat B.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma dsD_agree : dsD segs m L s -> agree_iv (dl_As L + 5881) (dl_As L + 5881 + 87) m m' -> dsD segs m' L s.
Proof. intros (h0 & h1 & h2 & h3 & h4 & H) AG. exists h0, h1, h2, h3, h4. apply (rw_cells_agree segs m); [exact H| exact AG]. Qed.
Lemma dsD_munch : forall W, dsD segs m L s -> munch W m m' -> disjoint_from W (dl_As L + 5881) 87 -> dsD segs m' L s.
Proof.
  intros W H MU D. apply dsD_agree; [exact H|]. destruct H as (h0 & h1 & h2 & h3 & h4 & H). pose proof (rw_cells_bound segs m _ _ H) as B. zlit_of_nat B.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma dlt_agree : dlt segs m L s -> agree_iv (dl_As L + 212) (dl_As L + 212 + 2292) m m' -> dlt segs m' L s.
Proof. intros H AG. apply (u16arr_agree segs m); [exact H|]. rewrite avct_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dlt_munch : forall W, dlt segs m L s -> munch W m m' -> disjoint_from W (dl_As L + 212) 2292 -> dlt segs m' L s.
Proof.
  intros W H MU D. apply dlt_agree; [exact H|]. pose proof (u16arr_bound segs m _ _ H) as B. rewrite avct_length, Z2Nat.id in B by lia.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma ddt_agree : ddt segs m L s -> agree_iv (dl_As L + 2504) (dl_As L + 2504 + 244) m m' -> ddt segs m' L s.
Proof. intros H AG. apply (u16arr_agree segs m); [exact H|]. rewrite avct_length, Z2Nat.id by lia. exact AG. Qed.
Lemma ddt_munch : forall W, ddt segs m L s -> munch W m m' -> disjoint_from W (dl_As L + 2504) 244 -> ddt segs m' L s.
Proof.
  intros W H MU D. apply ddt_agree; [exact H|]. pose proof (u16arr_bound segs m _ _ H) as B. rewrite avct_length, Z2Nat.id in B by lia.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma dbt_agree : dbt segs m L s -> agree_iv (dl_As L + 2748) (dl_As L + 2748 + 156) m m' -> dbt segs m' L s.
Proof. intros H AG. apply (u16arr_agree segs m); [exact H|]. rewrite avct_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dbt_munch : forall W, dbt segs m L s -> munch W m m' -> disjoint_from W (dl_As L + 2748) 156 -> dbt segs m' L s.
Proof.
  intros W H MU D. apply dbt_agree; [exact H|]. pose proof (u16arr_bound segs m _ _ H) as B. rewrite avct_length, Z2Nat.id in B by lia.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma dblc_agree : dblc segs m L s -> agree_iv (dl_As L + 2976) (dl_As L + 2976 + 32) m m' -> dblc segs m' L s.
Proof. intros H AG. apply (u16arr_agree segs m); [exact H|]. rewrite av16_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dblc_munch : forall W, dblc segs m L s -> munch W m m' -> disjoint_from W (dl_As L + 2976) 32 -> dblc segs m' L s.
Proof.
  intros W H MU D. apply dblc_agree; [exact H|]. pose proof (u16arr_bound segs m _ _ H) as B. rewrite av16_length, Z2Nat.id in B by lia.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma dheap_agree : dheap segs m L s -> agree_iv (dl_As L + 3008) (dl_As L + 3008 + 2292) m m' -> dheap segs m' L s.
Proof. intros H AG. apply (u32arr_agree segs m); [exact H|]. rewrite av32_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dheap_munch : forall W, dheap segs m L s -> munch W m m' -> disjoint_from W (dl_As L + 3008) 2292 -> dheap segs m' L s.
Proof.
  intros W H MU D. apply dheap_agree; [exact H|]. pose proof (u32arr_bound segs m _ _ H) as B. rewrite av32_length, Z2Nat.id in B by lia.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma ddep_agree : ddep segs m L s -> agree_iv (dl_As L + 5308) (dl_As L + 5308 + 573) m m' -> ddep segs m' L s.
Proof. intros H AG. apply (u8arr_agree segs m); [exact H|]. rewrite av8_length, Z2Nat.id by lia. exact AG. Qed.
Lemma ddep_munch : forall W, ddep segs m L s -> munch W m m' -> disjoint_from W (dl_As L + 5308) 573 -> ddep segs m' L s.
Proof.
  intros W H MU D. apply ddep_agree; [exact H|]. pose proof (u8arr_bound segs m _ _ H) as B. rewrite av8_length, Z2Nat.id in B by lia.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma dwin_agree : dwin segs m L s -> agree_iv (dl_Aw L) (dl_Aw L + 65536) m m' -> dwin segs m' L s.
Proof. intros H AG. apply (u8arr_agree segs m); [exact H|]. rewrite av8_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dwin_munch : forall W, dwin segs m L s -> munch W m m' -> disjoint_from W (dl_Aw L) 65536 -> dwin segs m' L s.
Proof.
  intros W H MU D. apply dwin_agree; [exact H|]. pose proof (u8arr_bound segs m _ _ H) as B. rewrite av8_length, Z2Nat.id in B by lia.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma dprev_agree : dprev segs m L s -> agree_iv (dl_Ap L) (dl_Ap L + 65536) m m' -> dprev segs m' L s.
Proof. intros H AG. apply (u16arr_agree segs m); [exact H|]. rewrite av16_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dprev_munch : forall W, dprev segs m L s -> munch W m m' -> disjoint_from W (dl_Ap L) 65536 -> dprev segs m' L s.
Proof.
  intros W H MU D. apply dprev_agree; [exact H|]. pose proof (u16arr_bound segs m _ _ H) as B. rewrite av16_length, Z2Nat.id in B by lia.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma dhead_agree : dhead segs m L s -> agree_iv (dl_Ah L) (dl_Ah L + 65536) m m' -> dhead segs m' L s.
Proof. intros H AG. apply (u16arr_agree segs m); [exact H|]. rewrite av16_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dhead_munch : forall W, dhead segs m L s -> munch W m m' -> disjoint_from W (dl_Ah L) 65536 -> dhead segs m' L s.
Proof.
  intros W H MU D. apply dhead_agree; [exact H|]. pose proof (u16arr_bound segs m _ _ H) as B. rewrite av16_length, Z2Nat.id in B by lia.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma dpend_agree : dpend segs m L s -> agree_iv (dl_Ab L) (dl_Ab L + 65536) m m' -> dpend segs m' L s.
Proof. intros H AG. apply (u8arr_agree segs m); [exact H|]. rewrite av8_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dpend_munch : forall W, dpend segs m L s -> munch W m m' -> disjoint_from W (dl_Ab L) 65536 -> dpend segs m' L s.
Proof.
  intros W H MU D. apply dpend_agree; [exact H|]. pose proof (u8arr_bound segs m _ _ H) as B. rewrite av8_length, Z2Nat.id in B by lia.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma dzs_agree : forall c, dzs I segs m L c -> agree_iv (dl_S L) (dl_S L + 112) m m' -> dzs I segs m' L c.
Proof. intros c (p1 & p2 & p3 & resv & H) AG. exists p1, p2, p3, resv. apply (rw_cells_agree segs m); [exact H| exact AG]. Qed.
Lemma dzs_munch : forall W c, dzs I segs m L c -> munch W m m' -> disjoint_from W (dl_S L) 112 -> dzs I segs m' L c.
Proof.
  intros W c H MU D. apply dzs_agree; [exact H|]. destruct H as (p1 & p2 & p3 & resv & H). pose proof (rw_cells_bound segs m _ _ H) as B. zlit_of_nat B.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.
Lemma dzq_agree : forall z, dzq I segs m L z -> agree_iv (dl_S L + 48) (dl_S L + 48 + 64) m m' -> dzq I segs m' L z.
Proof. intros z (p3 & resv & H) AG. exists p3, resv. apply (rw_cells_agree segs m); [exact H| exact AG]. Qed.
Lemma dzq_munch : forall W z, dzq I segs m L z -> munch W m m' -> disjoint_from W (dl_S L + 48) 64 -> dzq I segs m' L z.
Proof.
  intros W z H MU D. apply dzq_agree; [exact H|]. destruct H as (p3 & resv & H). pose proof (rw_cells_bound segs m _ _ H) as B. zlit_of_nat B.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma din_agree : forall inp, din segs m L inp -> agree_iv (dl_NI L) (dl_NI L + Z.of_nat (length inp)) m m' -> din segs m' L inp.
Proof. intros inp H AG. unfold din in *. apply (bytes_at_agree segs m); [exact H|]. rewrite zb8_length. exact AG. Qed.
Lemma dout_agree : forall rest0 c, dout segs m L rest0 c -> (length (cs_out_rev c) <= length rest0)%nat ->
  agree_iv (dl_NO L) (dl_NO L + Z.of_nat (length rest0)) m m' -> dout segs m' L rest0 c.
Proof. intros rest0 c H Hl AG. unfold dout in *. apply (u8arr_agree segs m); [exact H|]. rewrite (outv_length rest0 c Hl). exact AG. Qed.

Definition ag_blocks : Prop := forall a, in_dblocks L a -> m' (wa a) = m (wa a).

Lemma ag_blocks_iv : forall lo hi, ag_blocks -> (forall a, lo <= a < hi -> in_dblocks L a) -> agree_iv lo hi m m'.
Proof. intros lo hi AB H a Ha. apply AB, H, Ha. Qed.

Lemma DSTx_agree : forall B,
  (B I segs m L s -> agree_iv (dl_As L + 2904) (dl_As L + 2904 + 72) m m' -> B I segs m' L s) ->
  DSTx B I segs m L s -> ag_blocks -> DSTx B I segs m' L s.
Proof.
  intros B HB [] AB.
  assert (G : forall lo hi, dl_As L <= lo -> hi <= dl_As L + 5968 -> agree_iv lo hi m m') by (intros lo hi H1 H2; apply ag_blocks_iv; [exact AB|]; intros a Ha; unfold in_dblocks; lia).
  constructor.
  - apply dsA_agree; [assumption| apply G; lia].
  - apply HB; [assumption| apply G; lia].
  - apply dsC_agree; [assumption| apply G; lia].
  - apply dsD_agree; [assumption| apply G; lia].
  - apply dlt_agree; [assumption| apply G; lia].
  - apply ddt_agree; [assumption| apply G; lia].
  - apply dbt_agree; [assumption| apply G; lia].
  - apply dblc_agree; [assumption| apply G; lia].
  - apply dheap_agree; [assumption| apply G; lia].
  - apply ddep_agree; [assumption| apply G; lia].
  - apply dwin_agree; [assumption| apply ag_blocks_iv; [exact AB|]; intros a Ha; unfold in_dblocks; lia].
  - apply dprev_agree; [assumption| apply ag_blocks_iv; [exact AB|]; intros a Ha; unfold in_dblocks; lia].
  - apply dhead_agree; [assumption| apply ag_blocks_iv; [exact AB|]; intros a Ha; unfold in_dblocks; lia].
  - apply dpend_agree; [assumption| apply ag_blocks_iv; [exact AB|]; intros a Ha; unfold in_dblocks; lia].
  - assumption.
  - assumption.
Qed.
Lemma DST_agree : DST I segs m L s -> ag_blocks -> DST I segs m' L s.
Proof. apply DSTx_agree. intros H AG. apply dsB_agree; [exact H| exact AG]. Qed.
Lemma DSTi_agree : DSTi I segs m L s -> ag_blocks -> DSTi I segs m' L s.
Proof. apply DSTx_agree. intros H AG. apply dsBi_agree; [exact H| exact AG]. Qed.

Lemma DREP_agree : DREP I segs m L s -> ag_blocks -> agree_iv (dl_S L) (dl_S L + 112) m m' -> DREP I segs m' L s.
Proof. intros [Z D] AB AS. split; [eapply dzs_agree; eauto| apply DST_agree; assumption]. Qed.

Lemma DREPq_agree : forall z, DREPq I segs m L s z -> ag_blocks -> agree_iv (dl_S L + 48) (dl_S L + 112) m m' -> DREPq I segs m' L s z.
Proof.
  intros z [Z D] AB AS. split; [eapply dzq_agree; [exact Z|]| apply DST_agree; assumption].
  eapply agree_iv_sub; [exact AS| lia| lia].
Qed.
End Frame.

Lemma in_dchunks : forall L a, in_dblocks L a -> exists p n, In (p, n) (dchunks L) /\ p <= a < p + n.
Proof.
  intros L a H. unfold in_dblocks in H. unfold dchunks.
  destruct H as [H|[H|[H|[H|H]]]].
  - exists (dl_As L), 5968. split; [do 4 right; left; reflexivity| exact H].
  - exists (dl_Aw L), 65536. split; [do 3 right; left; reflexivity| exact H].
  - exists (dl_Ap L), 65536. split; [do 2 right; left; reflexivity| exact H].
  - exists (dl_Ah L), 65536. split; [right; left; reflexivity| exact H].
  - exists (dl_Ab L), 65536. split; [left; reflexivity| exact H].
Qed.

Lemma ag_blocks_munch : forall I W (m m' : mem) L, dlay_okA I L -> munch W m m' ->
  disjoint_from W (dl_As L) DS_SIZE -> disjoint_from W (dl_Aw L) DS_WIN -> disjoint_from W (dl_Ap L) (2 * DS_NPREV) ->
  disjoint_from W (dl_Ah L) (2 * DS_NHEAD) -> disjoint_from W (dl_Ab L) DS_PEND -> ag_blocks m m' L.
Proof.
  intros I W m m' L HL MU D0 D1 D2 D3 D4.
  destruct (la_s I L HL) as (s1 & _ & s2 & _). destruct (la_w I L HL) as (w1 & _ & w2 & _). destruct (la_p I L HL) as (p1 & _ & p2 & _).
  destruct (la_h I L HL) as (h1 & _ & h2 & _). destruct (la_b I L HL) as (b1 & _ & b2 & _). clear HL.
  intros a Ha. unfold in_dblocks in Ha. apply MU. rewrite wa_unsigned by lia.
  destruct Ha as [Ha|[Ha|[Ha|[Ha|Ha]]]].
  - eapply disjoint_outside; [exact D0| lia].
  - eapply disjoint_outside; [exact D1| lia].
  - eapply disjoint_outside; [exact D2| lia].
  - eapply disjoint_outside; [exact D3| lia].
  - eapply disjoint_outside; [exact D4| lia].
Qed.

Lemma ag_blocks_of_pw : forall I (P : Z -> Prop) (m m' : mem) L, dlay_okA I L ->
  (forall a : word, P (bv_unsigned a) -> m' a = m a) -> (forall x, in_dblocks L x -> P x) -> ag_blocks m m' L.
Proof.
  intros I P m m' L HL H HP a Ha.
  destruct (la_s I L HL) as (s1 & _ & s2 & _). destruct (la_w I L HL) as (w1 & _ & w2 & _). destruct (la_p I L HL) as (p1 & _ & p2 & _).
  destruct (la_h I L HL) as (h1 & _ & h2 & _). destruct (la_b I L HL) as (b1 & _ & b2 & _).
  apply H. unfold wa. rewrite unsigned_lit by (unfold in_dblocks in Ha; lia). apply HP. exact Ha.
Qed.

Lemma DST_set_strm : forall B I segs (m : mem) L s c, (B I segs m L s -> B I segs m L (set_strm s c)) -> DSTx B I segs m L s -> DSTx B I segs m L (set_strm s c).
Proof.
  intros B I segs m L s c HB [HA HB0 HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay].
  constructor; [exact HA| exact (HB HB0)| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap| exact Hdep
               | exact Hwin| exact Hprev| exact Hhead| exact Hpend| | exact Hlay].
  destruct Hlens as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13].
  constructor; [exact L1| exact L2| exact L3| exact L4| exact L5| exact L6| exact L7| exact L8| exact L9| exact L10| exact L11| exact L12| exact L13].
Qed.

Lemma dlayA_ranges : forall I L, dlay_okA I L ->
  (0 < dl_As L /\ dl_As L mod 16 = 0 /\ dl_As L + 5968 <= 2^47) /\ (0 < dl_Aw L /\ dl_Aw L mod 16 = 0 /\ dl_Aw L + 65536 <= 2^47)
  /\ (0 < dl_Ap L /\ dl_Ap L mod 16 = 0 /\ dl_Ap L + 65536 <= 2^47) /\ (0 < dl_Ah L /\ dl_Ah L mod 16 = 0 /\ dl_Ah L + 65536 <= 2^47)
  /\ (0 < dl_Ab L /\ dl_Ab L mod 16 = 0 /\ dl_Ab L + 65536 <= 2^47) /\ (0 < dl_S L /\ dl_S L mod 8 = 0 /\ dl_S L + 112 <= 2^47 /\ di_top I <= dl_S L).
Proof.
  intros I L H. destruct (la_s I L H) as (a1 & a2 & a3 & _). destruct (la_w I L H) as (b1 & b2 & b3 & _). destruct (la_p I L H) as (c1 & c2 & c3 & _).
  destruct (la_h I L H) as (d1 & d2 & d3 & _). destruct (la_b I L H) as (e1 & e2 & e3 & _). pose proof (la_S I L H) as f.
  repeat split; lia.
Qed.

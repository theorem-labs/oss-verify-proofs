(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: general-setting editions of the state forms of P/Z_drep.v, P/Z_dkit.v and P/Z_tr_emit.v of ZDeflateWalk, with new lemmas. *)
(* Modified by Theorem Labs, 2026-11: program addresses written as a symbol or section of Symbols.v plus an offset (symaddr), the same numbers on the current plain pin. *)
(** ONE general deflate-state form over the whole round-trip setting range, over the ZDeflate library and the
    ZDeflateWalk walks, image Plain (zlib 1.4 plain with #1390).

    P/Z_drep.v fixes the four big blocks of the state (window 65536 bytes, prev 32768 and head 32768
    entries, pending 65536 bytes) inside DREP / DST, and P/Z_tr_emit.v fixes the pending block of EM: that is
    window bits 15 and memory level 8 only.  Here the settings are PARAMETERS ([dset]: window bits, memory level,
    level, strategy, wrap) and every derived size is the formula deflateInit2_ on the image computes; every
    formula is also checked below against the image's own arithmetic, section 1.2.
    1. Settings, derived sizes, ranges and the image arithmetic; the effective settings of a deflateInit2_ call.
    2. DSTg / DSTgi / DREPg / DREPgq / EMg: the fixed forms with the four sizes taken from the settings.
    3. The frame lemmas (agree / munch) of the size-carrying groups and of the whole forms.
    4. DSFg: the scalar fields deflateInit2_ / lm_init set from the settings and no later call of the image changes.
    5. THE BRIDGE: the fixed DREP / DREPq / DST / DSTi / EM / dlay_ok / dlay_below / dio_sep / ag_blocks / dfoot /
       Wem are the general forms at window bits 15 and memory level 8 (an iff or an equation, no other premise). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflateWalk.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflateWalk.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_tr_kit Z_tr_rod Z_tr_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ZIface DeflateState Trees SendModel BitsModel BitsModel2 FillWinModel TrSmallModel DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** * 1. Settings and derived sizes *)

(** the EFFECTIVE settings of a deflate state: window bits after deflateInit2_'s wrap strip and its 8 -> 9 rule,
    memory level, level after its -1 -> 6 rule, strategy, wrap (0 raw, 1 zlib, 2 gzip) *)
Record dset : Type := mkDSet { dz_wbits : Z; dz_mlev : Z; dz_level : Z; dz_strat : Z; dz_wrap : Z }.

Definition dset_ok (P : dset) : Prop :=
  9 <= dz_wbits P <= 15 /\ 1 <= dz_mlev P <= 9 /\ 0 <= dz_level P <= 9 /\ 0 <= dz_strat P <= 4 /\ 0 <= dz_wrap P <= 2.

(** the fields deflateInit2_ and lm_init (inlined in deflateReset) compute *)
Definition g_wsize (P : dset) : Z := 2 ^ dz_wbits P.               (* w_size = 1 << w_bits      (deflateInit2_+424) *)
Definition g_wmask (P : dset) : Z := g_wsize P - 1.               (* w_mask                    (deflateInit2_+440) *)
Definition g_wsz (P : dset) : Z := 2 * g_wsize P.                 (* window_size (lm_init)     (deflateReset+84) *)
Definition g_hbits (P : dset) : Z := dz_mlev P + 7.               (* hash_bits                 (deflateInit2_+408) *)
Definition g_hsize (P : dset) : Z := 2 ^ g_hbits P.               (* hash_size = 128 << mlev   (deflateInit2_+428) *)
Definition g_hmask (P : dset) : Z := g_hsize P - 1.               (* hash_mask                 (deflateInit2_+464) *)
Definition g_hshift (P : dset) : Z := (g_hbits P + 2) / 3.        (* hash_shift                (deflateInit2_+436) *)
Definition g_litb (P : dset) : Z := 2 ^ (dz_mlev P + 6).          (* lit_bufsize = 64 << mlev  (deflateInit2_+584) *)
Definition g_pbs (P : dset) : Z := g_litb P * 4.                  (* pending_buf_size          (deflateInit2_+612) *)
Definition g_symend (P : dset) : Z := (g_litb P - 1) * 3.         (* sym_end                   (deflateInit2_+672) *)
Definition g_maxdist (P : dset) : Z := g_wsize P - 262.           (* MAX_DIST = w_size - MIN_LOOKAHEAD *)

(** the lengths of the four big blocks: window bytes (zalloc w_size x 2), prev entries (w_size x 2 bytes), head
    entries (hash_size x 2 bytes), pending bytes (zalloc lit_bufsize x LIT_BUFS 4) *)
Definition gWIN (P : dset) : Z := g_wsz P.
Definition gNPREV (P : dset) : Z := g_wsize P.
Definition gNHEAD (P : dset) : Z := g_hsize P.
Definition gPEND (P : dset) : Z := g_pbs P.

Lemma gWIN_nonneg : forall P, 0 <= gWIN P.
Proof. intros P. unfold gWIN, g_wsz, g_wsize. pose proof (Z.pow_nonneg 2 (dz_wbits P) ltac:(lia)). lia. Qed.
Lemma gNPREV_nonneg : forall P, 0 <= gNPREV P.
Proof. intros P. unfold gNPREV, g_wsize. apply Z.pow_nonneg. lia. Qed.
Lemma gNHEAD_nonneg : forall P, 0 <= gNHEAD P.
Proof. intros P. unfold gNHEAD, g_hsize. apply Z.pow_nonneg. lia. Qed.
Lemma gPEND_nonneg : forall P, 0 <= gPEND P.
Proof. intros P. unfold gPEND, g_pbs, g_litb. pose proof (Z.pow_nonneg 2 (dz_mlev P + 6) ltac:(lia)). lia. Qed.

(** ** 1.1 Ranges over the whole setting range *)
Lemma dg_wb_cases : forall w, 9 <= w <= 15 -> w = 9 \/ w = 10 \/ w = 11 \/ w = 12 \/ w = 13 \/ w = 14 \/ w = 15.
Proof. intros w H. lia. Qed.
Lemma dg_ml_cases : forall l, 1 <= l <= 9 ->
  l = 1 \/ l = 2 \/ l = 3 \/ l = 4 \/ l = 5 \/ l = 6 \/ l = 7 \/ l = 8 \/ l = 9.
Proof. intros l H. lia. Qed.

Lemma g_wsize_range : forall P, 9 <= dz_wbits P <= 15 -> 512 <= g_wsize P <= 32768.
Proof.
  intros P H. unfold g_wsize.
  destruct (dg_wb_cases _ H) as [E|[E|[E|[E|[E|[E|E]]]]]]; rewrite E; lia.
Qed.

Lemma g_hsize_range : forall P, 1 <= dz_mlev P <= 9 -> 256 <= g_hsize P <= 65536.
Proof.
  intros P H. unfold g_hsize, g_hbits.
  assert (A : 2 ^ 8 <= 2 ^ (dz_mlev P + 7)) by (apply Z.pow_le_mono_r; lia).
  assert (B : 2 ^ (dz_mlev P + 7) <= 2 ^ 16) by (apply Z.pow_le_mono_r; lia).
  lia.
Qed.

Lemma g_litb_range : forall P, 1 <= dz_mlev P <= 9 -> 128 <= g_litb P <= 32768.
Proof.
  intros P H. unfold g_litb.
  assert (A : 2 ^ 7 <= 2 ^ (dz_mlev P + 6)) by (apply Z.pow_le_mono_r; lia).
  assert (B : 2 ^ (dz_mlev P + 6) <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  lia.
Qed.

Lemma g_hshift_range : forall P, 1 <= dz_mlev P <= 9 -> 3 <= g_hshift P <= 6.
Proof.
  intros P H. unfold g_hshift, g_hbits.
  destruct (dg_ml_cases _ H) as [E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]; rewrite E; lia.
Qed.

Lemma gsz_ranges : forall P, dset_ok P ->
  1024 <= gWIN P <= 65536 /\ 512 <= gNPREV P <= 32768 /\ 256 <= gNHEAD P <= 65536 /\ 512 <= gPEND P <= 131072.
Proof.
  intros P (Hw & Hm & _). pose proof (g_wsize_range P Hw). pose proof (g_hsize_range P Hm). pose proof (g_litb_range P Hm).
  unfold gWIN, gNPREV, gNHEAD, gPEND, g_wsz, g_pbs. lia.
Qed.

(** the links between the sizes (the walks compare loaded fields with these) *)
Lemma gsz_links : forall P, dset_ok P ->
  gWIN P = 2 * gNPREV P /\ gNPREV P = g_wsize P /\ gNHEAD P = g_hsize P /\ gPEND P = 4 * g_litb P
  /\ g_hsize P = 2 * g_litb P /\ g_wsz P = gWIN P.
Proof.
  intros P (Hw & Hm & _). unfold gWIN, gNPREV, gNHEAD, gPEND, g_wsz, g_pbs, g_hsize, g_hbits, g_litb.
  replace (dz_mlev P + 7) with (Z.succ (dz_mlev P + 6)) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.

(** power-of-two masks: x & w_mask = x mod w_size, x & hash_mask = x mod hash_size *)
Lemma g_wmask_land : forall P x, 0 <= dz_wbits P -> Z.land x (g_wmask P) = x mod g_wsize P.
Proof.
  intros P x H. unfold g_wmask, g_wsize. rewrite <- Z.land_ones by exact H. f_equal. rewrite Z.ones_equiv. lia.
Qed.
Lemma g_hmask_land : forall P x, 0 <= dz_mlev P -> Z.land x (g_hmask P) = x mod g_hsize P.
Proof.
  intros P x H. unfold g_hmask, g_hsize, g_hbits. rewrite <- Z.land_ones by lia. f_equal. rewrite Z.ones_equiv. lia.
Qed.

(** ** 1.2 The image's own arithmetic (deflateInit2_ on Src) equals the formulas, over the whole range *)
Lemma g_wsize_img : forall P, 0 <= dz_wbits P -> g_wsize P = Z.shiftl 1 (dz_wbits P).
Proof. intros P H. unfold g_wsize. rewrite Z.shiftl_mul_pow2 by exact H. lia. Qed.

Lemma g_hsize_img : forall P, 0 <= dz_mlev P -> g_hsize P = Z.shiftl 128 (dz_mlev P).
Proof.
  intros P H. unfold g_hsize, g_hbits. rewrite Z.shiftl_mul_pow2 by exact H. rewrite Z.pow_add_r by lia. lia.
Qed.

Lemma g_litb_img : forall P, 0 <= dz_mlev P -> g_litb P = Z.shiftl 64 (dz_mlev P).
Proof.
  intros P H. unfold g_litb. rewrite Z.shiftl_mul_pow2 by exact H. rewrite Z.pow_add_r by lia. lia.
Qed.

Lemma g_hshift_img : forall P, 1 <= dz_mlev P <= 9 ->
  g_hshift P = Z.shiftr (Z.land (dz_mlev P + 9) 255 * 171) 9.
Proof.
  intros P H. unfold g_hshift, g_hbits.
  destruct (dg_ml_cases _ H) as [E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]; rewrite E; reflexivity.
Qed.

Lemma g_pbs_img : forall P, g_pbs P = Z.shiftl (g_litb P) 2.
Proof. intros P. unfold g_pbs. rewrite Z.shiftl_mul_pow2 by lia. reflexivity. Qed.

Lemma g_symend_img : forall P, g_symend P = 2 * g_litb P + g_litb P - 3.
Proof. intros P. unfold g_symend. lia. Qed.

(** ** 1.3 The effective settings of a deflateInit2_ call (as the image computes them, deflateInit2_+104 to +376) *)
Definition init_level (level : Z) : Z := if level =? -1 then 6 else level.
Definition init_wrap (wbits : Z) : Z := if wbits <? 0 then 0 else if 15 <? wbits then 2 else 1.
Definition strip_w (wbits : Z) : Z := if wbits <? 0 then - wbits else if 15 <? wbits then wbits - 16 else wbits.
Definition init_w (wbits : Z) : Z := if strip_w wbits =? 8 then 9 else strip_w wbits.
Definition dset_of_init (level wbits memLevel strategy : Z) : dset :=
  mkDSet (init_w wbits) memLevel (init_level level) strategy (init_wrap wbits).

(** the image's accept test (method 8, level -1..9, memLevel 1..9, strategy 0..4; zlib 8..15, raw -15..-9, gzip
    25..31): every accepted call has settings inside [dset_ok] *)
Lemma dset_of_init_ok : forall level wbits memLevel strategy,
  -1 <= level <= 9 -> 0 <= strategy <= 4 -> 1 <= memLevel <= 9 ->
  (8 <= wbits <= 15 \/ -15 <= wbits <= -9 \/ 25 <= wbits <= 31) ->
  dset_ok (dset_of_init level wbits memLevel strategy).
Proof.
  intros level wbits ml st Hl Hs Hm Hw.
  unfold dset_ok, dset_of_init, init_w, strip_w, init_wrap, init_level; cbn [dz_wbits dz_mlev dz_level dz_strat dz_wrap].
  destruct (Z.eqb_spec level (-1)); destruct (Z.ltb_spec wbits 0); destruct (Z.ltb_spec 15 wbits); cbv beta iota;
  repeat match goal with |- context [if ?a =? 8 then _ else _] => destruct (Z.eqb_spec a 8) end;
  cbv beta iota; lia.
Qed.

(** deflateInit_ (level, MAX_WBITS 15, DEF_MEM_LEVEL 8, Z_DEFAULT_STRATEGY 0) is the bridge case *)
Lemma dset_of_init_default : forall level, dz_wbits (dset_of_init level 15 8 0) = 15 /\ dz_mlev (dset_of_init level 15 8 0) = 8.
Proof. intros level. split; reflexivity. Qed.

(** * 2. The general forms *)

Definition dfootg (P : dset) (L : dlay) : list ivl :=
  [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + gWIN P); (dl_Ap L, dl_Ap L + 2 * gNPREV P);
   (dl_Ah L, dl_Ah L + 2 * gNHEAD P); (dl_Ab L, dl_Ab L + gPEND P)].

Record dlay_okg (P : dset) (L : dlay) : Prop := mkDLokg {
  dgl_s : blk_ok (dl_As L) DS_SIZE;
  dgl_w : blk_ok (dl_Aw L) (gWIN P);
  dgl_p : blk_ok (dl_Ap L) (2 * gNPREV P);
  dgl_h : blk_ok (dl_Ah L) (2 * gNHEAD P);
  dgl_b : blk_ok (dl_Ab L) (gPEND P);
  dgl_S : 0 < dl_S L /\ dl_S L mod 8 = 0 /\ dl_S L + 112 < 2^63;
  dgl_sw : apart (dl_As L) DS_SIZE (dl_Aw L) (gWIN P);
  dgl_sp : apart (dl_As L) DS_SIZE (dl_Ap L) (2 * gNPREV P);
  dgl_sh : apart (dl_As L) DS_SIZE (dl_Ah L) (2 * gNHEAD P);
  dgl_sb : apart (dl_As L) DS_SIZE (dl_Ab L) (gPEND P);
  dgl_wp : apart (dl_Aw L) (gWIN P) (dl_Ap L) (2 * gNPREV P);
  dgl_wh : apart (dl_Aw L) (gWIN P) (dl_Ah L) (2 * gNHEAD P);
  dgl_wb : apart (dl_Aw L) (gWIN P) (dl_Ab L) (gPEND P);
  dgl_ph : apart (dl_Ap L) (2 * gNPREV P) (dl_Ah L) (2 * gNHEAD P);
  dgl_pb : apart (dl_Ap L) (2 * gNPREV P) (dl_Ab L) (gPEND P);
  dgl_hb : apart (dl_Ah L) (2 * gNHEAD P) (dl_Ab L) (gPEND P);
  dgl_Ss : apart (dl_S L) 112 (dl_As L) DS_SIZE;
  dgl_Sw : apart (dl_S L) 112 (dl_Aw L) (gWIN P);
  dgl_Sp : apart (dl_S L) 112 (dl_Ap L) (2 * gNPREV P);
  dgl_Sh : apart (dl_S L) 112 (dl_Ah L) (2 * gNHEAD P);
  dgl_Sb : apart (dl_S L) 112 (dl_Ab L) (gPEND P)
}.

Definition dlay_belowg (P : dset) (L : dlay) (lo hi : Z) : Prop :=
  (symaddr ((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss + 4095) / 4096 * 4096)%Z) <= lo /\ dl_As L + DS_SIZE <= lo /\ dl_Aw L + gWIN P <= lo /\ dl_Ap L + 2 * gNPREV P <= lo
  /\ dl_Ah L + 2 * gNHEAD P <= lo /\ dl_Ab L + gPEND P <= lo /\ hi <= dl_S L.

Section Groupsg.
Variable P : dset.
Variable m : mem.
Variable L : dlay.
Variable s : deflate_state.
Definition dwing : Prop := u8arr psegs m (dl_Aw L) (av8 (ds_window s) (gWIN P)).
Definition dprevg : Prop := u16arr psegs m (dl_Ap L) (av16 (ds_prev s) (gNPREV P)).
Definition dheadg : Prop := u16arr psegs m (dl_Ah L) (av16 (ds_head s) (gNHEAD P)).
Definition dpendg : Prop := u8arr psegs m (dl_Ab L) (av8 (ds_pending_buf s) (gPEND P)).
End Groupsg.

Record dlensg (P : dset) (s : deflate_state) : Prop := mkDLensg {
  dgn_ltf : arr_len (ds_dyn_ltree_fc s) = 573; dgn_ltd : arr_len (ds_dyn_ltree_dl s) = 573;
  dgn_dtf : arr_len (ds_dyn_dtree_fc s) = 61;  dgn_dtd : arr_len (ds_dyn_dtree_dl s) = 61;
  dgn_btf : arr_len (ds_bl_tree_fc s) = 39;    dgn_btd : arr_len (ds_bl_tree_dl s) = 39;
  dgn_blc : arr_len (ds_bl_count s) = 16;      dgn_heap : arr_len (ds_heap s) = 573;
  dgn_dep : arr_len (ds_depth s) = 573;
  dgn_win : arr_len (ds_window s) = gWIN P;    dgn_prev : arr_len (ds_prev s) = gNPREV P;
  dgn_head : arr_len (ds_head s) = gNHEAD P;   dgn_pend : arr_len (ds_pending_buf s) = gPEND P
}.

(** the same sixteen fields as the library's DSTx (so open_DST and close_lens of P/Z_dkit.v open and close it too) *)
Record DSTgx (B : mem -> dlay -> deflate_state -> Prop) (P : dset) (m : mem) (L : dlay) (s : deflate_state) : Prop := mkDSTg {
  dgs_A : dsA m L s; dgs_B : B m L s; dgs_C : dsC m L s; dgs_D : dsD m L s;
  dgs_lt : dlt m L s; dgs_dt : ddt m L s; dgs_bt : dbt m L s; dgs_blc : dblc m L s; dgs_heap : dheap m L s; dgs_dep : ddep m L s;
  dgs_win : dwing P m L s; dgs_prev : dprevg P m L s; dgs_head : dheadg P m L s; dgs_pend : dpendg P m L s;
  dgs_lens : dlensg P s;
  dgs_lay : dlay_okg P L
}.
Definition DSTg (P : dset) := DSTgx dsB P.
Definition DSTgi (P : dset) := DSTgx dsBi P.

Record dio_sepg (P : dset) (L : dlay) (nin nout lo : Z) : Prop := mkDiog {
  dgi_ni : 0 < dl_NI L /\ 0 <= nin /\ dl_NI L + nin <= lo;
  dgi_no : 0 < dl_NO L /\ 0 <= nout /\ dl_NO L + nout <= lo;
  dgi_img : dl_NO L + nout <= (symaddr (Symbols.Plain.Sec.s_note_gnu_build_id / 4096 * 4096)%Z) \/ (symaddr ((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss + 4095) / 4096 * 4096)%Z) <= dl_NO L;
  dgi_io : apart (dl_NI L) nin (dl_NO L) nout;
  dgi_is : apart (dl_NI L) nin (dl_As L) DS_SIZE;  dgi_iw : apart (dl_NI L) nin (dl_Aw L) (gWIN P);
  dgi_ip : apart (dl_NI L) nin (dl_Ap L) (2 * gNPREV P);  dgi_ih : apart (dl_NI L) nin (dl_Ah L) (2 * gNHEAD P);
  dgi_ib : apart (dl_NI L) nin (dl_Ab L) (gPEND P);
  dgi_os : apart (dl_NO L) nout (dl_As L) DS_SIZE;  dgi_ow : apart (dl_NO L) nout (dl_Aw L) (gWIN P);
  dgi_op : apart (dl_NO L) nout (dl_Ap L) (2 * gNPREV P);  dgi_oh : apart (dl_NO L) nout (dl_Ah L) (2 * gNHEAD P);
  dgi_ob : apart (dl_NO L) nout (dl_Ab L) (gPEND P)
}.

Definition DREPg (P : dset) (m : mem) (L : dlay) (s : deflate_state) : Prop := dzs m L (ds_strm s) /\ DSTg P m L s.
Definition DREPgq (P : dset) (m : mem) (L : dlay) (s : deflate_state) (z : zstrm) : Prop := dzq m L z /\ DSTg P m L s.

(** EM (P/Z_tr_emit.v) with the pending block of the settings *)
Definition EMg (P : dset) (m : mem) (L : dlay) (s : deflate_state) (PB : arr) (PD : Z) (wbb wbv : word) : Prop :=
  (exists h1 h2 h3 h4 h5, rw_cells psegs m (dl_As L) (eA_cells L s PD h1 h2 h3 h4 h5))
  /\ (exists h0 h1 h2 h3 h4, rw_cells psegs m (dl_As L + 5881) (eD_cells L s wbb wbv h0 h1 h2 h3 h4))
  /\ u8arr psegs m (dl_Ab L) (av8 PB (gPEND P)) /\ arr_len PB = gPEND P.

Notation Wemg P L := [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + gPEND P)] (only parsing).

Lemma EMg_of_groups : forall P m L s, dsA m L s -> dsD m L s -> dpendg P m L s -> arr_len (ds_pending_buf s) = gPEND P ->
  EMg P m L s (ds_pending_buf s) (ds_pending s) (wz (ds_bi_buf s)) (wz (ds_bi_valid s)).
Proof.
  intros P m L s (h1 & h2 & h3 & h4 & h5 & HA) (h0 & g1 & g2 & g3 & g4 & HD) HP LN. unfold EMg.
  split; [exists h1, h2, h3, h4, h5; exact HA|]. split; [exists h0, g1, g2, g3, g4; exact HD|]. split; [exact HP| exact LN].
Qed.

Lemma EMg_to_groups : forall P m L s PB PD (wbb wbv : word) BB BV,
  EMg P m L s PB PD wbb wbv -> le2 wbb = le2 (wz BB) -> le4 wbv = le4 (wz BV) ->
  dsA m L (upd4 s PB PD BB BV) /\ dsD m L (upd4 s PB PD BB BV) /\ dpendg P m L (upd4 s PB PD BB BV).
Proof.
  intros P m L s PB PD wbb wbv BB BV ((h1 & h2 & h3 & h4 & h5 & HA) & (h0 & g1 & g2 & g3 & g4 & HD) & HP & LN) E2 E4.
  split; [|split].
  - exists h1, h2, h3, h4, h5. exact HA.
  - exists h0, g1, g2, g3, g4. unfold dsD_cells, upd4. dsred. eapply rw_cells_sim; [exact HD|].
    unfold eD_cells. cbn [cells_sim cell_sim]. repeat split; try reflexivity; assumption.
  - exact HP.
Qed.

(** * 3. Frame lemmas *)

Lemma dlay_rangesg : forall P L, dlay_okg P L ->
  (0 < dl_As L /\ dl_As L + 5968 < 2^62) /\ (0 < dl_Aw L /\ dl_Aw L + gWIN P < 2^62)
  /\ (0 < dl_Ap L /\ dl_Ap L + 2 * gNPREV P < 2^62) /\ (0 < dl_Ah L /\ dl_Ah L + 2 * gNHEAD P < 2^62)
  /\ (0 < dl_Ab L /\ dl_Ab L + gPEND P < 2^62) /\ (0 < dl_S L /\ dl_S L + 112 < 2^63).
Proof.
  intros P L H. destruct (dgl_s P L H) as (a1 & _ & a2 & _). destruct (dgl_w P L H) as (b1 & _ & b2 & _).
  destruct (dgl_p P L H) as (c1 & _ & c2 & _). destruct (dgl_h P L H) as (d1 & _ & d2 & _).
  destruct (dgl_b P L H) as (e1 & _ & e2 & _). destruct (dgl_S P L H) as (f1 & _ & f2).
  lia.
Qed.

Ltac lay_openg LAY :=
  let R := fresh "LAYR" in
  pose proof (dlay_rangesg _ _ LAY) as R;
  let a := fresh "Rs" in let b := fresh "Rw" in let c := fresh "Rp" in let d := fresh "Rh" in let e := fresh "Rb" in let f := fresh "RS" in
  destruct R as (a & b & c & d & e & f).

Ltac gsz_open OK :=
  let R := fresh "GSZ" in pose proof (gsz_ranges _ OK) as R;
  let a := fresh "Zwin" in let b := fresh "Zprev" in let c := fresh "Zhead" in let d := fresh "Zpend" in
  destruct R as (a & b & c & d).

Section Frameg.
Variables (P : dset) (m m' : mem) (L : dlay) (s : deflate_state).

Lemma dwing_agree : dwing P m L s -> agree_on (dl_Aw L) (dl_Aw L + gWIN P) m m' -> dwing P m' L s.
Proof. intros H AG. apply (u8arr_agree m); [exact H|]. rewrite av8_length, Z2Nat.id by apply gWIN_nonneg. exact AG. Qed.
Lemma dwing_munch : forall W, dwing P m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (dl_Aw L) (gWIN P) -> dwing P m' L s.
Proof.
  intros W H MU WM D. apply dwing_agree; [exact H|]. pose proof (u8arr_bound psegs m _ _ H) as B.
  rewrite av8_length, Z2Nat.id in B by apply gWIN_nonneg.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dprevg_agree : dprevg P m L s -> agree_on (dl_Ap L) (dl_Ap L + 2 * gNPREV P) m m' -> dprevg P m' L s.
Proof. intros H AG. apply (u16arr_agree m); [exact H|]. rewrite av16_length, Z2Nat.id by apply gNPREV_nonneg. exact AG. Qed.
Lemma dprevg_munch : forall W, dprevg P m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (dl_Ap L) (2 * gNPREV P) -> dprevg P m' L s.
Proof.
  intros W H MU WM D. apply dprevg_agree; [exact H|]. pose proof (u16arr_bound m _ _ H) as B.
  rewrite av16_length, Z2Nat.id in B by apply gNPREV_nonneg.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dheadg_agree : dheadg P m L s -> agree_on (dl_Ah L) (dl_Ah L + 2 * gNHEAD P) m m' -> dheadg P m' L s.
Proof. intros H AG. apply (u16arr_agree m); [exact H|]. rewrite av16_length, Z2Nat.id by apply gNHEAD_nonneg. exact AG. Qed.
Lemma dheadg_munch : forall W, dheadg P m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (dl_Ah L) (2 * gNHEAD P) -> dheadg P m' L s.
Proof.
  intros W H MU WM D. apply dheadg_agree; [exact H|]. pose proof (u16arr_bound m _ _ H) as B.
  rewrite av16_length, Z2Nat.id in B by apply gNHEAD_nonneg.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dpendg_agree : dpendg P m L s -> agree_on (dl_Ab L) (dl_Ab L + gPEND P) m m' -> dpendg P m' L s.
Proof. intros H AG. apply (u8arr_agree m); [exact H|]. rewrite av8_length, Z2Nat.id by apply gPEND_nonneg. exact AG. Qed.
Lemma dpendg_munch : forall W, dpendg P m L s -> munch W m m' -> wmono psegs m m' -> disjoint_from W (dl_Ab L) (gPEND P) -> dpendg P m' L s.
Proof.
  intros W H MU WM D. apply dpendg_agree; [exact H|]. pose proof (u8arr_bound psegs m _ _ H) as B.
  rewrite av8_length, Z2Nat.id in B by apply gPEND_nonneg.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Definition ag_blocksg : Prop :=
  agree_on (dl_As L) (dl_As L + DS_SIZE) m m' /\ agree_on (dl_Aw L) (dl_Aw L + gWIN P) m m'
  /\ agree_on (dl_Ap L) (dl_Ap L + 2 * gNPREV P) m m' /\ agree_on (dl_Ah L) (dl_Ah L + 2 * gNHEAD P) m m'
  /\ agree_on (dl_Ab L) (dl_Ab L + gPEND P) m m'.

Lemma DSTgx_agree : forall B, (forall lo hi, B m L s -> dl_As L <= lo -> hi <= dl_As L + DS_SIZE ->
                                 (agree_on (dl_As L) (dl_As L + DS_SIZE) m m' -> B m' L s)) ->
  DSTgx B P m L s -> ag_blocksg -> DSTgx B P m' L s.
Proof.
  intros B HB [] (A0 & A1 & A2 & A3 & A4).
  assert (G : forall lo hi, dl_As L <= lo -> hi <= dl_As L + 5968 -> agree_on lo hi m m')
    by (intros lo hi H1 H2; eapply agree_on_sub; [exact A0| lia| lia]).
  constructor.
  - apply (dsA_agree m m' L s); [assumption| apply G; lia].
  - apply (HB (dl_As L) (dl_As L + 5968)); [assumption| lia| lia| exact A0].
  - apply (dsC_agree m m' L s); [assumption| apply G; lia].
  - apply (dsD_agree m m' L s); [assumption| apply G; lia].
  - apply (dlt_agree m m' L s); [assumption| apply G; lia].
  - apply (ddt_agree m m' L s); [assumption| apply G; lia].
  - apply (dbt_agree m m' L s); [assumption| apply G; lia].
  - apply (dblc_agree m m' L s); [assumption| apply G; lia].
  - apply (dheap_agree m m' L s); [assumption| apply G; lia].
  - apply (ddep_agree m m' L s); [assumption| apply G; lia].
  - apply dwing_agree; assumption.
  - apply dprevg_agree; assumption.
  - apply dheadg_agree; assumption.
  - apply dpendg_agree; assumption.
  - assumption.
  - assumption.
Qed.

Lemma DSTg_agree : DSTg P m L s -> ag_blocksg -> DSTg P m' L s.
Proof.
  apply DSTgx_agree. intros lo hi H _ _ AG. apply (dsB_agree m m' L s); [exact H|]. eapply agree_on_sub; [exact AG| lia| lia].
Qed.
Lemma DSTgi_agree : DSTgi P m L s -> ag_blocksg -> DSTgi P m' L s.
Proof.
  apply DSTgx_agree. intros lo hi H _ _ AG. apply (dsBi_agree m m' L s); [exact H|]. eapply agree_on_sub; [exact AG| lia| lia].
Qed.

Lemma DREPg_agree : DREPg P m L s -> ag_blocksg -> agree_on (dl_S L) (dl_S L + 112) m m' -> DREPg P m' L s.
Proof. intros [Z D] AB AS. split; [eapply (dzs_agree m m' L); eauto| apply DSTg_agree; assumption]. Qed.

Lemma DREPgq_agree : forall z, DREPgq P m L s z -> ag_blocksg -> agree_on (dl_S L + 48) (dl_S L + 112) m m' -> DREPgq P m' L s z.
Proof.
  intros z [Z D] AB AS. split; [eapply (dzq_agree m m' L); [exact Z|]| apply DSTg_agree; assumption].
  eapply agree_on_sub; [exact AS| lia| lia].
Qed.
End Frameg.

Lemma ag_blocksg_munch : forall P W m m' L, dlay_okg P L -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (dl_As L) DS_SIZE -> disjoint_from W (dl_Aw L) (gWIN P) -> disjoint_from W (dl_Ap L) (2 * gNPREV P) ->
  disjoint_from W (dl_Ah L) (2 * gNHEAD P) -> disjoint_from W (dl_Ab L) (gPEND P) -> ag_blocksg P m m' L.
Proof.
  intros P W m m' L HL MU WM D0 D1 D2 D3 D4.
  destruct (dgl_s P L HL) as (s1 & _ & s2 & _). destruct (dgl_w P L HL) as (w1 & _ & w2 & _).
  destruct (dgl_p P L HL) as (p1 & _ & p2 & _). destruct (dgl_h P L HL) as (h1 & _ & h2 & _).
  destruct (dgl_b P L HL) as (b1 & _ & b2 & _). clear HL.
  pose proof (gWIN_nonneg P). pose proof (gNPREV_nonneg P). pose proof (gNHEAD_nonneg P). pose proof (gPEND_nonneg P).
  unfold ag_blocksg in *.
  split; [apply (agree_on_of_munch W); [exact MU|exact WM|lia|lia|exact D0]|].
  split; [apply (agree_on_of_munch W); [exact MU|exact WM|lia|lia|exact D1]|].
  split; [apply (agree_on_of_munch W); [exact MU|exact WM|lia|lia|exact D2]|].
  split; [apply (agree_on_of_munch W); [exact MU|exact WM|lia|lia|exact D3]| apply (agree_on_of_munch W); [exact MU|exact WM|lia|lia|exact D4]].
Qed.

Lemma DSTg_set_strm : forall B P m L s c, (B m L s -> B m L (set_strm s c)) -> DSTgx B P m L s -> DSTgx B P m L (set_strm s c).
Proof.
  intros B P m L s c HB [HA HB0 HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay].
  constructor; [exact HA| exact (HB HB0)| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap| exact Hdep
               | exact Hwin| exact Hprev| exact Hhead| exact Hpend| | exact Hlay].
  destruct Hlens as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13].
  constructor; [exact L1| exact L2| exact L3| exact L4| exact L5| exact L6| exact L7| exact L8| exact L9| exact L10| exact L11| exact L12| exact L13].
Qed.

(** the munch step over every group of a general form (P/Z_dkit.v tr_groups with the four general groups) *)
Ltac tr_groupsg MUf WMf :=
  lazymatch type of MUf with
  | munch ?W ?ma ?mb =>
      repeat match goal with
      | H : dsA ma ?L ?s |- _ => apply (dsA_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : dsB ma ?L ?s |- _ => apply (dsB_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : dsBi ma ?L ?s |- _ => apply (dsBi_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : dsC ma ?L ?s |- _ => apply (dsC_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : dsD ma ?L ?s |- _ => apply (dsD_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : dlt ma ?L ?s |- _ => apply (dlt_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : ddt ma ?L ?s |- _ => apply (ddt_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : dbt ma ?L ?s |- _ => apply (dbt_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : dblc ma ?L ?s |- _ => apply (dblc_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : dheap ma ?L ?s |- _ => apply (dheap_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : ddep ma ?L ?s |- _ => apply (ddep_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : dwing ?P ma ?L ?s |- _ => apply (dwing_munch P ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : dprevg ?P ma ?L ?s |- _ => apply (dprevg_munch P ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : dheadg ?P ma ?L ?s |- _ => apply (dheadg_munch P ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : dpendg ?P ma ?L ?s |- _ => apply (dpendg_munch P ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : dzs ma ?L ?c |- _ => apply (dzs_munch ma mb L W c) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      end
  end.

(** * 4. The setting fields of the state *)

(** the scalar fields deflateInit2_ and lm_init set from the settings and no later call
    in the image changes (the image holds no deflateParams, deflateTune, deflateSetDictionary, deflatePrime; deflate's
    trailer only negates wrap); the configuration row is the image's own configuration_table (= lib/ZDeflate/DeflateLz.v
    configuration_table, all 10 rows equal) *)
Record DSFg (P : dset) (s : deflate_state) : Prop := mkDSFg {
  dgf_wbits : ds_w_bits s = dz_wbits P;
  dgf_wsize : ds_w_size s = g_wsize P;
  dgf_wmask : ds_w_mask s = g_wmask P;
  dgf_wsz : ds_window_size s = g_wsz P;
  dgf_hbits : ds_hash_bits s = g_hbits P;
  dgf_hsize : ds_hash_size s = g_hsize P;
  dgf_hmask : ds_hash_mask s = g_hmask P;
  dgf_hshift : ds_hash_shift s = g_hshift P;
  dgf_litb : ds_lit_bufsize s = g_litb P;
  dgf_pbs : ds_pending_buf_size s = g_pbs P;
  dgf_symend : ds_sym_end s = g_symend P;
  dgf_level : ds_level s = dz_level P;
  dgf_strat : ds_strategy s = dz_strat P;
  dgf_wrap : ds_wrap s = dz_wrap P \/ ds_wrap s = - dz_wrap P;
  dgf_cfg : configuration_table (dz_level P) = (ds_good_match s, ds_max_lazy_match s, ds_nice_match s, ds_max_chain_length s)
}.

(** the fields DSFg reads, wrap aside *)
Definition dsf_same (s s' : deflate_state) : Prop :=
  ds_w_bits s' = ds_w_bits s /\ ds_w_size s' = ds_w_size s /\ ds_w_mask s' = ds_w_mask s
  /\ ds_window_size s' = ds_window_size s /\ ds_hash_bits s' = ds_hash_bits s /\ ds_hash_size s' = ds_hash_size s
  /\ ds_hash_mask s' = ds_hash_mask s /\ ds_hash_shift s' = ds_hash_shift s /\ ds_lit_bufsize s' = ds_lit_bufsize s
  /\ ds_pending_buf_size s' = ds_pending_buf_size s /\ ds_sym_end s' = ds_sym_end s /\ ds_level s' = ds_level s
  /\ ds_strategy s' = ds_strategy s /\ ds_good_match s' = ds_good_match s /\ ds_max_lazy_match s' = ds_max_lazy_match s
  /\ ds_nice_match s' = ds_nice_match s /\ ds_max_chain_length s' = ds_max_chain_length s.

Lemma DSFg_keep : forall P s s', DSFg P s -> dsf_same s s' -> (ds_wrap s' = ds_wrap s \/ ds_wrap s' = - ds_wrap s) -> DSFg P s'.
Proof.
  intros P s s' [F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15]
    (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17) W.
  constructor; try congruence;
    try (destruct W as [W|W]; destruct F14 as [G|G]; lia);
    try (rewrite E14, E15, E16, E17; exact F15).
Qed.

Lemma dsf_same_set_strm : forall s c, dsf_same s (set_strm s c) /\ ds_wrap (set_strm s c) = ds_wrap s.
Proof. intros s c. unfold dsf_same. destruct s; cbn. repeat split; reflexivity. Qed.

Lemma DSFg_set_strm : forall P s c, DSFg P s -> DSFg P (set_strm s c).
Proof. intros P s c H. destruct (dsf_same_set_strm s c) as [E W]. apply (DSFg_keep P s); [exact H| exact E| left; exact W]. Qed.

(** with the settings fields the four block lengths are the loaded fields *)
Lemma DSFg_sizes : forall P s, DSFg P s ->
  gWIN P = 2 * ds_w_size s /\ gNPREV P = ds_w_size s /\ gNHEAD P = ds_hash_size s /\ gPEND P = ds_pending_buf_size s
  /\ gPEND P = 4 * ds_lit_bufsize s /\ ds_window_size s = gWIN P.
Proof.
  intros P s H. rewrite (dgf_wsize P s H), (dgf_hsize P s H), (dgf_pbs P s H), (dgf_litb P s H), (dgf_wsz P s H).
  unfold gWIN, gNPREV, gNHEAD, gPEND, g_wsz, g_pbs. lia.
Qed.

(** * 5. THE BRIDGE: the library's fixed forms are the general forms at window bits 15, memory level 8 *)

Lemma gsz_158 : forall P, dz_wbits P = 15 -> dz_mlev P = 8 ->
  gWIN P = 65536 /\ gNPREV P = 32768 /\ gNHEAD P = 32768 /\ gPEND P = 65536.
Proof.
  intros [w ml lv st wr] Hw Hm. cbn in Hw, Hm. subst w ml.
  repeat split; reflexivity.
Qed.

Lemma dfoot_bridge : forall P L, dz_wbits P = 15 -> dz_mlev P = 8 -> dfoot L = dfootg P L.
Proof. intros [w ml lv st wr] L Hw Hm. cbn in Hw, Hm. subst w ml. reflexivity. Qed.

Lemma dlay_ok_bridge : forall P L, dz_wbits P = 15 -> dz_mlev P = 8 -> (dlay_ok L <-> dlay_okg P L).
Proof.
  intros [w ml lv st wr] L Hw Hm. cbn in Hw, Hm. subst w ml.
  split; intros []; constructor; assumption.
Qed.

Lemma dlay_below_bridge : forall P L lo hi, dz_wbits P = 15 -> dz_mlev P = 8 -> (dlay_below L lo hi <-> dlay_belowg P L lo hi).
Proof. intros [w ml lv st wr] L lo hi Hw Hm. cbn in Hw, Hm. subst w ml. split; intro H; exact H. Qed.

Lemma dio_sep_bridge : forall P L nin nout lo, dz_wbits P = 15 -> dz_mlev P = 8 ->
  (dio_sep L nin nout lo <-> dio_sepg P L nin nout lo).
Proof.
  intros [w ml lv st wr] L nin nout lo Hw Hm. cbn in Hw, Hm. subst w ml.
  split; intros []; constructor; assumption.
Qed.

Lemma dlens_bridge : forall P s, dz_wbits P = 15 -> dz_mlev P = 8 -> (dlens s <-> dlensg P s).
Proof.
  intros [w ml lv st wr] s Hw Hm. cbn in Hw, Hm. subst w ml.
  split; intros []; constructor; assumption.
Qed.

Lemma DSTx_bridge : forall B P m L s, dz_wbits P = 15 -> dz_mlev P = 8 -> (DSTx B m L s <-> DSTgx B P m L s).
Proof.
  intros B P m L s Hw Hm.
  pose proof (dlens_bridge P s Hw Hm) as EN. pose proof (dlay_ok_bridge P L Hw Hm) as EY.
  destruct P as [w ml lv st wr]. cbn in Hw, Hm. subst w ml.
  split; intros [HA HB HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay];
    (constructor; [exact HA| exact HB| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap| exact Hdep
                  | exact Hwin| exact Hprev| exact Hhead| exact Hpend| apply EN; exact Hlens| apply EY; exact Hlay]).
Qed.

Lemma DST_bridge : forall P m L s, dz_wbits P = 15 -> dz_mlev P = 8 -> (DST m L s <-> DSTg P m L s).
Proof. intros P m L s Hw Hm. exact (DSTx_bridge dsB P m L s Hw Hm). Qed.

Lemma DSTi_bridge : forall P m L s, dz_wbits P = 15 -> dz_mlev P = 8 -> (DSTi m L s <-> DSTgi P m L s).
Proof. intros P m L s Hw Hm. exact (DSTx_bridge dsBi P m L s Hw Hm). Qed.

Lemma DREP_bridge : forall P m L s, dz_wbits P = 15 -> dz_mlev P = 8 -> (DREP m L s <-> DREPg P m L s).
Proof.
  intros P m L s Hw Hm. pose proof (DST_bridge P m L s Hw Hm) as E. unfold DREP, DREPg.
  split; intros [Z D]; (split; [exact Z| apply E; exact D]).
Qed.

Lemma DREPq_bridge : forall P m L s z, dz_wbits P = 15 -> dz_mlev P = 8 -> (DREPq m L s z <-> DREPgq P m L s z).
Proof.
  intros P m L s z Hw Hm. pose proof (DST_bridge P m L s Hw Hm) as E. unfold DREPq, DREPgq.
  split; intros [Z D]; (split; [exact Z| apply E; exact D]).
Qed.

Lemma EM_bridge : forall P m L s PB PD wbb wbv, dz_wbits P = 15 -> dz_mlev P = 8 ->
  (EM m L s PB PD wbb wbv <-> EMg P m L s PB PD wbb wbv).
Proof. intros [w ml lv st wr] m L s PB PD wbb wbv Hw Hm. cbn in Hw, Hm. subst w ml. split; intro H; exact H. Qed.

Lemma Wem_bridge : forall P L, dz_wbits P = 15 -> dz_mlev P = 8 -> Wem L = Wemg P L.
Proof. intros [w ml lv st wr] L Hw Hm. cbn in Hw, Hm. subst w ml. reflexivity. Qed.

Lemma ag_blocks_bridge : forall P m m' L, dz_wbits P = 15 -> dz_mlev P = 8 -> (ag_blocks m m' L <-> ag_blocksg P m m' L).
Proof. intros [w ml lv st wr] m m' L Hw Hm. cbn in Hw, Hm. subst w ml. split; intro H; exact H. Qed.

(** the size-carrying groups one by one *)
Lemma dwin_bridge : forall P m L s, dz_wbits P = 15 -> dz_mlev P = 8 -> (dwin m L s <-> dwing P m L s).
Proof. intros [w ml lv st wr] m L s Hw Hm. cbn in Hw, Hm. subst w ml. split; intro H; exact H. Qed.
Lemma dprev_bridge : forall P m L s, dz_wbits P = 15 -> dz_mlev P = 8 -> (dprev m L s <-> dprevg P m L s).
Proof. intros [w ml lv st wr] m L s Hw Hm. cbn in Hw, Hm. subst w ml. split; intro H; exact H. Qed.
Lemma dhead_bridge : forall P m L s, dz_wbits P = 15 -> dz_mlev P = 8 -> (dhead m L s <-> dheadg P m L s).
Proof. intros [w ml lv st wr] m L s Hw Hm. cbn in Hw, Hm. subst w ml. split; intro H; exact H. Qed.
Lemma dpend_bridge : forall P m L s, dz_wbits P = 15 -> dz_mlev P = 8 -> (dpend m L s <-> dpendg P m L s).
Proof. intros [w ml lv st wr] m L s Hw Hm. cbn in Hw, Hm. subst w ml. split; intro H; exact H. Qed.

(** the bridge settings themselves: a fixed-form premise ds_w_size = 32768 / ds_hash_size = 32768 /
    ds_lit_bufsize = 16384 / ds_pending_buf_size = 65536 is the DSFg field at window bits 15 and memory level 8 *)
Lemma DSFg_158 : forall P s, dz_wbits P = 15 -> dz_mlev P = 8 -> DSFg P s ->
  ds_w_size s = 32768 /\ ds_hash_size s = 32768 /\ ds_lit_bufsize s = 16384 /\ ds_pending_buf_size s = 65536
  /\ ds_w_bits s = 15 /\ ds_w_mask s = 32767 /\ ds_hash_mask s = 32767 /\ ds_window_size s = 65536 /\ ds_sym_end s = 49149.
Proof.
  intros [w ml lv st wr] s Hw Hm H. cbn in Hw, Hm. subst w ml.
  rewrite (dgf_wsize _ _ H), (dgf_hsize _ _ H), (dgf_litb _ _ H), (dgf_pbs _ _ H), (dgf_wbits _ _ H), (dgf_wmask _ _ H),
          (dgf_hmask _ _ H), (dgf_wsz _ _ H), (dgf_symend _ _ H).
  repeat split; reflexivity.
Qed.

Print Assumptions gsz_ranges.
Print Assumptions gsz_links.
Print Assumptions g_hshift_img.
Print Assumptions dset_of_init_ok.
Print Assumptions ag_blocksg_munch.
Print Assumptions DREPg_agree.
Print Assumptions DSFg_keep.
Print Assumptions DSTx_bridge.
Print Assumptions DREP_bridge.
Print Assumptions EM_bridge.
Print Assumptions DSFg_158.

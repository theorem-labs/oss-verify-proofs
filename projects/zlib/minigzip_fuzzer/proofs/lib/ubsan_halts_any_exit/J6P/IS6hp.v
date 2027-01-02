(*         P2-D 2026-10-30: the plain-image (P) twin of J6U/IS6h.v (md5 7c75e558), by rename (                  --pname --mod IS6=DP.Zi.IS6P). NEW. *)
(*        (E13, 2026-10-30): IS6's scalar lemmas over a state whose gz_header pointer is carried outside it
   (             10:49Z Q3: J6U works on the head-erased state; LMEM reads the scalars at
   `iset_head (w_s w) (cv_hd v)`). The results name the plain state; h is implicit. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require DPImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP.Zi Require Import IS6P.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(** the head commutes with the other setters a proof rewrites through *)
Lemma iset_head_window : forall s w h, iset_head (iset_window s w) h = iset_window (iset_head s h) w.
Proof. intros [] w h; reflexivity. Qed.
(** the head-erased state at head 0 is itself *)
Lemma iset_head_id0 : forall s, is_head s = 0 -> iset_head s 0 = s.
Proof. intros [] H; cbn in H; subst; reflexivity. Qed.

Lemma is6p_strm_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 0) 8 (q_strm p).
Proof. intros mem S p s h H. exact (is6_strm mem S p (iset_head s h) H). Qed.
Lemma is6p_mode_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 8) 4 (is_mode s).
Proof. intros mem S p s h H. exact (is6_mode mem S p (iset_head s h) H). Qed.
Lemma is6p_last_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 12) 4 (is_last s).
Proof. intros mem S p s h H. exact (is6_last mem S p (iset_head s h) H). Qed.
Lemma is6p_wrap_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 16) 4 (is_wrap s).
Proof. intros mem S p s h H. exact (is6_wrap mem S p (iset_head s h) H). Qed.
Lemma is6p_havedict_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 24) 4 (is_havedict s).
Proof. intros mem S p s h H. exact (is6_havedict mem S p (iset_head s h) H). Qed.
Lemma is6p_flags_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 28) 4 (is_flags s).
Proof. intros mem S p s h H. exact (is6_flags mem S p (iset_head s h) H). Qed.
Lemma is6p_check_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 40) 8 (is_check s).
Proof. intros mem S p s h H. exact (is6_check mem S p (iset_head s h) H). Qed.
Lemma is6p_total_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 48) 8 (is_total s).
Proof. intros mem S p s h H. exact (is6_total mem S p (iset_head s h) H). Qed.
Lemma is6p_head_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 56) 8 h.
Proof. intros mem S p s h H. exact (is6_head mem S p (iset_head s h) H). Qed.
Lemma is6p_wbits_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 68) 4 (is_wbits s).
Proof. intros mem S p s h H. exact (is6_wbits mem S p (iset_head s h) H). Qed.
Lemma is6p_wsize_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 72) 4 (is_wsize s).
Proof. intros mem S p s h H. exact (is6_wsize mem S p (iset_head s h) H). Qed.
Lemma is6p_whave_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 76) 4 (is_whave s).
Proof. intros mem S p s h H. exact (is6_whave mem S p (iset_head s h) H). Qed.
Lemma is6p_wnext_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 80) 4 (is_wnext s).
Proof. intros mem S p s h H. exact (is6_wnext mem S p (iset_head s h) H). Qed.
Lemma is6p_window_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 88) 8 (q_window p).
Proof. intros mem S p s h H. exact (is6_window mem S p (iset_head s h) H). Qed.
Lemma is6p_hold_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 96) 8 (is_hold s).
Proof. intros mem S p s h H. exact (is6_hold mem S p (iset_head s h) H). Qed.
Lemma is6p_bits_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 104) 4 (is_bits s).
Proof. intros mem S p s h H. exact (is6_bits mem S p (iset_head s h) H). Qed.
Lemma is6p_length_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 108) 4 (is_length s).
Proof. intros mem S p s h H. exact (is6_length mem S p (iset_head s h) H). Qed.
Lemma is6p_offset_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 112) 4 (is_offset s).
Proof. intros mem S p s h H. exact (is6_offset mem S p (iset_head s h) H). Qed.
Lemma is6p_extra_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 116) 4 (is_extra s).
Proof. intros mem S p s h H. exact (is6_extra mem S p (iset_head s h) H). Qed.
Lemma is6p_lencode_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 120) 8 (codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S (is_lencode s)).
Proof. intros mem S p s h H. exact (is6_lencode mem S p (iset_head s h) H). Qed.
Lemma is6p_distcode_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 128) 8 (codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S (is_distcode s)).
Proof. intros mem S p s h H. exact (is6_distcode mem S p (iset_head s h) H). Qed.
Lemma is6p_lenbits_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 136) 4 (is_lenbits s).
Proof. intros mem S p s h H. exact (is6_lenbits mem S p (iset_head s h) H). Qed.
Lemma is6p_distbits_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 140) 4 (is_distbits s).
Proof. intros mem S p s h H. exact (is6_distbits mem S p (iset_head s h) H). Qed.
Lemma is6p_ncode_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 144) 4 (is_ncode s).
Proof. intros mem S p s h H. exact (is6_ncode mem S p (iset_head s h) H). Qed.
Lemma is6p_nlen_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 148) 4 (is_nlen s).
Proof. intros mem S p s h H. exact (is6_nlen mem S p (iset_head s h) H). Qed.
Lemma is6p_ndist_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 152) 4 (is_ndist s).
Proof. intros mem S p s h H. exact (is6_ndist mem S p (iset_head s h) H). Qed.
Lemma is6p_have_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 156) 4 (is_have s).
Proof. intros mem S p s h H. exact (is6_have mem S p (iset_head s h) H). Qed.
Lemma is6p_next_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 160) 8 (S + 1384 + 4 * is_next s).
Proof. intros mem S p s h H. exact (is6_next mem S p (iset_head s h) H). Qed.
Lemma is6p_sane_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 7160) 4 (is_sane s).
Proof. intros mem S p s h H. exact (is6_sane mem S p (iset_head s h) H). Qed.
Lemma is6p_back_h : forall mem S p s {h : Z}, is6_scalars mem S p (iset_head s h) -> cell DPImg.psegs mem (S + 7164) 4 (is_back s).
Proof. intros mem S p s h H. exact (is6_back mem S p (iset_head s h) H). Qed.
Lemma is6p_upd_mode_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 8)) (Z_to_le_bytes 4 v)) S p (iset_head (iset_mode s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_mode mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_last_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 12)) (Z_to_le_bytes 4 v)) S p (iset_head (iset_last s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_last mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_wrap_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 16)) (Z_to_le_bytes 4 v)) S p (iset_head (iset_wrap s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_wrap mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_havedict_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 24)) (Z_to_le_bytes 4 v)) S p (iset_head (iset_havedict s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_havedict mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_flags_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 28)) (Z_to_le_bytes 4 v)) S p (iset_head (iset_flags s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_flags mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_dmax_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 32)) (Z_to_le_bytes 4 v)) S p (iset_head (iset_dmax s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_dmax mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_check_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 40)) (Z_to_le_bytes 8 v)) S p (iset_head (iset_check s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_check mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_total_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 48)) (Z_to_le_bytes 8 v)) S p (iset_head (iset_total s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_total mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_wsize_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 72)) (Z_to_le_bytes 4 v)) S p (iset_head (iset_wsize s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_wsize mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_whave_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 76)) (Z_to_le_bytes 4 v)) S p (iset_head (iset_whave s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_whave mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_wnext_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 80)) (Z_to_le_bytes 4 v)) S p (iset_head (iset_wnext s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_wnext mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_hold_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 96)) (Z_to_le_bytes 8 v)) S p (iset_head (iset_hold s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_hold mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_bits_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 104)) (Z_to_le_bytes 4 v)) S p (iset_head (iset_bits s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_bits mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_length_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 108)) (Z_to_le_bytes 4 v)) S p (iset_head (iset_length s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_length mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_offset_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 112)) (Z_to_le_bytes 4 v)) S p (iset_head (iset_offset s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_offset mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_extra_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 116)) (Z_to_le_bytes 4 v)) S p (iset_head (iset_extra s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_extra mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_lencode_h : forall mem S p s {h : Z} (c : codeptr),
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 120)) (Z_to_le_bytes 8 (codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S c))) S p (iset_head (iset_lencode s c) h).
Proof. intros mem S p s h c H H0 H1. exact (is6_upd_lencode mem S p (iset_head s h) c H H0 H1). Qed.
Lemma is6p_upd_distcode_h : forall mem S p s {h : Z} (c : codeptr),
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 128)) (Z_to_le_bytes 8 (codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S c))) S p (iset_head (iset_distcode s c) h).
Proof. intros mem S p s h c H H0 H1. exact (is6_upd_distcode mem S p (iset_head s h) c H H0 H1). Qed.
Lemma is6p_upd_lenbits_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 136)) (Z_to_le_bytes 4 v)) S p (iset_head (iset_lenbits s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_lenbits mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_distbits_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 140)) (Z_to_le_bytes 4 v)) S p (iset_head (iset_distbits s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_distbits mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_ncode_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 144)) (Z_to_le_bytes 4 v)) S p (iset_head (iset_ncode s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_ncode mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_nlen_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 148)) (Z_to_le_bytes 4 v)) S p (iset_head (iset_nlen s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_nlen mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_ndist_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 152)) (Z_to_le_bytes 4 v)) S p (iset_head (iset_ndist s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_ndist mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_have_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 156)) (Z_to_le_bytes 4 v)) S p (iset_head (iset_have s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_have mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_next_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 160)) (Z_to_le_bytes 8 (S + 1384 + 4 * v))) S p (iset_head (iset_next s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_next mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_sane_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 7160)) (Z_to_le_bytes 4 v)) S p (iset_head (iset_sane s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_sane mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_back_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 7164)) (Z_to_le_bytes 4 v)) S p (iset_head (iset_back s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_back mem S p (iset_head s h) v H H0 H1). Qed.
Lemma is6p_upd_was_h : forall mem S p s {h : Z} v,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 7168)) (Z_to_le_bytes 4 v)) S p (iset_head (iset_was s v) h).
Proof. intros mem S p s h v H H0 H1. exact (is6_upd_was mem S p (iset_head s h) v H H0 H1). Qed.
End FXG.

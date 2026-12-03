(* mmap-port            (srep_defP): the P twin of          (           's deflate-state instance on the dsl's image),
   on the plain image:                   , AddrU -> AddrP, Segs6u.s6u_segs -> DPImg.psegs and the names ds6u_* ->
   ds6p_*, no other change. Statements and proofs are DS6u's. NEW. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Export DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Definition ds6p_SIZE : Z := 5968.  (* zlib 1.4 (                 ): sizeof(deflate_state) with bi_used and slid; E1/DSLayout's dsl_SIZE *)
(* [comment removed for export] *)(* [comment removed for export] *)(* [comment removed for export] *)Definition ds6p_layout : list (Z * nat) := dsl_layout.
Definition ds6p_vals (ds : deflate_state) (p : ds_ptrs) (S : Z) : list Z := dsl_vals AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc ds p S.
Definition ds6p_scalars (mem : word -> option byte) (S : Z) (p : ds_ptrs) (ds : deflate_state) : Prop :=
  fields DPImg.psegs mem S ds6p_layout (ds6p_vals ds p S).
(* [comment removed for export] *)
Lemma ds6p_layout_within : layout_within ds6p_layout ds6p_SIZE = true.
Proof. exact dsl_layout_within. Qed.
Definition ds6p_arrays (mem : word -> option byte) (S : Z) (ds : deflate_state) : Prop := dsl_arrays DPImg.psegs mem S ds.
Definition ds6p_windowA (mem : word -> option byte) (p : ds_ptrs) (ds : deflate_state) : Prop :=
  cells DPImg.psegs mem (p_window p) 1 1 (arr_len (ds_window ds)) (arr_get (ds_window ds)).
Definition ds6p_prevA (mem : word -> option byte) (p : ds_ptrs) (ds : deflate_state) : Prop :=
  cells DPImg.psegs mem (p_prev p) 2 2 (arr_len (ds_prev ds)) (arr_get (ds_prev ds)).
Definition ds6p_headA (mem : word -> option byte) (p : ds_ptrs) (ds : deflate_state) : Prop :=
  cells DPImg.psegs mem (p_head p) 2 2 (arr_len (ds_head ds)) (arr_get (ds_head ds)).
Definition ds6p_pendA (mem : word -> option byte) (p : ds_ptrs) (ds : deflate_state) : Prop :=
  cells DPImg.psegs mem (p_pending_buf p) 1 1 (arr_len (ds_pending_buf ds)) (arr_get (ds_pending_buf ds)).

(* [comment removed for export] *)

Lemma ds6p_strm : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 0) 8 (p_strm p).
Proof. exact (dsl_strm DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_status : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 8) 4 (ds_status ds).
Proof. exact (dsl_status DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_pending_buf : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 16) 8 (p_pending_buf p).
Proof. exact (dsl_pending_buf DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

(* [comment removed for export] *)

Lemma ds6p_pending_out : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 32) 8 (p_pending_buf p + ds_pending_out ds).
Proof. exact (dsl_pending_out DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_pending : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 40) 8 (ds_pending ds).
Proof. exact (dsl_pending DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_wrap : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 48) 4 (ds_wrap ds).
Proof. exact (dsl_wrap DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

Lemma ds6p_last_flush : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 76) 4 (ds_last_flush ds).
Proof. exact (dsl_last_flush DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_w_size : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 80) 4 (ds_w_size ds).
Proof. exact (dsl_w_size DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_w_bits : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 84) 4 (ds_w_bits ds).
Proof. exact (dsl_w_bits DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_w_mask : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 88) 4 (ds_w_mask ds).
Proof. exact (dsl_w_mask DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_window : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 96) 8 (p_window p).
Proof. exact (dsl_window DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

(* [comment removed for export] *)

Lemma ds6p_prev : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 112) 8 (p_prev p).
Proof. exact (dsl_prev DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_head : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 120) 8 (p_head p).
Proof. exact (dsl_head DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_ins_h : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 128) 4 (ds_ins_h ds).
Proof. exact (dsl_ins_h DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_hash_size : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 132) 4 (ds_hash_size ds).
Proof. exact (dsl_hash_size DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

(* [comment removed for export] *)

Lemma ds6p_hash_mask : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 140) 4 (ds_hash_mask ds).
Proof. exact (dsl_hash_mask DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_hash_shift : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 144) 4 (ds_hash_shift ds).
Proof. exact (dsl_hash_shift DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_block_start : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 152) 8 (ds_block_start ds).
Proof. exact (dsl_block_start DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_match_length : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 160) 4 (ds_match_length ds).
Proof. exact (dsl_match_length DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_prev_match : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 164) 4 (ds_prev_match ds).
Proof. exact (dsl_prev_match DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_match_available : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 168) 4 (ds_match_available ds).
Proof. exact (dsl_match_available DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_strstart : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 172) 4 (ds_strstart ds).
Proof. exact (dsl_strstart DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_match_start : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 176) 4 (ds_match_start ds).
Proof. exact (dsl_match_start DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_lookahead : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 180) 4 (ds_lookahead ds).
Proof. exact (dsl_lookahead DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_prev_length : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 184) 4 (ds_prev_length ds).
Proof. exact (dsl_prev_length DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_max_chain_length : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 188) 4 (ds_max_chain_length ds).
Proof. exact (dsl_max_chain_length DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_max_lazy_match : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 192) 4 (ds_max_lazy_match ds).
Proof. exact (dsl_max_lazy_match DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_level : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 196) 4 (ds_level ds).
Proof. exact (dsl_level DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_strategy : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 200) 4 (ds_strategy ds).
Proof. exact (dsl_strategy DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_good_match : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 204) 4 (ds_good_match ds).
Proof. exact (dsl_good_match DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_nice_match : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 208) 4 (ds_nice_match ds).
Proof. exact (dsl_nice_match DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

Lemma ds6p_sym_buf : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 5888) 8 (p_pending_buf p + ds_lit_bufsize ds).
Proof. exact (dsl_sym_buf DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

(* [comment removed for export] *)

Lemma ds6p_sym_next : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 5900) 4 (ds_sym_next ds).
Proof. exact (dsl_sym_next DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Lemma ds6p_sym_end : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 5904) 4 (ds_sym_end ds).
Proof. exact (dsl_sym_end DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

Lemma ds6p_insert : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 5932) 4 (ds_insert ds).
Proof. exact (dsl_insert DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma ds6p_scalars_agree : forall F mem mem' S p ds,
  ds6p_scalars mem S p ds -> agree_out F mem mem' -> disj_franges F S ds6p_SIZE ->
  0 <= S -> S + ds6p_SIZE <= 2 ^ 64 ->
  ds6p_scalars mem' S p ds.
Proof. exact (dsl_scalars_agree DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
End FXG.

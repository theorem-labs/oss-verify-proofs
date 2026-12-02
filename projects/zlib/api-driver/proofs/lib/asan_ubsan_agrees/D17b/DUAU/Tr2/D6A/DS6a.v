(*                        (            ,                   ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/D6A/DS6a.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/D6A/DS6a.v (            unreplayed edition, md5
   fc31d54926b9dac7833de61f9ecd4e85) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(*                    (ASan deflate kit): D6U/DS6u carried to the dsl ASan image (D6A/Segs6a, DUA/AddrA) by
                      a rename of the image; ASan-specific parts are hand edits marked [A]. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
(* tablify: the UBSan twin's names, re-pointed to           by                           *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Export DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Definition ds6a_SIZE : Z := 5968.  (* zlib 1.4 (                 ): sizeof(deflate_state) with bi_used and slid; E1/DSLayout's dsl_SIZE *)
(* [comment removed for export] *)(* [comment removed for export] *)(* [comment removed for export] *)Definition ds6a_layout : list (Z * nat) := dsl_layout.
Definition ds6a_vals (ds : deflate_state) (p : ds_ptrs) (S : Z) : list Z := dsl_vals AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc ds p S.
Definition ds6a_scalars (mem : word -> option byte) (S : Z) (p : ds_ptrs) (ds : deflate_state) : Prop :=
  fields s6a_segs mem S ds6a_layout (ds6a_vals ds p S).
(* [comment removed for export] *)
Lemma ds6a_layout_within : layout_within ds6a_layout ds6a_SIZE = true.
Proof. exact dsl_layout_within. Qed.
Definition ds6a_arrays (mem : word -> option byte) (S : Z) (ds : deflate_state) : Prop := dsl_arrays s6a_segs mem S ds.
Definition ds6a_windowA (mem : word -> option byte) (p : ds_ptrs) (ds : deflate_state) : Prop :=
  cells s6a_segs mem (p_window p) 1 1 (arr_len (ds_window ds)) (arr_get (ds_window ds)).
Definition ds6a_prevA (mem : word -> option byte) (p : ds_ptrs) (ds : deflate_state) : Prop :=
  cells s6a_segs mem (p_prev p) 2 2 (arr_len (ds_prev ds)) (arr_get (ds_prev ds)).
Definition ds6a_headA (mem : word -> option byte) (p : ds_ptrs) (ds : deflate_state) : Prop :=
  cells s6a_segs mem (p_head p) 2 2 (arr_len (ds_head ds)) (arr_get (ds_head ds)).
Definition ds6a_pendA (mem : word -> option byte) (p : ds_ptrs) (ds : deflate_state) : Prop :=
  cells s6a_segs mem (p_pending_buf p) 1 1 (arr_len (ds_pending_buf ds)) (arr_get (ds_pending_buf ds)).

(* [comment removed for export] *)

Lemma ds6a_strm : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 0) 8 (p_strm p).
Proof. exact (dsl_strm s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_status : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 8) 4 (ds_status ds).
Proof. exact (dsl_status s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_pending_buf : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 16) 8 (p_pending_buf p).
Proof. exact (dsl_pending_buf s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

(* [comment removed for export] *)

Lemma ds6a_pending_out : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 32) 8 (p_pending_buf p + ds_pending_out ds).
Proof. exact (dsl_pending_out s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_pending : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 40) 8 (ds_pending ds).
Proof. exact (dsl_pending s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_wrap : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 48) 4 (ds_wrap ds).
Proof. exact (dsl_wrap s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

Lemma ds6a_last_flush : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 76) 4 (ds_last_flush ds).
Proof. exact (dsl_last_flush s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_w_size : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 80) 4 (ds_w_size ds).
Proof. exact (dsl_w_size s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_w_bits : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 84) 4 (ds_w_bits ds).
Proof. exact (dsl_w_bits s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_w_mask : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 88) 4 (ds_w_mask ds).
Proof. exact (dsl_w_mask s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_window : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 96) 8 (p_window p).
Proof. exact (dsl_window s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

(* [comment removed for export] *)

Lemma ds6a_prev : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 112) 8 (p_prev p).
Proof. exact (dsl_prev s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_head : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 120) 8 (p_head p).
Proof. exact (dsl_head s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_ins_h : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 128) 4 (ds_ins_h ds).
Proof. exact (dsl_ins_h s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_hash_size : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 132) 4 (ds_hash_size ds).
Proof. exact (dsl_hash_size s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

(* [comment removed for export] *)

Lemma ds6a_hash_mask : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 140) 4 (ds_hash_mask ds).
Proof. exact (dsl_hash_mask s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_hash_shift : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 144) 4 (ds_hash_shift ds).
Proof. exact (dsl_hash_shift s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_block_start : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 152) 8 (ds_block_start ds).
Proof. exact (dsl_block_start s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_match_length : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 160) 4 (ds_match_length ds).
Proof. exact (dsl_match_length s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_prev_match : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 164) 4 (ds_prev_match ds).
Proof. exact (dsl_prev_match s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_match_available : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 168) 4 (ds_match_available ds).
Proof. exact (dsl_match_available s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_strstart : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 172) 4 (ds_strstart ds).
Proof. exact (dsl_strstart s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_match_start : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 176) 4 (ds_match_start ds).
Proof. exact (dsl_match_start s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_lookahead : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 180) 4 (ds_lookahead ds).
Proof. exact (dsl_lookahead s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_prev_length : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 184) 4 (ds_prev_length ds).
Proof. exact (dsl_prev_length s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_max_chain_length : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 188) 4 (ds_max_chain_length ds).
Proof. exact (dsl_max_chain_length s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_max_lazy_match : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 192) 4 (ds_max_lazy_match ds).
Proof. exact (dsl_max_lazy_match s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_level : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 196) 4 (ds_level ds).
Proof. exact (dsl_level s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_strategy : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 200) 4 (ds_strategy ds).
Proof. exact (dsl_strategy s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_good_match : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 204) 4 (ds_good_match ds).
Proof. exact (dsl_good_match s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_nice_match : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 208) 4 (ds_nice_match ds).
Proof. exact (dsl_nice_match s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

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

Lemma ds6a_sym_buf : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 5888) 8 (p_pending_buf p + ds_lit_bufsize ds).
Proof. exact (dsl_sym_buf s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

(* [comment removed for export] *)

Lemma ds6a_sym_next : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 5900) 4 (ds_sym_next ds).
Proof. exact (dsl_sym_next s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Lemma ds6a_sym_end : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 5904) 4 (ds_sym_end ds).
Proof. exact (dsl_sym_end s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

Lemma ds6a_insert : forall mem S p ds, ds6a_scalars mem S p ds -> cell s6a_segs mem (S + 5932) 4 (ds_insert ds).
Proof. exact (dsl_insert s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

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

Lemma ds6a_scalars_agree : forall F mem mem' S p ds,
  ds6a_scalars mem S p ds -> agree_out F mem mem' -> disj_franges F S ds6a_SIZE ->
  0 <= S -> S + ds6a_SIZE <= 2 ^ 64 ->
  ds6a_scalars mem' S p ds.
Proof. exact (dsl_scalars_agree s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.
End FXG.

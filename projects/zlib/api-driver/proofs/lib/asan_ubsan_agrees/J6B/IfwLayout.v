(*            (E24b, IfBk6 r2): J6S/ISLayout's scalar fields of the inflate_state with two entries left free:
   state->strm (offset 0) and state->next (offset 144).  inflateBack's state never has them in J6S's form:
   inflateBackInit_ does not set strm, and next is written only on the TABLE path (brep_infU leaves both as the
   grant's bytes).  inflate_fast reads neither. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* isl_vals with strm = js and the next pointer = jn *)
Definition isl_vals_w (js jn LF DF : Z) (s : inflate_state) (WB S : Z) : list Z :=
  list_upd (isl_vals LF DF s (ISP js WB) S) 28 jn.

Section WithImage.
Variable segs : list Segment.
Variables LF DF : Z.

Definition isl_scalars_w (mem : word -> option byte) (S WB : Z) (s : inflate_state) : Prop :=
  exists js jn, fields segs mem S isl_layout (isl_vals_w js jn LF DF s WB S).

Lemma isl_scalars_w_of : forall mem S ZP WB s, isl_scalars segs LF DF mem S (ISP ZP WB) s -> isl_scalars_w mem S WB s.
Proof.
  intros mem S ZP WB s H. exists ZP, (S + 1384 + 4 * is_next s). unfold isl_vals_w. exact H.
Qed.

Local Ltac nth_w o w k := intros mem S WB s (js & jn & H); exact (fields_nth segs mem S _ _ k o w _ H eq_refl eq_refl).

Lemma islw_mode : forall mem S WB s, isl_scalars_w mem S WB s -> cell segs mem (S + 8) 4 (is_mode s).
Proof. nth_w 8 4%nat 1%nat. Qed.
Lemma islw_last : forall mem S WB s, isl_scalars_w mem S WB s -> cell segs mem (S + 12) 4 (is_last s).
Proof. nth_w 12 4%nat 2%nat. Qed.
Lemma islw_dmax : forall mem S WB s, isl_scalars_w mem S WB s -> cell segs mem (S + 32) 4 (is_dmax s).
Proof. nth_w 32 4%nat 6%nat. Qed.
Lemma islw_wbits : forall mem S WB s, isl_scalars_w mem S WB s -> cell segs mem (S + 68) 4 (is_wbits s).
Proof. nth_w 68 4%nat 10%nat. Qed.
Lemma islw_wsize : forall mem S WB s, isl_scalars_w mem S WB s -> cell segs mem (S + 72) 4 (is_wsize s).
Proof. nth_w 72 4%nat 11%nat. Qed.
Lemma islw_whave : forall mem S WB s, isl_scalars_w mem S WB s -> cell segs mem (S + 76) 4 (is_whave s).
Proof. nth_w 76 4%nat 12%nat. Qed.
Lemma islw_wnext : forall mem S WB s, isl_scalars_w mem S WB s -> cell segs mem (S + 80) 4 (is_wnext s).
Proof. nth_w 80 4%nat 13%nat. Qed.
Lemma islw_window : forall mem S WB s, isl_scalars_w mem S WB s -> cell segs mem (S + 88) 8 WB.
Proof. nth_w 88 8%nat 14%nat. Qed.
Lemma islw_hold : forall mem S WB s, isl_scalars_w mem S WB s -> cell segs mem (S + 96) 8 (is_hold s).
Proof. nth_w 96 8%nat 15%nat. Qed.
Lemma islw_bits : forall mem S WB s, isl_scalars_w mem S WB s -> cell segs mem (S + 104) 4 (is_bits s).
Proof. nth_w 104 4%nat 16%nat. Qed.
Lemma islw_length : forall mem S WB s, isl_scalars_w mem S WB s -> cell segs mem (S + 108) 4 (is_length s).
Proof. nth_w 108 4%nat 17%nat. Qed.
Lemma islw_offset : forall mem S WB s, isl_scalars_w mem S WB s -> cell segs mem (S + 112) 4 (is_offset s).
Proof. nth_w 112 4%nat 18%nat. Qed.
Lemma islw_extra : forall mem S WB s, isl_scalars_w mem S WB s -> cell segs mem (S + 116) 4 (is_extra s).
Proof. nth_w 116 4%nat 19%nat. Qed.
Lemma islw_lencode : forall mem S WB s, isl_scalars_w mem S WB s -> cell segs mem (S + 120) 8 (codeptr_addr LF DF S (is_lencode s)).
Proof. nth_w 120 8%nat 20%nat. Qed.
Lemma islw_distcode : forall mem S WB s, isl_scalars_w mem S WB s -> cell segs mem (S + 128) 8 (codeptr_addr LF DF S (is_distcode s)).
Proof. nth_w 128 8%nat 21%nat. Qed.
Lemma islw_lenbits : forall mem S WB s, isl_scalars_w mem S WB s -> cell segs mem (S + 136) 4 (is_lenbits s).
Proof. nth_w 136 4%nat 22%nat. Qed.
Lemma islw_distbits : forall mem S WB s, isl_scalars_w mem S WB s -> cell segs mem (S + 140) 4 (is_distbits s).
Proof. nth_w 140 4%nat 23%nat. Qed.
Lemma islw_ncode : forall mem S WB s, isl_scalars_w mem S WB s -> cell segs mem (S + 144) 4 (is_ncode s).
Proof. nth_w 144 4%nat 24%nat. Qed.
Lemma islw_nlen : forall mem S WB s, isl_scalars_w mem S WB s -> cell segs mem (S + 148) 4 (is_nlen s).
Proof. nth_w 148 4%nat 25%nat. Qed.
Lemma islw_ndist : forall mem S WB s, isl_scalars_w mem S WB s -> cell segs mem (S + 152) 4 (is_ndist s).
Proof. nth_w 152 4%nat 26%nat. Qed.
Lemma islw_have : forall mem S WB s, isl_scalars_w mem S WB s -> cell segs mem (S + 156) 4 (is_have s).
Proof. nth_w 156 4%nat 27%nat. Qed.
Lemma islw_sane : forall mem S WB s, isl_scalars_w mem S WB s -> cell segs mem (S + 7160) 4 (is_sane s).
Proof. nth_w 7160 4%nat 29%nat. Qed.

Local Ltac upd_w o w k :=
  intros mem S WB s v (js & jn & H) HS0 HS1; exists js, jn;
  exact (fields_write_field segs mem S _ _ isl_SIZE k o w v H eq_refl ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).

Lemma islw_upd_mode : forall mem S WB s v, isl_scalars_w mem S WB s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars_w (wbytes mem (zw (S + 8)) (Z_to_le_bytes 4 v)) S WB (iset_mode s v).
Proof. upd_w 8 4%nat 1%nat. Qed.
Lemma islw_upd_last : forall mem S WB s v, isl_scalars_w mem S WB s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars_w (wbytes mem (zw (S + 12)) (Z_to_le_bytes 4 v)) S WB (iset_last s v).
Proof. upd_w 12 4%nat 2%nat. Qed.
Lemma islw_upd_whave : forall mem S WB s v, isl_scalars_w mem S WB s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars_w (wbytes mem (zw (S + 76)) (Z_to_le_bytes 4 v)) S WB (iset_whave s v).
Proof. upd_w 76 4%nat 12%nat. Qed.
Lemma islw_upd_hold : forall mem S WB s v, isl_scalars_w mem S WB s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars_w (wbytes mem (zw (S + 96)) (Z_to_le_bytes 8 v)) S WB (iset_hold s v).
Proof. upd_w 96 8%nat 15%nat. Qed.
Lemma islw_upd_bits : forall mem S WB s v, isl_scalars_w mem S WB s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars_w (wbytes mem (zw (S + 104)) (Z_to_le_bytes 4 v)) S WB (iset_bits s v).
Proof. upd_w 104 4%nat 16%nat. Qed.
Lemma islw_upd_length : forall mem S WB s v, isl_scalars_w mem S WB s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars_w (wbytes mem (zw (S + 108)) (Z_to_le_bytes 4 v)) S WB (iset_length s v).
Proof. upd_w 108 4%nat 17%nat. Qed.
Lemma islw_upd_offset : forall mem S WB s v, isl_scalars_w mem S WB s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars_w (wbytes mem (zw (S + 112)) (Z_to_le_bytes 4 v)) S WB (iset_offset s v).
Proof. upd_w 112 4%nat 18%nat. Qed.
Lemma islw_upd_extra : forall mem S WB s v, isl_scalars_w mem S WB s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars_w (wbytes mem (zw (S + 116)) (Z_to_le_bytes 4 v)) S WB (iset_extra s v).
Proof. upd_w 116 4%nat 19%nat. Qed.

(* the fields survive a write elsewhere and a change outside a frame apart from the struct *)
Lemma islw_write_other : forall mem S WB s (b : Z) bs,
  isl_scalars_w mem S WB s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (S + isl_SIZE <= b \/ b + Z.of_nat (length bs) <= S) ->
  isl_scalars_w (wbytes mem (zw b) bs) S WB s.
Proof.
  intros mem S WB s b bs (js & jn & H) HS0 HS1 Hb0 Hb1 Hd. exists js, jn.
  exact (fields_write_other segs mem S _ _ isl_SIZE b bs H isl_layout_within HS0 HS1 Hb0 Hb1 Hd).
Qed.
Lemma islw_agree_out : forall F mem mem' S WB s,
  isl_scalars_w mem S WB s -> agree_out F mem mem' -> disj_franges F S isl_SIZE -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars_w mem' S WB s.
Proof.
  intros F mem mem' S WB s (js & jn & H) Hag Hd HS0 HS1. exists js, jn.
  exact (fields_agree_out segs F mem mem' S isl_layout _ isl_SIZE H isl_layout_within Hag Hd HS0 HS1).
Qed.
End WithImage.
End FXG.

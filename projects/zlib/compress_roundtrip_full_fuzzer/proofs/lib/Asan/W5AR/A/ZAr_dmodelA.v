(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5AR.A.ZAr_dmodelA — deflateInit2_'s pre-reset state at every wrap / window / memory level / level / strategy,
      over gzio's base P layer (mmap-port,           ; the ASan carry's deflate gap classes 1 + 2, road (B), step 3)

    My W5R/P/Zr_dmodelSG (the plain round trip's) over the base P.Z_dview / P.Zg_dinit_modelG that the ASan
    framework's rep (A/ZG_drep, W5AR/A/ZG_drepG) reads: [spreAR G po wrap wb ml lv st] is the state deflateInit2_
    leaves before its tail call of deflateReset; [dinitAR_state_eq] says deflateReset's model (LM . tr_init . RK0)
    takes it to W5AR/P/ZAr_dinit_model's [dinitAR_of]; the cell lemmas give its A / D cells and its four buffers at
    the sizes the walks compute.  NEW. *)
(* 1.4 (                  ,           s6): from the w14a10rw U131 copy (md5                                 ). spreAR_D_cells follows
   the 1.4 P/Z_drep dsD_cells, as             's P/Zg_dinit_modelG 371b852c does for spreG_D_cells: after
   bi_valid the tail is bi_used (junk h3) + a zero pad, high_water (0, as deflateInit2_ sets it), slid (junk h4)
   + a zero pad; the state is 5968 bytes. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.P.Z_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.P.Zg_dinit_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.RefDeflSafeI5b ubsan_halts.Z.HarnessSmall ubsan_halts.Z.ZApiInst
  ubsan_halts.Z.ZTaint.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.P.ZAr_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition spreAR (G : N -> Z -> Z) (po : Z) (wrap wb ml lv st : Z) : deflate_state :=
  set_pending_out (s_fin (S5g 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs wrap wb ml) lv st 8) po.

(** gzio's pre-reset state is the zlib / 15 / 8 / strategy-0 instance *)
Lemma spreAR_gzio : forall G po lv, spreAR G po 1 15 8 lv 0 = spreG G po lv.
Proof. reflexivity. Qed.

Lemma dinitAR_state_eq : forall G po wrap wb ml lv st,
  LM (tr_init (RK0 (spreAR G po wrap wb ml lv st))) = dinitAR_of G wrap wb ml lv st.
Proof.
  intros G po wrap wb ml lv st. unfold spreAR. rewrite RK0_set_po. unfold dinitAR_of.
  apply (dFg_eq 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs wrap wb ml lv st 8).
Qed.

Lemma spreAR_facts : forall G po wrap wb ml lv st,
  deflateStateCheck (spreAR G po wrap wb ml lv st) = false /\ ds_wrap (spreAR G po wrap wb ml lv st) = wrap
  /\ ds_level (spreAR G po wrap wb ml lv st) = lv
  /\ ds_w_size (spreAR G po wrap wb ml lv st) = Z.shiftl 1 wb
  /\ ds_hash_size (spreAR G po wrap wb ml lv st) = Z.shiftl 1 (ml + 7)
  /\ ds_lit_bufsize (spreAR G po wrap wb ml lv st) = Z.shiftl 1 (ml + 6).
Proof. intros. repeat split; reflexivity. Qed.

Lemma spreAR_lens : forall G po wrap wb ml lv st, dlensAG (spreAR G po wrap wb ml lv st).
Proof.
  intros G po wrap wb ml lv st. constructor; try reflexivity.
  transitivity (Z.shiftl 1 (ml + 6) * 4); [reflexivity|]. transitivity (4 * Z.shiftl 1 (ml + 6)); [lia| reflexivity].
Qed.

Lemma spreAR_geo : forall G po wrap wb ml lv st, 9 <= wb <= 15 -> 1 <= ml <= 9 -> geoAG (spreAR G po wrap wb ml lv st).
Proof.
  intros G po wrap wb ml lv st Hw Hm. unfold geoAG.
  change (ds_w_bits (spreAR G po wrap wb ml lv st)) with wb.
  change (ds_w_size (spreAR G po wrap wb ml lv st)) with (Z.shiftl 1 wb).
  change (ds_hash_bits (spreAR G po wrap wb ml lv st)) with (ml + 7).
  change (ds_hash_size (spreAR G po wrap wb ml lv st)) with (Z.shiftl 1 (ml + 7)).
  change (ds_lit_bufsize (spreAR G po wrap wb ml lv st)) with (Z.shiftl 1 (ml + 6)).
  rewrite !Z.shiftl_1_l. replace (ml + 7 - 1) with (ml + 6) by lia. repeat split; lia.
Qed.

Lemma dinitAR_geo : forall G wrap wb ml lv st, 9 <= wb <= 15 -> 1 <= ml <= 9 -> geoAG (dinitAR_of G wrap wb ml lv st).
Proof.
  intros G wrap wb ml lv st Hw Hm. unfold geoAG.
  change (ds_w_bits (dinitAR_of G wrap wb ml lv st)) with wb.
  change (ds_w_size (dinitAR_of G wrap wb ml lv st)) with (Z.shiftl 1 wb).
  change (ds_hash_bits (dinitAR_of G wrap wb ml lv st)) with (ml + 7).
  change (ds_hash_size (dinitAR_of G wrap wb ml lv st)) with (Z.shiftl 1 (ml + 7)).
  change (ds_lit_bufsize (dinitAR_of G wrap wb ml lv st)) with (Z.shiftl 1 (ml + 6)).
  rewrite !Z.shiftl_1_l. replace (ml + 7 - 1) with (ml + 6) by lia. repeat split; lia.
Qed.

Lemma dinitAR_dsz : forall G wrap wb ml lv st,
  dszAG (dinitAR_of G wrap wb ml lv st) (Z.shiftl 1 wb) (Z.shiftl 1 (ml + 7)) (Z.shiftl 1 (ml + 6)).
Proof. intros. unfold dszAG. repeat split; reflexivity. Qed.

Lemma spreAR_A_cells : forall G po wrap wb ml lv st L h1 h2 h3 h4 h5,
  dsA_cells L (spreAR G po wrap wb ml lv st) h1 h2 h3 h4 h5 =
  [C8 (wz (dl_S L)); C4 (wz INIT_STATE); CB 4 h1;
   C8 (wz (dl_Ab L)); C8 (wz (Z.shiftl 1 (ml + 6) * 4)); C8 (wz (dl_Ab L + po));
   C8 (wz (init_u64 (G 0%N) 40 0)); C4 (wz wrap); CB 4 h2; C8 (wz 0); C8 (wz (init_u64 (G 0%N) 64 0));
   C1 (Z_to_bv 8 8); CB 3 h3;
   C4 (wz (swrap32 (init_u32 (G 0%N) 76 0)));
   C4 (wz (Z.shiftl 1 wb)); C4 (wz wb); C4 (wz (Z.shiftl 1 wb - 1)); CB 4 h4;
   C8 (wz (dl_Aw L)); C8 (wz (init_u64 (G 0%N) 104 0));
   C8 (wz (dl_Ap L)); C8 (wz (dl_Ah L)); C4 (wz (init_u32 (G 0%N) 128 0));
   C4 (wz (Z.shiftl 1 (ml + 7))); C4 (wz (ml + 7)); C4 (wz (Z.shiftl 1 (ml + 7) - 1));
   C4 (wz ((ml + 7 + MIN_MATCH - 1) / MIN_MATCH)); CB 4 h5;
   C8 (wz (swrap64 (init_u64 (G 0%N) 152 0)));
   C4 (wz (init_u32 (G 0%N) 160 0));
   C4 (wz (init_u32 (G 0%N) 164 0));
   C4 (wz (swrap32 (init_u32 (G 0%N) 168 0)));
   C4 (wz (init_u32 (G 0%N) 172 0));
   C4 (wz (init_u32 (G 0%N) 176 0));
   C4 (wz (init_u32 (G 0%N) 180 0));
   C4 (wz (init_u32 (G 0%N) 184 0));
   C4 (wz (init_u32 (G 0%N) 188 0));
   C4 (wz (init_u32 (G 0%N) 192 0)); C4 (wz lv);
   C4 (wz st); C4 (wz (init_u32 (G 0%N) 204 0));
   C4 (wz (swrap32 (init_u32 (G 0%N) 208 0)))].
Proof. intros. reflexivity. Qed.

Lemma spreAR_D_cells : forall G po wrap wb ml lv st L h0 h1 h2 h3 h4,
  dsD_cells L (spreAR G po wrap wb ml lv st) h0 h1 h2 h3 h4 =
  [CB 7 h0; C8 (wz (dl_Ab L + Z.shiftl 1 (ml + 6)));
   C4 (wz (Z.shiftl 1 (ml + 6))); C4 (wz (init_u32 (G 0%N) 5900 0));
   C4 (wz ((Z.shiftl 1 (ml + 6) - 1) * 3)); CB 4 h1;
   C8 (wz (init_u64 (G 0%N) 5912 0));
   C8 (wz (init_u64 (G 0%N) 5920 0));
   C4 (wz (init_u32 (G 0%N) 5928 0));
   C4 (wz (init_u32 (G 0%N) 5932 0));
   C2 (wz (init_u16 (G 0%N) 5936 0)); CB 2 h2;
   C4 (wz (swrap32 (init_u32 (G 0%N) 5940 0)));
   CB 4 h3; C4 (wz 0);   (* 1.4: bi_used + pad *)
   C8 (wz 0);   (* high_water, now at 5952 *)
   CB 4 h4; C4 (wz 0)].   (* 1.4: slid + pad *)
Proof. intros. reflexivity. Qed.

Lemma spreAR_Bi_cells : forall G po wrap wb ml lv st, dsBi_cells (spreAR G po wrap wb ml lv st) = dsBi_cells (s_raw G).
Proof. intros. reflexivity. Qed.
Lemma spreAR_C_cells : forall G po wrap wb ml lv st, dsC_cells (spreAR G po wrap wb ml lv st) = dsC_cells (s_raw G).
Proof. intros. reflexivity. Qed.

Section Bufs.
Variable segs : list Segment.
Lemma spreAR_lt : forall G po wrap wb ml lv st m L, dlt segs m L (s_raw G) -> dlt segs m L (spreAR G po wrap wb ml lv st).
Proof. intros G po wrap wb ml lv st m L H. exact H. Qed.
Lemma spreAR_dt : forall G po wrap wb ml lv st m L, ddt segs m L (s_raw G) -> ddt segs m L (spreAR G po wrap wb ml lv st).
Proof. intros G po wrap wb ml lv st m L H. exact H. Qed.
Lemma spreAR_bt : forall G po wrap wb ml lv st m L, dbt segs m L (s_raw G) -> dbt segs m L (spreAR G po wrap wb ml lv st).
Proof. intros G po wrap wb ml lv st m L H. exact H. Qed.
Lemma spreAR_blc : forall G po wrap wb ml lv st m L, dblc segs m L (s_raw G) -> dblc segs m L (spreAR G po wrap wb ml lv st).
Proof. intros G po wrap wb ml lv st m L H. exact H. Qed.
Lemma spreAR_heap : forall G po wrap wb ml lv st m L, dheap segs m L (s_raw G) -> dheap segs m L (spreAR G po wrap wb ml lv st).
Proof. intros G po wrap wb ml lv st m L H. exact H. Qed.
Lemma spreAR_dep : forall G po wrap wb ml lv st m L, ddep segs m L (s_raw G) -> ddep segs m L (spreAR G po wrap wb ml lv st).
Proof. intros G po wrap wb ml lv st m L H. exact H. Qed.

Lemma spreAR_win : forall G po wrap wb ml lv st m L,
  u8arr segs m (dl_Aw L) (av8 (blk_bytes (G 1%N) (2 * Z.shiftl 1 wb)) (2 * Z.shiftl 1 wb)) -> dwinG segs m L (spreAR G po wrap wb ml lv st).
Proof. intros G po wrap wb ml lv st m L H. exact H. Qed.
Lemma spreAR_prev : forall G po wrap wb ml lv st m L,
  u16arr segs m (dl_Ap L) (av16 (blk_ush (G 2%N) (Z.shiftl 1 wb)) (Z.shiftl 1 wb)) -> dprevG segs m L (spreAR G po wrap wb ml lv st).
Proof. intros G po wrap wb ml lv st m L H. exact H. Qed.
Lemma spreAR_head : forall G po wrap wb ml lv st m L,
  u16arr segs m (dl_Ah L) (av16 (blk_ush (G 3%N) (Z.shiftl 1 (ml + 7))) (Z.shiftl 1 (ml + 7))) -> dheadG segs m L (spreAR G po wrap wb ml lv st).
Proof. intros G po wrap wb ml lv st m L H. exact H. Qed.
Lemma spreAR_pend : forall G po wrap wb ml lv st m L,
  u8arr segs m (dl_Ab L) (av8 (blk_bytes (G 4%N) (Z.shiftl 1 (ml + 6) * 4)) (4 * Z.shiftl 1 (ml + 6))) -> dpendG segs m L (spreAR G po wrap wb ml lv st).
Proof. intros G po wrap wb ml lv st m L H. exact H. Qed.
End Bufs.

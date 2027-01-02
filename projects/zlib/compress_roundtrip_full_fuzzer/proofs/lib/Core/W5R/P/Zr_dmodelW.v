(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d           , Z4 (deflateInit2_ at raw / gzip): W5's deflateInit model (W5R Zr_dmodelS, wrap 1) at any wrap [w],
   generated from Zr_dmodelS by                     The model is generic in the wrap; at w = 1 every definition here
   is Zr_dmodelS's by reflexivity (dinitGW_of_1, spreGW_1). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_dinit_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zr_dmodelS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.RefDeflSafeI5b ubsan_halts.Z.HarnessSmall ubsan_halts.Z.ZApiInst
  ubsan_halts.Z.ZTaint.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition dinitGW_of (w : Z) (G : N -> Z -> Z) (lv st : Z) : deflate_state :=
  dFg 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs w 15 8 lv st 8.

Definition spreGW (w : Z) (G : N -> Z -> Z) (po : Z) (lv st : Z) : deflate_state :=
  set_pending_out (s_fin (S5g 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs w 15 8) lv st 8) po.

Lemma dinitGW_of_1 : forall G lv st, dinitGW_of 1 G lv st = dinitGS_of G lv st.
Proof. reflexivity. Qed.

Lemma spreGW_1 : forall G po lv st, spreGW 1 G po lv st = spreGS G po lv st.
Proof. reflexivity. Qed.

Lemma dinitGW_strategy : forall w G lv st, ds_strategy (dinitGW_of w G lv st) = st.
Proof. reflexivity. Qed.

Lemma dinitGW_level : forall w G lv st, ds_level (dinitGW_of w G lv st) = lv.
Proof. reflexivity. Qed.

Lemma dinitGW_state_eq : forall w G po lv st, LM (tr_init (RK0 (spreGW w G po lv st))) = dinitGW_of w G lv st.
Proof.
  intros w G po lv st. unfold spreGW. rewrite RK0_set_po. unfold dinitGW_of.
  apply (dFg_eq 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs w 15 8 lv st 8).
Qed.

Lemma spreGW_facts : forall w G po lv st,
  deflateStateCheck (spreGW w G po lv st) = false /\ ds_wrap (spreGW w G po lv st) = w /\ ds_level (spreGW w G po lv st) = lv
  /\ ds_w_size (spreGW w G po lv st) = 32768 /\ ds_hash_size (spreGW w G po lv st) = 32768.
Proof. intros w G po lv st. repeat split; reflexivity. Qed.

Lemma spreGW_lens : forall w G po lv st, dlens (spreGW w G po lv st).
Proof. intros w G po lv st. constructor; reflexivity. Qed.

Local Notation wz := (Z_to_bv 64).

Lemma spreGW_A_cells : forall w G po lv st L h1 h2 h3 h4 h5,
  dsA_cells L (spreGW w G po lv st) h1 h2 h3 h4 h5 =
  [C8 (wz (dl_S L)); C4 (wz INIT_STATE); CB 4 h1;
   C8 (wz (dl_Ab L)); C8 (wz 65536); C8 (wz (dl_Ab L + po));
   C8 (wz (init_u64 (G 0%N) 40 0)); C4 (wz w); CB 4 h2; C8 (wz 0); C8 (wz (init_u64 (G 0%N) 64 0));
   C1 (Z_to_bv 8 8); CB 3 h3;
   C4 (wz (swrap32 (init_u32 (G 0%N) 76 0)));
   C4 (wz 32768); C4 (wz 15); C4 (wz 32767); CB 4 h4;
   C8 (wz (dl_Aw L)); C8 (wz (init_u64 (G 0%N) 104 0));
   C8 (wz (dl_Ap L)); C8 (wz (dl_Ah L)); C4 (wz (init_u32 (G 0%N) 128 0));
   C4 (wz 32768); C4 (wz 15); C4 (wz 32767); C4 (wz 5); CB 4 h5;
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

(* 1.4 (             round 4): dsD has two more junk holes (bi_used, slid) and two zero pads around high_water *)
Lemma spreGW_D_cells : forall w G po lv st L h0 h1 h2 h3 h4,
  dsD_cells L (spreGW w G po lv st) h0 h1 h2 h3 h4 =
  [CB 7 h0; C8 (wz (dl_Ab L + 16384));
   C4 (wz 16384); C4 (wz (init_u32 (G 0%N) 5900 0));
   C4 (wz 49149); CB 4 h1;
   C8 (wz (init_u64 (G 0%N) 5912 0));
   C8 (wz (init_u64 (G 0%N) 5920 0));
   C4 (wz (init_u32 (G 0%N) 5928 0));
   C4 (wz (init_u32 (G 0%N) 5932 0));
   C2 (wz (init_u16 (G 0%N) 5936 0)); CB 2 h2;
   C4 (wz (swrap32 (init_u32 (G 0%N) 5940 0)));
   CB 4 h3; C4 (wz 0);
   C8 (wz 0);
   CB 4 h4; C4 (wz 0)].
Proof. intros. reflexivity. Qed.

Lemma spreGW_Bi_cells : forall w G po lv st, dsBi_cells (spreGW w G po lv st) = dsBi_cells (s_raw G).
Proof. intros. reflexivity. Qed.
Lemma spreGW_C_cells : forall w G po lv st, dsC_cells (spreGW w G po lv st) = dsC_cells (s_raw G).
Proof. intros. reflexivity. Qed.
Lemma spreGW_lt : forall w G po lv st m L, dlt m L (s_raw G) -> dlt m L (spreGW w G po lv st).   Proof. intros w G po lv st m L H. exact H. Qed.
Lemma spreGW_dt : forall w G po lv st m L, ddt m L (s_raw G) -> ddt m L (spreGW w G po lv st).   Proof. intros w G po lv st m L H. exact H. Qed.
Lemma spreGW_bt : forall w G po lv st m L, dbt m L (s_raw G) -> dbt m L (spreGW w G po lv st).   Proof. intros w G po lv st m L H. exact H. Qed.
Lemma spreGW_blc : forall w G po lv st m L, dblc m L (s_raw G) -> dblc m L (spreGW w G po lv st). Proof. intros w G po lv st m L H. exact H. Qed.
Lemma spreGW_heap : forall w G po lv st m L, dheap m L (s_raw G) -> dheap m L (spreGW w G po lv st). Proof. intros w G po lv st m L H. exact H. Qed.
Lemma spreGW_dep : forall w G po lv st m L, ddep m L (s_raw G) -> ddep m L (spreGW w G po lv st). Proof. intros w G po lv st m L H. exact H. Qed.

Lemma spreGW_win : forall w G po lv st m L, u8arr psegs m (dl_Aw L) (av8 (blk_bytes (G 1%N) 65536) 65536) -> dwin m L (spreGW w G po lv st).
Proof. intros w G po lv st m L H. exact H. Qed.
Lemma spreGW_prev : forall w G po lv st m L, u16arr psegs m (dl_Ap L) (av16 (blk_ush (G 2%N) 32768) 32768) -> dprev m L (spreGW w G po lv st).
Proof. intros w G po lv st m L H. exact H. Qed.
Lemma spreGW_head : forall w G po lv st m L, u16arr psegs m (dl_Ah L) (av16 (blk_ush (G 3%N) 32768) 32768) -> dhead m L (spreGW w G po lv st).
Proof. intros w G po lv st m L H. exact H. Qed.
Lemma spreGW_pend : forall w G po lv st m L, u8arr psegs m (dl_Ab L) (av8 (blk_bytes (G 4%N) 65536) 65536) -> dpend m L (spreGW w G po lv st).
Proof. intros w G po lv st m L H. exact H. Qed.

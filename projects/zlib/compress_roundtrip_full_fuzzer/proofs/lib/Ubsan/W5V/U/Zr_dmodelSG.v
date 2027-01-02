(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Zr_dmodelSG - the U twin (UBSan round-trip image RtImageU) of plain live                     (md5 of record in the unit table),
    drafted by                           r2            (          s3   , step 2): imports to the U kits; the
    deflate() register file is the s3-free [deflR3] (W5V/U/Z_defl_kitG3; s2, s5 .. s8 fixed as in W5V);
    image proofs stubbed; addresses and U-only premises by hand from the GzUW donor (w5u/guw1, RT
    addresses).  NEW. *)

(** * W5R.P.Zr_dmodelSG — W5's deflateInit model at every deflateInit2 geometry (mmap-port,           ; geometry
      pin,                  (b); beside Zr_dmodelS, which fixes wrap 1, windowBits 15, memLevel 8)

    The model (RefDeflSafeI5b.dFg / S5g / s_fin) already takes the wrap, the window bits and the memory level;
    Zr_dmodelS fixes them to (1, 15, 8).  Here they are parameters ([dinitGSG_of], [spreGSG]); at (1, 15, 8) every
    definition is Zr_dmodelS's by reflexivity ([dinitGSG_old], [spreGSG_old]).  The cell lemmas carry the sizes as
    the model computes them ([Z.shiftl 1 wb], [Z.shiftl 1 (ml + 7)], [Z.shiftl 1 (ml + 6)]); [spreGSG_geo] /
    [spreGSG_dsz] / [dinitGSG_geo] / [dinitGSG_dsz] give Z_drepG's geometry facts at 9 <= wb <= 15, 1 <= ml <= 9.
    NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_dinit_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zr_dmodelS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.RefDeflSafeI5b ubsan_halts.Z.HarnessSmall ubsan_halts.Z.ZApiInst
  ubsan_halts.Z.ZTaint.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition dinitGSG_of (G : N -> Z -> Z) (wrap wb ml lv st : Z) : deflate_state :=
  dFg 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs wrap wb ml lv st 8.

Definition spreGSG (G : N -> Z -> Z) (po : Z) (wrap wb ml lv st : Z) : deflate_state :=
  set_pending_out (s_fin (S5g 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs wrap wb ml) lv st 8) po.

Lemma dinitGSG_old : forall G lv st, dinitGSG_of G 1 15 8 lv st = dinitGS_of G lv st.
Proof. reflexivity. Qed.

Lemma spreGSG_old : forall G po lv st, spreGSG G po 1 15 8 lv st = spreGS G po lv st.
Proof. reflexivity. Qed.

Lemma dinitGSG_state_eq : forall G po wrap wb ml lv st,
  LM (tr_init (RK0 (spreGSG G po wrap wb ml lv st))) = dinitGSG_of G wrap wb ml lv st.
Proof.
  intros G po wrap wb ml lv st. unfold spreGSG. rewrite RK0_set_po. unfold dinitGSG_of.
  apply (dFg_eq 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs wrap wb ml lv st 8).
Qed.

Lemma spreGSG_facts : forall G po wrap wb ml lv st,
  deflateStateCheck (spreGSG G po wrap wb ml lv st) = false /\ ds_wrap (spreGSG G po wrap wb ml lv st) = wrap
  /\ ds_level (spreGSG G po wrap wb ml lv st) = lv
  /\ ds_w_size (spreGSG G po wrap wb ml lv st) = Z.shiftl 1 wb
  /\ ds_hash_size (spreGSG G po wrap wb ml lv st) = Z.shiftl 1 (ml + 7)
  /\ ds_lit_bufsize (spreGSG G po wrap wb ml lv st) = Z.shiftl 1 (ml + 6).
Proof. intros. repeat split; reflexivity. Qed.

Lemma spreGSG_lens : forall G po wrap wb ml lv st, dlensG (spreGSG G po wrap wb ml lv st).
Proof.
  intros G po wrap wb ml lv st. constructor; try reflexivity.
  transitivity (Z.shiftl 1 (ml + 6) * 4); [reflexivity|]. transitivity (4 * Z.shiftl 1 (ml + 6)); [lia| reflexivity].
Qed.

Lemma spreGSG_geo : forall G po wrap wb ml lv st, 9 <= wb <= 15 -> 1 <= ml <= 9 -> geoG (spreGSG G po wrap wb ml lv st).
Proof.
  intros G po wrap wb ml lv st Hw Hm. unfold geoG.
  change (ds_w_bits (spreGSG G po wrap wb ml lv st)) with wb.
  change (ds_w_size (spreGSG G po wrap wb ml lv st)) with (Z.shiftl 1 wb).
  change (ds_hash_bits (spreGSG G po wrap wb ml lv st)) with (ml + 7).
  change (ds_hash_size (spreGSG G po wrap wb ml lv st)) with (Z.shiftl 1 (ml + 7)).
  change (ds_lit_bufsize (spreGSG G po wrap wb ml lv st)) with (Z.shiftl 1 (ml + 6)).
  rewrite !Z.shiftl_1_l. replace (ml + 7 - 1) with (ml + 6) by lia. repeat split; lia.
Qed.

Lemma spreGSG_dsz : forall G po wrap wb ml lv st,
  dszG (spreGSG G po wrap wb ml lv st) (2 ^ wb) (2 ^ (ml + 7)) (2 ^ (ml + 6)).
Proof.
  intros. unfold dszG.
  change (ds_w_size (spreGSG G po wrap wb ml lv st)) with (Z.shiftl 1 wb).
  change (ds_hash_size (spreGSG G po wrap wb ml lv st)) with (Z.shiftl 1 (ml + 7)).
  change (ds_lit_bufsize (spreGSG G po wrap wb ml lv st)) with (Z.shiftl 1 (ml + 6)).
  rewrite !Z.shiftl_1_l. repeat split; reflexivity.
Qed.

Lemma dinitGSG_geo : forall G wrap wb ml lv st, 9 <= wb <= 15 -> 1 <= ml <= 9 -> geoG (dinitGSG_of G wrap wb ml lv st).
Proof.
  intros G wrap wb ml lv st Hw Hm. unfold geoG.
  change (ds_w_bits (dinitGSG_of G wrap wb ml lv st)) with wb.
  change (ds_w_size (dinitGSG_of G wrap wb ml lv st)) with (Z.shiftl 1 wb).
  change (ds_hash_bits (dinitGSG_of G wrap wb ml lv st)) with (ml + 7).
  change (ds_hash_size (dinitGSG_of G wrap wb ml lv st)) with (Z.shiftl 1 (ml + 7)).
  change (ds_lit_bufsize (dinitGSG_of G wrap wb ml lv st)) with (Z.shiftl 1 (ml + 6)).
  rewrite !Z.shiftl_1_l. replace (ml + 7 - 1) with (ml + 6) by lia. repeat split; lia.
Qed.

Lemma dinitGSG_dsz : forall G wrap wb ml lv st,
  dszG (dinitGSG_of G wrap wb ml lv st) (2 ^ wb) (2 ^ (ml + 7)) (2 ^ (ml + 6)).
Proof.
  intros. unfold dszG.
  change (ds_w_size (dinitGSG_of G wrap wb ml lv st)) with (Z.shiftl 1 wb).
  change (ds_hash_size (dinitGSG_of G wrap wb ml lv st)) with (Z.shiftl 1 (ml + 7)).
  change (ds_lit_bufsize (dinitGSG_of G wrap wb ml lv st)) with (Z.shiftl 1 (ml + 6)).
  rewrite !Z.shiftl_1_l. repeat split; reflexivity.
Qed.

Local Notation wz := (Z_to_bv 64).

Lemma spreGSG_A_cells : forall G po wrap wb ml lv st L h1 h2 h3 h4 h5,
  dsA_cells L (spreGSG G po wrap wb ml lv st) h1 h2 h3 h4 h5 =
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

(* 1.4 (             round 4): dsD has two more junk holes (bi_used, slid) and two zero pads around high_water *)
Lemma spreGSG_D_cells : forall G po wrap wb ml lv st L h0 h1 h2 h3 h4,
  dsD_cells L (spreGSG G po wrap wb ml lv st) h0 h1 h2 h3 h4 =
  [CB 7 h0; C8 (wz (dl_Ab L + Z.shiftl 1 (ml + 6)));
   C4 (wz (Z.shiftl 1 (ml + 6))); C4 (wz (init_u32 (G 0%N) 5900 0));
   C4 (wz ((Z.shiftl 1 (ml + 6) - 1) * 3)); CB 4 h1;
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

Lemma spreGSG_Bi_cells : forall G po wrap wb ml lv st, dsBi_cells (spreGSG G po wrap wb ml lv st) = dsBi_cells (s_raw G).
Proof. intros. reflexivity. Qed.
Lemma spreGSG_C_cells : forall G po wrap wb ml lv st, dsC_cells (spreGSG G po wrap wb ml lv st) = dsC_cells (s_raw G).
Proof. intros. reflexivity. Qed.
Lemma spreGSG_lt : forall G po wrap wb ml lv st m L, dlt m L (s_raw G) -> dlt m L (spreGSG G po wrap wb ml lv st).
Proof. intros G po wrap wb ml lv st m L H. exact H. Qed.
Lemma spreGSG_dt : forall G po wrap wb ml lv st m L, ddt m L (s_raw G) -> ddt m L (spreGSG G po wrap wb ml lv st).
Proof. intros G po wrap wb ml lv st m L H. exact H. Qed.
Lemma spreGSG_bt : forall G po wrap wb ml lv st m L, dbt m L (s_raw G) -> dbt m L (spreGSG G po wrap wb ml lv st).
Proof. intros G po wrap wb ml lv st m L H. exact H. Qed.
Lemma spreGSG_blc : forall G po wrap wb ml lv st m L, dblc m L (s_raw G) -> dblc m L (spreGSG G po wrap wb ml lv st).
Proof. intros G po wrap wb ml lv st m L H. exact H. Qed.
Lemma spreGSG_heap : forall G po wrap wb ml lv st m L, dheap m L (s_raw G) -> dheap m L (spreGSG G po wrap wb ml lv st).
Proof. intros G po wrap wb ml lv st m L H. exact H. Qed.
Lemma spreGSG_dep : forall G po wrap wb ml lv st m L, ddep m L (s_raw G) -> ddep m L (spreGSG G po wrap wb ml lv st).
Proof. intros G po wrap wb ml lv st m L H. exact H. Qed.

Lemma spreGSG_win : forall G po wrap wb ml lv st m L,
  u8arr usegs m (dl_Aw L) (av8 (blk_bytes (G 1%N) (2 * Z.shiftl 1 wb)) (2 * Z.shiftl 1 wb)) -> dwinG m L (spreGSG G po wrap wb ml lv st).
Proof. intros G po wrap wb ml lv st m L H. exact H. Qed.
Lemma spreGSG_prev : forall G po wrap wb ml lv st m L,
  u16arr usegs m (dl_Ap L) (av16 (blk_ush (G 2%N) (Z.shiftl 1 wb)) (Z.shiftl 1 wb)) -> dprevG m L (spreGSG G po wrap wb ml lv st).
Proof. intros G po wrap wb ml lv st m L H. exact H. Qed.
Lemma spreGSG_head : forall G po wrap wb ml lv st m L,
  u16arr usegs m (dl_Ah L) (av16 (blk_ush (G 3%N) (Z.shiftl 1 (ml + 7))) (Z.shiftl 1 (ml + 7))) -> dheadG m L (spreGSG G po wrap wb ml lv st).
Proof. intros G po wrap wb ml lv st m L H. exact H. Qed.
Lemma spreGSG_pend : forall G po wrap wb ml lv st m L,
  u8arr usegs m (dl_Ab L) (av8 (blk_bytes (G 4%N) (Z.shiftl 1 (ml + 6) * 4)) (4 * Z.shiftl 1 (ml + 6))) -> dpendG m L (spreGSG G po wrap wb ml lv st).
Proof. intros G po wrap wb ml lv st m L H. exact H. Qed.

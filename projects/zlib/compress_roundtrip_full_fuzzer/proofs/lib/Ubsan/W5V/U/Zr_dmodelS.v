(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Zr_dmodelS - the U twin (UBSan round-trip image RtImageU) of plain live                    (md5 of record in the unit table),
    drafted by                           r2            (          s3   , step 2): imports to the U kits; the
    deflate() register file is the s3-free [deflR3] (W5V/U/Z_defl_kitG3; s2, s5 .. s8 fixed as in W5V);
    image proofs stubbed; addresses and U-only premises by hand from the GzUW donor (w5u/guw1, RT
    addresses).  NEW. *)

(* unit-d           , W5 §1 / Z2: W5's deflateInit model (W5R Zg_dinit_modelG, strategy 0) at any strategy [st].
   The model (RefDeflSafeI5b.dFg / s_fin) is already generic in the strategy; only Zg_dinit_modelG's three uses fix
   it to 0. At st = 0 every definition here is Zg_dinit_modelG's by reflexivity (dinitGS_of_0, spreGS_0). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_dinit_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.RefDeflSafeI5b ubsan_halts.Z.HarnessSmall ubsan_halts.Z.ZApiInst
  ubsan_halts.Z.ZTaint.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition dinitGS_of (G : N -> Z -> Z) (lv st : Z) : deflate_state :=
  dFg 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs 1 15 8 lv st 8.

Definition spreGS (G : N -> Z -> Z) (po : Z) (lv st : Z) : deflate_state :=
  set_pending_out (s_fin (S5g 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs 1 15 8) lv st 8) po.

Lemma dinitGS_of_0 : forall G lv, dinitGS_of G lv 0 = dinitG_of G lv.
Proof. reflexivity. Qed.

Lemma spreGS_0 : forall G po lv, spreGS G po lv 0 = spreG G po lv.
Proof. reflexivity. Qed.

Lemma dinitGS_strategy : forall G lv st, ds_strategy (dinitGS_of G lv st) = st.
Proof. reflexivity. Qed.

Lemma dinitGS_level : forall G lv st, ds_level (dinitGS_of G lv st) = lv.
Proof. reflexivity. Qed.

Lemma dinitGS_state_eq : forall G po lv st, LM (tr_init (RK0 (spreGS G po lv st))) = dinitGS_of G lv st.
Proof.
  intros G po lv st. unfold spreGS. rewrite RK0_set_po. unfold dinitGS_of.
  apply (dFg_eq 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs 1 15 8 lv st 8).
Qed.

Lemma spreGS_facts : forall G po lv st,
  deflateStateCheck (spreGS G po lv st) = false /\ ds_wrap (spreGS G po lv st) = 1 /\ ds_level (spreGS G po lv st) = lv
  /\ ds_w_size (spreGS G po lv st) = 32768 /\ ds_hash_size (spreGS G po lv st) = 32768.
Proof. intros G po lv st. repeat split; reflexivity. Qed.

Lemma spreGS_lens : forall G po lv st, dlens (spreGS G po lv st).
Proof. intros G po lv st. constructor; reflexivity. Qed.

Local Notation wz := (Z_to_bv 64).

Lemma spreGS_A_cells : forall G po lv st L h1 h2 h3 h4 h5,
  dsA_cells L (spreGS G po lv st) h1 h2 h3 h4 h5 =
  [C8 (wz (dl_S L)); C4 (wz INIT_STATE); CB 4 h1;
   C8 (wz (dl_Ab L)); C8 (wz 65536); C8 (wz (dl_Ab L + po));
   C8 (wz (init_u64 (G 0%N) 40 0)); C4 (wz 1); CB 4 h2; C8 (wz 0); C8 (wz (init_u64 (G 0%N) 64 0));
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
Lemma spreGS_D_cells : forall G po lv st L h0 h1 h2 h3 h4,
  dsD_cells L (spreGS G po lv st) h0 h1 h2 h3 h4 =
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

Lemma spreGS_Bi_cells : forall G po lv st, dsBi_cells (spreGS G po lv st) = dsBi_cells (s_raw G).
Proof. intros. reflexivity. Qed.
Lemma spreGS_C_cells : forall G po lv st, dsC_cells (spreGS G po lv st) = dsC_cells (s_raw G).
Proof. intros. reflexivity. Qed.
Lemma spreGS_lt : forall G po lv st m L, dlt m L (s_raw G) -> dlt m L (spreGS G po lv st).   Proof. intros G po lv st m L H. exact H. Qed.
Lemma spreGS_dt : forall G po lv st m L, ddt m L (s_raw G) -> ddt m L (spreGS G po lv st).   Proof. intros G po lv st m L H. exact H. Qed.
Lemma spreGS_bt : forall G po lv st m L, dbt m L (s_raw G) -> dbt m L (spreGS G po lv st).   Proof. intros G po lv st m L H. exact H. Qed.
Lemma spreGS_blc : forall G po lv st m L, dblc m L (s_raw G) -> dblc m L (spreGS G po lv st). Proof. intros G po lv st m L H. exact H. Qed.
Lemma spreGS_heap : forall G po lv st m L, dheap m L (s_raw G) -> dheap m L (spreGS G po lv st). Proof. intros G po lv st m L H. exact H. Qed.
Lemma spreGS_dep : forall G po lv st m L, ddep m L (s_raw G) -> ddep m L (spreGS G po lv st). Proof. intros G po lv st m L H. exact H. Qed.

Lemma spreGS_win : forall G po lv st m L, u8arr usegs m (dl_Aw L) (av8 (blk_bytes (G 1%N) 65536) 65536) -> dwin m L (spreGS G po lv st).
Proof. intros G po lv st m L H. exact H. Qed.
Lemma spreGS_prev : forall G po lv st m L, u16arr usegs m (dl_Ap L) (av16 (blk_ush (G 2%N) 32768) 32768) -> dprev m L (spreGS G po lv st).
Proof. intros G po lv st m L H. exact H. Qed.
Lemma spreGS_head : forall G po lv st m L, u16arr usegs m (dl_Ah L) (av16 (blk_ush (G 3%N) 32768) 32768) -> dhead m L (spreGS G po lv st).
Proof. intros G po lv st m L H. exact H. Qed.
Lemma spreGS_pend : forall G po lv st m L, u8arr usegs m (dl_Ab L) (av8 (blk_bytes (G 4%N) 65536) 65536) -> dpend m L (spreGS G po lv st).
Proof. intros G po lv st m L H. exact H. Qed.

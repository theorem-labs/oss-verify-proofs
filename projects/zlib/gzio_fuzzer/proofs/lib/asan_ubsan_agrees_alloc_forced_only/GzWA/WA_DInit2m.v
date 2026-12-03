(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_dinit_modelG.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 23 of its 68 lines of code are new or changed and 37 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzWA/WA_DInit2m.v of this fuzz target, with its module paths changed. *)
(** * GzWA.WA_DInit2m: deflateInit2_'s model state at wrap 2 and any strategy

    P.Zg_dinit_modelG's [spreG] / [dinitG_of] fix wrap 1 and strategy 0 (compress's deflateInit_).  gz_init calls
    deflateInit2_ at windowBits 31 (wrap 2) with its strategy, so here are the same states with wrap 2 and strategy
    [st] ([spreG2]: just before deflateReset; [dinitG2_of]: after it), and the same reflexivity facts. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_dinit_model Zg_dinit_modelG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib RefDeflSafeI5b HarnessSmall ZApiInst ZTaint.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition dinitG2_of (G : N -> Z -> Z) (lv st : Z) : deflate_state :=
  dFg 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs 2 15 8 lv st 8.

Definition spreG2 (G : N -> Z -> Z) (po : Z) (lv st : Z) : deflate_state :=
  set_pending_out (s_fin (S5g 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs 2 15 8) lv st 8) po.

Lemma dinitG2_state_eq : forall G po lv st, LM (tr_init (RK0 (spreG2 G po lv st))) = dinitG2_of G lv st.
Proof.
  intros G po lv st. unfold spreG2. rewrite RK0_set_po. unfold dinitG2_of.
  apply (dFg_eq 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs 2 15 8 lv st 8).
Qed.

Lemma spreG2_facts : forall G po lv st,
  deflateStateCheck (spreG2 G po lv st) = false /\ ds_wrap (spreG2 G po lv st) = 2 /\ ds_level (spreG2 G po lv st) = lv
  /\ ds_w_size (spreG2 G po lv st) = 32768 /\ ds_hash_size (spreG2 G po lv st) = 32768.
Proof. intros G po lv st. repeat split; reflexivity. Qed.

Lemma spreG2_lens : forall G po lv st, dlens (spreG2 G po lv st).
Proof. intros G po lv st. constructor; reflexivity. Qed.

Lemma spreG2_A_cells : forall G po lv st L h1 h2 h3 h4 h5,
  dsA_cells L (spreG2 G po lv st) h1 h2 h3 h4 h5 =
  [C8 (wz (dl_S L)); C4 (wz INIT_STATE); CB 4 h1;
   C8 (wz (dl_Ab L)); C8 (wz 65536); C8 (wz (dl_Ab L + po));
   C8 (wz (init_u64 (G 0%N) 40 0)); C4 (wz 2); CB 4 h2; C8 (wz 0); C8 (wz (init_u64 (G 0%N) 64 0));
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

(* 1.4: dsD's tail adds bi_used (junk h3) and slid (junk h4), each followed by a zero pad (P/Z_drep) *)
Lemma spreG2_D_cells : forall G po lv st L h0 h1 h2 h3 h4,
  dsD_cells L (spreG2 G po lv st) h0 h1 h2 h3 h4 =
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

Lemma spreG2_Bi_cells : forall G po lv st, dsBi_cells (spreG2 G po lv st) = dsBi_cells (s_raw G).
Proof. intros. reflexivity. Qed.
Lemma spreG2_C_cells : forall G po lv st, dsC_cells (spreG2 G po lv st) = dsC_cells (s_raw G).
Proof. intros. reflexivity. Qed.

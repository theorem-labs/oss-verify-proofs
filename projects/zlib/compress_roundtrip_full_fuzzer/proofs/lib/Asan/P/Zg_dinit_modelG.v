(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [comment removed for export] *)
(* 1.4 (                       ): from the w14a10rw U131 copy (md5                                 ). spreG_D_cells
   follows the 1.4 P/Z_drep dsD_cells (            's v9a RT14): after bi_valid the tail is bi_used (junk h3) + a zero
   pad, high_water (0, as deflateInit2_ sets it), slid (junk h4) + a zero pad; the state is 5968 bytes. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Asan.P.Z_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.RefDeflSafeI5b ubsan_halts.Z.HarnessSmall ubsan_halts.Z.ZApiInst
  ubsan_halts.Z.ZTaint.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition dinitG_of (G : N -> Z -> Z) (lv : Z) : deflate_state :=
  dFg 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs 1 15 8 lv 0 8.

Definition zsG : zstrm := mkZS 0 0 1 2 MSG_NULL.

Definition spreG (G : N -> Z -> Z) (po : Z) (lv : Z) : deflate_state :=
  set_pending_out (s_fin (S5g 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs 1 15 8) lv 0 8) po.

Lemma dinitG_state_eq : forall G po lv, LM (tr_init (RK0 (spreG G po lv))) = dinitG_of G lv.
Proof.
  intros G po lv. unfold spreG. rewrite RK0_set_po. unfold dinitG_of.
  apply (dFg_eq 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs 1 15 8 lv 0 8).
Qed.

Lemma spreG_facts : forall G po lv,
  deflateStateCheck (spreG G po lv) = false /\ ds_wrap (spreG G po lv) = 1 /\ ds_level (spreG G po lv) = lv
  /\ ds_w_size (spreG G po lv) = 32768 /\ ds_hash_size (spreG G po lv) = 32768.
Proof. intros G po lv. repeat split; reflexivity. Qed.

Lemma spreG_lens : forall G po lv, dlens (spreG G po lv).
Proof. intros G po lv. constructor; reflexivity. Qed.

Local Notation wz := (Z_to_bv 64).

Lemma spreG_A_cells : forall G po lv L h1 h2 h3 h4 h5,
  dsA_cells L (spreG G po lv) h1 h2 h3 h4 h5 =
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
   C4 (wz 0); C4 (wz (init_u32 (G 0%N) 204 0));
   C4 (wz (swrap32 (init_u32 (G 0%N) 208 0)))].
Proof. intros. reflexivity. Qed.

Lemma spreG_D_cells : forall G po lv L h0 h1 h2 h3 h4,
  dsD_cells L (spreG G po lv) h0 h1 h2 h3 h4 =
  [CB 7 h0; C8 (wz (dl_Ab L + 16384));
   C4 (wz 16384); C4 (wz (init_u32 (G 0%N) 5900 0));
   C4 (wz 49149); CB 4 h1;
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

Lemma spreG_Bi_cells : forall G po lv, dsBi_cells (spreG G po lv) = dsBi_cells (s_raw G).
Proof. intros. reflexivity. Qed.
Lemma spreG_C_cells : forall G po lv, dsC_cells (spreG G po lv) = dsC_cells (s_raw G).
Proof. intros. reflexivity. Qed.


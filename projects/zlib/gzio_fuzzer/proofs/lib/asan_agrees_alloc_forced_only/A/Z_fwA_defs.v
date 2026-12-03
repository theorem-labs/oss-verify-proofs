(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Zg_adler32_loops.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 48 of its 60 lines of code are new or changed and 366 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Z_fwA_defs.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_fw_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit Zlib_iface ZG_dview ZG_drep ZA_kit ZA_env Z_dimgA ZG_dkit Z_defl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition FW_HEAD : Z := 0x8cfd8.
Definition FW_SLIDE : Z := 0x8d048.
Definition FW_SLIDE_RA : Z := 0x8d06c.
Definition FW_SH1 : Z := 0x8d140.
Definition FW_SH1X : Z := 0x8d18c.
Definition FW_SH2 : Z := 0x8d1b4.
(* the second slide loop exits to 0x8d260, a NEW block (s->slid = 1: `ld a0,48(sp); ...; li a1,1;
   sw a1,0(a0)`) before the 1.3.1 continuation at 0x8d27c *)
Definition FW_SH2X : Z := 0x8d200.
Definition FW_READ : Z := 0x8d220.
Definition FW_READ_RA : Z := 0x8d2cc.
Definition FW_ADLER_RA : Z := 0x8d338.
Definition FW_RCNT : Z := 0x8d384.
Definition FW_TAIL : Z := 0x8d3c4.
Definition FW_COND : Z := 0x8d608.
(* 1.4 (g6): fill_window + 0x920, its graded-1.3.1 offset (the stale 0x8cd80 is deflateReset + 0x338 at 1.4). *)
Definition FW_HIGH : Z := 0x8d7ac.
Definition FW_HIGHB : Z := 0x8d848.
Definition FW_MSA_RA : Z := 0x8d834.
Definition FW_MSB_RA : Z := 0x8d884.
Definition FW_HWST : Z := 0x8d840.
Definition FW_EPI : Z := 0x8d8a4.

(* the frame now starts with these slots. The three low-bit values move 8 / 16 / 24 -> 0 / 8 / 16, and
   s + 180 / 140 / 144 move 32 / 40 / 48 -> 24 / 32 / 40. Slot 48 is NEW, s + 5960 (&s->slid). Slot 0 is no longer junk,
   so the texts' `CB 8 j0 :: fwA_slots ..` becomes `fwA_slots ..`. The total size is unchanged. *)
Definition fwA_slots (L : dlay) (v8 v16 v24 : word) : list cell :=
  let s := dl_As L in
  [C8 v8; C8 v16; C8 v24;
   C8 (wz (s + 180)); C8 (wz (s + 140)); C8 (wz (s + 144)); C8 (wz (s + 5960)); C8 (wz (s + 132)); C8 (wz (s + 152)); C8 (wz (s + 176)); C8 (wz s); C8 (wz (s + 80));
   C8 (wz (Z.shiftr (s + 96) 3 + SHB)); C8 (wz 32506); C8 (wz 32768); C8 (wz (Z.shiftr (s + 104) 3 + SHB)); C8 (wz (s + 104));
   C8 (wz (Z.shiftr (s + 80) 3 + SHB)); C8 (wz (Z.shiftr (s + 180) 3 + SHB)); C8 (wz (s + 112)); C8 (wz (s + 120));
   C8 (wz (Z.shiftr s 3 + SHB)); C8 (wz (s + 96)); C8 (wz (Z.shiftr (s + 5932) 3)); C8 (wz (Z.shiftr (s + 112) 3)); C8 (wz (Z.shiftr (s + 120) 3));
   C8 (wz (Z.shiftr (s + 172) 3 + SHB))].

Definition fwA_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition FWM (L : dlay) (inp : list Z) (fr : list cell) (sp lo : Z) (X : deflate_state) (m : mem) : Prop :=
  DREP haI asegs m L X /\ din asegs m L inp /\ rw_cells asegs m (sp + -320) fr /\ stk asegs m lo (sp + -320) /\ zsh asegs m (dl_S L) 14 /\ mem_inv asegs m.

Lemma fwA_wclient : forall (RT : rt_sig) (Σ : rts RT) L lo sp,
  (forall c, In c (dchunks L) -> In c (rt_live RT Σ)) ->
  (shome (rt_live RT Σ) (rt_frames RT Σ) (dchunks L) (dl_S L)) ->
  sp <= USTACK_TOP ->
  wclient (fw_W L lo sp) (rt_live RT Σ) (rt_frames RT Σ) lo.
Proof.
  intros RT Σ L lo sp LV HOME TOP lo' hi' x Hin Hx. unfold fw_W in Hin.
  destruct Hin as [E|[E|[E|[E|[E|[E|[]]]]]]]; inversion E; subst lo' hi'.
  - left. lia.
  - home_ac.
  - right; right; left. exists (dl_As L), 5968. split; [apply LV; do 4 right; left; reflexivity| lia].
  - right; right; left. exists (dl_Aw L), 65536. split; [apply LV; do 3 right; left; reflexivity| lia].
  - right; right; left. exists (dl_Ap L), 65536. split; [apply LV; do 2 right; left; reflexivity| lia].
  - right; right; left. exists (dl_Ah L), 65536. split; [apply LV; right; left; reflexivity| lia].
Qed.

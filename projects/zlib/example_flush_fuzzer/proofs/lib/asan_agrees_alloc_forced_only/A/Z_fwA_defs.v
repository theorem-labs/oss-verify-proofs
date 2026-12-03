(* reloc-zl14c fa6b655ff817afd660030b6335582456 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* reloc_lits: moved to the unpatched link (asan) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_fw_model.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz FillWinModel.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit Zlib_iface ZG_dview ZG_drep ZA_kit ZA_env Z_dimgA ZG_dkit Z_defl_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition FW_HEAD : Z := 0x867e4.
Definition FW_SLIDE : Z := 0x86854.
Definition FW_SLIDE_RA : Z := 0x86878.
Definition FW_SH1 : Z := 0x8694c.
Definition FW_SH1X : Z := 0x86998.
Definition FW_SH2 : Z := 0x869c0.
Definition FW_SH2X : Z := 0x86a0c.
Definition FW_READ : Z := 0x86a2c.
Definition FW_READ_RA : Z := 0x86ad8.
Definition FW_ADLER_RA : Z := 0x86b44.
Definition FW_RCNT : Z := 0x86b90.
Definition FW_TAIL : Z := 0x86bd0.
Definition FW_COND : Z := 0x86e14.
Definition FW_HIGH : Z := 0x86fb8.
Definition FW_HIGHB : Z := 0x87054.
Definition FW_MSA_RA : Z := 0x87040.
Definition FW_MSB_RA : Z := 0x87090.
Definition FW_HWST : Z := 0x8704c.
Definition FW_EPI : Z := 0x870b0.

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
  (exists f k, In (f, k) (rt_frames RT Σ) /\ f <= dl_S L /\ dl_S L + 112 <= f + fs_size k - 8) ->
  sp <= USTACK_TOP ->
  wclient (fw_W L lo sp) (rt_live RT Σ) (rt_frames RT Σ) lo.
Proof.
  intros RT Σ L lo sp LV (f & k & INf & F1 & F2) TOP lo' hi' x Hin Hx. unfold fw_W in Hin.
  destruct Hin as [E|[E|[E|[E|[E|[E|[]]]]]]]; inversion E; subst lo' hi'.
  - left. lia.
  - right; right; right; left. exists f, k. split; [exact INf| lia].
  - right; right; left. exists (dl_As L), 5968. split; [apply LV; do 4 right; left; reflexivity| lia].
  - right; right; left. exists (dl_Aw L), 65536. split; [apply LV; do 3 right; left; reflexivity| lia].
  - right; right; left. exists (dl_Ap L), 65536. split; [apply LV; do 2 right; left; reflexivity| lia].
  - right; right; left. exists (dl_Ah L), 65536. split; [apply LV; right; left; reflexivity| lia].
Qed.

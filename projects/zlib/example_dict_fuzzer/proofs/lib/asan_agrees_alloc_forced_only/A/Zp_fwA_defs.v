(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Zp_defl_iface Zp_fw_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz FillWinModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit Zlib_iface ZG_dview ZGp_drep ZA_kit ZAp_env Zp_dimgA ZGp_dkit Zp_defl_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition FW_HEAD : Z := 0x875e0.
Definition FW_SLIDE : Z := 0x87650.
Definition FW_SLIDE_RA : Z := 0x87674.
Definition FW_SH1 : Z := 0x87748.
Definition FW_SH1X : Z := 0x87794.
Definition FW_SH2 : Z := 0x877bc.
Definition FW_SH2X : Z := 0x87808.
Definition FW_READ : Z := 0x87828.
Definition FW_READ_RA : Z := 0x878d4.
Definition FW_ADLER_RA : Z := 0x87940.
Definition FW_RCNT : Z := 0x8798c.
Definition FW_TAIL : Z := 0x879cc.
Definition FW_COND : Z := 0x87c10.
Definition FW_HIGH : Z := 0x87db4.
Definition FW_HIGHB : Z := 0x87e50.
Definition FW_MSA_RA : Z := 0x87e3c.
Definition FW_MSB_RA : Z := 0x87e8c.
Definition FW_HWST : Z := 0x87e48.
Definition FW_EPI : Z := 0x87eac.

Definition fwA_slots (L : dlay) (v8 v16 v24 : word) : list cell :=
  let s := dl_As L in
  [C8 v8; C8 v16; C8 v24;
   C8 (wz (s + 180)); C8 (wz (s + 140)); C8 (wz (s + 144)); C8 (wz (s + 5960)); C8 (wz (s + 132)); C8 (wz (s + 152)); C8 (wz (s + 176)); C8 (wz s); C8 (wz (s + 80));
   C8 (wz (Z.shiftr (s + 96) 3 + SHB)); C8 (wz (dl_ws L - 262)); C8 (wz (dl_ws L)); C8 (wz (Z.shiftr (s + 104) 3 + SHB)); C8 (wz (s + 104));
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
  - right; right; left. exists (dl_Aw L), (2 * dl_ws L). split; [apply LV; do 3 right; left; reflexivity| lia].
  - right; right; left. exists (dl_Ap L), (2 * dl_ws L). split; [apply LV; do 2 right; left; reflexivity| lia].
  - right; right; left. exists (dl_Ah L), (2 * dl_hs L). split; [apply LV; right; left; reflexivity| lia].
Qed.

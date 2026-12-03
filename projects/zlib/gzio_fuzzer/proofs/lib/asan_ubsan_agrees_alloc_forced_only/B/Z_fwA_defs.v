(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Zg_adler32_loops.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 48 of its 60 lines of code are new or changed and 366 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_fwA_defs.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_fw_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs D_kit Zlib_iface ZA_kit ZA_env Z_dimgA Z_defl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition FW_HEAD : Z := 0x9c9fc.
Definition FW_SLIDE : Z := 0x9ca64.
Definition FW_SLIDE_RA : Z := 0x9cab0.
Definition FW_SH1 : Z := 0x9cbac.
Definition FW_SH1X : Z := 0x9cbfc.
Definition FW_SH2 : Z := 0x9cc3c.
Definition FW_SH2X : Z := 0x9cc8c.
Definition FW_READ : Z := 0x9ccb4.
Definition FW_READBUF : Z := 0xa4d78.
Definition FW_READ_RA : Z := 0x9cd58.
Definition FW_TAIL : Z := 0x9cd8c.
Definition FW_COND : Z := 0x9d024.
Definition FW_HIGH : Z := 0x9d1c4. (* 1.4: `add s3,s3,20` (high_water 5952 = 5932 + 20; 1.3.1 `add s3,s3,12`) *)
Definition FW_HIGHB : Z := 0x9d270.
Definition FW_MSA_RA : Z := 0x9d25c.
Definition FW_MSB_RA : Z := 0x9d2c4.
Definition FW_HWST : Z := 0x9d268.
Definition FW_EPI : Z := 0x9d2e4.
Definition FW_TRAP : Z := 0x9d324.

Definition fwA_slots (L : dlay) (v8 v16 v24 : word) (c72 : cell) : list cell :=
  let s := dl_As L in
  [C8 v8; C8 v16; C8 v24;
   C8 (wz (s + 140)); C8 (wz (s + 144)); C8 (wz (s + 5960)); C8 (wz (s + 132)); C8 (wz (s + 176)); C8 (wz (s + 152)); c72;
   C8 (wz 32506); C8 (wz (Z.shiftr (s + 104) 3 + SHB)); C8 (wz (s + 104)); C8 (wz (s + 172)); C8 (wz 32768);
   C8 (wz (Z.shiftr (s + 80) 3 + SHB)); C8 (wz (s + 80)); C8 (wz (Z.shiftr s 3 + SHB)); C8 (wz (Z.shiftr (s + 96) 3 + SHB)); C8 (wz (s + 96)); C8 (wz s);
   C8 (wz (Z.shiftr (s + 180) 3 + SHB)); C8 (wz (Z.shiftr (s + 172) 3 + SHB))].

Definition fwA_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition FWM (L : dlay) (inp : list Z) (fr : list cell) (sp lo : Z) (X : deflate_state) (m : mem) : Prop :=
  DREP haI bsegs m L X /\ din bsegs m L inp /\ rw_cells bsegs m (sp + -288) fr /\ stk bsegs m lo (sp + -288) /\ zsh bsegs m (dl_S L) 14 /\ mem_inv bsegs m.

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

(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Zg_adler32_loops.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 57 of its 68 lines of code are new or changed and 367 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Z_slowA_defs.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs Zlib_iface ZG_dview ZG_drep ZA_kit ZA_env Z_dimgA Z_defl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition SL_HEAD : Z := 0x97374.
Definition SL_AVJ : Z := 0x97368.
Definition SL_FILL_RA : Z := 0x973f8.
Definition SL_HASHQ : Z := 0x97480.
Definition SL_NOHASH : Z := 0x976cc.
Definition SL_LM_RA : Z := 0x9765c.
Definition SL_DECIDE : Z := 0x9775c.
Definition SL_LITQ : Z := 0x9778c.
Definition SL_AVAIL : Z := 0x97928.
Definition SL_DIST : Z := 0x9796c.
Definition SL_INS : Z := 0x97b64.
Definition SL_INSX : Z := 0x97d44.
Definition SL_FBA_RA : Z := 0x98020.
Definition SL_MCA_RA : Z := 0x98104.
Definition SL_FBB_RA : Z := 0x97df0.
Definition SL_MCB_RA : Z := 0x97eec.
Definition SL_LTAIL : Z := 0x97f94.
Definition SL_RET0 : Z := 0x985dc.
Definition SL_TAIL : Z := 0x985e4.
Definition SL_FBC_RA1 : Z := 0x987bc.
Definition SL_FBC_RA2 : Z := 0x98848.
Definition SL_MCC_RA : Z := 0x98910.
Definition SL_EPI : Z := 0x98ba0.

Definition slowA_slots (L : dlay) (flush : Z) (j16 j24 j32 j248 : word) : list cell :=
  let s := dl_As L in
  [C8 (wz (Z.land (s + 180) 7 + 3)); C8 (wz (s + 200)); C8 j16; C8 j24; C8 j32; C8 (wz 4294967295); C8 (wz (s + 80)); C8 (wz (s + 2504));
   C8 (wz (s + 152)); C8 (wz (s + 184)); C8 (wz (s + 192)); C8 (wz (s + 172)); C8 (wz 65535); C8 (wz flush); C8 (wz (s + 5904)); C8 (wz (s + 212));
   C8 (wz (s + 5888)); C8 (wz (s + 5900)); C8 (wz (s + 96)); C8 (wz (s + 180)); C8 (wz (s + 168)); C8 (wz (s + 164)); C8 (wz (s + 176)); C8 (wz (s + 160));
   C8 (wz s); C8 (wz (Z.shiftr (s + 180) 3 + SHB)); C8 (wz (s + 112)); C8 (wz (s + 120)); C8 (wz (s + 88)); C8 (wz (s + 140)); C8 (wz (s + 144)); C8 j248;
   C8 (wz (s + 128))].

Definition slowA_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition slowRA (L : dlay) (sp : Z) (gp tp : word) (x6 x7 x10 x11 x12 x13 x14 x15 x19 x20 x21 x22 x24 x25 x27 x28 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR (wz (s + 5888)) (wz (sp + -368)) gp tp (wz (s + 164)) x6 x7 (wz (s + 168)) (wz (s + 172)) x10 x11 x12 x13 x14 x15 (wz (s + 176)) (wz (s + 160)) (wz (s + 180))
      x19 x20 x21 x22 (wz SHB) x24 x25 (wz (s + 184)) x27 x28 (wz s) (wz (s + 96)) (wz (s + 5900)).

Lemma slowA_wclient : forall (RT : rt_sig) (Σ : rts RT) L rest0 lo sp,
  (forall c, In c (dchunks L) -> In c (rt_live RT Σ)) ->
  (shome (rt_live RT Σ) (rt_frames RT Σ) (dchunks L) (dl_S L)) ->
  (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  sp <= USTACK_TOP ->
  wclient (slow_W L rest0 lo sp) (rt_live RT Σ) (rt_frames RT Σ) lo.
Proof.
  intros RT Σ L rest0 lo sp LV HOME INO TOP lo' hi' x Hin Hx. unfold slow_W in Hin.
  destruct Hin as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; inversion E; subst lo' hi'.
  - left. lia.
  - home_ac.
  - right; right; left. exists (dl_As L), 5968. split; [apply LV; do 4 right; left; reflexivity| lia].
  - right; right; left. exists (dl_Aw L), 65536. split; [apply LV; do 3 right; left; reflexivity| lia].
  - right; right; left. exists (dl_Ap L), 65536. split; [apply LV; do 2 right; left; reflexivity| lia].
  - right; right; left. exists (dl_Ah L), 65536. split; [apply LV; right; left; reflexivity| lia].
  - right; right; left. exists (dl_Ab L), 65536. split; [apply LV; left; reflexivity| lia].
  - destruct INO as [E0|(p & kk & INp & P1 & P2)]; [rewrite E0 in Hx; cbn in Hx; lia|].
    right; right; left. exists p, kk. split; [exact INp| lia].
Qed.

(* reloc-zl14c 37cf633447a95a93976e951a5d6418ba *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* reloc_lits: moved to the unpatched link (asan) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Arr RzCPS.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs Zlib_iface ZG_dview ZG_drep ZA_kit ZA_env Z_dimgA Z_defl_iface Zg_defl_ifaceA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Notation gsh a := (Z.shiftr a 3 + SHB).

Definition STA_HEAD : Z := 0x8bd70.
Definition STA_LATCH : Z := 0x8bd68.
Definition STA_TSB1_RA : Z := 0x8bea8.
Definition STA_FB1_RA : Z := 0x8bfbc.
Definition STA_MC1_RA : Z := 0x8c040.
Definition STA_DISP : Z := 0x8c0e0. (* the left dispatch `bne s2,s7` (1.3.1's DISP 0x8bd0c is its left test too) *)
Definition STA_MC2_RA : Z := 0x8c198.
Definition STA_RDO : Z := 0x8c21c.
Definition STA_MC3_RA : Z := 0x8c2ac.
Definition STA_AD1_RA : Z := 0x8c318.
Definition STA_BRK0 : Z := 0x8c514.
Definition STA_BRK : Z := 0x8c518.
(* 1.4 lays the used section out in a new order: the slide / append branch first, then used >= w_size. Each label
   names the same ROLE as its 1.3.1 namesake (not by address order, which would swap roles): MC4_RA = after the slide memcpy, APP = the append block, MC5_RA = after the append memcpy, SUPP = the
   used >= w_size block, MC6_RA = after its memcpy, LASTT = the high_water update (the target of used == 0). *)
Definition STA_MC4_RA : Z := 0x8c5e8.
Definition STA_APP : Z := 0x8c650.
Definition STA_MC5_RA : Z := 0x8c6a8.
Definition STA_SUPP : Z := 0x8c704.
Definition STA_MC6_RA : Z := 0x8c750.
Definition STA_USEDJ : Z := 0x8c78c.
Definition STA_LASTT : Z := 0x8c7b4.
Definition STA_RET1 : Z := 0x8c840.
Definition STA_RET3 : Z := 0x8c848.
Definition STA_FILL : Z := 0x8c864.
Definition STA_MC7_RA : Z := 0x8c928.
Definition STA_FILLJ : Z := 0x8c9a4.
Definition STA_MC8_RA : Z := 0x8ca3c.
Definition STA_AD2_RA : Z := 0x8caa0.
Definition STA_HW2 : Z := 0x8cb7c.
Definition STA_FIN : Z := 0x8cbb4.
Definition STA_BLK : Z := 0x8cc84.
Definition STA_TSB2_RA : Z := 0x8ccf4.
Definition STA_FB2_RA : Z := 0x8cd38.
Definition STA_MC9_RA : Z := 0x8cdb0.
(* 1.4: a returning last block (finish_done at RET3, finish_started at 0x8cdf4) stores bi_used = 8 at EPIBU. *)
Definition STA_EPIBU : Z := 0x8ce60.
Definition STA_RETL : Z := 0x8ce6c.
Definition STA_EPI : Z := 0x8ce70.

Definition stoA_slots (L : dlay) (flush used0 : Z) (j168 j192 j200 : word) : list cell :=
  let s := dl_As L in
  [C8 (wz (Z.land (s + 5940) 7 + 3)); C8 (wz (Z.land (s + 172) 7 + 3)); C8 (wz (gsh (s + 24))); C8 (wz (s + 24));
   C8 (wz used0); C8 (wz (s + 80)); C8 (wz (gsh (s + 80))); C8 (wz s); C8 (wz (s + 40)); C8 (wz (s + 16));
   C8 (wz (s + 5928)); C8 (wz (gsh s)); C8 (wz 65534); C8 (wz 32768); C8 (wz (gsh (s + 5940)));
   C8 (wz (s + 5940)); C8 (wz (s + 96)); C8 (wz 65535); C8 (wz flush); C8 (wz (s + 172)); C8 (wz (gsh (s + 172)));
   C8 j168; C8 (wz (s + 152)); C8 (wz (gsh (s + 152))); C8 j192; C8 j200; C8 (wz SHB)].

Definition stoA_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition stoRA (L : dlay) (sp : Z) (gp tp : word) (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x28 x29 x30 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 x8 (wz (s + 96)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 (wz (gsh s)) (wz 65535) (wz SHB) (wz (s + 5928)) (wz s)
      x28 x29 x30 x31.

Lemma sto_c72 : forall flush, 0 <= flush <= 5 ->
  Z.b2z (Z.land (flush + -4) 18446744073709551615 <? 1) = (if flush =? Z_FINISH then 1 else 0).
Proof.
  intros flush H.
  assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]]; reflexivity.
Qed.

Lemma stoA_wclient : forall (RT : rt_sig) (Σ : rts RT) L rest0 lo sp,
  (forall c, In c (dchunks L) -> In c (rt_live RT Σ)) ->
  (exists f k, In (f, k) (rt_frames RT Σ) /\ f <= dl_S L /\ dl_S L + 112 <= f + fs_size k - 8) ->
  (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  sp <= USTACK_TOP ->
  wclient (slow_W L rest0 lo sp) (rt_live RT Σ) (rt_frames RT Σ) lo.
Proof.
  intros RT Σ L rest0 lo sp LV (f & k & INf & F1 & F2) INO TOP lo' hi' x Hin Hx. unfold slow_W in Hin.
  destruct Hin as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; inversion E; subst lo' hi'.
  - left. lia.
  - right; right; right; left. exists f, k. split; [exact INf| lia].
  - right; right; left. exists (dl_As L), 5968. split; [apply LV; do 4 right; left; reflexivity| lia].
  - right; right; left. exists (dl_Aw L), 65536. split; [apply LV; do 3 right; left; reflexivity| lia].
  - right; right; left. exists (dl_Ap L), 65536. split; [apply LV; do 2 right; left; reflexivity| lia].
  - right; right; left. exists (dl_Ah L), 65536. split; [apply LV; right; left; reflexivity| lia].
  - right; right; left. exists (dl_Ab L), 65536. split; [apply LV; left; reflexivity| lia].
  - destruct INO as [E0|(p & kk & INp & P1 & P2)]; [rewrite E0 in Hx; cbn in Hx; lia|].
    right; right; left. exists p, kk. split; [exact INp| lia].
Qed.

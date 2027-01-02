(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate ItemWalkFrontAU to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/F_apopulate.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA A_flag A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Lemma divu_lit45A : forall x y, 0 <= x < 2^64 -> 0 < y < 2^64 ->
  mul_div M_DIVU (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x / y).
Proof.
  intros x y Hx Hy. unfold mul_div. rewrite (unsigned_lit y) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  assert (B : 0 <= x / y <= x) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; nia]).
  apply bv_eq. rewrite bv_divu_unsigned, !unsigned_lit by lia. reflexivity.
Qed.

Lemma count {rc:runConstT} (Q:machine_state->Prop)(RNG:footprint) (n sz:Z) (m:mem)(FR:bvmap 5 word)(fc:bv 32) (x1 x2 x3 x4 x5 x6
  x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x26 x27 x28 x29 x30 x31:word)  :
0<=n<2^64 -> 0<=sz<17 -> evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
  (wz (if sz=?0 then n else n/sz)) x23 x10 (wz sz) x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x2558))) fc None m
  (seg_rom psegsAUS)) ->
evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz n) x23 x24 (wz sz) x26
  x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x254c))) fc None m (seg_rom psegsAUS)). Proof.
intros N S K. zstep. zstep. destruct (Z.eq_dec sz 0) as [->|NE].
- brF_t B0;exact K.
- brF_f B0;zstep. rewrite (proj2 (Z.eqb_neq _ _) NE) in K. rewrite divu_lit45A by lia;exact K.
Qed.
Lemma branch {rc:runConstT} (Q:machine_state->Prop)(RNG:footprint) (pv:Z) (m:mem)(FR:bvmap 5 word)(fc:bv 32) (x1 x2 x3 x4 x5 x6 x7
  x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31:word)  :
0<=pv<2^64 -> (pv=0 -> evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
  (wz pv) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) -> (pv<>0 -> evtF psegsAUS RNG Q (MS
  (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (wz pv) x24 x25 x26 x27 x28 x29 x30 x31) FR
  (wz (addr! (AddrAUS.f_dsl_step+0x2560))) fc None m (seg_rom psegsAUS))) -> evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
  x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (wz pv) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr!
  (AddrAUS.f_dsl_step+0x2558))) fc None m (seg_rom psegsAUS)). Proof.
intros P K0 K1; zstep. destruct (Z.eq_dec pv 0) as [->|NE].
- brF_f B0;zstep;apply K0;reflexivity.
- brF_t B0;exact (K1 NE).
Qed.
Lemma save {rc:runConstT} (Q:machine_state->Prop)(RNG:footprint) (sp:Z) (m:mem)(FR:bvmap 5 word)(fc:bv 32) (x1 x2 x3 x4 x5 x6 x7
  x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word)  :
0<=sp<2^47 -> sp mod 8=0 -> mem_inv psegsAUS m -> wr_at psegsAUS m (sp+88) 8 -> rng RNG (sp+88) 8 -> evtF psegsAUS RNG Q (MS (mkR
  x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz
  (addr! (AddrAUS.f_dsl_step+0x2564))) fc None (write_to_mem m (wa (sp+88)) (le8 x27)) (seg_rom psegsAUS)) -> evtF psegsAUS RNG Q
  (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
  x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x2560))) fc None m (seg_rom psegsAUS)). Proof.
intros S S8 MI W IN K. pose proof (wr_at_store_ok psegsAUS m (sp+88) 8 0 8 W ltac:(lia) ltac:(lia)) as CAN. rewrite Z.add_0_r in CAN. zstep;exact K.
Qed.
Lemma write {rc:runConstT} (Q:machine_state->Prop)(RNG:footprint) (FB pv f sz ni:Z) (m:mem)(FR:bvmap 5 word)(fc:bv 32) (x1 x2 x3
  x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x26 x27 x28 x29 x30 x31:word)  :
0<=f<=1 -> evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step+0x32f0))) x2 x3 x4 x5 x6 x7 x8 x9 (wz AddrAUS.d_sc_io) (wz
  (if f=?0 then sz else 4294967297)) (wz (if f=?0 then ni else 4294967296)) (wz pv) x14 x15 x16 x17 (wz FB) x19 x20 (wz (FB+176))
  (wz ni) (wz pv) (wz f) (wz sz) x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_gzfwrite) fc None m (seg_rom psegsAUS)) -> evtF
  psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz FB) x19 x20 x21 (wz ni) (wz pv) (wz f)
  (wz sz) x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x2564))) fc None m (seg_rom psegsAUS)). Proof.
intros F K. zstep. zstep. destruct (Z.eq_dec f 0) as [->|NE].
- brF_t B0;do 6 zstep;exact K.
- assert (f=1) by lia;subst f;brF_f B0;do 8 zstep;exact K.
Qed.

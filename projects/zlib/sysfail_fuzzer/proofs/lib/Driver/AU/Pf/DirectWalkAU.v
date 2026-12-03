(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A53_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import InitMem CellBridge.
Import ListNotations. Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Definition pc_entry := (addr! (AddrAUS.f_dsl_step + 0x2da4)).
Definition pc_hget := (addr! (AddrAUS.f_dsl_step + 0x2db4)).
Definition pc_direct := (addr! (AddrAUS.f_dsl_step + 0x2dc4)).
Definition pc_clear := (addr! (AddrAUS.f_dsl_step + 0x2dd0)).
Definition pc_err := (addr! (AddrAUS.f_dsl_step + 0x2de0)).
Definition pc_note := (addr! (AddrAUS.f_dsl_step + 0x2e00)).
Definition fmt_addr : Z := AddrAUS.d___str__120.
Lemma entry_address : SAU_ARM_ENTRY 55=pc_entry. Proof. reflexivity. Qed.

Lemma entry {rc:runConstT} (Q:machine_state->Prop) (RNG:footprint) (v:Z) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  x27=wz v ->
  evtF psegsAUS RNG Q (MS (mkR (wz pc_hget) x2 x3 x4 x5 x6 x7 x8 x9 (wz v) (wz 5) (wz 0) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_hget) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_entry) fc None m (seg_rom psegsAUS)).
Proof.
  intros -> K. unfold pc_entry,pc_hget in *. do 4 zstep. exact K.
Qed.

Lemma branch {rc:runConstT} (Q:machine_state->Prop) (RNG:footprint) (p fb:Z) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  0<=p<2^64 ->
  (p=0 -> evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 (wz fb) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
  (p<>0 -> evtF psegsAUS RNG Q (MS (mkR (wz pc_direct) x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 (wz fb) x19 x20 (wz (fb+48)) (wz p) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_gzdirect) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 (wz fb) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_hget) fc None m (seg_rom psegsAUS)).
Proof.
  intros P K0 K. unfold pc_hget,pc_direct,SAU_DEPI in *. zstep.
  destruct (Z.eq_dec p 0) as [->|N]; [brF_t B;exact (K0 eq_refl)|].
  brF_f B. do 3 zstep. exact (K N).
Qed.

Lemma open_errno {rc:runConstT} (Q:machine_state->Prop) (RNG:footprint) (sh:Z) (sb:byte) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  0<=sh -> sh+64<=2^64 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (sh+6) [C1 sb] -> rng RNG (sh+6) 1 ->
  (forall m', munch [(sh+6,sh+7)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    rw_cells psegsAUS m' (sh+6) [C1 (Z_to_bv 8 4)] ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4) x11 x12 x13 x14 x15 x16 x17 x18 (wz sh) x20 x21 x22 x10 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_clear) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz sh) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_direct) fc None m (seg_rom psegsAUS)).
Proof.
  intros S T MI CS RS K. unfold pc_direct,pc_clear in *.
  pose proof (munch_refl [(sh+6,sh+7)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  do 3 zstep. eapply K;eassumption.
Qed.

Lemma clear_errno {rc:runConstT} (Q:machine_state->Prop) (RNG:footprint) (fb:Z) (v:word) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  0<=fb -> fb+512<=2^64 -> fb mod 8=0 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (fb+48) [C4 v] -> rng RNG (fb+48) 4 ->
  (forall m', munch [(fb+48,fb+52)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    rw_cells psegsAUS m' (fb+48) [C4 (wz 0)] ->
    evtF psegsAUS RNG Q (MS (mkR (wz pc_err) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz (fb+48)) x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (fb+48)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_gzerror) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (fb+48)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_clear) fc None m (seg_rom psegsAUS)).
Proof.
  intros B T F8 MI C RS K. unfold pc_clear,pc_err in *.
  assert (A4:(fb+48) mod 4=0) by (Z.div_mod_to_equations;lia).
  pose proof (munch_refl [(fb+48,fb+52)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  do 4 zstep. eapply K;eassumption.
Qed.

Lemma format_note {rc:runConstT} (Q:machine_state->Prop) (RNG:footprint) (v fb sh e:Z) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  x27=wz v -> -2^31<=e<2^31 -> 0<=fb -> fb+512<=2^64 -> fb mod 8=0 -> 0<=sh -> sh+64<=2^64 ->
  mem_inv psegsAUS m -> rw_cells psegsAUS m (fb+48) [C4 (wz e)] -> rw_cells psegsAUS m (sh+6) [C1 (Z_to_bv 8 4)] ->
  rng RNG (fb+48) 4 -> rng RNG (sh+6) 1 ->
  (forall m', munch [(sh+6,sh+7)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    rw_cells psegsAUS m' (sh+6) [C1 (Z_to_bv 8 (-8))] ->
    evtF psegsAUS RNG Q (MS (mkR (wz pc_note) x2 x3 x4 x5 x6 x7 x8 x9 (wz v) (wz fmt_addr) x23 (wz e) x14 x15 x16 x17 x18 (wz sh) x20 (wz (fb+48)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_note) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz sh) x20 (wz (fb+48)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_err) fc None m (seg_rom psegsAUS)).
Proof.
  intros -> ER F0 F1 F8 S0 S1 MI CD CS RD RS K. unfold pc_err,pc_note,fmt_addr in *.
  assert (A4:(fb+48) mod 4=0) by (Z.div_mod_to_equations;lia).
  pose proof (munch_refl [(sh+6,sh+7)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  do 2 zstep. replace (wz (-8)) with (wz 18446744073709551608) by (apply bv_eq;reflexivity).
  do 6 zstep. rewrite ?(sx32_small e) by lia.
  assert (E1:Z_to_bv 8 18446744073709551608=Z_to_bv 8 (-8)) by (apply bv_eq;reflexivity).
  assert (E2:Z_to_bv 8 248=Z_to_bv 8 (-8)) by (apply bv_eq;reflexivity).
  eapply K;first [eassumption|rewrite <- E1;assumption|rewrite <- E2;assumption].
Qed.

Lemma finish {rc:runConstT} (Q:machine_state->Prop) (RNG:footprint) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 0) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_note) fc None m (seg_rom psegsAUS)).
Proof.
  intro K; unfold pc_note,SAU_DEPI in *; do 2 zstep; exact K.
Qed.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A37_wdefs.
Import ListNotations. Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_wdsegA.
Lemma open_errno {rc : runConstT} (Q : machine_state -> Prop) (RNG : footprint) (fb sh ta : Z) (sb : byte) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word) :
  0<ta<2^64 -> 0<=fb -> fb+512<=2^64 -> 0<=sh -> sh+64<=2^64 -> mem_inv psegsAUS m ->
  rw_cells psegsAUS m (sh+38) [C1 sb] -> rng RNG (sh+38) 1 ->
  (forall m', munch [(sh+38,sh+39)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    rw_cells psegsAUS m' (sh+38) [C1 (Z_to_bv 8 4)] ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4) x11 x12 x13 x14 x15 x16 x17 (wz fb) (wz sh) x20 x21 x22 x10 (wz (fb+304)) x25 x26 x27 x28 x29 x30 x31) FR (wz SA37_ERR2) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz fb) (wz sh) x20 x21 x22 x23 (wz ta) x25 x26 x27 x28 x29 x30 x31) FR (wz SA37_RET_GZB) fc None m (seg_rom psegsAUS)).
Proof.
  intros TB FB0 FB1 S0 S1 MI C RS K. unfold SA37_RET_GZB, SA37_ERR2 in *.
  pose proof (munch_refl [(sh+38,sh+39)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  zstep. brF_t B0. do 4 zstep. repeat rewrite Z.add_0_r. eapply K; eassumption.
Qed.

Lemma clear_errno {rc : runConstT} (Q : machine_state -> Prop) (RNG : footprint) (fb : Z) (v : word) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word) :
  0<=fb -> fb+512<=2^64 -> fb mod 8=0 -> mem_inv psegsAUS m ->
  rw_cells psegsAUS m (fb+304) [C4 v] -> rng RNG (fb+304) 4 ->
  (forall m', munch [(fb+304,fb+308)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    rw_cells psegsAUS m' (fb+304) [C4 (wz 0)] ->
    evtF psegsAUS RNG Q (MS (mkR (wz SA37_RET_GZERR) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz (fb+304)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz (fb+304)) x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_gzerror) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz (fb+304)) x25 x26 x27 x28 x29 x30 x31) FR (wz SA37_ERR2) fc None m (seg_rom psegsAUS)).
Proof.
  intros F0 F1 F8 MI C R K. unfold SA37_ERR2, SA37_RET_GZERR in *.
  assert (A4 : (fb+304) mod 4=0) by (Z.div_mod_to_equations;lia).
  pose proof (munch_refl [(fb+304,fb+308)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  do 4 zstep. repeat rewrite Z.add_0_r. eapply K; eassumption.
Qed.

Lemma format_note {rc : runConstT} (Q : machine_state -> Prop) (RNG : footprint) (fb sh e : Z) (sb : byte) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word) :
  -2^31<=e<2^31 -> 0<=fb -> fb+512<=2^64 -> fb mod 8=0 -> 0<=sh -> sh+64<=2^64 ->
  mem_inv psegsAUS m -> rw_cells psegsAUS m (fb+304) [C4 (wz e)] -> rw_cells psegsAUS m (sh+38) [C1 sb] ->
  rng RNG (fb+304) 4 -> rng RNG (sh+38) 1 ->
  (forall m', munch [(sh+38,sh+39)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    rw_cells psegsAUS m' (sh+38) [C1 (Z_to_bv 8 (-8))] ->
    evtF psegsAUS RNG Q (MS (mkR (wz SA37_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x27 (wz SA37_FMT) x21 x23 (wz e) x15 x16 x17 x18 (wz sh) x20 x21 x22 x23 (wz (fb+304)) x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_note) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz sh) x20 x21 x22 x23 (wz (fb+304)) x25 x26 x27 x28 x29 x30 x31) FR (wz SA37_RET_GZERR) fc None m (seg_rom psegsAUS)).
Proof.
  intros ER F0 F1 F8 S0 S1 MI CE CS RE RS K. unfold SA37_RET_GZERR, SA37_RET_NOTE, SA37_FMT in *.
  assert (A4 : (fb+304) mod 4=0) by (Z.div_mod_to_equations;lia).
  pose proof (munch_refl [(sh+38,sh+39)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  do 2 zstep. replace (wz (-8)) with (wz 18446744073709551608) by (apply bv_eq; reflexivity).
  do 9 zstep. rewrite ?(sx32_small e) by lia. repeat rewrite Z.add_0_r.
  assert (E1 : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
  assert (E2 : Z_to_bv 8 248 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
  eapply K; first [eassumption|rewrite <- E1; assumption|rewrite <- E2; assumption].
Qed.

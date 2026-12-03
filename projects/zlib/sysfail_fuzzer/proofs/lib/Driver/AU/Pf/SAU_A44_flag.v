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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_pc.

Local Notation wz z := (Z_to_bv 64 z).

Local Lemma sa44_sext_stage : forall n, 0 <= n <= 2^15 -> bv_swrap 32 (n + 0) = n.
Proof.
  intros n N. rewrite Z.add_0_r. apply bv_swrap_small.
  unfold bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32 `div` 2) with (2 ^ 31). lia.
Qed.

Section SA44Flag.
  Context {rc : runConstT}.

  

  Lemma sa44_flag : forall (Q : machine_state -> Prop) (RNG : footprint) (FB pv f n : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= FB -> FB + 192 < 2^64 -> 0 <= pv < 2^64 -> 0 <= f <= 1 -> 0 <= n <= 2^15 ->
    (pv = 0 ->
       evtF psegsAUS RNG Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz f) x11 x12 x13 x14 x15 x16 x17
                  (wz FB) x19 x20 x21 (wz n) (wz pv) x24 x25 x26 x27 x28 x29 x30 x31)
             FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
    (pv <> 0 ->
       evtF psegsAUS RNG Q
         (MS (mkR (wz SA44_RET_GZW) x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) (wz SA44_SCIO)
                  (wz (if f =? 0 then n else -2^31)) x13 x14 x15 x16 x17
                  (wz FB) x19 x20 (wz (FB + 192)) (wz n) (wz pv) (wz f) x25 x26 x27 x28 x29 x30 x31)
             FR (wz AddrAUS.f_gzwrite) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz f) x11 x12 x13 x14 x15 x16 x17
               (wz FB) x19 x20 x21 (wz n) (wz pv) x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz SA44_RET_FLAG) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros FB0 FB1 PV FL N K0 KC.
    unfold SA44_RET_FLAG, SAU_DEPI, SA44_RET_GZW, SA44_SCIO in *.
    zstep. destruct (Z.eq_dec pv 0) as [->|PNZ].
    - brF_f Br. zstep. exact (K0 eq_refl).
    - brF_t_by Br ltac:(Z.div_mod_to_equations; lia).
      zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec f 0) as [->|FNZ].
      + brF_t Bf. zstep. zstep. zstep. zstep. zstep.
        first [rewrite (sa44_sext_stage n N) | idtac].
        first [exact (KC PNZ) |
          repeat rewrite Z.mod_small by lia; repeat rewrite Z.div_small by lia;
          try rewrite (sa44_sext_stage n N); exact (KC PNZ)].
      + assert (f = 1) by lia. subst f.
        brF_f_by Bf ltac:(Z.div_mod_to_equations; lia).
        zstep. zstep. zstep. zstep. zstep. zstep.
        first [exact (KC PNZ) |
          repeat rewrite Z.mod_small by lia; repeat rewrite Z.div_small by lia; exact (KC PNZ)].
  Qed.
End SA44Flag.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Open Scope Z_scope.
Local Notation wz z := (Z_to_bv 64 z).

Definition SA5_JOIN : Z := (addr! (AddrAS.f_dsl_step + 0x3528)).
Definition SA5_RET_TUNE : Z := (addr! (AddrAS.f_dsl_step + 0x35bc)).

Section Tune.
Context {rc : runConstT}.
Variables (Q : machine_state -> Prop) (RNG : footprint) (m : word -> option byte)
          (FR : bvmap 5 word) (fc : bv 32).
Variables (pv g l n b : Z).
Variables (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x25 x26 x27 x28 x29 x30 x31 : word).
Local Notation "'atpc' pc rs" := (evtF psegsAS RNG Q (MS rs FR (wz pc) fc None m (seg_rom psegsAS))) (at level 10, pc at next level, rs at next level).
Local Notation initial := (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz n) (wz b) x12 x13 x14 x15 x16 x17
                            x18 x19 x20 x21 (wz pv) (wz g) (wz l) x25 x26 x27 x28 x29 x30 x31).

Lemma sa5_tune : 0 <= pv < 2^64 -> 0 <= g < 2^16 -> 0 <= l < 2^16 -> 0 <= n < 2^16 -> 0 <= b < 256 ->
  (pv = 0 -> atpc SA_DEPI initial) ->
  (pv <> 0 -> forall (scratch : word),
    atpc AddrAS.f_deflateTune
      (mkR (wz SA5_RET_TUNE) x2 x3 x4 x5 x6 x7 x8 x9 (wz pv)
           (wz (g mod 259)) (wz (l mod 259)) (wz (n mod 259)) (wz (b mod 128 + 1)) scratch (wz 259) x17
           x18 x19 x20 (wz (g mod 259)) (wz pv) (wz (l mod 259)) (wz (n mod 259)) (wz (b mod 128 + 1))
           x26 x27 x28 x29 x30 x31)) -> atpc SA5_JOIN initial.
Proof.
  intros P G L N B K0 K1. unfold SA5_JOIN, SA5_RET_TUNE, SA_DEPI in *.
  zstep. destruct (Z.eq_dec pv 0) as [E|NE].
  - subst pv. brF_f B0. zstep. exact (K0 eq_refl).
  - brF_t B0.
    

    do 9 zstep.
     
    do 5 zstep.
     
    do 8 zstep.
     
    do 7 zstep. do 6 zstep.
    fold (ASegKitA.mod259_exprA g) (ASegKitA.mod259_exprA l) (ASegKitA.mod259_exprA n).
    rewrite !(ASegKitA.mod259_exprA_eq g G), !(ASegKitA.mod259_exprA_eq l L), !(ASegKitA.mod259_exprA_eq n N).
    fold (ASegKitA.chain_exprA b). rewrite !(ASegKitA.chain_exprA_eq b B).
    apply (K1 NE).
Qed.
End Tune.

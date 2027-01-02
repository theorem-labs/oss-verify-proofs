(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Definition SA11_TAIL : Z := (addr! (AddrAS.f_dsl_step + 0x39e4)).

Definition SA11_ENTRY : Z := (addr! (AddrAS.f_dsl_step + 0xde4)).
Definition SA11_RET_WD : Z := (addr! (AddrAS.f_dsl_step + 0xdfc)).
Definition SA11_RET_U32 : Z := (addr! (AddrAS.f_dsl_step + 0xe08)).
Definition SA11_RET_PEND : Z := (addr! (AddrAS.f_dsl_step + 0xe3c)).
Definition SA11_RET_BOUND : Z := (addr! (AddrAS.f_dsl_step + 0xe54)).
Definition SA11_RET_CB : Z := (addr! (AddrAS.f_dsl_step + 0xe60)).
Definition SA11_RET_NOTE : Z := (addr! (AddrAS.f_dsl_step + 0xe90)).
Definition SA11_FMT : Z := AddrAS.d___str__53.

Lemma sa11_entry_arm : SA11_ENTRY = SA_ARM_ENTRY 11.
Proof. vm_compute. reflexivity. Qed.

Lemma sa11_sl44 : forall u, Z.shiftr ((Z.shiftl u 44) mod 2^64) 44 = u mod 2^20.
Proof.
  intros u. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.shiftr_div_pow2 by lia.
  change (2^64) with (2^20 * 2^44). rewrite Z.mul_mod_distr_r by lia. rewrite Z.div_mul by lia. reflexivity.
Qed.
Lemma sa11_sl44b : forall u, Z.shiftr (bv_unsigned (Z_to_bv 64 (Z.shiftl u 44))) 44 = u mod 2^20.
Proof.
  intros u. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  apply sa11_sl44.
Qed.

From Stdlib Require Import Strings.String.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section SA11Walk1.
  Context {rc : runConstT}.

  Lemma sa11_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 FB : Z) (w0 : word) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 120 <= 2^64 -> S1 mod 8 = 0 -> mem_inv psegsAS m -> rw_cells psegsAS m (S1 + 112) [C8 w0] ->
    rng RNG (S1 + 112) 8 ->
    (forall m', munch [(S1 + 112, S1 + 120)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (S1 + 112) [C8 (wz 0)] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA11_RET_WD) x2 x3 x4 x5 x6 x7 x8 (wz S1) x20 (wz (S1 + 112)) x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 (wz (FB + 496)) (wz (FB + 512)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_want_def) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz FB) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA11_ENTRY) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SB S8 MI C RS K. unfold SA11_ENTRY, SA11_RET_WD in *.
    pose proof (munch_refl [(S1 + 112, S1 + 120)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.

    do 6 zstep.
    eapply K; eassumption.
  Qed.

  Lemma sa11_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA11_RET_U32) x2 x3 x4 x5 x6 x7 x8 x9 x20 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x10 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_u32) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA11_RET_WD) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA11_RET_WD, SA11_RET_U32 in *.
    do 3 zstep.
    exact K.
  Qed.

  Lemma sa11_tail_stores : forall (Q : machine_state -> Prop) (RNG : footprint) (SB : Z) (b62 b64 : byte)
      (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 108 <= 2^64 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (SB + 62) [C1 b62] -> rw_cells psegsAS m (SB + 64) [C1 b64] ->
    rng RNG (SB + 62) 1 -> rng RNG (SB + 64) 1 ->
    (forall m', munch [(SB + 62, SB + 63); (SB + 64, SB + 65)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (SB + 62) [C1 (Z_to_bv 8 (-8))] -> rw_cells psegsAS m' (SB + 64) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-8)) x11 x12 x13 x14 x15 x16 x17
                                 x18 (wz SB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA_DEPI) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA11_TAIL) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros SB0 SBH MI C62 C64 R62 R64 K. unfold SA11_TAIL, SA_DEPI in *.
    pose proof (munch_refl [(SB + 62, SB + 63); (SB + 64, SB + 65)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.

    zstep. zstep. try (rewrite le1_Z; mem_after_store). zstep. try (rewrite le1_Z; mem_after_store). zstep.
    eapply K; eassumption.

  Qed.
End SA11Walk1.

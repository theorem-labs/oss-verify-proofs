(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr InitMem RunConst Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import H_fold.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require H_serbytes H_seru32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require SerializerCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_serU32A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).


Definition A_WIN_I : Z := (addr! (AddrAS.f_dsl_serialize + 0x568)).       
Definition A_WIN_LOOP_I : Z := (addr! (AddrAS.f_dsl_serialize + 0x5c8)).  
Definition A_WIN_JOIN_I : Z := (addr! (AddrAS.f_dsl_serialize + 0x638)).  
Definition A_WIN_D : Z := (addr! (AddrAS.f_dsl_serialize + 0x808)).       
Definition A_WIN_LOOP_D : Z := (addr! (AddrAS.f_dsl_serialize + 0x86c)).  
Definition A_WIN_JOIN_D : Z := (addr! (AddrAS.f_dsl_serialize + 0x8dc)).  


Definition win_preA (RNG : footprint) (S QS sp lo dp lp rcv : Z) (d : list Z) (jl : word) (s : list Z) (m : mem) : Prop :=
  S mod 8 = 0 /\ HIGHMEM_LO <= S /\ S + 20 <= 2^47 /\ QS = Z.shiftr S 3 + SHB /\ QS + 3 <= S
  /\ sp mod 16 = 0 /\ HIGHMEM_LO <= lo /\ lo + 16 <= sp /\ sp <= 2^47 /\ (S + 20 <= lo \/ sp <= S)
  /\ mem_inv psegsAS m /\ stk psegsAS m lo sp /\ shbase_ok psegsAS m /\ bytes_at psegsAS m QS (repeat (Z_to_bv 8 0) 3)
  /\ A_serU32A.scellsA m S s
  /\ -2^63 <= rcv < 2^63 /\ zlength d <= 32768 /\ Forall (fun b => 0 <= b < 256) d
  /\ rw_cells psegsAS m lp [C4 (if rcv =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_OK then wz (zlength d) else jl)]
  /\ bytes_at psegsAS m dp (Stdio.to_bytes d) /\ AddrAS.img_lo <= dp /\ dp + zlength d <= AddrAS.img_hi
  /\ (0 < zlength d -> shz psegsAS m dp (zlength d))
  /\ rng RNG S 20 /\ rng RNG QS 3 /\ rng RNG (sp - 16) 16 /\ rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)
  /\ rng RNG lp 4 /\ (0 < zlength d -> rng RNG (Z.shiftr dp 3 + SHB) (Z.of_nat (nshz dp (zlength d)))).


Lemma sx32_small : forall x, 0 <= x < 2^31 -> sx32 (Z_to_bv 64 x) = Z_to_bv 64 x.
Proof.
  intros x Hx. unfold sx32. f_equal. rewrite Z_to_bv_unsigned.
  change (bv_modulus 64) with 18446744073709551616.
  rewrite (bv_wrap_small 64 x) by (change (bv_modulus 64) with 18446744073709551616; lia).
  unfold bv_swrap. change (bv_half_modulus 32) with 2147483648.
  rewrite bv_wrap_small by (change (bv_modulus 32) with 4294967296; lia). lia.
Qed.

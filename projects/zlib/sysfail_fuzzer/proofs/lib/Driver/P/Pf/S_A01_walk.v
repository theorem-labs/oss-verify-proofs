(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition S1P_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0xe54)).    
Definition S1P_RET_STAGE : Z := (addr! (AddrPS.f_dsl_step + 0xe88)).    
Definition S1P_RET_BOUND : Z := (addr! (AddrPS.f_dsl_step + 0xe90)).    
Definition S1P_RET_FLAG1 : Z := (addr! (AddrPS.f_dsl_step + 0xe9c)).    
Definition S1P_RET_U16 : Z := (addr! (AddrPS.f_dsl_step + 0x2acc)).    
Definition S1P_JOIN : Z := (addr! (AddrPS.f_dsl_step + 0x2af8)).    
Definition S1P_RET_FLAG2 : Z := (addr! (AddrPS.f_dsl_step + 0x2b60)).    
Definition S1P_RET_C2 : Z := (addr! (AddrPS.f_dsl_step + 0x2b80)).    
Definition S1P_RET_C : Z := (addr! (AddrPS.f_dsl_step + 0x2b94)).    
Definition S1P_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x2bb4)).    
Definition S1P_RET_REPORT : Z := (addr! (AddrPS.f_dsl_step + 0x2bdc)).    
Definition S1P_KEEP : Z := (addr! (AddrPS.f_dsl_step + 0x2be8)).    
Definition S1P_RET_KEEP : Z := (addr! (AddrPS.f_dsl_step + 0x2bf0)).    
Definition S1P_RET_NOTE2 : Z := (addr! (AddrPS.f_dsl_step + 0x2c0c)).    
Definition S1P_STUB : Z := (addr! (AddrPS.f_dsl_step + 0x2cd4)).    
Definition S1P_EXIT : Z := (addr! (AddrPS.f_dsl_step + 0x37a4)).    
Definition S1P_ARMED : Z := AddrPS.d_dsl_alloc_armed.    
Definition S1P_SRC_CELL : Z := (addr! (AddrPS.d_dsl_alloc_armed + 8)).    
Definition S1P_DST_CELL : Z := (addr! (AddrPS.d_dsl_alloc_armed + 16)).    
Definition S1P_ARMBASE : Z := AddrPS.p_dsl_step__e54.    
Definition S1P_FMT1 : Z := AddrPS.a_dsl_step_70.    
Definition S1P_FMT2 : Z := AddrPS.a_dsl_step_69.    
Definition S1P_FMT3 : Z := AddrPS.a_dsl_step_71.    

 
Lemma snez_rc1p : forall rcz, -2^31 <= rcz < 2^31 ->
  Z.b2z (0 <? rcz mod 18446744073709551616) = if rcz =? 0 then 0 else 1.
Proof.
  intros rcz R. destruct (Z.eqb_spec rcz 0) as [->|NZ]; [reflexivity|].
  assert (P : 0 < rcz mod 18446744073709551616).
  { pose proof (Z.mod_pos_bound rcz 18446744073709551616 ltac:(lia)) as B.
    destruct (Z.eq_dec (rcz mod 18446744073709551616) 0) as [E|E]; [|lia].
    exfalso. apply NZ. apply Z.mod_divide in E; [|lia]. destruct E as [k ->]. lia. }
  rewrite (proj2 (Z.ltb_lt 0 _) P). reflexivity.
Qed.

 
Lemma ps1_s1 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S1P_RET_BOUND) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x10 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrPS.f_compressBound) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S1P_RET_STAGE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S1P_RET_STAGE, S1P_RET_BOUND in *.
  zstep. zstep. exact K.
Qed.

 
Lemma ps1_s2 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S1P_RET_FLAG1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrPS.f_dsl_flag) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S1P_RET_BOUND) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S1P_RET_BOUND, S1P_RET_FLAG1 in *.
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma ps1_keep : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S1P_RET_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrPS.f_keep) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S1P_KEEP) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S1P_KEEP, S1P_RET_KEEP in *.
  zstep. zstep. exact K.
Qed.

 
Lemma ps1_stub : forall (Q : machine_state -> Prop) (SP rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S1P_EXIT) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S1P_STUB) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RC K. unfold S1P_STUB, S1P_EXIT in *.
  zstep.
  rewrite (snez_rc1p rcz RC).
  zstep. exact K.
Qed.

 
Lemma ps1_s10 : forall (Q : machine_state -> Prop) (SP rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S1P_EXIT) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S1P_RET_KEEP) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RC K. unfold S1P_RET_KEEP, S1P_EXIT in *.
  zstep. zstep.
  rewrite (snez_rc1p rcz RC).
  zstep. exact K.
Qed.

 
Lemma ps1_s10n : forall (Q : machine_state -> Prop) (SP rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S1P_EXIT) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S1P_RET_NOTE2) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RC K. unfold S1P_RET_NOTE2, S1P_EXIT in *.
  zstep. zstep.
  rewrite (snez_rc1p rcz RC).
  zstep. exact K.
Qed.

 
Lemma ps1_s0 : forall (Q : machine_state -> Prop) (SP src dst : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= src < 2^64 ->
  0 <= dst < 2^64 ->
  mem_inv psegsS m ->
  rw_cells psegsS m S1P_SRC_CELL [C8 (Z_to_bv 64 src)] ->
  rw_cells psegsS m S1P_DST_CELL [C8 (Z_to_bv 64 dst)] ->
  (src = 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 S1P_ARMBASE) (Z_to_bv 64 src) x12 x13 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 S1P_ARMED) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S1P_EXIT) fc None m (seg_rom psegsS))) ->
  (src <> 0 -> dst = 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 dst) (Z_to_bv 64 src) x12 x13 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 S1P_ARMED) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S1P_EXIT) fc None m (seg_rom psegsS))) ->
  (src <> 0 -> dst <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S1P_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) x8 (Z_to_bv 64 src) (Z_to_bv 64 8192) (Z_to_bv 64 1) x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 S1P_ARMED) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrPS.f_stage_bytes) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S1P_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SR DR MI AS AD K0 K1 KC.
  unfold S1P_ENTRY, S1P_RET_STAGE, S1P_EXIT, S1P_ARMED, S1P_ARMBASE, S1P_SRC_CELL, S1P_DST_CELL in *.
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec src 0) as [SZ|SNZ].
  - subst src. br_f B0. try clear B0. zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0. zstep. zstep.
    destruct (Z.eq_dec dst 0) as [DZ|DNZ].
    + subst dst. br_f B1. try clear B1. zstep. exact (K1 SNZ eq_refl).
    + br_t B1. try clear B1. zstep. zstep. zstep. zstep. exact (KC SNZ DNZ).
Qed.

 
Lemma ps1_s3 : forall (Q : machine_state -> Prop) (SP fl bound : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= fl < 2^64 ->
  0 <= bound < 2^64 ->
  (fl = 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S1P_RET_U16) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 bound) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrPS.f_dsl_u16) fc None m (seg_rom psegsS))) ->
  (fl <> 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 16384) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 (Z.min bound 16384)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S1P_JOIN) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fl) x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 bound) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S1P_RET_FLAG1) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros FR BR KU KJ.
  unfold S1P_RET_FLAG1, S1P_RET_U16, S1P_JOIN in *.
  zstep.
  destruct (Z.eq_dec fl 0) as [FZ|FNZ].
  - subst fl. br_f B0. try clear B0. zstep. zstep. zstep. exact (KU eq_refl).
  - br_t B0. try clear B0. zstep. zstep. specialize (KJ FNZ).
    destruct (Z_lt_dec bound 16384) as [LT|GE].
    + br_f B1. try clear B1. zstep. rewrite Z.min_l in KJ by lia. exact KJ.
    + br_t B1. try clear B1. zstep. zstep. rewrite Z.min_r in KJ by lia. exact KJ.
Qed.

 
Lemma ps1_s4 : forall (Q : machine_state -> Prop) (SP u : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= u < 65536 ->
  (forall z10 z11 z12 : word,
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 z10 z11 z12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 (u mod 16385)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S1P_JOIN) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 u) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S1P_RET_U16) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros UR K. unfold S1P_RET_U16, S1P_JOIN in *.
  do 9 zstep.
  match goal with |- context [Z_to_bv 64 (u - ?e)] => assert (EQ : u - e = u mod 16385) end.
  { rewrite (Z.shiftl_mul_pow2 u 48) by lia. change (2 ^ 48) with 281474976710656.
    rewrite (Z.mod_small (u * 281474976710656)) by lia.
    replace (u * 281474976710656 * 4294770688) with (u * 65533 * 18446744073709551616) by lia.
    rewrite (Z.shiftr_div_pow2 _ 64) by lia. change (2 ^ 64) with 18446744073709551616.
    rewrite Z.div_mul by lia. rewrite (Z.mod_small (u * 65533)) by lia.
    rewrite (Z.shiftr_div_pow2 _ 30) by lia. change (2 ^ 30) with 1073741824.
    destruct (Z.lt_ge_cases u 16385) as [R0|R0]; [| destruct (Z.lt_ge_cases u 32770) as [R1|R1];
      [| destruct (Z.lt_ge_cases u 49155) as [R2|R2]]].
    - assert (Qd : u * 65533 / 1073741824 = 0) by (apply Z.div_small; lia). rewrite Qd.
      change (Z.lor (Z.shiftl 0 14 mod 18446744073709551616) 0) with 0. rewrite (Z.mod_small u 16385) by lia. lia.
    - assert (Qd : u * 65533 / 1073741824 = 1) by (symmetry; apply Z.div_unique with (u * 65533 - 1073741824); lia). rewrite Qd.
      change (Z.lor (Z.shiftl 1 14 mod 18446744073709551616) 1) with 16385. apply Z.mod_unique with 1; lia.
    - assert (Qd : u * 65533 / 1073741824 = 2) by (symmetry; apply Z.div_unique with (u * 65533 - 2147483648); lia). rewrite Qd.
      change (Z.lor (Z.shiftl 2 14 mod 18446744073709551616) 2) with 32770. apply Z.mod_unique with 2; lia.
    - assert (Qd : u * 65533 / 1073741824 = 3) by (symmetry; apply Z.div_unique with (u * 65533 - 3221225472); lia). rewrite Qd.
      change (Z.lor (Z.shiftl 3 14 mod 18446744073709551616) 3) with 49155. apply Z.mod_unique with 3; lia. }
  rewrite EQ. pose proof (Z.mod_pos_bound u 16385 ltac:(lia)) as UM.
  do 2 zstep.
  replace (Z.land (u mod 16385) 65535) with (u mod 16385)
    by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; change (2^16) with 65536; symmetry; apply Z.mod_small; lia).
  apply K.
Qed.

 
Lemma ps1_s6 : forall (Q : machine_state -> Prop) (SP fl src dst : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= fl < 2^64 ->
  0 <= src < 2^64 ->
  0 <= dst < 2^64 ->
  mem_inv psegsS m ->
  rw_cells psegsS m S1P_SRC_CELL [C8 (Z_to_bv 64 src)] ->
  rw_cells psegsS m S1P_DST_CELL [C8 (Z_to_bv 64 dst)] ->
  (fl = 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S1P_RET_C) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 dst) (Z_to_bv 64 (SP + 112)) (Z_to_bv 64 src) x9 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 S1P_ARMED) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrPS.f_compress) fc None m (seg_rom psegsS))) ->
  (fl <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S1P_RET_C2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 dst) (Z_to_bv 64 (SP + 112)) (Z_to_bv 64 src) x9 x19 x15 x16 x17
                       x18 x19 (Z_to_bv 64 S1P_ARMED) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrPS.f_compress2) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fl) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 S1P_ARMED) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S1P_RET_FLAG2) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros FR SR DR MI AS AD KC K2.
  unfold S1P_RET_FLAG2, S1P_RET_C, S1P_RET_C2, S1P_ARMED, S1P_SRC_CELL, S1P_DST_CELL in *.
  zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec fl 0) as [FZ|FNZ].
  - subst fl. br_t B0. try clear B0. zstep. zstep. zstep. exact (KC eq_refl).
  - br_f B0. try clear B0. zstep. zstep. zstep. zstep. exact (K2 FNZ).
Qed.

 
Lemma ps1_s7 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S1P_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S1P_FMT1) x19 x9 x14 x15 x16 x17
                    x10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S1P_RET_C2) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S1P_RET_C2, S1P_RET_NOTE, S1P_FMT1 in *.
  do 8 zstep. exact K.
Qed.

 
Lemma ps1_s7c : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S1P_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S1P_FMT1) (Z_to_bv 64 (-1)) x9 x14 x15 x16 x17
                    x10 (Z_to_bv 64 (-1)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S1P_RET_C) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S1P_RET_C, S1P_RET_NOTE, S1P_FMT1 in *.
  do 8 zstep. exact K.
Qed.

 
Lemma ps1_s8 : forall (Q : machine_state -> Prop) (SP rcz dst dl : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  0 <= dst < 2^64 ->
  mem_inv psegsS m ->
  rw_cells psegsS m S1P_DST_CELL [C8 (Z_to_bv 64 dst)] ->
  0 <= SP < 2^64 ->
  0 <= dl < 2^64 ->
  rw_cells psegsS m (SP + 112) [C8 (Z_to_bv 64 dl)] ->
  (rcz <> 0 \/ 16384 < dl ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S1P_RET_NOTE2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S1P_FMT3) (Z_to_bv 64 rcz) (Z_to_bv 64 dl) (Z_to_bv 64 dl) x15 x16 x17
                       (Z_to_bv 64 rcz) x19 (Z_to_bv 64 S1P_ARMED) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS))) ->
  (rcz = 0 -> dl <= 16384 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S1P_RET_REPORT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S1P_FMT2) (Z_to_bv 64 0) (Z_to_bv 64 dst) (Z_to_bv 64 dl) x15 x16 x17
                       (Z_to_bv 64 rcz) x19 (Z_to_bv 64 S1P_ARMED) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrPS.f_dsl_report) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 rcz) x19 (Z_to_bv 64 S1P_ARMED) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S1P_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RC DR MI AD SPR DLR LC KN KR.
  unfold S1P_RET_NOTE, S1P_RET_NOTE2, S1P_RET_REPORT, S1P_ARMED, S1P_DST_CELL, S1P_FMT2, S1P_FMT3 in *.
  zstep. zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_f B0. try clear B0. zstep. zstep.
    destruct (Z_lt_dec 16384 dl) as [GT|LE].
    + br_t B1. try clear B1. do 6 zstep. exact (KN (or_intror GT)).
    + br_f B1. try clear B1. do 6 zstep. exact (KR eq_refl ltac:(lia)).
  - br_t B0. try clear B0. do 6 zstep. exact (KN (or_introl RNZ)).
Qed.

 
Lemma ps1_s9 : forall (Q : machine_state -> Prop) (SP src dst dl : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= src < 2^64 ->
  0 <= dst < 2^64 ->
  mem_inv psegsS m ->
  rw_cells psegsS m S1P_SRC_CELL [C8 (Z_to_bv 64 src)] ->
  rw_cells psegsS m S1P_DST_CELL [C8 (Z_to_bv 64 dst)] ->
  0 <= SP < 2^64 ->
  0 <= dl < 2^64 ->
  rw_cells psegsS m (SP + 112) [C8 (Z_to_bv 64 dl)] ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 2) (Z_to_bv 64 dst) (Z_to_bv 64 dl) x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 S1P_ARMED) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S1P_KEEP) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 S1P_ARMED) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S1P_RET_REPORT) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SR DR MI AS AD SPR DLR LC K.
  unfold S1P_RET_REPORT, S1P_KEEP, S1P_ARMED, S1P_SRC_CELL, S1P_DST_CELL in *.
  zstep. zstep. zstep. exact K.
Qed.



From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A03_rows.



Lemma ps1_s5 : forall (Q : machine_state -> Prop) (SP VA dl : Z) (v : vmc) (P : list byte) (wlo : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 ->
  rw_cells psegsS m (SP + 112) [C8 wlo] ->
  VAT psegsS m VA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre VA v P ->
  SP + 336 <= VA -> mv_prog v + mv_prog_len v <= SP ->
  (forall (m' : word -> option byte) (z10 z11 z12 : word),
     rw_cells psegsS m' (SP + 112) [C8 (Z_to_bv 64 dl)] ->
     VAT psegsS m' VA (set_pc v (S_A03_rows.s3_pc v 1)) -> u8ro psegsS m' (mv_prog v) P -> mem_inv psegsS m' ->
     munch [(SP + 112, SP + 120); (VA + 16, VA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S1P_RET_FLAG2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) x9 (Z_to_bv 64 VA) z11 z12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 dl) (Z_to_bv 64 (S_A03_rows.s3_byte v P 0 mod 11 - 1)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrPS.f_dsl_flag) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) x9 x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 dl) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S1P_JOIN) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB SL V PB MI PRE VSEP PSEP K.
  unfold S1P_JOIN, S1P_RET_FLAG2 in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 112, SP + 120); (VA + 16, VA + 24)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  vat_open V.
  zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT0|GE0].
  2: { br_t B0. clear B0.
    rewrite (S_A03_rows.s3_byte_out v P 0) in K by lia.
    assert (EPC : S_A03_rows.s3_pc v 1 = mv_pc v) by (unfold S_A03_rows.s3_pc; lia). rewrite EPC in K.
    change (0 mod 11 - 1) with (-1) in K.
    zstep. zstep. zstep.
    eapply K; first [exact PB | exact MU | exact WM | eassumption | (vat_close; eassumption)]. }
  br_f B0. clear B0.
  rewrite (S_A03_rows.s3_byte_in v P 0) in K by lia. rewrite Z.add_0_r in K.
  destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
  pose proof (zbyte_at_range P (mv_pc v)) as BR1.
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegsS _ (mv_prog v) P (mv_pc v) b1 (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RD1.
  zstep.
  do 12 zstep.
  rewrite <- ?ZB1. set (bz := zbyte_at P (mv_pc v)) in *.
  match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] => S_A03_rows.s3_byte_fun bz BR1 (Z.land e 255) 11 end.
  zstep. zstep. zstep. zstep.
  assert (EPC : S_A03_rows.s3_pc v 1 = mv_pc v + 1) by (unfold S_A03_rows.s3_pc; lia). rewrite EPC in K.
  replace (bz mod 11 - 1) with (bz mod 11 + -1) in K by lia.
  eapply K; first [exact PB | exact MU | exact WM | eassumption | (vat_close; eassumption)].
Qed.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS.
Import ListNotations.
Open Scope Z_scope.

Definition A_DSL_OP_NAME : Z := AddrAS.f_dsl_op_name.
Definition A_OPN_TABLE : Z := AddrAS.d_switch__table__dsl_op_name.
Definition OPN_TABLE_LEN : Z := 8 * 49.

 
Definition OPN_PTRS : list Z :=
  [ AddrAS.d___str__134; AddrAS.d___str__135; AddrAS.d___str__136; AddrAS.d___str__137; AddrAS.d___str__138; AddrAS.d___str__139; AddrAS.d___str__140; AddrAS.d___str__141; AddrAS.d___str__142; AddrAS.d___str__143; AddrAS.d___str__144; AddrAS.d___str__145; AddrAS.d___str__146; AddrAS.d___str__147; AddrAS.d___str__148; AddrAS.d___str__149; AddrAS.d___str__150; AddrAS.d___str__151; AddrAS.d___str__80; AddrAS.d___str__152; AddrAS.d___str__153; AddrAS.d___str__154; AddrAS.d___str__155; AddrAS.d___str__156; AddrAS.d___str__157; AddrAS.d___str__158; AddrAS.d___str__159; AddrAS.d___str__160; AddrAS.d___str__161; AddrAS.d___str__162; AddrAS.d___str__163; AddrAS.d___str__164; AddrAS.d___str__165; AddrAS.d___str__166; AddrAS.d___str__167; AddrAS.d___str__168; AddrAS.d___str__169; AddrAS.d___str__170; AddrAS.d___str__171; AddrAS.d___str__172; AddrAS.d___str__173; AddrAS.d___str__174; AddrAS.d___str__175; AddrAS.d___str__176; AddrAS.d___str__177; AddrAS.d___str__178; AddrAS.d___str__179; AddrAS.d___str__180; AddrAS.d___str__181 ].

Definition opn_table_cells (m : word -> option byte) : Prop :=
  rw_cells psegsAS m A_OPN_TABLE (map (fun a => C8 (Z_to_bv 64 a)) OPN_PTRS).

Definition A_dsl_op_name_postA (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (sp lo : Z) (op : N) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (x11 x12 : word) (A : Z) (m' : word -> option byte),
    ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc x1) fc None m' (seg_rom psegsAS)
    /\ munch [(sp - 16, sp)] m m' /\ wmono psegsAS m m' /\ mem_inv psegsAS m' /\ stk psegsAS m' lo sp
    /\ shbase_ok psegsAS m' /\ opn_table_cells m'
    /\ A_nsiteS.strs_hasA A (DslZlibDS.op_nameS op) = true.

Section OpNameSiteSA.
  Context {rc : runConstT}.

Definition A_dsl_op_name_SA_stmt : Prop :=
  forall (RNG : footprint) (op : N) (sp lo : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
         (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x11 x12 : word),
    (28 <= op <= 58)%N ->
    mem_inv psegsAS m -> opn_table_cells m ->
    stk psegsAS m lo sp -> lo + 16 <= sp -> ATOP <= lo ->
    shbase_ok psegsAS m -> shz psegsAS m A_OPN_TABLE OPN_TABLE_LEN ->
    rng RNG lo (sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rng RNG (shadow_of A_OPN_TABLE) (Z.of_nat (nshz A_OPN_TABLE OPN_TABLE_LEN)) ->
    evtF psegsAS RNG (A_dsl_op_name_postA x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc sp lo op m)
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (Z.of_N op)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DSL_OP_NAME) fc None m (seg_rom psegsAS)).
End OpNameSiteSA.

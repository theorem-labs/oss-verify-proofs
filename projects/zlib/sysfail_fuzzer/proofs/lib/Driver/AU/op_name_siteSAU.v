(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LiteralDataAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS.
Import ListNotations.
Open Scope Z_scope.

Definition A_DSL_OP_NAME : Z := AddrAUS.f_dsl_op_name.
Definition A_OPN_TABLE : Z := AddrAUS.d_switch__table__dsl_op_name.
Definition OPN_TABLE_LEN : Z := 8 * 49.

 
Definition OPN_PTRS : list Z :=
  [ AddrAUS.d___str__135; AddrAUS.d___str__136; AddrAUS.d___str__137; AddrAUS.d___str__138; AddrAUS.d___str__139; AddrAUS.d___str__140; AddrAUS.d___str__141; AddrAUS.d___str__142; AddrAUS.d___str__143; AddrAUS.d___str__144; AddrAUS.d___str__145; AddrAUS.d___str__146; AddrAUS.d___str__147; AddrAUS.d___str__148; AddrAUS.d___str__149; AddrAUS.d___str__150; AddrAUS.d___str__151; AddrAUS.d___str__152; AddrAUS.d___str__81; AddrAUS.d___str__153; AddrAUS.d___str__154; AddrAUS.d___str__155; AddrAUS.d___str__156; AddrAUS.d___str__157; AddrAUS.d___str__158; AddrAUS.d___str__159; AddrAUS.d___str__160; AddrAUS.d___str__161; AddrAUS.d___str__162; AddrAUS.d___str__163; AddrAUS.d___str__164; AddrAUS.d___str__165; AddrAUS.d___str__166; AddrAUS.d___str__167; AddrAUS.d___str__168; AddrAUS.d___str__169; AddrAUS.d___str__170; AddrAUS.d___str__171; AddrAUS.d___str__172; AddrAUS.d___str__173; AddrAUS.d___str__174; AddrAUS.d___str__175; AddrAUS.d___str__176; AddrAUS.d___str__177; AddrAUS.d___str__178; AddrAUS.d___str__179; AddrAUS.d___str__180; AddrAUS.d___str__181; AddrAUS.d___str__182 ].

Definition opn_table_cells (m : word -> option byte) : Prop :=
  rw_cells psegsAUS m A_OPN_TABLE (map (fun a => C8 (Z_to_bv 64 a)) OPN_PTRS).

Definition A_dsl_op_name_postA (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (sp lo : Z) (op : N) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (x11 x12 : word) (A : Z) (m' : word -> option byte),
    ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc x1) fc None m' (seg_rom psegsAUS)
    /\ munch [(sp - 16, sp)] m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo sp
    /\ shbase_ok psegsAUS m' /\ opn_table_cells m'
    /\ LiteralDataAU.literal_check A (DslZlibDS.op_nameS op) = true.

Section OpNameSiteSAU.
  Context {rc : runConstT}.

Definition A_dsl_op_name_SAU_stmt : Prop :=
  forall (RNG : footprint) (op : N) (sp lo : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
         (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x11 x12 : word),
    (28 <= op <= 58)%N ->
    mem_inv psegsAUS m -> opn_table_cells m ->
    stk psegsAUS m lo sp -> lo + 16 <= sp -> ATOP <= lo ->
    shbase_ok psegsAUS m -> shz psegsAUS m A_OPN_TABLE OPN_TABLE_LEN ->
    rng RNG lo (sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    rng RNG (shadow_of A_OPN_TABLE) (Z.of_nat (nshz A_OPN_TABLE OPN_TABLE_LEN)) ->
    evtF psegsAUS RNG (A_dsl_op_name_postA x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc sp lo op m)
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (Z.of_N op)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DSL_OP_NAME) fc None m (seg_rom psegsAUS)).
End OpNameSiteSAU.

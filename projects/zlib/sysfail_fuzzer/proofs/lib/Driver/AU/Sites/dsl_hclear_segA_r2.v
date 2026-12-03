(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_hclearA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Definition A_GZCLOSE : Z := AddrAUS.f_gzclose.

Section HclearAr2.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

  Definition dsl_hclear_segA_r2_stmt : Prop :=
    forall (Q : machine_state -> Prop) (RNG : footprint) (vA slot sp lo : Z) (v : vmc) (k p n : Z)
      (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsAUS m vA v -> vmc_wf v -> vA mod 8 = 0 -> amem_rng vA VSIZE -> AddrAUS.img_hi <= vA -> mem_inv psegsAUS m ->
    0 <= slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (k, p, n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m -> shz0 psegsAUS m vA VSIZE -> vhull_ok RNG m vA ->
    stk psegsAUS m lo sp -> ATOP <= lo -> lo <= sp - 4128 -> vA + VSIZE <= lo -> sp mod 16 = 0 -> sp <= 2 ^ 47 ->
    stk_shz0 psegsAUS m sp 4128 ->
    rng RNG lo (sp - lo) -> rng RNG AddrAUS.img_lo (addr! (AddrAUS.img_hi - AddrAUS.img_lo)) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->

    (k = 0 -> forall (m' : mem) (y10 y11 y12 y13 y14 : word),
       VAT psegsAUS m' vA v ->
       munch [(vA + VH_OFF + 24 * slot, vA + VH_OFF + 24 * slot + 24); (sp - 32, sp)] m m' -> wmono psegsAUS m m' ->
       mem_inv psegsAUS m' -> stk psegsAUS m' lo sp ->
       evtF psegsAUS RNG Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 y13 y14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->

    (k <> 0 -> k <> 3 -> k <> 4 -> k <> 5 -> forall (m' : mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       hclr_mem vA slot sp lo v m m' ->
       evtF psegsAUS RNG Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14
                                 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                            F (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->

    (k = 3 -> forall (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       hclr_mem vA slot sp lo v m m' ->
       evtF psegsAUS RNG Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 p) y11 y12 y13 y14
                                 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                            F (Z_to_bv 64 A_DEFLATE_END) fc None m' (seg_rom psegsAUS))) ->

    (k = 4 -> forall (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       hclr_mem vA slot sp lo v m m' ->
       evtF psegsAUS RNG Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 p) y11 y12 y13 y14
                                 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                            F (Z_to_bv 64 A_INFLATE_END) fc None m' (seg_rom psegsAUS))) ->

    (k = 5 -> forall (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       hclr_mem vA slot sp lo v m m' ->
       evtF psegsAUS RNG Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 p) y11 y12 y13 y14
                                 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                            F (Z_to_bv 64 A_GZCLOSE) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 slot) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (Z_to_bv 64 A_DSL_HCLEAR) fc None m (seg_rom psegsAUS)).
End HclearAr2.

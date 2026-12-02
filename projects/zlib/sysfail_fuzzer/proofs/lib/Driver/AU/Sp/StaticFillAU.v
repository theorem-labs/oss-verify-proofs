(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate StaticFillAU to the zlib scripted driver library from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_halts_any_exit/AsanW/F_rsrvshadow.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_stageSU.




 
 
 




From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_u16. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_fill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_stage.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_u32. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_take. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_fillF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_fillFW. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_stgHA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_stgPA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StaticTakeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import StaticCopyAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2_proof.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

 
Lemma land16_smallS : forall v, 0 <= v < 65536 -> Z.land v 65535 = v.
Proof. intros v Hv. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

 
Lemma remu_litS : forall x y, 0 <= x < 2^64 -> 0 < y < 2^64 ->
  mul_div M_REMU (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x mod y).
Proof.
  intros x y Hx Hy. unfold mul_div. rewrite (unsigned_lit y) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  pose proof (Z.mod_pos_bound x y ltac:(lia)) as B.
  apply bv_eq. rewrite bv_modu_unsigned, !unsigned_lit by lia. reflexivity.
Qed.

 
Lemma land32_smallS : forall v, 0 <= v < 4294967296 -> Z.land v 4294967295 = v.
Proof. intros v Hv. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.



Lemma lor_two_bytesS : forall b1 b2, 0 <= b1 < 256 -> 0 <= b2 < 256 ->
  Z.lor (Z.land (Z.shiftl b2 8) 18446744073709551615) b1 = b1 + 256 * b2.
Proof.
  intros b1 b2 H1 H2. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  change (2 ^ 64) with 18446744073709551616. exact (A_take.lor_two_bytesA b1 b2 H1 H2).
Qed.

 
Lemma nshz_subS : forall D n cap, 0 <= D -> 0 < n -> n <= cap -> Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz D n) <= Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz D cap).
Proof.
  intros D n cap H0 H1 H2. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

Section StgF2A.
  Context {rc : runConstT}.
  Variables (Q : machine_state -> Prop) (RNG : footprint) (sp lo vA D cap : Z) (v0 : vmc) (P : list byte) (m0 : mem)
            (F : bvmap 5 word) (fc : bv 32) (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word).
  Local Notation KS res := (stgK Q RNG sp lo vA D cap v0 P m0 F fc x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 res).
  Local Notation WS := (stgW sp vA D cap).

   
  Lemma stg_fillA : forall (vc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc) (m : mem) (c0 junkc : list byte)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 x16 x17 y19 y28 y29 y30 y31 : word),
    KS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_stageSU.fill_src vc P cap) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pre vA vc P -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog vc = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len vc = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m vA vc -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0) P -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo (sp - 48) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (sp - 48) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 c0; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x1] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m D [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat cap) junkc] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch WS m0 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StaticCopyAU.STG_STACK ->
     
    0 <= cap <= 65535 -> lo + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StaticCopyAU.STG_STACK <= sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StaticCopyAU.STG_STACK <= sp -> sp <= 2 ^ 47 ->
    (sp <= vA \/ vA + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE <= lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= vA ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v0 <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v0) -> 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v0 ->
    0 < D -> (AddrAUS.d___asan_shadow_memory_dynamic_address+8<=D /\ AddrAUS.img_hi<=lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng D cap -> D + cap <= lo ->
    (vA + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE <= D \/ D + cap <= vA) -> (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v0 <= D \/ D + cap <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0) ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m D cap -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG D cap -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of D) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz D cap)) ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (sp - lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of vA) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0)) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v0))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (wz (sp - 48)) x3 x4 y5 y6 y7 (wz D) (wz cap) y10 y11 y12 y13 y14 y15 x16 x17
                              (wz vA) y19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                         F (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_stgHA.A_STG_FILL) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
  Proof.
    intros until y31. intros K PRE EPG EPL V PB MI ST FR DC MU0 WM0 SHB0 SZV SZP SZS CAP LOs LOA HM SP47 SEPV RV VIM
      SEPP RPg PLP D0 DIM DAM DLO SEPVD SEPPD SZD FD FDS FIMG FST FV FVS FP FPS.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP).
    rewrite EPL in PL, FEPL. rewrite EPG in PP. rewrite EPG, EPL in SEP.
    unfold STG_STACK in *. unfold A_stgHA.A_STG_FILL.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    replace (sp - 48) with (sp + -48) in * by lia.
     
    pose proof (u8_pre_next vA vc P PRE) as PRE1.
    pose proof (A_take.u16_two_u8A vc P) as [EU16 EPC16].
    pose proof (u8_val_range vc P) as R1. pose proof (u8_val_range (set_pc vc (u8_pc vc)) P) as R2.
    assert (EPG1 : mv_prog (set_pc vc (u8_pc vc)) = mv_prog v0) by (rewrite <- EPG; reflexivity).
    assert (EPL1 : mv_prog_len (set_pc vc (u8_pc vc)) = mv_prog_len v0) by (rewrite <- EPL; reflexivity).
     
    zstep. zstep.
    eapply evtF_cut.
    { eapply (dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (sp + -48) vA vc P lo m F fc);
        [ exact V | rewrite EPG; exact PB | exact MI | exact PRE | exact ST | lia | exact LOA | unfold VSIZE in *; lia
        | rewrite EPG, EPL; lia | rewrite EPL; exact PLP | exact SHB0 | exact SZV | rewrite EPG, EPL; exact SZP
        | exact RV | rewrite EPG, EPL; exact RPg | exact VIM | eapply rng_sub; [exact FST| lia| lia] | exact FIMG
        | exact FV | exact FVS | rewrite EPG, EPL; exact FP | rewrite EPG, EPL; exact FPS ]. }
    intros ms' POST.
    destruct POST as (z1 & z11 & z12 & z13 & z14 & z15 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & ST1
                      & SHB1 & SZV1 & SZP1).
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k')) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k')) with (Z_to_bv 64 k') by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite EPG in PB1. rewrite EPG, EPL in SZP1.
     
    zstep. zstep. zstep.
    eapply evtF_cut.
    { eapply (dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (sp + -48) vA (set_pc vc (u8_pc vc)) P lo m1 F fc);
        [ exact V1 | rewrite EPG1; exact PB1 | exact MI1 | exact PRE1 | exact ST1 | lia | exact LOA
        | unfold VSIZE in *; lia | rewrite EPG1, EPL1; lia | rewrite EPL1; exact PLP | exact SHB1 | exact SZV1
        | rewrite EPG1, EPL1; exact SZP1 | exact RV | rewrite EPG1, EPL1; exact RPg | exact VIM
        | eapply rng_sub; [exact FST| lia| lia] | exact FIMG | exact FV | exact FVS
        | rewrite EPG1, EPL1; exact FP | rewrite EPG1, EPL1; exact FPS ]. }
    intros ms' POST.
    destruct POST as (z1' & z11' & z12' & z13' & z14' & z15' & m2 & -> & MU2b & WM2b & MI2 & V2 & PB2 & ST2
                      & SHB2 & SZV2 & SZP2).
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k')) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k')) with (Z_to_bv 64 k') by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite EPG1 in PB2. rewrite EPG1, EPL1 in SZP2. rewrite <- EPC16 in V2.
     
    assert (MU2 : munch [(vA + 16, vA + 24); (sp + -48 - 16, sp + -48)] m m2) by (eapply munch_trans; [exact MU1| exact MU2b]).
    assert (WM2 : wmono psegsAUS m m2) by (eapply wmono_trans; [exact WM1| exact WM2b]).
    pose proof (u16_bounds (mv_frame_end vc) P (mv_pc vc) PCFE) as [U16R PC1R].
    change (fst (u16_fun (mv_frame_end vc) P (mv_pc vc))) with (u16_val vc P) in U16R.
    change (snd (u16_fun (mv_frame_end vc) P (mv_pc vc))) with (u16_pc vc P) in PC1R.
     
    zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (lor_two_bytesS (u8_val vc P) (u8_val (set_pc vc (u8_pc vc)) P) R1 R2).
    rewrite <- EU16.
    rewrite (land32_smallS (u16_val vc P)) by lia. rewrite remu_litS by lia.
    pose proof (Z.mod_pos_bound (u16_val vc P) (cap + 1) ltac:(lia)) as NB.
    remember (u16_val vc P mod (cap + 1)) as n eqn:En.
     
    assert (BAND2 : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 24); (sp + -48 - 16, sp + -48)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in *. repeat split; try exact I; lia. }
    assert (MU02 : munch WS m0 m2).
    { eapply munch_trans; [exact MU0|]. eapply munch_weaken; [| exact MU2].
      intros x Hx. unfold stgW, STG_STACK in Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & H4 & _).
      repeat split; try exact I; lia. }
    assert (WM02 : wmono psegsAUS m0 m2) by (eapply wmono_trans; [exact WM0| exact WM2]).
    assert (SZS2 : stk_shz0 psegsAUS m2 sp (48 + 4096)).
    { unfold stk_shz0 in *. eapply A_u32.shz0_munch; [| | | exact BAND2| exact SZS| exact MU2]; lia. }
    assert (FR2 : rw_cells psegsAUS m2 (sp - 48) [CB 8 c0; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
    { replace (sp - 48) with (sp + -48) by lia. eapply rw_cells_transport; [exact FR| exact MU2| exact WM2|].
      cbn [disjoint_from cells_size csize Nat.add]. unfold VSIZE in *. repeat split; lia. }
    assert (ST2' : stk psegsAUS m2 lo (sp - 48)) by (replace (sp - 48) with (sp + -48) by lia; exact ST2).
    assert (DC2 : rw_cells psegsAUS m2 D [CB (Z.to_nat cap) junkc]).
    { eapply rw_cells_transport; [exact DC| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize].
      rewrite Nat.add_0_r, Z2Nat.id by lia. unfold VSIZE in *. repeat split; lia. }
     
    zstep.
    destruct (Z.eq_dec n 0) as [N0|NP].
    -  
      first [brF_t Bx; try clear Bx | if_true].
      assert (FS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_stageSU.fill_src vc P cap = ([], set_pc vc (u16_pc vc P))).
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_stageSU.fill_src. rewrite <- En, N0. reflexivity. }
      rewrite FS in K.
      replace (wz n) with (wz (Z.of_nat (@length byte []))) by (rewrite N0; reflexivity).
      replace (sp + -48) with (sp - 48) by lia.
      eapply stg_epi2A; [exact K| lia| exact FST| exact ST2'| exact MI2| exact FR2| exact V2| exact PB2
                        | apply StaticTakeAU.bytes_at_nilS; lia | exact MU02| exact WM02| exact SHB2| exact SZV2| exact SZP2
                        | unfold STG_STACK; exact SZS2].
    - first [brF_f Bx; try clear Bx | if_false].
      assert (SZD2 : shz psegsAUS m2 D cap).
      { eapply A_u32.shz_munch; [| | | exact BAND2| exact SZD| exact MU2]; unfold amem_rng, SHB in DAM; lia. }
       
      zstep. zstep. zstep. zstep.
       
      pose proof (rw_cells_split_CB psegsAUS m2 D [] (Z.to_nat cap) junkc [] [Z.to_nat n; (Z.to_nat cap - Z.to_nat n)%nat]
                    DC2 ltac:(cbn [sum_nat]; lia)) as DCs.
      cbn [mk_CB_cells app] in DCs.
      pose proof (proj1 (Startup_kit.rw_cells_app psegsAUS _ _ [_] _) DCs) as [DClo DChi]. clear DCs DChi.
      set (vc' := set_pc vc (u16_pc vc P)) in *.
      assert (WFc : vmc_wf vc') by (subst vc'; apply u16_wf; assumption).
      assert (ST2s : stk psegsAUS m2 lo (sp + -48)) by exact ST2.
      eapply evtF_cut.
      { eapply (A_fillFW.dsl_fill_above_shadow_cells RNG (sp + -48) vA vc' D n (firstn (Z.to_nat n) junkc) lo m2 F fc);
          [ exact V2 | exact WFc | exact AL | exact RV | exact VIM | exact SZV2 | lia | exact DClo
          | unfold VSIZE in *; lia
          | intros _; split; [exact D0| split; [unfold amem_rng in *; lia| split; [exact (proj1 DIM)|
              eapply (A_fillFW.fill_shz_sub m2 D cap D n); [exact SZD2| lia| lia| lia| lia]]]]
          | exact MI2 | exact ST2s | lia | exact LOA | unfold VSIZE in *; lia | right; lia | exact SHB2
          | eapply rng_sub; [exact FST| lia| lia] | exact FIMG | exact FV | exact FVS
          | intros _; split; [eapply rng_sub; [exact FD| lia| lia]
                             | eapply rng_sub; [exact FDS| lia| pose proof (nshz_subS D n cap ltac:(lia) ltac:(lia) ltac:(lia)); lia]] ]. }
      intros ms' POST.
      destruct POST as (w1 & w5 & w6 & w7 & w10 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & w28 & m' & -> & MU' & WM'
                        & MI' & V' & BS' & ST' & SHB' & SZV' & SZD').
      lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k')) _ _ _ _) =>
        replace (ret_pc (Z_to_bv 64 k')) with (Z_to_bv 64 k') by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      unfold A_fillF.fillWA in MU'.
      set (staged := map (Z_to_bv 8) (fb_list (Z.to_nat n) (mv_rng vc'))) in *.
      assert (LS : length staged = Z.to_nat n) by (subst staged; rewrite length_map, H_stageSU.fb_list_length; reflexivity).
      assert (FS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_stageSU.fill_src vc P cap = (staged, set_rng vc' (fb_last (Z.to_nat n) (mv_rng vc')))).
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_stageSU.fill_src. cbv zeta. rewrite <- En. replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; exact NP).
        reflexivity. }
      rewrite FS in K.
       
      assert (BAND3 : forall x, SHB <= x < HIGHMEM_LO ->
                outside [(vA + 168, vA + 176); (D, D + n); (sp + -48 - 16, sp + -48)] x).
      {  
        intros x Hx. cbn [outside]. clear - Hx RV DAM NB HM CAP.
        unfold amem_rng, SHB, HIGHMEM_LO, VSIZE, StaticCopyAU.STG_STACK in *. repeat split; try exact I; lia. }
      assert (DB' : bytes_at psegsAUS m' D staged).
      { destruct BS' as [[_ BB] _]. cbn [cells_bytes cbytes] in BB. rewrite app_nil_r in BB. exact BB. }
       
      zstep.
      replace (wz n) with (wz (Z.of_nat (length staged))) by (rewrite LS; f_equal; lia).
      replace (sp + -48) with (sp - 48) by lia.
      eapply stg_epi2A; [exact K| lia| exact FST| | exact MI'| | exact V'| | exact DB' | | | | | |].
      + replace (sp - 48) with (sp + -48) by lia. exact ST'.
      + eapply rw_cells_transport; [exact FR2| exact MU'| exact WM'|]. cbn [disjoint_from cells_size csize Nat.add].
        unfold VSIZE in *. repeat split; lia.
      + unfold u8ro in *. eapply bytes_at_transport; [exact PB2| exact MU'|]. rewrite PL. cbn [disjoint_from].
        unfold VSIZE in *. repeat split; lia.
      + eapply munch_trans; [exact MU02|]. eapply munch_weaken; [| exact MU'].
        intros x Hx. unfold stgW, STG_STACK in Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & H4 & _).
        repeat split; try exact I; lia.
      + eapply wmono_trans; [exact WM02| exact WM'].
      + exact SHB'.
      + exact SZV'.
      + eapply A_u32.shz_munch; [| | | exact BAND3| exact SZP2| exact MU']; unfold amem_rng, SHB in RPg; lia.
      + unfold stk_shz0, STG_STACK in *. eapply A_u32.shz0_munch; [| | | exact BAND3| exact SZS2| exact MU']; lia.
  Qed.
End StgF2A.

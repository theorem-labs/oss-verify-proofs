(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require InspectCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState GzqS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A53_state.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzSlotLeafSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A53_slot.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzqStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Section ErrorCall.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.
  Variable gr : mem -> (N -> option ablk3) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Hypothesis LR_GZ53 : SAU_A53_slot.slot_rep53_law librep gr gz_defrep gz_infrep.

  Lemma sa53_gzerror_call : forall (F : actxA) FB RNG d s m c slot g pv off RET
      (Q : machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> ABase.ablk FB (FB + 1024) ->
    FB mod 64 = 0 -> 0 <= off -> off + 4 <= 1024 -> off mod 8 = 0 ->
    fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dinv d -> SAU_A53_state.gzslot53 d c slot g pv ->
    rw_cells psegsAUS m (FB + off) [C4 (wz 0)] -> shz psegsAUS m (FB + off) 4 ->
    rng RNG (FB + off) 4 -> rng RNG (shadow_of FB + off / 8) 1 -> ret_pc (wz RET) = wz RET ->
    (forall msg, GzqLeaf.gzerror_cells psegsAUS m pv (GzStateS.gz_mode g) (GzStateS.gz_err g) msg ->
      forall (m' : mem) (y11 y12 y13 y14 y15 y16 : word),
      -2^31 <= GzqS.gz_errnum g < 2^31 ->
      rw_cells psegsAUS m' (FB + off) [C4 (wz (GzqS.gz_errnum g))] ->
      munch [(FB + off, FB + off + 4); (ac_s1 F - 16, ac_s1 F)] m m' ->
      wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' (ac_lo F) (ac_s1 F) ->
      evtF psegsAUS RNG Q (MS (mkR (wz RET) (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9
        (wz (GzqLeaf.gzerror_ret AddrAUS.d_gzlib____str__1 AddrAUS.d_gzlib____str__2 pv (GzStateS.gz_mode g) (GzStateS.gz_err g) msg))
        y11 y12 y13 y14 y15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        FR (wz RET) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR (wz RET) (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz pv) (wz (FB + off))
        x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        FR (wz AddrAUS.f_gzerror) fc None m (seg_rom psegsAUS)).
  Proof using LR_GZ53.
    intros until x31. intros AOK ESP BK F64 O0 OE O8 FP MC DI SLOT CE SH RQ RS EVEN K.
    destruct (SAU_A53_slot.sa53_err_slot librep gr gz_defrep gz_infrep hp AI LR_GZ53 F FB RNG d s m c slot g pv MC DI SLOT)
      as (msg & GE & BASE & BLK & GF & V & PB & SEP).
    pose proof (ABase.ablk_lin _ _ BK) as (IMG & F0 & FT & FT47).
    pose proof AOK as (_ & ALO & ROOM & SPL & AB47 & _ & _ & TOP & _).
    unfold SAU_DS_FRAME in ESP. unfold ARM_STACK_A in ROOM.
    assert (SPU : bv_unsigned (wz (ac_s1 F)) = ac_s1 F) by (apply unsigned_lit; pose proof (@ATOP_lo rc); lia).
    pose proof FP as (FRNG & _ & FIMG & _).
    apply A_minvA.MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & ST & _).
    change (stk psegsAUS m (ac_lo F) (ac_sp F)) in ST.
    assert (PV : 0 < pv) by (destruct SLOT as (PV & _); lia).
    assert (Q0 : 0 < FB + off) by (unfold ABase.AIMG_HI in IMG; lia).
    assert (SG : shadow_of (FB + off) = shadow_of FB + off / 8) by (rewrite !ShzArithA.shadow_of_div; Z.div_mod_to_equations; lia).
    assert (SZ : Z.of_nat (nshz (FB + off) 4) = 1) by (rewrite ShzArithA.nshz_val by lia; Z.div_mod_to_equations; lia).
    assert (AM : amem_rng (FB + off) 4).
    { unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in BK. unfold amem_rng, HIGHMEM_LO, SHB. lia. }
    assert (STORES : GzqLeaf.gzerror_stores pv (GzStateS.gz_mode g) (FB + off) = true).
    { unfold GzqLeaf.gzerror_stores. change (GzqLeaf.gz_mode_ok (GzStateS.gz_mode g)) with (GzqS.gz_valid g).
      rewrite V, (proj2 (Z.eqb_neq pv 0) ltac:(lia)), (proj2 (Z.eqb_neq (FB+off) 0) ltac:(lia)); reflexivity. }
    assert (EV : GzqS.gz_errnum g = GzStateS.gz_err g) by (unfold GzqS.gz_errnum; rewrite V; reflexivity).
    eapply (InspectCombined.error RNG Q pv (FB + off) (GzStateS.gz_mode g) (GzStateS.gz_err g) msg (ac_lo F)); rewrite ?SPU.
    - exact MI.
    - apply (proj1 (stk_split psegsAUS m (ac_lo F) (ac_s1 F) (ac_sp F) ST ltac:(lia))).
    - lia.
    - lia.
    - eapply ExecF.rng_sub; [exact FRNG|lia|lia].
    - exact FIMG.
    - right. split; [exact GE|]. split; [exact BASE|]. split; [exact BLK|]. split; [exact GF|]. left; lia.
    - right. split; [exact Q0|]. split; [lia|]. split; [exists (wz 0); exact CE|]. split; [clear - O8 F64;Z.div_mod_to_equations;lia|]. split; [exact SH|].
      split; [exact AM|]. split; [exact RQ|]. split; [rewrite SG, SZ; exact RS|]. split; lia.
    - intros m' y11 y12 y13 y14 y15 y16 H. rewrite STORES in H. discriminate.
    - intros m' y11 y12 y13 y14 y15 y16 _ CE' MU WM MI' ST'. rewrite EVEN.
      eapply (K msg GE); rewrite ?EV; try eassumption. destruct GE as (_ & _ & _ & ER & _). exact ER.
  Qed.
End ErrorCall.

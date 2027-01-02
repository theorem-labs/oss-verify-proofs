(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzBufferS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysAbsentOk ZHooksS DslZlibDS DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS A_hsiteSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation evtFA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation choiceDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.choiceDA.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation gz_err := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_err.
#[local] Abbreviation gzbuffer_m := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBufferS.gzbuffer_m.
#[local] Abbreviation K_GZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ.
 
#[local] Abbreviation sz37 sel :=
  (nthN (Z.to_N sel) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.GZ_BUFFER_SIZES 0).
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A37_wdefs.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU SAU_A37_wdefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Local Notation librep := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Local Notation st37c := (BufferContractAU.st37c librep hp AI).
Section Buffer.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  Local Notation ctx37 := (BufferContractAU.ctx37 resv).
  Definition slot (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (sb : bv 8) (w : word) : Prop :=
    FB mod 64 = 0 /\ LK.arm_slotA librep hp AI F FB RNG d s m c sv 304 38 [C4 w] [sb].

  Local Ltac slot37 :=
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.slot_okA, SAU_DS_LOC, SAU_DS_FKN; cbn; lia.

  Lemma open_slot : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word),
    ctx37 F FB sv -> st37c F FB RNG d s m c sv -> exists (sb : bv 8) (w : word), slot F FB RNG d s m c sv sb w.
  Proof.
    intros F FB RNG d s m c sv (_ & _ & _ & F64 & _) (FP & MC & DF & DK). unfold slot.
    destruct (LK.arm_slot_open4A librep hp AI F FB RNG d s m c sv 304 38 ltac:(slot37) FP MC DF DK) as (sb & w & SL).
    exists sb, w. split; [exact F64| exact SL].
  Qed.

  Lemma slot_cells : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (sb : bv 8) (w : word),
    ctx37 F FB sv -> slot F FB RNG d s m c sv sb w ->
    mem_inv psegsAUS m /\ glob_shzSAU m
    /\ rw_cells psegsAUS m (shadow_of FB + 38) [C1 sb] /\ rw_cells psegsAUS m (FB + 304) [C4 w]
    /\ rng RNG (shadow_of FB + 38) 1 /\ rng RNG (FB + 304) 4
    /\ 0 <= FB /\ FB + 512 <= 2^64 /\ FB mod 8 = 0 /\ 0 <= shadow_of FB /\ shadow_of FB + 64 <= 2^64.
  Proof.
    intros F FB RNG d s m c sv sb w (AOK & ESP & BK & _ & LSV & RSV) (F64 & EE).
    destruct (LK.arm_slot_cellsA librep hp AI _ _ _ _ _ _ _ _ _ _ _ _ EE) as (FP & MC & MI & GS & RL & RS).
    destruct (LK.arm_slot_rngA librep hp AI F FB RNG d s m c 304 4 38 1 ltac:(slot37) FP MC) as (R1 & R2).
    destruct (LK.arm_slot_numA FB BK) as (N1 & N2 & N3 & N4).
    assert (I0 : 0 <= AddrAUS.img_hi) by (vm_compute; discriminate).
    split; [exact MI|]. split; [exact GS|]. split; [exact RS|]. split; [exact RL|]. split; [exact R2|]. split; [exact R1|].
    split; [lia|]. split; [lia|]. split; [clear - F64; Z.div_mod_to_equations; lia|]. split; lia.
  Qed.

  Lemma store_shadow : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m m1 : mem) (c : vmc) (sv : list word)
      (sb sb' : bv 8) (w : word),
    ctx37 F FB sv -> slot F FB RNG d s m c sv sb w ->
    munch [(shadow_of FB + 38, shadow_of FB + 39)] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
    rw_cells psegsAUS m1 (shadow_of FB + 38) [C1 sb'] ->
    slot F FB RNG d s m1 c sv sb' w /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m1.
  Proof.
    intros F FB RNG d s m m1 c sv sb sb' w (AOK & ESP & BK & _ & LSV & RSV) (F64 & EE) MU WM MI1 CS1.
    replace (shadow_of FB + 39) with (shadow_of FB + 38 + Z.of_nat (length [sb])) in MU by (cbn; lia).
    destruct (LK.arm_slot_shA librep hp AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(operation_cell) ltac:(operation_cell) F FB RNG d s m m1 c sv 304 38
                [C4 w] [sb] [sb'] AOK ESP BK F64 LSV ltac:(slot37) EE MU WM MI1 CS1 eq_refl) as (SL & PR).
    split; [split; [exact F64| exact SL]| exact PR].
  Qed.

  Lemma store_local : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m m1 : mem) (c : vmc) (sv : list word)
      (sb : bv 8) (w w' : word),
    ctx37 F FB sv -> slot F FB RNG d s m c sv sb w ->
    munch [(FB + 304, FB + 308)] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
    rw_cells psegsAUS m1 (FB + 304) [C4 w'] ->
    slot F FB RNG d s m1 c sv sb w' /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m1.
  Proof.
    intros F FB RNG d s m m1 c sv sb w w' (AOK & ESP & BK & _ & LSV & RSV) (F64 & EE) MU WM MI1 CE1.
    replace (FB + 308) with (FB + 304 + Z.of_nat (cells_size [C4 w])) in MU by (cbn; lia).
    destruct (LK.arm_slot_locA librep hp AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(operation_cell) ltac:(operation_cell) F FB RNG d s m m1 c sv 304 38
                [C4 w] [C4 w'] [sb] AOK ESP BK F64 LSV ltac:(slot37) EE MU WM MI1 CE1 eq_refl) as (SL & PR).
    split; [split; [exact F64| exact SL]| exact PR].
  Qed.

  Lemma close_slot : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (w : word),
    ctx37 F FB sv -> slot F FB RNG d s m c sv (Z_to_bv 8 (-8)) w -> st37c F FB RNG d s m c sv.
  Proof.
    intros F FB RNG d s m c sv w _ (F64 & EE).
    assert (E8 : nth (Z.to_nat 38) SAU_DS_SHPAT 0 = -8) by reflexivity.
    rewrite <- E8 in EE.
    destruct (LK.arm_slot_close1A librep hp AI F FB RNG d s m c sv 304 38 [C4 w] ltac:(slot37) EE) as (FP & MC & DF & DK).
    exact (conj FP (conj MC (conj DF DK))).
  Qed.
  Lemma sizes_table : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (sel : Z),
    ctx37 F FB sv -> st37c F FB RNG d s m c sv -> 0 <= sel < 21 ->
    mem_inv psegsAUS m /\ shz psegsAUS m SA37_TAB 84
    /\ rng RNG (SA37_TAB + 4 * sel) 4 /\ rng RNG (shadow_of (SA37_TAB + 4 * sel)) 1.  Proof.
    intros F FB RNG d s m c sv sel CTX (FP & MC & DF & DK) SEL.
    destruct MC as (LA & LBL & er & MO).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _ & _ & _ & _ & _ & _ & GS & _).
    destruct FP as (_ & _ & IMG & SIMG & _).
    split; [exact MI|]. split.
    - eapply proj1. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.glob_okA m SA37_TAB 84).
      + exact (proj1 GS).
      + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.row_in.
      + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.relro_globA, SA37_TAB. lia.
    - assert (B : AddrAUS.img_lo <= SA37_TAB /\ SA37_TAB + 84 < AddrAUS.img_hi) by (split; vm_compute; congruence).
      split.
      + eapply ExecF.rng_sub'; [exact IMG|lia].
      + eapply ExecF.rng_sub'; [exact SIMG|]. unfold shadow_of in *; rewrite !Z.shiftr_div_pow2 in * by lia. Z.div_mod_to_equations. lia.
  Qed.
End Buffer.

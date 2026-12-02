(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzqS GzqM SysState SysAbsentOk.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A37_wdefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
Local Notation librep := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
  Ltac premise n T :=
    lazymatch n with
    | O => lazymatch T with ?A -> _ => exact A end
    | S ?k => lazymatch T with _ -> ?B => premise k B end
    end.

Section Buffer.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).

  Definition slot (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (sb : bv 8) (w : word) : Prop :=
    FB mod 64 = 0 /\ LK.arm_slotA librep hp AI F FB RNG d s m c sv 304 38 [C4 w] [sb].

  Definition body := @SA_A37_proof.sa37_core rc resv (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io)
    (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
    ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS librep hp AI slot.

  Local Ltac slot37 :=
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.slot_okA, SA_DS_LOC, SA_DS_FKN; cbn; lia.

  Lemma open_slot :
    ltac:(let T := type of body in premise 8%nat T).
  Proof using Type.
    intros F FB RNG d s m c sv (_ & _ & _ & F64 & _) (FP & MC & DF & DK). unfold slot.
    destruct (LK.arm_slot_open4A librep hp AI F FB RNG d s m c sv 304 38 ltac:(slot37) FP MC DF DK) as (sb & w & SL).
    exists sb, w. split; [exact F64| exact SL].
  Qed.

  Lemma slot_cells :
    ltac:(let T := type of body in premise 9%nat T).
  Proof using Type.
    intros F FB RNG d s m c sv sb w (AOK & ESP & BK & _ & LSV & RSV) (F64 & EE).
    destruct (LK.arm_slot_cellsA librep hp AI _ _ _ _ _ _ _ _ _ _ _ _ EE) as (FP & MC & MI & GS & RL & RS).
    destruct (LK.arm_slot_rngA librep hp AI F FB RNG d s m c 304 4 38 1 ltac:(slot37) FP MC) as (R1 & R2).
    destruct (LK.arm_slot_numA FB BK) as (N1 & N2 & N3 & N4).
    assert (I0 : 0 <= AddrAS.img_hi) by (vm_compute; discriminate).
    split; [exact MI|]. split; [exact GS|]. split; [exact RS|]. split; [exact RL|]. split; [exact R2|]. split; [exact R1|].
    split; [lia|]. split; [lia|]. split; [clear - F64; Z.div_mod_to_equations; lia|]. split; lia.
  Qed.

  Lemma store_shadow :
    ltac:(let T := type of body in premise 10%nat T).
  Proof.
    intros F FB RNG d s m m1 c sv sb sb' w (AOK & ESP & BK & _ & LSV & RSV) (F64 & EE) MU WM MI1 CS1.
    replace (shadow_of FB + 39) with (shadow_of FB + 38 + Z.of_nat (length [sb])) in MU by (cbn; lia).
    destruct (LK.arm_slot_shA librep hp AI ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame) F FB RNG d s m m1 c sv 304 38
                [C4 w] [sb] [sb'] AOK ESP BK F64 LSV ltac:(slot37) EE MU WM MI1 CS1 eq_refl) as (SL & PR).
    split; [split; [exact F64| exact SL]| exact PR].
  Qed.

  Lemma store_local :
    ltac:(let T := type of body in premise 11%nat T).
  Proof.
    intros F FB RNG d s m m1 c sv sb w w' (AOK & ESP & BK & _ & LSV & RSV) (F64 & EE) MU WM MI1 CE1.
    replace (FB + 308) with (FB + 304 + Z.of_nat (cells_size [C4 w])) in MU by (cbn; lia).
    destruct (LK.arm_slot_locA librep hp AI ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame) F FB RNG d s m m1 c sv 304 38
                [C4 w] [C4 w'] [sb] AOK ESP BK F64 LSV ltac:(slot37) EE MU WM MI1 CE1 eq_refl) as (SL & PR).
    split; [split; [exact F64| exact SL]| exact PR].
  Qed.

  Lemma close_slot :
    ltac:(let T := type of body in premise 12%nat T).
  Proof using Type.
    intros F FB RNG d s m c sv w _ (F64 & EE).
    assert (E8 : nth (Z.to_nat 38) SA_DS_SHPAT 0 = -8) by reflexivity.
    rewrite <- E8 in EE.
    destruct (LK.arm_slot_close1A librep hp AI F FB RNG d s m c sv 304 38 [C4 w] ltac:(slot37) EE) as (FP & MC & DF & DK).
    exact (conj FP (conj MC (conj DF DK))).
  Qed.
End Buffer.

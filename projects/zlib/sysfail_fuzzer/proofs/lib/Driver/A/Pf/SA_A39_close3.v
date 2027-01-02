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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A39_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A39_walk.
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

Section Arm39Close3.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variable exit_kitA : mem -> Prop.

  

  Definition E39c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (sb : bv 8) (w : word) : Prop :=
    FB mod 64 = 0
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.arm_slotA librep hp AI F FB RNG d s m c sv 272 34 [C4 w] [sb].

   
  Definition ARM39c :=
    @SA_A39_proof.SA_A39_proof rc RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd
      librep hp AI exit_kitA E39c.

   
  Hypothesis LR_FRAME :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with ?A -> _ => exact A end).
  Hypothesis LR_VM :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with _ -> ?A -> _ => exact A end).
  Hypothesis GS_FRAME :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with _ -> _ -> ?A -> _ => exact A end).
  Hypothesis ACI_FILE :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with _ -> _ -> _ -> ?A -> _ => exact A end).
  Hypothesis ACI_BUF :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with _ -> _ -> _ -> _ -> ?A -> _ => exact A end).

   
  Hypothesis FB64_39 : forall (F : actxA) (FB : Z) (sv : list word), SA_A39_proof.ctx39 RESV F FB sv -> FB mod 64 = 0.

  Local Ltac slot39 :=
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.slot_okA, SA_DS_LOC, SA_DS_FKN; cbn; lia.

   
  Lemma FOPEN39_closeSA :
    ltac:(let T := type of ARM39c in lazymatch T with _ -> _ -> _ -> _ -> _ -> _ -> _ -> ?P -> _ => exact P end).
  Proof using FB64_39.
    intros F FB RNG d s m c sv CTX (FP & MC & DF & DK). unfold E39c.
    destruct (LK.arm_slot_open4A librep hp AI F FB RNG d s m c sv 272 34 ltac:(slot39) FP MC DF DK) as (sb & w & SL).
    exists sb, w. split; [exact (FB64_39 F FB sv CTX)| exact SL].
  Qed.

   
  Lemma FCELL39_closeSA :
    ltac:(let T := type of ARM39c in lazymatch T with _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> ?P -> _ => exact P end).
  Proof using Type.
    intros F FB RNG d s m c sv sb w (AOK & ESP & BK & LSV & RSV) (F64 & EE).
    destruct (LK.arm_slot_cellsA librep hp AI _ _ _ _ _ _ _ _ _ _ _ _ EE) as (FP & MC & MI & GS & RL & RS).
    destruct (LK.arm_slot_rngA librep hp AI F FB RNG d s m c 272 4 34 1 ltac:(slot39) FP MC) as (R1 & R2).
    destruct (LK.arm_slot_numA FB BK) as (N1 & N2 & N3 & N4).
    assert (I0 : 0 <= AddrAS.img_hi) by (vm_compute; discriminate).
    split; [exact MI|]. split; [exact GS|]. split; [exact RS|]. split; [exact RL|]. split; [exact R2|]. split; [exact R1|].
    split; [lia|]. split; [lia|]. split; [clear - F64; Z.div_mod_to_equations; lia|]. split; lia.
  Qed.

   
  Lemma FSH39_closeSA :
    ltac:(let T := type of ARM39c in
          lazymatch T with _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> ?P -> _ => exact P end).
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F FB RNG d s m m1 c sv sb sb' w (AOK & ESP & BK & LSV & RSV) (F64 & EE) MU WM MI1 CS1.
    replace (shadow_of FB + 35) with (shadow_of FB + 34 + Z.of_nat (length [sb])) in MU by (cbn; lia).
    destruct (LK.arm_slot_shA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F FB RNG d s m m1 c sv 272 34
                [C4 w] [sb] [sb'] AOK ESP BK F64 LSV ltac:(slot39) EE MU WM MI1 CS1 eq_refl) as (SL & PR).
    split; [split; [exact F64| exact SL]| exact PR].
  Qed.

   
  Lemma FER39_closeSA :
    ltac:(let T := type of ARM39c in
          lazymatch T with _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> ?P -> _ => exact P end).
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F FB RNG d s m m1 c sv sb w w' (AOK & ESP & BK & LSV & RSV) (F64 & EE) MU WM MI1 CE1.
    replace (FB + 276) with (FB + 272 + Z.of_nat (cells_size [C4 w])) in MU by (cbn; lia).
    destruct (LK.arm_slot_locA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F FB RNG d s m m1 c sv 272 34
                [C4 w] [C4 w'] [sb] AOK ESP BK F64 LSV ltac:(slot39) EE MU WM MI1 CE1 eq_refl) as (SL & PR).
    split; [split; [exact F64| exact SL]| exact PR].
  Qed.

   
  Lemma FCLOSE39_closeSA :
    ltac:(let T := type of ARM39c in
          lazymatch T with _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> ?P -> _ => exact P end).
  Proof using Type.
    intros F FB RNG d s m c sv w _ (F64 & EE).
    assert (E8 : nth (Z.to_nat 34) SA_DS_SHPAT 0 = -8) by reflexivity.
    rewrite <- E8 in EE.
    destruct (LK.arm_slot_close1A librep hp AI F FB RNG d s m c sv 272 34 [C4 w] ltac:(slot39) EE) as (FP & MC & DF & DK).
    exact (conj FP (conj MC (conj DF DK))).
  Qed.
End Arm39Close3.

(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame Cells Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg StdioFilesA RTlsA ShadowA StackA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_nsiteS ArmFrameKitSA ASpPresSAU AFpZoneSAU LawsGlueA A_sitesA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hget0_siteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A53_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A53_state.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation wz z := (Z_to_bv 64 z).

Section Sites.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.
  Lemma site_dfk53 : forall F FB RNG d s m c m', actx_okA F ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dfkA FB m ->
    presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' -> dfkA FB m'.
  Proof.
    intros F FB RNG d s m c m' OK MC (HD & (bs & LOC) & SH) PR.
    destruct (proj1 (A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA & LBL & err & MO).
    destruct (ArmFrameKitSA.arm_fb_apartSA librep hp AI F FB RNG d s m c LA LBL err OK MO) as (_ & AP).
    set (G := arm_ctxA F FB).
    assert (Iblk : In (ds_fkblkA FB) (ac_fk G)) by (left; reflexivity).
    assert (B : forall x, FB <= x < FB + 1024 ->
      ABase.ab_addr (ds_fkblkA FB) <= x < ABase.ab_addr (ds_fkblkA FB) + ABase.ab_size (ds_fkblkA FB) /\ ~winVA G x).
    { intros x H. change (FB <= x < FB + 1024 /\ ~(V_A F <= x < V_A F + SAU_V_SIZE)). split; lia. }
    assert (C : forall x, FB <= x < FB + 1024 -> aclientA AI G (winVA G) x).
    { intros x HX. right; right; left. exists (ds_fkblkA FB). exact (conj Iblk (B x HX)). }
    split; [|split].
    - eapply ASpPresSAU.rw_cells_presFA; [exact PR|exact HD|]. intros x HX. apply C. change (FB <= x < FB + 24) in HX. lia.
    - exists bs. eapply ASpPresSAU.rw_cells_presFA; [exact PR|exact LOC|]. intros x HX. apply C.
      change (FB + 32 <= x < FB + 32 + 832) in HX. lia.
    - eapply ASpPresSAU.rw_cells_presFA; [exact PR|exact SH|]. intros x HX.
      change (shadow_of FB <= x < shadow_of FB + 108) in HX.
      set (u := FB + 8 * (x - shadow_of FB)).
      destruct (B u ltac:(unfold u; lia)) as (U & NW).
      right; right; right; right. exists u. split; [right; exists (ds_fkblkA FB); exact (conj Iblk U)|].
      split; [exact NW|]. unfold u. set (k := x - shadow_of FB).
      rewrite ShzArithA.shadow_of_div, (Z.mul_comm 8 k), Z.div_add by lia.
      unfold k. rewrite ShzArithA.shadow_of_div. ring.
  Qed.

End Sites.

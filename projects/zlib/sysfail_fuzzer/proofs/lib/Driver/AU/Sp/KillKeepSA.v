(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAUx.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import KillKitSA.




From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD.



#[local] Abbreviation MDS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation footprintK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.

Lemma implMDA_bindDS : forall {A B} RNG (ma : MDS A) (f : A -> MDS B) (d : DS) s
    (Q1 : A * DS -> PStateA -> footprintK -> machine_state -> Prop) Q ms,
  ImplA.implMDA RNG (ma d) s Q1 ms ->
  (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> ImplA.implMDA RNG' (f a d') s' Q ms') ->
  ImplA.implMDA RNG (bindD ma f d) s Q ms.
Proof.
  intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind; [exact H|].
  intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
Qed.

Lemma implMDA_retDS : forall {A} RNG (a : A) (d : DS) s Q ms,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG (Q (a, d) s RNG) ms ->
  ImplA.implMDA RNG (DslPrimD.ret a d) s Q ms.
Proof.
  intros A RNG a d s Q ms H. unfold DslPrimD.ret, retD.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. exact H.
Qed.

  Lemma sys_cells_agreeSA : forall (m m' : mem) s,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m s ->
    (forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent -> m' (Mem.wa x) = m (Mem.wa x)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' s.
  Proof.
    intros m m' s SC OUT. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.sys_cells in *.
    destruct SC as (H1 & H2 & H3 & H4 & (j & H5) & WF).
    pose proof WF as (L0 & _ & L2 & L3 & _ & L4 & L5 & L6 & _).
    assert (K : forall A cs, rw_cells psegsAUS m A cs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= A ->
                  A + Z.of_nat (cells_size cs) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent -> rw_cells psegsAUS m' A cs).
    { intros A cs H LO HI. eapply rw_cells_agreeA; [exact H|]. intros x Hx. apply OUT. lia. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.FBYTES, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SINK in *.
    split; [| split; [| split; [| split; [| split]]]].
    - apply K; [exact H1| lia|]. cbn [cells_size csize]. lia.
    - apply K; [exact H2| lia|]. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size_app. cbn [cells_size csize].
      rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size_app, ?cells_size_mapC4A, ?cells_size_descA, ?L4, ?L5, ?L6, ?L2.
      unfold SysState.NFD. cbn. lia.
    - apply K; [exact H3| lia|]. rewrite cells_size_CB1A.
      match goal with |- context [Z.of_nat ?n] => let z := eval vm_compute in (Z.of_nat n) in
        replace (Z.of_nat n) with z by (vm_compute; reflexivity) end. lia.
    - apply K; [exact H4| lia|]. rewrite cells_size_CB1A.
      match goal with |- context [Z.of_nat ?n] => let z := eval vm_compute in (Z.of_nat n) in
        replace (Z.of_nat n) with z by (vm_compute; reflexivity) end. lia.
    - exists j. apply K; [exact H5| lia|]. rewrite cells_size_CB1A.
      match goal with |- context [Z.of_nat ?n] => let z := eval vm_compute in (Z.of_nat n) in
        replace (Z.of_nat n) with z by (vm_compute; reflexivity) end. lia.
    - exact WF.
  Qed.

  Lemma sbufs_cellsA_agree : forall (m m' : mem),
    sbufs_cellsA m ->
    (forall x, (AddrAUS.d_sc_io <= x < AddrAUS.d_sc_io + 32769) \/ (AddrAUS.d_sc_file <= x < AddrAUS.d_sc_file + 65536)
               \/ (AddrAUS.d_sc_astr <= x < AddrAUS.d_sc_astr + 40001) \/ (AddrAUS.d_ser_win <= x < AddrAUS.d_ser_win + 32768) -> m' (Mem.wa x) = m (Mem.wa x)) ->
    sbufs_cellsA m'.
  Proof.
    intros m m' ((b0 & H0) & (b1 & H1) & (b2 & H2) & (b3 & H3)) OUT.
    assert (K : forall A n bs z, rw_cells psegsAUS m A [CB n bs] -> Z.of_nat n = z ->
                  (forall x, A <= x < A + z -> m' (Mem.wa x) = m (Mem.wa x)) -> rw_cells psegsAUS m' A [CB n bs]).
    { intros A n bs z H E O. eapply rw_cells_agreeA; [exact H|]. intros x Hx. apply O.
      rewrite cells_size_CB1A, E in Hx. exact Hx. }
    split; [| split; [| split]].
    - exists b0. eapply K; [exact H0| vm_compute; reflexivity|]. intros x Hx. apply OUT. left. exact Hx.
    - exists b1. eapply K; [exact H1| vm_compute; reflexivity|]. intros x Hx. apply OUT. right. left. exact Hx.
    - exists b2. eapply K; [exact H2| vm_compute; reflexivity|]. intros x Hx. apply OUT. right. right. left. exact Hx.
    - exists b3. eapply K; [exact H3| vm_compute; reflexivity|]. intros x Hx. apply OUT. right. right. right. exact Hx.
  Qed.

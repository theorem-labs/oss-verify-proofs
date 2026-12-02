(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState GzBoundS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA ASpPresSA A_minvA ASpKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require SA_s0win.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module AFk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.

 
Tactic Notation "showgl" string(tag) := idtac tag; match goal with |- ?G => idtac G end; fail 1.

 
 
 
 
Definition spw26 (lo : list byte) (k : nat) : word := le_bytes_to_word (firstn 8 (skipn k lo)).
Definition spill0_26 (lo : list byte) : list word := map (spw26 lo) [16; 24; 32; 40; 48; 56; 64; 72; 80]%nat.

Lemma spill0_26_length : forall lo, length (spill0_26 lo) = 9%nat.
Proof. intros lo. reflexivity. Qed.

Lemma dframe_open26 : forall (F : actxA) (FB : Z) (lo mid : list byte) (sv : list word) (m : mem),
  dframeA F FB lo mid sv m ->
  rw_cells psegsAS m (ac_s1 F) [CB 16 (firstn 16 lo)]
  /\ rw_cells psegsAS m (ac_s1 F + 16) (map C8 (spill0_26 lo))
  /\ rw_cells psegsAS m (ac_s1 F + 88) (C8 (wz FB) :: C8 (wz FB) :: CB 16 mid :: map C8 sv).
Proof.
  intros F FB lo mid sv m D. unfold dframeA in D.
  change (CB 88 lo :: C8 (wz FB) :: C8 (wz FB) :: CB 16 mid :: map C8 sv)
    with ([CB 88 lo] ++ (C8 (wz FB) :: C8 (wz FB) :: CB 16 mid :: map C8 sv)) in D.
  apply (proj1 (ABytes.rw_cells_app psegsAS m (ac_s1 F) _ _)) in D. destruct D as (D0 & D1).
  change (Z.of_nat (cells_size [CB 88 lo])) with 88 in D1.
  assert (L : length lo = 88%nat) by (pose proof D0 as [[WF _] _]; clear - WF; cbn [cells_wf cell_wf] in WF; tauto).
  assert (D0' : rw_cells psegsAS m (ac_s1 F) ([CB 16 (firstn 16 lo)] ++ map C8 (spill0_26 lo))).
  { clear D1.
    do 88 (destruct lo as [|? lo]; [discriminate L|]). destruct lo; [|discriminate L].
    unfold spill0_26, spw26 in *.
    eapply (InitMem.rw_cells_recast psegsAS); [exact D0| | |].
    - cbn [app map cells_wf cell_wf firstn skipn length]. repeat split.
    - cbn [app map concat cells_bytes cbytes firstn skipn].
      first [ (rewrite !ABytes.le8_of_bytes by reflexivity; reflexivity)
            | (rewrite !ABytes.le8_of_bytes by reflexivity; rewrite ?app_nil_r; reflexivity)
            | showgl "OPENB" ].
    - first [reflexivity | showgl "OPENS"]. }
  apply (proj1 (ABytes.rw_cells_app psegsAS m (ac_s1 F) _ _)) in D0'. destruct D0' as (E0 & E1).
  change (Z.of_nat (cells_size [CB 16 (firstn 16 lo)])) with 16 in E1.
  split; [exact E0|]. split; [exact E1| exact D1].
Qed.

Lemma dframe_close26 : forall (F : actxA) (FB : Z) (l16 : list byte) (ws : list word) (mid : list byte) (sv : list word) (m : mem),
  length l16 = 16%nat -> length ws = 9%nat ->
  rw_cells psegsAS m (ac_s1 F) [CB 16 l16] -> rw_cells psegsAS m (ac_s1 F + 16) (map C8 ws) ->
  rw_cells psegsAS m (ac_s1 F + 88) (C8 (wz FB) :: C8 (wz FB) :: CB 16 mid :: map C8 sv) ->
  dframeA F FB (l16 ++ concat (map Mem.le8 ws)) mid sv m.
Proof.
  intros F FB l16 ws mid sv m L16 L9 E0 E1 D1. unfold dframeA.
  change (CB 88 (l16 ++ concat (map Mem.le8 ws)) :: C8 (wz FB) :: C8 (wz FB) :: CB 16 mid :: map C8 sv)
    with ([CB 88 (l16 ++ concat (map Mem.le8 ws))] ++ (C8 (wz FB) :: C8 (wz FB) :: CB 16 mid :: map C8 sv)).
  apply (proj2 (ABytes.rw_cells_app psegsAS m (ac_s1 F) _ _)). split.
  - assert (E01 : rw_cells psegsAS m (ac_s1 F) ([CB 16 l16] ++ map C8 ws)).
    { apply (proj2 (ABytes.rw_cells_app psegsAS m (ac_s1 F) [CB 16 l16] (map C8 ws))). split; [exact E0|].
      change (Z.of_nat (cells_size [CB 16 l16])) with 16. exact E1. }
    clear E0 E1 D1.
    do 9 (destruct ws as [|? ws]; [discriminate L9|]). destruct ws; [|discriminate L9].
    eapply (InitMem.rw_cells_recast psegsAS); [exact E01| | |].
    + cbn [cells_wf cell_wf]. repeat split.
      first [ (rewrite length_app, L16; cbn [map concat]; rewrite !length_app, !Mem.length_le8; reflexivity)
            | showgl "CLOSEL" ].
    + cbn [app map concat cells_bytes cbytes]. rewrite ?app_nil_r. first [reflexivity | showgl "CLOSEB"].
    + first [reflexivity | showgl "CLOSES"].
  - change (Z.of_nat (cells_size [CB 88 (l16 ++ concat (map Mem.le8 ws))])) with 88. exact D1.
Qed.

 
 
 
Definition W26 (F : actxA) : list (Z * Z) :=
  [(V_A F + 16, V_A F + 24); (ac_s1 F - 160, ac_s1 F); (ac_s1 F + 16, ac_s1 F + 88)].

Lemma win26 : forall F, ac_s1 F + 88 <= ac_sp F -> win_vs F (ac_s1 F - 160) (W26 F).
Proof.
  intros F H. unfold win_vs, W26.
  repeat (apply Forall_cons; [cbn [fst snd]; first [ (left; unfold SA_V_SIZE; lia) | (right; lia) | showgl "WIN26" ] |]).
  apply Forall_nil.
Qed.

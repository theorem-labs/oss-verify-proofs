(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step CellBridge Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU ASpKitSAU ASpCloseSAU ShzArithA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).

 
Lemma rw_cells_to_CB29 : forall (m : mem) A (cl : list cell),
  rw_cells psegsAUS m A cl -> rw_cells psegsAUS m A [CB (cells_size cl) (cells_bytes cl)].
Proof.
  intros m A cl R. pose proof R as [[WF _] _].
  eapply InitMem.rw_cells_recast; [exact R| | |].
  - cbn [cells_wf cell_wf]. split; [apply cells_bytes_length; exact WF| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

Lemma rw_cells_CB_split3_29 : forall (m : mem) A (N a b : nat) (bs : list byte),
  (a + b <= N)%nat -> rw_cells psegsAUS m A [CB N bs] ->
  rw_cells psegsAUS m A [CB a (firstn a bs)]
  /\ rw_cells psegsAUS m (A + Z.of_nat a) [CB b (firstn b (skipn a bs))]
  /\ rw_cells psegsAUS m (A + Z.of_nat a + Z.of_nat b) [CB (N - a - b) (skipn (a + b) bs)].
Proof.
  intros m A N a b bs H R.
  assert (LB : length bs = N) by (destruct R as [[[W _] _] _]; exact W).
  assert (R3 : rw_cells psegsAUS m A [CB a (firstn a bs); CB b (firstn b (skipn a bs)); CB (N - a - b) (skipn (a + b) bs)]).
  { eapply InitMem.rw_cells_recast; [exact R| | |].
    - cbn [cells_wf cell_wf]. rewrite !length_firstn, !length_skipn, LB. repeat split; lia.
    - cbn [cells_bytes cbytes]. rewrite !app_nil_r.
      replace (skipn (a + b) bs) with (skipn b (skipn a bs)) by (rewrite skipn_skipn; f_equal; lia).
      rewrite firstn_skipn, firstn_skipn. reflexivity.
    - cbn [cells_size csize]. lia. }
  apply (proj1 (rw_cells_app psegsAUS _ _ [_] _)) in R3. destruct R3 as [R0 R3]. cbn [cells_size csize] in R3.
  apply (proj1 (rw_cells_app psegsAUS _ _ [_] _)) in R3. destruct R3 as [R1 R2]. cbn [cells_size csize] in R2.
  repeat rewrite Nat.add_0_r in R1. repeat rewrite Nat.add_0_r in R2.
  split; [exact R0| split; [exact R1| exact R2]].
Qed.

Lemma rw_cells_CB_join3_29 : forall (m : mem) A (a c : nat) (b0 b1 : list byte) (cl : list cell),
  rw_cells psegsAUS m A [CB a b0] -> rw_cells psegsAUS m (A + Z.of_nat a) cl ->
  rw_cells psegsAUS m (A + Z.of_nat a + Z.of_nat (cells_size cl)) [CB c b1] ->
  exists bs, rw_cells psegsAUS m A [CB (a + cells_size cl + c) bs].
Proof.
  intros m A a c b0 b1 cl R0 R1 R2.
  pose proof (rw_cells_to_CB29 m _ cl R1) as R1'.
  assert (R3 : rw_cells psegsAUS m A [CB a b0; CB (cells_size cl) (cells_bytes cl); CB c b1]).
  { apply (proj2 (rw_cells_app psegsAUS _ _ [_] _)). split; [exact R0|]. cbn [cells_size csize]. repeat rewrite Nat.add_0_r.
    apply (proj2 (rw_cells_app psegsAUS _ _ [_] _)). split; [exact R1'|]. cbn [cells_size csize]. repeat rewrite Nat.add_0_r.
    exact R2. }
  exists (b0 ++ cells_bytes cl ++ b1). eapply InitMem.rw_cells_recast; [exact R3| | |].
  - pose proof R3 as [[WF _] _]. cbn [cells_wf cell_wf] in WF |- *.
    destruct WF as (W0 & W1 & W2 & _). split; [| exact I]. rewrite !length_app, W0, W1, W2. lia.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

Lemma cs_mapC8_29 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.

 
Lemma disj1_29 : forall lo hi A n, A + n <= lo \/ hi <= A -> disjoint_from [(lo, hi)] A n.
Proof.
  intros lo hi A n H. cbn.
  first [split; [exact H| exact I] | split; [lia| exact I] | lia].
Qed.

 
Lemma Z_to_le_bytes_of_le29 : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Hb. change (bv_modulus 8) with 256 in Hb.
  pose proof (bytes_le_to_Z_nonneg bs) as N0.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with (2^8).
    apply Z.bits_inj'. intros k Hk. rewrite <- Z.land_ones by lia. rewrite Z.land_spec, Z.lor_spec, Z.shiftl_spec by lia.
    destruct (Z.ltb_spec k 8).
    + rewrite Z.ones_spec_low by lia. rewrite (Z.testbit_neg_r _ (k - 8)) by lia. rewrite orb_false_r, andb_true_r. reflexivity.
    + rewrite (Z.ones_spec_high 8 k) by lia. rewrite andb_false_r.
      rewrite <- (Z.mod_small (bv_unsigned b) (2^8)) by lia. rewrite <- Z.land_ones by lia.
      rewrite Z.land_spec, (Z.ones_spec_high 8 k) by lia.
      rewrite andb_false_r. reflexivity.
  - replace (Z.shiftr (Z.lor (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) 8) with (bytes_le_to_Z bs); [exact IH|].
    rewrite Z.shiftr_lor. rewrite Z.shiftr_shiftl_l by lia. rewrite Z.sub_diag, Z.shiftl_0_r.
    rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_small by lia. rewrite Z.lor_0_l. reflexivity.
Qed.

Lemma rw_cells_CB8_C8_29 : forall m A bs, rw_cells psegsAUS m A [CB 8 bs] -> rw_cells psegsAUS m A [C8 (le_bytes_to_word bs)].
Proof.
  intros m A bs H. pose proof H as [[Hwf _] _]. cbn in Hwf. destruct Hwf as [HL _].
  eapply InitMem.rw_cells_recast; [exact H| cbn; split; exact I| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. unfold le8, word_to_le_bytes, le_bytes_to_word.
  rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  rewrite Z_to_le_bytes_mod by lia. rewrite <- HL at 1. apply Z_to_le_bytes_of_le29.
Qed.

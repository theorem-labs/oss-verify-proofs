(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_diStmtS A_dikitFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inflate InflateCarDef InflateCarrier InflateIeqApi.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA Callee6a CalleeF6a ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_zallocA ArmKeepKitSAU ZLiftSplitA ShadowKitA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA A_ir2StmtS A_i2StmtS A_hookStmtS A_irStmtS A_iinitStmtS HookStateAU A_i2ModelA A_initRepA ZiInitCellA A_i2wStmt A_i2wKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHkStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcU2DtU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_i2wKitA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Local Ltac at_addr X := match type of X with rw_cells _ _ ?a _ => match goal with |- rw_cells _ _ ?g _ =>
                    replace g with a by lia; exact X end end.

Local Ltac tr4 X m' MU WM := match type of X with rw_cells ?sg _ ?a ?cs =>
  let Y := fresh X "_4" in
  assert (Y : rw_cells sg m' a cs)
    by (eapply rw_cells_transport; [exact X| exact MU| exact WM|
          cbn [disjoint_from fst snd cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
          unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK;
          rewrite ?Z.shiftr_div_pow2 by lia; repeat split; try exact I; Z.div_mod_to_equations; lia]) end.

Local Ltac outK := cbn [outside fst snd]; unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK;
             rewrite ?Z.shiftr_div_pow2 by lia; repeat split; try exact I; Z.div_mod_to_equations; lia.

Local Ltac ung H F a :=
  apply unglueA in H; destruct H as [F H]; cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in H;
  match type of H with rw_cells _ _ ?x _ => first [constr_eq x a | replace x with a in H by lia] end.

Lemma c4_eqmA : forall (m : mem) A (w w' : word), bv_unsigned w mod 2^32 = bv_unsigned w' mod 2^32 ->
  rw_cells psegsAUS m A [C4 w] -> rw_cells psegsAUS m A [C4 w'].
Proof.
  intros m A w w' E H. eapply Stdio_pure.rw_cells_recast; [exact H| cbn; tauto| |cbn; reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. unfold le4.
  rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.Z_to_le_bytes_mod 4 (bv_unsigned w) 32) by (cbn; lia).
  rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.Z_to_le_bytes_mod 4 (bv_unsigned w') 32) by (cbn; lia).
  rewrite E. reflexivity.
Qed.

Lemma dt_cellA : forall (m : mem) A (j2 : list byte),
  rw_cells psegsAUS m A [CB 4 (A_diStmtS.sl j2 0 4)] -> rw_cells psegsAUS m A [C4 (wz (ZcU2DtU.dt_of j2))].
Proof.
  intros m A j2 H. pose proof (cb4_cellA m A _ H) as C.
  eapply c4_eqmA; [| exact C].
  unfold ZcU2DtU.dt_of, A_diStmtS.sl. rewrite skipn_O.
  generalize (bytes_le_to_Z (firstn 4 j2)). intros x.
  rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (2 ^ Z.of_N 64) with 18446744073709551616.
  change (4294967296 / 2) with 2147483648. Z.div_mod_to_equations. lia.
Qed.

Lemma bv8_range : forall bs o, (o + 8 <= length bs)%nat -> 0 <= bv8 bs o < 2 ^ 64.
Proof.
  intros bs o L. unfold bv8. split; [apply ZiInitCellA.bytes_le_to_Z_nonneg|].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.bytes_le_to_Z_bound (A_diStmtS.sl bs o 8)) as B.
  rewrite A_dikitFS.sl_len in B by exact L. exact B.
Qed.

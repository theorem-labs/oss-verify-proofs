(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import op_name_siteSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section OpNameSiteSAUProof.
  Context {rc : runConstT}.

  Theorem A_dsl_op_name_SAU : A_dsl_op_name_SAU_stmt.
  Proof.
    unfold A_dsl_op_name_SAU_stmt. intros until x12. intros OP MI TC ST LO LOA SHB0 SZT FSTK FIMG FSH.
    pose proof SHB0 as [GOT SHV]. unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
     
    assert (M7 : (A_OPN_TABLE + OPN_TABLE_LEN - 1) mod 8 = 7) by (vm_compute; reflexivity).
    assert (N49 : nshz A_OPN_TABLE OPN_TABLE_LEN = 49%nat) by (vm_compute; reflexivity).
    destruct SZT as (r & LAST & SZU).
    assert (R0 : r = 0) by (destruct LAST as [->|(R1 & R2)]; [reflexivity| lia]).
    subst r. rewrite shz_bytes_zero in SZU by (vm_compute; congruence). rewrite N49 in SZU, FSH.
    change (Z.of_nat 49) with 49 in FSH.
    pose proof TC as TCc. unfold opn_table_cells, OPN_PTRS in TCc. cbn [map] in TCc.
    unfold A_OPN_TABLE in TCc.
    assert (TSP : AddrAUS.d_switch__table__dsl_op_name + 392 <= sp - 16) by lia.
     
    unfold shadow_of in SZU, FSH. unfold A_OPN_TABLE in SZU, FSH.
    let L := eval vm_compute in (Z.shiftr AddrAUS.d_switch__table__dsl_op_name 3) in
    change (Z.shiftr AddrAUS.d_switch__table__dsl_op_name 3) with L in SZU, FSH;
    set (SB := L + SHB) in *;
    assert (ESB : id (SB = L + SHB)) by reflexivity;
    assert (SSP : SB + 49 <= sp - 16) by (unfold SB, SHB; lia);
    assert (SB0 : 0 <= SB) by (unfold SB, SHB; lia).
    clearbody SB.
    assert (HN49 : Z.of_nat (length (repeat (Z_to_bv 8 0) 49)) = 49) by (rewrite repeat_length; reflexivity).
    pose proof (munch_refl [(sp - 16, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    assert (E : exists k : nat, (k <= 30)%nat /\ op = (28 + N.of_nat k)%N) by (exists (N.to_nat (op - 28)); lia).
    destruct E as (k & Hk & ->). clear OP.
    let row dummy := (
      lazymatch goal with |- context [(28 + N.of_nat ?i)%N] =>
        let op := eval vm_compute in (28 + N.of_nat i)%N in
        let z := eval vm_compute in (Z.of_N op) in
        let slot := eval vm_compute in (z - 10) in
        change (28 + N.of_nat i)%N with op; change (Z.of_N op) with z;
        unfold A_DSL_OP_NAME; zstep; carve_frame 16%nat ST;
        do 5 zstep; let K := fresh "K" in brF_f K; clear K;
        do 9 zstep;
        let v := eval vm_compute in (Z.shiftr (AddrAUS.d_switch__table__dsl_op_name + 8 * slot) 3) in
        replace (v + SHB) with (SB + slot) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity);
        shz_rd SZU slot; do 2 zstep; let K := fresh "K" in brF_f K; clear K;
        do 3 zstep; release_frame FR ST sp; do 2 zstep; apply evtF_done;
        unfold A_dsl_op_name_postA; do 4 eexists;
        split; [reflexivity|]; split; [exact MU|]; split; [exact WM|];
        split; [assumption|]; split; [exact ST|]; split; [split; [exact GOT|exact SHV]|];
        split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|];
        vm_compute; reflexivity
      end) in
    do 31 (destruct k as [|k]; [abstract (row I)|]); lia.
  Qed.
End OpNameSiteSAUProof.

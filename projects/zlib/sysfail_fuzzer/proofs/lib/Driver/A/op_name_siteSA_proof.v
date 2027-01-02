(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import op_name_siteSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section OpNameSiteSAProof.
  Context {rc : runConstT}.

  Theorem A_dsl_op_name_SA : A_dsl_op_name_SA_stmt.
  Proof.
    unfold A_dsl_op_name_SA_stmt. intros until x12. intros OP MI TC ST LO LOA SHB0 SZT FSTK FIMG FSH.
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
    assert (TSP : AddrAS.d_switch__table__dsl_op_name + 392 <= sp - 16) by lia.
     
    unfold shadow_of in SZU, FSH. unfold A_OPN_TABLE in SZU, FSH.
    let L := eval vm_compute in (Z.shiftr AddrAS.d_switch__table__dsl_op_name 3) in
    change (Z.shiftr AddrAS.d_switch__table__dsl_op_name 3) with L in SZU, FSH;
    set (SB := L + SHB) in *;
    assert (ESB : id (SB = L + SHB)) by reflexivity;
    assert (SSP : SB + 49 <= sp - 16) by (unfold SB, SHB; lia);
    assert (SB0 : 0 <= SB) by (unfold SB, SHB; lia).
    clearbody SB.
    assert (HN49 : Z.of_nat (length (repeat (Z_to_bv 8 0) 49)) = 49) by (rewrite repeat_length; reflexivity).
    pose proof (munch_refl [(sp - 16, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    assert (E : exists k : nat, (k <= 30)%nat /\ op = (28 + N.of_nat k)%N) by (exists (N.to_nat (op - 28)); lia).
    destruct E as (k & Hk & ->). clear OP.
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 28) with 28);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 18) 3) in
      replace (v + SHB) with (SB + 18) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 18);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 29) with 29);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 19) 3) in
      replace (v + SHB) with (SB + 19) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 19);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 30) with 30);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 20) 3) in
      replace (v + SHB) with (SB + 20) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 20);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 31) with 31);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 21) 3) in
      replace (v + SHB) with (SB + 21) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 21);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 32) with 32);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 22) 3) in
      replace (v + SHB) with (SB + 22) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 22);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 33) with 33);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 23) 3) in
      replace (v + SHB) with (SB + 23) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 23);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 34) with 34);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 24) 3) in
      replace (v + SHB) with (SB + 24) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 24);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 35) with 35);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 25) 3) in
      replace (v + SHB) with (SB + 25) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 25);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 36) with 36);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 26) 3) in
      replace (v + SHB) with (SB + 26) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 26);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 37) with 37);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 27) 3) in
      replace (v + SHB) with (SB + 27) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 27);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 38) with 38);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 28) 3) in
      replace (v + SHB) with (SB + 28) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 28);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 39) with 39);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 29) 3) in
      replace (v + SHB) with (SB + 29) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 29);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 40) with 40);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 30) 3) in
      replace (v + SHB) with (SB + 30) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 30);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 41) with 41);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 31) 3) in
      replace (v + SHB) with (SB + 31) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 31);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 42) with 42);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 32) 3) in
      replace (v + SHB) with (SB + 32) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 32);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 43) with 43);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 33) 3) in
      replace (v + SHB) with (SB + 33) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 33);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 44) with 44);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 34) 3) in
      replace (v + SHB) with (SB + 34) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 34);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 45) with 45);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 35) 3) in
      replace (v + SHB) with (SB + 35) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 35);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 46) with 46);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 36) 3) in
      replace (v + SHB) with (SB + 36) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 36);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 47) with 47);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 37) 3) in
      replace (v + SHB) with (SB + 37) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 37);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 48) with 48);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 38) 3) in
      replace (v + SHB) with (SB + 38) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 38);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 49) with 49);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 39) 3) in
      replace (v + SHB) with (SB + 39) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 39);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 50) with 50);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 40) 3) in
      replace (v + SHB) with (SB + 40) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 40);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 51) with 51);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 41) 3) in
      replace (v + SHB) with (SB + 41) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 41);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 52) with 52);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 42) 3) in
      replace (v + SHB) with (SB + 42) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 42);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 53) with 53);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 43) 3) in
      replace (v + SHB) with (SB + 43) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 43);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 54) with 54);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 44) 3) in
      replace (v + SHB) with (SB + 44) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 44);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 55) with 55);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 45) 3) in
      replace (v + SHB) with (SB + 45) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 45);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 56) with 56);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 46) 3) in
      replace (v + SHB) with (SB + 46) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 46);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 57) with 57);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 47) 3) in
      replace (v + SHB) with (SB + 47) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 47);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    destruct k as [|k].
    {  
      abstract (
        (lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
        let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end);
        (change (Z.of_N 58) with 58);
        (unfold A_DSL_OP_NAME);
        (zstep);
        (carve_frame 16%nat ST);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (do 9 zstep);
        (let v := eval vm_compute in (Z.shiftr (AddrAS.d_switch__table__dsl_op_name + 8 * 48) 3) in
      replace (v + SHB) with (SB + 48) by (unfold id in ESB; rewrite ESB; vm_compute; reflexivity));
        (shz_rd SZU 48);
        (zstep);
        (zstep);
        (let K := fresh "K" in brF_f K; clear K);
        (zstep);
        (zstep);
        (zstep);
        (release_frame FR ST sp);
        (zstep);
        (zstep);
        (apply evtF_done);
        (unfold A_dsl_op_name_postA);
        (do 4 eexists);
        (split; [reflexivity|]);
        (split; [exact MU|]);
        (split; [exact WM|]);
        (split; [assumption|]);
        (split; [exact ST|]);
        (split; [split; [exact GOT| exact SHV]|]);
        (split; [unfold opn_table_cells, OPN_PTRS; cbn [map]; unfold A_OPN_TABLE; exact TCc|]);
        (vm_compute; reflexivity)). }
    lia.
  Qed.
End OpNameSiteSAProof.

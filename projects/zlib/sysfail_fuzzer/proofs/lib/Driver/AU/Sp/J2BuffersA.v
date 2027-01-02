(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells InitMem Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU AstrZeroA RDriver_ifaceSAU TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pBase A_j2pImg StartupImageA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_j2pDep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysStateBody.
Import ListNotations.
Open Scope Z_scope.

Definition sys_base := TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent.
Lemma sys_scan : zero_scan sys_base 1055832 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Section Entry.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.

  Lemma zero_cells : forall (lo : Z) (size : positive) (a : Z) (n : nat),
    existsb (mimg_covers lo (lo + Zpos size)) asan_mem_facts = true ->
    zero_scan lo (Zpos size) = true ->
    AddrAUS.seg3_lo <= lo -> lo + Zpos size <= AddrAUS.img_hi ->
    lo <= a -> a + Z.of_nat n <= lo + Zpos size ->
    rw_cells psegsAUS m a [CB n (repeat (Z_to_bv 8 0) n)].
  Proof.
    intros lo size a n cover scan lower upper alo ahi.
    rewrite <- (repeat_length (Z_to_bv 8 0) n) at 1.
    apply A_j2pDep.rw_cells_of_bytes; [lia|rewrite repeat_length; lia|].
    intros i hi. rewrite repeat_length in hi. rewrite nth_error_repeat by lia.
    pose proof (j_img_none en inp w V m mo J lo (lo + Zpos size) cover
      (wa (a + Z.of_nat i))) as untouched.
    rewrite wa_unsigned in untouched by lia. specialize (untouched ltac:(lia)).
    assert (byte_ok : s3z (a + Z.of_nat i) = true).
    { replace (a + Z.of_nat i) with (lo + (a + Z.of_nat i - lo)) by lia.
      apply (zero_scan_ok lo (Zpos size) lower upper scan); lia. }
    destruct (s3z_byte _ byte_ok ltac:(lia)) as [readable writable].
    split; [unfold mrd; rewrite untouched; exact readable|unfold wview in *; rewrite untouched; exact writable].
  Qed.

  Lemma sys_initial : RDriver_ifaceSAU.SYSZ_SAU m.
  Proof.
    assert (ZR : forall n a, sys_base <= a -> a + Z.of_nat n <= TrampSysStmt.SYS_END AddrAUS.d_fabsent ->
         rw_cells psegsAUS m a [CB n (repeat (Z_to_bv 8 0) n)]).
    { intros n a lower upper. apply (zero_cells sys_base 1055832 a n).
      - vm_compute; reflexivity.
      - exact sys_scan.
      - unfold sys_base, TrampSysStmt.PLAN_TAB; lia.
      - unfold sys_base, TrampSysStmt.PLAN_TAB; lia.
      - exact lower.
      - exact upper. }
    unfold RDriver_ifaceSAU.SYSZ_SAU, TrampSysStmtSAU.sys_cells, TrampSysStmt.sys_cells.
    unfold sys_base in ZR.
    split.
    { apply (InitMem.rw_cells_recast psegsAUS m _ [CB 1 (repeat (Z_to_bv 8 0) 1)]).
      - apply ZR; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; cbn; lia.
      - cbn; repeat split; exact I.
      - vm_compute; reflexivity.
      - vm_compute; reflexivity. }
    split.
    { apply (InitMem.rw_cells_recast psegsAUS m _ [CB 1616 (repeat (Z_to_bv 8 0) 1616)]).
      - apply ZR; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; cbn; lia.
      - cbn; repeat split; exact I.
      - vm_compute; reflexivity.
      - vm_compute; reflexivity. }
    split.
    { replace (map (Z_to_bv 8) (concat (SysState.s_tab SysState.sys_zero))) with (repeat (Z_to_bv 8 0) 1536) by (vm_compute; reflexivity).
      apply ZR; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SYS_END; cbn; lia. }
    split.
    { assert (EF : Z.of_nat 1048576 = 1048576) by (vm_compute; reflexivity).
      assert (EN : 1048576%nat = Z.to_nat SysState.FILE_MAX)
        by (apply Nat2Z.inj; rewrite Z2Nat.id by (unfold SysState.FILE_MAX; lia); vm_compute; reflexivity).
      replace (map (Z_to_bv 8) (SysState.s_bytes SysState.sys_zero)) with (repeat (Z_to_bv 8 0) 1048576)
        by (cbn [SysState.s_bytes SysState.sys_zero]; rewrite map_repeat; rewrite <- EN; reflexivity).
      apply ZR; rewrite ?EF; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SYS_END; lia. }
    split.
    { exists (repeat (Z_to_bv 8 0) 4096).
      apply ZR; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SINK, TrampSysStmt.SYS_END; cbn; lia. }
    exact SysStateBody.sys_wf_zero.

  Qed.

  Lemma scratch_initial : ArmStmtSAU.sbufs_cellsA m.
  Proof.
    unfold ArmStmtSAU.sbufs_cellsA.
    repeat match goal with |- _ /\ _ => split end;
      match goal with |- exists _, rw_cells _ _ ?a [CB ?n _] =>
        exists (repeat (Z_to_bv 8 0) n);
        let size := eval vm_compute in (Pos.of_nat n) in
        apply (zero_cells a size a n);
        [vm_compute; reflexivity | vm_cast_no_check (eq_refl true) | lia | lia | lia | apply Z.le_refl]
      end.
  Qed.

  Lemma astr_initial : AstrZeroA.ASTRZA m.
  Proof.
    apply AstrZeroA.ASTRZA_init. intros a Ha.
    eapply (j_img_none en inp w V m mo J AddrAUS.d_sc_astr (AddrAUS.d_sc_astr+40001));
      [vm_compute; reflexivity|rewrite wa_unsigned by lia; exact Ha].
  Qed.
End Entry.

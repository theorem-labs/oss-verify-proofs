(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg SchedRepSAU GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AciLocaleSAU.
Import ListNotations.
Open Scope Z_scope.



Lemma gzv_top_nx8AU : forall lo : Z,
  orb (Z.leb (lo + 8) (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)) (Z.leb (TrampSysStmt.SYS_END AddrAUS.d_fabsent) lo) = true ->
  orb (Z.leb (lo + 8) (GzCallInstSAU.gzc_errno_addrA (Z_to_bv 64 GzCallInstSAU.gzc_RATPA))) (Z.leb (GzCallInstSAU.gzc_errno_addrA (Z_to_bv 64 GzCallInstSAU.gzc_RATPA) + 4) lo) = true ->
  orb (Z.leb (lo + 8) DAUSImg.PAEF_BLOCK) (Z.leb (DAUSImg.PAEF_BLOCK + 24) lo) = true ->
  orb (Z.leb (lo + 8) DAUSImg.PAEF_EXT) (Z.leb (DAUSImg.PAEF_EXT + 4096) lo) = true ->
  forall x, lo <= x < lo + 8 ->
  ~ GzCallAU.gz_xsysA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
      (Z_to_bv 64 GzCallInstSAU.gzc_RATPA) x.
Proof.
  intros lo S E B Xr x Hx.
  apply Bool.orb_true_iff in S. apply Bool.orb_true_iff in E.
  apply Bool.orb_true_iff in B. apply Bool.orb_true_iff in Xr.
  unfold GzCallAU.gz_xsysA. intros [H | [H | H]].
  - unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in H, S.
    destruct S as [S | S]; apply Z.leb_le in S; lia.
  - destruct E as [E | E]; apply Z.leb_le in E; lia.
  - unfold SchedRepSAU.sched_fpSAU in H.
    destruct B as [B | B]; apply Z.leb_le in B; destruct Xr as [Xr | Xr]; apply Z.leb_le in Xr; lia.
Qed.



Lemma gzv_top_locpin_xsysAU :
  GzCallAU.GZA_LOCPIN_XSYS GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_RATPA AciLocaleSAU.LOCP_SAU.
Proof.
  unfold GzCallAU.GZA_LOCPIN_XSYS, GzCallAU.gz_locale_fpA. intros a [Ha | Ha].
  - refine (gzv_top_nx8AU (bv_unsigned (Z_to_bv 64 GzCallInstSAU.gzc_RATPA) - 48) _ _ _ _ a ltac:(lia));
      vm_compute; reflexivity.
  - refine (gzv_top_nx8AU (AciLocaleSAU.LOCP_SAU + 40) _ _ _ _ a ltac:(lia)); vm_compute; reflexivity.
Qed.

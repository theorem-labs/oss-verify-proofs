(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SAU_fr_RK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzArmCallFsAU.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Local Notation AI := AInstanceFSAU.AI_SA.

Section Call.
  Context {rc : runConstT}.
  Local Notation buffer x := (AddrAUS.d_sc_astr <= x < AddrAUS.d_sc_astr+40001).
  Lemma keep blocks sp (window : Z -> Prop) m m' :
    C.gzc_apresA AI blocks sp
      (fun x => window x \/ GzCallAU.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (Z_to_bv 64 RATP_A) x) m m' ->
    (forall x, buffer x -> ~ window x) -> SAU_fr_RK.astr_keepSAU m m'.
  Proof.
    intros preserved outside x range.
    assert (aci : exists iv, In iv (H.aci AI) /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv) by operation_cell.
    destruct aci as (iv & listed & lo & hi).
    pose proof (GzArmCallFsAU.dslcb_ok AddrAUS.d_sc_astr 40001 x eq_refl range) as bounds.
    assert (word : 0<=x<2^64).
    { assert (0<=AddrAUS.d_sc_astr) by (apply Z.leb_le;reflexivity).
      assert (AddrAUS.d_sc_astr+40001<=2^64) by (apply Z.leb_le;reflexivity). lia. }
    apply preserved; [exact word|right;left;exists iv;split;[exact listed|lia]|].
    intros [changed|system]; [exact (outside x range changed)|].
    exact (GzArmCallFsAU.xoffb_ok AddrAUS.d_sc_astr 40001 x eq_refl range system).
  Qed.

  Lemma blocks_apart L R st blocks m :
    H.AHEAP AI L R st blocks m -> forall x, buffer x ->
    ~ ABase.in_block blocks x.
  Proof.
    intros heap x range (block & listed & inside).
    pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap listed) as (image & _).

    assert (AddrAUS.d_sc_astr+40001<=ABase.AIMG_HI) by (apply Z.leb_le;reflexivity). lia.
  Qed.
End Call.

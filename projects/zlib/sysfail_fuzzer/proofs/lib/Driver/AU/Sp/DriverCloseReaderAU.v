(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzStateS GzCloseRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Inflate DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallInstSAU GzCloseFullSAU GzRepsCAU GzRepsCellsAU GzRepsCKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AInstanceIshzSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCloseRInstAU GzLocpinXsysTopAU GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU DriverCloseDepthA.
Import ListNotations.
Local Open Scope Z_scope.

Lemma reader_buffers m L p g : GzRhinvCAU.gz_rhinvCA m L p g -> GzStateS.gz_size g <> 0 ->
  (exists b v, GzStateS.gz_in g = Some (b,v)) /\ (exists b v, GzStateS.gz_out g = Some (b,v)) /\
  exists z s, GzStateS.gz_strm g = GzStateS.GzInf z s /\ Inflate.inflateStateCheck s = false.
Proof.
  intros (H & _) size. destruct (GzReadM.gz_rhinv_bufs g H size) as (hi & ho & z & st & stream).
  split; [exact hi|]. split; [exact ho|]. exists z, st. split; [exact stream|].
  apply GzCloseRunNoWf.car_check.
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & car & _).
  exact (proj1 (car z st stream)).
Qed.

Section Close.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA
    GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => AMalloc_iface.aresv_ok L resv)).
  #[local] Abbreviation spec f := (base f resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA
    DriverCloseDepthA.depth AciLocaleSAU.LOCP_SAU).
  Local Ltac region := rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity.
  Local Ltac trace :=
    let L := fresh in let ok := fresh in intros L ok; repeat split;
    apply (ArmStmtSAU.atraces_inA L _ ok); unfold ArmStmtSAU.ATRACES_A; repeat first [left; reflexivity | right].
  Local Ltac law :=
    first [exact reader_buffers |exact GzRepsCellsAU.gz_infrepCA_zcells
      |exact GzRepsCKeepAU.gz_infrepCA_keepA |exact AInstanceIshzSAU.AI_SA_free_ishz
      |exact GlobalShadowAU.gs_frame_AI_SA |exact GzLocpinXsysTopAU.gzv_top_locpin_xsysAU
      |solve [region] |solve [split; region]
      |solve [trace] |solve [lazymatch goal with |- _ <= _ => idtac | |- _ /\ _ => split end; apply Z.leb_le; reflexivity]].
  Theorem reader : spec (@GzCloseFullSAU.gzclose_r_spec_sAU_stmt rc).
  Proof. apply GzCloseRInstAU.gzclose_r_instAU; law. Qed.
End Close.

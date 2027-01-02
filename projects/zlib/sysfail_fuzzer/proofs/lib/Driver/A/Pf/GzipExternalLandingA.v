(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Cells Mem Step MState ZBridge RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA GzWrite_m GzCompModelL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzDeflBridgeP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzStateA GzRepsCA GzRepsCKeepA GzStateKeepA GzCallA GzCallInstSA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipCompressErrorStateA GzipCompEntryA.
Import ListNotations.
Local Open Scope Z_scope.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.



From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDeflCvSA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDeflateInvokeA GzipDeflateTestA GzipStreamWindowA GzCompPfA GzCompPf2A GzCompPf3A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require A.GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipDeflateCells.
Local Opaque deflate_gm.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDeflateLandingA GzipExternalInvokeA.
Section Branch.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation depth := GzStackDepthsSA.DEFL_STACK_SA.
  #[local] Abbreviation back := (wz GzCompPf3A.GZC_1296).
  #[local] Abbreviation cpre := (@GzDeflCvSA.cpreA rc (Heap.AHEAP AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA
    ArmStmtSA.atraces_okA (fun L => Heap.aresv_ok L resv)).
  #[local] Abbreviation cpost := (@GzDeflCvSA.cpostA rc (Heap.AHEAP AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA
    GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA).
  #[local] Abbreviation entry := (GzipCompEntryA.gzcm_entryA (Heap.AHEAP AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => Heap.aresv_ok L resv) GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
    GzCallInstSA.gzc_sys_pre_lawA (GzCallInstSA.gzc_aheap_below_lawA AI) (GzCallInstSA.gzc_aheap_fp_lawA AI)
    GzCallInstSA.gzc_rt_shbase_lawA (GzCallInstSA.gzc_aheap_above_imgA AI)).
  #[local] Abbreviation handle := (GzWriteSA.gz_whandle_cA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
  #[local] Abbreviation slot := 136.

  Lemma call_and_test D T ticks L R st d LB LBL FK m lo B caller sp site_ra gp tp F fc g p ext flush first last old
      t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 saved scratch s7 s8 s9 t3 t4 t5 t6 :
    let SP := bv_unsigned sp in
    288+depth <= D -> cpre D T L R m st d LB LBL FK caller sp tp fc lo B ->
    cpre depth ticks L R m st d LB LBL FK back (wz (SP-288)) tp fc lo B ->
    handle m d LBL p g -> gz_size g <> 0 -> gz_direct g = 0 ->
    ((gz_avail_in g = 0 \/ exists q, gz_next_in g = GpBuf q) \/ GzipExternalInvokeA.source L R m d LB LBL FK p g ext (wz (SP-288)) tp) -> 0 <= flush <= 5 ->
    rw_cells psegsAS m (SP-288) (first ++ C8 old :: last) ->
    Z.of_nat (cells_size first) = 288-slot -> Z.of_nat (cells_size (first ++ C8 old :: last)) = 288 ->
    evtF psegsAS R (GzipDeflateLandingA.landed D L R st d LB LBL FK m lo B sp gp tp s0 s2 s3 saved s7 s8 s9 p g ext flush first last)
      (GzCompPfA.gzc_any site_ra SP gp tp t0 t1 t2 s0 (wz (p+136)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
       saved scratch (wz (shadow_of p+21)) s7 s8 s9 (wz flush) (wz (p+168)) t3 t4 t5 t6 F GzCompPf3A.GZC_1272 fc m).
  Proof.
    intros SP room pre inner handle0 size direct internal flags frame prefix span.
    pose proof handle0 as (_ & rep & _ & _ & owned).
    assert (dpos : 0 < depth) by (apply Z.ltb_lt; reflexivity).
    destruct (entry D T 288 L R m st d LB LBL FK caller sp tp fc lo B p g ltac:(clear -room dpos; lia) pre rep owned)
      as (_ & _ & _ & _ & _ & _ & fp & (pos & _) & _).
    pose proof (GzipCompEntryA.gzcm_fieldsA _ _ _ _ _ _ rep) as (_ & _ & _ & _ & block).
    eapply evtF_cut.
    - destruct internal as [internal|internal]; [eapply GzipDeflateInvokeA.at_site|eapply GzipExternalInvokeA.at_site]; eassumption.
    - intros ms returned. eapply (GzipDeflateLandingA.test_return resv D T); eassumption.
  Qed.
End Branch.

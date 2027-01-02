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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzStateAU GzRepsCAU GzRepsCKeepAU GzLeafKeepAU GzCallAU GzCallInstSAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipCompressErrorStateAU GzipCompEntryAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.



From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDeflCvSAU ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDeflateInvokeAU GzipDeflateTestAU GzipStreamWindowAU GzCompPfAU GzCompPf2AU GzCompPf3AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require A.GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipDeflateCells.
Local Opaque deflate_gm.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDeflateLandingAU GzipExternalInvokeAU.
Section Branch.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation depth := GzStackDepthsSA.DEFL_STACK_SA.
  #[local] Abbreviation back := (wz GzCompPf3AU.GZC_1400).
  #[local] Abbreviation cpre := (@GzDeflCvSAU.cpreA rc (Heap.AHEAP AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
    GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
    ArmStmtSAU.atraces_okA (fun L => Heap.aresv_ok L resv)).
  #[local] Abbreviation cpost := (@GzDeflCvSAU.cpostA rc (Heap.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA
    GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).
  #[local] Abbreviation entry := (GzipCompEntryAU.gzcm_entryAU (Heap.AHEAP AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
    GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => Heap.aresv_ok L resv) GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA
    GzCallInstSAU.gzc_sys_pre_lawA (GzCallInstSAU.gzc_aheap_below_lawA AI) (GzCallInstSAU.gzc_aheap_fp_lawA AI)
    GzCallInstSAU.gzc_rt_shbase_lawA (GzCallInstSAU.gzc_aheap_above_imgA AI)).
  #[local] Abbreviation handle := (GzWriteSAU.gz_whandle_cAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
  #[local] Abbreviation slot := 160.

  Lemma call_and_test D T ticks L R st d LB LBL FK m lo B caller sp site_ra gp tp F fc g p ext flush first last old
      t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 saved scratch s7 s8 s9 t3 t4 t5 t6 :
    let SP := bv_unsigned sp in
    272+depth <= D -> cpre D T L R m st d LB LBL FK caller sp tp fc lo B ->
    cpre depth ticks L R m st d LB LBL FK back (wz (SP-272)) tp fc lo B ->
    handle m d LBL p g -> gz_size g <> 0 -> gz_direct g = 0 ->
    ((gz_avail_in g = 0 \/ exists q, gz_next_in g = GpBuf q) \/ GzipExternalInvokeAU.source L R m d LB LBL FK p g ext (wz (SP-272)) tp) -> 0 <= flush <= 5 ->
    rw_cells psegsAUS m (SP-272) (first ++ C8 old :: last) ->
    Z.of_nat (cells_size first) = 272-slot -> Z.of_nat (cells_size (first ++ C8 old :: last)) = 272 ->
    evtF psegsAUS R (GzipDeflateLandingAU.landed D L R st d LB LBL FK m lo B sp gp tp s0 s2 s3 saved s7 s8 s9 p g ext flush first last)
      (GzCompPfAU.gzc_any site_ra SP gp tp t0 t1 t2 s0 (wz (p+136)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
       scratch (wz flush) saved s7 s8 s9 (wz (p+168)) (wz (shadow_of p+21)) t3 t4 t5 t6 F GzCompPf3AU.GZC_1376 fc m).
  Proof.
    intros SP room pre inner handle0 size direct internal flags frame prefix span.
    pose proof handle0 as (_ & rep & _ & _ & owned).
    assert (dpos : 0 < depth) by (apply Z.ltb_lt; reflexivity).
    destruct (entry D T 272 L R m st d LB LBL FK caller sp tp fc lo B p g ltac:(clear -room dpos; lia) pre rep owned)
      as (_ & _ & _ & _ & _ & _ & fp & (pos & _) & _).
    pose proof (GzipCompEntryAU.gzcm_fieldsAU _ _ _ _ _ _ rep) as (_ & _ & _ & _ & block).
    eapply evtF_cut.
    - destruct internal as [internal|internal]; [eapply GzipDeflateInvokeAU.at_site|eapply GzipExternalInvokeAU.at_site]; eassumption.
    - intros ms returned. eapply (GzipDeflateLandingAU.test_return resv D T); eassumption.
  Qed.
End Branch.

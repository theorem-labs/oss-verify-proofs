(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Frame Step MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL GzWrite_m ZHooksS GzipOutputState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP ZliftSKitP.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require A.GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzCallA GzDeflCvSA GzCallInstSA GzRepsCA GzWriteSA
  GzDpostSeqA AsanW.AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipErrorDeniedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCompPfA GzCompPf2A GzipFlagStoreA GzipCompressedStartA GzipCompEntryA GzipOutputHandleA GzipCompressErrorStateA GzipRuntimePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCompPf5A GzipLoopRoundA GzipWriteSetupA GzipStreamWindowA GzipLoopFinishA.
Import ListNotations.
Local Open Scope Z_scope.
Module NativeLayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).



Section Setup.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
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





  Definition site ra SP gp tp t0 t1 t2 p flush a0 a1 a2 a3 a4 a5 a6 a7 s3 kept s11 t3 t4 t5 t6 F fc m :=
    GzCompPfA.gzc_ms1 ra SP gp tp t0 t1 t2 (wz (p+104)) (wz (p+136)) p (wz flush) a0 a1 a2 a3 a4 a5 a6 a7
      (wz (shadow_of p+13)) s3 kept (wz (shadow_of p+13)) s11 t3 t4 t5 t6 F GzCompPf2A.GZC_688 fc m.

  Lemma from_reset D T L R LB LBL FK lo B m0 st d0 g0 p m d g fc0 fc flush caller sp gp tp
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 scratch kept lastreg t3 t4 t5 t6 F ja jb extra :
    let SP := bv_unsigned sp in
    288<=D -> cpre D T L R m0 st d0 LB LBL FK caller sp tp fc0 lo B ->
    GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m0 tp -> handle m0 d0 LBL p g0 ->
    gz_size g<>0 -> gz_direct g=0 ->
    GzipLoopRoundA.checkpoint D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc ->
    rw_cells psegsAS m (SP-288) (GzipCompressedStartA.setup_frame ja jb extra (wz flush) p caller s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
    evtF psegsAS R (fun ms => exists first last,
      GzipCompressedStartA.layout first last p flush caller s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 /\
      GzipLoopRoundA.loop D L R LB LBL FK lo B m0 st d0 g0 p d g flush 0 first last sp gp tp ms)
      (site ra SP gp tp t0 t1 t2 p flush a0 a1 a2 a3 a4 a5 a6 a7 scratch kept lastreg t3 t4 t5 t6 F fc m).
  Proof.
    intros SP room pre pin h0 size direct point frame. pose proof h0 as (_ & rep0 & _ & _ & owned).
    destruct (entry D T 288 L R m0 st d0 LB LBL FK caller sp tp fc0 lo B p g0 ltac:(clear -room;lia) pre rep0 owned)
      as (_ & _ & (low & _ & high & upper & _) & [img extent] & apart & _ & fp & (pos & _) & _).
    fold SP in low,high,upper,extent,apart. pose proof point as (post & (h & _) & _).
    destruct (GzipCompEntryA.gzcm_fieldsA _ _ _ _ _ _ (proj1 (proj2 h))) as (_ & _ & _ & _ & block).
    destruct (GzipStreamWindowA.buffers _ _ m d LB LBL p g h size direct)
      as (z & ds & b & bs & k & q & source & tail & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ao_bound & cursors & _).
    destruct cursors as (_ & _ & _ & ao_cell).
    replace (p+136+AddrAS.o_z_stream__avail_out) with (p+168) in ao_cell by ring.
    unfold site. eapply (GzCompPf5A.gzc_p688A R _ p (gz_avail_out g) SP m F fc);
      [exact img|exact extent|exact (proj1 (proj2 (proj1 post)))|exact high|exact upper|exact pos|exact block|exact fp|
       exact apart|exact frame|exact ao_cell|exact ao_bound|].
    intros m2. intros until 1. intros mono live block2 frame2 out2.
    assert (next : GzipLoopRoundA.checkpoint D sp tp L R LB LBL FK lo B m0 st d0 g0 p m2 d g fc).
    { eapply (GzipWriteSetupA.stack_change resv D T); first [exact room|exact pre|exact pin|exact h0|exact point|
        eassumption|reflexivity]. }
    apply evtF_done. lazymatch type of frame2 with rw_cells _ _ _ ?cs =>
      exists (firstn 19 cs),(skipn 20 cs) end. split.
    - unfold GzipCompressedStartA.layout.
      Ltac layout_fields n :=
        unfold GzipCompressedStartA.structure; split; [reflexivity|]; intro; split; [reflexivity|]; split;
        [unfold GzipLoopFinishA.frame_shape; split;
          [lazymatch goal with |- exists _, ?all = _ /\ _ => exists (firstn n all); split; reflexivity end|
           repeat split; first [reflexivity|apply Nat.ltb_lt; reflexivity]]|
         unfold GzipCompressedStartA.fields; repeat constructor; first [reflexivity|apply Nat.ltb_lt; reflexivity]].
      split; [layout_fields 23%nat|].
      lazymatch type of frame2 with rw_cells _ _ _ ?raw =>
        exists (firstn 6 raw),(nth 6 raw (CB 0 [])),(skipn 7 (firstn 19 raw)) end.
      split; [reflexivity|]. split; [first [left; eexists; reflexivity|right; eexists; reflexivity]|].
      split; [reflexivity|]. intros new_word. layout_fields 23%nat.
    - unfold GzipLoopRoundA.loop. do 19 eexists. split; [exact next|]. split; [exact frame2|reflexivity].
  Qed.
End Setup.

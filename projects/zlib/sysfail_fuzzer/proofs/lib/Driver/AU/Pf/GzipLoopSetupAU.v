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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallAU GzDeflCvSAU GzCallInstSAU GzRepsCAU GzWriteSAU
  GzDpostSeqAU AsanW.AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipErrorDeniedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCompPfAU GzCompPf2AU GzipFlagStoreAU GzipCompressedStartAU GzipCompEntryAU GzipOutputHandleAU GzipCompressErrorStateAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCompPf4AU GzipLoopRoundAU GzipWriteSetupAU GzipStreamWindowAU GzipLoopFinishAU.
Import ListNotations.
Local Open Scope Z_scope.
Module NativeLayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).



Section Setup.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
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





  Definition site ra SP gp tp t0 t1 t2 p flush a0 a1 a2 a3 a4 a5 a6 a7 s3 kept s11 t3 t4 t5 t6 F fc m :=
    GzCompPfAU.gzc_ms1 ra SP gp tp t0 t1 t2 (wz (p+104)) (wz (p+136)) p a0 a1 a2 a3 a4 a5 a6 a7
      (wz (shadow_of p+13)) s3 (wz flush) (wz (shadow_of p+13)) kept s11 t3 t4 t5 t6 F GzCompPf2AU.GZC_772 fc m.

  Lemma from_reset D T L R LB LBL FK lo B m0 st d0 g0 p m d g fc0 fc flush caller sp gp tp
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 scratch kept lastreg t3 t4 t5 t6 F ja jb extra :
    let SP := bv_unsigned sp in
    272<=D -> cpre D T L R m0 st d0 LB LBL FK caller sp tp fc0 lo B ->
    GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m0 tp -> handle m0 d0 LBL p g0 ->
    gz_size g<>0 -> gz_direct g=0 ->
    GzipLoopRoundAU.checkpoint D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc ->
    rw_cells psegsAUS m (SP-272) (GzipCompressedStartAU.setup_frame ja jb extra (wz flush) p caller s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
    evtF psegsAUS R (fun ms => exists first last,
      GzipCompressedStartAU.layout first last p flush caller s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 /\
      GzipLoopRoundAU.loop D L R LB LBL FK lo B m0 st d0 g0 p d g flush 0 first last sp gp tp ms)
      (site ra SP gp tp t0 t1 t2 p flush a0 a1 a2 a3 a4 a5 a6 a7 scratch kept lastreg t3 t4 t5 t6 F fc m).
  Proof.
    intros SP room pre pin h0 size direct point frame. pose proof h0 as (_ & rep0 & _ & _ & owned).
    destruct (entry D T 272 L R m0 st d0 LB LBL FK caller sp tp fc0 lo B p g0 ltac:(clear -room;lia) pre rep0 owned)
      as (_ & _ & (low & _ & high & upper & _) & [img extent] & apart & _ & fp & (pos & _) & _).
    fold SP in low,high,upper,extent,apart. pose proof point as (post & (h & _) & _).
    destruct (GzipCompEntryAU.gzcm_fieldsAU _ _ _ _ _ _ (proj1 (proj2 h))) as (_ & _ & _ & _ & block).
    destruct (GzipStreamWindowAU.buffers _ _ m d LB LBL p g h size direct)
      as (z & ds & b & bs & k & q & source & tail & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ao_bound & cursors & _).
    destruct cursors as (_ & _ & _ & ao_cell).
    replace (p+136+AddrAUS.o_z_stream__avail_out) with (p+168) in ao_cell by ring.
    unfold site. eapply (GzCompPf4AU.gzc_p772AU R _ p (gz_avail_out g) SP m F fc);
      [exact img|exact extent|exact (proj1 (proj2 (proj1 post)))|exact high|exact upper|exact pos|exact block|exact fp|
       exact apart|exact frame|exact ao_cell|exact ao_bound|].
    intros m2. intros until 1. intros mono live block2 frame2 out2.
    assert (next : GzipLoopRoundAU.checkpoint D sp tp L R LB LBL FK lo B m0 st d0 g0 p m2 d g fc).
    { eapply (GzipWriteSetupAU.stack_change resv D T); first [exact room|exact pre|exact pin|exact h0|exact point|
        eassumption|reflexivity]. }
    apply evtF_done. lazymatch type of frame2 with rw_cells _ _ _ ?cs =>
      exists (firstn 14 cs),(skipn 15 cs) end. split.
    - unfold GzipCompressedStartAU.layout.
      Ltac layout_fields n :=
        unfold GzipCompressedStartAU.structure; split; [reflexivity|]; intro; split; [reflexivity|]; split;
        [unfold GzipLoopFinishAU.frame_shape; split;
          [lazymatch goal with |- exists _, ?all = _ /\ _ => exists (firstn n all); split; reflexivity end|
           repeat split; first [reflexivity|apply Nat.ltb_lt; reflexivity]]|
         unfold GzipCompressedStartAU.fields; repeat constructor; first [reflexivity|apply Nat.ltb_lt; reflexivity]].
      split; [layout_fields 21%nat|].
      lazymatch type of frame2 with rw_cells _ _ _ ?raw =>
        exists (firstn 0 raw),(nth 0 raw (CB 0 [])),(skipn 1 (firstn 14 raw)) end.
      split; [reflexivity|]. split; [first [left; eexists; reflexivity|right; eexists; reflexivity]|].
      split; [reflexivity|]. intros new_word. layout_fields 21%nat.
    - unfold GzipLoopRoundAU.loop. do 19 eexists. split; [exact next|]. split; [exact frame2|reflexivity].
  Qed.
End Setup.

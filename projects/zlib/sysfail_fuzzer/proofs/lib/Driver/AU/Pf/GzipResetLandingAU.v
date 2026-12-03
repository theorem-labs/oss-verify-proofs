(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Frame Step MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzDinvFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDrstBridgeP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallAU GzDeflCvSAU GzCallInstSAU GzRepsCAU GzWriteSAU GzDpostSeqAU AsanW.AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require GzipResetNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipErrorDeniedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipCompEntryAU GzCompPf2AU GzipRuntimePinAU GzipLoopRoundAU
  GzipResetCallAU GzipResetStateAU GzipResetFrameAU GzipStreamWindowAU GzipDeflateFrameAU GzipOutputHandleAU GzipCompressErrorStateAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Section Landing.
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
  #[local] Abbreviation back := (wz GzCompPf2AU.GZC_760).

  Definition returned D sp gp tp L R LB LBL FK lo B m0 st d0 g0 p d g frame F s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms :=
    let SP := bv_unsigned sp in
    exists m' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
      GzipLoopRoundAU.checkpoint D sp tp L R LB LBL FK lo B m0 st d0 g0 p m' d (GzWrite_m.reset_strm g) fc' /\
      rw_cells psegsAUS m' (SP-272) frame /\
      ms = MS (mkR back (wz (SP-272)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F back fc' None m' (seg_rom psegsAUS).

  Lemma run D T L R LB LBL FK lo B m0 m st d0 d g0 g p caller sp gp tp fc0 fc frame
      t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F :
    let SP := bv_unsigned sp in
    272+4208 <= D -> gz_size g <> 0 -> gz_direct g = 0 -> 0 <= gz_avail_in g ->
    cpre D T L R m0 st d0 LB LBL FK caller sp tp fc0 lo B ->
    GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m0 tp -> handle m0 d0 LBL p g0 ->
    GzipLoopRoundAU.checkpoint D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc ->
    rw_cells psegsAUS m (SP-272) frame -> Z.of_nat (cells_size frame) = 272 ->
    evtF psegsAUS R (returned D sp gp tp L R LB LBL FK lo B m0 st d0 g0 p d g frame F s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
      (MS (mkR back (wz (SP-272)) gp tp t0 t1 t2 s0 s1 (wz (p+136)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz AddrAUS.f_deflateReset) fc None m (seg_rom psegsAUS)).
  Proof.
    intros SP depth size direct ai pre pin h0 (before & previous & sched & cfg & alloc & blocks & size_eq & self_eq & ids) frame0 width.
    pose proof h0 as (_ & rep0 & _ & _ & own0).
    destruct (entry D T 272 L R m0 st d0 LB LBL FK caller sp tp fc0 lo B p g0 ltac:(lia) pre rep0 own0)
      as (_ & _ & (low & _ & high & upper & _) & _ & _ & _ & _ & _ & floor & _).
    fold SP in low,high,upper.
    set (X := gzfpA (bmapA (DState.d_blocks d0) LBL) p g0).
    assert (own : forall a, X a -> exists k, In k (LB++LBL) /\ ab3_addr k <= a < ab3_addr k+ab3_size k).
    { intros a loc. exact (proj2 (GzipOutputHandleAU.address _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 pre)) h0 loc)). }
    pose proof (proj1 (proj2 (proj2 (proj1 before)))) as stack.
    pose proof (proj1 (Frame.stk_split psegsAUS m lo (SP-272) SP stack ltac:(lia))) as inner_stack.
    assert (pre_fc : cpre D T L R m0 st d0 LB LBL FK caller sp tp fc lo B).
    { destruct pre as [data (thread & aligned & even & _ & rest)].
      exact (conj data (conj thread (conj aligned (conj even (conj (proj1 (proj2 before)) rest))))). }
    destruct (GzipErrorDeniedAU.nested_call resv 4208 T ltac:(lia) D T 272 L R R m0 m st st d0 d LB LBL FK caller back sp tp fc lo B X
      depth ltac:(lia) eq_refl (Z.le_refl _) ltac:(lia) eq_refl pre_fc pin before own sched cfg alloc inner_stack)
      as (inner & _ & current).
    pose proof (proj1 previous) as h. pose proof h as (_ & rep & _ & (well & _) & owned).
    destruct (GzipStreamWindowAU.buffers _ _ m d LB LBL p g h size direct)
      as (z & ds & b & os & k & q & inp & tail & strm & _ & _ & stream & out & found & _ & next & start &
          limit & capacity & cap & ao & curs & _ & _ & output).
    destruct (GzipResetCallAU.geometry resv T L R m st d LB LBL FK back (wz (SP-272)) tp fc lo B (p+136) z ds inner stream)
      as (initial & apart & fp & table).
    pose proof (proj1 stream) as [HA native].
    set (map := bmapA (DState.d_blocks d) LBL).
    eapply evtF_mono.
    - eapply (GzipResetNativeA.run R map HA); [exact native|exact initial|exact apart|exact fp|exact table].
    - intros ms native_ret.
      destruct (Api14.deflateReset14_m ds (ZIface.mkZCall [] 0 z)) as [ds' zr] eqn:model.
      destruct native_ret as (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & fc' & m' &
        machine & frm & _ & _ & mono & inv' & _ & stack' & _ & native' & writes).
      assert (sk : bv_unsigned (wz (SP-272)) = SP-272).
      { apply wa_unsigned. unfold GzCallAU.GZA_PAGE in floor. pose proof (@ATOP_lo rc); lia. }
      pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 before)))))) as heap.
      pose proof rep as (pa & ma & ia & oa & nx & stp & jk & hw & ef & rs & fn & ni & no & avail & pad1 & pad2 & zr1 & zr2 &
        self & _ & _ & _ & _ & _ & _ & _ & _ & _ & separated & _).
      assert (fit : ATOP <= lo <= bv_unsigned (wz (SP-272))) by (rewrite sk; lia).
      destruct (GzipResetFrameAU.preserved L R _ LB LBL FK map m m' g p z ds b os k q inp tail lo
        (wz (SP-272)) heap owned separated self strm out found ltac:(lia) ltac:(lia) ltac:(lia) fit writes mono curs output)
        as (cursors & out' & slots).
      rewrite sk in slots,stack'. pose proof (slots _ frame0) as saved.
      assert (live : stk psegsAUS m' lo SP).
      { eapply stk_merge; [exact stack'| |lia]. pose proof (stk_of_rw_cells _ _ _ _ saved) as fr. rewrite width in fr.
        replace (SP-272+272) with SP in fr by ring. exact fr. }
      set (W := GzipResetNativeA.writes map (p+136) ds lo (wz (SP-272))) in writes.
      set (window := GzDeflCvSAU.gzd_cv_winA map (p+136) ds (ab3_addr k+q) (gz_avail_out g)).
      pose proof (GzipResetFrameAU.writes_ok _ _ _ _ _ FK _ _ _ (ab3_addr k+q) (gz_avail_out g) lo (wz (SP-272)) stream) as allowed.
      fold map W window in allowed. rewrite sk in allowed.
      assert (in_root : forall a, window a -> X a).
      { intros a inside. pose proof (GzipDeflateFrameAU.window_in_handle map p g z ds b os k q (gz_avail_out g)
          separated self strm out found ltac:(lia) ltac:(lia) a inside) as here.
        unfold X,gzfpA. unfold gzfpA,map in here. now rewrite blocks,ids,self_eq in here. }
      assert (allowed_root : GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL FK) lo SP X W).
      { apply Forall_forall; intros iv member.
        destruct (proj1 (Forall_forall _ _) allowed iv member) as [stack_iv|[listed contained]].
        - left; lia.
        - right. split; [exact listed|]. intros a inside. now apply in_root,contained. }
      pose proof (GzipErrorDeniedAU.stores_after resv D T L R R m0 m m' st st d0 d LB LBL LBL FK caller sp tp fc0 fc lo B X W
        pre pin before own sched cfg alloc ltac:(lia) ltac:(lia) writes mono allowed_root inv' live) as after.
      pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 after)))))) as heap'.
      assert (kept : GzCallInstSAU.gzc_apresA AI (GzCallAU.gz_blocksA LB LBL FK) (SP-272)
         (fun a => window a \/ GzCallAU.gz_xsysA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA (wa GzCallInstSAU.gzc_RATPA) a) m m').
      { eapply GzCallInstSAU.gzc_apres_wrA with (lo:=lo); [exact (proj1 fit)| |exact writes|exact mono|].
        - intros item member. exact (proj2 (proj2 (GzCallInstSAU.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap member))).
        - eapply GzDpostSeqAU.wfx_apres_okA with (X:=window); [intros a inside; now left|exact allowed]. }
      pose proof (proj1 curs) as nextin. replace (p+136+AddrAUS.o_z_stream__next_in) with (p+136) in nextin by ring.
      pose proof (GzipResetStateAU.after L R _ LB LBL FK m m' (SP-272) d p g z ds ds' zr b os k q inp tail heap heap' kept
        h size direct strm out found next ai ltac:(lia) model (ex_intro _ HA native') nextin cursors out') as changed.
      pose proof (GzipCompressErrorStateAU.compose _ _ _ _ _ _ _ _ _ _ _ _ _ previous changed size_eq) as state.
      pose proof (proj1 (proj2 (proj2 well)) z ds strm) as [checked _].
      pose proof (GzDinvFacts.reset14m_fields ds (ZIface.mkZCall [] 0 z) checked) as identity.
      rewrite model in identity. destruct identity as (_ & _ & identity).
      rewrite ret_pc_even in machine by (vm_compute; easy).
      unfold returned. exists m',fc',u0,u1,u2,(wz (ZIface.zr_rc zr)),v1,v2,v3,v4,v5,v6,v7,u3,u4,u5,u6.
      split; [|split; [exact saved|exact machine]].
      split; [exact (conj (proj1 after) (conj frm (proj2 (proj2 after))))|]. split; [exact state|].
      split; [exact sched|]. split; [exact cfg|]. split; [exact alloc|]. split; [exact blocks|].
      unfold GzWrite_m.reset_strm. rewrite strm,model. split; [exact size_eq|]. split; [exact self_eq|].
      rewrite <-ids. eapply GzDrstBridgeP.gz_blks_set_strm_r; eassumption.
  Qed.
End Landing.

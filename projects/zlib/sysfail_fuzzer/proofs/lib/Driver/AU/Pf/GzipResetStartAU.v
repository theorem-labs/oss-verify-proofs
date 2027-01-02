(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Frame Step MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzCompModelL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDrstBridgeP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallAU GzDeflCvSAU GzCallInstSAU GzRepsCAU GzWriteSAU GzDpostSeqAU AsanW.AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require GzipResetNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipErrorDeniedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipCompEntryAU GzCompPf2AU GzipRuntimePinAU GzipLoopRoundAU
  GzipResetLandingAU GzipLoopSourceAU GzipOutputHandleAU GzipCompressErrorStateAU GzipFlagStoreAU GzipCompressedStartAU GzCompPfAU GzCompPf4AU.
Import ListNotations.
Local Open Scope Z_scope.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Section Start.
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

  Definition site pc link SP gp tp t0 t1 t2 x8 p (flush : Z) a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x21 (x26 x27 : word) t3 t4 t5 t6 F fc m :=
    GzCompPfAU.gzc_ms1 link SP gp tp t0 t1 t2 x8 (wz (p+136)) p a0 a1 a2 a3 a4 a5 a6 a7
      x18 x19 x21 (wz (shadow_of p+13)) x26 x27 t3 t4 t5 t6 F pc fc m.

  Definition ready D sp gp tp L R LB LBL FK lo B m0 st d0 g0 p d g flush frame ms :=
    exists m fc link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s10 s11 t3 t4 t5 t6 F,
      GzipLoopRoundAU.checkpoint D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d (GzCompModelL.comp_g0 g) fc /\
      rw_cells psegsAUS m (bv_unsigned sp-272) frame /\
      ms = site GzCompPf2AU.GZC_772 link (bv_unsigned sp) gp tp t0 t1 t2 (wz (p+104)) p flush a0 a1 a2 a3 a4 a5 a6 a7
        (wz (shadow_of p+13)) s3 (wz flush) s10 s11 t3 t4 t5 t6 F fc m.

  Lemma baseline L R m0 d0 LB LBL FK sp tp p g0 g ext :
    GzipLoopSourceAU.baseline L R m0 d0 LB LBL FK sp tp p g0 g ext ->
    GzipLoopSourceAU.baseline L R m0 d0 LB LBL FK sp tp p g0 (GzCompModelL.comp_g0 g) ext.
  Proof.
    unfold GzCompModelL.comp_g0,GzWrite_m.reset_strm.
    destruct (gz_reset g =? 0); [exact (fun h => h)|].
    destruct (gz_strm g) as [|z ds|z is]; try exact (fun h => h).
    destruct (Api14.deflateReset14_m ds (ZIface.mkZCall [] 0 z)); exact (fun h => h).
  Qed.

  Lemma at_test D T L R LB LBL FK lo B m0 m st d0 d g0 g p caller sp gp tp fc0 fc ja jb extra
      x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 link t0 t1 t2 r8 r18 s3 s5 s10 s11 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F flush :
    let SP := bv_unsigned sp in
    let frame := GzipCompressedStartAU.setup_frame ja jb extra (wz flush) p caller x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 in
    272+4208 <= D -> gz_size g <> 0 -> gz_direct g = 0 -> 0 <= gz_avail_in g < 2^31 -> 0 <= flush <= 5 ->
    (gz_reset g = 0 \/ gz_avail_in g <> 0 \/ flush <> 0) ->
    cpre D T L R m0 st d0 LB LBL FK caller sp tp fc0 lo B -> GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m0 tp ->
    handle m0 d0 LBL p g0 -> GzipLoopRoundAU.checkpoint D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc ->
    rw_cells psegsAUS m (SP-272) frame ->
    evtF psegsAUS R (ready D sp gp tp L R LB LBL FK lo B m0 st d0 g0 p d g flush frame)
      (site GzCompPf2AU.GZC_688 link SP gp tp t0 t1 t2 r8 p flush a0 a1 a2 a3 a4 a5 a6 a7 r18 s3 s5 s10 s11 t3 t4 t5 t6 F fc m).
  Proof.
    intros SP frame depth size direct ai flags work pre pin h0 point slots.
    pose proof h0 as (_ & rep0 & _ & _ & owned0).
    destruct (entry D T 272 L R m0 st d0 LB LBL FK caller sp tp fc0 lo B p g0 ltac:(lia) pre rep0 owned0)
      as (_ & _ & (low & _ & high & _ & _) & (img & extent) & gap & _ & fp & (pos & top) & floor & _).
    fold SP in low,high,extent,gap.
    pose proof (proj1 (proj1 (proj2 point))) as (mode & rep & _ & (((_ & _ & _ & _ & _ & _ & bit & _) & _) & _) & _).
    destruct (GzipCompEntryAU.gzcm_fieldsAU _ _ _ _ _ _ rep) as (_ & _ & avail_cell & _ & block).
    destruct (GzipFlagStoreAU.fields _ _ _ _ _ _ rep mode) as [reset_cell _].
    pose proof (GzipCompEntryAU.gzcm_cells_nthAU psegsAUS m (SP-272) frame 3 slots ltac:(cbn; lia)) as fl.
    change (rw_cells psegsAUS m (SP-272+120) [C8 (wz flush)]) in fl. replace (SP-272+120) with (SP-152) in fl by ring.
    unfold site.
    eapply (GzCompPf2AU.gzc_p688AU R _ p (gz_reset g) (gz_avail_in g) flush SP m F fc);
      [exact img|eapply rng_sub; [exact extent|lia|lia]|exact pos|exact block|exact fp|exact fl|exact flags|exact reset_cell|clear -bit; lia|exact avail_cell|exact ai| | |].
    - intros zero y10. apply evtF_done. unfold ready,GzCompModelL.comp_g0. rewrite zero.
      exists m,fc,link,t0,t1,t2,y10,a1,a2,a3,a4,a5,a6,a7,s3,s10,s11,t3,t4,t5,t6,F.
      exact (conj point (conj slots eq_refl)).
    - intros nz empty zero. exfalso. tauto.
    - intros nz pending y11. eapply evtF_cut.
      + eapply (GzipResetLandingAU.run resv D T); first [exact depth|exact size|exact direct|exact (proj1 ai)|exact pre|
          exact pin|exact h0|exact point|exact slots|reflexivity].
      + intros ms (m1 & fc1 & u0 & u1 & u2 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 &
          (before & state & sched & cfg & alloc & blocks & size_eq & self_eq & ids) & slots1 & machine).
        subst ms. pose proof (proj1 state) as (mode1 & rep1 & _).
        destruct (GzipCompEntryAU.gzcm_fieldsAU _ _ _ _ _ _ rep1) as (_ & _ & _ & _ & block1).
        destruct (GzipFlagStoreAU.fields _ _ _ _ _ _ rep1 mode1) as [rst1 _].
        eapply (GzCompPf2AU.gzc_p760AU R _ p SP m1 F fc1); [exact img|exact (proj1 (proj2 (proj1 before)))|exact pos|
          exact block1|exact fp|exact rst1|].
        intros m2 v0' changed mono valid block2 wrote.
        pose proof (proj1 (proj2 (proj2 (proj1 before)))) as stack.
        assert (stack2 : stk psegsAUS m2 lo SP).
        { eapply stk_transport_disjoint; [exact stack|exact changed|exact mono|]. cbn [disjoint_from fst snd]; intuition lia. }
        assert (slots2 : rw_cells psegsAUS m2 (SP-272) frame).
        { eapply rw_cells_transport; [exact slots1|exact changed|exact mono|].
          change (Z.of_nat (cells_size frame)) with 272. cbn [disjoint_from fst snd]; intuition lia. }
        set (X := gzfpA (bmapA (DState.d_blocks d0) LBL) p g0).
        assert (own : forall a, X a -> exists k, In k (LB++LBL) /\ ab3_addr k <= a < ab3_addr k+ab3_size k).
        { intros a loc. exact (proj2 (GzipOutputHandleAU.address _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 pre)) h0 loc)). }
        destruct rep0 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
          (k & found & addr & fits) & _).
        assert (windows : GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL FK) lo SP X [(p+104,p+108)]).
        { constructor; [right; split|constructor].
          - exists k. split; [apply in_or_app; left; apply in_map; apply in_or_app; right; eapply bmapA_In; exact found|].
            cbn [fst snd]. lia.
          - intros a inside. left. cbn [fst snd] in inside. lia. }
        pose proof (GzipErrorDeniedAU.stores_after resv D T L R R m0 m1 m2 st st d0 d LB LBL LBL FK caller sp tp fc0 fc1 lo B X
          [(p+104,p+108)] pre pin before own sched cfg alloc ltac:(lia) ltac:(lia) changed mono windows valid stack2) as post.
        assert (flagged : GzipCompressErrorStateAU.state m1 d LBL (GzWrite_m.reset_strm g) m2 d LBL (gz_set_reset 0 (GzWrite_m.reset_strm g)) p).
        { eapply (GzipFlagStoreAU.write L R _ LB LBL FK m1 m2 d (GzWrite_m.reset_strm g) p false 0);
            [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 before))))))|exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 post))))))|
             exact (proj1 state)|left; reflexivity| |exact mono|exact wrote].
          replace (p+108) with (p+104+4) in changed by ring. exact changed. }
        apply evtF_done. unfold ready,GzCompModelL.comp_g0. rewrite (proj2 (Z.eqb_neq _ _) nz).
        exists m2,fc1,back,u0,u1,u2,v0',v1,v2,v3,v4,v5,v6,v7,s3,s10,s11,u3,u4,u5,u6,F.
        split; [|exact (conj slots2 eq_refl)]. split; [exact post|].
        split; [eapply GzipCompressErrorStateAU.compose; [exact state|exact flagged|exact size_eq]|].
        exact (conj sched (conj cfg (conj alloc (conj blocks (conj size_eq (conj self_eq ids)))))).
  Qed.
End Start.

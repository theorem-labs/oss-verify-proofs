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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzCallA GzDeflCvSA GzCallInstSA GzRepsCA GzWriteSA GzDpostSeqA AsanW.AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require GzipResetNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipErrorDeniedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipCompEntryA GzCompPf2A GzipRuntimePinA GzipLoopRoundA
  GzipResetLandingA GzipLoopSourceA GzipOutputHandleA GzipCompressErrorStateA GzipFlagStoreA GzipCompressedStartA GzCompPfA GzCompPf4A.
Import ListNotations.
Local Open Scope Z_scope.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Section Start.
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
  #[local] Abbreviation back := (wz GzCompPf2A.GZC_676).

  Definition site pc link SP gp tp t0 t1 t2 x8 p (flush : Z) a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x21 (x26 x27 : word) t3 t4 t5 t6 F fc m :=
    GzCompPfA.gzc_ms1 link SP gp tp t0 t1 t2 x8 (wz (p+136)) p (wz flush) a0 a1 a2 a3 a4 a5 a6 a7
      x18 x19 x21 (wz (shadow_of p+13)) x27 t3 t4 t5 t6 F pc fc m.

  Definition ready D sp gp tp L R LB LBL FK lo B m0 st d0 g0 p d g flush frame ms :=
    exists m fc link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s5 s10 s11 t3 t4 t5 t6 F,
      GzipLoopRoundA.checkpoint D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d (GzCompModelL.comp_g0 g) fc /\
      rw_cells psegsAS m (bv_unsigned sp-288) frame /\
      ms = site GzCompPf2A.GZC_688 link (bv_unsigned sp) gp tp t0 t1 t2 (wz (p+104)) p flush a0 a1 a2 a3 a4 a5 a6 a7
        (wz (shadow_of p+13)) s3 s5 s10 s11 t3 t4 t5 t6 F fc m.

  Lemma baseline L R m0 d0 LB LBL FK sp tp p g0 g ext :
    GzipLoopSourceA.baseline L R m0 d0 LB LBL FK sp tp p g0 g ext ->
    GzipLoopSourceA.baseline L R m0 d0 LB LBL FK sp tp p g0 (GzCompModelL.comp_g0 g) ext.
  Proof.
    unfold GzCompModelL.comp_g0,GzWrite_m.reset_strm.
    destruct (gz_reset g =? 0); [exact (fun h => h)|].
    destruct (gz_strm g) as [|z ds|z is]; try exact (fun h => h).
    destruct (Api14.deflateReset14_m ds (ZIface.mkZCall [] 0 z)); exact (fun h => h).
  Qed.

  Lemma at_test D T L R LB LBL FK lo B m0 m st d0 d g0 g p caller sp gp tp fc0 fc ja jb extra
      x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 link t0 t1 t2 r8 r18 s3 s5 s10 s11 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F flush :
    let SP := bv_unsigned sp in
    let frame := GzipCompressedStartA.setup_frame ja jb extra (wz flush) p caller x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 in
    288+4208 <= D -> gz_size g <> 0 -> gz_direct g = 0 -> 0 <= gz_avail_in g < 2^31 -> 0 <= flush <= 5 ->
    (gz_reset g = 0 \/ gz_avail_in g <> 0 \/ flush <> 0) ->
    cpre D T L R m0 st d0 LB LBL FK caller sp tp fc0 lo B -> GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m0 tp ->
    handle m0 d0 LBL p g0 -> GzipLoopRoundA.checkpoint D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc ->
    rw_cells psegsAS m (SP-288) frame ->
    evtF psegsAS R (ready D sp gp tp L R LB LBL FK lo B m0 st d0 g0 p d g flush frame)
      (site GzCompPf2A.GZC_608 link SP gp tp t0 t1 t2 r8 p flush a0 a1 a2 a3 a4 a5 a6 a7 r18 s3 s5 s10 s11 t3 t4 t5 t6 F fc m).
  Proof.
    intros SP frame depth size direct ai flags work pre pin h0 point slots.
    pose proof h0 as (_ & rep0 & _ & _ & owned0).
    destruct (entry D T 288 L R m0 st d0 LB LBL FK caller sp tp fc0 lo B p g0 ltac:(lia) pre rep0 owned0)
      as (_ & _ & (low & _ & high & _ & _) & (img & extent) & gap & _ & fp & (pos & top) & floor & _).
    fold SP in low,high,extent,gap.
    pose proof (proj1 (proj1 (proj2 point))) as (mode & rep & _ & (((_ & _ & _ & _ & _ & _ & bit & _) & _) & _) & _).
    destruct (GzipCompEntryA.gzcm_fieldsA _ _ _ _ _ _ rep) as (_ & _ & avail_cell & _ & block).
    destruct (GzipFlagStoreA.fields _ _ _ _ _ _ rep mode) as [reset_cell _].
    unfold site.
    eapply (GzCompPf4A.gzc_p608A R _ p (gz_reset g) (gz_avail_in g) flush SP m F fc);
      [exact img|exact pos|exact block|exact fp|exact reset_cell|clear -bit; lia|exact avail_cell|exact ai|exact flags| | |].
    - intros zero y10. apply evtF_done. unfold ready,GzCompModelL.comp_g0. rewrite zero.
      exists m,fc,link,t0,t1,t2,y10,a1,a2,a3,a4,a5,a6,a7,s3,s5,s10,s11,t3,t4,t5,t6,F.
      exact (conj point (conj slots eq_refl)).
    - intros nz empty zero. exfalso. tauto.
    - intros nz pending y11. eapply evtF_cut.
      + eapply (GzipResetLandingA.run resv D T); first [exact depth|exact size|exact direct|exact (proj1 ai)|exact pre|
          exact pin|exact h0|exact point|exact slots|reflexivity].
      + intros ms (m1 & fc1 & u0 & u1 & u2 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 &
          (before & state & sched & cfg & alloc & blocks & size_eq & self_eq & ids) & slots1 & machine).
        subst ms. pose proof (proj1 state) as (mode1 & rep1 & _).
        destruct (GzipCompEntryA.gzcm_fieldsA _ _ _ _ _ _ rep1) as (_ & _ & _ & _ & block1).
        destruct (GzipFlagStoreA.fields _ _ _ _ _ _ rep1 mode1) as [rst1 _].
        eapply (GzCompPf2A.gzc_p676A R _ p SP m1 F fc1); [exact img|exact (proj1 (proj2 (proj1 before)))|exact pos|
          exact block1|exact fp|exact rst1|].
        intros m2 v0' changed mono valid block2 wrote.
        pose proof (proj1 (proj2 (proj2 (proj1 before)))) as stack.
        assert (stack2 : stk psegsAS m2 lo SP).
        { eapply stk_transport_disjoint; [exact stack|exact changed|exact mono|]. cbn [disjoint_from fst snd]; intuition lia. }
        assert (slots2 : rw_cells psegsAS m2 (SP-288) frame).
        { eapply rw_cells_transport; [exact slots1|exact changed|exact mono|].
          change (Z.of_nat (cells_size frame)) with 288. cbn [disjoint_from fst snd]; intuition lia. }
        set (X := gzfpA (bmapA (DState.d_blocks d0) LBL) p g0).
        assert (own : forall a, X a -> exists k, In k (LB++LBL) /\ ab3_addr k <= a < ab3_addr k+ab3_size k).
        { intros a loc. exact (proj2 (GzipOutputHandleA.address _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 pre)) h0 loc)). }
        destruct rep0 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
          (k & found & addr & fits) & _).
        assert (windows : GzDpostSeqA.gz_wfx_okA (GzCallA.gz_blocksA LB LBL FK) lo SP X [(p+104,p+108)]).
        { constructor; [right; split|constructor].
          - exists k. split; [apply in_or_app; left; apply in_map; apply in_or_app; right; eapply bmapA_In; exact found|].
            cbn [fst snd]. lia.
          - intros a inside. left. cbn [fst snd] in inside. lia. }
        pose proof (GzipErrorDeniedA.stores_after resv D T L R R m0 m1 m2 st st d0 d LB LBL LBL FK caller sp tp fc0 fc1 lo B X
          [(p+104,p+108)] pre pin before own sched cfg alloc ltac:(lia) ltac:(lia) changed mono windows valid stack2) as post.
        assert (flagged : GzipCompressErrorStateA.state m1 d LBL (GzWrite_m.reset_strm g) m2 d LBL (gz_set_reset 0 (GzWrite_m.reset_strm g)) p).
        { eapply (GzipFlagStoreA.write L R _ LB LBL FK m1 m2 d (GzWrite_m.reset_strm g) p false 0);
            [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 before))))))|exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 post))))))|
             exact (proj1 state)|left; reflexivity| |exact mono|exact wrote].
          replace (p+108) with (p+104+4) in changed by ring. exact changed. }
        apply evtF_done. unfold ready,GzCompModelL.comp_g0. rewrite (proj2 (Z.eqb_neq _ _) nz).
        exists m2,fc1,back,u0,u1,u2,v0',v1,v2,v3,v4,v5,v6,v7,s3,s5,s10,s11,u3,u4,u5,u6,F.
        split; [|exact (conj slots2 eq_refl)]. split; [exact post|].
        split; [eapply GzipCompressErrorStateA.compose; [exact state|exact flagged|exact size_eq]|].
        exact (conj sched (conj cfg (conj alloc (conj blocks (conj size_eq (conj self_eq ids)))))).
  Qed.
End Start.

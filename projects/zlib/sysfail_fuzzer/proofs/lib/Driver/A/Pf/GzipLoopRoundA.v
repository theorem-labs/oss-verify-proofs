(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Frame Step MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateGz GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzCompModelL GzipDeflateInvariant GzipOutputState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDeflBridgeP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipFirstDeflate ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDirectLiftA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzCallA GzDeflCvSA GzCallInstSA GzRepsCA GzWriteSA
  GzDpostSeqA GzDpostMonoA AsanW.AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require A.GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipErrorDeniedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCompPf3A GzipDeflateLandingA GzipCompEntryA
  GzipExternalInvokeA GzipExternalLandingA GzipLoopHeadA GzipCompressedStartA GzipLoopFinishA GzipCompressErrorStateA GzipOutputHandleA GzipRuntimePinA.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque deflate_gm.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Section Round.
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
  #[local] Abbreviation depth := GzStackDepthsSA.DEFL_STACK_SA.
  #[local] Abbreviation back := (wz GzCompPf3A.GZC_1296).

  #[local] Abbreviation finished := (@GzWriteSA.gz_c_post_cA rc (Heap.AHEAP AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA
    GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).

  Definition checkpoint D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc :=
    cpost D sp tp L R LB LBL FK (gzfpA (bmapA (DState.d_blocks d0) LBL) p g0) lo m0 st d m LBL fc B R /\
    GzipCompressErrorStateA.state m0 d0 LBL g0 m d LBL g p /\
    DState.d_sched32 d = DState.d_sched32 d0 /\ DState.d_cfg d = DState.d_cfg d0 /\
    DState.d_alloc_n d = DState.d_alloc_n d0 /\ DState.d_blocks d = DState.d_blocks d0 /\
    gz_size g = gz_size g0 /\ gz_self g = gz_self g0 /\ gz_blks g = gz_blks g0.

  Definition registers SP gp tp p have flush t0 t1 t2 result a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F pc fc m :=
    GzipDeflateLandingA.loop_machine SP gp tp
       (wz (shadow_of p+20)) (wz (shadow_of p+1)) (wz (shadow_of p+3)) (wz (2^31))
       (wz (p+160)) (wz (2^31-1)) (wz (p+8)) p have flush
       t0 t1 t2 result a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F pc fc m.

  Definition returned D L R LB LBL FK lo B m0 st d0 g0 p d g ext flush sp gp tp first last ms :=
    let '(g',_,ret,n) := GzWrite_m.defl_step g ext flush in
    exists m2 F fc,
      checkpoint D sp tp L R LB LBL FK lo B m0 st d0 g0 p m2 d g' fc /\
      gz_avail_out g' = gz_avail_out g-n /\ gz_avail_in g' <= gz_avail_in g /\ -2^31 <= ret < 2^31 /\
      rw_cells psegsAS m2 (bv_unsigned sp-288) (first ++ C8 (wz ret) :: last) /\
      exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
        ms = registers (bv_unsigned sp) gp tp p (gz_avail_out g) flush t0 t1 t2
          (wz (if ret =? -2 then -2 else gz_avail_out g-n)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F
          (GzipDeflateLandingA.destination ret n) fc m2.

  Lemma at_call D T L R LB LBL FK lo B m0 m st d0 d g0 g p ext flush first last prev
     caller sp gp tp fc0 fc site_ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F xn nout :
    let SP := bv_unsigned sp in
    288+depth <= D -> 0 <= flush <= 5 -> gz_size g <> 0 -> gz_direct g = 0 ->
    cpre D T L R m0 st d0 LB LBL FK caller sp tp fc0 lo B -> GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m0 tp ->
    handle m0 d0 LBL p g0 -> checkpoint D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc ->
    ((gz_avail_in g = 0 \/ exists q, gz_next_in g = GpBuf q) \/
      GzipExternalInvokeA.source L R m d LB LBL FK p g ext (wz (SP-288)) tp) ->
    rw_cells psegsAS m (SP-288) (first ++ C8 prev :: last) -> Z.of_nat (cells_size first) = 152 ->
    Z.of_nat (cells_size (first ++ C8 prev :: last)) = 288 ->
    evtF psegsAS R (returned D L R LB LBL FK lo B m0 st d0 g0 p d g ext flush sp gp tp first last)
      (GzipLoopHeadA.after GzipOutputState.Call site_ra SP gp tp t0 t1 t2 p xn nout flush a0 a1 a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F fc m).
  Proof.
    intros SP room flags size direct pre pin h0 (before & saved & sched & cfg & alloc & blocks & same_size & self & ids)
      source frame prefix width.
    assert (positive : 0 < depth) by (apply Z.ltb_lt; reflexivity).
    pose proof h0 as (_ & rep0 & _ & _ & own0).
    destruct (entry D T 288 L R m0 st d0 LB LBL FK caller sp tp fc0 lo B p g0 ltac:(clear -room positive; lia) pre rep0 own0)
      as (_ & _ & (low & _) & _).
    fold SP in low. set (X := gzfpA (bmapA (DState.d_blocks d0) LBL) p g0).
    assert (own : forall a, X a -> exists k, In k (LB++LBL) /\ ab3_addr k <= a < ab3_addr k+ab3_size k).
    { intros a fp. exact (proj2 (GzipOutputHandleA.address _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 pre)) h0 fp)). }
    pose proof (proj1 (proj2 (proj2 (proj1 before)))) as stack.
    assert (inner_stack : Frame.stk psegsAS m lo (SP-288)).
    { apply (proj1 (Frame.stk_split psegsAS m lo (SP-288) SP stack ltac:(lia))). }
    assert (pre_fc : cpre D T L R m0 st d0 LB LBL FK caller sp tp fc lo B).
    { destruct pre as [data (thread & aligned & even & _ & facts)].
      exact (conj data (conj thread (conj aligned (conj even (conj (proj1 (proj2 before)) facts))))). }
    destruct (GzipErrorDeniedA.nested_call resv depth T positive D T 288 L R R m0 m st st d0 d
      LB LBL FK caller back sp tp fc lo B X room ltac:(lia) eq_refl (Z.le_refl _) ltac:(lia) eq_refl
      pre_fc pin before own sched cfg alloc inner_stack) as (inner & _ & current).
    pose proof (proj1 saved) as h. unfold GzipLoopHeadA.after.
    eapply evtF_cut.
    - eapply (GzipExternalLandingA.call_and_test resv D T T); first [exact room|exact current|exact inner|exact h|
        exact size|exact direct|exact source|exact flags|exact frame|exact prefix|exact width].
    - intros ms (z & ds & ds' & zr & m2 & F2 & fc2 & stream & native & signed & post & regs & state & machine).
      unfold returned. rewrite (GzCompModelL.defl_step_dupd _ _ _ _ _ stream),native. apply evtF_done.
      exists m2,F2,fc2. split; [|split; [reflexivity|]; split; [exact (proj1 (proj2 (proj2 (proj2 state))))|]; split; [exact signed|]; split; [exact regs|exact machine]].
      split.
      + eapply GzDpostMonoA.gz_call_post_monoA with (X:=fun a => X a \/ gzfpA (bmapA (DState.d_blocks d) LBL) p g a).
        * apply GzCallInstSA.gzc_apres_monoA.
        * eapply GzDpostSeqA.gz_call_post_transA; first [exact before|exact post|apply GzCallInstSA.gzc_apres_transA|
            apply GzCallInstSA.gzc_apres_monoA|apply GzCallInstSA.gzc_apres_listA].
        * intros a [old|now]; [exact old|]. unfold X,gzfpA. unfold gzfpA in now. now rewrite blocks,ids,self in now.
      + split; [eapply GzipCompressErrorStateA.compose; [exact saved|exact state|exact same_size]|].
        split; [exact sched|]. split; [exact cfg|]. split; [exact alloc|]. split; [exact blocks|].
        split; [exact same_size|]. split; [exact self|].
        destruct h as (_ & _ & _ & ((simple & extra) & _) & _).
        pose proof ((proj1 (proj2 extra)) z ds stream) as (checked & _).
        destruct simple as (_ & _ & _ & _ & _ & _ & _ & _ & _ & initialized).
        destruct (initialized size) as (_ & _ & _ & _ & compressed).
        destruct (compressed direct) as (b & os & z0 & ds0 & q & output & _).
        rewrite <-ids. eapply GzDeflBridgeP.gz_blks_dupd_d; [exact stream|exact output|].
        eapply GzipDeflateInvariant.blocks; [exact checked|exact native].
  Qed.
  Lemma skip_write D T L R LB LBL FK lo B m0 m st d0 d g0 g p ext flush first last ret
     caller sp gp tp fc0 fc site_ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F :
    let SP := bv_unsigned sp in
    288+depth <= D -> 0 <= flush <= 5 -> gz_size g <> 0 -> gz_direct g = 0 ->
    -2^31 <= ret < 2^31 -> GzipOutputState.need (gz_avail_out g) flush ret = false ->
    cpre D T L R m0 st d0 LB LBL FK caller sp tp fc0 lo B -> GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m0 tp ->
    handle m0 d0 LBL p g0 -> checkpoint D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc ->
    ((gz_avail_in g = 0 \/ exists q, gz_next_in g = GpBuf q) \/
      GzipExternalInvokeA.source L R m d LB LBL FK p g ext (wz (SP-288)) tp) ->
    rw_cells psegsAS m (SP-288) (first ++ C8 (wz ret) :: last) -> Z.of_nat (cells_size first) = 152 ->
    Z.of_nat (cells_size (first ++ C8 (wz ret) :: last)) = 288 ->
    evtF psegsAS R (returned D L R LB LBL FK lo B m0 st d0 g0 p d g ext flush sp gp tp first last)
      (GzipCompressedStartA.head site_ra SP gp tp t0 t1 t2 p (gz_avail_out g) flush a1 a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F fc m).
  Proof.
    intros SP room flags size direct signed skip pre pin h0 point source frame prefix width.
    pose proof h0 as (_ & rep0 & _ & _ & own0).
    assert (positive : 0 < depth) by (apply Z.ltb_lt; reflexivity).
    destruct (entry D T 288 L R m0 st d0 LB LBL FK caller sp tp fc0 lo B p g0 ltac:(clear -room positive; lia) pre rep0 own0)
      as (_ & _ & _ & (img & extent) & _ & _ & fp & (pos & _) & _).
    pose proof (proj1 point) as post.
    pose proof (proj1 (proj1 (proj2 point))) as h.
    pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 post)))))) as heap.
    eapply evtF_cut; [eapply GzipLoopHeadA.route; first [exact heap|exact h|exact size|exact direct|exact flags|exact signed|
      exact img|exact extent|exact fp|exact pos|exact frame|exact prefix]|].
    intros ms (b & bs & k & q & u & v & output & mapped & next & machine).
    unfold GzipOutputState.choose in machine. rewrite skip in machine. subst ms.
    eapply at_call; eassumption.
  Qed.

  Definition loop D L R LB LBL FK lo B m0 st d0 g0 p d g flush ret first last sp gp tp ms :=
    exists m fc ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F,
      checkpoint D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc /\
      rw_cells psegsAS m (bv_unsigned sp-288) (first ++ C8 (wz ret) :: last) /\
      ms = GzipCompressedStartA.head ra (bv_unsigned sp) gp tp t0 t1 t2 p (gz_avail_out g) flush a1 a2 a3 a4 a5 a6 a7
             scratch t3 t4 t5 t6 F fc m.

  Lemma again D L R LB LBL FK lo B m0 st d0 g0 p d g ext flush ret made g' rest sp gp tp first last ms :
    GzWrite_m.defl_step g ext flush = (g',rest,ret,made) -> ret <> -2 -> made <> 0 ->
    returned D L R LB LBL FK lo B m0 st d0 g0 p d g ext flush sp gp tp first last ms ->
    loop D L R LB LBL FK lo B m0 st d0 g0 p d g' flush ret first last sp gp tp ms.
  Proof.
    intros run ok positive. unfold returned. rewrite run.
    intros (m & F & fc & point & cap & _ & signed & frame & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & machine).
    unfold GzipDeflateLandingA.destination in machine. rewrite (proj2 (Z.eqb_neq _ _) ok),(proj2 (Z.eqb_neq _ _) positive) in machine.
    unfold loop. exists m,fc,back,t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,(wz (gz_avail_out g)),t3,t4,t5,t6,F.
    split; [exact point|]. split; [exact frame|]. now rewrite cap.
  Qed.

  Lemma finish D T L R LB LBL FK lo B m0 st d0 g0 p d g ext flush ret g' rest first last
      ra sp gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 fc0 ms :
    288 <= D -> 0 <= flush <= 5 -> cpre D T L R m0 st d0 LB LBL FK ra sp tp fc0 lo B ->
    GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m0 tp -> handle m0 d0 LBL p g0 ->
    GzWrite_m.defl_step g ext flush = (g',rest,ret,0) -> ret <> -2 ->
    GzipLoopFinishA.frame_shape (first ++ C8 (wz ret) :: last) p ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    returned D L R LB LBL FK lo B m0 st d0 g0 p d g ext flush sp gp tp first last ms ->
    evtF psegsAS R (finished D ra sp gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 L LB LBL FK lo B p m0 R g0 d0
      ((0,if flush =? 4 then gz_set_reset 1 g' else g',rest),d) st R) ms.
  Proof.
    intros room flags pre pin h0 run ok shape. unfold returned. rewrite run.
    intros (m2 & F & fc & (post & state & sched & cfg & alloc & blocks & size & self & ids) & _ & _ & signed & frame &
      t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & machine).
    unfold GzipDeflateLandingA.destination in machine. rewrite (proj2 (Z.eqb_neq _ _) ok) in machine.
    subst ms. unfold registers,GzipDeflateLandingA.loop_machine.
    destruct (GzipLoopFinishA.frame_view _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ shape frame) as (reset_slot & shadow_slot & junk & saved).
    eapply GzipLoopFinishA.no_output with (T:=T) (fc0:=fc0) (m:=m2); eassumption.
  Qed.
  Lemma once D T L R LB LBL FK lo B m st d g p ext flush g' rest ret
      ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc :
    let SP := bv_unsigned sp in
    288+depth <= D -> gz_size g <> 0 -> gz_direct g = 0 -> gz_finish g = 0 -> gz_reset g = 0 ->
    0 <= gz_avail_in g < 2^31 -> 0 <= flush <= 5 -> GzipOutputState.need (gz_avail_out g) flush 0 = false ->
    cpre D T L R m st d LB LBL FK ra sp tp fc lo B -> GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m tp ->
    handle m d LBL p g ->
    ((gz_avail_in g = 0 \/ exists q, gz_next_in g = GpBuf q) \/
      forall m1, munch [(SP-288,SP)] m m1 -> wmono psegsAS m m1 -> handle m1 d LBL p g ->
        GzipExternalInvokeA.source L R m1 d LB LBL FK p g ext (wz (SP-288)) tp) ->
    GzWrite_m.defl_step g ext flush = (g',rest,ret,0) -> ret <> -2 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (GzWriteSA.gz_comp_zA resv g ext flush d) st
      (finished D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB LBL FK lo B p m R g d)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz AddrAS.f_gz_comp) fc None m (seg_rom psegsAS)).
  Proof.
    intros SP room size direct finish0 reset0 bounds flags skip pre pin h source step ok.
    assert (depth_pos : 0 < depth) by (apply Z.ltb_lt; reflexivity).
    assert (frame_fit : 288 <= D) by (clear -room depth_pos; lia).
    unfold GzWriteSA.gz_comp_zA.
    eapply GzipDirectLiftA.updated with (r:=(0,if flush =? 4 then gz_set_reset 1 g' else g',rest)) (g:=ZHooksS.gs0 d).
    - eapply GzipFirstDeflate.once; first [eassumption|exact (proj1 bounds)].
    - reflexivity.
    - rewrite ZliftSKitP.zexit_gs0. eapply evtF_cut; [eapply GzipCompressedStartA.enter_loop; eassumption|].
      intros ms (m1 & first & last & a1' & a2' & a3' & a4' & a5' & a6' & scratch & post & saved & frame &
        moved & mono & ((prefix & shape) & patchable) & machine).
      subst ms. assert (point : checkpoint D sp tp L R LB LBL FK lo B m st d g p m1 d g fc).
      { split; [exact post|]. split; [exact saved|]. repeat split; reflexivity. }
      destruct (shape (wz 0)) as [width _].
      eapply evtF_cut.
      + eapply (skip_write D T L R LB LBL FK lo B m m1 st d d g g p ext flush first last 0 ra sp gp tp fc fc);
          [exact room|exact flags|exact size|exact direct|lia|exact skip|exact pre|exact pin|exact h|exact point|
           |exact frame|exact prefix|exact width].
        destruct source as [internal|external]; [now left|right; exact (external m1 moved mono (proj1 saved))].
      + intros ms landed. eapply (finish D T); first [exact frame_fit|exact flags|exact pre|exact pin|exact h|exact step|
          exact ok|exact (proj1 (proj2 (shape (wz ret))))|exact landed].
  Qed.
End Round.

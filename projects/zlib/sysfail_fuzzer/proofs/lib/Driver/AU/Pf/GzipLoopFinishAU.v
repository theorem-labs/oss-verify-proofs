(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Frame Step MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallAU GzDeflCvSAU GzCallInstSAU GzRepsCAU GzStateAU GzWriteSAU GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCompPfAU GzCompPf3AU GzipRuntimePinAU GzipCompEntryAU GzipDirectMemoryAU GzipFlagStoreAU GzipCompressErrorStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipErrorDeniedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDeflateLandingAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzCompModelL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDeflBridgeP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateGz.
Local Opaque DeflateGz.deflate_gm.
Import ListNotations.
Local Open Scope Z_scope.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Section Finish.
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
  #[local] Abbreviation finished := (@GzWriteSAU.gz_c_post_cAU rc (Heap.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA
    GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

  Lemma return_code D L R0 R LB LBL FK lo B m0 m st d0 d g0 g p r (rest : list Z)
      (ra sp gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      back t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc junk :
    let SP := bv_unsigned sp in let X := gzfpA (bmapA (DState.d_blocks d0) LBL) p g0 in
    rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> rng R (SP-272) 272 ->
    lo+272 <= SP -> SP <= 2^47 ->
    rw_cells psegsAUS m (SP-272) (GzCompPfAU.gzc_frame junk ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    cpost D sp tp L R0 LB LBL FK X lo m0 st d m LBL fc B R ->
    DState.d_blocks d = DState.d_blocks d0 ->
    GzipCompressErrorStateAU.state m0 d0 LBL g0 m d LBL g p ->
    evtF psegsAUS R (finished D ra sp gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 L LB LBL FK lo B p m0 R0 g0 d0 ((r,g,rest),d) st R)
      (GzCompPfAU.gzc_any back SP gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz r) s6 s7 s8 s9 s10 s11
        t3 t4 t5 t6 F GzCompPfAU.GZC_1808 fc m).
  Proof.
    intros SP X img extent low high saved post blocks state.
    pose proof (proj1 (proj2 (proj2 (proj1 post)))) as stack.
    eapply (GzCompPfAU.gzc_epiAU R _ SP lo m F fc junk ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27);
      [exact img|exact extent|exact (proj1 (proj2 (proj1 post)))|eapply (proj1 (Frame.stk_split psegsAUS m lo (SP-272) SP stack ltac:(lia)))|
       exact low|exact high|exact saved|].
    intros _. unfold SP. rewrite GzipCompEntryAU.gzcm_wz_unsignedAU. apply evtF_done.
    unfold GzWriteSAU.gz_c_post_cAU, GzWriteSAU.gz_w_postAU; cbv beta iota.
    exists t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,F,fc,m,LBL.
    split; [reflexivity|]. split; [exact post|]. split; [intros idx val at_idx; left; now rewrite blocks|].
    split; [intros idx val k at_idx now_at found; exact (bmapA_In _ _ _ _ found)|exact state].
  Qed.

  Lemma no_output D T L R LB LBL FK lo B m0 m st0 st d0 d g0 g p flush (rest : list Z)
      (ra sp gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      back t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s11 t3 t4 t5 t6 F fc0 fc junk :
    let SP := bv_unsigned sp in let X := gzfpA (bmapA (DState.d_blocks d0) LBL) p g0 in
    272 <= D -> 0 <= flush <= 5 ->
    cpre D T L R m0 st0 d0 LB LBL FK ra sp tp fc0 lo B -> GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m0 tp ->
    handle m0 d0 LBL p g0 ->
    cpost D sp tp L R LB LBL FK X lo m0 st d m LBL fc B R ->
    DState.d_sched32 d = DState.d_sched32 d0 -> DState.d_cfg d = DState.d_cfg d0 ->
    DState.d_alloc_n d = DState.d_alloc_n d0 -> DState.d_blocks d = DState.d_blocks d0 ->
    GzipCompressErrorStateAU.state m0 d0 LBL g0 m d LBL g p -> gz_size g = gz_size g0 ->
    rw_cells psegsAUS m (SP-240) [C8 (wz (p+104))] -> rw_cells psegsAUS m (SP-216) [C8 (wz (shadow_of p+13))] ->
    rw_cells psegsAUS m (SP-272) (GzCompPfAU.gzc_frame junk ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    evtF psegsAUS R (finished D ra sp gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 L LB LBL FK lo B p m0 R g0 d0
      ((0,if flush =? 4 then gz_set_reset 1 g else g,rest),d) st R)
      (GzCompPfAU.gzc_any back SP gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz flush) s6 s7 s8 s9 s5 s11
         t3 t4 t5 t6 F GzCompPf3AU.GZC_1764 fc m).
  Proof.
    intros SP X room flush_ok pre pinned (_ & rep0 & _ & _ & owned0) before sched cfg alloc blocks state size rslot sslot saved.
    destruct (entry D T 272 L R m0 st0 d0 LB LBL FK ra sp tp fc0 lo B p g0 ltac:(lia) pre rep0 owned0)
      as (_ & _ & (low & _ & high & _ & _) & (img & extent) & apart & _ & fp & (positive & top) & floor & _).
    fold SP in low,high,extent,apart.
    pose proof (proj1 state) as current. destruct current as (mode & rep & _).
    destruct (GzipCompEntryAU.gzcm_fieldsAU _ _ _ _ _ _ rep) as (_ & _ & _ & _ & block).
    destruct (GzipFlagStoreAU.fields _ _ _ _ _ _ rep mode) as [reset _].
    eapply (GzCompPf3AU.gzc_p1764AU R _ p flush SP m F fc (wz (gz_reset g)));
      [exact img|eapply rng_sub; [exact extent|lia|lia]|eapply rng_sub; [exact extent|lia|lia]|
       exact (proj1 (proj2 (proj1 before)))|exact positive|exact block|exact fp|exact apart|exact rslot|exact sslot|exact reset|exact flush_ok| |].
    - intros not_finish a1'. rewrite (proj2 (Z.eqb_neq _ _) not_finish).
      eapply GzCompPfAU.gzc_p1804AU; [exact img|]. eapply return_code; eassumption.
    - intros -> m' a2' changed mono valid block' wrote. cbn [Z.eqb].
      pose proof (proj1 (proj2 (proj2 (proj1 before)))) as stack.
      assert (stack' : Frame.stk psegsAUS m' lo SP).
      { eapply Frame.stk_transport_disjoint; [exact stack|exact changed|exact mono|].
        cbn [Frame.disjoint_from fst snd]. intuition lia. }
      assert (saved' : rw_cells psegsAUS m' (SP-272) (GzCompPfAU.gzc_frame junk ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)).
      { eapply Frame.rw_cells_transport; [exact saved|exact changed|exact mono|].
        cbn [Frame.disjoint_from fst snd]. intuition lia. }
      pose proof rep0 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self & _).
      assert (own : forall x, X x -> exists k, In k (LB ++ LBL) /\ ab3_addr k <= x < ab3_addr k + ab3_size k).
      { intros byte_addr hit. destruct (GzipDirectMemoryAU.footprint_block _ _ _ _ _ self owned0 hit) as (k & member & interior).
        exists k. split; [apply in_or_app; right; exact member|exact interior]. }
      destruct self as (k & at_k & addr & span).
      assert (windows : GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL FK) lo SP X [(p+104,p+108)]).
      { constructor; [right; split|constructor].
        - exists k. split; [apply in_or_app; left; apply in_map; apply in_or_app; right; eapply bmapA_In; exact at_k|].
          cbn [fst snd]. lia.
        - intros byte_addr hx. left. cbn [fst snd] in hx. lia. }
      pose proof (GzipErrorDeniedAU.stores_after resv D T L R R m0 m m' st0 st d0 d LB LBL LBL FK ra sp tp fc0 fc lo B X [(p+104,p+108)]
        pre pinned before own sched cfg alloc ltac:(lia) ltac:(lia) changed mono windows valid stack') as post.
      pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 before)))))) as heap.
      pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 post)))))) as heap'.
      assert (after : GzipCompressErrorStateAU.state m d LBL g m' d LBL (gz_set_reset 1 g) p).
      { eapply (GzipFlagStoreAU.write L R _ LB LBL FK m m' d g p false 1);
          [exact heap|exact heap'|exact (proj1 state)|right; reflexivity| |exact mono|exact wrote].
        replace (p+108) with (p+104+4) in changed by ring. exact changed. }
      eapply return_code; first [eassumption|eapply GzipCompressErrorStateAU.compose; eassumption].
  Qed.
  Definition frame_shape cs p (ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) :=
    let regs := [C8 x27;C8 x26;C8 x25;C8 x24;C8 x23;C8 x22;C8 x21;C8 x20;C8 x19;C8 x18;C8 x9;C8 x8;C8 ra] in
    let slot (i offset : nat) (v : Z) :=
      (i < length cs)%nat /\ cells_size (firstn i cs) = offset /\ nth i cs (CB 0 []) = C8 (wz v) in
    (exists scratch, cs = scratch ++ regs /\ cells_size scratch = 168%nat) /\
    slot 4%nat 32%nat (p+104) /\ slot 7%nat 56%nat (shadow_of p+13).

  Lemma frame_view m SP cs p ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 :
    frame_shape cs p ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegsAUS m (SP-272) cs ->
    rw_cells psegsAUS m (SP-240) [C8 (wz (p+104))] /\ rw_cells psegsAUS m (SP-216) [C8 (wz (shadow_of p+13))] /\
    exists junk, rw_cells psegsAUS m (SP-272) (GzCompPfAU.gzc_frame junk ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27).
  Proof.
    intros [(scratch & parts & width) [[length1 [index1 field1]] [length2 [index2 field2]]]] live.
    split.
    - pose proof (GzipCompEntryAU.gzcm_cells_nthAU psegsAUS m (SP-272) cs _ live length1) as at_cell.
      rewrite index1,field1 in at_cell. replace (SP-240) with (SP-272+Z.of_nat 32) by ring. exact at_cell.
    - split.
      + pose proof (GzipCompEntryAU.gzcm_cells_nthAU psegsAUS m (SP-272) cs _ live length2) as at_cell.
        rewrite index2,field2 in at_cell. replace (SP-216) with (SP-272+Z.of_nat 56) by ring. exact at_cell.
      + rewrite parts in live. eexists. pose proof (rw_cells_merge psegsAUS m (SP-272) [] scratch _ live) as saved.
        cbn [List.app] in saved. rewrite width in saved. exact saved.
  Qed.

  Lemma finish_landed D T L R LB LBL FK lo B m st d g p ext flush g' rest ret first last
      (ra sp gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      fc0 s0 s2 s3 reg s7 s8 s9 ms :
    272 <= D -> 0 <= flush <= 5 ->
    cpre D T L R m st d LB LBL FK ra sp tp fc0 lo B -> GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp ->
    handle m d LBL p g ->
    GzWrite_m.defl_step g ext flush = (g',rest,ret,0) -> ret <> -2 ->
    frame_shape (first ++ C8 (wz ret) :: last) p ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    GzipDeflateLandingAU.landed D L R st d LB LBL FK m lo B sp gp tp s0 s2 s3 reg s7 s8 s9 p g ext flush first last ms ->
    evtF psegsAUS R (finished D ra sp gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 L LB LBL FK lo B p m R g d
      ((0,if flush =? 4 then gz_set_reset 1 g' else g',rest),d) st R) ms.
  Proof.
    intros room flush_ok pre pin handle0 model ok shape
      (z & ds & ds' & zr & m' & F & fc & stream & native & signed & post & frame & state & t0 & t1 & t2 & a1 & a2 & a3 & a4 &
       a5 & a6 & a7 & t3 & t4 & t5 & t6 & machine).
    rewrite (GzCompModelL.defl_step_dupd _ _ _ _ _ stream), native in model.
    injection model as state_eq _ ret_eq produced. subst ret g'.
    change (ZIface.zlength (ZIface.zr_output zr) = 0) in produced.
    unfold GzipDeflateLandingAU.destination in machine. rewrite (proj2 (Z.eqb_neq _ _) ok), produced in machine.
    subst ms. unfold GzipDeflateLandingAU.loop_machine.
    destruct (frame_view _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ shape frame) as (reset_slot & shadow_slot & junk & saved).
    eapply no_output with (T:=T) (fc0:=fc0) (m:=m'); first [eassumption|reflexivity|apply GzDeflBridgeP.gz_dupd_size].
  Qed.
End Finish.

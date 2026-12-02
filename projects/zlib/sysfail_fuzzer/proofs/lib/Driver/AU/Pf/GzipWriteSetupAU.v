(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Frame Step MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipOutputState GzipDeflateCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallAU GzDeflCvSAU GzCallInstSAU GzRepsCAU GzWriteSAU
  GzDpostSeqAU AsanW.AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipErrorDeniedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCompPfAU GzCompPf6AU GzCompPf4AU GzipDeflateLandingAU GzipLoopRoundAU GzipLoopHeadAU
  GzipCompEntryAU GzipCompressedStartAU GzipStreamWindowAU GzipOutputHandleAU GzipCompressErrorStateAU GzipRuntimePinAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).


Definition machine SP gp tp t0 t1 t2 p xn nout a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m :=
  let ea := bv_unsigned tp-164 in
  GzCompPfAU.gzc_any (wz GzCompPf4AU.GZC_1044) SP gp tp t0 t1 t2 (wz (shadow_of p+1)) (wz (p+136))
    a0 a1 a2 a3 a4 a5 a6 a7 (wz (2^31)) (wz SHB) (wz nout) (wz xn) (wz (shadow_of p+3)) (wz (shadow_of p+20))
    (wz (p+8)) (wz (p+160)) (wz (p+168)) (wz ea) t3 t4 t5 t6 F GzCompPf6AU.GZC_1060 fc m.

Definition calibrated m SP p (ea : Z) :=
  rw_cells psegsAUS m (SP-136) [C8 (wz (2^31-1))] /\
  rw_cells psegsAUS m (SP-120) [C8 (wz (shadow_of p+9))] /\
  rw_cells psegsAUS m (SP-112) [C8 (wz (p+76))] /\ rw_cells psegsAUS m (SP-128) [C8 (wz (p+28))].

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


  #[local] Abbreviation point := GzipLoopRoundAU.checkpoint.
  #[local] Abbreviation layout := GzipCompressedStartAU.layout.

  Lemma stack_change D T sp tp L R LB LBL FK lo B m0 st d0 g0 p m m1 d g fc0 fc caller cs :
    let SP := bv_unsigned sp in
    272 <= D -> cpre D T L R m0 st d0 LB LBL FK caller sp tp fc0 lo B ->
    GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m0 tp -> handle m0 d0 LBL p g0 ->
    point D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc ->
    munch [(SP-272,SP)] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
    rw_cells psegsAUS m1 (SP-272) cs -> Z.of_nat (cells_size cs) = 272 ->
    point D sp tp L R LB LBL FK lo B m0 st d0 g0 p m1 d g fc.
  Proof.
    intros SP room pre pin h0 (post & saved & sched & cfg & alloc & blocks & size0 & self0 & ids0) changed mono inv1 frame width.
    pose proof h0 as (_ & rep & _ & _ & owned).
    destruct (entry D T 272 L R m0 st d0 LB LBL FK caller sp tp fc0 lo B p g0 ltac:(lia) pre rep owned)
      as (_ & _ & (low & _ & high & _ & _) & _ & _ & _ & _ & _ & floor & _).
    fold SP in low,high.
    pose proof (proj1 (proj2 (proj2 (proj1 post)))) as stack. fold SP in stack.
    destruct (Frame.stk_split psegsAUS m lo (SP-272) SP stack ltac:(lia)) as [below _].
    assert (live : Frame.stk psegsAUS m1 lo SP).
    { pose proof (Frame.stk_of_rw_cells psegsAUS _ _ _ frame) as above. rewrite width in above.
      replace (SP-272+272) with SP in above by ring.
      eapply Frame.stk_merge; [|exact above|lia].
      eapply Frame.stk_transport_disjoint; [exact below|exact changed|exact mono|].
      cbn [Frame.disjoint_from fst snd]; intuition lia. }
    set (X := gzfpA (bmapA (DState.d_blocks d0) LBL) p g0).
    assert (own : forall a, X a -> exists k, In k (LB++LBL) /\ ab3_addr k <= a < ab3_addr k+ab3_size k).
    { intros a hit. exact (proj2 (GzipOutputHandleAU.address _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 pre)) h0 hit)). }
    assert (windows : GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL FK) lo SP X [(SP-272,SP)]).
    { constructor; [left; cbn [fst snd]; lia|constructor]. }
    pose proof (GzipErrorDeniedAU.stores_after resv D T L R R m0 m m1 st st d0 d LB LBL LBL FK caller sp tp fc0 fc lo B X _
      pre pin post own sched cfg alloc ltac:(lia) ltac:(lia) changed mono windows inv1 live) as post1.
    split; [exact post1|]. split; [|exact (conj sched (conj cfg (conj alloc (conj blocks (conj size0 (conj self0 ids0))))))].
    eapply GzipCompressErrorStateAU.compose; [exact saved| |exact size0].
    eapply GzipDeflateLandingAU.stack_only with (sp:=SP) (n:=272);
      [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 post))))))|exact (proj1 saved)|lia|exact changed|exact mono].
  Qed.

  Definition staged D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc last ret flush caller
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp t0 t1 t2 xn nout a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F ms :=
    let SP := bv_unsigned sp in exists m1 first1 u v,
      point D sp tp L R LB LBL FK lo B m0 st d0 g0 p m1 d g fc /\
      layout first1 last p flush caller s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 /\
      rw_cells psegsAUS m1 (SP-272) (first1 ++ C8 (wz ret) :: last) /\
      calibrated m1 SP p (bv_unsigned tp-164) /\ munch [(SP-272,SP)] m m1 /\ wmono psegsAUS m m1 /\
      ms = machine SP gp tp t0 t1 t2 p xn nout u v a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m1.

  Local Ltac load_field slots frame :=
    lazymatch goal with |- rw_cells _ _ (?sp-?off) [C8 (wz ?v)] =>
      exact (GzipCompressedStartAU.read_field _ sp _ off v (slots (off,v) ltac:(cbn [In]; tauto)) frame)
    end.

  Lemma run D T sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc0 fc first last ret flush caller
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra gp t0 t1 t2 xn nout a0 a1 a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F :
    let SP := bv_unsigned sp in
    272 <= D -> cpre D T L R m0 st d0 LB LBL FK caller sp tp fc0 lo B ->
    GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m0 tp -> handle m0 d0 LBL p g0 ->
    point D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc ->
    layout first last p flush caller s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
    rw_cells psegsAUS m (SP-272) (first ++ C8 (wz ret) :: last) ->
    evtF psegsAUS R (staged D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc last ret flush caller
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp t0 t1 t2 xn nout a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F)
      (GzipLoopHeadAU.after GzipOutputState.Send ra SP gp tp t0 t1 t2 p xn nout flush a0 a1 a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F fc m).
  Proof.
    intros SP room pre pin h0 point0 shape frame.
    pose proof h0 as (_ & rep & _ & _ & owned).
    destruct (entry D T 272 L R m0 st d0 LB LBL FK caller sp tp fc0 lo B p g0 ltac:(lia) pre rep owned)
      as (_ & _ & _ & (img & extent) & _).
    pose proof (proj1 (proj2 pre)) as tp0.
    set (ea := bv_unsigned tp-164).
    assert (valid : 0 < ea < 2^47) by (unfold ea; rewrite tp0; split; apply Z.ltb_lt; reflexivity).
    pose proof (proj2 (proj2 (proj2 (proj1 shape) (wz ret)))) as slots.
    unfold GzipCompressedStartAU.fields in slots. rewrite Forall_forall in slots.
    unfold GzipLoopHeadAU.after.
    eapply (GzCompPf6AU.gzc_p1044AU R _ ea SP m F fc); [exact img|exact valid|unfold ea; rewrite tp0; reflexivity|].
    intros u. apply evtF_done. exists m,first,u,a1.
    split; [exact point0|]. split; [exact shape|]. split; [exact frame|].
    split; [unfold calibrated; split; [load_field slots frame|]; split; [load_field slots frame|]; split; load_field slots frame|].
    split; [apply munch_refl|]. split; [apply wmono_refl|reflexivity].
  Qed.
End Setup.

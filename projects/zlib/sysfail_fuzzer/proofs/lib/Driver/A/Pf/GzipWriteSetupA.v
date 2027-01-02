(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Frame Step MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipOutputState GzipDeflateCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzCallA GzDeflCvSA GzCallInstSA GzRepsCA GzWriteSA
  GzDpostSeqA AsanW.AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipErrorDeniedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCompPfA GzCompPf6A GzCompPf7A GzipErrnoSlotA GzipDeflateLandingA GzipLoopRoundA GzipLoopHeadA
  GzipCompEntryA GzipCompressedStartA GzipStreamWindowA GzipOutputHandleA GzipCompressErrorStateA GzipRuntimePinA.
Import ListNotations.
Local Open Scope Z_scope.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).


Definition machine SP gp tp t0 t1 t2 p xn nout a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m :=
  let ea := bv_unsigned tp-164 in
  GzCompPfA.gzc_any (wz GzCompPf6A.GZC_972) SP gp tp t0 t1 t2 (wz (shadow_of p+20)) (wz (p+136))
    a0 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of p+1)) (wz (shadow_of p+3)) (wz (2^31)) (wz xn) (wz nout)
    (wz (p+160)) (wz (2^31-1)) (wz (p+8)) (wz (shadow_of ea)) (wz ea) t3 t4 t5 t6 F GzCompPf7A.GZC_1000 fc m.

Definition calibrated m SP p (ea : Z) :=
  rw_cells psegsAS m (SP-240) [C8 (wz (Z.land ea 7+3))] /\
  rw_cells psegsAS m (SP-120) [C8 (wz (shadow_of p+9))] /\
  rw_cells psegsAS m (SP-112) [C8 (wz (p+76))] /\ rw_cells psegsAS m (SP-128) [C8 (wz (p+28))].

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


  #[local] Abbreviation point := GzipLoopRoundA.checkpoint.
  #[local] Abbreviation layout := GzipCompressedStartA.layout.

  Lemma stack_change D T sp tp L R LB LBL FK lo B m0 st d0 g0 p m m1 d g fc0 fc caller cs :
    let SP := bv_unsigned sp in
    288 <= D -> cpre D T L R m0 st d0 LB LBL FK caller sp tp fc0 lo B ->
    GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m0 tp -> handle m0 d0 LBL p g0 ->
    point D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc ->
    munch [(SP-288,SP)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
    rw_cells psegsAS m1 (SP-288) cs -> Z.of_nat (cells_size cs) = 288 ->
    point D sp tp L R LB LBL FK lo B m0 st d0 g0 p m1 d g fc.
  Proof.
    intros SP room pre pin h0 (post & saved & sched & cfg & alloc & blocks & size0 & self0 & ids0) changed mono inv1 frame width.
    pose proof h0 as (_ & rep & _ & _ & owned).
    destruct (entry D T 288 L R m0 st d0 LB LBL FK caller sp tp fc0 lo B p g0 ltac:(lia) pre rep owned)
      as (_ & _ & (low & _ & high & _ & _) & _ & _ & _ & _ & _ & floor & _).
    fold SP in low,high.
    pose proof (proj1 (proj2 (proj2 (proj1 post)))) as stack. fold SP in stack.
    destruct (Frame.stk_split psegsAS m lo (SP-288) SP stack ltac:(lia)) as [below _].
    assert (live : Frame.stk psegsAS m1 lo SP).
    { pose proof (Frame.stk_of_rw_cells psegsAS _ _ _ frame) as above. rewrite width in above.
      replace (SP-288+288) with SP in above by ring.
      eapply Frame.stk_merge; [|exact above|lia].
      eapply Frame.stk_transport_disjoint; [exact below|exact changed|exact mono|].
      cbn [Frame.disjoint_from fst snd]; intuition lia. }
    set (X := gzfpA (bmapA (DState.d_blocks d0) LBL) p g0).
    assert (own : forall a, X a -> exists k, In k (LB++LBL) /\ ab3_addr k <= a < ab3_addr k+ab3_size k).
    { intros a hit. exact (proj2 (GzipOutputHandleA.address _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 pre)) h0 hit)). }
    assert (windows : GzDpostSeqA.gz_wfx_okA (GzCallA.gz_blocksA LB LBL FK) lo SP X [(SP-288,SP)]).
    { constructor; [left; cbn [fst snd]; lia|constructor]. }
    pose proof (GzipErrorDeniedA.stores_after resv D T L R R m0 m m1 st st d0 d LB LBL LBL FK caller sp tp fc0 fc lo B X _
      pre pin post own sched cfg alloc ltac:(lia) ltac:(lia) changed mono windows inv1 live) as post1.
    split; [exact post1|]. split; [|exact (conj sched (conj cfg (conj alloc (conj blocks (conj size0 (conj self0 ids0))))))].
    eapply GzipCompressErrorStateA.compose; [exact saved| |exact size0].
    eapply GzipDeflateLandingA.stack_only with (sp:=SP) (n:=288);
      [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 post))))))|exact (proj1 saved)|lia|exact changed|exact mono].
  Qed.

  Definition staged D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc last ret flush caller
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp t0 t1 t2 xn nout a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F ms :=
    let SP := bv_unsigned sp in exists m1 first1 u v,
      point D sp tp L R LB LBL FK lo B m0 st d0 g0 p m1 d g fc /\
      layout first1 last p flush caller s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 /\
      rw_cells psegsAS m1 (SP-288) (first1 ++ C8 (wz ret) :: last) /\
      calibrated m1 SP p (bv_unsigned tp-164) /\ munch [(SP-288,SP)] m m1 /\ wmono psegsAS m m1 /\
      ms = machine SP gp tp t0 t1 t2 p xn nout u v a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m1.

  Local Ltac load_field slots frame :=
    lazymatch goal with |- rw_cells _ _ (?sp-?off) [C8 (wz ?v)] =>
      exact (GzipCompressedStartA.read_field _ sp _ off v (slots (off,v) ltac:(cbn [In]; tauto)) frame)
    end.

  Lemma run D T sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc0 fc first last ret flush caller
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra gp t0 t1 t2 xn nout a0 a1 a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F :
    let SP := bv_unsigned sp in
    288 <= D -> cpre D T L R m0 st d0 LB LBL FK caller sp tp fc0 lo B ->
    GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m0 tp -> handle m0 d0 LBL p g0 ->
    point D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc ->
    layout first last p flush caller s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
    rw_cells psegsAS m (SP-288) (first ++ C8 (wz ret) :: last) ->
    evtF psegsAS R (staged D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc last ret flush caller
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp t0 t1 t2 xn nout a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F)
      (GzipLoopHeadA.after GzipOutputState.Send ra SP gp tp t0 t1 t2 p xn nout flush a0 a1 a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F fc m).
  Proof.
    intros SP room pre pin h0 point0 shape frame.
    pose proof h0 as (_ & rep & _ & _ & owned).
    destruct (entry D T 288 L R m0 st d0 LB LBL FK caller sp tp fc0 lo B p g0 ltac:(lia) pre rep owned)
      as (_ & _ & _ & (img & extent) & _).
    pose proof (proj1 (proj2 pre)) as tp0.
    set (ea := bv_unsigned tp-164).
    assert (valid : 0 < ea < 2^47) by (unfold ea; rewrite tp0; split; apply Z.ltb_lt; reflexivity).
    pose proof (proj2 (proj2 (proj2 (proj1 shape) (wz ret)))) as slots.
    unfold GzipCompressedStartA.fields in slots. rewrite Forall_forall in slots.
    destruct shape as [structure (before & old & tail & -> & kind & offset & patches)].
    assert (base : rw_cells psegsAS m (SP-176) [C8 (wz SHB)]) by (load_field slots frame).
    rewrite <-app_assoc in frame.
    destruct (GzipCompEntryA.gzcm_cells_splitA psegsAS m (SP-288) before old (tail++C8 (wz ret)::last) frame)
      as (_ & at_slot & _). rewrite offset in at_slot.
    replace (SP-288+48) with (SP-240) in at_slot by ring.
    unfold GzipLoopHeadA.after.
    eapply (GzipErrnoSlotA.gzc_p972A R _ ea SP m F fc old);
      [exact img|exact extent|exact (proj1 (proj2 (proj1 (proj1 point0))))|exact base|exact kind|exact at_slot|lia|].
    intros m1 changed mono inv1 written.
    set (value := wz (Z.land ea 7+3)).
    set (first1 := before ++ C8 value :: tail).
    assert (frame1 : rw_cells psegsAS m1 (SP-288) (first1 ++ C8 (wz ret) :: last)).
    { unfold first1. rewrite <-app_assoc.
      eapply GzipDeflateCells.store_cell with (old:=old) (m:=m).
      - destruct kind as [[? ->]|[? ->]]; reflexivity.
      - exact frame.
      - rewrite offset. change (munch [(SP-288+48,SP-288+48+8)] m m1).
        replace (SP-288+48+8) with (SP-232) by ring. replace (SP-288+48) with (SP-240) by ring. exact changed.
      - exact mono.
      - rewrite offset. replace (SP-288+48) with (SP-240) by ring. exact written. }
    assert (moved : munch [(SP-288,SP)] m m1).
    { eapply Frame.munch_weaken; [|exact changed]. intros x [out _]. split; [intros inside; apply out; change (SP-240 <= x < SP-232) in inside; lia|exact I]. }
    pose proof (patches value) as layout1.
    destruct (proj2 layout1 (wz ret)) as (width & _ & slots1).
    unfold GzipCompressedStartA.fields in slots1. rewrite Forall_forall in slots1. fold first1 in slots1.
    apply evtF_done. exists m1,first1,value,(wz SHB).
    split; [eapply stack_change; [exact room|exact pre|exact pin|exact h0|exact point0|exact moved|exact mono|exact inv1|exact frame1|exact width]|].
    split; [split; [exact layout1|]; exists before,(C8 value),tail; split; [reflexivity|]; split; [right; eauto|]; auto|].
    split; [exact frame1|]. split; [unfold calibrated; split; [exact written|]; split; [load_field slots1 frame1|]; split; load_field slots1 frame1|].
    split; [exact moved|]. split; [exact mono|reflexivity].
  Qed.
End Setup.

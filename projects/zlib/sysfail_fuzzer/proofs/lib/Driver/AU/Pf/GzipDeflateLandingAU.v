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

Section Stack.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation handle := (GzWriteSAU.gz_whandle_cAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

  Lemma stack_only L R st lb lbl fk m m' d p g sp n :
    Heap.AHEAP AI L R st (GzCallAU.gz_blocksA lb lbl fk) m ->
    handle m d lbl p g -> ATOP <= sp-n ->
    Frame.munch [(sp-n,sp)] m m' -> Frame.wmono psegsAUS m m' ->
    GzipCompressErrorStateAU.state m d lbl g m' d lbl g p.
  Proof.
    intros heap (mode & rep & have & inv & owned) floor moved mono.
    set (map := bmapA (DState.d_blocks d) lbl) in *.
    assert (limits : forall k, In k lbl -> 0 <= ab3_addr k /\ 0 <= ab3_size k /\ ab3_addr k+ab3_size k <= ATOP).
    { intros k live. apply (GzCallInstSAU.gzc_aheap_below_lawA AI _ _ _ _ _ (GzCallAU.to_ablockS k) heap).
      apply in_or_app. left. apply in_map. apply in_or_app. now right. }
    pose proof rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
                      (self & found & address & span) & _).
    pose proof (limits self (GzStateAU.gz_in_heapA_blk map g lbl (gz_self g) self owned (or_introl eq_refl) found)) as bounds.
    assert (where_p : 0 <= p /\ p+248 <= ATOP) by (clear -bounds address span; lia).
    destruct where_p as [positive upper].
    pose proof (GzipCompEntryAU.gzcm_chg_of_munchAU m m' n (sp-n) sp (Z.le_refl _) moved mono) as changed.
    assert (physical : GzStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m' map p g).
    { eapply GzipCompEntryAU.gzcm_rep_chgAU; first [exact rep|exact owned|exact limits|exact floor|exact changed|
        solve [apply GzLeafKeepAU.gz_defrep_frame_of_keepA; exact GzRepsCKeepAU.gz_defrepCA_keepA]|
        solve [apply GzLeafKeepAU.gz_infrep_frame_of_keepA; exact GzRepsCKeepAU.gz_infrepCA_keepA]]. }
    split; [exact (conj mode (conj physical (conj have (conj
      (GzipCompEntryAU.gzcm_whinv_c_chgAU m m' map p g (sp-n) sp positive upper floor changed inv) owned))))|].
    split; [split; intros b s entry; exists s; exact (conj entry eq_refl)|]. split.
    - intros (_ & _ & _ & strict & _). exact (conj mode (conj physical (conj have (conj
        (GzipCompEntryAU.gzcm_whinv_chgAU m m' map p g (sp-n) sp positive upper floor changed strict) owned)))).
    - split; [apply Z.le_refl|]. split; [intros q at_q _; now exists q|].
      intros b s k addr entry mapped inside. pose proof (limits k (bmapA_In _ _ _ _ mapped)) as within.
      assert (addr_ok : 0 <= addr < ATOP) by (clear -within inside; lia).
      exact (GzipCompEntryAU.gzcm_heap_keep_chgAU m m' (sp-n) sp addr addr_ok floor changed).
  Qed.
End Stack.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDeflCvSAU ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDeflateInvokeAU GzipDeflateTestAU GzipStreamWindowAU GzCompPfAU GzCompPf2AU GzCompPf3AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require A.GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipDeflateCells.
Local Opaque deflate_gm.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition destination ret produced :=
  if ret =? -2 then GzCompPf3AU.GZC_1736
  else if produced =? 0 then GzCompPf3AU.GZC_1764 else GzCompPf3AU.GZC_984.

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

  Definition loop_machine sp gp tp s0 s2 s3 saved s7 s8 s9 p have flush
      t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F pc fc m :=
    GzCompPfAU.gzc_any back sp gp tp t0 t1 t2 s0 (wz (p+136)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
     (wz have) (wz flush) saved s7 s8 s9 (wz (p+168)) (wz (shadow_of p+21)) t3 t4 t5 t6 F pc fc m.

  Definition landed D L R st d LB LBL FK m lo B sp gp tp s0 s2 s3 saved s7 s8 s9 p g ext flush first last ms :=
    let map := bmapA (DState.d_blocks d) LBL in
    let input := GzWrite_m.in_src g ext in let have := gz_avail_out g in
    exists z ds ds' zr m2 F fc,
      gz_strm g = GzDef z ds /\ deflate_gm gz_header_zero ds (mkZCall input have z) flush = (ds',zr) /\
      -2^31 <= zr_rc zr < 2^31 /\
      cpost D sp tp L R LB LBL FK (GzStateBlkA.gzfpA map p g) lo m st d m2 LBL fc B R /\
      rw_cells psegsAUS m2 (bv_unsigned sp-272) (first ++ C8 (wz (zr_rc zr)) :: last) /\
      GzipCompressErrorStateAU.state m d LBL g m2 d LBL
        (GzDeflBridgeP.gz_dupd g (zr_strm zr) ds' (zr_output zr) (zr_consumed zr)) p /\
      exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
        let n := zlength (zr_output zr) in let ret := zr_rc zr in
        ms = loop_machine (bv_unsigned sp) gp tp s0 s2 s3 saved s7 s8 s9 p have flush
          t0 t1 t2 (wz (if ret =? -2 then -2 else have-n)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F
          (destination ret n) fc m2.

  Lemma test_return D T L R st d LB LBL FK m lo B caller sp gp tp fc s0 s2 s3 saved s7 s8 s9 p g ext flush first last old ms :
    let SP := bv_unsigned sp in let input := GzWrite_m.in_src g ext in let have := gz_avail_out g in
    272+depth <= D -> cpre D T L R m st d LB LBL FK caller sp tp fc lo B ->
    handle m d LBL p g -> gz_size g <> 0 -> gz_direct g = 0 ->
    rw_cells psegsAUS m (SP-272) (first ++ C8 old :: last) ->
    Z.of_nat (cells_size first) = 272-slot -> Z.of_nat (cells_size (first ++ C8 old :: last)) = 272 ->
    GzipDeflateInvokeAU.returns back (wz (SP-272)) gp tp s0 (wz (p+136)) s2 s3
      (wz have) (wz flush) saved s7 s8 s9 (wz (p+168)) (wz (shadow_of p+21)) L R LB LBL FK lo m st d B p g input flush ms ->
    evtF psegsAUS R (landed D L R st d LB LBL FK m lo B sp gp tp s0 s2 s3 saved s7 s8 s9 p g ext flush first last) ms.
  Proof.
    intros SP input have room pre handle0 size direct frame prefix span restored.
    destruct (GzipDeflateInvokeAU.restore_frame resv D T 272 _ L R st d LB LBL FK m fc lo B g p input flush caller sp
      back gp tp s0 (wz (p+136)) s2 s3 (wz have) (wz flush) saved s7 s8 s9 (wz (p+168)) (wz (shadow_of p+21)) ms
      ltac:(lia) eq_refl room pre handle0 size direct frame span restored) as (outer & frame1 & finish).
    pose proof handle0 as (_ & rep & _ & _ & own).
    assert (depth_ok : 0 < depth) by (apply Z.ltb_lt; reflexivity).
    destruct (entry D T 272 L R m st d LB LBL FK caller sp tp fc lo B p g ltac:(change (0<=272<=D); clear -room depth_ok; lia) pre rep own)
      as (_ & _ & (stack_lo & _ & upper & high & _) & (img & fp_stack) & apart & _ & fp & (positive & _) & floor & _).
    fold SP in stack_lo,upper,high,fp_stack,apart,frame1.
    destruct (GzipStreamWindowAU.buffers _ _ m d LB LBL p g handle0 size direct)
      as (? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & have_ok & _).
    fold have in have_ok.
    destruct restored as (z & ds & inp & outp & stream & _ & _ & _ & raw & physical).
    unfold GzipDeflateInvokeAU.result in raw. fold input have in raw,physical.
    destruct (deflate_gm gz_header_zero ds (mkZCall input have z) flush) as [ds' zr] eqn:call.
    destruct raw as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc' & m1 & junk & -> &
                    ret_ok & _ & _ & _ & (_ & _ & _ & available) & _ & _ & fits & _).
    cbn [ms_mem ms_fcsr MS] in physical,outer,frame1,finish.
    set (n := zlength (zr_output zr)) in *. set (ret := zr_rc zr) in *.
    set (g' := GzDeflBridgeP.gz_dupd g (zr_strm zr) ds' (zr_output zr) (zr_consumed zr)) in *.
    destruct (proj1 physical) as (_ & rep' & _).
    destruct (GzipCompEntryAU.gzcm_fieldsAU _ _ _ _ _ _ rep') as (_ & _ & _ & _ & block).
    assert (slot_at : SP-272 + Z.of_nat (cells_size first) = SP-slot) by (clear -prefix; lia).
    pose proof (GzipDeflateCells.frame_word psegsAUS m1 (SP-272) first last old frame1) as before.
    rewrite slot_at in before. replace (p+136+32) with (p+168) in available by ring.
    assert (back_pc : ret_pc back = back) by
      (apply ret_pc_even; first [split; [apply Z.leb_le|apply Z.ltb_lt]; reflexivity|reflexivity]).
    rewrite back_pc.
    assert (slot_rng : rng R (SP-slot) 8) by (eapply rng_sub; [exact fp_stack|lia|lia]).
    assert (produced : 0 <= n) by (unfold n,zlength; lia).
    assert (room_ok : 0 <= have-n < 2^31) by (clear -have_ok fits produced; lia).
    eapply (GzipDeflateTestAU.gzc_p1400AU R _ p ret have (have-n) SP m1 F fc' old);
      [exact img|exact slot_rng|exact (proj1 (proj2 (proj1 outer)))|exact upper|exact high|exact positive|exact block|
       exact fp|exact apart|exact before|exact available|exact room_ok|exact ret_ok|exact have_ok|].
    intros m2 written mono inv block2 field updated_room.
    replace (SP-152) with (SP-slot+8) in written by ring.
    assert (moved : Frame.munch [(SP-272,SP)] m1 m2).
    { eapply Frame.munch_weaken; [|exact written]. intros addr_at hx.
      change (~ (SP-272 <= addr_at < SP) /\ True) in hx.
      change (~ (SP-slot <= addr_at < SP-slot+8) /\ True). split; [|exact I].
      intros interior. apply (proj1 hx). clear -interior. lia. }
    assert (physical2 : GzipCompressErrorStateAU.state m d LBL g m2 d LBL g' p).
    { eapply GzipCompressErrorStateAU.compose; [exact physical| |apply GzDeflBridgeP.gz_dupd_size].
      eapply stack_only with (sp:=SP) (n:=272); [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 outer))))))|exact (proj1 physical)|
        clear -floor stack_lo; lia|exact moved|exact mono]. }
    assert (frame2 : rw_cells psegsAUS m2 (SP-272) (first ++ C8 (wz ret) :: last)).
    { eapply GzipDeflateCells.store_cell with (old:=C8 old); [reflexivity|exact frame1|now rewrite slot_at|exact mono|now rewrite slot_at]. }
    assert (frame2_size : Z.of_nat (cells_size (first ++ C8 (wz ret) :: last)) = 272).
    { rewrite cells_size_app in span |- *. exact span. }
    pose proof (Frame.stk_of_rw_cells psegsAUS _ _ _ frame2) as live_frame. rewrite frame2_size in live_frame.
    replace (SP-272+272) with SP in live_frame by ring.
    assert (changed := GzipCompEntryAU.gzcm_chg_of_munchAU m1 m2 272 (SP-272) SP (Z.le_refl _) moved mono).
    pose proof (finish m2 changed inv live_frame) as final_post.
    assert (pack : forall a0 a1' pc, a0 = wz (if ret =? -2 then -2 else have-n) -> pc = destination ret n ->
      evtF psegsAUS R (landed D L R st d LB LBL FK m lo B sp gp tp s0 s2 s3 saved s7 s8 s9 p g ext flush first last)
      (loop_machine SP gp tp s0 s2 s3 saved s7 s8 s9 p have flush t0 t1 t2 a0 a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F pc fc' m2)).
    { intros a0 a1' pc -> ->. apply evtF_done.
      exists z,ds,ds',zr,m2,F,fc'. split; [exact stream|]. split; [exact call|]. split; [exact ret_ok|]. split; [exact final_post|].
      split; [exact frame2|]. split; [exact physical2|].
      exists t0,t1,t2,a1',a2,a3,a4,a5,a6,a7,t3,t4,t5,t6. reflexivity. }
    split.
    - intros err. apply pack; unfold destination; now rewrite err,Z.eqb_refl.
    - split; intros ok count; apply Z.eqb_neq in ok; unfold destination.
      + assert (nonempty : (n =? 0) = false) by (apply Z.eqb_neq; lia).
        apply pack; unfold destination; now rewrite ok,?nonempty.
      + assert (empty : n = 0) by lia. apply pack; unfold destination; now rewrite ok,?empty.
  Qed.
  Lemma call_and_test D T ticks L R st d LB LBL FK m lo B caller sp site_ra gp tp F fc g p ext flush first last old
      t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 saved scratch s7 s8 s9 t3 t4 t5 t6 :
    let SP := bv_unsigned sp in
    272+depth <= D -> cpre D T L R m st d LB LBL FK caller sp tp fc lo B ->
    cpre depth ticks L R m st d LB LBL FK back (wz (SP-272)) tp fc lo B ->
    handle m d LBL p g -> gz_size g <> 0 -> gz_direct g = 0 ->
    (gz_avail_in g = 0 \/ exists q, gz_next_in g = GpBuf q) -> 0 <= flush <= 5 ->
    rw_cells psegsAUS m (SP-272) (first ++ C8 old :: last) ->
    Z.of_nat (cells_size first) = 272-slot -> Z.of_nat (cells_size (first ++ C8 old :: last)) = 272 ->
    evtF psegsAUS R (landed D L R st d LB LBL FK m lo B sp gp tp s0 s2 s3 saved s7 s8 s9 p g ext flush first last)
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
    - eapply GzipDeflateInvokeAU.at_site; [exact inner|exact handle0|exact size|exact direct|exact internal|
        exact flags|exact pos|exact block|exact fp].
    - intros ms returned. eapply (test_return D T); eassumption.
  Qed.
End Branch.

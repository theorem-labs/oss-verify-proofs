(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Cells Mem Step MState ZBridge RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzCompModelL GzipDeflateInvariant.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDeflBridgeP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallAU GzCallInstSAU GzDeflCallSAU GzDeflCvSAU GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipStreamWindowAU GzipDeflateBuffersAU GzipDeflateUpdateAU GzipCompressErrorStateAU GzipDeflateCallAU GzCompPfAU GzCompPf3AU.
Module NativeHeap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Local Opaque deflate_gm.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipErrorDeniedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDeflateFrameAU GzipDirectMemoryAU.
Section Deflate.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation depth := GzStackDepthsSA.DEFL_STACK_SA.
  #[local] Abbreviation cpre := (@GzDeflCvSAU.cpreA rc (NativeHeap.AHEAP AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
    GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
    ArmStmtSAU.atraces_okA (fun L => NativeHeap.aresv_ok L resv)).
  #[local] Abbreviation cpost := (@GzDeflCvSAU.cpostA rc (NativeHeap.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA
    GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).

  Definition result ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG LB LBL FK lo m st d B
     pv flush z ds inp outp inb out_cap (ms' : machine_state) :=
    let BL := bmapA (DState.d_blocks d) LBL in
    let '(ds', zr) := deflate_gm gz_header_zero ds (mkZCall inb out_cap z) flush in
           exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32)
                  (m' : word -> option byte) (junk' : list byte),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (zr_rc zr)) a1 a2' a3' a4' a5' a6' a7'
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
             /\ -2^31 <= zr_rc zr < 2^31
             /\ cpost depth sp tp L RNG LB LBL FK (GzDeflCvSAU.gzd_cv_winA BL pv ds outp out_cap) lo m st d m' LBL
                  fc' B RNG
             /\ GzRepsCAU.gz_defrepCA m' BL pv (zr_strm zr) ds'
             /\ ds_gzhead ds' = 0
             /\ GzDeflCallSAU.gzd_cursorsA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                  (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
             /\ rw_cells psegsAUS m' outp [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                          CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk']
             /\ 0 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
             /\ Forall (fun b => 0 <= b < 256) (zr_output zr).

  Definition returns ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG LB LBL FK lo m st d B p g inb flush (ms' : machine_state) :=
    exists z ds inp outp,
      gz_strm g = GzDef z ds /\ zlength inb = gz_avail_in g /\
      rw_cells psegsAUS m (p+136) [C8 (wz inp)] /\
      (exists b bytes k q, gz_out g = Some (b,bytes) /\ bmapA (DState.d_blocks d) LBL b = Some k /\
        gz_next_out g = GpBuf q /\ outp = ab3_addr k + q) /\
      result ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG LB LBL FK lo m st d B
        (p+136) flush z ds inp outp inb (gz_avail_out g) ms' /\
      let '(ds',zr) := deflate_gm gz_header_zero ds (mkZCall inb (gz_avail_out g) z) flush in
      let g' := GzDeflBridgeP.gz_dupd g (zr_strm zr) ds' (zr_output zr) (zr_consumed zr) in
      GzipCompressErrorStateAU.state m d LBL g (ms_mem ms') d LBL g' p.

  Lemma run L RNG st d LB LBL FK m FR fc ticks lo B p g ext flush
    ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 :
    let inb := GzWrite_m.in_src g ext in
    cpre depth ticks L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzWriteSAU.gz_whandle_cAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m d LBL p g ->
    gz_size g <> 0 -> gz_direct g = 0 -> (gz_avail_in g = 0 \/ exists q, gz_next_in g = GpBuf q) ->
    0 <= flush <= 5 ->
    evtF psegsAUS RNG (returns ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG LB LBL FK lo m st d B p g inb flush)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (p+136)) (wz flush) a2 a3 a4 a5 a6 a7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_deflate) fc None m (seg_rom psegsAUS)).
  Proof.
    intros inb pre handle size direct internal flush_ok.
    pose proof (proj1 pre) as (heap & _ & _ & _ & _ & _ & _ & _ & floor & _).
    destruct (GzipDeflateBuffersAU.prepare _ _ L RNG _ d LB LBL FK m g p lo (bv_unsigned sp) ext
      handle size direct heap ltac:(unfold GzCallAU.GZA_PAGE in floor; lia) internal)
      as (z & ds & inp & outp & tail & output_at & state & invariant & head & stream & len & cursors &
          (read & values & in_bound & pos & in_shadow) &
          (write & out_bound & out_positive & above & below & off_stack & off_stream & off_fake & out_shadow & listed) & apart).
    eapply evtF_mono.
    - eapply (GzipDeflateCallAU.deflate resv L RNG st d LB LBL FK m FR fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo B ticks (p+136) flush inp outp (gz_avail_out g) inb z ds tail);
       try eassumption.
      all: try (intros neq; specialize (pos neq); tauto).
      all: try (intros neq; specialize (pos neq); destruct pos as (? & ? & _); lia).
      all: try (intros addr hx; split; [apply off_stream; exact hx|apply apart; exact hx]).
      all: try (intros _; assumption).
      all: try (change (0 <= flush <= 5); exact flush_ok).
    - intros ms' post. exists z, ds, inp, outp. split; [exact state|]. split; [exact len|].
      destruct cursors as [field _]. rewrite Z.add_0_r in field. split; [exact field|].
      split; [exact output_at|]. split; [exact post|].
      unfold result in post. fold inb in post |- *.
      destruct (deflate_gm gz_header_zero ds (mkZCall inb (gz_avail_out g) z) flush) as [ds' zr] eqn:call.
      destruct post as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' &
        FR' & fc' & m' & junk' & -> & _ & (data & _) & defrep & _ & cursor' & bytes' & consumed & fits & valid).
      cbn [ms_mem MS]. destruct data as (_ & _ & _ & _ & heap' & _ & frame & _).
      pose proof (proj1 (proj2 pre)) as pinned. rewrite pinned in frame.
      destruct output_at as (b & os & k & q & out & lookup & next & ->).
      exact (GzipDeflateUpdateAU.returned L RNG _ LB LBL FK m m' (bv_unsigned sp) d p g ext flush z ds ds' zr b os k q
        inp junk' heap heap' frame handle size direct state out lookup next len in_bound values flush_ok call defrep field
        cursor' bytes' consumed fits valid).
  Qed.

  Lemma at_site L RNG st d LB LBL FK m FR fc ticks lo B p g ext flush
     ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 t3 t4 t5 t6 :
    let base := wz (sp-272) in
    let strm := wz (p+136) in
    let av := wz (gz_avail_out g) in
    let sh := wz (shadow_of p+21) in
    let aof := wz (p+168) in
    let back := wz GzCompPf3AU.GZC_1400 in
    cpre depth ticks L RNG m st d LB LBL FK back base tp fc lo B ->
    GzWriteSAU.gz_whandle_cAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m d LBL p g ->
    gz_size g <> 0 -> gz_direct g = 0 -> (gz_avail_in g = 0 \/ exists q, gz_next_in g = GpBuf q) ->
    0 <= flush <= 5 -> 0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    evtF psegsAUS RNG (returns back base gp tp s0 strm s2 s3 av (wz flush) s6 s7 s8 s9 aof sh
      L RNG LB LBL FK lo m st d B p g (GzWrite_m.in_src g ext) flush)
      (GzCompPfAU.gzc_any ra sp gp tp t0 t1 t2 s0 strm a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz flush) s6 s7 s8 s9
         aof sh t3 t4 t5 t6 FR GzCompPf3AU.GZC_1376 fc m).
  Proof.
    intros base strm av sh aof back pre handle size compressed internal flush_ok positive block footprint.
    pose proof (proj1 pre) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & image & _) & _).
    destruct (GzipStreamWindowAU.buffers _ _ m d LB LBL p g handle size compressed)
      as (z & ds & b & bytes & k & q & input & tail & _ & _ & _ & _ & _ & _ & _ & _ &
          _ & _ & _ & _ & bound & (_ & _ & _ & cell) & _).
    replace (p+136+AddrAUS.o_z_stream__avail_out) with (p+168) in cell by ring.
    eapply GzCompPf3AU.gzc_p1376AU; [exact image|exact positive|exact block|exact footprint|exact cell|exact bound|].
    eapply run; eassumption.
  Qed.
  Lemma restore_frame D T n cs L R st d LB LBL FK m fc lo B g p inb flush
      caller sp back gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms' :
    let base := bv_unsigned sp-n in
    let map := bmapA (DState.d_blocks d) LBL in
    let X := GzStateBlkA.gzfpA map p g in
    0 < n -> n mod 8 = 0 -> n+depth <= D ->
    cpre D T L R m st d LB LBL FK caller sp tp fc lo B ->
    GzWriteSAU.gz_whandle_cAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m d LBL p g ->
    gz_size g <> 0 -> gz_direct g = 0 ->
    rw_cells psegsAUS m base cs -> Z.of_nat (cells_size cs) = n ->
    returns back (wz base) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R LB LBL FK lo m st d B p g inb flush ms' ->
    cpost D sp tp L R LB LBL FK X lo m st d (ms_mem ms') LBL (ms_fcsr ms') B R /\
    rw_cells psegsAUS (ms_mem ms') base cs /\
    forall final, GzCallAU.gz_stk_chgA psegsAUS base (bv_unsigned sp) (ms_mem ms') final -> mem_inv psegsAUS final ->
      Frame.stk psegsAUS final base (bv_unsigned sp) -> cpost D sp tp L R LB LBL FK X lo m st d final LBL (ms_fcsr ms') B R.
  Proof.
    intros base map X positive aligned room pre handle size direct saved span
      (z & ds & inp & outp & stream & _ & _ & (b & bytes & k & q & output & found & cursor & ->) & raw & _).
    destruct (GzipStreamWindowAU.buffers _ _ m d LB LBL p g handle size direct)
      as (z0 & ds0 & b0 & os0 & k0 & q0 & input & tail & _ & _ & _ & _ &
          ob & tab & _ & no & range & _ & limit & capacity & _).
    rewrite output in ob. injection ob as <- <-. rewrite found in tab. injection tab as <-.
    rewrite cursor in no. injection no as <-.
    destruct handle as (_ & rep & _ & _ & owned).
    destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
                     self & _ & _ & _ & _ & _ & _ & _ & _ & _ & apart & _).
    assert (sub : forall x, GzDeflCvSAU.gzd_cv_winA map (p+136) ds (ab3_addr k+q) (gz_avail_out g) x -> X x).
    { exact (GzipDeflateFrameAU.window_in_handle map p g z ds b bytes k q (gz_avail_out g) apart self
        stream output found ltac:(lia) ltac:(lia)). }
    unfold result in raw. destruct (deflate_gm gz_header_zero ds (mkZCall inb (gz_avail_out g) z) flush) as [ds' zr].
    destruct raw as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc' & m' & junk & -> & _ & post & _).
    cbn [ms_mem ms_fcsr MS].
    assert (wide : cpost depth (wz base) tp L R LB LBL FK X lo m st d m' LBL fc' B R).
    { eapply GzDpostMonoAU.gz_call_post_monoA; [apply GzCallInstSAU.gzc_apres_monoA|exact post|exact sub]. }
    assert (members : forall addr, X addr -> exists v, In v (LB++LBL) /\ ab3_addr v <= addr < ab3_addr v+ab3_size v).
    { intros addr touch. destruct (GzipDirectMemoryAU.footprint_block map LBL g p addr self owned touch) as (v & live & inside).
      exists v. split; [apply in_or_app; now right|exact inside]. }
    destruct (GzipErrorDeniedAU.caller_return_then resv D T n depth L R R m m' st st d d LB LBL LBL FK caller sp tp fc fc' lo B X cs
      ltac:(apply Z.ltb_lt; reflexivity) eq_refl positive aligned room pre wide members saved span) as (kept & finish).
    split; [|exact (conj kept finish)]. apply finish; [split; [apply Frame.wmono_refl|reflexivity]|exact (proj1 (proj2 (proj1 post)))|].
    pose proof (Frame.stk_of_rw_cells psegsAUS _ _ _ kept) as stack. rewrite span in stack.
    replace (bv_unsigned sp-n+n) with (bv_unsigned sp) in stack by ring. exact stack.
  Qed.

End Deflate.

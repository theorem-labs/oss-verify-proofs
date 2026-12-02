(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Cells Mem Step MState ZBridge RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzStateBlkA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzCallA GzCallInstSA GzDeflCallSA GzDeflCvSA GzRepsCA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipStreamWindowA GzipDeflateBuffersA GzipDeflateUpdateA GzCompPfA GzCompPf3A.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Local Opaque deflate_gm.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDeflateInvokeA GzipExternalInputA GzipExternalDeflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmt2SA.
Section Deflate.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation depth := ZcDeflStmtA.DEFL_STACK_A.
  #[local] Abbreviation cpre := (@GzDeflCvSA.cpreA rc (AMalloc_iface.AHEAP AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA
    ArmStmtSA.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv)).
  Definition source L RNG m (d : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) LB LBL FK p g ext sp tp :=
    exists a, gz_next_in g = GpAt a /\ 0 < gz_avail_in g /\ 0 < gz_avail_out g /\
      0 < a /\ gz_avail_in g < 2^31 /\
      bytes_at psegsAS m a (GzStateP.zbytes (GzWrite_m.zfirst (gz_avail_in g) ext)) /\
      GzWrite_m.byte_list ext /\ gz_avail_in g <= Z.of_nat (length ext) /\
      GzCallA.gz_str_keptA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
        (GzCallInstSA.gzc_aclientA AI) (GzCallA.gz_blocksA LB LBL FK) sp tp a (gz_avail_in g) /\
      TrampSysStmt2SA.buf_asanA m RNG a (gz_avail_in g) /\
      (forall x, a <= x < a+gz_avail_in g -> ~ GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g x) /\
      (a+gz_avail_in g <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= a).

  Lemma run L RNG st d LB LBL FK m FR fc ticks lo B p g ext flush
    ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 :
    let inb := GzWrite_m.in_src g ext in
    cpre depth ticks L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzWriteSA.gz_whandle_cA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m d LBL p g ->
    gz_size g <> 0 -> gz_direct g = 0 -> source L RNG m d LB LBL FK p g ext sp tp ->
    0 <= flush <= 5 ->
    evtF psegsAS RNG (GzipDeflateInvokeA.returns ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG LB LBL FK lo m st d B p g inb flush)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (p+136)) (wz flush) a2 a3 a4 a5 a6 a7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAS.f_deflate) fc None m (seg_rom psegsAS)).
  Proof.
    intros inb pre handle size direct external flush_ok.
    destruct external as (inp & ptr & active & capacity & positive & in_bound & raw_input & ext_bytes & enough & kept & window & outside & fake).
    pose proof (proj1 pre) as (heap & _ & _ & _ & _ & sys & _ & _ & floor & _).
    assert (floor_ok : ATOP <= lo) by (unfold GzCallA.GZA_PAGE in floor; lia).
    destruct (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & depth_bound).
    assert (stack : lo < bv_unsigned sp).
    { change (lo <= bv_unsigned sp - 45056) in depth_bound. lia. }
    pose proof (GzipExternalInputA.prepare _ _ m d LB LBL FK p g lo sp tp ext L RNG _ inp
      handle size active ptr heap floor_ok stack (proj1 (proj2 pre)) positive in_bound raw_input ext_bytes enough kept window outside)
      as (len & values & read & field & gap & high & in_shadow & in_stream & away).
    fold inb in len, values, read.
    destruct (GzipStreamWindowA.buffers _ _ m d LB LBL p g handle size direct) as
      (z & ds & b & os & k & q & raw & tail & state & invariant & head & stream & out & lookup & live & next & start & stop & block_size &
       cap & out_bound & (_ & cursors) & _ & _ & room).
    pose proof handle as (_ & rep & _ & _ & owned).
    destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self & _).
    set (outp := ab3_addr k+q) in *.
    destruct (GzipDeflateBuffersA.output_arguments _ L RNG _ LB LBL FK m g p lo (bv_unsigned sp) z ds b os k q (gz_avail_out g) tail
      owned self heap floor_ok state out lookup live ltac:(lia) ltac:(lia) out_bound room) as
      (write & _ & out_positive & above & below & off_stack & off_stream & off_fake & out_shadow & listed).
    assert (output_at : exists b bytes k q, gz_out g = Some (b,bytes) /\ bmapA (DState.d_blocks d) LBL b = Some k /\
      gz_next_out g = GpBuf q /\ outp = ab3_addr k+q) by (exists b,os,k,q; auto).
    assert (nonempty : inb <> []) by (intro nil; rewrite nil in len; change (0 = gz_avail_in g) in len; lia).
    assert (cursor : GzDeflCallSA.gzd_cursorsA m (p+136) inp (zlength inb) outp (gz_avail_out g)).
    { rewrite len. split; [now rewrite Z.add_0_r|exact cursors]. }
    eapply evtF_mono.
    - eapply (GzipExternalDeflate.deflate resv L RNG st d LB LBL FK m FR fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo B ticks (p+136) flush inp outp (gz_avail_out g) inb z ds tail);
       try eassumption; try (rewrite len).
      all: try assumption.
      all: try (change (0 <= flush <= 5); exact flush_ok).
      all: try (intros _; assumption).
      all: try (intros _; lia).
      all: try (intros _; split; [exact positive|split; assumption]).
      all: try (intros _ addr hx; exact (in_stream z ds addr state hx)).
      all: try (intros addr hx; split; [apply off_stream; exact hx|intros _ ge inside;
        eapply (away b os k q (gz_avail_out g) addr out lookup); [lia|lia|unfold outp in *;lia|exact inside]]).
      all: try (intros _; destruct gap; [now right|now left]).
    - intros ms' post. exists z, ds, inp, outp. split; [exact state|]. split; [exact len|].
      split; [exact field|].
      split; [exact output_at|]. split; [exact post|].
      unfold GzipDeflateInvokeA.result in post. fold inb in post |- *.
      destruct (deflate_gm gz_header_zero ds (mkZCall inb (gz_avail_out g) z) flush) as [ds' zr] eqn:call.
      destruct post as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' &
        FR' & fc' & m' & junk' & -> & _ & (data & _) & defrep & _ & cursor' & bytes' & consumed & fits & valid).
      cbn [ms_mem MS]. destruct data as (_ & _ & _ & _ & heap' & _ & frame & _).
      pose proof (proj1 (proj2 pre)) as pinned. rewrite pinned in frame.
      unfold outp in *.
      exact (GzipDeflateUpdateA.returned L RNG _ LB LBL FK m m' (bv_unsigned sp) d p g ext flush z ds ds' zr b os k q
        inp junk' heap heap' frame handle size direct state out lookup next len ltac:(rewrite len; exact in_bound) values flush_ok call defrep field
        cursor' bytes' consumed fits valid).
  Qed.

  Lemma at_site L RNG st d LB LBL FK m FR fc ticks lo B p g ext flush
     ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 t3 t4 t5 t6 :
    let base := wz (sp-288) in
    let strm := wz (p+136) in
    let av := wz (gz_avail_out g) in
    let sh := wz (shadow_of p+21) in
    let aof := wz (p+168) in
    let back := wz GzCompPf3A.GZC_1296 in
    cpre depth ticks L RNG m st d LB LBL FK back base tp fc lo B ->
    GzWriteSA.gz_whandle_cA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m d LBL p g ->
    gz_size g <> 0 -> gz_direct g = 0 -> source L RNG m d LB LBL FK p g ext base tp ->
    0 <= flush <= 5 -> 0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    evtF psegsAS RNG (GzipDeflateInvokeA.returns back base gp tp s0 strm s2 s3 s4 av sh s7 s8 s9 (wz flush) aof
      L RNG LB LBL FK lo m st d B p g (GzWrite_m.in_src g ext) flush)
      (GzCompPfA.gzc_any ra sp gp tp t0 t1 t2 s0 strm a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 sh s7 s8 s9
         (wz flush) aof t3 t4 t5 t6 FR GzCompPf3A.GZC_1272 fc m).
  Proof.
    intros base strm av sh aof back pre handle size compressed external flush_ok positive block footprint.
    pose proof (proj1 pre) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & image & _) & _).
    destruct (GzipStreamWindowA.buffers _ _ m d LB LBL p g handle size compressed)
      as (z & ds & b & bytes & k & q & input & tail & _ & _ & _ & _ & _ & _ & _ & _ &
          _ & _ & _ & _ & bound & (_ & _ & _ & cell) & _).
    replace (p+136+AddrAS.o_z_stream__avail_out) with (p+168) in cell by ring.
    eapply GzCompPf3A.gzc_p1272A; [exact image|exact positive|exact block|exact footprint|exact cell|exact bound|].
    eapply run; eassumption.
  Qed.
End Deflate.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdNoGuardU ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzDpostSeqAU GzStateAU
  GzRepsCAU GzWriteSAU GzSetparamsSAU GzDeflCallSAU GzAheapFakeApartInstSA ArmStmtSAU AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipStreamWindowAU GzipDeflateBuffersAU
  GzDeflCallPfA GzipParamsDeflateSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA GlobTabsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdStmtA ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdDeflW4KitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdParamsStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AFakeOkAU.
#[local] Abbreviation depth := ZdParamsStmtA.PARAMS_STACK_A.
#[local] Abbreviation fake_apart := ZdParamsStmtA.fake_apartA.
#[local] Abbreviation fake_ivls := ZdParamsStmtA.fake_ivlsA.
#[local] Abbreviation strm_rngs := ZdParamsStmtA.strm_rngsA.
Import ListNotations.
Local Open Scope Z_scope.
Module G := GzCallInstSAU.
Module C := GzCallAU.
Module Rep := GzRepsCAU.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation handle := (GzWriteSAU.gz_whandleAU Rep.gz_defrepCA Rep.gz_infrepCA).
#[local] Abbreviation back := (wz (addr! (AddrAUS.f_gzsetparams+0x1a8+8))).

Module Stream := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.
Module Cursor := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.
Module NativeFrame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.
Module Library := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Module DeflateCall := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzDeflCallPfA.
Module FakeHeap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzAheapFakeApartInstSA.

Section Call.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (GzSetparamsSAU.cpreA (G.gzc_AHEAPA AI) G.gzc_sched_repA G.gzc_rauxv_okA G.gzc_sys_preA
  G.gzc_errno_preA G.gzc_errno_addrA G.gzc_RATPA G.gzc_rt_cellsA G.gzc_glob_shzA ArmStmtSAU.atraces_okA
  (fun L => Heap.aresv_ok L resv)).

Definition returned L R st blocks m map p g z ds ni out lv sv F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ms :=
  let cap := gz_avail_out g in
  let '(ds',zr) := DeflateGz.deflateParams_pm gz_header_zero ds (mkZCall [] cap z) lv sv in
  Stream.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
    (Stream.strm_ivlsA map (p+136) ds ++ [(out,out+cap)] ++ fake_ivls L) depth m (zr_rc zr)
    (fun m' => Rep.gz_defrepCA m' map (p+136) (zr_strm zr) ds' /\
      Cursor.zs_cursorsA m' (p+136) ni 0 (out+zlength (zr_output zr)) (cap-zlength (zr_output zr)) /\
      (exists tail, rw_cells segs m' out [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                        CB (Z.to_nat (cap-zlength (zr_output zr))) tail]) /\
      zlength (zr_output zr) <= cap /\ Forall (fun b => 0<=b<256) (zr_output zr) /\
      DeflateHdrpDef.HDRP gz_header_zero ds' /\ Heap.AHEAP AI L R st blocks m' /\
      NativeFrame.fk_keep_out (strm_rngs map (p+136) ds ++ [(out,cap)]) blocks m m') ms.

Theorem at_site D ticks L R st d lb bs fk m F fc caller outer gp tp t0 t1 t2 s0 s1
  a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo B p g lv sv :
  let map := bmapA (DState.d_blocks d) bs in
  let sp := wz (bv_unsigned outer-80) in
  pre D ticks L R m st d lb bs fk caller outer tp fc lo B ->
  80+depth<=D -> stk segs m lo (bv_unsigned outer-80) ->
  handle m d bs p g -> gz_size g<>0 -> gz_avail_in g=0 -> gz_direct g=0 ->
  -2^31<=lv<2^31 -> -2^31<=sv<2^31 ->
  (forall ni, GzipParamsDeflateSpecAU.native AI ni) ->
  exists z ds ni b os k q,
    gz_strm g=GzDef z ds /\ gz_out g=Some (b,os) /\ map b=Some k /\ gz_next_out g=GpBuf q /\
    0<=ni<2^64 /\ rw_cells segs m (p+136) [C8 (wz ni)] /\
    evtF segs R (returned L R (ModelA.psa_m st) (C.gz_blocksA lb bs fk) m map p g z ds ni (ab3_addr k+q) lv sv
      F back sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo)
      (MS (mkR back sp gp tp t0 t1 t2 s0 s1 (wz (p+136)) (wz lv) (wz sv) a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz AddrAUS.f_deflateParams) fc None m (seg_rom segs)).
Proof.
  intros map sp entry room stack writer size empty compressed level strategy native.
  pose proof (proj1 entry) as (_ & _ & _ & _ & _ & outer_sys & _ & _ & _ & mem_ok & _).
  destruct (G.gzc_sys_pre_lawA _ _ _ _ _ _ outer_sys) as (_ & _ & outer_room).
  assert (cal : pre depth ticks L R m st d lb bs fk back sp tp fc lo B).
  { assert (dep:0<depth) by (apply Z.ltb_lt;reflexivity).
    eapply (GzDpostSeqAU.gz_call_pre_pushA segs AddrAUS.img_lo AddrAUS.img_hi (G.gzc_AHEAPA AI)
      G.gzc_sched_repA G.gzc_rauxv_okA G.gzc_sys_preA G.gzc_errno_preA G.gzc_sys_cellsA G.gzc_errno_addrA
      G.gzc_RATPA G.gzc_rt_cellsA G.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>Heap.aresv_ok L resv)
      (G.gzc_pre_frameA AI _ _) G.gzc_sys_pre_lawA G.gzc_sys_pushA G.gzc_errno_pushA
      D ticks depth ticks L R m m st d lb bs fk caller back outer tp fc (bv_unsigned outer-80) lo B entry);
      first [eassumption|solve [split;[apply wmono_refl|reflexivity]]|
        solve [replace (bv_unsigned outer-(bv_unsigned outer-80)) with 80 by ring;reflexivity]|reflexivity|lia]. }
  destruct cal as [(heap & _ & _ & _ & spB & sys & _ & _ & floor & inv & rt & global & shadow & shadoww &
                     (rst & rsh & rim & rish) & _)
                    (tls & align & even & frm & B47 & _ & _ & _ & _ & _ & _ & top & _)].
  destruct (G.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & free & fit).
  change (ATOP+4096<=lo) in floor.
  pose proof (@ATOP_range rc) as top_range.
  pose proof (GzWriteSAU.gz_whandle_whandle_cAU _ _ _ _ _ _ _ writer) as relaxed.
  destruct (GzipStreamWindowAU.buffers _ _ m d lb bs p g relaxed size compressed)
    as (z & ds & b & os & k & q & raw & junk & stream & _ & nohead &
        ((HA & rep) & members & ([[self base] len] & self_in & low & high)) &
        output & found & listed & next & starts & ends & capacity & cap & cap31 & cursors & _ & _ & bytes).
  set (ni:=bv_unsigned (wz raw)).
  assert (ni64:0<=ni<2^64) by exact (bv_unsigned_in_range 64 (wz raw)).
  rewrite empty in cursors.
  assert (cursor:Cursor.zs_cursorsA m (p+136) ni 0 (ab3_addr k+q) (gz_avail_out g)).
  { unfold Cursor.zs_cursorsA,ni. rewrite Z_to_bv_bv_unsigned. exact cursors. }
  exists z,ds,ni,b,os,k,q. split;[exact stream|]. split;[exact output|]. split;[exact found|]. split;[exact next|].
  split;[exact ni64|]. split;[pose proof (proj1 cursor) as first; now rewrite Z.add_0_r in first|].
  pose proof writer as (_ & physical & _ & ((well & _) & _) & owned).
  destruct physical as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    self_at & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & represented) & _).
  unfold GzStateAU.gz_strm_okA in represented. rewrite stream in represented.
  destruct represented as [_ [lf2 symlo]].
  pose proof rep as (? & _ & _ & _ & _ & _ & rdi).
  destruct well as (_ & _ & _ & _ & _ & _ & _ & _ & _ & initialized).
  destruct (initialized size) as (_ & _ & _ & _ & writer_stream).
  destruct (writer_stream compressed) as (? & ? & z' & ds' & ? & _ & _ & _ & same & _ & _ & _ & header & _).
  rewrite stream in same. injection same as <- <-.
  pose proof (GzipDeflateBuffersAU.output_arguments map L R _ lb bs fk m g p lo (bv_unsigned sp)
    z ds b os k q (gz_avail_out g) junk owned self_at heap ltac:(lia) stream output found listed ltac:(lia) ltac:(lia) cap31 bytes)
    as (_ & _ & positive & image & _ & placement & apart & fake_out & output_slice & _).
  assert (live:forall k, In k (lb++bs) -> In (C.to_ablockS k) (C.gz_blocksA lb bs fk)).
  { intros k' in_list. apply in_or_app; left. now apply in_map. }
  pose proof (live _ self_in) as self_live.
  pose proof (live k (in_or_app _ _ _ (or_intror listed))) as out_live.
  change (base<=p+136) in low. change (p+136+112<=base+len) in high.
  pose proof (GzipStreamWindowAU.buffer_location L R _ _ m (self,base,len) heap self_live) as (_ & below & _).
  change (base+len<=ATOP) in below.
  assert (mapped:forall id j, In id (Library.def_blksA ds) -> map id=Some j -> In (C.to_ablockS j) (C.gz_blocksA lb bs fk)).
  { intros id j present lookup. exact (live j (members id j present lookup)). }
  assert (limits:Stream.stk_apartA map (p+136) ds lo sp).
  { constructor;[right;cbn;lia|]. apply Forall_forall. intros iv inside.
    apply in_flat_map in inside as (id & present & iv_at). destruct (map id) as [j|] eqn:lookup;[|contradiction].
    destruct iv_at as [<-|[]]. right. cbn [snd].
    pose proof (GzipStreamWindowAU.buffer_location L R _ _ m j heap (mapped id j present lookup)) as (_ & jhi & _).
    change (ab3_addr j+ab3_size j<=lo);lia. }
  assert (foot:Stream.zd_fpA R m map (p+136) ds sp depth).
  { split;[exact rim|]. split;[exact rish|]. split.
    - eapply rng_sub;[exact rst|lia|lia].
    - split;[exact (DeflateCall.zs_slice_okA AI L R _ _ m self base len (p+136) heap self_live low high)|].
      intros id j present lookup. eapply GzipStreamWindowAU.output_shadow;[exact heap|exact (mapped id j present lookup)| |];
        unfold ab3_addr,ab3_size;lia. }
  pose proof (FakeHeap.gza_aheap_fake_apart_AI_SA L R _ _ m self base len heap self_live) as self_fake.
  destruct (GlobTabsSAU.glob_tabsSAU AI _ _ _ _ _ heap global) as (trees & config & checksum).
  pose proof heap as instance_heap. rewrite AInstanceFSAU.AI_SA_E in instance_heap.
  destruct (AFakeOkAU.afake_factsAU _ _ _ _ _ _ instance_heap) as (fake_rng & fake_range & fake_align).
  assert (ready:Stream.zd_preA m lo sp back fc depth).
  { unfold Stream.zd_preA. split;[exact inv|]. split;[first [exact rt|exact (proj1 rt)]|]. split;[exact free|]. split;[lia|].
    unfold ATOP_MIN, ATOP_MAX in top_range. split;[lia|]. split;[unfold HIGHMEM_LO;lia|].
    split;[clear -spB B47;lia|exact (conj align (conj shadow (conj even frm)))]. }
  set (out:=ab3_addr k+q) in *.
  assert (region:amem_rng out (Z.max 1 (gz_avail_out g))).
  { pose proof (DeflateCall.lbk_ablkA AI L R _ _ m heap _ out_live) as bands.
    change ((AddrAUS.img_hi<=ab3_addr k /\ ab3_addr k+ab3_size k<=2147446784) \/
      (17594333495296<=ab3_addr k /\ ab3_addr k+ab3_size k<=ATOP)) in bands.
    unfold amem_rng,out,SHB,HIGHMEM_LO,ATOP_MIN,ATOP_MAX in *. destruct bands;[left|right];lia. }
  assert (miss:forall x, out-1<=x<out+gz_avail_out g ->
     ~ Library.fp_strmA (p+136) x /\ ~ Library.fp_blksA map (Library.def_blksA ds) x).
  { intros addr span. specialize (apart addr span). split.
    - intros inside. apply apart. now left.
    - intros (id & j & present & lookup & inside). apply apart. right.
      eapply ZdDeflW4KitA.in_franges_of_In;[|exact inside].
      apply in_flat_map. exists id. split;[exact present|]. change (map id=Some j) in lookup. rewrite lookup;now left. }
  pose proof (native ni R map HA [] DslZlibS.zt_init m L (ModelA.psa_m st) (C.gz_blocksA lb bs fk) F fc back sp gp tp
    t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo (p+136) lv sv out
    (gz_avail_out g) z ds junk rep (conj nohead ni64) ready limits foot config cursor bytes cap31 positive
    ltac:(lia) ltac:(lia) region miss output_slice level strategy
    (ZdNoGuardU.rdi_params_flush_ok _ ds z lv sv (gz_avail_out g) rdi)
    (ZdRdiBlkDefU.lf2_d2_false ds lv sv lf2) (ZdRdiBlkDefU.symlo_c1_false ds lv sv symlo)
    (fun _ _ _=>I) header ltac:(congruence) ltac:(contradiction)
    heap (DeflateCall.lbk_ablkA AI _ _ _ _ _ heap) fake_rng fake_range fake_align
    ltac:(lia) floor tls rst rsh rim rish shadoww trees checksum
    ltac:(exists (C.to_ablockS (self,base,len));exact (conj self_live (conj low high))) mapped
    ltac:(unfold fake_apart;destruct self_fake;[left|right];lia)
    (fun id j present lookup => FakeHeap.gza_aheap_fake_apart_AI_SA L R _ _ m
      (fst (fst j)) (ab3_addr j) (ab3_size j) heap (mapped id j present lookup))
    ltac:(right;exists (C.to_ablockS k);change (In (C.to_ablockS k) (C.gz_blocksA lb bs fk) /\
      ab3_addr k<=out /\ out+gz_avail_out g<=ab3_addr k+ab3_size k);unfold out;split;[exact out_live|lia])
    fake_out ltac:(contradiction) ltac:(contradiction) ltac:(congruence)) as call.
  eapply evtF_mono;[exact call|].
  unfold returned. destruct (DeflateGz.deflateParams_pm gz_header_zero ds (mkZCall [] (gz_avail_out g) z) lv sv) as [ds' zr] eqn:model.
  intros ms post.
  change (DslZlib.hd_lookup (DslZlibS.zt_heads DslZlibS.zt_init) (ds_gzhead ds)) with gz_header_zero in post.
  rewrite model in post. destruct post as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
      regs & fcsr & code & frame & mono & memi & rtcells & stack' & shadows & stream' & remaining).
  do 16 eexists. split;[exact regs|]. split;[exact fcsr|]. split;[exact code|]. split;[exact frame|]. split;[exact mono|].
  split;[exact memi|]. split;[exact rtcells|]. split;[exact stack'|]. split;[exact shadows|]. split;[now exists HA|exact remaining].
Qed.
End Call.

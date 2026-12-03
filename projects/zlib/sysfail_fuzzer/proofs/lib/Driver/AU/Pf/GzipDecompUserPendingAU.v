(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompUserBuffersAU GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipInputLayoutAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipFreshStatement GzInflCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipInflateLiftAU GzipInflateReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StreamInitStaticA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateHead InflateCarDef GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateInvCall.
Import -(notations) ZIface InflateState GzHeader.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt A_tmallocStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation psa_m := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m.
#[local] Abbreviation psa_so := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
#[local] Abbreviation al_fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U.
#[local] Abbreviation AMALLOC_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation to_ablockS := GzCallAU.to_ablockS.
#[local] Abbreviation bmapA := LibBlkMapA.bmapA.
Local Notation wz z := (Z_to_bv 64 z).


#[local] Abbreviation inf_blksS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks.

Module Native := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.GzipFreshStatement.
Module Lift := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipInflateLiftAU.
Module Returns := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipInflateReturnAU.
Import GzInflCallSAU.
Local Abbreviation AI := AInstanceFSAU.AI_SA.
Local Abbreviation gz_infrep := GzRepsCAU.gz_infrepCA.
Local Abbreviation sm_freeS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free.
Local Abbreviation ck_tabs_shz0S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmt.ck_tabs_shz0.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzDecompWalkPfAU GzRdOpsNrLeafPfAU.
Module Walk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzDecompWalkPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun ZHookAgreeS GzipInflateEffect.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzRepsCAU GzLeafStateAU ArmStmtSAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUserDecompAU GzipLookResetPreAU GzipLookReturnedAU
   GzipDecompApartAU GzipDecompBuffersAU GzipDecompRuntimeAU.
Module C := GzCallInstSAU.
Module Buffers := GzipDecompBuffersAU.
Module Base := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Occupancy := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.
Module Trampoline := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_tmallocStmt.
Local Notation segs := psegsAUS.
Local Notation handle_rep := (GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

Section Pending.
Context {rc:runConstT} (RESV:list (Z*Z)).
Variables (L:alayout) (RNG:footprint) (d:DSA) (s:PStateA) (LB LBL:list ablk3) (FK:list ablock) (m:mem)
 (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 last t3 t4 t5 t6:word)
 (FR:bvmap 5 word) (fc:bv 32) (SP p lo B dst had used:Z) (g:gzst) (z:zstrm) (ist:inflate_state).
Local Notation sp := (wz (SP + -160)).
Local Notation ret := (wz (AddrAUS.f_gz_decomp+252)).
Local Notation bl := (bmapA (DState.d_blocks d) LBL).
Local Notation outp := (dst+used).
Local Notation out_cap := (had-used).
Local Notation inb := (GzReadM.gz_in_bytes g).
Local Notation pre := (@GzCallAU.gz_call_preA rc segs AddrAUS.img_lo AddrAUS.img_hi
 (Heap.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA
 C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>Heap.aresv_ok L RESV)).



Theorem run_from (from_head:bool) D T :
  Native.INFZ_STACK_A<=D -> 1<=T -> pre D T L RNG m s d LB LBL FK ret sp tp fc lo B ->
  In [AMALLOC_PC] (al_U L) -> In [AMALLOC_PC; GZI_UPW_MRA_SAU] (al_U L) -> Occupancy.sm_free L FK 0 ->
  GzRdOpsNrLeafPfAU.nrl_geoA 160 SP lo -> GzRdOpsNrLeafPfAU.nrl_fpA RNG 160 SP ->
  handle_rep m bl p g -> GzStateBlkA.gz_in_heapA bl g (LB++LBL) -> GzReadM.gz_rinv g ->
  GzReadRun.gz_wq g -> GzReadRun.gz_ui g -> GzReadRun.gz_rdWB g -> gz_strm g=GzInf z ist ->
  0<gz_avail_in g -> 0<=used<had ->
  GzipDecompStaticOutputAU.inside dst had ->
  rw_cells segs m (p+160) [C8 (wz outp)] -> rw_cells segs m (p+168) [C4 (wz out_cap)] ->
  exists inp internal, GzipLookCopyDataAU.buffer_locations bl g inp internal /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
         (fun hk=>InflateHead.inflate_hm ivar_16 (ZHooksS.gh_z hk) ist (mkZCall inb out_cap z) 0 gz_header_zero) d) s
      (gzi_postAU AI gz_infrep Native.INFZ_STACK_A (wz (AddrAUS.f_gz_decomp + 252)) (wz (SP + -160)) gp tp (wz p) (wz (-2)) (wz (p + 168)) (s3) (wz (p + 144)) (wz (p + 136)) (wz (shadow_of p + 18)) (last) (wz (-3)) (wz SHB) (wz had) (wz (shadow_of p + 21)) L RNG d s LB LBL FK lo (p + 136) inp outp out_cap
           inb ist m)
      (GzipUserDecompAU.input_start from_head p had s3 last ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
        t3 t4 t5 t6 FR fc m SP).
Proof.
  intros depth ticks call singleton row free geo frame physical owned [rh empty] wq ui wb stream pending used_fit destination_region destination count_cell.
  assert (depth_positive:0<Native.INFZ_STACK_A) by (vm_compute;congruence).
  destruct (GzipDecompRuntimeAU.runtime RESV D T L RNG m s d LB LBL FK ret sp tp fc lo B Native.INFZ_STACK_A
     ltac:(lia) ticks call) as (hook & errno & uar & shadow & fake_range & fake_area & ceiling &
     (lenfix & distfix & order & checks) & lbase & lext & dbase & dext).
  pose proof (GzipDecompRuntimeAU.fake_slot L LB LBL FK free) as slot.
  pose proof (proj1 call) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & globals & _ & _ & image_fp & _).
  destruct call as [(heap & _ & _ & _ & _ & _ & _ & _ & floor & _) _].
  change (ATOP+4096<=lo) in floor.
  destruct (GzipLookReturnedAU.fields L RNG m _ _ LB LBL FK p g heap physical rh)
    as (block & handle & handle_end & _).
  pose proof geo as [room [_ [limit [high _]]]].
  assert (sp_value:bv_unsigned sp=SP + -160) by (apply Mem.wa_unsigned;unfold HIGHMEM_LO in high;lia).
  pose proof block as [aligned [_ region]]. assert (p_value:bv_unsigned (wz p)=p)
    by (apply Mem.wa_unsigned;unfold amem_rng, HIGHMEM_LO, SHB in region;lia).
  
  pose proof rh as (_ & _ & _ & _ & _ & sizes & _).
  destruct (@GzipLookResetPreAU.stream rc L RNG m _ _ LB LBL FK lo sp p g ltac:(lia) ltac:(lia) rh wq heap physical)
    as (z' & ist' & zstream & rep & _ & car & _ & _ & str_block & separated & str_fp).
  rewrite stream in zstream;inversion zstream;subst z' ist'.
  pose proof rh as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & cars & _).
  destruct (cars z ist stream) as (_ & _ & _ & head).
  specialize (ui z ist stream).
  assert (fixed:GzipDecompStaticOutputAU.inside outp out_cap) by (clear - destination_region used_fit;unfold GzipDecompStaticOutputAU.inside in *;lia).
  destruct (GzipDecompUserBuffersAU.pending L RNG _ m _ LB LBL FK p g outp out_cap lo
      heap physical owned (conj rh empty) wb pending globals image_fp fixed ltac:(lia) destination count_cell)
    as (inp & internal & junk & locations & cursor & input_bytes & valid & count & max_input & cap & output &
      ib & in_mem & in_slice & out_mem & out_slice).
  assert (self:GzStateBlkA.blk_isA bl (gz_self g) p 248).
  { destruct physical as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & which & _).
    exact which. }
  pose proof (GzReadM.gz_rhinv_want g rh) as [_ want].
  destruct (GzipDecompUserBuffersAU.separate L RNG _ m _ LB LBL FK p g inp internal z ist outp out_cap
      heap owned self locations stream fixed ltac:(lia)) as (before & input_apart & output_apart).
  rewrite <-count in input_apart,output_apart.
  destruct (Buffers.limits L RNG _ m LB LBL FK _ _ heap ib) as [_ in_end].
  assert (out_range:rng RNG outp out_cap) by (destruct (out_slice outp out_cap ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & rr & _);exact rr).
  assert (out_pos:0<outp) by (clear - fixed;unfold GzipDecompStaticOutputAU.inside in fixed;lia).
  assert (out_end:outp+out_cap<=lo) by (pose proof (@ATOP_lo rc) as bound;clear - fixed floor bound;unfold GzipDecompStaticOutputAU.inside,ATOP_MIN in *;lia).
  exists inp,internal. split;[exact locations|].
  destruct (GzipInflateEffect.run ivar_16 ZHooksD.G0 ist (mkZCall inb out_cap z) 0 gz_header_zero (ZHooksS.gs0 d))
    as (value & gs & machine_model & effect).
  destruct (ZHookAgreeS.inflrun _ ZHooksD.G0 d ist inb out_cap z value gs machine_model)
    as (ghost & schedule & log_eq & tick_eq & sys_eq & errno_eq).
  eapply (ZliftSKitA.zliftS_of_zcA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0
    (fun G hk=>InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) 0 gz_header_zero)
    d value ghost gs s _ _ schedule machine_model log_eq tick_eq sys_eq errno_eq).
  eapply (GzipUserDecompAU.read_input RESV from_head L RNG d s LB LBL FK m ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s3 last t3 t4 t5 t6 FR fc SP p had lo inp outp out_cap inb z ist junk);
    first [assumption | exact (or_intror fixed) | exact (or_introl ltac:(lia)) | solve [intros;exact (conj in_mem (conj ib in_slice))] |
           solve [intros;exact (conj out_mem (conj (or_intror fixed) out_slice))] |
           solve [intros;exfalso;lia] | solve [rewrite sp_value;lia] | lia].
Qed.
Definition run := run_from true.
End Pending.

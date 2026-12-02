(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require GzipInputLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require GzipFreshStatement GzInflCallSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipInflateLiftA GzipInflateReturnA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require StreamInitStaticA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA StackA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_hookStmt A_tmallocStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflCtx6a.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation psa_m := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m.
#[local] Abbreviation psa_so := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top.
#[local] Abbreviation al_fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U.
#[local] Abbreviation AMALLOC_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation to_ablockS := GzCallA.to_ablockS.
#[local] Abbreviation bmapA := LibBlkMapA.bmapA.
Local Notation wz z := (Z_to_bv 64 z).


#[local] Abbreviation inf_blksS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks.

Module Native := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc.GzipFreshStatement.
Module Lift := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzipInflateLiftA.
Module Returns := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzipInflateReturnA.
Import GzInflCallSA.
Local Abbreviation AI := AInstanceFSA.AI_SA.
Local Abbreviation gz_infrep := GzRepsCA.gz_infrepCA.
Local Abbreviation sm_freeS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free.
Local Abbreviation ck_tabs_shz0S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21.Ck6aStmt.ck_tabs_shz0.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzDecompWalkPfA GzRdOpsNrLeafPfA.
Module Walk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzDecompWalkPfA.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcL0 GzDcV.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallInstSA GzRepsCA GzStateA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipLookReturnedA GzipDecompResumeA
   GzipDecompHandleA GzipDecompApartA GzipDecompTableA GzipDecompEffectsA.
Module Effects:=GzipDecompEffectsA.
Module C := GzCallInstSA.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module N := GzRdOpsNrLeafPfA.
Local Notation segs := psegsAS.
Local Notation rep := (GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).

Section Step.
Context {rc:runConstT} (RESV:list (Z*Z)).
Variables (L:alayout) (RNG:footprint) (d:DSA) (s:PStateA) (LB LBL:list ablk3) (FK:list ablock) (m:mem)
  (gp tp s3 last:word) (SP p lo inp base used:Z) (g:gzst) (z:zstrm) (ist:inflate_state).
Local Notation sp := (wz (SP + -144)).
Local Notation ret := (wz (AddrAS.f_gz_decomp+232)).
Local Notation bl := (bmapA (DState.d_blocks d) LBL).
Local Notation had := (2*gz_size g).
Local Notation out_cap := (had-used).
Local Notation outp := (base+used).
Local Notation inb := (GzReadM.gz_in_bytes g).
Local Notation pre := (@GzCallA.gz_call_preA rc segs AddrAS.img_lo AddrAS.img_hi
 (Heap.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA
 C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L=>Heap.aresv_ok L RESV)).

Theorem recover D T fc B ist' zr header ds ps Rx ms :
  0<=D -> pre D T L RNG m s d LB LBL FK ret sp tp fc lo B ->
  N.nrl_geoA 144 SP lo -> N.nrl_fpA RNG 144 SP ->
  rep m bl p g -> GzStateBlkA.gz_in_heapA bl g (LB++LBL) -> GzReadM.gz_rinv g ->
  gz_strm g=GzInf z ist -> 0<gz_avail_in g -> 0<=used<had ->
  GzipLookCopyDataA.buffer_locations bl g inp base ->
  (gzi_postA AI gz_infrep (wz (AddrAS.f_gz_decomp + 232)) (wz (SP + -144)) gp tp (wz p) (wz (p + 68)) (wz (p + 168)) (s3) (wz (p + 144)) (wz (p + 136)) (wz (shadow_of p + 18)) (wz (-3)) (wz SHB) (wz had) (wz (shadow_of p + 21)) (last) L RNG d s LB LBL FK lo (p + 136) inp outp out_cap
           inb ist m) (((ist',zr),header),ds) ps Rx ms ->
  let mf:=ms_mem ms in let h:=GzDcL0.dg2c g ((ist',zr),header) in
  exists lib, let table:=bmapA (DState.d_blocks ds) lib in
    Effects.F.post D sp tp L RNG LB LBL FK (GzStateBlkA.gzfpA bl p g) lo m ps ds mf lib (ms_fcsr ms) B Rx /\
    GzCallA.gz_lkeepA d ds LBL lib /\
    DState.d_alloc_n d<=DState.d_alloc_n ds<=DState.d_alloc_n d+1 /\
    DState.d_cfg ds=DState.d_cfg d /\ DState.d_sched32 ds=DState.d_sched32 d /\
    DslZlibS.zt_sys (DState.d_t ds)=DslZlibS.zt_sys (DState.d_t d) /\
    Heap.AHEAP AI L Rx (psa_m ps) (GzCallA.gz_blocksA LB lib FK) mf /\
    LibBlkMapA.lbl_relA (DState.d_blocks ds) lib /\
    GzCallA.gz_ids_okA (DState.d_blocks ds) (DState.d_alloc_n ds) /\
    (forall b obj,bl b=Some obj -> table b=Some obj) /\
    GzStateBlkA.gz_in_heapA table h lib /\ rep mf table p h /\
    gzi_cursorsA mf (p+136) (inp+zr_consumed zr) (gz_avail_in g-zr_consumed zr)
      (outp+zlength (zr_output zr)) (out_cap-zlength (zr_output zr)) /\
    (exists raw,rw_cells segs mf outp [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                   CB (Z.to_nat (out_cap-zlength (zr_output zr))) raw]) /\
    LazyCallRegion.agrees segs (fun a=>base<=a<outp \/ SP-144<=a<SP) m mf.
Proof.
  intros nonneg entry geo fp physical owned inv stream pending used_ok locations returned mf h.
  pose proof entry as [primary extra].
  destruct primary as (heap0 & paired & _ & _ & _ & _ & _ & _ & floor & _).
  destruct extra as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & oldids & _).
  change (ATOP+4096<=lo) in floor.
  pose proof geo as [room [_ [ceiling [high _]]]].
  assert (spval:bv_unsigned sp=SP + -144) by (apply Mem.wa_unsigned;unfold HIGHMEM_LO in high;lia).
  pose proof (GzipLookReturnedA.fields L RNG m (psa_m s) _ LB LBL FK p g heap0 physical (proj1 inv)) as (block & handle & _).
  assert (self:GzStateBlkA.blk_isA bl (gz_self g) p 248).
  { destruct physical as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & atp & _);exact atp. }
  assert (inheap:gzi_in_blocksA (LB++LBL) p 248).
  { destruct self as (obj & hit & addr & extent). exists obj;split;[apply in_or_app;right;eapply LibBlkMapA.bmapA_In;exact hit|];lia. }
  destruct (GzipDecompApartA.caller_regions L RNG _ LB LBL FK m heap0 _ g p inp base used z ist (bv_unsigned sp)
     owned self locations stream ltac:(lia) ltac:(rewrite spval;lia)) as (front & stack & others).
  destruct (GzipDecompResumeA.inspect L RNG d s LB LBL FK m gp tp s3 last SP p had lo inp outp out_cap inb ist
    ist' zr header ds ps Rx ms returned block handle fp inheap) as
    (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & fr & fc' & mu &
     point & _ & block' & _ & _ & _ & _ & frame).
  assert (same:mu=mf) by (unfold mf;rewrite point;reflexivity). subst mu.
  destruct returned as (growth & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 &
    fr1 & fc1 & mu & nb & fresh & point1 & frm & shape & err & ticks & interval & unique & relation & heap1 & so &
    sched & ram & runtime & errno & stk & sh & pres & code & perm & engine & cursors & bytes & consumed & _).
  assert (same:mu=mf) by (unfold mf;rewrite point1;reflexivity). subst mu.
  assert (db:DState.d_blocks ds=nb++DState.d_blocks d) by (rewrite shape at 1;reflexivity).
  destruct (GzipDecompTableA.extend L Rx _ mf LB FK _ LBL nb fresh _ _ g z ist ((ist',zr),header)
    heap1 paired oldids relation unique interval (proj1 ticks) owned stream perm) as (newids & carry & live).
  pose proof locations as (bi & ii & bo & oo & ki & ko & off & input & output & im & om & ptr & source & target & limits).
  pose proof (proj1 inv) as (_ & _ & allocated & _ & _ & bound & valid & _).
  destruct allocated as [(empty & _)|(pos & b & bytesi & b' & byteso & ei & leni & eo & leno)];[lia|].
  rewrite input in ei;inversion ei;subst b bytesi. destruct (valid pending) as (off' & ptr' & low & last').
  rewrite ptr in ptr';inversion ptr';subst off'.
  pose proof (GzReadRunPf.in_bytes_len _ _ _ _ input ptr low ltac:(lia) ltac:(lia)) as count.
  rewrite count in cursors,consumed.
  assert (sys_same:DslZlibS.zt_sys (DState.d_t ds)=DslZlibS.zt_sys (DState.d_t d)) by (rewrite shape at 1;reflexivity).
  assert (config:DState.d_cfg ds=DState.d_cfg d) by (rewrite shape at 1;reflexivity).
  assert (sched_same:DState.d_sched32 ds=DState.d_sched32 d) by (rewrite shape at 1;reflexivity).
  assert (format:GzCallA.gz_xpostA (ms_fcsr ms)) by (rewrite point1;exact frm).
  assert (post:Effects.F.post D sp tp L RNG LB LBL FK (GzStateBlkA.gzfpA bl p g) lo m ps ds mf (fresh++LBL) (ms_fcsr ms) B Rx).
  { eapply (Effects.call_post RESV D T L RNG Rx m mf s d ps ds LB LBL fresh FK ret sp tp fc _ lo B p g z ist inp base used);
      first [eassumption|lia|solve [rewrite db;exact newids]|solve [rewrite db;now apply LibBlkMapA.lbl_relA_app]]. }
  exists (fresh++LBL);cbv zeta;split;[exact post|]. split.
  { intros id e obj _ _ found;apply in_or_app;right;eapply LibBlkMapA.bmapA_In;exact found. }
  split;[exact ticks|]. split;[exact config|]. split;[exact sched_same|]. split;[exact sys_same|]. rewrite db.
  split;[exact heap1|]. split;[now apply LibBlkMapA.lbl_relA_app|]. split;[exact newids|]. split;[exact carry|]. split;[exact live|]. split.
  - eapply (GzipDecompHandleA.rebuild L Rx _ m mf _ _ LB LBL (fresh++LBL) FK p g z ist ist' zr header inp base
      (outp+zlength (zr_output zr)) (out_cap-zlength (zr_output zr)));
      first [eassumption|exact (fun a r=>frame a (front a r))|idtac].
    intros id obj member notself outst notout mapped a range.
    apply frame,(others _ _ _ member outst notself mapped range). intros bs eq;exfalso;exact (notout _ _ eq eq_refl).
  - split;[exact cursors|]. split;[exact bytes|]. intros a [written|saved].
    + apply frame,(others bo ko a);try assumption.
      * unfold gz_blks;rewrite input,output;cbn;tauto.
      * intros inflated. pose proof (GzDcV.blks_parts g bi ii bo oo
          (proj1 (stdpp.base.NoDup_ListNoDup _) (proj1 owned)) input output) as [_ separate].
        rewrite stream in separate;exact (proj1 (separate _ inflated) eq_refl).
      * pose proof (proj1 (stdpp.base.NoDup_ListNoDup _) (proj1 owned)) as nd.
        unfold gz_blks in nd;rewrite input,output in nd;inversion nd as [|name names away tail].
        intros eq;apply away;rewrite <-eq;cbn;tauto.
      * lia.
      * intros;lia.
    + apply frame,stack;rewrite spval;lia.
Qed.
End Step.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Cells Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadAtSkipBufferModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzReadSA GzCallA GzCallInstSA GzRepsCA GzWriteSA GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadSourceA GzipReadFrameA GzRdOpsNrPfA
  GzipGetcBufferedFrameA GzWriteIdlePfA GzipReadAtSkipBufferWalkA GzipReadAtSkipBufferFrameA
  GzipReadAtSkipBufferHandleA GzipReadBufferLoopFrameA GzipRuntimePinA GzipReadFileLoopRunA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Module M := GzipReadAtSkipBufferModel.
Module Frame := GzipReadAtSkipBufferFrameA.
Module F := GzipReadFrameA.
Module Run := GzipReadFileLoopRunA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).

Theorem enter {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n
    ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk Q :
  let SP:=bv_unsigned sp in
  4368<=D -> 0<n<=32768 -> gz_mode g=GZ_READ -> 0<gz_skip g<=gz_have g ->
  bv_unsigned a0=p -> Frame.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  rw_cells psegsAS m io [CB (Z.to_nat n) junk] ->
  (forall r2 r4 r9 b0 b1 b2 b3 b4 b5 j0 j8 j56 mid,
    Frame.pre resv D T L R mid st d lb lib fk ra sp tp fc lo B -> handle mid d lib p (M.skipped g) ->
    F.grd_st_preA p mid R SP lo (F.grd_spill2A j0 j8 j56 p++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
    rw_cells psegsAS mid io [CB (Z.to_nat n) junk] -> Frame.post D sp tp L R lb lib fk (Frame.window d lib p g n) lo m st d mid lib fc B R ->
    evtF psegsAS R Q (F.grd_ms2A (AddrAS.f_gz_read+848) p r2 (wz io) r4 (wz n) (wz 0) r9
      ra gp tp t0 t1 t2 b0 b1 b2 b3 b4 b5 a6 a7 t3 t4 t5 t6 fr fc mid SP)) ->
  evtF psegsAS R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz io) (wz n) a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros SP depth width mode pending file pre hand dst tail.
  pose proof (proj1 (proj1 hand)) as rep.
  pose proof (GzWriteIdlePfA.gzwi_in_heap_app _ g lb lib (proj2 hand)) as owned.
  destruct (GzipReadSourceA.output L R _ lb lib fk m d p g (gz_skip g) (proj1 (proj1 pre)) hand mode ltac:(lia)) as
    (fits & _ & block & count & position & skipcell & _ & cursor & id & k & member & mapped & lower & bound & pointer & _).
  destruct (GzRdOpsNrPfA.nr_entryA (C.gzc_AHEAPA AI) C.gzc_sched_repA C.gzc_rauxv_okA
      C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
      ArmStmtSA.atraces_okA (fun l=>H.aresv_ok l resv) GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
      ltac:(apply C.gzc_sys_pre_lawA) ltac:(apply C.gzc_aheap_below_lawA) ltac:(apply C.gzc_aheap_fp_lawA)
      ltac:(apply C.gzc_rt_shbase_lawA) D T 272 L R m st d lb lib fk ra sp tp fc lo B p g ltac:(lia) pre rep owned)
    as (inv & stack & geo & foot & away & shadow & (p0 & upper) & floor & room & blocks).
  destruct (GzipGetcBufferedFrameA.block m d lib p g hand) as (obj & listed & addr & sz).
  assert (known:In (GzCallA.to_ablockS obj) (GzCallA.gz_blocksA lb lib fk)) by (apply in_or_app;left;apply in_map,in_or_app;right;exact listed).
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ (proj1 (proj1 pre)) known) as (above & _).
  change (AddrAS.img_hi<=ab3_addr obj) in above. change (ab3_addr obj=p) in addr.
  destruct shadow as [zero|(base & hfp)];[assert (0<AddrAS.img_hi) by (apply Z.ltb_lt;reflexivity);lia|].
  assert (entry:GzipReadFrameA.grd_entry_preA a0 sp p (gz_skip g) m R lo).
  { split;[exact file|]. split;[lia|]. repeat first [assumption|split]. }
  fold SP in geo,away,foot,room |- *.
  eapply evtF_cut;[eapply GzipReadAtSkipBufferWalkA.start with (have:=gz_have g)(cursor:=cursor)(pos:=gz_pos g)(lo:=lo);
    first [exact entry|eassumption|lia]|].
  intros ms (r2 & r4 & r9 & b0 & b1 & b2 & b3 & b4 & b5 & j0 & j8 & j56 & mid & -> & ready &
    have' & next' & pos' & zero' & changes & wm). fold SP in ready,changes |- *.
  destruct (GzipReadBufferLoopFrameA.whole_stack p mid R SP lo
    (F.grd_spill2A j0 j8 j56 p++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) eq_refl ready) as (valid & restored).
  pose proof geo as (stack_floor & _). fold SP in stack_floor.
  destruct (Frame.recover resv D T L R m mid st d lb lib fk ra sp tp fc lo B p g n pre hand ltac:(lia)
    changes wm valid restored) as (midpre & firstpost).
  assert (newhand:handle mid d lib p (M.skipped g)).
  { eapply (GzipReadAtSkipBufferHandleA.updated m mid d lib p g SP cursor);first [eassumption|lia|idtac].
    intros bid bk live hit. apply blocks;eapply GzStateA.gz_in_heapA_blk;[exact owned|right;exact live|exact hit]. }
  apply (tail r2 r4 r9 b0 b1 b2 b3 b4 b5 j0 j8 j56 mid midpre newhand ready);[|exact firstpost].
  eapply rw_cells_transport;[exact dst|exact changes|exact wm|].
  assert (io+32768<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity).
  unfold GzipReadAtSkipBufferWalkA.writes;cbn [disjoint_from cells_size csize];rewrite Nat.add_0_r,Z2Nat.id by lia;intuition lia.
Qed.

Theorem start {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n
    ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk Q :
  let SP:=bv_unsigned sp in
  4368<=D -> 0<n<=32768 -> gz_mode g=GZ_READ -> 0<gz_skip g<=gz_have g ->
  bv_unsigned a0=p -> Frame.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  rw_cells psegsAS m io [CB (Z.to_nat n) junk] ->
  (forall mid ms,
    Run.frame_at resv D T (AddrAS.f_gz_read+848) L R st lb lib fk lo B p n ra sp gp tp
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 mid d (M.skipped g) [] ms ->
    Frame.post D sp tp L R lb lib fk (Frame.window d lib p g n) lo m st d mid lib fc B R -> evtF psegsAS R Q ms) ->
  evtF psegsAS R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz io) (wz n) a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros SP depth width mode pending file pre runtime hand dst tail.
  eapply (enter resv D T L R m st d lb lib fk lo B p g n ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk);try eassumption.
  intros r2 r4 r9 b0 b1 b2 b3 b4 b5 j0 j8 j56 mid parent newhand spill cells first.
  destruct (GzipReadBufferLoopFrameA.reenter resv D T L R m mid st d lb lib fk ra sp tp fc lo B p g n
    ltac:(lia) ltac:(lia) pre runtime hand first) as (_ & pinned).
  apply (tail mid);[|exact first].
  unfold Run.frame_at. cbn [length Z.of_nat]. rewrite Z.sub_0_r,Z.add_0_r.
  exists junk,j0,j8,j56,r2,r4,r9,ra,t0,t1,t2,b0,b1,b2,b3,b4,b5,a6,a7,t3,t4,t5,t6,fr,fc.
  split;[reflexivity|]. do 4 (split;[assumption|]). split;[|exact cells].
  unfold GzReadSA.buf_bytesA. split;[split;[cbn;tauto|apply bytes_at_nil;split;first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity]]|].
  unfold wr_at;split;[apply Z.leb_le;reflexivity|]. split;[cbn;apply Z.leb_le;reflexivity|intros j within;cbn in within;lia].
Qed.

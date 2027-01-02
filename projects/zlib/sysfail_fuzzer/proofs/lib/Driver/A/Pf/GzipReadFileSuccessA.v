(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk FP Cells Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzCallA GzStateA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileStartA GzipReadFileStartFrameA
  GzipReadFileAfterLoopA GzipReadFileTurnsA GzipReadFrameA GzipReadFileEntryA GzipUngetcCallA.
Import ListNotations. Open Scope Z_scope.
Module C := GzCallInstSA.
Module P := TrampSysStmt.
Module H := AMalloc_iface.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation io := AddrAS.d_sc_io.
#[local] Abbreviation rep := (GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
#[local] Abbreviation pin := (GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA).

 
Lemma from_entry {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n
  ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk r bytes sy err Q :
  let SP:=bv_unsigned sp in let lm:=bmapA (DState.d_blocks d) lib in
  4416<=D -> 0<n<=32768 -> 2*gz_size g<=n -> gz_mode g=GZ_READ -> gz_how g=COPY ->
  gz_skip g=0 -> gz_have g=0 -> gz_again g=0 -> gz_eof g=0 ->
  bv_unsigned a0=p -> GzipReadFileStartFrameA.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  rep m lm p g -> gz_in_heapA lm g (lb++lib) -> rw_cells psegsAS m io [CB (Z.to_nat n) junk] ->
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,bytes,sy,err) ->
  (forall mid j0 ms, AddrAS.img_hi<=p -> p+248<=ATOP -> rep mid lm p g ->
    GzipReadFrameA.grd_st_preA p mid R SP lo
      (GzipReadFileEntryA.grd_spill3A j0 p (C.gzc_errno_addrA tp) ++
       GzipReadFrameA.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
    rw_cells psegsAS mid (p+16) [C8 (wz (gz_pos g))] ->
    GzipReadFileTurnsA.exit resv T L R st d lb lib fk lo B p (gz_fd g) n SP (wz n) (wz 0) gp tp fr fc mid r bytes sy err ms ->
    rw_cells psegsAS mid io [CB (Z.to_nat n) junk] ->
    munch [(SP-272,SP);P.errno_ivl tp] m mid -> wmono psegsAS m mid -> evtF psegsAS R Q ms) ->
  evtF psegsAS R Q
  (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz io) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) fr (wz AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros SP lm deep width direct mode copy skip empty again more file entry pinned represented owned data model cont.
  eapply evtF_cut.
  - exact (GzipReadFileStartA.start resv D T L R m st d lb lib fk lo B p g n ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk deep width direct mode copy skip empty again more file entry pinned represented owned data).
  - intros ms (b1 & b2 & b3 & b4 & b5 & j0 & mid & -> & loop & child & locale & buf & _ & kept & frame & first & wm).
    fold SP in first,loop,frame. fold lm in kept.
    pose proof kept as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
      (object & mapped & addr & sz) & cells & _).
    pose proof (GzStateA.gz_in_heapA_blk lm g (lb++lib) (gz_self g) object owned (or_introl eq_refl) mapped) as listed.
    assert (member:In (GzCallA.to_ablockS object) (GzCallA.gz_blocksA lb lib fk))
      by (unfold GzCallA.gz_blocksA;apply in_or_app;left;now apply in_map).
    pose proof (H.AI_block_bounds AInstanceFSA.AI_SA _ _ _ _ _ _ (proj1 (proj1 entry)) member) as (above & _ & bound).
    change (AddrAS.img_hi<=ab3_addr object) in above. change (ab3_addr object+ab3_size object<=ATOP) in bound.
    assert (low:AddrAS.img_hi<=p) by lia. assert (high:p+248<=ATOP) by lia.
    assert (position:rw_cells psegsAS mid (p+16) [C8 (wz (gz_pos g))])
      by exact (GzipUngetcCallA.field mid p _ 16%nat _ cells eq_refl).
    pose proof entry as [(_ & _ & _ & _ & _ & sys & _) _].
    pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (syscells & _).
    pose proof (SysCellsP.sys_cells_wf _ _ _ _ syscells) as wf.
    pose proof (GzipReadFileTurnsA.run_empty resv T L R st d lb lib fk lo B p (gz_fd g) n SP (wz n) (wz 0) gp tp fr fc mid
      (DslZlibS.zt_sys (DState.d_t d)) 0 junk (wz (AddrAS.f_gz_read+1224)) t0 t1 t2 (wz (C.gzc_errno_addrA tp))
      b1 b2 b3 b4 b5 a6 a7 t3 t4 t5 t6 width low high wf ltac:(lia) child locale loop buf) as turns.
    rewrite model in turns. eapply evtF_cut;[exact turns|].
    intros ms ended. exact (cont mid j0 ms low high kept frame position ended buf first wm).
Qed.

Theorem run {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n
  ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk r bytes sy err :
  let SP:=bv_unsigned sp in let lm:=bmapA (DState.d_blocks d) lib in
  4416<=D -> 0<n<=32768 -> 2*gz_size g<=n -> gz_mode g=GZ_READ -> gz_how g=COPY ->
  gz_skip g=0 -> gz_have g=0 -> gz_again g=0 -> gz_eof g=0 ->
  bv_unsigned a0=p -> GzipReadFileStartFrameA.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  rep m lm p g -> gz_in_heapA lm g (lb++lib) -> rw_cells psegsAS m io [CB (Z.to_nat n) junk] ->
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,bytes,sy,err) -> 0<r ->
  evtF psegsAS R (fun ret=>exists i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 mf,
    ret=MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz n) y1 y2 y3 y4 y5 y6 y7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr (ret_pc ra) fc None mf (seg_rom psegsAS) /\
    rw_cells psegsAS mf io [CB (length bytes) (map (Z_to_bv 8) bytes)] /\
    rw_cells psegsAS mf (p+16) [C8 (wz (gz_pos g+n))] /\ C.gzc_sys_cellsA mf sy /\
    rw_cells psegsAS mf (C.gzc_errno_addrA tp) [C4 (wz err)] /\
    munch [(io,io+n);(SP-4416,SP);(P.PLAN_TAB AddrAS.d_fabsent,P.SYS_END AddrAS.d_fabsent);P.errno_ivl tp;(p+16,p+24)] m mf /\
    wmono psegsAS m mf /\ mem_inv psegsAS mf /\ stk psegsAS mf lo SP)
  (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz io) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) fr (wz AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros SP lm deep width direct mode copy skip empty again more file entry pinned represented owned data model positive.
  eapply (from_entry resv D T L R m st d lb lib fk lo B p g n ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk r bytes sy err _ deep width direct mode copy skip empty again
    more file entry pinned represented owned data model).
  intros mid j0 ms low high _ frame position ended _ first wm. eapply evtF_mono.
  - exact (GzipReadFileAfterLoopA.finish resv T L R st d lb lib fk lo B p (gz_fd g) n (gz_pos g) ra sp gp tp fr fc mid
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 (C.gzc_errno_addrA tp) r bytes sy err ms width positive low high frame position ended).
  - intros ret (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & mf & -> &
      filled & advanced & sys' & errno' & rest & wm' & valid & stack).
    exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,mf. split;[reflexivity|].
    split;[exact filled|]. split;[exact advanced|]. split;[exact sys'|]. split;[exact errno'|]. split.
    + eapply munch_trans;[|exact rest]. intros addrw away;apply first.
      unfold P.errno_ivl in *;fold SP in first,rest |- *;cbn [outside] in *;intuition lia.
    + exact (conj (wmono_trans _ _ _ _ wm wm') (conj valid stack)).
Qed.

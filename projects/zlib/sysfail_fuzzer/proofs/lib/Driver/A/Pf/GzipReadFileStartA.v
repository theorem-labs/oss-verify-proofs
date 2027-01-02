(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk FP Cells Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA AddrAS GzRepsCA GzCallA GzCallInstSA GzStateA TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileStartWalkA GzipReadFileStartFrameA
  GzipReadFrameA GzipReadFileLoopA GzipReadFileEntryA GzipOpenSystemA GzipUngetcCallA GzRdOpsNrPfA GzRdOpsNrLeafPfA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Module File := GzipReadFileEntryA.
Module Frame := GzipReadFileStartFrameA.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation io := AddrAS.d_sc_io.
#[local] Abbreviation rep := (GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
#[local] Abbreviation pin := (GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA).
#[local] Abbreviation depth := TrampSysStmt2SA.READ_DEPTH_A.

Lemma fields_with_eof incoming m lm p g : rep m lm p g -> gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> gz_eof g=incoming ->
  rw_cells psegsAS m (p+72) [C4 (wz 1)] /\ rw_cells psegsAS m (p+88) [C4 (wz incoming)] /\
  rw_cells psegsAS m p [C4 (wz 0)] /\ rw_cells psegsAS m (p+76) [C4 (wz (gz_again g))] /\
  rw_cells psegsAS m (p+112) [C8 (wz (gz_skip g))] /\ rw_cells psegsAS m (p+40) [C4 (wz (gz_size g))] /\
  rw_cells psegsAS m (p+28) [C4 (wz (gz_fd g))] /\ gz_s32 (gz_fd g) /\ 0<=gz_size g.
Proof.
  intros represented mode copy have eof.
  pose proof represented as (pa & ma & ia & oa & nx & stream & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
    self & cells & _ & _ & _ & _ & ranges & _ & _ & _ & _ & block).
  assert (reading:GzStateP.gz_rd g=true) by (unfold GzStateP.gz_rd;rewrite mode,Z.eqb_refl;reflexivity).
  assert (how:rw_cells psegsAS m (p+72) [C4 (wz 1)]).
  { pose proof (GzipUngetcCallA.field m p _ 72%nat _ cells eq_refl) as h.
    change (rw_cells psegsAS m (p+72) [C4 (wz (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw))]) in h;now rewrite reading,copy in h. }
  assert (more:rw_cells psegsAS m (p+88) [C4 (wz incoming)]).
  { pose proof (GzipUngetcCallA.field m p _ 88%nat _ cells eq_refl) as h.
    change (rw_cells psegsAS m (p+88) [C4 (wz (GzStateP.pick (GzStateP.gz_rd g) (gz_eof g) ef))]) in h;now rewrite reading,eof in h. }
  assert (empty:rw_cells psegsAS m p [C4 (wz 0)])
    by (replace p with (p+Z.of_nat 0) at 1 by lia;rewrite <-have;exact (GzipUngetcCallA.field m p _ 0%nat _ cells eq_refl)).
  assert (normal:rw_cells psegsAS m (p+76) [C4 (wz (gz_again g))]) by (exact (GzipUngetcCallA.field m p _ 76%nat _ cells eq_refl)).
  assert (skip0:rw_cells psegsAS m (p+112) [C8 (wz (gz_skip g))]) by (exact (GzipUngetcCallA.field m p _ 112%nat _ cells eq_refl)).
  assert (size:rw_cells psegsAS m (p+40) [C4 (wz (gz_size g))]) by exact (GzipUngetcCallA.field m p _ 40%nat _ cells eq_refl).
  assert (fd:rw_cells psegsAS m (p+28) [C4 (wz (gz_fd g))]) by exact (GzipUngetcCallA.field m p _ 28%nat _ cells eq_refl).
  pose proof ranges as (_ & _ & _ & fdrange & sizerange & _). unfold gz_u32 in sizerange.
  exact (conj how (conj more (conj empty (conj normal (conj skip0 (conj size (conj fd (conj fdrange (proj1 sizerange))))))))).
Qed.

Definition fields := fields_with_eof 0.

Lemma errno_ready {rc:runConstT} resv D T L R st d lb lib fk lo B ra sp tp fc m p :
  let SP:=bv_unsigned sp in let E:=C.gzc_errno_addrA tp in
  272<=D -> Frame.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> AddrAS.img_hi<=p ->
  GzRdOpsNrLeafPfA.nrl_geoA 272 SP lo ->
  rw_cells psegsAS m E [C4 (wz (DslZlibS.zt_errno (DState.d_t d)))] /\ File.grd_errnoA p E m R SP /\
  (0<=E /\ E+4<=AddrAS.img_hi /\ E+4<=SHB /\ E mod 4=0).
Proof.
  intros SP E deep entry above geo.
  pose proof entry as [(_ & _ & _ & _ & _ & _ & errno & _ & _ & _ & _ & glob & _ & _ & (_ & _ & _ & shade) & _)
    (thread & _)].
  assert (err:rw_cells psegsAS m E [C4 (wz (DslZlibS.zt_errno (DState.d_t d)))]) by (eapply C.gzc_errno_cell_lawA;exact errno).
  destruct (GzipOpenSystemA.interceptor resv D T L R st d lb lib fk lo B ra sp tp fc m ltac:(lia) entry)
    as (_ & _ & _ & errfp & errmem).
  assert (ebounds:0<=E /\ E+4<=AddrAS.img_hi /\ E+4<=SHB /\ E mod 4=0)
    by (unfold E;rewrite thread;repeat split;first [apply Z.leb_le;reflexivity|reflexivity]).
  assert (eglobal:File.grd_errnoA p E m R SP).
  { split;[unfold E;rewrite thread;exact (C.gzc_errno_shzA m glob)|].
    split;[exact (proj2 (proj2 (proj2 ebounds)))|]. split;[exact errmem|]. split;[left;pose proof geo as (capacity & _ & _ & _ & il);lia|]. split;[left;lia|]. split;[exact errfp|].
    eapply rng_sub;[exact shade|unfold E;rewrite thread;apply Z.leb_le;reflexivity|unfold E;rewrite thread;apply Z.leb_le;reflexivity]. }
  exact (conj err (conj eglobal ebounds)).
Qed.

Theorem start {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n
  ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk :
  let SP:=bv_unsigned sp in let E:=C.gzc_errno_addrA tp in let lm:=bmapA (DState.d_blocks d) lib in
  4416<=D -> 0<n<=32768 -> 2*gz_size g<=n -> gz_mode g=GZ_READ -> gz_how g=COPY ->
  gz_skip g=0 -> gz_have g=0 -> gz_again g=0 -> gz_eof g=0 ->
  bv_unsigned a0=p -> Frame.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  rep m lm p g -> gz_in_heapA lm g (lb++lib) -> rw_cells psegsAS m io [CB (Z.to_nat n) junk] ->
  evtF psegsAS R (fun ms=>exists b1 b2 b3 b4 b5 j0 mf,
    ms=F.grd_ms2A (AddrAS.f_gz_read+1256) p (wz n) (wz io) (wz n) (wz n) (wz 0) (wz 0)
      (wz (AddrAS.f_gz_read+1224)) gp tp t0 t1 t2 (wz E) b1 b2 b3 b4 b5 a6 a7 t3 t4 t5 t6 fr fc mf SP /\
    GzipReadFileLoopA.grd_loop_preA p (gz_fd g) n 0 mf R SP /\
    Frame.pre resv depth T L R mf st (Frame.cleared d) lb lib fk (wz (AddrAS.f_gz_read+1308)) (wz (SP-272)) tp fc lo B /\
    pin mf tp /\ rw_cells psegsAS mf io [CB (Z.to_nat n) junk] /\
    Frame.pre resv D T L R mf st (Frame.cleared d) lb lib fk ra sp tp fc lo B /\ rep mf lm p g /\
    F.grd_st_preA p mf R SP lo (File.grd_spill3A j0 p E ++ F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) /\
    munch [(SP-272,SP);(E,E+4)] m mf /\ wmono psegsAS m mf)
  (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz io) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) fr (wz AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros SP E lm deep width direct mode copy skip have again eof file entry locale represented owned buf.
  destruct (fields m lm p g represented mode copy have eof) as (how & more & empty & normal & skip0 & size & fd & fdrange & sizerange).
  rewrite again in normal;rewrite skip in skip0.
  pose proof represented as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    self & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & block).
  destruct (GzRdOpsNrPfA.nr_entryA (C.gzc_AHEAPA AInstanceFSA.AI_SA) C.gzc_sched_repA C.gzc_rauxv_okA
      C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
      ArmStmtSA.atraces_okA (fun layout=>H.aresv_ok layout resv) GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
      ltac:(apply C.gzc_sys_pre_lawA) ltac:(apply C.gzc_aheap_below_lawA) ltac:(apply C.gzc_aheap_fp_lawA)
      ltac:(apply C.gzc_rt_shbase_lawA) D T 272 L R m st d lb lib fk ra sp tp fc lo B p g
      ltac:(lia) entry represented owned) as (inv & stack & geo & foot & apart & shadow & (p0 & upper) & floor & room & bounds).
  fold SP in geo,foot,apart,room. pose proof self as (object & mapped & location & object_size).
  assert (objects:forall id k, In id (gz_blks g) -> lm id=Some k ->
     AddrAS.img_hi<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP).
  { intros id k live found. pose proof (GzStateA.gz_in_heapA_blk lm g (lb++lib) id k owned live found) as listed.
    assert (member:In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb lib fk))
      by (unfold GzCallA.gz_blocksA;apply in_or_app;left;now apply in_map).
    exact (H.AI_block_bounds AInstanceFSA.AI_SA _ _ _ _ _ _ (proj1 (proj1 entry)) member). }
  pose proof (objects (gz_self g) object (or_introl eq_refl) mapped) as (high & _).
  assert (above:AddrAS.img_hi<=p) by lia. destruct shadow as [null|(base & handlefp)];[lia|].
  assert (entered:F.grd_entry_preA a0 sp p 0 m R lo) by (unfold F.grd_entry_preA;repeat first [assumption|lia|split]).
  destruct (errno_ready resv D T L R st d lb lib fk lo B ra sp tp fc m p ltac:(lia) entry above geo) as (err & eglobal & ebounds).
  pose proof entry as [_ (thread & _)].
  eapply evtF_mono;[eapply GzipReadFileStartWalkA.start with (ev:=DslZlibS.zt_errno (DState.d_t d))(lo:=lo)(sz:=gz_size g);
    first [eassumption|lia]|].
  intros ms (b1 & b2 & b3 & b4 & b5 & j0 & mf & -> & zero & changed & saved & valid & short & wm).
  fold SP E in zero,changed,saved,short |- *.
  pose proof (stk_release psegsAS mf lo (SP + -272) _ short saved ltac:(lia)) as restored.
  change (stk psegsAS mf lo (SP + -272 + 272)) in restored. replace (SP + -272 + 272) with SP in restored by ring.
  destruct (Frame.prepare resv D T L R m mf st d lb lib fk ra sp tp fc lo B deep entry locale changed wm valid restored zero)
    as (parent & child & pinned).
  pose proof (Frame.keep_handle m mf lm p g SP E above upper ltac:(lia) (proj1 ebounds) (proj1 (proj2 ebounds))
    (proj1 (proj2 (proj2 ebounds))) objects changed wm represented) as kept.
  pose proof kept as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?
    & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & block').
  assert (fd':rw_cells psegsAS mf (p+28) [C4 (wz (gz_fd g))]).
  { eapply rw_cells_transport;[exact fd|exact changed|exact wm|]. change ((p+28+4<=SP-272 \/ SP<=p+28) /\ (p+28+4<=E \/ E+4<=p+28) /\ True);intuition lia. }
  assert (data:rw_cells psegsAS mf io [CB (Z.to_nat n) junk]).
  { eapply rw_cells_transport;[exact buf|exact changed|exact wm|].
    assert (io+32768<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity).
    assert (E+4<=io \/ io+32768<=E) by (unfold E;rewrite thread;first [left;apply Z.leb_le;reflexivity|right;apply Z.leb_le;reflexivity]).
    cbn [disjoint_from cells_size csize];rewrite Nat.add_0_r,Z2Nat.id by lia;intuition lia. }
  exists b1,b2,b3,b4,b5,j0,mf. split;[reflexivity|]. split.
  - unfold GzipReadFileLoopA.grd_loop_preA. repeat first [exact fdrange|assumption|lia|split].
  - split;[exact child|]. split;[exact pinned|]. split;[exact data|]. split;[exact parent|]. split;[exact kept|].
    split;[|exact (conj changed wm)]. exact (conj block' (conj (conj saved (conj short (conj valid (conj geo foot)))) (conj apart handlefp))).
Qed.

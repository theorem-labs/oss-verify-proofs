(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk FP Cells Arr ZBridge Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA AddrAS GzRepsCA GzCallA GzCallInstSA GzStateA TrampSysStmt2SA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadBufferedA GzipReadModeA GzipReadFileStartA GzipReadRetryReportA GzipRuntimePinA GzWriteIdlePfA GzipReadFileStartFrameA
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
#[local] Abbreviation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation post := (GzCallA.gz_call_postA psegsAS (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation window d lib p g dest n := (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf dest n a).
Local Notation X d lib p g n := (window d lib p g io n).

Lemma setup_stack_at {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n ra sp tp a0 fc junk dest :
  let top:=bv_unsigned sp in
  272<=D -> 0<n<=32768 -> 0<=gz_skip g -> bv_unsigned a0=p ->
  Frame.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  (dest+n<=lo \/ top<=dest) -> rw_cells psegsAS m dest [CB (Z.to_nat n) junk] ->
  F.grd_entry_preA a0 sp p (gz_skip g) m R lo /\
  forall mid cs, cells_size cs=272%nat -> munch [(lo,top)] m mid -> wmono psegsAS m mid ->
    F.grd_st_preA p mid R top lo cs ->
    Frame.pre resv D T L R mid st d lb lib fk ra sp tp fc lo B /\ pin mid tp /\ handle mid d lib p g /\
    rw_cells psegsAS mid dest [CB (Z.to_nat n) junk] /\ post D sp tp L R lb lib fk (window d lib p g dest n) lo m st d mid lib fc B R.
Proof.
  intros top deep width skip file pre runtime hand away dst.
  pose proof (proj1 (proj1 hand)) as represented. pose proof (proj2 hand) as owned.
  pose proof represented as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    self & cells & _ & _ & _ & _ & ranges & _ & _ & _ & _ & block).
  pose proof (GzipUngetcCallA.field m p _ 112%nat _ cells eq_refl) as sk.
  change (rw_cells psegsAS m (p+112) [C8 (wz (gz_skip g))]) in sk.
  assert (fit:gz_s64 (gz_skip g)) by (unfold gz_ranges in ranges;tauto). unfold gz_s64 in fit.
  pose proof (GzWriteIdlePfA.gzwi_in_heap_app _ g lb lib owned) as owned_all.
  destruct (GzRdOpsNrPfA.nr_entryA (C.gzc_AHEAPA AI) C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
    ArmStmtSA.atraces_okA (fun l=>H.aresv_ok l resv) GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
    C.gzc_sys_pre_lawA (C.gzc_aheap_below_lawA AI) (C.gzc_aheap_fp_lawA AI) C.gzc_rt_shbase_lawA D T 272
    L R m st d lb lib fk ra sp tp fc lo B p g ltac:(lia) pre represented owned_all)
    as (inv & stack & geo & foot & apart & shadow & (lower & upper) & floor & room & bounds).
  fold top in geo,foot,apart,room. destruct shadow as [null|[base handlefp]].
  { destruct self as (k & mapped & location & size).
    pose proof (GzStateA.gz_in_heapA_blk _ g (lb++lib) _ _ owned_all (or_introl eq_refl) mapped) as member.
    assert (known:In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb lib fk)) by
      (unfold GzCallA.gz_blocksA;apply in_or_app;left;now apply in_map).
    pose proof (H.AI_block_bounds AI _ _ _ _ _ _ (proj1 (proj1 pre)) known) as (above & _).
    change (AddrAS.img_hi<=ab3_addr k) in above.
    assert (0<AddrAS.img_hi) by (apply Z.ltb_lt;reflexivity). lia. }
  split;[unfold F.grd_entry_preA;repeat first [assumption|lia|split]|].
  intros mid cs size writes wm ready.
  pose proof ready as (_ & (saved & short & valid & _ & _) & _).
  pose proof (stk_release psegsAS mid lo (top + -272) _ short saved ltac:(lia)) as restored.
  rewrite size in restored. change (stk psegsAS mid lo (top + -272 + 272)) in restored. replace (top + -272 + 272) with top in restored by ring.
  assert (changed:GzCallA.gz_stk_chgA psegsAS lo top m mid).
  { split;[exact wm|]. intros addr outside_stack;apply writes. destruct geo as (space & _);cbn [outside];fold top;intuition lia. }
  assert (first:forall W:Z->Prop, post D sp tp L R lb lib fk W lo m st d mid lib fc B R).
  { intro W. eapply GzRdOpsNrPfA.nr_callpostA with (RNG:=R);first [eassumption|GzipReadModeA.frame_law]. }
  destruct (GzRdOpsNrPfA.nr_reppostA _ _ ltac:(GzipReadModeA.frame_law) ltac:(GzipReadModeA.frame_law)
    m mid _ p g (lb++lib) lo top represented owned_all bounds lower upper floor changed) as (rep' & wh).
  pose proof pre as [_ (thread & _ & even & _ & _ & _ & _ & _ & ticks & _)]. subst tp.
  destruct (GzipReadRetryReportA.next_budget resv D T T L R R m mid st st d d lb lib lib fk ra sp fc fc lo B p g n ra
    even ltac:(lia) ltac:(lia) pre runtime hand (first _) eq_refl eq_refl (Z.le_refl _) ticks) as (parent & pinned).
  split;[exact parent|]. split;[exact pinned|]. split.
  - destruct hand as [[_ [read write]] live]. split;[exact (conj rep' (conj read (fun md=>conj (proj1 (write md)) (wh (proj2 (write md))))))|exact live].
  - split;[|apply first].
    eapply rw_cells_transport;[exact dst|exact writes|exact wm|].
    cbn [disjoint_from cells_size csize];rewrite Nat.add_0_r,Z2Nat.id by lia. fold top. destruct geo as (space & _);intuition lia.
Qed.

Lemma io_below {rc:runConstT} resv D T L R m st d lb lib fk ra sp tp fc lo B n :
  Frame.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> n<=32768 -> io+n<=lo.
Proof.
  intros [(_ & _ & _ & _ & _ & _ & _ & _ & floor & _) _] width.
  change (ATOP+4096<=lo) in floor.
  assert (io+32768<=ATOP_MIN) by (apply Z.leb_le;reflexivity). pose proof (@ATOP_lo rc);lia.
Qed.

Lemma setup_stack {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n ra sp tp a0 fc junk :
  let top:=bv_unsigned sp in
  272<=D -> 0<n<=32768 -> 0<=gz_skip g -> bv_unsigned a0=p ->
  Frame.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  rw_cells psegsAS m io [CB (Z.to_nat n) junk] ->
  F.grd_entry_preA a0 sp p (gz_skip g) m R lo /\
  forall mid cs, cells_size cs=272%nat -> munch [(lo,top)] m mid -> wmono psegsAS m mid ->
    F.grd_st_preA p mid R top lo cs ->
    Frame.pre resv D T L R mid st d lb lib fk ra sp tp fc lo B /\ pin mid tp /\ handle mid d lib p g /\
    rw_cells psegsAS mid io [CB (Z.to_nat n) junk] /\ post D sp tp L R lb lib fk (X d lib p g n) lo m st d mid lib fc B R.
Proof.
  intros top deep width skip file pre runtime hand dst.
  eapply (setup_stack_at resv D T);first [eassumption|left;eapply io_below;[exact pre|lia]].
Qed.

Lemma setup {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n ra sp tp a0 fc junk :
  let top:=bv_unsigned sp in
  272<=D -> 0<n<=32768 -> 0<=gz_skip g -> bv_unsigned a0=p ->
  Frame.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  rw_cells psegsAS m io [CB (Z.to_nat n) junk] ->
  F.grd_entry_preA a0 sp p (gz_skip g) m R lo /\
  forall mid cs, cells_size cs=272%nat -> munch [(top-272,top)] m mid -> wmono psegsAS m mid ->
    F.grd_st_preA p mid R top lo cs ->
    Frame.pre resv D T L R mid st d lb lib fk ra sp tp fc lo B /\ pin mid tp /\ handle mid d lib p g /\
    rw_cells psegsAS mid io [CB (Z.to_nat n) junk] /\ post D sp tp L R lb lib fk (X d lib p g n) lo m st d mid lib fc B R.
Proof.
  intros top deep width skip file pre runtime hand dst.
  destruct (setup_stack resv D T L R m st d lb lib fk lo B p g n ra sp tp a0 fc junk deep width skip file pre runtime hand dst) as (entry & recover).
  split;[exact entry|]. intros mid cs size writes wm ready.
  apply recover with (cs:=cs);try assumption.
  pose proof ready as (_ & (_ & _ & _ & (space & _) & _) & _).
  eapply munch_weaken;[|exact writes]. intros a away;cbn [outside] in *;intuition lia.
Qed.

Theorem start_at {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n
    ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk dest Q :
  let top:=bv_unsigned sp in
  272<=D -> 0<n<=32768 -> gz_skip g=0 ->
  bv_unsigned a0=p -> Frame.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  (dest+n<=lo \/ top<=dest) -> rw_cells psegsAS m dest [CB (Z.to_nat n) junk] ->
  (forall r0 r1 r2 r3 r4 r5 j0 j8 j56 mid,
    Frame.pre resv D T L R mid st d lb lib fk ra sp tp fc lo B -> pin mid tp -> handle mid d lib p g ->
    F.grd_st_preA p mid R top lo (F.grd_spill2A j0 j8 j56 p++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
    rw_cells psegsAS mid dest [CB (Z.to_nat n) junk] -> post D sp tp L R lb lib fk (window d lib p g dest n) lo m st d mid lib fc B R ->
    evtF psegsAS R Q (F.grd_ms2A (AddrAS.f_gz_read+848) p s2 (wz dest) (wz (shadow_of p+14)) (wz n) (wz 0) s9
      ra gp tp t0 t1 t2 r0 r1 r2 r3 r4 r5 a6 a7 t3 t4 t5 t6 fr fc mid top)) ->
  evtF psegsAS R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz dest) (wz n) a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros top deep width skip file pre runtime hand away dst next.
  destruct (setup_stack_at resv D T L R m st d lb lib fk lo B p g n ra sp tp a0 fc junk dest deep width ltac:(lia)
    file pre runtime hand away dst) as (entered & recover). rewrite skip in entered.
  eapply GzipReadBufferedA.start;[exact entered|lia|].
  intros r0 r1 r2 r3 r4 r5 j0 j8 j56 mid writes wm ready.
  destruct (recover mid (F.grd_spill2A j0 j8 j56 p++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
    eq_refl ltac:(eapply munch_weaken;[|exact writes];intros a outside_all;
      pose proof ready as (_ & (_ & _ & _ & (space & _) & _) & _);
      cbn [outside] in *;intuition lia) wm ready) as (parent & pinned & hand' & dst' & first).
  exact (next r0 r1 r2 r3 r4 r5 j0 j8 j56 mid parent pinned hand' ready dst' first).
Qed.

Theorem start_skip {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n
    ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk Q :
  let top:=bv_unsigned sp in
  272<=D -> 0<n<=32768 -> gz_skip g=0 ->
  bv_unsigned a0=p -> Frame.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  rw_cells psegsAS m io [CB (Z.to_nat n) junk] ->
  (forall r0 r1 r2 r3 r4 r5 j0 j8 j56 mid,
    Frame.pre resv D T L R mid st d lb lib fk ra sp tp fc lo B -> pin mid tp -> handle mid d lib p g ->
    F.grd_st_preA p mid R top lo (F.grd_spill2A j0 j8 j56 p++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
    rw_cells psegsAS mid io [CB (Z.to_nat n) junk] -> post D sp tp L R lb lib fk (X d lib p g n) lo m st d mid lib fc B R ->
    evtF psegsAS R Q (F.grd_ms2A (AddrAS.f_gz_read+848) p s2 (wz io) (wz (shadow_of p+14)) (wz n) (wz 0) s9
      ra gp tp t0 t1 t2 r0 r1 r2 r3 r4 r5 a6 a7 t3 t4 t5 t6 fr fc mid top)) ->
  evtF psegsAS R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz io) (wz n) a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros top deep width skip file pre runtime hand dst next.
  eapply (start_at resv D T);first [eassumption|left;eapply io_below;[exact pre|lia]].
Qed.

Theorem start {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n
    ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk Q :
  let top:=bv_unsigned sp in
  272<=D -> 0<n<=32768 -> gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> gz_eof g=0 -> gz_skip g=0 ->
  bv_unsigned a0=p -> Frame.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  rw_cells psegsAS m io [CB (Z.to_nat n) junk] ->
  (forall r0 r1 r2 r3 r4 r5 j0 j8 j56 mid,
    Frame.pre resv D T L R mid st d lb lib fk ra sp tp fc lo B -> pin mid tp -> handle mid d lib p g ->
    F.grd_st_preA p mid R top lo (F.grd_spill2A j0 j8 j56 p++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
    rw_cells psegsAS mid io [CB (Z.to_nat n) junk] -> post D sp tp L R lb lib fk (X d lib p g n) lo m st d mid lib fc B R ->
    evtF psegsAS R Q (F.grd_ms2A (AddrAS.f_gz_read+848) p s2 (wz io) (wz (shadow_of p+14)) (wz n) (wz 0) s9
      ra gp tp t0 t1 t2 r0 r1 r2 r3 r4 r5 a6 a7 t3 t4 t5 t6 fr fc mid top)) ->
  evtF psegsAS R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz io) (wz n) a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros top depth width _ _ _ _ skip. apply (start_skip resv D T);assumption.
Qed.

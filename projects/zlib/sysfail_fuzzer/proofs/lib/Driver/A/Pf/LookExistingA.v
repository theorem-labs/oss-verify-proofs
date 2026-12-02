(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Frame Mem Cells Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzStateP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzRepsCA GzRepsCKeepA GzStateKeepA
  GzEntryKitA GzCallInstSA GzStateA GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzLookWalkPfA LookEntryA GzAvailLeafPfA GzAvailIdlePfA GzRdOpsNrLeafPfA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation rep := (GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
Local Notation tbl d lbl := (LibBlkMapA.bmapA (DState.d_blocks d) lbl).
Local Notation pin := (GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA).
Section Existing.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := (@AInstanceFSA.AI_SA rc).
Local Notation pre := (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi
  (GzCallInstSA.gzc_AHEAPA AI) GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA
  GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_errno_addrA
  GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv)).
Local Notation ticks := GzReadP.GZLOOK_TICKS_S.

Lemma framed D K L R m m' st d lb lib fk ra sp tp fc lo B p g cells :
  96<=D -> 0<=K<=D -> pre D ticks L R m st d lb lib fk ra sp tp fc lo B ->
  rep m (tbl d lib) p g -> GzStateBlkA.gz_in_heapA (tbl d lib) g (lb++lib) ->
  GzReadM.gz_rhinv g -> pin m tp ->
  munch [(bv_unsigned sp-K,bv_unsigned sp)] m m' ->
  GzLookWalkPfA.glk_st_postA m m' (bv_unsigned sp) lo cells ->
  pre D ticks L R m' st d lb lib fk ra sp tp fc lo B /\ pin m' tp /\
  rep m' (tbl d lib) p g /\ GzLookWalkPfA.glk_st_preA p m' R (bv_unsigned sp) lo cells.
Proof.
  intros depth window entry handle owned read locale writes (saved & inv & stack & mono).
  pose proof entry as [(heap & _ & _ & _ & _ & sys & _ & _ & page & _) (thread & _)].
  destruct (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  change (lo<=bv_unsigned sp-D) in room. unfold GzCallA.GZA_PAGE in page.
  pose proof (GzEntryKitA.gz_chg_of_munchA m m' lo (bv_unsigned sp) K ltac:(lia) ltac:(lia) writes mono) as edits.
  pose proof (GzCallInstSA.gzc_pre_frameA AI ArmStmtSA.atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv)
    D ticks L R m m' st d lb lib fk ra sp tp fc lo B entry room inv edits) as entry'.
  split;[exact entry'|]. split.
  { rewrite thread in locale |- *. eapply GzCallInstSA.gzc_locpin_frameA with (lo:=lo)(sp:=bv_unsigned sp);
      [split;apply Z.leb_le;reflexivity|exact locale|lia|exact edits]. }
  assert (handle':rep m' (tbl d lib) p g).
  { eapply GzStateA.gzrepA_stk_chg with (lo:=lo)(sp:=bv_unsigned sp).
    - apply GzStateKeepA.gz_defrep_frame_of_keepA,GzRepsCKeepA.gz_defrepCA_keepA.
    - apply GzStateKeepA.gz_infrep_frame_of_keepA,GzRepsCKeepA.gz_infrepCA_keepA.
    - exact handle.
    - exact owned.
    - intros k member. eapply (GzCallInstSA.gzc_aheap_below_lawA AI L R _ _ m (GzCallA.to_ablockS k) heap).
      unfold GzCallA.gz_blocksA. apply in_or_app;left;now apply in_map.
    - lia.
    - exact mono.
    - exact (proj2 edits). }
  split;[exact handle'|].
  destruct handle as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?
    & (self & mapped & base & cap) & _).
  pose proof (LibBlkMapA.bmapA_In _ _ _ _ mapped) as member.
  assert (hm:In (GzCallA.to_ablockS self) (GzCallA.gz_blocksA lb lib fk)).
  { apply in_or_app;left;apply in_map;apply in_or_app;now right. }
  pose proof (GzCallInstSA.gzc_aheap_below_lawA AI L R _ _ m (GzCallA.to_ablockS self) heap hm) as limits.
  change (0<=LibBlkMapA.ab3_addr self /\ 0<=LibBlkMapA.ab3_size self /\
    LibBlkMapA.ab3_addr self+LibBlkMapA.ab3_size self<=ATOP) in limits.
  assert (wordp:bv_unsigned (wz p)=p) by (apply unsigned_lit;pose proof (@ATOP_hi rc);lia).
  destruct (LookEntryA.inputs resv D L R m' st d lb lib fk ra sp tp fc lo B (wz p) p g
    depth wordp entry' handle' owned read) as [raw _].
  destruct raw as (_ & _ & _ & block & _ & _ & geo & footprint & away & _ & coverage).
  exact (conj block (conj (conj saved (conj stack (conj inv (conj geo footprint)))) (conj away coverage))).
Qed.

Theorem enter D L R m st d lb lib fk ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B p g :
  96<=D -> bv_unsigned a0=p -> gz_size g<>0 ->
  pre D ticks L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  rep m (tbl d lib) p g -> GzStateBlkA.gz_in_heapA (tbl d lib) g (lb++lib) -> GzReadM.gz_rhinv g ->
  evtF psegsAS R (fun ms=>exists v w m',
    ms=GzLookWalkPfA.glk_msA (AddrAS.f_gz_look+100) p (wz (p+40)) s3 s4 s5 (wz (shadow_of p+5)) s8 s9 s10 s11 ra gp tp t0 t1 t2 v w a2 a3 a4 a5 a6 a7
      t3 t4 t5 t6 F fc m' (bv_unsigned sp) /\
    munch [(bv_unsigned sp-96,bv_unsigned sp)] m m' /\ wmono psegsAS m m' /\
    pre D ticks L R m' st d lb lib fk ra sp tp fc lo B /\ pin m' tp /\
    rep m' (tbl d lib) p g /\ GzLookWalkPfA.glk_st_preA p m' R (bv_unsigned sp) lo
      (GzLookWalkPfA.glk_savedA  s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz AddrAS.f_gz_look) fc None m (seg_rom psegsAS)).
Proof.
  intros depth address allocated entry locale handle owned read.
  destruct (LookEntryA.inputs resv D L R m st d lb lib fk ra sp tp fc lo B a0 p g depth address entry handle owned read) as [raw _].
  eapply evtF_mono;[eapply GzLookWalkPfA.gz_look_entry_have_walkA;[exact raw|exact allocated]|].
  intros ms (v & w & m' & -> & writes & frame). do 3 eexists. split;[reflexivity|]. split;[exact writes|]. split;[exact (proj2 (proj2 (proj2 frame)))|].
  eapply framed with (K:=96);first [eassumption|lia].
Qed.
Lemma fields m table p g :
  rep m table p g -> GzReadM.gz_rhinv g ->
  rw_cells psegsAS m (p+64) [C4 (wz (gz_direct g))] /\
  rw_cells psegsAS m (p+68) [C4 (wz (gz_junk g))] /\
  rw_cells psegsAS m (p+144) [C4 (wz (gz_avail_in g))] /\
  gz_s32 (gz_direct g) /\ gz_s32 (gz_junk g) /\ 0<=gz_avail_in g<2^31.
Proof.
  intros (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 &
      self & data & _ & _ & _ & _ & range & _) read.
  pose proof (proj1 read) as mode.
  destruct (GzReadM.gz_rhinv_want g read) as [_ size].
  pose proof read as (_ & _ & _ & _ & _ & avail & _).
  destruct range as (_ & _ & _ & _ & _ & _ & direct & junk & _).
  split;[exact (GzqRepCellsP.rw_cells_slice psegsAS m p _ 11 1 data)|]. split.
  - pose proof (GzqRepCellsP.rw_cells_slice psegsAS m p _ 12 1 data) as field.
    change (rw_cells psegsAS m (p+68) [C4 (wz (GzStateP.pick (GzStateP.gz_rd g) (gz_junk g) jk))]) in field.
    unfold GzStateP.gz_rd,GzStateP.pick in field. rewrite mode,Z.eqb_refl in field. exact field.
  - split;[exact (GzqRepCellsP.rw_cells_slice psegsAS m p _ 27 1 data)|]. repeat split;try apply direct;try apply junk;lia.
Qed.



Definition dispatch g p gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 (s7:word) s8 s9 s10 s11 t3 t4 t5 t6 F fc m sp :=
  let sh:=wz (shadow_of p+8) in
  let call:=fun pc site v4 v7 v8 arg=>
    GzLookWalkPfA.glk_msA pc p (wz (p+64)) (wz (p+68)) v4 sh v7 v8 s9 s10 s11
      (wz (AddrAS.f_gz_look+site)) gp tp t0 t1 t2 (wz arg) (wz (-1)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m sp in
  if gz_junk g =? 0 then
    if gz_avail_in g =? 0 then call AddrAS.f_gz_avail 776 (wz (p+144)) sh (wz (shadow_of p+18)) p
    else call AddrAS.f_inflateReset 312 (wz (p+144)) sh (wz (shadow_of p+18)) (p+136)
  else if gz_direct g =? -1 then call AddrAS.f_inflateReset 312 s4 sh s8 (p+136)
  else call AddrAS.f_gz_avail 168 s4 sh s8 p.

Lemma choose m table p g R sp lo frame s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc :
  GzLookWalkPfA.glk_st_preA p m R sp lo frame -> rep m table p g -> GzReadM.gz_rhinv g ->
  evtF psegsAS R (fun ms=>ms=dispatch g p gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m sp)
    (GzLookWalkPfA.glk_msA (AddrAS.f_gz_look+100) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m sp).
Proof.
  intros (block & (_ & _ & _ & _ & fp) & _ & cover) represented read.
  pose proof (fields m table p g represented read) as (direct & junk & avail & ds & js & bounds).
  assert (raw:GzLookWalkPfA.glk_rd_preA p m R sp) by exact (conj block (conj fp cover)).
  unfold dispatch. destruct (Z.eqb_spec (gz_junk g) 0) as [empty|nonzero].
  - rewrite empty in junk. destruct (Z.eqb_spec (gz_avail_in g) 0) as [none|some].
    + rewrite none in avail. eapply GzLookWalkPfA.gz_look_main_avail2_walkA;eassumption.
    + eapply GzLookWalkPfA.gz_look_main_reset_pend_walkA;first [eassumption|lia].
  - destruct (Z.eqb_spec (gz_direct g) (-1)) as [reset|sniff].
    + rewrite reset in direct. eapply GzLookWalkPfA.gz_look_main_reset_junk_walkA;eassumption.
    + eapply GzLookWalkPfA.gz_look_main_avail_walkA;eassumption.
Qed.

Theorem start D L R m st d lb lib fk ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B p g :
  96<=D -> bv_unsigned a0=p -> gz_size g<>0 ->
  pre D ticks L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  rep m (tbl d lib) p g -> GzStateBlkA.gz_in_heapA (tbl d lib) g (lb++lib) -> GzReadM.gz_rhinv g ->
  evtF psegsAS R (fun ms=>exists m',
    ms=dispatch g p gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 (wz (shadow_of p+5)) s8 s9 s10 s11 t3 t4 t5 t6 F fc m' (bv_unsigned sp) /\
    munch [(bv_unsigned sp-96,bv_unsigned sp)] m m' /\ wmono psegsAS m m' /\
    pre D ticks L R m' st d lb lib fk ra sp tp fc lo B /\ pin m' tp /\
    rep m' (tbl d lib) p g /\ GzLookWalkPfA.glk_st_preA p m' R (bv_unsigned sp) lo
      (GzLookWalkPfA.glk_savedA  s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz AddrAS.f_gz_look) fc None m (seg_rom psegsAS)).
Proof.
  intros depth address allocated entry locale handle owned read.
  eapply evtF_cut.
  - eapply enter;eassumption.
  - intros at_main (v & w & m' & -> & change & mono & entry' & pin' & represented & raw).
    eapply evtF_mono;[eapply choose;[exact raw|exact represented|exact read]|].
    intros ms ->. exists m'. repeat first [exact change|exact mono|exact entry'|exact pin'|exact represented|exact raw|split|reflexivity].
Qed.

Lemma idle_pre D L R m st d lb lib fk ra sp tp fc lo B p g cells :
  96+176<=D ->
  pre D ticks L R m st d lb lib fk ra sp tp fc lo B ->
  rep m (tbl d lib) p g -> GzStateBlkA.gz_in_heapA (tbl d lib) g (lb++lib) -> GzReadM.gz_rhinv g ->
  GzLookWalkPfA.glk_st_preA p m R (bv_unsigned sp) lo cells ->
  GzAvailLeafPfA.gz_avail_idle_preA (wz p) (wz (bv_unsigned sp-96)) p (gz_err g) (gz_eof g) m R lo.
Proof.
  intros depth entry handle (unique & listed & distinct) read (_ & (_ & stack & inv & geo & _) & _).
  assert (owned:GzStateBlkA.gz_in_heapA (tbl d lib) g lib).
  { split;[exact unique|]. split;[|exact distinct]. intros b inside.
    destruct (listed b inside) as (k & hit & _). exists k;split;[exact hit|eapply LibBlkMapA.bmapA_In;exact hit]. }
  destruct (GzEntryKitA.gz_entryA _ _ _ _ _ _ _ _ _ _ _ _ _ _
    GzCallInstSA.gzc_sys_pre_lawA (GzCallInstSA.gzc_aheap_below_lawA AI)
    (GzCallInstSA.gzc_aheap_fp_lawA AI) GzCallInstSA.gzc_rt_shbase_lawA D ticks (96+176)
    L R m st d lb lib fk ra sp tp fc lo B p g ltac:(lia) entry handle owned)
    as (_ & _ & lower & atop & room & full & image & shadow & coverage & _ & bounds & _).
  destruct (GzAvailIdlePfA.gzrepA_avail_cellsA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
    m _ p g handle (proj1 read)) as (err & eof & block).
  destruct handle as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _
    & _ & _ & _ & _ & _ & ranges & _).
  unfold gz_ranges in ranges. assert (errwidth:gz_s32 (gz_err g)) by tauto.
  pose proof read as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ef & _).
  unfold GzRdOpsNrLeafPfA.nrl_geoA in geo. destruct geo as (_ & align & ceiling & high & img).
  assert (top:bv_unsigned (wz (bv_unsigned sp-96))=bv_unsigned sp-96)
    by (apply unsigned_lit;pose proof (@ATOP_lo rc);lia).
  unfold GzAvailLeafPfA.gz_avail_idle_preA. rewrite top. split.
  { apply unsigned_lit;pose proof (@ATOP_hi rc);lia. }
  split;[exact errwidth|]. split;[lia|]. split;[exact err|]. split;[exact eof|]. split;[exact block|].
  split;[exact inv|]. split;[exact stack|]. split.
  { unfold GzRdOpsNrLeafPfA.nrl_geoA. pose proof (@ATOP_lo rc). unfold HIGHMEM_LO.
    repeat split;first [lia|rewrite Zminus_mod,align;reflexivity]. }
  split;[split;[exact image|eapply rng_sub;[exact full|lia|lia]]|].
  split;[left;lia|exact (conj shadow coverage)].
Qed.

 
Lemma availability g m R p sp lo ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc :
  GzReadM.gz_serious g=true \/ gz_eof g<>0 ->
  GzAvailLeafPfA.gz_avail_idle_preA (wz p) sp p (gz_err g) (gz_eof g) m R lo ->
  evtF psegsAS R (GzAvailLeafPfA.gz_avail_idle_postA (if GzReadM.gz_serious g then -1 else 0)
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a2 a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 m lo)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz AddrAS.f_gz_avail) fc None m (seg_rom psegsAS)).
Proof.
  intros stopped ready. unfold GzReadM.gz_serious in *.
  change ZIface.Z_OK with 0 in *. change ZIface.Z_BUF_ERROR with (-5) in *.
  destruct (Z.eqb_spec (gz_err g) 0) as [ok|other].
  - rewrite ok in ready. eapply GzAvailLeafPfA.gz_avail_eof0_walkA;[exact ready|simpl in stopped;intuition discriminate].
  - destruct (Z.eqb_spec (gz_err g) (-5)) as [retry|bad].
    + rewrite retry in ready. eapply GzAvailLeafPfA.gz_avail_eof5_walkA;[exact ready|simpl in stopped;intuition discriminate].
    + eapply GzAvailLeafPfA.gz_avail_err_walkA with (p:=p)(err:=gz_err g)(eof:=gz_eof g);assumption.
Qed.

Lemma after_child sp lo m0 m1 m2 cells :
  munch [(sp-96,sp)] m0 m1 -> wmono psegsAS m0 m1 ->
  rw_cells psegsAS m1 (sp + -96) cells ->
  (forall x,~(sp-96-176<=bv_unsigned x<sp-96) -> m2 x=m1 x) ->
  mem_inv psegsAS m2 -> stk psegsAS m2 lo (sp-96) -> wmono psegsAS m1 m2 ->
  munch [(sp-(96+176),sp)] m0 m2 /\ GzLookWalkPfA.glk_st_postA m0 m2 sp lo cells.
Proof.
  intros outer w1 saved inner valid stack w2. split.
  - intros x away. cbn [outside] in away. rewrite inner by lia. apply outer. cbn [outside];intuition lia.
  - split.
    + eapply (rw_cells_transport psegsAS [(sp-96-176,sp-96)]);[exact saved| |exact w2|].
      * intros x away;apply inner;cbn [outside] in away;lia.
      * cbn [disjoint_from];intuition lia.
    + exact (conj valid (conj stack (wmono_trans _ _ _ _ w1 w2))).
Qed.

Local Ltac return_to_caller mid writes writable valid :=
  intros ? ->; eapply evtF_mono;
    [eapply GzLookWalkPfA.gz_look_exit_walkA;exact mid
    |intros ? (-> & restored);rewrite Z_to_bv_bv_unsigned;do 3 eexists;
      split;[reflexivity|exact (conj writes (conj writable (conj valid restored)))]].

 
Lemma stopped D L R m0 m st d lb lib fk ra sp gp tp t0 t1 t2 s2 s3 s4 s5 s7 s8 s9 s10 s11
    a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc lo B p g off  c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 (c11:word) :
  96+176<=D -> off=168 \/ off=776 ->
  (off=776 -> s4=wz (p+144) /\ s8=wz (shadow_of p+18)) ->
  (GzReadM.gz_serious g=true \/ (gz_eof g<>0 /\ gz_avail_in g=0)) ->
  pre D ticks L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> rep m (tbl d lib) p g ->
  GzStateBlkA.gz_in_heapA (tbl d lib) g (lb++lib) -> GzReadM.gz_rhinv g ->
  munch [(bv_unsigned sp-96,bv_unsigned sp)] m0 m -> wmono psegsAS m0 m ->
  GzLookWalkPfA.glk_st_preA p m R (bv_unsigned sp) lo (GzLookWalkPfA.glk_savedA  c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 ra) ->
  s11=c11 ->
  evtF psegsAS R (fun ms=>exists x1 x2 mf,
    ms=MS (mkR ra sp gp tp t0 t1 t2 c0 c1 (wz (if GzReadM.gz_serious g then -1 else 0)) x1 x2 a3 a4 a5 a6 a7
      c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6) F (ret_pc ra) fc None mf (seg_rom psegsAS) /\
    munch [(bv_unsigned sp-(96+176),bv_unsigned sp)] m0 mf /\ wmono psegsAS m0 mf /\
    mem_inv psegsAS mf /\ stk psegsAS mf lo (bv_unsigned sp))
    (GzLookWalkPfA.glk_msA AddrAS.f_gz_avail p s2 s3 s4 s5 s7 s8 s9 s10 s11 (wz (AddrAS.f_gz_look+off)) gp tp
      t0 t1 t2 (wz p) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m (bv_unsigned sp)).
Proof.
  intros depth site pending done entry pin0 represented owned read changed mono raw <-.
  pose proof (idle_pre D L R m st d lb lib fk ra sp tp fc lo B p g _ depth entry represented owned read raw) as ready.
  set (q:=bv_unsigned sp-96).
  pose proof raw as (_ & (saved & _ & _ & geo & fp) & _).
  pose proof geo as (_ & _ & ceiling & high & _).
  assert (qword:bv_unsigned (wz q)=q) by (apply unsigned_lit;unfold q,HIGHMEM_LO in *;lia).
  assert (returnpc:ret_pc (wz (AddrAS.f_gz_look+off))=wz (AddrAS.f_gz_look+off))
    by (destruct site as [->| ->];apply bv_eq;reflexivity).
  pose proof (availability g m R p (wz q) lo (wz (AddrAS.f_gz_look+off)) gp tp t0 t1 t2 (wz p) (wz (p+136)) a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ltac:(tauto) ready) as get.
  eapply evtF_cut;[exact get|].
  intros state (b1 & mf & -> & inner & valid & stack & wm).
  rewrite qword in inner,stack. rewrite returnpc.
  destruct (after_child (bv_unsigned sp) lo m0 m mf _ changed mono saved inner valid stack wm)
    as (total & saved' & _ & _ & writable).
  pose proof (conj saved' (conj stack (conj valid (conj geo fp)))) as mid.
  destruct (GzReadM.gz_serious g) eqn:serious.
  - eapply evtF_cut.
    + eapply (GzLookWalkPfA.gz_look_avail_ret_fail_walkA off s2 s3 s4 s5 s7 s8 s9 s10 s11
        (wz (AddrAS.f_gz_look+off)) gp tp t0 t1 t2 (wz (-1)) b1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc mf p R (bv_unsigned sp) site fp).
    + return_to_caller mid total writable valid.
  - assert (empty:gz_avail_in g=0) by (destruct done as [dis|[_ none]];congruence).
    assert (child:munch [(bv_unsigned sp-(96+176),bv_unsigned sp)] m mf).
    { intros x away;apply inner;unfold q;cbn [outside] in away;lia. }
    destruct (framed D (96+176) L R m mf st d lb lib fk ra sp tp fc lo B p g _ ltac:(lia) ltac:(lia)
      entry represented owned read pin0 child (conj saved' (conj valid (conj stack wm))))
      as (_ & _ & object & block & _ & _ & coverage).
    destruct (fields mf _ p g object read) as (_ & _ & count & _). rewrite empty in count.
    assert (can_read:GzLookWalkPfA.glk_rd_preA p mf R (bv_unsigned sp)) by exact (conj block (conj fp coverage)).
    destruct site as [->| ->].
    + eapply evtF_cut;[eapply GzLookWalkPfA.gz_look_avail_ret_none_walkA;first [exact can_read|exact count|exact (wz 0)]|].
      return_to_caller mid total writable valid.
    + destruct (pending eq_refl) as [-> ->].
      eapply evtF_cut;[eapply GzLookWalkPfA.gz_look_avail2_ret_none_walkA;first [exact can_read|exact count|exact (wz 0)]|].
      return_to_caller mid total writable valid.
Qed.
End Existing.

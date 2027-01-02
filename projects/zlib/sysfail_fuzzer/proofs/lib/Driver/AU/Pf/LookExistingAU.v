(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Frame Mem Cells Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzStateP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzRepsCAU GzRepsCKeepAU GzLeafKeepAU
  GzEntryKitAU GzCallInstSAU GzLeafStateAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzLookWalkPfAU LookEntryAU GzAvailLeafPfAU GzAvailIdlePfAU GzRdOpsNrLeafPfAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation rep := (GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation tbl d lbl := (LibBlkMapA.bmapA (DState.d_blocks d) lbl).
Local Notation pin := (GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
Section Existing.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Local Notation pre := (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi
  (GzCallInstSAU.gzc_AHEAPA AI) GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA
  GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_errno_addrA
  GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv)).
Local Notation ticks := GzReadP.GZLOOK_TICKS_S.

Lemma framed D K L R m m' st d lb lib fk ra sp tp fc lo B p g cells :
  112<=D -> 0<=K<=D -> pre D ticks L R m st d lb lib fk ra sp tp fc lo B ->
  rep m (tbl d lib) p g -> GzStateBlkA.gz_in_heapA (tbl d lib) g (lb++lib) ->
  GzReadM.gz_rhinv g -> pin m tp ->
  munch [(bv_unsigned sp-K,bv_unsigned sp)] m m' ->
  GzLookWalkPfAU.glk_st_postAU m m' (bv_unsigned sp) lo cells ->
  pre D ticks L R m' st d lb lib fk ra sp tp fc lo B /\ pin m' tp /\
  rep m' (tbl d lib) p g /\ GzLookWalkPfAU.glk_st_preAU p m' R (bv_unsigned sp) lo cells.
Proof.
  intros depth window entry handle owned read locale writes (saved & inv & stack & mono).
  pose proof entry as [(heap & _ & _ & _ & _ & sys & _ & _ & page & _) (thread & _)].
  destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  change (lo<=bv_unsigned sp-D) in room. unfold GzCallAU.GZA_PAGE in page.
  pose proof (GzEntryKitAU.gz_chg_of_munchA m m' lo (bv_unsigned sp) K ltac:(lia) ltac:(lia) writes mono) as edits.
  pose proof (GzCallInstSAU.gzc_pre_frameA AI ArmStmtSAU.atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv)
    D ticks L R m m' st d lb lib fk ra sp tp fc lo B entry room inv edits) as entry'.
  split;[exact entry'|]. split.
  { rewrite thread in locale |- *. eapply GzCallInstSAU.gzc_locpin_frameA with (lo:=lo)(sp:=bv_unsigned sp);
      [split;apply Z.leb_le;reflexivity|exact locale|lia|exact edits]. }
  assert (handle':rep m' (tbl d lib) p g).
  { eapply GzLeafStateAU.gzrepA_stk_chg with (lo:=lo)(sp:=bv_unsigned sp).
    - apply GzLeafKeepAU.gz_defrep_frame_of_keepA,GzRepsCKeepAU.gz_defrepCA_keepA.
    - apply GzLeafKeepAU.gz_infrep_frame_of_keepA,GzRepsCKeepAU.gz_infrepCA_keepA.
    - exact handle.
    - exact owned.
    - intros k member. eapply (GzCallInstSAU.gzc_aheap_below_lawA AI L R _ _ m (GzCallAU.to_ablockS k) heap).
      unfold GzCallAU.gz_blocksA. apply in_or_app;left;now apply in_map.
    - lia.
    - exact mono.
    - exact (proj2 edits). }
  split;[exact handle'|].
  destruct handle as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?
    & (self & mapped & base & cap) & _).
  pose proof (LibBlkMapA.bmapA_In _ _ _ _ mapped) as member.
  assert (hm:In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lib fk)).
  { apply in_or_app;left;apply in_map;apply in_or_app;now right. }
  pose proof (GzCallInstSAU.gzc_aheap_below_lawA AI L R _ _ m (GzCallAU.to_ablockS self) heap hm) as limits.
  change (0<=LibBlkMapA.ab3_addr self /\ 0<=LibBlkMapA.ab3_size self /\
    LibBlkMapA.ab3_addr self+LibBlkMapA.ab3_size self<=ATOP) in limits.
  assert (wordp:bv_unsigned (wz p)=p) by (apply unsigned_lit;pose proof (@ATOP_hi rc);lia).
  destruct (LookEntryAU.inputs resv D L R m' st d lb lib fk ra sp tp fc lo B (wz p) p g
    depth wordp entry' handle' owned read) as [raw _].
  destruct raw as (_ & _ & _ & block & _ & _ & geo & footprint & away & _ & coverage).
  exact (conj block (conj (conj saved (conj stack (conj inv (conj geo footprint)))) (conj away coverage))).
Qed.

Theorem enter D L R m st d lb lib fk ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B p g :
  112<=D -> bv_unsigned a0=p -> gz_size g<>0 ->
  pre D ticks L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  rep m (tbl d lib) p g -> GzStateBlkA.gz_in_heapA (tbl d lib) g (lb++lib) -> GzReadM.gz_rhinv g ->
  evtF psegsAUS R (fun ms=>exists v j m',
    ms=GzLookWalkPfAU.glk_msAU (AddrAUS.f_gz_look+112) p (wz (p+40)) s3 s4 s5 (wz 0) (wz (shadow_of p+5)) s9 s10 s11 ra gp tp t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7
      t3 t4 t5 t6 F fc m' (bv_unsigned sp) /\
    munch [(bv_unsigned sp-112,bv_unsigned sp)] m m' /\ wmono psegsAUS m m' /\
    pre D ticks L R m' st d lb lib fk ra sp tp fc lo B /\ pin m' tp /\
    rep m' (tbl d lib) p g /\ GzLookWalkPfAU.glk_st_preAU p m' R (bv_unsigned sp) lo
      (GzLookWalkPfAU.glk_savedAU j s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz AddrAUS.f_gz_look) fc None m (seg_rom psegsAUS)).
Proof.
  intros depth address allocated entry locale handle owned read.
  destruct (LookEntryAU.inputs resv D L R m st d lb lib fk ra sp tp fc lo B a0 p g depth address entry handle owned read) as [raw _].
  eapply evtF_mono;[eapply GzLookWalkPfAU.gz_look_entry_have_walkAU;[exact raw|exact allocated]|].
  intros ms (v & j & m' & -> & writes & frame). do 3 eexists. split;[reflexivity|]. split;[exact writes|]. split;[exact (proj2 (proj2 (proj2 frame)))|].
  eapply framed with (K:=112);first [eassumption|lia].
Qed.
Lemma fields m table p g :
  rep m table p g -> GzReadM.gz_rhinv g ->
  rw_cells psegsAUS m (p+64) [C4 (wz (gz_direct g))] /\
  rw_cells psegsAUS m (p+68) [C4 (wz (gz_junk g))] /\
  rw_cells psegsAUS m (p+144) [C4 (wz (gz_avail_in g))] /\
  gz_s32 (gz_direct g) /\ gz_s32 (gz_junk g) /\ 0<=gz_avail_in g<2^31.
Proof.
  intros (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 &
      self & data & _ & _ & _ & _ & range & _) read.
  pose proof (proj1 read) as mode.
  destruct (GzReadM.gz_rhinv_want g read) as [_ size].
  pose proof read as (_ & _ & _ & _ & _ & avail & _).
  destruct range as (_ & _ & _ & _ & _ & _ & direct & junk & _).
  split;[exact (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 11 1 data)|]. split.
  - pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 12 1 data) as field.
    change (rw_cells psegsAUS m (p+68) [C4 (wz (GzStateP.pick (GzStateP.gz_rd g) (gz_junk g) jk))]) in field.
    unfold GzStateP.gz_rd,GzStateP.pick in field. rewrite mode,Z.eqb_refl in field. exact field.
  - split;[exact (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 27 1 data)|]. repeat split;try apply direct;try apply junk;lia.
Qed.



Definition dispatch g p gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 (s7:word) s8 s9 s10 s11 t3 t4 t5 t6 F fc m sp :=
  let sh:=wz (shadow_of p+8) in
  let call:=fun pc site v4 v7 v8 arg=>
    GzLookWalkPfAU.glk_msAU pc p (wz (p+64)) (wz (p+68)) v4 sh v7 v8 s9 s10 s11
      (wz (AddrAUS.f_gz_look+site)) gp tp t0 t1 t2 (wz arg) (wz (-1)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m sp in
  if gz_junk g =? 0 then
    if gz_avail_in g =? 0 then call AddrAUS.f_gz_avail 848 (wz (p+144)) sh (wz (shadow_of p+18)) p
    else call AddrAUS.f_inflateReset 324 (wz (p+144)) sh (wz (shadow_of p+18)) (p+136)
  else if gz_direct g =? -1 then call AddrAUS.f_inflateReset 324 s4 sh s8 (p+136)
  else call AddrAUS.f_gz_avail 180 s4 s7 sh p.

Lemma choose m table p g R sp lo frame s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc :
  GzLookWalkPfAU.glk_st_preAU p m R sp lo frame -> rep m table p g -> GzReadM.gz_rhinv g ->
  evtF psegsAUS R (fun ms=>ms=dispatch g p gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m sp)
    (GzLookWalkPfAU.glk_msAU (AddrAUS.f_gz_look+112) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m sp).
Proof.
  intros (block & (_ & _ & _ & _ & fp) & _ & cover) represented read.
  pose proof (fields m table p g represented read) as (direct & junk & avail & ds & js & bounds).
  assert (raw:GzLookWalkPfAU.glk_rd_preAU p m R sp) by exact (conj block (conj fp cover)).
  unfold dispatch. destruct (Z.eqb_spec (gz_junk g) 0) as [empty|nonzero].
  - rewrite empty in junk. destruct (Z.eqb_spec (gz_avail_in g) 0) as [none|some].
    + rewrite none in avail. eapply GzLookWalkPfAU.gz_look_main_avail2_walkAU;eassumption.
    + eapply GzLookWalkPfAU.gz_look_main_reset_pend_walkAU;first [eassumption|lia].
  - destruct (Z.eqb_spec (gz_direct g) (-1)) as [reset|sniff].
    + rewrite reset in direct. eapply GzLookWalkPfAU.gz_look_main_reset_junk_walkAU;eassumption.
    + eapply GzLookWalkPfAU.gz_look_main_avail_walkAU;eassumption.
Qed.

Theorem start D L R m st d lb lib fk ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B p g :
  112<=D -> bv_unsigned a0=p -> gz_size g<>0 ->
  pre D ticks L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  rep m (tbl d lib) p g -> GzStateBlkA.gz_in_heapA (tbl d lib) g (lb++lib) -> GzReadM.gz_rhinv g ->
  evtF psegsAUS R (fun ms=>exists j m',
    ms=dispatch g p gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 (wz 0) (wz (shadow_of p+5)) s9 s10 s11 t3 t4 t5 t6 F fc m' (bv_unsigned sp) /\
    munch [(bv_unsigned sp-112,bv_unsigned sp)] m m' /\ wmono psegsAUS m m' /\
    pre D ticks L R m' st d lb lib fk ra sp tp fc lo B /\ pin m' tp /\
    rep m' (tbl d lib) p g /\ GzLookWalkPfAU.glk_st_preAU p m' R (bv_unsigned sp) lo
      (GzLookWalkPfAU.glk_savedAU j s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz AddrAUS.f_gz_look) fc None m (seg_rom psegsAUS)).
Proof.
  intros depth address allocated entry locale handle owned read.
  eapply evtF_cut.
  - eapply enter;eassumption.
  - intros at_main (v & j & m' & -> & change & mono & entry' & pin' & represented & raw).
    eapply evtF_mono;[eapply choose;[exact raw|exact represented|exact read]|].
    intros ms ->. exists j,m'. repeat first [exact change|exact mono|exact entry'|exact pin'|exact represented|exact raw|split|reflexivity].
Qed.

Lemma idle_pre D L R m st d lb lib fk ra sp tp fc lo B p g cells :
  112+80<=D ->
  pre D ticks L R m st d lb lib fk ra sp tp fc lo B ->
  rep m (tbl d lib) p g -> GzStateBlkA.gz_in_heapA (tbl d lib) g (lb++lib) -> GzReadM.gz_rhinv g ->
  GzLookWalkPfAU.glk_st_preAU p m R (bv_unsigned sp) lo cells ->
  GzAvailLeafPfAU.gz_avail_idle_preA (wz p) (wz (bv_unsigned sp-112)) p (gz_err g) (gz_eof g) m R lo.
Proof.
  intros depth entry handle (unique & listed & distinct) read (_ & (_ & stack & inv & geo & _) & _).
  assert (owned:GzStateBlkA.gz_in_heapA (tbl d lib) g lib).
  { split;[exact unique|]. split;[|exact distinct]. intros b inside.
    destruct (listed b inside) as (k & hit & _). exists k;split;[exact hit|eapply LibBlkMapA.bmapA_In;exact hit]. }
  destruct (GzEntryKitAU.gz_entryA _ _ _ _ _ _ _ _ _ _ _ _ _ _
    GzCallInstSAU.gzc_sys_pre_lawA (GzCallInstSAU.gzc_aheap_below_lawA AI)
    (GzCallInstSAU.gzc_aheap_fp_lawA AI) GzCallInstSAU.gzc_rt_shbase_lawA D ticks (112+80)
    L R m st d lb lib fk ra sp tp fc lo B p g ltac:(lia) entry handle owned)
    as (_ & _ & lower & atop & room & full & image & shadow & coverage & _ & bounds & _).
  destruct (GzAvailIdlePfAU.gzrepA_avail_cellsA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA
    m _ p g handle (proj1 read)) as (err & eof & block).
  destruct handle as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _
    & _ & _ & _ & _ & _ & ranges & _).
  unfold gz_ranges in ranges. assert (errwidth:gz_s32 (gz_err g)) by tauto.
  pose proof read as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ef & _).
  unfold GzRdOpsNrLeafPfAU.nrl_geoA in geo. destruct geo as (_ & align & ceiling & high & img).
  assert (top:bv_unsigned (wz (bv_unsigned sp-112))=bv_unsigned sp-112)
    by (apply unsigned_lit;pose proof (@ATOP_lo rc);lia).
  unfold GzAvailLeafPfAU.gz_avail_idle_preA. rewrite top. split.
  { apply unsigned_lit;pose proof (@ATOP_hi rc);lia. }
  split;[exact errwidth|]. split;[lia|]. split;[exact err|]. split;[exact eof|]. split;[exact block|].
  split;[exact inv|]. split;[exact stack|]. split.
  { unfold GzRdOpsNrLeafPfAU.nrl_geoA. pose proof (@ATOP_lo rc). unfold HIGHMEM_LO.
    repeat split;first [lia|rewrite Zminus_mod,align;reflexivity]. }
  split;[split;[exact image|eapply rng_sub;[exact full|lia|lia]]|].
  split;[left;lia|exact (conj shadow coverage)].
Qed.

 
Lemma availability g m R p sp lo ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc :
  GzReadM.gz_serious g=true \/ gz_eof g<>0 ->
  GzAvailLeafPfAU.gz_avail_idle_preA (wz p) sp p (gz_err g) (gz_eof g) m R lo ->
  evtF psegsAUS R (GzAvailLeafPfAU.gz_avail_idle_postA (if GzReadM.gz_serious g then -1 else 0)
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc  a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 m lo)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz AddrAUS.f_gz_avail) fc None m (seg_rom psegsAUS)).
Proof.
  intros stopped ready. unfold GzReadM.gz_serious in *.
  change ZIface.Z_OK with 0 in *. change ZIface.Z_BUF_ERROR with (-5) in *.
  destruct (Z.eqb_spec (gz_err g) 0) as [ok|other].
  - rewrite ok in ready. eapply GzAvailLeafPfAU.gz_avail_eof0_walkAU;[exact ready|simpl in stopped;intuition discriminate].
  - destruct (Z.eqb_spec (gz_err g) (-5)) as [retry|bad].
    + rewrite retry in ready. eapply GzAvailLeafPfAU.gz_avail_eof5_walkAU;[exact ready|simpl in stopped;intuition discriminate].
    + eapply GzAvailLeafPfAU.gz_avail_err_walkAU with (p:=p)(err:=gz_err g)(eof:=gz_eof g);assumption.
Qed.

Lemma after_child sp lo m0 m1 m2 cells :
  munch [(sp-112,sp)] m0 m1 -> wmono psegsAUS m0 m1 ->
  rw_cells psegsAUS m1 (sp + -112) cells ->
  (forall x,~(sp-112-80<=bv_unsigned x<sp-112) -> m2 x=m1 x) ->
  mem_inv psegsAUS m2 -> stk psegsAUS m2 lo (sp-112) -> wmono psegsAUS m1 m2 ->
  munch [(sp-(112+80),sp)] m0 m2 /\ GzLookWalkPfAU.glk_st_postAU m0 m2 sp lo cells.
Proof.
  intros outer w1 saved inner valid stack w2. split.
  - intros x away. cbn [outside] in away. rewrite inner by lia. apply outer. cbn [outside];intuition lia.
  - split.
    + eapply (rw_cells_transport psegsAUS [(sp-112-80,sp-112)]);[exact saved| |exact w2|].
      * intros x away;apply inner;cbn [outside] in away;lia.
      * cbn [disjoint_from];intuition lia.
    + exact (conj valid (conj stack (wmono_trans _ _ _ _ w1 w2))).
Qed.

Local Ltac return_to_caller mid writes writable valid :=
  intros ? ->; eapply evtF_mono;
    [eapply GzLookWalkPfAU.gz_look_exit_walkAU;exact mid
    |intros ? (-> & restored);rewrite Z_to_bv_bv_unsigned;do 3 eexists;
      split;[reflexivity|exact (conj writes (conj writable (conj valid restored)))]].

 
Lemma stopped D L R m0 m st d lb lib fk ra sp gp tp t0 t1 t2 s2 s3 s4 s5 s7 s8 s9 s10 s11
    a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc lo B p g off (j:list byte) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 (c11:word) :
  112+80<=D -> off=180 \/ off=848 ->
  (off=848 -> s4=wz (p+144) /\ s8=wz (shadow_of p+18)) ->
  (GzReadM.gz_serious g=true \/ (gz_eof g<>0 /\ gz_avail_in g=0)) ->
  pre D ticks L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> rep m (tbl d lib) p g ->
  GzStateBlkA.gz_in_heapA (tbl d lib) g (lb++lib) -> GzReadM.gz_rhinv g ->
  munch [(bv_unsigned sp-112,bv_unsigned sp)] m0 m -> wmono psegsAUS m0 m ->
  GzLookWalkPfAU.glk_st_preAU p m R (bv_unsigned sp) lo (GzLookWalkPfAU.glk_savedAU j c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 ra) ->
  
  evtF psegsAUS R (fun ms=>exists x1 x2 mf,
    ms=MS (mkR ra sp gp tp t0 t1 t2 c0 c1 (wz (if GzReadM.gz_serious g then -1 else 0)) x1 x2 a3 a4 a5 a6 a7
      c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6) F (ret_pc ra) fc None mf (seg_rom psegsAUS) /\
    munch [(bv_unsigned sp-(112+80),bv_unsigned sp)] m0 mf /\ wmono psegsAUS m0 mf /\
    mem_inv psegsAUS mf /\ stk psegsAUS mf lo (bv_unsigned sp))
    (GzLookWalkPfAU.glk_msAU AddrAUS.f_gz_avail p s2 s3 s4 s5 s7 s8 s9 s10 s11 (wz (AddrAUS.f_gz_look+off)) gp tp
      t0 t1 t2 (wz p) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m (bv_unsigned sp)).
Proof.
  intros depth site pending done entry pin0 represented owned read changed mono raw .
  pose proof (idle_pre D L R m st d lb lib fk ra sp tp fc lo B p g _ depth entry represented owned read raw) as ready.
  set (q:=bv_unsigned sp-112).
  pose proof raw as (_ & (saved & _ & _ & geo & fp) & _).
  pose proof geo as (_ & _ & ceiling & high & _).
  assert (qword:bv_unsigned (wz q)=q) by (apply unsigned_lit;unfold q,HIGHMEM_LO in *;lia).
  assert (returnpc:ret_pc (wz (AddrAUS.f_gz_look+off))=wz (AddrAUS.f_gz_look+off))
    by (destruct site as [->| ->];apply bv_eq;reflexivity).
  pose proof (availability g m R p (wz q) lo (wz (AddrAUS.f_gz_look+off)) gp tp t0 t1 t2 (wz p) (wz (p+136)) a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ltac:(tauto) ready) as get.
  eapply evtF_cut;[exact get|].
  intros state (b1 & b2 & mf & -> & inner & valid & stack & wm).
  rewrite qword in inner,stack. rewrite returnpc.
  destruct (after_child (bv_unsigned sp) lo m0 m mf _ changed mono saved inner valid stack wm)
    as (total & saved' & _ & _ & writable).
  pose proof (conj saved' (conj stack (conj valid (conj geo fp)))) as mid.
  destruct (GzReadM.gz_serious g) eqn:serious.
  - eapply evtF_cut.
    + eapply (GzLookWalkPfAU.gz_look_avail_ret_fail_walkAU off s2 s3 s4 s5 s7 s8 s9 s10 s11
        (wz (AddrAUS.f_gz_look+off)) gp tp t0 t1 t2 (wz (-1)) b1 b2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc mf p R (bv_unsigned sp) site fp).
    + return_to_caller mid total writable valid.
  - assert (empty:gz_avail_in g=0) by (destruct done as [dis|[_ none]];congruence).
    assert (child:munch [(bv_unsigned sp-(112+80),bv_unsigned sp)] m mf).
    { intros x away;apply inner;unfold q;cbn [outside] in away;lia. }
    destruct (framed D (112+80) L R m mf st d lb lib fk ra sp tp fc lo B p g _ ltac:(lia) ltac:(lia)
      entry represented owned read pin0 child (conj saved' (conj valid (conj stack wm))))
      as (_ & _ & object & block & _ & _ & coverage).
    destruct (fields mf _ p g object read) as (_ & _ & count & _). rewrite empty in count.
    assert (can_read:GzLookWalkPfAU.glk_rd_preAU p mf R (bv_unsigned sp)) by exact (conj block (conj fp coverage)).
    destruct site as [->| ->].
    + eapply evtF_cut;[eapply GzLookWalkPfAU.gz_look_avail_ret_none_walkAU;first [exact can_read|exact count|exact (wz 0)]|].
      return_to_caller mid total writable valid.
    + destruct (pending eq_refl) as [-> ->].
      eapply evtF_cut;[eapply GzLookWalkPfAU.gz_look_avail2_ret_none_walkAU;first [exact can_read|exact count|exact (wz 0)]|].
      return_to_caller mid total writable valid.
Qed.
End Existing.

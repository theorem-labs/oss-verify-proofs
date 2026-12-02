(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzOpenSA GzCallInstSA GzCallA GzMallocCalleeSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzLookWalkPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipOpenStringA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookBufferFields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require LookFieldMemoryA.
Import ListNotations.
Open Scope Z_scope.
Module C := GzCallInstSA.
Module Walk := GzLookWalkPfA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Buffers.
  Context {rc : runConstT} (resv : list (Z * Z)).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation pre := (@GzOpenSA.cpreA rc (H.AHEAP AI)
    C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L => H.aresv_ok L resv)).
  #[local] Abbreviation post := (@GzOpenSA.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
  #[local] Abbreviation pin := (GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA).

  #[local] Abbreviation rep := (GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
  #[local] Abbreviation site := (AddrAS.f_gz_look+456).

  Lemma pointer n d lbl result a d1 lbl1 m :
    1<=n -> GzMallocCalleeSA.malloc_resA n d lbl result a d1 lbl1 m ->
    (0<=a<2^64) /\ match result with Some _ => 0<a | None => a=0 end.
  Proof.
    intros pos. destruct result as [[b f]|].
    - intros (_ & _ & positive & _ & fresh & data & _ & _ & _ & _ & bytes & _).
      destruct (rw_cells_bound psegsAS _ _ _ bytes) as [_ endb].
      change (a+Z.of_nat (Z.to_nat n+0)<=2^64) in endb.
      rewrite Nat.add_0_r,Z2Nat.id in endb by lia. lia.
    - intros (-> & _);split;[split;lia|reflexivity].
  Qed.

  Lemma advance D L R R1 R2 m m1 mx m2 st st1 st2 d d1 d2 lb lbl lbl1 lbl2 fk ra sp tp fc lo B p g frame ri i ro o :
    96+AB.AMALLOC_STACK<=D -> Z.of_nat (cells_size frame)=96 -> 8<=gz_want g<=65536 ->
    pre D GzReadP.GZLOOK_TICKS_S L R m st d lb lbl fk ra sp tp fc lo B ->
    rep m (LibBlkMapA.bmapA (DState.d_blocks d) lbl) p g ->
    post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m1 lbl1 fc B R1 ->
    pre D 3 L R1 m1 st1 d1 lb lbl1 fk (wz site) sp tp fc lo B -> pin m1 tp ->
    Walk.glk_st_preA p m1 R1 (bv_unsigned sp) lo frame ->
    GzMallocCalleeSA.malloc_resA (gz_want g) d lbl ri i d1 lbl1 m1 ->
    rw_cells psegsAS mx (p+48) [C8 (wz i)] -> munch [(p+48,p+56)] m1 mx ->
    Walk.glk_st_postA m1 mx (bv_unsigned sp) lo frame ->
    post AB.AMALLOC_STACK (wz (bv_unsigned sp-96)) tp L R1 lb lbl1 fk (fun _=>False) lo mx st2 d2 m2 lbl2 fc B R2 ->
    GzMallocCalleeSA.malloc_resA (2*gz_want g) d1 lbl1 ro o d2 lbl2 m2 ->
    post D sp tp L R lb lbl fk (fun a=>p<=a<p+248) lo m st2 d2 m2 lbl2 fc B R2
    /\ pre D 2 L R2 m2 st2 d2 lb lbl2 fk (wz site) sp tp fc lo B /\ pin m2 tp
    /\ Walk.glk_st_preA p m2 R2 (bv_unsigned sp) lo frame
    /\ rw_cells psegsAS m2 (p+48) [C8 (wz i)] /\ GzipLookBufferFields.fields psegsAS m2 p g
    /\ (0<=i<2^64) /\ (0<=o<2^64)
    /\ (match ri with Some _=>0<i | None=>i=0 end)
    /\ (match ro with Some _=>0<o | None=>o=0 end).
  Proof.
    intros depth size range entry handle first ready locale support alloc1 ptr changed stacked inner alloc2.
    destruct handle as (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2
       & (self & lookup & address & capacity) & cells & _).
    pose proof (LibBlkMapA.bmapA_In _ _ _ _ lookup) as listed.
    assert (member : In (GzCallA.to_ablockS self) (GzCallA.gz_blocksA lb lbl fk))
      by (apply in_or_app;left;apply in_map;apply in_or_app;right;exact listed).
    assert (listed1 : In self lbl1).
    { pose proof first as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & keep & _) _].
      destruct (keep self listed) as [live|gone];[exact live|exfalso;apply (gone p);lia]. }
    destruct (LookFieldMemoryA.resume resv D 3 L R1 R2 m1 mx m2 st1 st2 d1 d2 lb lbl1 lbl2 fk (wz site) sp tp fc fc lo B
      self p frame (2*gz_want g) ro o depth ltac:(lia) size ready locale listed1 address capacity support changed stacked inner alloc2)
      as (second & next & pinned & support2 & field).
    split;[eapply (LookFieldMemoryA.combine) with (X1:=fun _=>False);[exact first|exact second|tauto]|].
    split;[exact next|]. split;[exact pinned|]. split;[exact support2|].
    split;[apply field;[lia|change (p+48+8<=p+248);lia|exact ptr]|]. split.
    - apply (GzipLookBufferFields.transfer psegsAS m m2 p g).
      + eapply GzipLookBufferFields.of_header;exact cells.
      + intros a cs lower upper apart original. apply (field a cs lower upper).
        eapply (rw_cells_transport psegsAS [(p+48,p+56)] m1 mx a cs).
        * eapply (GzipOpenStringA.cells resv) with (bk:=GzCallA.to_ablockS self);
            [exact entry|exact first|exact member|change (LibBlkMapA.ab3_addr self<=a);lia
            |change (a+Z.of_nat (cells_size cs)<=LibBlkMapA.ab3_addr self+LibBlkMapA.ab3_size self);lia|exact original].
        * exact changed.
        * exact (proj2 (proj2 (proj2 stacked))).
        * cbn [disjoint_from];tauto.
    - destruct (pointer (gz_want g) d lbl ri i d1 lbl1 m1 ltac:(lia) alloc1) as [I1 I2].
      destruct (pointer (2*gz_want g) d1 lbl1 ro o d2 lbl2 m2 ltac:(lia) alloc2) as [O1 O2]. exact (conj I1 (conj O1 (conj I2 O2))).
  Qed.
End Buffers.

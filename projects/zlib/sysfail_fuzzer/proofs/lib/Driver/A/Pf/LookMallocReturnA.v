(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzOpenSA GzCallInstSA GzStateA GzRepsCA GzCallA GzDpostSeqA ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzLookWalkPfA GzRdOpsNrLeafPfA GzipOpenReturnA GzipOpenStringA LookEntryA.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module Walk := GzLookWalkPfA.
Module H := AMalloc_iface.
Module AB := ABase.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Return.
  Context {rc : runConstT} (resv : list (Z * Z)).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation pre := (@GzOpenSA.cpreA rc (H.AHEAP AI)
    C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L => H.aresv_ok L resv)).
  #[local] Abbreviation post := (@GzOpenSA.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
  #[local] Abbreviation rep := (GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).

  Local Lemma block L R st blocks m b p :
    H.AHEAP AI L R st blocks m -> In (GzCallA.to_ablockS b) blocks ->
    LibBlkMapA.ab3_addr b = p -> 248 <= LibBlkMapA.ab3_size b ->
    amem_rng p 248 -> p mod 8 = 0 ->
    gz_blkA m p /\ gz_fpA R p.
  Proof.
    intros heap listed addr capacity region aligned. destruct b as [[id base] n].
    change (base=p) in addr. change (248<=n) in capacity. subst base.
    change (In (AB.HB id p n) blocks) in listed.
    destruct (H.AI_block AI _ _ _ _ _ _ _ _ heap listed) as (_ & _ & data & _ & shade & _).
    pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap listed) as (lower & _ & upper).
    cbn [AB.ab_addr AB.ab_size] in lower,upper. unfold AB.AIMG_HI in lower. pose proof (@ATOP_hi rc).
    split;[split;[exact aligned|split;[|exact region]]|].
    - apply GlobShzA.shz0_of_shz8A; first [exact aligned|reflexivity|lia|idtac].
      eapply (ShzHeapA.shz_of_ablock_any _ _ p n); first [exact shade|exact aligned|lia].
    - destruct (C.gzc_aheap_fp_lawA AI _ _ _ _ _ (id,p,n) heap listed) as [_ cover].
      change (rng R (shadow_of p) (Z.of_nat (nshz p n))) in cover.
      split;[eapply rng_sub;[exact data|lia|lia]|]. eapply rng_sub;[exact cover|lia|].
      unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations;lia.
  Qed.

  Lemma resume D L R R' st st' d d' lb lbl lbl' fk ra sp tp fc fc' lo B (a0 : word) p g m m1 m2 frame :
    96+AB.AMALLOC_STACK<=D -> bv_unsigned a0=p -> Z.of_nat (cells_size frame)=96 ->
    pre D GzReadP.GZLOOK_TICKS_S L R m st d lb lbl fk ra sp tp fc lo B ->
    rep m (LibBlkMapA.bmapA (DState.d_blocks d) lbl) p g ->
    GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) lbl) g (lb++lbl) -> GzReadM.gz_rhinv g ->
    munch [(bv_unsigned sp-96,bv_unsigned sp)] m m1 -> Walk.glk_st_postA m m1 (bv_unsigned sp) lo frame ->
    post AB.AMALLOC_STACK (wz (bv_unsigned sp-96)) tp L R lb lbl fk (fun _=>False) lo m1 st' d' m2 lbl' fc' B R' ->
    post D sp tp L R lb lbl fk (fun _=>False) lo m st' d' m2 lbl' fc' B R'
    /\ Walk.glk_st_preA p m2 R' (bv_unsigned sp) lo frame
    /\ rw_cells psegsAS m2 (p+44) [C4 (wz (gz_want g))]
    /\ exists ia, rw_cells psegsAS m2 (p+48) [C8 (wz ia)].
  Proof.
    intros depth arg bytes start handle live read changed (saved & inv & stack & mono) inner.
    destruct (LookEntryA.inputs resv D L R m st d lb lbl fk ra sp tp fc lo B a0 p g
      ltac:(unfold AB.AMALLOC_STACK in depth;lia) arg start handle live read)
      as ((pa0 & _ & _ & (aligned & _ & region) & _ & _ & geo & fp & apart & _) & want & _ & floor).
    pose proof handle as (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2
      & (self & lookup & address & capacity) & fields & _).
    pose proof (LibBlkMapA.bmapA_In _ _ _ _ lookup) as listed.
    assert (member : In (GzCallA.to_ablockS self) (GzCallA.gz_blocksA lb lbl fk))
      by (apply in_or_app;left;apply in_map;apply in_or_app;right;exact listed).
    replace (bv_unsigned sp + -96) with (bv_unsigned sp-96) in saved by ring.
    destruct (GzipOpenReturnA.caller resv 96 D GzReadP.GZLOOK_TICKS_S L R R' m m1 m2 st st' d d' lb lbl lbl' fk ra sp tp fc fc' lo B frame
      ltac:(lia) eq_refl depth bytes start changed mono saved inner) as [returned outer].
    split;[exact outer|]. pose proof outer as [ (fpk & inv2 & stack2 & _ & heap2 & _ & _ & _ & _ & _ & keep & _) _].
    assert (listed2 : In self lbl').
    { destruct (keep self listed) as [ok|drop];[exact ok|]. exfalso;apply (drop p);lia. }
    assert (member2 : In (GzCallA.to_ablockS self) (GzCallA.gz_blocksA lb lbl' fk))
      by (apply in_or_app;left;apply in_map;apply in_or_app;right;exact listed2).
    destruct (block _ _ _ _ _ self p heap2 member2 address capacity region aligned) as [mapped coverage].
    split.
    - split;[exact mapped|]. split;[|exact (conj apart coverage)].
      unfold Walk.glk_midA. split;[exact returned|]. split.
      + destruct geo as (room & _). apply (proj1 (stk_split psegsAS m2 lo (bv_unsigned sp-96) (bv_unsigned sp) stack2 ltac:(lia))).
      + split;[exact inv2|]. split;[exact geo|].
        pose proof start as [(heap0 & _ & _ & _ & _ & _ & _ & _ & page & _ & _ & _ & _ & _ & fp0 & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & top & _)].
        destruct (GzDpostSeqA.gz_fp0A_fpkA AddrAS.img_lo AddrAS.img_hi L R R' lo
          ltac:(vm_compute;congruence) ltac:(vm_compute;congruence) ltac:(unfold GzCallA.GZA_PAGE in page;lia)
          fpk fp0) as (all & _ & image & _).
        split;[exact image|]. eapply rng_sub;[exact all|destruct geo;lia|lia].
    - split.
      + eapply (GzipOpenStringA.cells resv) with (bk:=GzCallA.to_ablockS self);
          [exact start|exact outer|exact member|change (LibBlkMapA.ab3_addr self<=p+44);lia
          |change (p+44+4<=LibBlkMapA.ab3_addr self+LibBlkMapA.ab3_size self);lia|exact want].
      + exists ia. eapply (GzipOpenStringA.cells resv) with (bk:=GzCallA.to_ablockS self);
          [exact start|exact outer|exact member|change (LibBlkMapA.ab3_addr self<=p+48);lia
          |change (p+48+8<=LibBlkMapA.ab3_addr self+LibBlkMapA.ab3_size self);lia
          |exact (GzqRepCellsP.rw_cells_slice psegsAS m p _ 9 1 fields)].
  Qed.
End Return.

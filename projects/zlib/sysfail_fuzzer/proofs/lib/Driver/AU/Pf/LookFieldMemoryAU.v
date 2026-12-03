(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA ZliftBremsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzOpenSAU GzCallInstSAU GzDpostSeqAU GzCallAU GzMallocCalleeSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzLookWalkPfAU GzipOpenAfterAU GlobalShadowAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenReturnAU GzipOpenStringAU LookMallocReturnAU.
Import ListNotations.
Open Scope Z_scope.
Module C := GzCallInstSAU.
Module Walk := GzLookWalkPfAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Fields.
  Context {rc : runConstT} (resv : list (Z * Z)).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI)
    C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L => H.aresv_ok L resv)).
  #[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
  #[local] Abbreviation pin := (GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
  Local Ltac covered := rewrite AInstanceFSAU.AI_SA_aci;apply GlobalShadowAU.covb_ok;vm_compute;reflexivity.
  Local Ltac law := first [solve [covered]|solve [split;covered]|solve [split;apply Z.leb_le;reflexivity]|solve [apply Z.leb_le;reflexivity]].

  Lemma store D T L R m st d lb lbl fk ra sp tp fc lo B self p mx :
    0<D -> pre D T L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
    In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lbl fk) ->
    LibBlkMapA.ab3_addr self=p -> 248<=LibBlkMapA.ab3_size self ->
    munch [(p,p+248)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
    post D sp tp L R lb lbl fk (fun a=>p<=a<p+248) lo m st d mx lbl fc B R
    /\ pre D T L R mx st d lb lbl fk ra sp tp fc lo B /\ pin mx tp.
  Proof.
    intros depth entry locale member address capacity changed writable valid.
    pose proof entry as [(heap & _ & _ & _ & spb & sys & _ & _ & page & _) (thread & _ & even & _ & upper & _)].
    destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & room).
    destruct (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap member) as (_ & _ & high).
    change (LibBlkMapA.ab3_addr self + LibBlkMapA.ab3_size self <= ATOP) in high.
    unfold GzCallAU.GZA_PAGE in page.
    assert (stackx : stk psegsAUS mx lo (bv_unsigned sp)).
    { eapply stk_transport_disjoint;[exact stack|exact changed|exact writable|cbn [disjoint_from];lia]. }
    assert (window : forall q, GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA lb lbl fk) q (bv_unsigned sp)
        (fun a=>p<=a<p+248) [(p,p+248)]).
    { intro q. constructor;[right;split;[exists self;cbn [fst snd];split;[exact member|lia]|tauto]|constructor]. }
    split.
    - apply (@GzDpostSeqAU.gz_call_post_wrA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi (H.AHEAP AI) (C.gzc_apresA AI)
        C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA
        C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)
        ltac:(apply C.gzc_aheap_wrA;try law) (C.gzc_aheap_below_lawA AI) (C.gzc_apres_wr_lawA AI)
        ltac:(apply C.gzc_rauxv_wrA;try law) ltac:(apply C.gzc_sched_wrA;try law) ltac:(apply C.gzc_rt_wrA;try law)
        ltac:(apply C.gzc_glob_wrA;try law) (C.gzc_stksh_wrA AI) C.gzc_sys_pre_lawA C.gzc_errno_cell_lawA
        ltac:(apply C.gzc_sys_wrA;try law) ltac:(apply C.gzc_errno_wrA;try law)
        D T L R m mx st d lb lbl fk ra sp tp fc lo B lo _ _ entry ltac:(lia) changed writable (window lo) valid stackx).
    - split.
      + pose proof (@GzDpostSeqAU.gz_call_pre_push_wA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi (H.AHEAP AI)
          C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA
          C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)
          ltac:(apply C.gzc_aheap_wrA;try law) ltac:(apply C.gzc_rauxv_wrA;try law)
          ltac:(apply C.gzc_sched_wrA;try law) ltac:(apply C.gzc_rt_wrA;try law)
          ltac:(apply C.gzc_glob_wrA;try law) (C.gzc_stksh_wrA AI) ltac:(apply C.gzc_locale_wrA;try law)
          C.gzc_sys_pre_lawA C.gzc_errno_cell_lawA ltac:(apply C.gzc_sys_wrA;try law)
          ltac:(apply C.gzc_errno_wrA;try law) C.gzc_sys_nextA C.gzc_errno_nextA C.gzc_sys_pushA C.gzc_errno_pushA
          D T D T L R m mx st d lb lbl fk ra ra sp tp fc (bv_unsigned sp) lo B _ _ entry depth ltac:(lia) ltac:(lia)
          ltac:(lia) ltac:(rewrite Z.sub_diag;reflexivity) ltac:(lia) even changed writable (window _) valid stackx) as ready.
        rewrite Z_to_bv_bv_unsigned in ready. exact ready.
      + rewrite thread in *. assert (carry : GzCallAU.GZA_LOCPIN_WR psegsAUS (H.AHEAP AI) C.gzc_RATPA
            AciLocaleSAU.LOCP_SAU) by (apply C.gzc_locpin_wrA;law).
        apply (carry L R _ _ m mx lo (bv_unsigned sp) _ locale heap page ltac:(lia) changed writable).
        apply (GzDpostSeqAU.wfx_wr_okA _ lo lo (bv_unsigned sp) _ _ (Z.le_refl lo) (window lo)).
  Qed.

  Lemma combine D sp tp L R R1 R2 lb lbl lbl1 lbl2 fk X1 X2 X lo B m m1 m2 st1 st2 d1 d2 fc1 fc2 :
    post D sp tp L R lb lbl fk X1 lo m st1 d1 m1 lbl1 fc1 B R1 ->
    post D sp tp L R1 lb lbl1 fk X2 lo m1 st2 d2 m2 lbl2 fc2 B R2 ->
    (forall a, X1 a \/ X2 a -> X a) ->
    post D sp tp L R lb lbl fk X lo m st2 d2 m2 lbl2 fc2 B R2.
  Proof.
    intros first second cover.
    eapply (GzDpostMonoAU.gz_call_post_monoA psegsAUS (H.AHEAP AI) (C.gzc_apresA AI)
      C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
      C.gzc_rt_cellsA C.gzc_glob_shzA (C.gzc_apres_monoA AI)).
    - exact (GzDpostSeqAU.gz_call_post_transA psegsAUS (H.AHEAP AI) (C.gzc_apresA AI)
        C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA
        C.gzc_glob_shzA (C.gzc_apres_transA AI) (C.gzc_apres_monoA AI) (C.gzc_apres_listA AI)
        D sp tp L R R1 R2 lb lbl lbl1 lbl2 fk _ _ lo B m m1 m2 st1 st2 d1 d2 fc1 fc2 first second).
    - exact cover.
  Qed.

  Lemma resume D T L R R2 m mx m2 st st2 d d2 lb lbl lbl2 fk ra sp tp fc fc2 lo B self p frame n ro o :
    112+AB.AMALLOC_STACK<=D -> 1<=T -> Z.of_nat (cells_size frame)=112 ->
    pre D T L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
    In self lbl -> LibBlkMapA.ab3_addr self=p -> 248<=LibBlkMapA.ab3_size self ->
    Walk.glk_st_preAU p m R (bv_unsigned sp) lo frame -> munch [(p+48,p+56)] m mx ->
    Walk.glk_st_postAU m mx (bv_unsigned sp) lo frame ->
    post AB.AMALLOC_STACK (wz (bv_unsigned sp-112)) tp L R lb lbl fk (fun _=>False) lo mx st2 d2 m2 lbl2 fc2 B R2 ->
    GzMallocCalleeSAU.malloc_resA n d lbl ro o d2 lbl2 m2 ->
    post D sp tp L R lb lbl fk (fun a=>p<=a<p+248) lo m st2 d2 m2 lbl2 fc2 B R2
    /\ pre D (T-1) L R2 m2 st2 d2 lb lbl2 fk ra sp tp fc2 lo B /\ pin m2 tp
    /\ Walk.glk_st_preAU p m2 R2 (bv_unsigned sp) lo frame
    /\ (forall a cs, p<=a -> a+Z.of_nat (cells_size cs)<=p+248 -> rw_cells psegsAUS mx a cs -> rw_cells psegsAUS m2 a cs).
  Proof.
    intros depth ticks size entry locale listed address capacity raw changed (saved & valid & _ & writable) inner result.
    assert (member : In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lbl fk))
      by (apply in_or_app;left;apply in_map;apply in_or_app;right;exact listed).
    assert (touch : munch [(p,p+248)] m mx).
    { apply (munch_weaken [(p+48,p+56)] [(p,p+248)] m mx);[|exact changed]. intros a [off _]. split;[intro within;apply off;lia|exact I]. }
    destruct (store D T L R m st d lb lbl fk ra sp tp fc lo B self p mx
      ltac:(unfold AB.AMALLOC_STACK in depth;lia) entry locale member address capacity touch writable valid) as (writes & ready & pinx).
    destruct (GzipOpenReturnAU.caller resv 112 D T L R R2 mx mx m2 st st2 d d2 lb lbl lbl2 fk ra sp tp fc fc2 lo B frame
      ltac:(lia) eq_refl depth size ready (munch_refl _ _) (wmono_refl _ _) saved inner) as (saved2 & returned).
    split;[eapply combine;[exact writes|exact returned|tauto]|].
    pose proof entry as [_ (_ & _ & even & _ & _ & _ & _ & low & budget & _)].
    assert (next : pre D (T-1) L R2 m2 st2 d2 lb lbl2 fk ra sp tp fc2 lo B /\ pin m2 tp).
    { eapply (GzipOpenAfterAU.next resv D T D (T-1));first [exact ready|exact pinx|exact returned|unfold AB.AMALLOC_STACK in depth;lia|exact even|idtac].
      all: destruct ro as [[b bytes]|];[destruct result as (_ & _ & _ & _ & fresh & contents & _ & _ & _ & -> & _)
        |destruct result as (_ & _ & ->)];cbn [DState.d_cfg DState.d_sched32 DState.d_alloc_n DState.sd_t DState.sd_blocks DState.sd_alloc_n];
        try (rewrite ZliftBremsS.m32_small by lia);try reflexivity;try lia. }
    split;[exact (proj1 next)|]. split;[exact (proj2 next)|].
    pose proof returned as [(fpk & inv & stk2 & _ & heap & _ & _ & _ & _ & _ & keep & _) _].
    assert (member2 : In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lbl2 fk)).
    { apply in_or_app;left;apply in_map;apply in_or_app;right. destruct (keep self listed) as [okay|drop];
        [exact okay|exfalso;apply (drop p);lia]. }
    destruct raw as ((aligned & _ & region) & (_ & _ & _ & geo & _) & apart & _).
    destruct (LookMallocReturnAU.block _ _ _ _ _ self p heap member2 address capacity region aligned) as [mapped coverage].
    split.
    - split;[exact mapped|]. split;[|exact (conj apart coverage)].
      destruct (GzipOpenReturnAU.ranges resv 112 D T L R R2 mx st d lb lbl fk ra sp tp fc lo B ltac:(unfold AB.AMALLOC_STACK in depth;lia) ready fpk)
        as (below & _ & _ & image & framefp).
      unfold Walk.glk_midAU. split;[exact saved2|]. split.
      + apply (proj1 (stk_split psegsAUS m2 lo (bv_unsigned sp-112) (bv_unsigned sp) stk2 ltac:(lia))).
      + exact (conj inv (conj geo (conj image framefp))).
    - intros a cs lower upper cells. eapply (GzipOpenStringAU.cells resv) with (bk:=GzCallAU.to_ablockS self);
        [exact ready|exact returned|exact member|change (LibBlkMapA.ab3_addr self<=a);lia
        |change (a+Z.of_nat (cells_size cs)<=LibBlkMapA.ab3_addr self+LibBlkMapA.ab3_size self);lia|exact cells].
  Qed.
End Fields.

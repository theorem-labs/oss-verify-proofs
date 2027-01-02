(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzOpenSA GzCallInstSA GzCallA GzMemsetLawA ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA RtCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require AMemsetW AsanMemset6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzLookWalkPfA GzRdOpsNrLeafPfA.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Module Walk := GzLookWalkPfA.
Module Fill := AMemsetW.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Clear.
  Context {rc : runConstT} (resv : list (Z * Z)).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation pre := (@GzOpenSA.cpreA rc (H.AHEAP AI)
    C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L=>H.aresv_ok L resv)).
  #[local] Abbreviation site := (AddrAS.f_gz_look+584).
  Lemma run D T L R st d lb lbl fk caller sp gp tp fc lo B self p frame m
      s2 s3 s4 s5 s7 s8 s9 s10 s11 t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F :
    96+2224<=D -> Z.of_nat (cells_size frame)=96 ->
    pre D T L R m st d lb lbl fk caller sp tp fc lo B ->
    In (GzCallA.to_ablockS self) (GzCallA.gz_blocksA lb lbl fk) ->
    LibBlkMapA.ab3_addr self=p -> 248<=LibBlkMapA.ab3_size self ->
    p mod 8=0 -> rw_cells psegsAS m (bv_unsigned sp-96) frame ->
    evtF psegsAS R
      (fun ms' => exists r0 r1 r2 v4 v5 v6 v7 r3 r4 r5 r6 m',
        ms'=Walk.glk_msA AddrAS.f_inflateInit2_ p s2 s3 s4 s5 s7 s8 s9 s10 s11
          (wz (AddrAS.f_gz_look+608)) gp tp r0 r1 r2 (wz (p+136)) (wz 31) (wz AddrAS.d_gzread____str__7) (wz 112)
          v4 v5 v6 v7 r3 r4 r5 r6 F fc m' (bv_unsigned sp)
        /\ rw_cells psegsAS m' (p+200) [C8 (wz 0);C8 (wz 0);C8 (wz 0)]
        /\ munch [(bv_unsigned sp-96-2224,bv_unsigned sp-96);(p+200,p+224)] m m'
        /\ Walk.glk_st_postA m m' (bv_unsigned sp) lo frame)
      (Walk.glk_msA AddrAS.f___asan_memset p s2 s3 s4 s5 s7 s8 s9 s10 s11 (wz site) gp tp t0 t1 t2
        (wz (p+200)) (wz 0) (wz 24) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m (bv_unsigned sp)).
  Proof.
    intros depth size entry member address cap aligned saved.
    pose proof entry as [(heap & _ & _ & _ & spB & sys & _ & _ & page & valid & rt & _ & _ & _ & fp & _) (_ & _ & _ & _ & upper & _ & _ & _ & _ & _ & _ & top & _)].
    destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack0 & room).
    pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ heap member) as above.
    destruct (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap member) as (low & _ & high).
    change (AddrAS.img_hi<=LibBlkMapA.ab3_addr self) in above.
    change (0<=LibBlkMapA.ab3_addr self) in low.
    change (LibBlkMapA.ab3_addr self+LibBlkMapA.ab3_size self<=ATOP) in high.
    unfold GzCallA.GZA_PAGE in page. pose proof (@ATOP_hi rc). pose proof (@ATOP_lo rc).
    set (q:=bv_unsigned sp-96). set (a:=p+200).
    assert (wordq : bv_unsigned (wz q)=q) by (apply unsigned_lit;unfold q;lia).
    assert (worda : bv_unsigned (wz a)=a) by (apply unsigned_lit;unfold a;lia).
    destruct (C.gzc_aheap_winA AI 0 ltac:(split;apply Z.leb_le;reflexivity) L R _ _ m self a 24 heap member ltac:(unfold a;lia) ltac:(unfold a;lia) ltac:(lia))
      as ((range & maxlen & access) & shadowfp).
    destruct (AsanMemset6a.am_win m a 24 ltac:(unfold a;lia) ltac:(lia) ltac:(unfold a;lia) access) as [win shadowwr].
    destruct (GzMemsetLawA.gzc_rt_memset_lawA m (proj1 rt)) as (got & base & layout & call1 & call2 & real).
    destruct fp as (stackfp & _ & imagefp & _).
    assert (stack : stk psegsAS m lo q).
    { apply (proj1 (stk_split _ _ lo q (bv_unsigned sp) stack0 ltac:(unfold q;lia))). }
    assert (footprint : GzRdOpsNrLeafPfA.nrl_fpA R 96 (bv_unsigned sp)).
    { split;[exact imagefp|eapply rng_sub;[exact stackfp|unfold q;lia|lia]]. }
    assert (belowfp : rng R lo (q-lo)) by (eapply rng_sub;[exact stackfp|unfold q;lia|unfold q;lia]).
    destruct self as [[id h] len]. change (h=p) in address;subst h.
    change (In (ABase.HB id p len) (GzCallA.gz_blocksA lb lbl fk)) in member.
    change (p+len<=ATOP) in high. change (248<=len) in cap. change (0<=p) in low.
    destruct (H.AI_block AI _ _ _ _ _ _ _ _ heap member) as (_ & _ & datafp & _ & shade & writable & _).
    assert (dst : wr_at psegsAS m a 24) by (eapply InitMem.wr_at_sub;[exact writable|unfold a;lia|unfold a;lia]).
    assert (unmapped : Shadow.no_image psegsAS a (a+24)).
    { apply RtCells.no_image_asan. change (AddrAS.img_hi<=p) in above. unfold a;lia. }
    destruct (Shadow.rw_cells_of_wr_at psegsAS m a 24 dst unmapped ltac:(lia)) as (junk & _ & bytes).
    assert (unpoisoned : Shadow.unpoisoned m a (a+24)).
    { apply AsanMemset6a.am_unpoisoned_of_shz;first [unfold a;lia|idtac].
      apply (ShzHeapA.shz_of_ablock_any psegsAS m p len a 24); first [exact shade|exact aligned|unfold a;lia]. }
    set (wx:= [(q-2224,q);(a,a+24)]).
    unfold Walk.glk_msA. change (bv_unsigned sp + -96) with q. change (p+200) with a.
    eapply evtF_cut.
    - eapply (Fill.amemset_spec R (wz site) (wz q) gp tp t0 t1 t2 (wz p) (wz (p+136)) (wz a) (wz 0) (wz 24)
          a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo junk
          (64*(a/64)) (64*((a+24+63)/64))).
      all: rewrite ?worda,?wordq;change (bv_unsigned (wz 24)) with 24 in *.
      all: first [exact valid|exact stack|exact got|exact base|exact layout|exact call1|exact call2|exact real|exact bytes|
        exact maxlen|exact win|exact shadowwr|exact shadowfp|exact imagefp|exact belowfp|exact unpoisoned|
        solve [apply AsanMemset6a.am_app_blk;[lia|exact range]]|solve [unfold Shadow.KHIGH,q,a in *;lia]|
        solve [eapply rng_sub;[exact datafp|unfold a;lia|unfold a;lia]]].
    - intros ms1 (r0 & r1 & r2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & r3 & r4 & r5 & r6 & m' & -> & mu & wm & inv & below & zeros).
      rewrite wordq,worda in mu. change (bv_unsigned (wz 24)) with 24 in mu,zeros. rewrite wordq in below. rewrite worda in zeros.
      assert (saved' : rw_cells psegsAS m' q frame).
      { eapply (rw_cells_transport psegsAS wx m m' q frame);[exact saved|exact mu|exact wm|].
        unfold wx. cbn [disjoint_from]. rewrite size;unfold a,q;lia. }
      assert (returnpc : ret_pc (wz site)=wz site) by (apply bv_eq;reflexivity). rewrite returnpc.
      eapply evtF_mono.
      + eapply Walk.gz_look_memset_ret_walkA. exact footprint.
      + intros ms' ->. exists r0,r1,r2,v4,v5,v6,v7,r3,r4,r5,r6,m'. split;[reflexivity|].
        split;[|split;[unfold a in mu;replace (p+224) with (p+200+24) by ring;exact mu|exact (conj saved' (conj inv (conj below wm)))]].
        eapply InitMem.rw_cells_recast;[exact zeros|repeat split;reflexivity|reflexivity|reflexivity].
  Qed.
End Clear.

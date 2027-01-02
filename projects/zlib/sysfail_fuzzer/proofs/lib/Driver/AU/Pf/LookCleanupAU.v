(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzReadM GzErrorS GzReadLfrS GzReadRun SysState DslZlibS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLookAllocU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzOpenSAU GzCallInstSAU GzCallAU GzMallocCalleeSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzLookWalkPfAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LookAllocationAU LookBufferReleaseAU LookReleasedMemoryAU LookFieldMemoryAU BufferContractAU.
Import ListNotations.
Module Pure := GzLookAllocU.
Open Scope Z_scope.
Module C := GzCallInstSAU.
Module Walk := GzLookWalkPfAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Engine := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Module EK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
#[local] Abbreviation wz := (Z_to_bv 64).
Module Release := LookBufferReleaseAU.
Section Cleanup.

  Context {rc : runConstT} (resv : list (Z * Z)).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI)
    C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L => H.aresv_ok L resv)).
  #[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
  #[local] Abbreviation pin := (GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).

  #[local] Abbreviation hk0 := (ZHooksS.hooksS ZHooksD.G0).
  #[local] Abbreviation lift f := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 f).
  #[local] Abbreviation free_out := (AddrAUS.f_gz_look+740).
  #[local] Abbreviation free_in := (AddrAUS.f_gz_look+756).
  #[local] Abbreviation err_ret := (AddrAUS.f_gz_look+776).

  Definition report g (hk : ZHooksS.gzhooks ZHooksS.zgS) := ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
    (fun g' => ZIface.sret (false,g')).
  Definition cleanup g bi bo hk :=
    ZIface.sbind (GzReadM.gz_free_opt hk bo) (fun _ =>
    ZIface.sbind (GzReadM.gz_free_opt hk bi) (fun _ => report g hk)).
  Lemma allocation_failure g ri ro :
    ri=None \/ ro=None -> forall hk,
    Pure.la_cases g ri ro hk = cleanup (gz_set_out None (gz_set_in None g)) (option_map fst ri) (option_map fst ro) hk.
  Proof. intros absent hk;destruct ri as [[b f]|],ro as [[b' f']|];try reflexivity;destruct absent;discriminate. Qed.

  Lemma run D T L R st d lb lbl fk caller sp gp tp fc lo B p self id g bi bo i o ni no m cells
      s2 s3 s4 s5 s7 s8 s10 s11 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F Q :
    112+AB.AFREE_STACK<=D -> Z.of_nat (cells_size cells)=112 ->
    pre D T L R m st d lb lbl fk caller sp tp fc lo B -> pin m tp ->
    LibBlkMapA.bmapA (DState.d_blocks d) lbl id=Some self -> LibBlkMapA.ab3_addr self=p ->
    248<=LibBlkMapA.ab3_size self -> bi<>Some id -> bo<>Some id -> bi=None \/ bo=None ->
    Release.pointer bi d lbl i ni -> Release.pointer bo d lbl o no ->
    Walk.glk_st_preAU p m R (bv_unsigned sp) lo cells -> rw_cells psegsAUS m (p+48) [C8 (wz i)] ->
    GzReadRun.gz_msgok g -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    (forall st2 R2 m2 v0 v1 v2 c3 c4 c5 c6 c7 v3 v4 v5 v6,
      let d1:=Release.after bo d in let lbl1:=Release.labels bo d lbl in
      let d2:=Release.after bi d1 in let lbl2:=Release.labels bi d1 lbl1 in
      post D sp tp L R lb lbl fk (fun a=>Release.window bo o no a \/ Release.window bi i ni a)
        lo m st2 d2 m2 lbl2 fc B R2 ->
      pre D T L R2 m2 st2 d2 lb lbl2 fk caller sp tp fc lo B -> pin m2 tp ->
      LibBlkMapA.bmapA (DState.d_blocks d2) lbl2 id=Some self ->
      Walk.glk_st_preAU p m2 R2 (bv_unsigned sp) lo cells ->
      (forall a cs, p<=a -> a+Z.of_nat (cells_size cs)<=p+248 ->
        rw_cells psegsAUS m a cs -> rw_cells psegsAUS m2 a cs) ->
      Engine.implMDA R2 (lift (report g) d2) st2 Q
        (Walk.glk_msAU AddrAUS.f_gz_error p s2 s3 s4 s5 s7 s8 (wz (shadow_of p+6)) s10 s11 (wz err_ret) gp tp v0 v1 v2
          (wz p) (wz (-4)) (wz AddrAUS.d_gzread____str__5) c3 c4 c5 c6 c7 v3 v4 v5 v6 F fc m2 (bv_unsigned sp))) ->
    Engine.implMDA R (lift (cleanup g bi bo) d) st Q
      (Walk.glk_msAU AddrAUS.f___interceptor_trampoline_free p s2 s3 s4 s5 s7 s8 (wz (shadow_of p+6)) s10 s11 (wz free_out) gp tp t0 t1 t2
        (wz o) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m (bv_unsigned sp)).
  Proof.
    intros depth size entry locale lookup base cap di do_ missing iptr optr raw icell msg wf continuation.
    pose proof entry as [(heap & _ & _ & _ & maxsp & sys & _ & _ & floor & _)
      (_ & _ & _ & _ & bound & _ & _ & _ & _ & _ & _ & _ & rows & _)].
    assert (listed : In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lbl fk))
      by (apply in_or_app;left;apply in_map;apply in_or_app;right;eapply LibBlkMapA.bmapA_In;exact lookup).
    pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap listed) as (min & _ & max).
    change (AB.AIMG_HI<=LibBlkMapA.ab3_addr self) in min.
    change (LibBlkMapA.ab3_addr self+LibBlkMapA.ab3_size self<=ATOP) in max.
    pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
    assert (unwind : bv_unsigned (wz p)<=bv_unsigned sp-112).
    { rewrite unsigned_lit;unfold GzCallAU.GZA_PAGE,AB.AIMG_HI,AB.AFREE_STACK in *;lia. }
    assert (outrow : In [AB.AFREE_PC;free_out] (AB.al_U L)).
    { apply (ArmStmtSAU.atraces_inA L _ rows). unfold ArmStmtSAU.ATRACES_A;repeat first [left;reflexivity|right]. }
    assert (inrow : In [AB.AFREE_PC;free_in] (AB.al_U L)).
    { apply (ArmStmtSAU.atraces_inA L _ rows). unfold ArmStmtSAU.ATRACES_A;repeat first [left;reflexivity|right]. }
    assert (total : Pure.tot (report g hk0))
      by (apply Pure.tot_bind;[apply Pure.tot_error_mem;exact msg|intros;apply Pure.tot_ret]).
    assert (framed : GzReadLfrS.lf (report g hk0))
      by (apply GzReadLfrS.lf_bind;[apply GzReadLfrS.error_h_lf|intros;apply GzReadLfrS.lf_ret]).
    unfold cleanup. apply (LookAllocationAU.sequence resv (fun hk=>GzReadM.gz_free_opt hk bo)
      (fun _ hk=>ZIface.sbind (GzReadM.gz_free_opt hk bi) (fun _=>report g hk))).
    - apply Pure.tot_free_opt.
    - intros;apply Pure.tot_bind;[apply Pure.tot_free_opt|intros;exact total].
    - intros;apply GzReadLfrS.lf_bind;[apply GzReadLfrS.free_opt_lf|intros;exact framed].
    - exact wf.
    - eapply EK.implMDA_mono.
      + pose proof (Release.release resv bo o no D T free_out 112 cells caller sp gp tp t0 t1 t2 (wz p) (wz (p+136))
          a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz SHB) s7 s8 (wz (shadow_of p+6)) s10 s11 t3 t4 t5 t6 F fc L R m st d lb lbl fk lo B ltac:(lia) eq_refl depth size
          ltac:(vm_compute;split;discriminate || reflexivity) ltac:(vm_compute;discriminate) outrow unwind entry optr (proj1 (proj1 (proj2 raw)))) as released.
        exact released.
      + intros r st1 R1 ms1 (-> & v0 & v1 & v2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v3 & v4 & v5 & v6 & m1 & -> & cp1 & saved1).
        cbn [fst snd]. set (d1:=Release.after bo d). set (lbl1:=Release.labels bo d lbl).
        destruct (LookReleasedMemoryAU.resume resv D T L R R1 st st1 d lb lbl fk caller sp tp fc lo B p id self bo o no m m1 cells
          ltac:(unfold AB.AFREE_STACK in depth;lia) entry locale lookup base cap do_ optr raw cp1 saved1)
          as (ready1 & pin1 & lookup1 & raw1 & keep1).
        assert (secondptr : Release.pointer bi d1 lbl1 i ni).
        { destruct missing as [first_null|second_null];[subst bi|subst bo];exact iptr. }
        assert (wf1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))) by (unfold d1;destruct bo;exact wf).
        apply (LookAllocationAU.sequence resv (fun hk=>GzReadM.gz_free_opt hk bi) (fun _ hk=>report g hk));
          [apply Pure.tot_free_opt|intros;exact total|intros;exact framed|exact wf1|].
        apply BufferContractAU.implMDA_prefix37.
        assert (even_out : ret_pc (wz free_out)=wz free_out) by (apply bv_eq;reflexivity). rewrite even_out.
        eapply evtF_mono.
        { pose proof raw1 as (blk1 & (_ & _ & _ & _ & fp1) & _ & coverage1).
          pose proof (keep1 (p+48) [C8 (wz i)] ltac:(lia) ltac:(change (p+48+8<=p+248);lia) icell) as after_i.
          exact (Walk.gz_look_free_null_ret_walkAU s2 s3 s4 s5 s8 (wz (shadow_of p+6)) s10 s11 s7 (wz free_out) gp tp v0 v1 v2 b0 b1 b2 b3 b4 b5 b6 b7 v3 v4 v5 v6
            (wz i) F fc m1 p R1 (bv_unsigned sp) (conj blk1 (conj fp1 coverage1)) after_i). }
        intros ms ->. eapply EK.implMDA_mono.
        * pose proof (Release.release resv bi i ni D T free_in 112 cells caller sp gp tp v0 v1 v2 (wz p) (wz (p+136))
            b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 (wz SHB) s7 s8 (wz (shadow_of p+6)) s10 s11 v3 v4 v5 v6 F fc L R1 m1 st1 d1 lb lbl1 fk lo B ltac:(lia) eq_refl depth size
            ltac:(vm_compute;split;discriminate || reflexivity) ltac:(vm_compute;discriminate) inrow unwind ready1 secondptr saved1) as released.
          exact released.
        * intros r st2 R2 ms2 (-> & h0 & h1 & h2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & h3 & h4 & h5 & h6 & m2 & -> & cp2 & saved2).
          cbn [fst snd]. destruct (LookReleasedMemoryAU.resume resv D T L R1 R2 st1 st2 d1 lb lbl1 fk caller sp tp fc lo B p id self bi i ni m1 m2 cells
            ltac:(unfold AB.AFREE_STACK in depth;lia) ready1 pin1 lookup1 base cap di secondptr raw1 cp2 saved2)
            as (ready2 & pin2 & lookup2 & raw2 & keep2).
          apply BufferContractAU.implMDA_prefix37.
          assert (even_in : ret_pc (wz free_in)=wz free_in) by (apply bv_eq;reflexivity). rewrite even_in.
          eapply evtF_mono.
          { pose proof raw2 as (_ & (_ & _ & _ & _ & fp2) & _).
            exact (Walk.gz_look_free_null2_ret_walkAU s2 s3 s4 s5 s7 s8 (wz (shadow_of p+6)) s10 s11 (wz free_in) gp tp h0 h1 h2 c0 c1 c2 c3 c4 c5 c6 c7 h3 h4 h5 h6 F fc m2 p R2 (bv_unsigned sp) fp2). }
          intros ms ->. apply continuation;[|exact ready2|exact pin2|exact lookup2|exact raw2|].
          -- eapply LookFieldMemoryAU.combine;[exact cp1|exact cp2|tauto].
          -- intros a cs low high before. exact (keep2 a cs low high (keep1 a cs low high before)).
  Qed.
End Cleanup.

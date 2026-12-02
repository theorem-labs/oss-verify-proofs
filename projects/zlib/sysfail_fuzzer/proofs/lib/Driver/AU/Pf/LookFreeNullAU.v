(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Arr Tac Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzCallAU ArmStmtSAU GzOpenSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU GzCloseKitAU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := AMalloc_iface.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Release.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)).
#[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

Local Ltac covered := rewrite AInstanceFSAU.AI_SA_aci;apply GlobalShadowAU.covb_ok;vm_compute;reflexivity.
Local Ltac law := first [solve [covered]|solve [split;covered]|exact GlobalShadowAU.gs_frame_AI_SA].

Lemma release D T site frame cells ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc L R m st d lb lbl fk lo B :
  let q := bv_unsigned sp-frame in
  0<=frame -> frame mod 16=0 -> frame+ABase.AFREE_STACK<=D -> Z.of_nat (cells_size cells)=frame ->
  4096<=site<2^47 -> site<>ABase.AFREE_PC -> In [ABase.AFREE_PC;site] (ABase.al_U L) ->
  bv_unsigned s0<=q -> pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  rw_cells psegsAUS m q cells ->
  ImplA.implMDA R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
    (fun hk => GzReadM.gz_free_opt hk None) d) st
    (fun result st' R' ms' => result=(tt,d) /\ st'=st /\ R'=R /\
      exists u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 m',
        ms'=MS (mkR (wz site) (wz q) gp tp u0 u1 u2 s0 s1 c0 c1 c2 c3 c4 c5 c6 c7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          u3 u4 u5 u6) F (ret_pc (wz site)) fc None m' (seg_rom psegsAUS)
      /\ post D sp tp L R lb lbl fk (fun _=>False) lo m st d m' lbl fc B R
      /\ rw_cells psegsAUS m' q cells)
    (MS (mkR (wz site) (wz q) gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) F (wz ABase.AFREE_SYM) fc None m (seg_rom psegsAUS)).
Proof.
  intros q framepos frame_align deep length retbound ret_other row unwind entry saved.
  pose proof entry as [(heap & rel & unique & aux & spB & sys & errno & sched & floor & inv & rt & glob & sh0 & shw & fp & _)
    (thread & spalign & _ & frm & B47 & _ & _ & _ & _ & _ & ids & ceiling & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (syscells & stack & room).
  destruct fp as (stackrange & _). pose proof (@ATOP_lo rc) as high.
  unfold GzCallAU.GZA_PAGE in floor.
  assert (wordq : bv_unsigned (wz q)=q) by (apply unsigned_lit;unfold q,ABase.AFREE_STACK in *;lia).
  assert (wordsite : bv_unsigned (wz site)=site) by (apply unsigned_lit;lia).
  eapply (GzCloseKitAU.gzk_lift_ghostAU resv R _ d tt (ZHooksS.gs0 d));[reflexivity|reflexivity|].
  rewrite ZliftSKitP.zexit_gs0. eapply evtF_mono.
  { eapply (H.AI_free_null AI L R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m
      _ (GzCallAU.gz_blocksA lb lbl fk) lo []).
    - exact heap.
    - exact inv.
    - rewrite wordq. apply (proj1 (stk_split _ _ lo q _ stack ltac:(unfold q,ABase.AFREE_STACK in *;lia))).
    - exact floor.
    - rewrite wordq. unfold q;lia.
    - exact thread.
    - reflexivity.
    - left. split;[rewrite wordq;unfold q;lia|]. split;[apply ABase.uc_stop;rewrite wordq;lia|].
      split;[cbn;lia|]. rewrite wordsite;exact (conj row stackrange).
    - rewrite wordq;lia.
    - rewrite wordsite;lia.
    - rewrite wordsite;exact ret_other.
    - rewrite wordq;unfold q;Z.div_mod_to_equations;lia.
    - rewrite wordq;eapply rng_sub;[exact stackrange|lia|unfold q;lia]. }
  intros state (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & m' & -> & valid & below & kept & heap').
  rewrite wordq in below,kept. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
  exists u0,u1,u2,c0,c1,c2,c3,c4,c5,c6,c7,u3,u4,u5,u6,m'. split;[reflexivity|].
  assert (save' : rw_cells psegsAUS m' q cells).
  { eapply (DrvAgree.rw_cells_magree psegsAUS (fun x=>q<=x<bv_unsigned sp)); [|exact saved|unfold q;lia].
    intros x range inside. apply kept; [exact range|left;lia]. }
  assert (stack' : stk psegsAUS m' lo (bv_unsigned sp)).
  { eapply stk_merge with (mid:=q); [exact below| |unfold q,ABase.AFREE_STACK in *;lia].
    replace (bv_unsigned sp) with (q+Z.of_nat (cells_size cells)) by (unfold q;lia). exact (stk_of_rw_cells _ _ _ _ save'). }
  pose proof (C.gzc_apres_of_presA AI _ _ (fun _=>False) _ _ kept) as unchanged.
  split;[|exact save']. split;[|exact (conj frm (conj unique ids))].
  split;[apply AFpZone.fpk_refl|]. split;[exact valid|]. split;[exact stack'|]. split.
  - eapply C.gzc_rauxv_keepA;first [law|exact aux|exact unchanged|unfold q;lia].
  - split;[exact heap'|]. split;[exact rel|]. split.
    + eapply C.gzc_apres_monoA;[exact unchanged|unfold q;lia|tauto].
    + split;[eapply C.gzc_sys_keepA;first [law|exact syscells|exact unchanged]|]. split.
      * eapply C.gzc_errno_keepA;first [law|exact (C.gzc_errno_cell_lawA _ _ _ _ _ errno)|exact unchanged|exact thread].
      * split;[eapply C.gzc_sched_keepA;first [law|exact sched|exact unchanged]|].
        split;[intros k live;left;exact live|]. split.
        -- eapply C.gzc_rt_heapA;first [law|exact heap|exact heap'|exact unchanged|exact rt].
        -- split;[eapply C.gzc_glob_keepA;first [law|exact glob|exact unchanged]|].
           eapply C.gzc_stksh_keepA;first [exact sh0|exact shw|exact unchanged|lia].
Qed.
End Release.

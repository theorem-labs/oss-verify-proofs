(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA ZliftBremsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzOpenSAU GzCallInstSAU GzDpostSeqAU GzCallAU GzMallocCalleeSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzLookWalkPfAU GzipOpenAllocateAU GzipOpenAfterAU BufferContractAU GlobalShadowAU.

Import ListNotations.
Open Scope Z_scope.
Module C := GzCallInstSAU.
Module Walk := GzLookWalkPfAU.
Module Alloc := GzipOpenAllocateAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Engine := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Module EK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Second.
  Context {rc : runConstT} (resv : list (Z * Z)).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI)
    C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L => H.aresv_ok L resv)).
  #[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
  #[local] Abbreviation pin := (GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
  #[local] Abbreviation site := (AddrAUS.f_gz_look + 468).
  Lemma next D L R R1 st d st1 d1 lb lbl lbl1 fk ra sp tp fc fc1 lo B m m1 n alloc a :
    0 < D -> pre D GzReadP.GZLOOK_TICKS_S L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
    post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m1 lbl1 fc1 B R1 ->
    GzMallocCalleeSAU.malloc_resA n d lbl alloc a d1 lbl1 m1 ->
    pre D 3 L R1 m1 st1 d1 lb lbl1 fk (wz site) sp tp fc1 lo B /\ pin m1 tp.
  Proof.
    intros depth entry locale returned result.
    pose proof entry as [_ (_ & _ & _ & _ & _ & _ & _ & low & budget & _)].
    change (DState.d_alloc_n d + 4 < 2^31) in budget.
    eapply (GzipOpenAfterAU.next resv D GzReadP.GZLOOK_TICKS_S D 3); first [eassumption|solve [lia]|reflexivity|idtac].
    all: destruct alloc as [[b f]|]; [destruct result as (_ & _ & _ & _ & fresh & bytes & _ & _ & _ & -> & _)
      |destruct result as (_ & _ & ->)]; cbn [DState.d_cfg DState.d_sched32 DState.d_alloc_n DState.sd_t DState.sd_blocks DState.sd_alloc_n];
      try (rewrite ZliftBremsS.m32_small by lia); reflexivity || lia.
  Qed.

  Local Ltac covered := rewrite AInstanceFSAU.AI_SA_aci;apply GlobalShadowAU.covb_ok;vm_compute;reflexivity.
  Local Ltac law := first [solve [covered]|solve [split;covered]|solve [split;apply Z.leb_le;reflexivity]|solve [apply Z.leb_le;reflexivity]].
  Lemma allocate D L R st d lb lbl fk ret sp gp tp fc lo B self p want i old
      s2 s3 s4 s7 s8 s9 s10 ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F m u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 j :
    112 + AB.AMALLOC_STACK <= D -> 8 <= want <= 65536 ->
    pre D 3 L R m st d lb lbl fk (wz site) sp tp fc lo B ->
    In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lbl fk) ->
    LibBlkMapA.ab3_addr self=p -> 248 <= LibBlkMapA.ab3_size self ->
    Walk.glk_st_preAU p m R (bv_unsigned sp) lo (Walk.glk_savedAU j u11 u10 u9 u8 u7 u6 u5 u4 u3 u2 u1 u0 ret) ->
    rw_cells psegsAUS m (p+48) [C8 old] -> rw_cells psegsAUS m (p+44) [C4 (wz want)] ->
    Engine.implMDA R (Alloc.model resv (2*want) d) st
      (fun r st' R' ms' => exists mx, rw_cells psegsAUS mx (p+48) [C8 (wz i)]
        /\ munch [(p+48,p+56)] m mx /\ Walk.glk_st_postAU m mx (bv_unsigned sp) lo (Walk.glk_savedAU j u11 u10 u9 u8 u7 u6 u5 u4 u3 u2 u1 u0 ret)
        /\ Alloc.outcome (2*want) (wz site) (wz (bv_unsigned sp-112)) gp tp (wz p) (wz (p+136))
          s2 (wz (p+48)) s4 (wz (p+44)) (wz SHB) s7 s8 (wz (shadow_of p+6)) s10 (wz (shadow_of p+5)) F fc L R mx d lb lbl fk lo B r st' R' ms')
      (Walk.glk_msAU (AddrAUS.f_gz_look+420) p s2 s3 s4 (wz (p+44)) s7 s8 s9 s10 (wz (shadow_of p+5))
        ra gp tp t0 t1 t2 (wz i) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m (bv_unsigned sp)).
  Proof.
    intros depth range entry listed base cap handle oldcell wantcell.
    pose proof entry as [(heap & _ & _ & _ & spb & sys & _ & _ & page & _) (_ & _ & _ & _ & upper & _)].
    destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & space).
    destruct (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap listed) as (low & _ & high).
    change (0 <= LibBlkMapA.ab3_addr self) in low.
    change (LibBlkMapA.ab3_addr self + LibBlkMapA.ab3_size self <= ATOP) in high.
    unfold GzCallAU.GZA_PAGE in page. pose proof (@ATOP_lo rc). set (q:=bv_unsigned sp-112).
    assert (wordq : bv_unsigned (wz q)=q) by (apply unsigned_lit;unfold q,AB.AMALLOC_STACK in *;lia).
    assert (wordp : bv_unsigned (wz p)=p) by (apply unsigned_lit;lia).
    assert (even : bv_unsigned (wz site) mod 2=0) by reflexivity.
    apply BufferContractAU.implMDA_prefix37. eapply evtF_mono.
    { eapply Walk.gz_look_malloc1_ret_walkAU;first [eassumption|lia]. }
    intros ms' (v1 & mx & -> & ptr & changed & kept). pose proof kept as (saved & inv & below & writable).
    assert (stackx : stk psegsAUS mx lo (bv_unsigned sp)).
    { eapply stk_transport_disjoint; [exact stack|exact changed|exact writable|cbn [disjoint_from];lia]. }
    assert (callee : pre AB.AMALLOC_STACK 1 L R mx st d lb lbl fk (wz site) (wz q) tp fc lo B).
    { apply (@GzDpostSeqAU.gz_call_pre_push_wA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi (H.AHEAP AI)
       C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA
       C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L => H.aresv_ok L resv)
       ltac:(apply C.gzc_aheap_wrA;try law) ltac:(apply C.gzc_rauxv_wrA;try law)
       ltac:(apply C.gzc_sched_wrA;try law) ltac:(apply C.gzc_rt_wrA;try law)
       ltac:(apply C.gzc_glob_wrA;try law) (C.gzc_stksh_wrA AI) ltac:(apply C.gzc_locale_wrA;try law)
       C.gzc_sys_pre_lawA C.gzc_errno_cell_lawA ltac:(apply C.gzc_sys_wrA;try law)
       ltac:(apply C.gzc_errno_wrA;try law) C.gzc_sys_nextA C.gzc_errno_nextA C.gzc_sys_pushA C.gzc_errno_pushA
       D 3 AB.AMALLOC_STACK 1 L R m mx st d lb lbl fk (wz site) (wz site) sp tp fc q lo B
       (fun _=>True) [(p+48,p+56)] entry); first [exact even|exact changed|exact writable|exact inv|exact stackx|idtac].
      - unfold AB.AMALLOC_STACK;lia.
      - unfold q;lia.
      - unfold q;lia.
      - unfold q,AB.AMALLOC_STACK in *;lia.
      - unfold q. replace (bv_unsigned sp-(bv_unsigned sp-112)) with 112 by ring. reflexivity.
      - lia.
      - constructor;[right;split;[exists self;cbn [fst snd];split;[exact listed|lia]|tauto]|constructor]. }
    unfold Walk.glk_msAUr, Walk.glk_msAU. change (bv_unsigned sp + -112) with q.
    eapply EK.implMDA_mono.
    - replace (wz q) with (wz (bv_unsigned (wz q)-0)) at 1 by (rewrite wordq; f_equal;lia).
      eapply (Alloc.pushed resv (2*want) 0 AB.AMALLOC_STACK 1 L R st d lb lbl fk lo B site (wz site)).
      all: first [exact callee|exact inv|apply munch_refl|apply wmono_refl|reflexivity|discriminate
       |solve [split;[apply Z.leb_le|apply Z.ltb_lt];reflexivity]|solve [rewrite ?wordq,?wordp;unfold q,AB.AMALLOC_STACK,AB.AREQMAX in *;lia]|idtac].
      + rewrite wordq,Z.sub_0_r. exact below.
      + exists []. rewrite wordq,wordp,Z.sub_0_r. split;[apply AB.uc_stop;unfold q,AB.AMALLOC_STACK in *;lia|].
        split;[cbn;lia|]. destruct entry as [_ (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & rows & _)].
        apply (ArmStmtSAU.atraces_inA L _ rows). unfold ArmStmtSAU.ATRACES_A. repeat first [left;reflexivity|right].
    - intros r st' R' state proof. rewrite wordq,Z.sub_0_r in proof. exists mx. exact (conj ptr (conj changed (conj kept proof))).
  Qed.
End Second.

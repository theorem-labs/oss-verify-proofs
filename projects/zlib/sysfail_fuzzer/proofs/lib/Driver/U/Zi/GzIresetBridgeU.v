(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap LibBlkMapKeep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP SysCellsP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU SchedRepSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg RMallocRep RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres ZiStmtDU ZiStmt2DU ZiStmt2DUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiResetCurWU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzFreeCalleeSU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma blk_removes_incl : forall (fr : list N) (bl : list (N * (bptr * Z))) x,
  In x (fold_right ZHooksD.blk_remove bl fr) -> In x bl.
Proof.
  induction fr as [|b fr IH]; intros bl x Hx; [exact Hx|]. cbn [fold_right] in Hx.
  apply (IH bl x). exact (GzFreeCalleeSU.blk_remove_inclU b _ x Hx).
Qed.

Lemma blk_removes_nodup : forall (fr : list N) (bl : list (N * (bptr * Z))),
  List.NoDup (map fst bl) -> List.NoDup (map fst (fold_right ZHooksD.blk_remove bl fr)).
Proof.
  induction fr as [|b fr IH]; intros bl ND; [exact ND|]. cbn [fold_right].
  rewrite <- LibBlkMap.brem_remove. apply LibBlkMap.NoDup_brem. exact (IH bl ND).
Qed.

Lemma nodup_app_disj : forall (l l' : list N), List.NoDup l -> List.NoDup l' -> (forall x, In x l -> ~ In x l') ->
  List.NoDup (l ++ l').
Proof.
  induction l as [|a l IH]; intros l' N1 N2 DJ; [exact N2|]. cbn [app].
  apply NoDup_cons_iff in N1. destruct N1 as [NI N1]. constructor.
  - intros Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [exact (NI Hin)| exact (DJ a (or_introl eq_refl) Hin)].
  - apply IH; [exact N1| exact N2|]. intros x Hx. apply DJ. right. exact Hx.
Qed.

 
Lemma errno_ratpU : bv_unsigned (Z_to_bv 64 RMallocRep.RATP) + (-164) = RMallocRep.RERRNO.
Proof. vm_compute. reflexivity. Qed.

Section IresetBridge.
  Context {rc : runConstT}.

  Lemma ireset_pre_bridgeU :
    forall (D : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word) (fc : bv 32) (lo B : Z),
      ZiStmtDU.ZI_STACK_U - 128 <= D ->
      @GzCallP.gz_call_pre rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
         GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
         D 0 m st d LB LBL ra sp tp fc lo B ->
      ZiResetCurWU.zi_hook_pre_cW d st LB LBL m (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d))) ra sp tp fc lo B
      /\ Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried.
  Proof.
    intros D m st d LB LBL ra sp tp fc lo B HD [Hdpre Hxpre].
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS).
    subst tp. split; [|exact HBRK].
    assert (ERR : rw_cells DUSImg.psegsUS m RMallocRep.RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))]).
    { rewrite <- errno_ratpU. exact HERR. }
    assert (LOSP : lo + (ZiStmtDU.ZI_STACK_U - 128) <= bv_unsigned sp) by (clear - HLOD HD; lia).
    assert (TK : DState.d_alloc_n d < 2^31) by (clear - HANT; lia).
    exact (conj HR0 (conj HL0 (conj HSCH (conj ERR (conj HAUX (conj HMI (conj HSTK (conj HATL (conj LOSP (conj HSPB
            (conj HB47 (conj HSP16 (conj eq_refl (conj HRA (conj HFRM (conj HS32 (conj HAN0 (conj TK (conj HCFG HIDS))))))))))))))))))).
  Qed.

  Lemma ireset_post_bridgeU :
    forall (D : Z) (X : Z -> Prop) (d d' : DS) (st st' : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (lo B rcv : Z)
           (P : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop) (ms' : machine_state),
      @GzCallP.gz_call_pre rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
         GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
         D 0 m st d LB LBL ra sp tp fc lo B ->
      DslZlibS.zt_errno (DState.d_t d') = DslZlibS.zt_errno (DState.d_t d) ->
      DslZlibS.zt_sys (DState.d_t d') = DslZlibS.zt_sys (DState.d_t d) ->
      DState.d_sched32 d' = DState.d_sched32 d ->
       
      (forall a, X a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
       
      (forall m' L' nb fr, P m' L' nb fr -> forall b k, In b fr -> LibBlkMap.bmap (DState.d_blocks d) LBL b = Some k ->
         forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a) ->
      ZiStmt2DUE.zi_hook_post_e X d st LB LBL m (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))
         ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B rcv d' st' P ms' ->
      exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (nb : list (N * (bptr * Z))) (fr : list N) (LBL'' : list block),
        ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7
                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                 F' (ret_pc ra) fc' None m' (seg_rom GzCallConcU.gzc_psegsU)
        /\ @GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
             GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
             sp tp LB LBL X lo m st' d' m' LBL'' fc' B
        /\ P m' (LibBlkMap.bmap (DState.d_blocks d') LBL'') nb fr.
  Proof.
    intros D X d d' st st' LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B rcv P ms'
           PRE EE ES E32 XIN FRX POST.
    destruct PRE as [Hdpre Hxpre].
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS).
    subst tp.
    unfold ZiStmt2DUE.zi_hook_post_e in POST.
    destruct POST as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & FR' & fc' & m' & nb & NL
                      & fr & LBL' & Ems & BRK' & FRM' & RCV & ED' & TK' & NBI & NBD & LNB & LBR & FRm & RH' & SO & SCH'
                      & MI' & ST' & ERR' & AUX' & PRES & HP).
    exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', FR', fc', m', nb, fr, (NL ++ LBL').
    split; [exact Ems|]. split; [|exact HP].
     
    assert (EB : DState.d_blocks d' = nb ++ fold_right ZHooksD.blk_remove (DState.d_blocks d) fr).
    { clear - ED'. rewrite ED'. destruct d. reflexivity. }
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HR0) as NDI0.
     
    assert (LEAVE : forall k, In k LBL -> In k LBL' \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a)).
    { intros k Hk. destruct fr as [|b [|b2 fr2]]; cbv beta iota in FRm.
      - left. rewrite FRm. exact Hk.
      - destruct FRm as (blk & BMb & ELB).
        destruct (bptr_eqb (blk_id k) (blk_id blk)) eqn:Eid.
        + right. apply GzFreeCalleeSU.bptr_eqb_trueU in Eid.
          assert (Ek : k = blk).
          { apply (LibBlkMapKeep.NoDup_map_eq_in _ blk_id (LB ++ LBL) k blk NDI0);
              [apply in_or_app; right; exact Hk| | exact Eid].
            apply in_or_app. right. exact (LibBlkMap.bmap_In _ _ _ _ BMb). }
          subst k. intros a Ha. exact (FRX _ _ _ _ HP b blk (or_introl eq_refl) BMb a Ha).
        + left. rewrite ELB. apply GzFreeCalleeSU.In_lb_remove_keepU; [exact Hk|]. intros E. rewrite E in Eid.
          assert (Tb : bptr_eqb (blk_id blk) (blk_id blk) = true) by (apply GzFreeCalleeSU.bptr_eqb_trueU; reflexivity).
          rewrite Tb in Eid. discriminate Eid.
      - destruct FRm. }
    unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
    split.
    { split; [exact MI'|]. split; [exact ST'|]. split; [exact AUX'|]. split; [exact RH'|].
      split; [rewrite EB; exact (LibBlkMap.lbl_rel_app _ _ _ _ LNB LBR)|].
      split.
      {  
        unfold USpPres.rpres. intros a Ha Hcl Hx. apply PRES; [exact Ha| |intros HX; apply Hx; left; exact HX].
        destruct Hcl as [Hc|[Hc|(kb & Hkb & Hr)]]; [left; exact Hc| right; left; exact Hc|].
        right. right. apply in_app_or in Hkb. destruct Hkb as [Hkb|Hkb].
        - exists kb. split; [apply in_or_app; left; exact Hkb| exact Hr].
        - destruct (LEAVE kb Hkb) as [Hk'|HXk].
          + exists kb. split; [apply in_or_app; right; exact Hk'| exact Hr].
          + exfalso. apply Hx. left. exact (HXk a Hr). }
      split.
      {  
        rewrite ES.
        refine (SysCellsP.sys_cells_magree _ _
                  (fun a => RMalloc_iface.rclient_addr (LB ++ LBL') (bv_unsigned sp) a /\ ~ X a) m m' _ _ _ HSYS).
        - intros a Ha [Hc Hx]. exact (PRES a Ha Hc Hx).
        - intros a Ha. split.
          + right. left. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha. split; [clear - Ha; lia|].
            unfold RMalloc_iface.ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RSSP_GUARD,
              RMallocRep.RGOT_SSP. clear - Ha; lia.
          + intros HXa. apply (GzCallConcU.gzc_heap_apart_xsysU st (LB ++ LBL) m a HR0 (XIN a HXa)). left. exact Ha. }
      split.
      {  
        rewrite EE, errno_ratpU. exact ERR'. }
      split; [exact SCH'|].
      intros k Hk. destruct (LEAVE k Hk) as [H|H]; [left; apply in_or_app; right; exact H| right; exact H]. }
    split; [exact (conj FRM' BRK')|].
    assert (NDB : List.NoDup (map fst (DState.d_blocks d'))).
    { rewrite EB, map_app. apply nodup_app_disj; [exact NBD| exact (blk_removes_nodup fr _ HND)|].
      intros x Hx Hx'. apply in_map_iff in Hx'. destruct Hx' as ([x' pq] & Ex & Hin). cbn [fst] in Ex. subst x'.
      pose proof (blk_removes_incl fr _ _ Hin) as Hin0.
      destruct HIDS as [HID1 _]. rewrite Forall_forall in HID1. specialize (HID1 _ Hin0). cbn [fst] in HID1.
      specialize (NBI x Hx). clear - NBI HID1; lia. }
    split; [exact NDB|].
    unfold GzCallP.gz_ids_ok. split; [|exact NDB].
    rewrite EB. apply Forall_app. split.
    - rewrite Forall_forall. intros [x pq] Hx. cbn [fst].
      assert (Hm : In x (map fst nb)) by (change x with (fst (x, pq)); apply in_map; exact Hx).
      specialize (NBI x Hm). clear - NBI; lia.
    - rewrite Forall_forall. intros y Hy. pose proof (blk_removes_incl fr _ _ Hy) as Hy0.
      destruct HIDS as [HID1 _]. rewrite Forall_forall in HID1. specialize (HID1 _ Hy0). clear - HID1 TK'; lia.
  Qed.
End IresetBridge.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzZrC0 AddrPS RMalloc_iface RMallocRep
  RMallocTree SchedRepS TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres ZiStmtDP ZiStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiStmtZcE ZiStmtHkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma nodup_app_d : forall (l1 l2 : list N), List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> ~ In x l2) ->
  List.NoDup (l1 ++ l2).
Proof.
  induction l1 as [|x l1 IH]; intros l2 N1 N2 H; cbn [app]; [exact N2|].
  inversion N1 as [|x' l1' NI N1']; subst.
  constructor.
  - intros Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [exact (NI Hin)| exact (H x (or_introl eq_refl) Hin)].
  - apply IH; [exact N1'| exact N2| intros y Hy; apply H; right; exact Hy].
Qed.

Section GzDcZ.
  Context {rc : runConstT}.

   
  Lemma errno_slot_eq : bv_unsigned (Z_to_bv 64 RMallocRep.RATP) + -164 = RMallocRep.RERRNO.
  Proof.
    rewrite unsigned_lit by (unfold RMallocRep.RATP; lia). unfold RMallocRep.RATP, RMallocRep.RERRNO. lia.
  Qed.

   
  Lemma sys_win_client : forall (LBx : list block) (SPx a : Z),
    TrampSysStmt.PLAN_TAB AddrPS.d_fabsent <= a < TrampSysStmt.SYS_END AddrPS.d_fabsent ->
    RMalloc_iface.rclient_addr LBx SPx a.
  Proof.
    intros LBx SPx a Ha. right; left.
    unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha.
    unfold RMalloc_iface.ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RSSP_GUARD,
      RMallocRep.RGOT_SSP.
    lia.
  Qed.

   
  Lemma zi_pre_of_gz : forall (D T : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z),
    GzZrC0.ZCPRE D T m st d LB LBL ra sp tp fc lo B -> ZiStmtDP.ZI_STACK_P <= D -> ZiStmt2DP.ZI2_TICKS <= T ->
    ZiStmt2DP.zi_hook_pre d st LB LBL m (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d))) ra sp tp fc lo B
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
       <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried.
  Proof.
    intros D T m st d LB LBL ra sp tp fc lo B [DP XP] HD HT.
    destruct DP as (RH & LR & ND & RA & HSB & SP & EP & SR & HAT & CB).
    destruct XP as (Etp & S16 & Ra & F0 & B47 & PR & LOC & S32 & A0 & AT & CF & IDS).
    destruct SP as (SC & STK & LOD & MI & SAP & TP164).
    destruct EP as (EC & EAP & ESY).
    split; [|exact CB].
    unfold ZiStmt2DP.zi_hook_pre.
    subst tp. rewrite errno_slot_eq in EC.
    split; [exact RH|]. split; [exact LR|]. split; [exact SR|]. split; [exact EC|].
    split; [exact RA|]. split; [exact MI|]. split; [exact STK|]. split; [exact HAT|].
    split; [lia|]. split; [exact HSB|]. split; [exact B47|]. split; [exact S16|]. split; [reflexivity|].
    split; [exact Ra|]. split; [exact F0|]. split; [exact S32|]. split; [exact A0|]. split; [lia|].
    split; [exact CF| exact IDS].
  Qed.

   
  Lemma gz_post_of_zi : forall (D T : Z) (X X' : Z -> Prop) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (lo B rcv : Z) (d' : DS) (st' : PState)
      (P : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop) (ms' : machine_state),
    GzZrC0.ZCPRE D T m st d LB LBL ra sp tp fc lo B ->
    (forall a, X a -> X' a) ->
    (forall a, TrampSysStmt.PLAN_TAB AddrPS.d_fabsent <= a < TrampSysStmt.SYS_END AddrPS.d_fabsent -> ~ X a) ->
    (forall m' L' nb fr, P m' L' nb fr -> fr = []) ->
    ZiStmtZcE.zi_hook_postE X d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B rcv d' st' P ms' ->
    exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (nb : list (N * (bptr * Z))) (NL : list block),
      ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3' t4' t5' t6')
               FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
      /\ GzCallP.gz_call_post GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
           GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
           sp tp LB LBL X' lo m st' d' m' (NL ++ LBL) fc' B
      /\ GzCallP.gz_lkeep GzCallConcP.gzc_bmap d d' LBL (NL ++ LBL)
      /\ DState.d_blocks d' = nb ++ DState.d_blocks d
      /\ DState.d_sched32 d' = DState.d_sched32 d /\ DState.d_cfg d' = DState.d_cfg d
      /\ DslZlibS.zt_sys (DState.d_t d') = DslZlibS.zt_sys (DState.d_t d)
      /\ (DslZlibS.zt_errno (DState.d_t d') = DslZlibS.zt_errno (DState.d_t d)
          \/ DslZlibS.zt_errno (DState.d_t d') = DslZlibS.ENOMEM)
      /\ DState.d_alloc_n d <= DState.d_alloc_n d' <= DState.d_alloc_n d + ZiStmt2DP.ZI2_TICKS
      /\ (forall b, In b (map fst nb) -> DState.d_alloc_n d <= Z.of_N b < DState.d_alloc_n d')
      /\ List.NoDup (map fst nb) /\ LibBlkMap.lbl_rel nb NL
      /\ P m' (LibBlkMap.bmap (DState.d_blocks d') (NL ++ LBL)) nb [].
  Proof.
    intros D T X X' d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B rcv d' st' P ms'
      PRE HXX NXS HFR POST.
    pose proof PRE as [DP XP].
    destruct DP as (RH & LR & ND & RA & HSB & SP & EP & SR & HAT & CB).
    destruct XP as (Etp & S16 & Ra & F0 & B47 & PR & LOC & S32 & A0 & AT & CF & IDS).
    destruct SP as (SC & STK & LOD & MI & SAP & TP164).
    destruct POST as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & FR' & fc' & m' & nb & NL &
                      fr & LBL' & Ems & CB' & F0' & RCV & Ed & EE & AN & NBR & NDNB & LRNB & LRold & FRM & RH' & SO & AEF &
                      MI' & STK' & ERR' & RA' & RP & HP).
    pose proof (HFR _ _ _ _ HP) as Efr. subst fr. cbn [fold_right] in LRold. cbn in FRM. subst LBL'.
    assert (EB : DState.d_blocks d' = nb ++ DState.d_blocks d) by (rewrite Ed at 1; reflexivity).
    assert (ESC : DState.d_sched32 d' = DState.d_sched32 d) by (rewrite Ed at 1; reflexivity).
    assert (ECF : DState.d_cfg d' = DState.d_cfg d) by (rewrite Ed at 1; reflexivity).
    assert (ES : DslZlibS.zt_sys (DState.d_t d') = DslZlibS.zt_sys (DState.d_t d)) by (rewrite Ed at 1; reflexivity).
    destruct IDS as (IDL & IDN).
    assert (NDn : List.NoDup (map fst (DState.d_blocks d'))).
    { rewrite EB, map_app. apply nodup_app_d; [exact NDNB| exact ND|].
      intros x Hx Hy. pose proof (NBR x Hx) as (Lx & _).
      apply in_map_iff in Hy. destruct Hy as (y & Ey & Hy).
      rewrite Forall_forall in IDL. pose proof (IDL y Hy) as Ly. rewrite Ey in Ly. lia. }
    exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', FR', fc', m', nb, NL.
    split; [exact Ems|].
    split.
    { split; [|split; [exact (conj F0' CB')| split; [exact NDn|]]].
      -  
        split; [exact MI'|]. split; [exact STK'|]. split; [exact RA'|]. split; [exact RH'|].
        split; [rewrite EB; exact (LibBlkMap.lbl_rel_app nb NL (DState.d_blocks d) LBL LRNB LRold)|].
        split.
        { apply (PSpPres.rpres_weaken (LB ++ LBL) (LB ++ LBL) (bv_unsigned sp) (bv_unsigned sp) X _ m m' RP
                   (Z.le_refl _) (fun b H => H)).
          intros a Ha. left. exact (HXX a Ha). }
        split.
        { rewrite ES.
          eapply (SysCellsP.sys_cells_magree psegsS AddrPS.d_fabsent
                    (fun a => TrampSysStmt.PLAN_TAB AddrPS.d_fabsent <= a < TrampSysStmt.SYS_END AddrPS.d_fabsent) m m');
            [| intros a Ha; exact Ha| exact SC].
          intros a Ha Hw. apply RP; [exact Ha| apply sys_win_client; exact Hw| apply NXS; exact Hw]. }
        split; [subst tp; rewrite errno_slot_eq; exact ERR'|].
        split; [exact AEF|].
        intros k Hk. left. apply in_or_app. right. exact Hk.
      -  
        split.
        + rewrite EB. apply Forall_app. split.
          * rewrite Forall_forall. intros x Hx. exact (proj2 (NBR (fst x) (in_map fst nb x Hx))).
          * eapply Forall_impl; [| exact IDL]. intros x Hx. cbv beta in Hx. lia.
        + exact NDn. }
    split.
    { intros x e k L1 L2 BM. apply in_or_app. right. exact (LibBlkMap.bmap_In _ _ _ _ BM). }
    split; [exact EB|]. split; [exact ESC|]. split; [exact ECF|]. split; [exact ES|]. split; [exact EE|].
    split; [exact AN|]. split; [exact NBR|]. split; [exact NDNB|]. split; [exact LRNB|]. exact HP.
  Qed.

  

  Lemma zi_win_sys : forall (HA : Z -> option Z) (L : N -> option block) (stx : PState) (LBx : list block) (mx : mem)
      (pv : Z) (ist : InflateState.inflate_state) (outp ocap : Z) (hd : GzHeader.gz_header) (a : Z),
    RMalloc_iface.RHEAP stx LBx mx -> (forall b k, L b = Some k -> In k LBx) ->
    (pv + ZiStmtDP.ZSTRM_SIZE' <= AddrPS.img_lo \/ AddrPS.img_hi <= pv) ->
    (outp + ocap <= AddrPS.img_lo \/ AddrPS.img_hi <= outp) ->
    TrampSysStmt.PLAN_TAB AddrPS.d_fabsent <= a < TrampSysStmt.SYS_END AddrPS.d_fabsent ->
    ~ ZiStmtHkP.zi2X_h (fun _ _ _ _ => False) ZiStmtHkP.HI_ZC L HA pv ist outp ocap 0 hd a.
  Proof.
    intros HA L stx LBx mx pv ist outp ocap hd a RH HL HPV HOUT Ha.
    unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha.
    unfold ZiStmtHkP.zi2X_h. intros [H|[H|[H|[H|H]]]].
    - unfold LibRepP.fp_strm in H. change (Z.of_N _) with 112 in H. unfold ZiStmtDP.ZSTRM_SIZE' in HPV. lia.
    - destruct H as (b & k & _ & Lb & Hk).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ k RH (HL b k Lb)) as (_ & _ & _ & _ & R5). lia.
    - lia.
    - destruct H as [H _]. exact (H eq_refl).
    - cbn [ZiStmtHkP.hi_X ZiStmtHkP.HI_ZC] in H. unfold ZiStmtHkP.zc_X, PAEF_BLOCK in H. lia.
  Qed.

  

  Lemma gz_infl_post_map : forall (D T : Z) (X' : Z -> Prop) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (lo B : Z)
      (X : InflateState.inflate_state -> ZIface.ZRet -> GzHeader.gz_header -> Z -> Prop)
      (P : InflateState.inflate_state -> ZIface.ZRet -> GzHeader.gz_header ->
           mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop)
      (mdl : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PState
               (((InflateState.inflate_state * ZIface.ZRet) * GzHeader.gz_header) * DS)) (ms0 : machine_state),
    GzZrC0.ZCPRE D T m st d LB LBL ra sp tp fc lo B ->
    (forall i z h a, X i z h a -> X' a) ->
    (forall i z h a, TrampSysStmt.PLAN_TAB AddrPS.d_fabsent <= a < TrampSysStmt.SYS_END AddrPS.d_fabsent -> ~ X i z h a) ->
    (forall i z h m' L' nb fr, P i z h m' L' nb fr -> fr = []) ->
    implM psegsS mdl st
      (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
         ZiStmtZcE.zi_hook_postE (X ist' zr hd') d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B
           (ZIface.zr_rc zr) d' st' (P ist' zr hd') ms') ms0 ->
    implM psegsS mdl st
      (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
         exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                (nb : list (N * (bptr * Z))) (NL : list block),
           ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (ZIface.zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                         s7 s8 s9 s10 s11 t3' t4' t5' t6')
                    FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
           /\ GzCallP.gz_call_post GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
                GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
                sp tp LB LBL X' lo m st' d' m' (NL ++ LBL) fc' B
           /\ GzCallP.gz_lkeep GzCallConcP.gzc_bmap d d' LBL (NL ++ LBL)
           /\ DState.d_blocks d' = nb ++ DState.d_blocks d
           /\ DState.d_sched32 d' = DState.d_sched32 d /\ DState.d_cfg d' = DState.d_cfg d
           /\ DslZlibS.zt_sys (DState.d_t d') = DslZlibS.zt_sys (DState.d_t d)
           /\ (DslZlibS.zt_errno (DState.d_t d') = DslZlibS.zt_errno (DState.d_t d)
               \/ DslZlibS.zt_errno (DState.d_t d') = DslZlibS.ENOMEM)
           /\ DState.d_alloc_n d <= DState.d_alloc_n d' <= DState.d_alloc_n d + ZiStmt2DP.ZI2_TICKS
           /\ (forall b, In b (map fst nb) -> DState.d_alloc_n d <= Z.of_N b < DState.d_alloc_n d')
           /\ List.NoDup (map fst nb) /\ LibBlkMap.lbl_rel nb NL
           /\ P ist' zr hd' m' (LibBlkMap.bmap (DState.d_blocks d') (NL ++ LBL)) nb [])
      ms0.
  Proof.
    intros D T X' d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B X P mdl ms0 PRE HXX HXS HFR H.
    eapply implM_mono; [exact H|].
    intros [[[ist' zr] hd'] d'] st' ms' Hp.
    exact (gz_post_of_zi D T (X ist' zr hd') X' d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B
             (ZIface.zr_rc zr) d' st' (P ist' zr hd') ms' PRE (HXX ist' zr hd') (HXS ist' zr hd') (HFR ist' zr hd') Hp).
  Qed.
End GzDcZ.

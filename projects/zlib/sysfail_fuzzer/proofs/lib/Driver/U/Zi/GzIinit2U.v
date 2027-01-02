(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate Prog.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Exec Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_iface RMallocRep RMallocTree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP SysCellsP TrampSysStmt ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmtDU USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHookU ZcHkStmtIU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZcHkStmtI2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHookAgreeS GzReadCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 
Lemma iinit2_uniform : forall (zc : ZIface.ZCall) (wb : Z),
  ZHookAgreeS.zh_uniform (fun (G : Type) (hk : ZIface.zhooks G) => Inflate.inflateInit2_m InflateState.ivar_16 hk zc wb).
Proof.
  intros zc wb G1 G2 R h1 h2 HF.
  change (ZHookAgreeS.sm_fsim R (Inflate.inflateInit2_m InflateState.ivar_16 h1 zc wb)
                              (Inflate.inflateInit2_m InflateState.ivar_16 h2 zc wb)).
  unfold Inflate.inflateInit2_m, Inflate.inflateReset2. cbv zeta.
  repeat first
    [ progress cbv beta
    | apply ZHookAgreeS.sm_fsim_ret
    | apply ZHookAgreeS.sm_fsim_zalloc; exact HF
    | apply ZHookAgreeS.sm_fsim_zfree; exact HF
    | apply ZHookAgreeS.sm_fsim_bind; [| intros ?]
    | lazymatch goal with
      | |- ZHookAgreeS.sm_fsim _ (if ?c then _ else _) _ => destruct c
      | |- ZHookAgreeS.sm_fsim _ (match ?c with _ => _ end) _ => destruct c
      end ].
Qed.

 
Lemma iinit2_zliftS_of_zcU :
  forall (segs : list Segment) (garb : Z -> Z -> Z) (d : DS) (zc : ZIface.ZCall) (wb : Z) (st : PState)
         (Q : (option InflateState.inflate_state * ZIface.ZRet) * DS -> PState -> machine_state -> Prop)
         (ms : machine_state),
    implM segs (ZHooksS.zliftZC raw_malloc raw_free ZHooksD.req_zc garb
                  (fun hk => Inflate.inflateInit2_m InflateState.ivar_16 hk zc wb) d) st Q ms ->
    implM segs (ZHooksS.zliftS raw_malloc raw_free garb
                  (fun hk => Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z hk) zc wb) d) st Q ms.
Proof.
  intros segs garb d zc wb st Q ms H.
  destruct (Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) zc wb (ZHooksS.gs0 d))
    as [[a gs]|bs k|c|k] eqn:RS;
    [| unfold ZHooksS.zliftS; apply ZcLift.implMD_get_l; cbv beta; rewrite RS; apply DslMonad.implMD_unr ..].
  destruct (ZHookAgreeS.zhook_agree bptr _
              (fun (G : Type) (hk : ZIface.zhooks G) => Inflate.inflateInit2_m InflateState.ivar_16 hk zc wb)
              (iinit2_uniform zc wb) garb d a gs RS) as (gz & RD & L & T & SY & ER).
  exact (ZliftSKitP.zliftS_of_zc raw_malloc raw_free segs _ garb
           (fun (G : Type) (hk : ZIface.zhooks G) => Inflate.inflateInit2_m InflateState.ivar_16 hk zc wb)
           d a gz gs st Q ms RD RS L T SY ER H).
Qed.

 
 
 
Lemma blk_lookup_app_new : forall (nb bl : list (N * (bptr * Z))) (x : N), ~ In x (map fst nb) ->
  ZHooksD.blk_lookup x (nb ++ bl) = ZHooksD.blk_lookup x bl.
Proof.
  induction nb as [|[b pq] nb IH]; intros bl x Hn; [reflexivity|]. cbn [app ZHooksD.blk_lookup].
  destruct (N.eqb_spec b x) as [->|NE]; [exfalso; apply Hn; left; reflexivity|].
  apply IH. intros Hin. apply Hn. right. exact Hin.
Qed.

Lemma blk_lookup_old_none : forall (bl : list (N * (bptr * Z))) (x : N) (n : Z),
  Forall (fun e => Z.of_N (fst e) < n) bl -> n <= Z.of_N x -> ZHooksD.blk_lookup x bl = None.
Proof.
  induction bl as [|[b pq] bl IH]; intros x n HF Hx; [reflexivity|]. cbn [ZHooksD.blk_lookup].
  apply Forall_cons_iff in HF. destruct HF as [H1 HF]. cbn [fst] in H1.
  destruct (N.eqb_spec b x) as [->|NE]; [lia|]. exact (IH x n HF Hx).
Qed.

Lemma bmap_app_hit : forall (nb : list (N * (bptr * Z))) (NL : list block) (bl : list (N * (bptr * Z)))
    (LBL : list block) (b : N),
  LibBlkMap.lbl_rel nb NL -> In b (map fst nb) ->
  exists k, LibBlkMap.bmap (nb ++ bl) (NL ++ LBL) b = Some k /\ In k NL.
Proof.
  induction nb as [|[i [p n]] nb IH]; intros [|blk NL] bl LBL b Hr Hin; cbn in Hr; try contradiction;
    try (destruct Hin; fail).
  cbn [app LibBlkMap.bmap]. destruct (N.eqb_spec i b) as [->|NE].
  - exists blk. split; [reflexivity| left; reflexivity].
  - destruct Hin as [E|Hin]; [cbn in E; congruence|].
    destruct (IH NL bl LBL b (proj2 (proj2 Hr)) Hin) as (k & Hk & Ik). exists k. split; [exact Hk| right; exact Ik].
Qed.

Lemma bmap_some_in : forall bl LBL b k, LibBlkMap.bmap bl LBL b = Some k -> In b (map fst bl).
Proof.
  induction bl as [|[b' pn] bl IH]; intros [|blk LBL] b k H; cbn in H; try discriminate H.
  destruct (N.eqb_spec b' b) as [->|NE]; [left; reflexivity| right; eapply IH; exact H].
Qed.

Lemma nodup_app_disj : forall (l l' : list N), List.NoDup l -> List.NoDup l' -> (forall x, In x l -> ~ In x l') ->
  List.NoDup (l ++ l').
Proof.
  induction l as [|a l IH]; intros l' N1 N2 DJ; [exact N2|]. cbn [app].
  apply NoDup_cons_iff in N1. destruct N1 as [NI N1]. constructor.
  - intros Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [exact (NI Hin)| exact (DJ a (or_introl eq_refl) Hin)].
  - apply IH; [exact N1| exact N2|]. intros x Hx. apply DJ. right. exact Hx.
Qed.

Lemma dd_fields : forall (d : DS) (t : DslZlibS.zt) (bl : list (N * (bptr * Z))) (n : Z),
  d_t (sd_alloc_n (sd_blocks (sd_t d t) bl) n) = t /\ d_blocks (sd_alloc_n (sd_blocks (sd_t d t) bl) n) = bl
  /\ d_sched32 (sd_alloc_n (sd_blocks (sd_t d t) bl) n) = d_sched32 d
  /\ d_cfg (sd_alloc_n (sd_blocks (sd_t d t) bl) n) = d_cfg d.
Proof. intros [] t bl n. repeat split; reflexivity. Qed.

Lemma zt_sys_set_errno : forall (t : DslZlibS.zt) (e : Z), DslZlibS.zt_sys (DslZlibS.zt_set_errno t e) = DslZlibS.zt_sys t.
Proof. intros [] e. reflexivity. Qed.

Lemma gz_inf_blks_eq : forall st, gz_inf_blks st = inf_blks st.
Proof. intros st. unfold gz_inf_blks, inf_blks. destruct (is_window_blk st); reflexivity. Qed.

 
Lemma errno_ratpU : bv_unsigned (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) + (-164) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RERRNO.
Proof. vm_compute. reflexivity. Qed.

Section Iinit2U.
  Context {rc : runConstT}.
   
  Hypothesis ZI2 : @ZcHkStmtI2U.inflateInit2_zcU rc.

  Theorem iinit2_gz_spec_zSU : forall D, ZiStmtDU.ZI_STACK_U <= D ->
    @GzReadCalleeS.iinit2_gz_spec_zS_stmt rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
      GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
      AddrUS.f_inflateInit2_ AddrUS.a_gz_look_1 D 1.
  Proof.
    intros D HD. unfold GzReadCalleeS.iinit2_gz_spec_zS_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d
           LB LBL pv junk1 junk2 lo B A0 A1 A2 A3 CELLS PV8 SIL PRE.
    destruct PRE as [Hdpre Hxpre].
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS).
    subst tp.
     
    destruct SIL as (k & Hk & K1 & K2 & _).
    assert (HkL : In k (LB ++ LBL)) by (apply in_or_app; right; exact Hk).
    destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k HR0 HkL) as (KB1 & KB2 & KB3).
    pose proof (GzCallConcU.gzc_rheap_posU st (LB ++ LBL) m k HR0 HkL) as KP.
    assert (AB : ATOP <= B) by (destruct HAUX as (av & vs & r & rnd & _ & _ & _ & HAB & _); exact HAB).
    unfold GzReadCalleeS.ZSTRM_SIZE_R in K2.
     
    assert (EA0 : a0 = Z_to_bv 64 pv) by (rewrite <- A0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (EA1 : a1 = Z_to_bv 64 ZcHkStmtI2U.GZ_WBITS)
      by (unfold ZcHkStmtI2U.GZ_WBITS; unfold GzReadCalleeS.GZ_WBITS_R in A1; rewrite <- A1; symmetry;
          apply Z_to_bv_bv_unsigned).
    assert (EA2 : a2 = Z_to_bv 64 ZiStmtDU.U_ZLIB_VERSION_STR')
      by (unfold ZiStmtDU.U_ZLIB_VERSION_STR'; rewrite <- A2; symmetry; apply Z_to_bv_bv_unsigned).
    assert (EA3 : a3 = Z_to_bv 64 ZiStmtDU.ZSTRM_SIZE')
      by (unfold ZiStmtDU.ZSTRM_SIZE'; unfold GzReadCalleeS.ZSTRM_SIZE_R in A3; rewrite <- A3; symmetry;
          apply Z_to_bv_bv_unsigned).
    subst a0 a1 a2 a3.
     
    assert (ERR : rw_cells DUSImg.psegsUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))]).
    { rewrite <- errno_ratpU. exact HERR. }
    assert (LOSP : lo + ZiStmtDU.ZI_STACK_U <= bv_unsigned sp) by (clear - HLOD HD; lia).
    assert (PV0 : 0 < pv) by (clear - KP K1; lia).
    assert (PVB : (exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZiStmtDU.ZSTRM_SIZE' <= blk_addr b + blk_size b)
                  \/ (bv_unsigned sp <= pv /\ pv + ZiStmtDU.ZSTRM_SIZE' <= B)).
    { left. exists k. split; [exact HkL|]. split; [exact K1|]. unfold ZiStmtDU.ZSTRM_SIZE'. exact K2. }
    assert (PAB : pv + ZiStmtDU.ZSTRM_SIZE' <= B) by (unfold ZiStmtDU.ZSTRM_SIZE'; clear - K2 KB3 AB; lia).
    pose proof (ZI2 d st LB LBL (fun _ => None) m ra sp gp (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) t0 t1 t2 s0 s1 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B pv
                  (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d))) junk1 junk2
                  HR0 HL0 HSCH ERR eq_refl HBRK HAUX HMI HPRE HSTK HATL LOSP HSPB HB47 HSP16 eq_refl HRA HFRM HS32
                  HAN0 HANT HCFG HIDS CELLS PV8 PV0 PVB PAB) as HZ.
     
    apply iinit2_zliftS_of_zcU.
    eapply implM_mono; [exact HZ|].
    intros [[os zr] d'] st' ms' HP. cbv beta iota in HP.
    destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m'
                    & nb & NL & EMS & FRM' & ED' & ERRD & TK' & NBI & NBD & LNB & RH' & BRK' & SO & AEF' & MI' & STK'
                    & ERR' & AUX' & RP & WR & RCR & OSM).
     
    pose proof (dd_fields d (DslZlibS.zt_set_errno (DState.d_t d) (DslZlibS.zt_errno (DState.d_t d')))
                  (nb ++ DState.d_blocks d) (DState.d_alloc_n d')) as (FT & FB & FS & FC).
    rewrite <- ED' in FT, FB, FS, FC.
    assert (ZS : DslZlibS.zt_sys (DState.d_t d') = DslZlibS.zt_sys (DState.d_t d))
      by (rewrite FT; apply zt_sys_set_errno).
    assert (OLD : forall x, In x (map fst (DState.d_blocks d)) -> Z.of_N x < DState.d_alloc_n d).
    { intros x Hx. apply in_map_iff in Hx. destruct Hx as ([x' pq] & Ex & Hin). cbn [fst] in Ex. subst x'.
      destruct HIDS as [HID1 _]. rewrite Forall_forall in HID1. exact (HID1 _ Hin). }
    assert (NEWNOT : forall x, In x (map fst (DState.d_blocks d)) -> ~ In x (map fst nb)).
    { intros x Hx Hn. pose proof (OLD x Hx) as O. pose proof (NBI x Hn) as Nx. clear - O Nx. lia. }
    assert (NDB : List.NoDup (map fst (DState.d_blocks d'))).
    { rewrite FB, map_app. apply nodup_app_disj; [exact NBD| exact HND|]. intros x Hx Hx'. exact (NEWNOT x Hx' Hx). }
     
    unfold GzReadCalleeS.callee_postR. cbv beta iota.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m', (NL ++ LBL).
    split; [exact EMS|].
    split.
    {  
      unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
      refine (conj (conj MI' (conj STK' (conj AUX' (conj RH' (conj _ (conj _ (conj _ (conj _ (conj AEF' _)))))))))
                   (conj (conj FRM' BRK') (conj NDB _))).
      -  
        rewrite FB. exact (LibBlkMap.lbl_rel_app _ _ _ _ LNB HL0).
      -  
        apply (GzCallConcU.gzc_rpres_weakenU (LB ++ LBL) (LB ++ LBL) (bv_unsigned sp) (bv_unsigned sp)
                 (ZcHkStmtIU.ziicX pv) _ m m' RP); [apply Z.le_refl| intros b Hb; exact Hb|].
        intros a Ha. unfold ZcHkStmtIU.ziicX, ZcHookU.zc_X, ZiStmtDU.ZSTRM_SIZE' in Ha. destruct Ha as [Ha|Ha].
        + left. unfold GzReadCalleeS.ZSTRM_SIZE_R. exact Ha.
        + right. right. right. left. unfold DUSImg.PAEF_BLOCK in Ha |- *. clear - Ha. lia.
      -  
        rewrite ZS.
        refine (SysCellsP.sys_cells_magree _ _
                  (fun a => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr (LB ++ LBL) (bv_unsigned sp) a /\ ~ ZcHkStmtIU.ziicX pv a)
                  m m' _ _ _ HSYS).
        + intros a Ha [Hc Hx]. exact (RP a Ha Hc Hx).
        + intros a Ha. split.
          * right. left. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha. split; [clear - Ha; lia|].
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.ralloc_static, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RCTX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RERRNO,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP. clear - Ha; lia.
          * unfold ZcHkStmtIU.ziicX, ZcHookU.zc_X, ZiStmtDU.ZSTRM_SIZE'. intros [Hs|Hs].
            -- apply (GzCallConcU.gzc_heap_apart_xsysU st (LB ++ LBL) m a HR0).
               ++ exists k. split; [exact HkL| clear - Hs K1 K2; lia].
               ++ left. exact Ha.
            -- unfold DUSImg.PAEF_BLOCK in Hs. unfold TrampSysStmt.PLAN_TAB in Ha. clear - Hs Ha. lia.
      -  
        rewrite errno_ratpU. exact ERR'.
      -  
        intros k1 Hk1. left. apply in_or_app. right. exact Hk1.
      -  
        unfold GzCallP.gz_ids_ok. split; [|exact NDB].
        rewrite FB. apply Forall_app. split.
        + rewrite Forall_forall. intros [x pq] Hx. cbn [fst].
          assert (Hm : In x (map fst nb)) by (change x with (fst (x, pq)); apply in_map; exact Hx).
          pose proof (NBI x Hm) as Nx. clear - Nx. lia.
        + rewrite Forall_forall. intros [x pq] Hx. cbn [fst].
          assert (Hm : In x (map fst (DState.d_blocks d))) by (change x with (fst (x, pq)); apply in_map; exact Hx).
          pose proof (OLD x Hm) as Ox. unfold ZiStmtDU.ZI_TICKS in TK'. clear - Ox TK'. lia. }
     
    exists (map fst nb). split.
    { unfold GzReadCalleeS.granted_post.
      split; [apply NoDup_ListNoDup; exact NBD|].
      split; [unfold ZiStmtDU.ZI_TICKS in TK'; exact TK'|].
      split.
      { intros b Hb. split; [exact (NBI b Hb)|]. split.
        - apply (blk_lookup_old_none (DState.d_blocks d) b (DState.d_alloc_n d)); [exact (proj1 HIDS)|].
          exact (proj1 (NBI b Hb)).
        - destruct (bmap_app_hit nb NL (DState.d_blocks d) LBL b LNB Hb) as (k1 & Hk1 & Ik1).
          exists k1. rewrite FB. split; [exact Hk1| apply in_or_app; left; exact Ik1]. }
      split.
      { intros x Hx. rewrite FB. exact (blk_lookup_app_new nb (DState.d_blocks d) x Hx). }
      split; [intros k1 Hk1; apply in_or_app; right; exact Hk1|].
      split.
      { intros x k1 Hx. rewrite FB. rewrite (LibBlkMap.bmap_app_new nb NL (DState.d_blocks d) LBL x LNB); [exact Hx|].
        exact (NEWNOT x (bmap_some_in _ _ _ _ Hx)). }
      split; [exact FS| exact FC]. }
    split; [exact RCR|].
    destruct os as [ist|].
    - destruct OSM as (Hrc & PERM & SREP & HEAD0 & _).
      split; [exact Hrc|]. split; [rewrite gz_inf_blks_eq; exact PERM|]. split; [|exact HEAD0].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC. exists (fun _ => None). rewrite FB. exact SREP.
    - destruct OSM as (Hrc & Enb & _). split; [exact Hrc|]. subst nb. reflexivity.
  Qed.
End Iinit2U.

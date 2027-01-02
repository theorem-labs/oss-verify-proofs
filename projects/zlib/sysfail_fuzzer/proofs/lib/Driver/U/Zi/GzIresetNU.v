(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState InflateIeq Prog.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_iface RMalloc_ifaceP RMallocRep RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateSync InflateCarReq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DUE USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiResetZliftSP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiResetCurWU ZiResetZcWU GzIresetBridgeU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzFreeCalleeSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts ZiResetNoDenyS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadCalleeS GzReadCalleeNS GzCloseCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 
Lemma sd_fields : forall (d : DS) bl n,
  d_t (sd_alloc_n (sd_blocks d bl) n) = d_t d /\ d_sched32 (sd_alloc_n (sd_blocks d bl) n) = d_sched32 d.
Proof. intros [] bl n. split; reflexivity. Qed.

Lemma sd_alloc_same : forall (d : DS) bl, sd_alloc_n (sd_blocks d bl) (d_alloc_n d) = sd_blocks d bl.
Proof. intros [] bl. reflexivity. Qed.

Lemma dblocks_sb : forall (d : DS) bl, d_blocks (sd_blocks d bl) = bl.
Proof. intros [] bl. reflexivity. Qed.

Lemma dblocks_sas : forall (d : DS) bl n, d_blocks (sd_alloc_n (sd_blocks d bl) n) = bl.
Proof. intros [] bl n. reflexivity. Qed.

Lemma gz_inf_blks_eq : forall st, gz_inf_blks st = inf_blks st.
Proof. intros st. unfold gz_inf_blks, inf_blks. destruct (is_window_blk st); reflexivity. Qed.

Lemma fp_strm_iff : forall pv a, fp_strm pv a <-> pv <= a < pv + 112.
Proof. intros pv a. unfold fp_strm. change (Z.of_N _) with 112. reflexivity. Qed.

Lemma bmap_some_in : forall bl LBL b k, bmap bl LBL b = Some k -> In b (map fst bl).
Proof.
  induction bl as [|[b' pn] bl IH]; intros [|blk LBL] b k H; cbn in H; try discriminate H.
  destruct (N.eqb_spec b' b) as [->|NE]; [left; reflexivity| right; eapply IH; exact H].
Qed.

Lemma bmap_of_in : forall bl LBL k, lbl_rel bl LBL -> List.NoDup (map fst bl) -> In k LBL -> exists x, bmap bl LBL x = Some k.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk LBL] k Hr ND Hk; cbn in Hr; try contradiction; try (destruct Hk; fail).
  destruct Hk as [<-|Hk].
  - exists i. cbn. rewrite N.eqb_refl. reflexivity.
  - cbn [map fst] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI ND].
    destruct (IH LBL k (proj2 (proj2 Hr)) ND Hk) as [x Hx]. exists x. cbn.
    destruct (N.eqb_spec i x) as [->|NE]; [exfalso; apply NI; exact (bmap_some_in _ _ _ _ Hx)| exact Hx].
Qed.

 
Lemma xin_ireset : forall (LB LBL : list block) (bl : list (N * (bptr * Z))) (pv : Z) (k : block) (blks : list N),
  In k LBL -> blk_addr k <= pv -> pv + 112 <= blk_addr k + blk_size k ->
  forall a, fp_strm pv a \/ fp_blks (bmap bl LBL) blks a -> GzCallP.gz_in_blks (LB ++ LBL) a.
Proof.
  intros LB LBL bl pv k blks Hk K1 K2 a [F|(b & blk & Hb & Hm & Hr)].
  - exists k. split; [apply in_or_app; right; exact Hk|]. pose proof (proj1 (fp_strm_iff pv a) F) as F'. lia.
  - exists blk. split; [apply in_or_app; right; exact (bmap_In _ _ _ _ Hm)| exact Hr].
Qed.

 
Lemma frx_ireset : forall (bl : list (N * (bptr * Z))) (LBL : list block) (pv : Z) (ist ist' : inflate_state) (fr : list N)
    (k : block) (b : N),
  Permutation (inf_blks ist) (fr ++ inf_blks ist') -> In b fr -> bmap bl LBL b = Some k ->
  forall a, blk_addr k <= a < blk_addr k + blk_size k -> fp_strm pv a \/ fp_blks (bmap bl LBL) (inf_blks ist) a.
Proof.
  intros bl LBL pv ist ist' fr k b PERM Hb Hm a Ha. right. exists b, k. split; [|split; [exact Hm| exact Ha]].
  apply (Permutation_in _ (Permutation_sym PERM)). apply in_or_app. left. exact Hb.
Qed.

Section IresetNU.
  Context {rc : runConstT}.

   
   
   
  Lemma iresetH_run_tick : forall (req garb : Z -> Z -> Z) (s : inflate_state) (z : zstrm) (d : DS),
    exists a g, InflateSync.inflateResetH_m (hooksD req garb) s z (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
                  = Prog.MRet (a, g)
                /\ zg_tick g = d_alloc_n d.
  Proof.
    intros req garb s z d. unfold InflateSync.inflateResetH_m, InflateSync.inflateResetH.
    destruct (Inflate.inflateStateCheck s); [do 2 eexists; split; reflexivity|].
    destruct (negb (is_wbits s =? is_reqbits s)); [destruct (is_window_blk s)|]; do 2 eexists; split; reflexivity.
  Qed.

  Lemma zliftD_tick_post : forall {A} (segs : list Segment) (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A)
      (d : DS) (a : A) (g : zghost) (st : PState) (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
    m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    implM segs (zliftD raw_malloc raw_free req garb m d) st Q ms ->
    implM segs (zliftD raw_malloc raw_free req garb m d) st (fun r st' ms' => Q r st' ms' /\ d_alloc_n (snd r) = zg_tick g) ms.
  Proof.
    intros A segs req garb m d a g st Q ms E H.
    apply (proj1 (ZcLift.zliftD_unfold segs raw_malloc raw_free req garb m d a g st Q ms E)) in H.
    apply (proj2 (ZcLift.zliftD_unfold segs raw_malloc raw_free req garb m d a g st _ ms E)).
    eapply ZcLift.implMD_bind_contP; [apply ZcLift.replayD_leaves| exact H|].
    intros u D' s' ms' _ H'.
    apply ZcLift.implMD_modify_r in H'. apply ZcLift.implMD_modify_l.
    assert (HE : evt segs (Q (a, sd_alloc_n D' (zg_tick g)) s') ms') by exact H'.
    apply implM_ret. eapply evt_mono; [exact HE|]. intros ms1 H1. split; [exact H1| reflexivity].
  Qed.

   
   
   
  Lemma hook_post_keep : forall (X : Z -> Prop) (d : DS) (st : PState) (LB LBL : list block) (m : mem) (errv : word)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo ab rcv : Z) (d' : DS) (st' : PState)
      (P : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop) (ms' : machine_state),
    List.NoDup (map fst (d_blocks d)) -> List.NoDup (map blk_id LBL) -> lbl_rel (d_blocks d) LBL ->
    ZiStmt2DUE.zi_hook_post_e X d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P ms' ->
    ZiStmt2DUE.zi_hook_post_e X d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
      (fun m' L nb fr => P m' L nb fr
         /\ (nb = [] -> d' = sd_alloc_n (sd_blocks d (fold_right blk_remove (d_blocks d) fr)) (d_alloc_n d')
                      /\ forall x k, ~ In x fr -> bmap (d_blocks d) LBL x = Some k -> L x = Some k)) ms'.
  Proof.
    intros X d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P ms' ND NDL LR H.
    unfold ZiStmt2DUE.zi_hook_post_e in H |- *.
    destruct H as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & FR' & fc' & m'
                   & nb & NL & fr & LBL' & EMS & CB & FM & RC & ED & AN & NBI & NDB & LR1 & LR2 & FRC & RH & SO & AEF
                   & MI & STK & ERR & AUX & RP & PP).
    exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', FR', fc', m', nb, NL, fr, LBL'.
    split; [exact EMS|]. split; [exact CB|]. split; [exact FM|]. split; [exact RC|]. split; [exact ED|].
    split; [exact AN|]. split; [exact NBI|]. split; [exact NDB|]. split; [exact LR1|]. split; [exact LR2|].
    split; [exact FRC|]. split; [exact RH|]. split; [exact SO|]. split; [exact AEF|]. split; [exact MI|].
    split; [exact STK|]. split; [exact ERR|]. split; [exact AUX|]. split; [exact RP|].
    split; [exact PP|]. intros ENB. subst nb.
    pose proof (lbl_rel_nil_inv _ LR1) as ENL. subst NL. cbn [app] in ED |- *.
    split; [exact ED|].
    intros x k NX Hx.
    pose proof (f_equal d_blocks ED) as EB. rewrite dblocks_sas in EB. rewrite EB.
    destruct fr as [|b [|b' fr']]; cbn in FRC; [ | | destruct FRC].
    - cbn [fold_right]. rewrite FRC. exact Hx.
    - destruct FRC as (blk & Hb & ELB). cbn [fold_right]. rewrite ELB.
      rewrite <- (GzFreeCalleeSU.lrem_lb_removeU b (d_blocks d) LBL blk LR NDL Hb).
      rewrite (bmap_rem b (d_blocks d) LBL x ND ltac:(intros E; apply NX; left; symmetry; exact E) LR). exact Hx.
  Qed.

   
   
   
  Lemma rpres_narrowN : forall (LB : list block) (SP pv : Z) (FB GB XS : Z -> Prop) (m m' : mem),
    USpPres.rpres LB SP (fun a => (fp_strm pv a \/ FB a) \/ XS a) m m' ->
    (forall a, FB a -> GB a) ->
    ZiResetCurWU.cur_keep m pv m' ->
    USpPres.rpres LB SP (fun a => ((pv + 12 <= a < pv + GzReadCalleeS.ZSTRM_SIZE_R) \/ GB a) \/ XS a) m m'.
  Proof.
    intros LB SP pv FB GB XS m m' H FG CK a Ha HC NX.
    destruct (Z_lt_le_dec a pv) as [L1|L1]; [|destruct (Z_lt_le_dec a (pv + 12)) as [L2|L2]].
    - apply H; [exact Ha| exact HC|]. intros [[F|F]|F].
      + pose proof (proj1 (fp_strm_iff pv a) F) as F'. lia.
      + apply NX. left. right. exact (FG a F).
      + apply NX. right. exact F.
    - assert (E : m' (wa a) = m (wa a)) by (apply CK; left; lia).
      split; [exact E|]. intros W. unfold wview in *. rewrite E. exact W.
    - apply H; [exact Ha| exact HC|]. intros [[F|F]|F].
      + apply NX. left. left. pose proof (proj1 (fp_strm_iff pv a) F) as F'. unfold GzReadCalleeS.ZSTRM_SIZE_R. lia.
      + apply NX. left. right. exact (FG a F).
      + apply NX. right. exact F.
  Qed.

   
   
   
  Theorem ireset_gz_spec_zSU_N : forall D, ZiStmtDU.ZI_STACK_U - 128 <= D ->
    @GzReadCalleeNS.ireset_gz_spec_zS_stmtN rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
      GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU GzRepsC.gz_infrepC
      ZiStmtDU.U_INFLATERESET D.
  Proof.
    intros D HD. unfold GzReadCalleeNS.ireset_gz_spec_zS_stmtN.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL pv
           z s lo B A0 REP CQ CW IDS SIL PRE.
     
    destruct (GzIresetBridgeU.ireset_pre_bridgeU D m st d LB LBL ra sp tp fc lo B HD PRE) as [PREW CB].
    pose proof PRE as PRE0. destruct PRE0 as [Hdpre Hxpre].
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HR0) as NDI0.
    assert (NDL : List.NoDup (map blk_id LBL)) by (rewrite map_app in NDI0; exact (NoDup_app_remove_l _ _ NDI0)).
     
    destruct SIL as (k & Hk & K1 & K2 & K3).
    assert (HkR : RMalloc_iface.rblock_range (blk_addr k) (blk_size k))
      by (apply (RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k HR0); apply in_or_app; right; exact Hk).
    unfold RMalloc_iface.rblock_range in HkR.
    assert (PAB : pv + ZSTRM_SIZE' <= B).
    { unfold ZSTRM_SIZE'. unfold GzReadCalleeS.ZSTRM_SIZE_R in K2. unfold ZiStmtDU.ZI_STACK_U in HD.
      clear - K2 HkR HATL HLOD HSPB HD. lia. }
    assert (PVB : exists b, (In b LB \/ (In b LBL /\ forall i, In i (inf_blks s) -> bmap (d_blocks d) LBL i <> Some b))
                            /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b).
    { exists k. split; [right; split; [exact Hk|]| split; [exact K1| exact K2]].
      intros i Hi. apply K3. rewrite gz_inf_blks_eq. exact Hi. }
     
    unfold GzRepsC.gz_infrepC, ZiRepU.srep_inf_h, ZiRepU.srep_inf_hz, ZiRepU.srep_inf_x_hz in REP.
    destruct REP as (HA & s1' & (SQ & RQ) & S & W & h & SAT).
     
    assert (EA0 : a0 = Z_to_bv 64 pv) by (rewrite <- A0; symmetry; apply Z_to_bv_bv_unsigned).
    subst a0.
    apply ZiResetZliftSP.iresetH_zliftS_of_zcP.
    apply (proj2 (ZHooksSFacts.zliftZC_implM_nodeny raw_malloc raw_free _ _ ZHooksD.req_zc ZHooksD.G0 _ d st _ _
                    (ZiResetNoDenyS.inflateResetH_m_nodeny ZHooksD.req_zc ZHooksD.G0 s z d))).
    destruct (iresetH_run_tick ZHooksD.req_zc ZHooksD.G0 s z d) as (ar & g & RUN & TICK).
     
    pose proof (@ZiResetZcWU.zi_resetH_cur_zcW rc RF_free_spec.rfree_spec_proof d st LB LBL HA m
                  ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B pv
                  _ z s s1' S W h PREW eq_refl CB SQ RQ SAT CQ CW PAB PVB) as H2.
    apply (proj1 (ZHooksSFacts.zliftZC_implM_nodeny raw_malloc raw_free _ _ ZHooksD.req_zc ZHooksD.G0 _ d st _ _
                    (ZiResetNoDenyS.inflateResetH_m_nodeny ZHooksD.req_zc ZHooksD.G0 s z d))) in H2.
    pose proof (zliftD_tick_post GzCallConcU.gzc_psegsU ZHooksD.req_zc ZHooksD.G0 _ d ar g st _ _ RUN H2) as H3.
    eapply implM_mono; [exact H3|].
    intros [[[s' z'] rcv] d'] st' ms' [HP TK]. cbv beta iota in HP. cbn [snd] in TK.
     
    pose proof HP as HP0. unfold ZiStmt2DUE.zi_hook_post_e in HP0.
    destruct HP0 as (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & FR0 & fc0 & m0
                     & nb0 & NL0 & fr0 & LBL0 & _ & _ & _ & _ & ED0 & _).
    destruct (sd_fields d (nb0 ++ fold_right blk_remove (d_blocks d) fr0) (d_alloc_n d')) as (FT & FS).
    rewrite <- ED0 in FT, FS.
    assert (ERRK : DslZlibS.zt_errno (d_t d') = DslZlibS.zt_errno (d_t d)) by (rewrite FT; reflexivity).
    assert (SYSK : DslZlibS.zt_sys (d_t d') = DslZlibS.zt_sys (d_t d)) by (rewrite FT; reflexivity).
     
    pose proof (hook_post_keep _ d st LB LBL m _ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B rcv d' st' _ ms'
                  HND NDL HL0 HP) as HPK.
    lazymatch type of HPK with
    | ZiStmt2DUE.zi_hook_post_e ?XW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?PK _ =>
      assert (XIN : forall a, XW a -> GzCallP.gz_in_blks (LB ++ LBL) a);
      [ intros a Xa; exact (xin_ireset LB LBL (d_blocks d) pv k (inf_blks s) Hk K1 K2 a Xa)
      | assert (FRX : forall m1 L1 nb1 fr1, PK m1 L1 nb1 fr1 -> forall b k0, In b fr1 ->
                        LibBlkMap.bmap (DState.d_blocks d) LBL b = Some k0 ->
                        forall a, blk_addr k0 <= a < blk_addr k0 + blk_size k0 -> XW a);
        [ intros m1 L1 nb1 fr1 HPk b k0 Hb Hm a Ha; destruct HPk as ((_ & _ & PERM1 & _) & _);
          exact (frx_ireset (d_blocks d) LBL pv s _ fr1 k0 b PERM1 Hb Hm a Ha)
        | ] ]
    end.
    destruct (GzIresetBridgeU.ireset_post_bridgeU D _ d d' st st' LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                fc lo B rcv _ ms' PRE ERRK SYSK FS XIN FRX HPK)
      as (v0 & v1 & v2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & F' & fc' & m' & nb & fr & LBL'' & EMS & CPOST & PP).
    destruct PP as ((NB & FRE & PERM & (st3 & W3 & h3 & SQ3 & SAT3 & _) & CQ' & CK & _) & EXT).
    destruct (EXT NB) as (ED' & BK).
    assert (AL : d_alloc_n d' = d_alloc_n d) by (rewrite TK; exact TICK).
    assert (DD : d' = sd_blocks d (fold_right blk_remove (d_blocks d) fr)).
    { rewrite ED' at 1. rewrite AL. apply sd_alloc_same. }
    assert (EB : d_blocks d' = fold_right blk_remove (d_blocks d) fr) by (rewrite DD; apply dblocks_sb).
    assert (FRS : fr = [] \/ exists bw, fr = [bw])
      by (rewrite FRE; destruct (is_window_blk s), (is_window_blk s'); eauto).
     
    unfold GzReadCalleeS.callee_postR. cbv beta iota.
    exists v0, v1, v2, w1, w2, w3, w4, w5, w6, w7, v3, v4, v5, v6, F', fc', m', LBL''.
    split; [exact EMS|].
    split.
    {  
      unfold GzCallP.gz_call_post, GzCallP.gz_dpost in CPOST |- *.
      destruct CPOST as ((MI & STK & AUX & RH & LR & RP & SYC & ERC & SCH & R10) & XP & NDB & IDS2).
      split; [| exact (conj XP (conj NDB IDS2))].
      refine (conj MI (conj STK (conj AUX (conj RH (conj LR (conj _ (conj SYC (conj ERC (conj SCH _))))))))).
      - eapply rpres_narrowN; [exact RP| | exact CK].
        intros a (b0 & k0 & Hb0 & Hm0 & Hr0). exists b0, k0.
        split; [rewrite gz_inf_blks_eq; exact Hb0| split; [exact Hm0| exact Hr0]].
      - intros k1 Hk1.
        destruct (bmap_of_in _ _ _ HL0 HND Hk1) as (x & Hx).
        destruct (in_dec N.eq_dec x fr) as [XF|XF].
        + right. intros a Ha. right. exists x, k1. split; [|split; [exact Hx| exact Ha]].
          rewrite gz_inf_blks_eq. apply (Permutation_in _ (Permutation_sym PERM)). apply in_or_app. left. exact XF.
        + left. exact (bmap_In _ _ _ _ (BK x k1 XF Hx)). }
    exists fr. split; [exact FRE|].
    split.
    {  
      unfold GzCloseCalleeS.freed_post.
      split; [rewrite DD; rewrite dblocks_sb; reflexivity|].
      split.
      { intros x. rewrite EB.
        destruct FRS as [-> | (bw & ->)]; cbn [fold_right existsb]; [reflexivity|].
        exact (GzFreeCalleeSU.lookup_blk_removeU bw x (d_blocks d) HND). }
      split.
      { intros k1 Hk1 NF. destruct (bmap_of_in _ _ _ HL0 HND Hk1) as (x & Hx).
        assert (XF : ~ In x fr) by (intros XF; exact (NF x XF Hx)).
        exact (bmap_In _ _ _ _ (BK x k1 XF Hx)). }
      intros x k1 XF Hx. exact (BK x k1 XF Hx). }
    split; [rewrite !gz_inf_blks_eq; exact PERM|].
    split; [| exact CQ'].
    unfold GzRepsC.gz_infrepC, ZiRepU.srep_inf_h, ZiRepU.srep_inf_hz, ZiRepU.srep_inf_x_hz.
    exists HA, st3. split; [exact SQ3|]. exists S, W3, h3. exact SAT3.
  Qed.
End IresetNU.

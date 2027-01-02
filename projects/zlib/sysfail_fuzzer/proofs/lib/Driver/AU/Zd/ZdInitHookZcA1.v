(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ZLiftSplitA ArmKeepKitSAU ASpKitE0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmtS HookStateAU ZiRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcAllocA ZcHkStmtIA ZcStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdInitModelHzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_diStmtS ZdInitA1 ZdInitHookA1 ZdInitLibZcA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt A_tmallocStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size.
#[local] Abbreviation AMALLOC_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.

Lemma dmallocs_okZ : forall r, In r ZcStmtA.ZC_DMALLOCS -> 4096 <= r < 2 ^ 63 /\ r mod 2 = 0 /\ r <> AMALLOC_PC.
Proof.
  intros r H. unfold ZcStmtA.ZC_DMALLOCS in H. cbn [In] in H.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC.
  destruct H as [<-|[<-|[<-|[<-|[<-|[]]]]]]; vm_compute; repeat split; congruence.
Qed.

Lemma di_ras_inZ :
  In A_diStmtS.A_DI_RA_S ZcStmtA.ZC_DMALLOCS /\ In A_diStmtS.A_DI_RA_W ZcStmtA.ZC_DMALLOCS
  /\ In A_diStmtS.A_DI_RA_P ZcStmtA.ZC_DMALLOCS /\ In A_diStmtS.A_DI_RA_H ZcStmtA.ZC_DMALLOCS
  /\ In A_diStmtS.A_DI_RA_B ZcStmtA.ZC_DMALLOCS.
Proof.
  unfold ZcStmtA.ZC_DMALLOCS, A_diStmtS.A_DI_RA_S, A_diStmtS.A_DI_RA_W, A_diStmtS.A_DI_RA_P, A_diStmtS.A_DI_RA_H,
    A_diStmtS.A_DI_RA_B.
  cbn [In]. repeat split; tauto.
Qed.

 



 
Lemma tm_errno_rerrnoA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_tmallocStmt.tm_errno = RERRNO_A.
Proof. vm_compute. reflexivity. Qed.

 
Lemma rng_errnoA : forall RNG, rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_tmallocStmt.tm_errno 4.
Proof.
  intros RNG H. rewrite tm_errno_rerrnoA.
  eapply rng_sub; [exact H| unfold RERRNO_A; lia| unfold RERRNO_A; lia].
Qed.

 
Lemma back_zexitA : forall (d1 : DS) (g : ZHooksS.zgS) (tE T : DslZlibS.zt) (t N : Z),
  d_t d1 = T -> d_alloc_n d1 = N ->
  sd_alloc_n (sd_t (ZliftSKitP.zexit g (sd_alloc_n (sd_t d1 tE) t)) T) N = d1.
Proof. intros d1 g tE T t N E1 E2. unfold ZliftSKitP.zexit. destruct d1; cbn in *; subst; reflexivity. Qed.

 
Lemma cont_dS : forall (D : DS) (tE X : DslZlibS.zt) (t tk : Z) (nb : list (N * (aptrA * Z))),
  sd_alloc_n (sd_t (sd_alloc_n (sd_t (sd_blocks (sd_alloc_n (sd_t D tE) t) (nb ++ d_blocks (sd_alloc_n (sd_t D tE) t))) X)
                               tk) (d_t D)) (d_alloc_n D)
  = sd_blocks D (nb ++ d_blocks D).
Proof. intros D tE X t tk nb. destruct D; reflexivity. Qed.

Section HookStep.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation RP := (replayD (amallocD RESV) afreeD (T:=DslZlibS.zt) (H:=DslZlibS.zobj)).

   
  Definition rkeepTA (d d' : DS) : Prop :=
    d_t d' = d_t d /\ d_sched32 d' = d_sched32 d /\ d_cfg d' = d_cfg d /\ d_alloc_n d' = d_alloc_n d.
  Lemma rkeepTA_refl : forall d, rkeepTA d d.
  Proof. intros d. repeat split. Qed.
  Lemma rkeepTA_trans : forall d1 d2 d3, rkeepTA d1 d2 -> rkeepTA d2 d3 -> rkeepTA d1 d3.
  Proof. intros d1 d2 d3 (A1 & B1 & C1 & D1) (A2 & B2 & C2 & D2). unfold rkeepTA. rewrite A2, B2, C2, D2. auto. Qed.
  Lemma replayD_keeps_tA : forall l, ZLiftSplitA.keeps_invA rkeepTA (RP l).
  Proof.
    induction l as [|e l IH].
    - exact (ZLiftSplitA.kinv_retA rkeepTA rkeepTA_refl tt).
    - destruct e as [b r| tk| b]; [| exact IH|].
      + apply (ZLiftSplitA.kinv_bindA rkeepTA rkeepTA_trans); [apply (ZLiftSplitA.kinv_liftPA rkeepTA rkeepTA_refl)|].
        intros [p|]; [| apply ZLiftSplitA.kinv_unrA].
        apply (ZLiftSplitA.kinv_bindA rkeepTA rkeepTA_trans); [| intros _; exact IH].
        apply ZLiftSplitA.kinv_modifyA. intros d. destruct d; repeat split.
      + intros RNG d s Q ms H. cbn [replayD] in H |- *. rewrite ZLiftSplitA.bindD_getD_A in H |- *. revert H.
        destruct (blk_lookup b (d_blocks d)) as [[p q]|]; intros H; [| exact (IH RNG d s Q ms H)].
        refine (ZLiftSplitA.kinv_bindA rkeepTA rkeepTA_trans _ _ (ZLiftSplitA.kinv_liftPA rkeepTA rkeepTA_refl _)
                  (fun _ => ZLiftSplitA.kinv_bindA rkeepTA rkeepTA_trans _ _ (ZLiftSplitA.kinv_modifyA rkeepTA _ _)
                              (fun _ => IH)) RNG d s Q ms H).
        intros d0. destruct d0; repeat split.
  Qed.

  

  Lemma hpres_tm_zcA : forall (CI0 : list (Z * Z)) (LB : list ablock) (sp : Z) (m m' : mem),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hpresA CI0 LB sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_tmallocStmt.tm_XA m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hpresA CI0 LB sp ZcHkStmtIA.zcXA m m'.
  Proof.
    intros CI0 LB sp m m' H a A0 CA NX. apply (H a A0 CA). intros TX. apply NX.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_tmallocStmt.tm_XA in TX. unfold ZcHkStmtIA.zcXA. rewrite <- tm_errno_rerrnoA. exact TX.
  Qed.

  

  Lemma za_replay_genS : forall {C} (t : Z) (tE : DslZlibS.zt) (ev : zev) (res : option (N * (Z -> Z)))
      (g : ZHooksS.zgS) (RNG : footprint) (d : DS) (s : PStateA) (ms : machine_state) (items size : Z)
      (rest : list zev) (K : MDA C) Q (P : option (N * (Z -> Z)) * DS -> PStateA -> footprint -> machine_state -> Prop),
    ZIface.zalloc (ZHooksS.gh_z (ZHooksS.hooksS G0)) items size (ZHooksS.gs0 (sd_alloc_n (sd_t d tE) t))
      = Prog.MRet (res, g) ->
    ZHooksS.gs_log g = [ev] ->
    implMDA RNG (ZHooksS.zliftS (amallocD RESV) afreeD G0 (fun hk => ZIface.zalloc (ZHooksS.gh_z hk) items size)
                   (sd_alloc_n (sd_t d tE) t)) s P ms ->
    (forall d' s' RNG' ms', P (res, d') s' RNG' ms' ->
       implMDA RNG' (bindD (RP rest) (fun _ => K) (sd_alloc_n (sd_t d' (d_t d)) (d_alloc_n d))) s' Q ms') ->
    implMDA RNG (bindD (RP (ev :: rest)) (fun _ => K) d) s Q ms.
  Proof.
    intros C t tE ev res g RNG d s ms items size rest K Q P RUN LOG H KONT.
    apply (proj1 (ZliftSKitA.zliftS_unfoldA (amallocD RESV) afreeD RNG _ G0
                    (fun hk => ZIface.zalloc (ZHooksS.gh_z hk) items size) (sd_alloc_n (sd_t d tE) t) res g s P ms RUN))
      in H.
    rewrite LOG in H. cbn [rev app] in H.
    apply ZLiftSplitA.implMDA_bindD_invA in H.
    pose proof (ZLiftSplitA.replayD_trevA (amallocD RESV) afreeD (fun d0 => sd_alloc_n (sd_t d0 tE) t)
                  ltac:(intros d0; reflexivity) ltac:(intros d0 bs; destruct d0; reflexivity) [ev] RNG d s _ _ H) as H'.
    clear H.
    apply (replayD_keeps_tA [ev]) in H'.
    refine (ZLiftSplitA.implMDA_bindD_congA _ _ (bindD (RP [ev]) (fun _ => RP rest)) _ _ _ _ _ _ _ _ _).
    { intros Q1 sX RNG1 ms1 HQ. exact (ZLiftSplitA.replayD_appA (amallocD RESV) afreeD [ev] rest RNG1 d sX Q1 ms1 HQ). }
    { intros a1 d1 sX RNG1 ms1 HX. exact HX. }
    apply ZLiftSplitA.implMDA_bindD_assoc_revA.
    eapply ZLiftSplitA.implMDA_bindD_fwdA; [exact H'|].
    intros [] d1 sX RNG1 ms1 ((ET & ES & EC & EN) & H1). cbn [fst snd ZLiftSplitA.liftTA] in ET, ES, EC, EN, H1.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. eapply evtF_mono; [exact H1|]. intros ms' HQ.
    pose proof (KONT _ _ _ _ HQ) as K1.
    replace d1 with (sd_alloc_n (sd_t (ZliftSKitP.zexit g (sd_alloc_n (sd_t d1 tE) t)) (d_t d)) (d_alloc_n d))
      by (first [ exact (back_zexitA d1 g tE (d_t d) t (d_alloc_n d) ET EN)
                | exact (eq_sym (back_zexitA d1 g tE (d_t d) t (d_alloc_n d) ET EN)) ]).
    exact K1.
  Qed.

  Lemma hk_shz0Z : forall L RNG st L' RNG' st' (LH NL : list ablock) SP X (m m' : mem) (blk : ablock) P len,
    AHEAPa L RNG st LH m -> AHEAPa L' RNG' st' (NL ++ LH) m' -> In blk LH ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hpresA CI LH SP X m m' -> (forall a, X a -> a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI) ->
    ab_addr blk <= P -> P + len <= ab_addr blk + ab_size blk -> 0 <= P -> 0 < len ->
    shz0 psegsAUS m P len -> shz0 psegsAUS m' P len.
  Proof.
    intros L RNG st L' RNG' st' LH NL SP X m m' blk P len HA HA' IN KP XI B1 B2 P0 L0 SZ.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitE0.shz0_keepA m m' P len SZ P0 L0).
    intros a' Ha'.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA IN) as (BB0 & _ & BBT).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BB0.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    destruct blk as [[p|cl] A n]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
                                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in *.
    - destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a' HA IN HA' (in_or_app _ _ _ (or_intror IN))
                  ltac:(lia)) as [E W].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.rd_keep_eq; [exact E| intros _; exact W].
    - assert (SB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= shadow_of a').
      { unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI.
        rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      destruct (KP (shadow_of a')) as [E W].
      + unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      + right; right; right. exists a'. split.
        * right; right. exists cl, A, n. split; [exact IN| lia].
        * symmetry. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shad_shadow_of.
      + intros XA. specialize (XI _ XA). lia.
      + apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.rd_keep_eq; assumption.
  Qed.

  

  Lemma hook_stepS : forall {C} (t : Z) (errv0 : word) (l : list (option (aptrA * Z * list byte))) (L : alayout)
      (RNG : footprint) (D : DS) (s : PStateA)
      (LH : list ablock) (m : mem) (rr : Z)
      (gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (SP lo items size : Z) (rest : list zev) (K : MDA C) Q
      (CL : list (Z * list cell)) (SH : list (Z * Z)),
    AHEAPa L RNG (psa_m s) LH m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L RESV ->
    ZdInitLibZcA.hook_ciZ CI ->
    mem_inv psegsAUS m -> stk psegsAUS m lo SP -> ATOP + 4096 <= lo -> lo <= SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_STACK_A -> SP mod 16 = 0 ->
    SP <= al_top L ->

    Forall (fun r => In [AMALLOC_PC; r] (al_U L)) ZcStmtA.ZC_DMALLOCS ->
    In rr ZcStmtA.ZC_DMALLOCS -> bv_unsigned s0 <= SP -> SP + 16 < al_top L ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
    ZdInitLibZcA.aefV m (sd_alloc_n D t) (ZdInitLibZcA.zd_errcA errv0 l) ->
    0 <= d_sched32 D < 2^32 -> 0 <= t < 2^32 -> Forall (fun b => 0 <= b < 256) (d_cfg D) ->
    0 <= items < 2^32 -> 0 <= size < 2^32 ->
    items * size <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX -> 1 <= items * size ->
    rng RNG lo (al_top L - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->

    Forall (fun c => rw_cells psegsAUS m (fst c) (snd c)
                     /\ ((exists blk, In blk LH /\ ab_addr blk <= fst c
                                      /\ fst c + Z.of_nat (cells_size (snd c)) <= ab_addr blk + ab_size blk)
                         \/ (SP <= fst c /\ fst c + Z.of_nat (cells_size (snd c)) <= 2^47))) CL ->

    Forall (fun r => shz0 psegsAUS m (fst r) (snd r)
                     /\ (exists blk, In blk LH /\ ab_addr blk <= fst r /\ fst r + snd r <= ab_addr blk + ab_size blk)
                     /\ 0 <= fst r /\ 0 < snd r) SH ->
    (forall (og : option (aptrA * Z * list byte)) s' RNG' (m' : mem)
            (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word),
       ZdInitLibZcA.isnoneA og = aef_bit (d_sched32 D) (sched_ext (d_cfg D)) t ->
       ITreeAU2.fp_le RNG RNG' ->
       AHEAPa L RNG' (psa_m s') (map to_ablock (ZdInitLibZcA.onlA og (items * size)) ++ LH) m' ->
       psa_so s' = psa_so s ->
       ZdInitLibZcA.obodyA m' og (Z.to_nat (items * size)) ->
       ZdInitLibZcA.aefV m' (sd_alloc_n D (DslBytes.m32 (t + 1))) (ZdInitLibZcA.zd_errcA errv0 (og :: l)) ->
       mem_inv psegsAUS m' -> stk psegsAUS m' lo SP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hpresA CI LH SP ZcHkStmtIA.zcXA m m' ->
       Forall (fun c => rw_cells psegsAUS m' (fst c) (snd c)) CL ->
       Forall (fun r => shz0 psegsAUS m' (fst r) (snd r)) SH ->
       implMDA RNG' (bindD (RP rest) (fun _ => K)
                           (sd_blocks D (ZdInitLibZcA.onbA og t (items * size) ++ d_blocks D))) s' Q
         (MS (mkR (Z_to_bv 64 rr) (Z_to_bv 64 SP) gp (Z_to_bv 64 RATP_A) u0 u1 u2 s0 s1
                  (Z_to_bv 64 (ZdInitLibZcA.ovalA og)) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
             F (ret_pc (Z_to_bv 64 rr)) fc None m' (seg_rom psegsAUS))) ->
    implMDA RNG
      (bindD (RP (ZdInitModelHzU.zev_of_r req_zc (aef_bit (d_sched32 D) (sched_ext (d_cfg D)) t) t items size :: rest))
             (fun _ => K) D)
      s Q
      (MS (mkR (Z_to_bv 64 rr) (Z_to_bv 64 SP) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items)
               (Z_to_bv 64 size) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 ZcAllocA.A_ZCALLOC) fc None m (seg_rom psegsAUS)).
  Proof.
    intros C t errv0 l L RNG D s LH m rr gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
      fc SP lo items size rest K Q CL SH HA RV (CIH & CIE) MI ST LOA LOS SP16 STOP U2 IRR S0B SPT RT (AEF & EERR) SCH TR
      CFG HI HS HN HN1 FSTK FIMG FCL FSH KONT.
    set (errv := ZdInitLibZcA.zd_errcA errv0 l) in *.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    pose proof (proj1 ST) as LO0.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK in LOS.
    destruct (dmallocs_okZ rr IRR) as (RR1 & RR2 & RR3).
    assert (EREQ : req_zc items size = items * size)
      by (apply ZcAllocA.zc_req_A; [lia| lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX in HN; lia]).

    assert (UNW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aunw m L RNG lo AMALLOC_PC (Z_to_bv 64 SP) s0
                    (Z_to_bv 64 rr) []).
    { left. rewrite !unsigned_lit by lia. split; [lia|]. split.
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.uc_stop. intros (X1 & _). lia.
      - split; [cbn; lia|]. split; [exact (proj1 (Forall_forall _ _) U2 rr IRR)| exact FSTK]. }

     
    assert (TCI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_tmallocStmt.tmalloc_ciA CI).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_tmallocStmt.tmalloc_ciA. rewrite tm_errno_rerrnoA.
      destruct CIH as (_ & CB & CX). exact (conj CB (conj CX CIE)). }
    assert (EV : Z_to_bv 64 (bv_unsigned errv) = errv) by (apply Z_to_bv_bv_unsigned).
    assert (ERR0 : rw_cells psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_tmallocStmt.tm_errno [C4 (Z_to_bv 64 (bv_unsigned errv))])
      by (rewrite tm_errno_rerrnoA, EV; exact EERR).

    pose proof (ZcAllocA.zc_zalloc_hookA_ok AI RESV L RNG
                  (sd_alloc_n (sd_t D (DslZlibS.zt_set_errno (d_t D) (bv_unsigned errv))) t) s LH m (Z_to_bv 64 rr) gp
                  t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc SP lo items size []
                  HA RV TCI MI ST LOA
                  ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_tmallocStmt.TMALLOC_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK;
                        lia)
                  SP16 STOP UNW ltac:(lia) ltac:(rewrite unsigned_lit by lia; lia)
                  ltac:(rewrite unsigned_lit by lia; exact RR3) RT AEF ERR0 SCH ltac:(cbn [d_alloc_n sd_alloc_n]; lia) CFG
                  HI HS ltac:(lia) FSTK FIMG (rng_errnoA RNG FIMG)) as HK.
    destruct (aef_bit (d_sched32 D) (sched_ext (d_cfg D)) t) eqn:BIT; cbn [ZdInitModelHzU.zev_of_r];
      [ eapply (za_replay_genS t (DslZlibS.zt_set_errno (d_t D) (bv_unsigned errv)) (ZD t) None _ RNG D s _ items size
                  rest K Q _); [cbv beta iota zeta delta [ZIface.zalloc ZHooksS.gh_z ZHooksS.hooksS ZHooksS.tramp_alloc ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg sd_alloc_n sd_t d_cfg d_sched32 d_alloc_n]; rewrite BIT; reflexivity| reflexivity| exact HK|]
      | eapply (za_replay_genS t (DslZlibS.zt_set_errno (d_t D) (bv_unsigned errv)) (ZA (Z.to_N t) (req_zc items size))
                  (Some (Z.to_N t, G0 t)) _ RNG D s _ items size rest K Q _);
          [cbv beta iota zeta delta [ZIface.zalloc ZHooksS.gh_z ZHooksS.hooksS ZHooksS.tramp_alloc ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg sd_alloc_n sd_t d_cfg d_sched32 d_alloc_n]; rewrite BIT; reflexivity| reflexivity| exact HK|] ].
    all: intros d' s' RNG' ms' POST.
    all: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_tmallocStmt.tramp_malloc_postA in POST.
    all: destruct POST as (FPLE & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & nb & NL & e'
                           & EMS & ED & HNB & HP' & PSO & HBLK & AEF' & ERR' & MI' & ST' & RT' & HPR).
    all: subst ms' d'; rewrite cont_dS.
    all: pose proof (hpres_tm_zcA _ _ _ _ _ HPR) as HPZ.

    all: assert (FCL' : Forall (fun c => rw_cells psegsAUS m' (fst c) (snd c)) CL).
    all: try (eapply Forall_impl; [| exact FCL]; intros [A cs] [RW BL]; cbn [fst snd] in RW, BL |- *;
              eapply (ZdInitHookA1.hk_rw_cellsA AI); [exact HPZ| exact RW|]; intros x Hx;
              destruct BL as [(blk & IN & B1 & B2)|(B1 & B2)];
              [ pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA IN)
                  as (BB & _ & BT);
                split; [right; right; left; exists blk; split; [exact IN| lia]|];
                unfold ZcHkStmtIA.zcXA, PAEF_BLOCK, RERRNO_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *;
                lia
              | split; [left; lia|];
                unfold ZcHkStmtIA.zcXA, PAEF_BLOCK, RERRNO_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *;
                lia ]).
    all: assert (FSH' : Forall (fun r => shz0 psegsAUS m' (fst r) (snd r)) SH).
    all: try (eapply Forall_impl; [| exact FSH]; intros [P len] (SZ & (blk & IN & B1 & B2) & P0 & L0); cbn [fst snd] in *;
              eapply (hk_shz0Z L RNG (psa_m s) L RNG' (psa_m s') LH NL SP ZcHkStmtIA.zcXA m m' blk P len HA HP' IN HPZ);
              [ intros a XA; unfold ZcHkStmtIA.zcXA, PAEF_BLOCK, RERRNO_A,
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *; lia
              | exact B1| exact B2| exact P0| exact L0| exact SZ ]).

    -  
      destruct HNB as (-> & -> & ->).
      rewrite tm_errno_rerrnoA in ERR'.
      exact (KONT None s' RNG' m' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6
                  ltac:(first [exact eq_refl| (cbn [ZdInitLibZcA.isnoneA]; symmetry; exact BIT)]) FPLE HP' PSO I
                  (conj AEF' ERR') MI' ST' RT' HPZ FCL' FSH').
    -  
      destruct HNB as (EB & EG & EE & p & A & -> & ->).
      destruct (HBLK _ (or_introl eq_refl)) as ((body & BODY) & FRB & FRBS).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr] in BODY, FRB, FRBS.
      rewrite EREQ in BODY.
      assert (LBODY : length body = Z.to_nat (items * size)) by (destruct BODY as [[[W _] _] _]; exact W).
      rewrite EREQ in HP'. rewrite EREQ.
      assert (ERRG : rw_cells psegsAUS m' RERRNO_A [C4 errv]).
      { rewrite <- tm_errno_rerrnoA. rewrite <- EV. rewrite EE in ERR'. exact ERR'. }
      exact (KONT (Some (p, A, body)) s' RNG' m' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6
                  ltac:(first [exact eq_refl| (cbn [ZdInitLibZcA.isnoneA]; symmetry; exact BIT)]) FPLE HP' PSO
                  (conj BODY LBODY) (conj AEF' ERRG) MI' ST' RT' HPZ FCL' FSH').
  Qed.

End HookStep.

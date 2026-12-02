(*                     (                   ; C5 DUA group A10,                  ): r2 port of         D17b/DUA/Zd/ZdInitHookZcA1.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; BYTECMP: the deflate functions of api-driver.asan are equal to               ; statements and proofs as 11-15. *)
(* reloc14 6b6076c348732116f084dd52fb1a8983 *)
(*              (zc item 3, deflateInit2_ at zlib's own hooks): ONE ZCALLOC STEP of deflateInit2_'s replay, the zc twin
   of my ZdInitA1 (the replay level) and ZdInitHookA1 (the step the five calls share). unit-d's
   ZcHookA.zc_zalloc_hookA_ok runs the hook;        's ZdInitModelHzU.zev_of_r req_zc is the event it logs. What
   differs from the fa step:
   - no header: the grant's value is its block's address, the block's size req_zc items size = items * size
     (ZcHookA.zc_reqA);
   - malloc's unwinder trace is the CALLER's (zcalloc and            tail-call it): [AMALLOC_PC; the call site], the
     site one of ZcStmtA.ZC_DMALLOCS, the frame chain stopping at s0 (below the caller's sp);
   - the hook writes          's tick AND errno (ZcHkStmtIA.zcXA), so errno's cell rides with          's
     (ZdInitLibZcA.aefE) and errno's client row with hook_ciA (ZdInitLibZcA.hook_ciZ);
   - the caller's zero-shadow ranges may lie in ANY listed block (compress2's z_stream is in a fake frame): a heap
     block's shadow is pinned by the heap, a fake frame's is a client address the hook keeps. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA ZLiftSplitA A_sitesA ASpKitE0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt A_hookF ZiRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcHookA ZcHkStmtIA ZcStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdInitModelHzU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_diStmt ZdInitA1 ZdInitHookA1 ZdInitLibZcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size.
#[local] Abbreviation AMALLOC_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top.

(** the five call sites: return addresses well inside the image, even, not malloc's own *)
Lemma dmallocs_okZ : forall r, In r ZcStmtA.ZC_DMALLOCS -> 4096 <= r < 2 ^ 63 /\ r mod 2 = 0 /\ r <> AMALLOC_PC.
Proof.
  intros r H. unfold ZcStmtA.ZC_DMALLOCS in H. cbn [In] in H.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC.
  destruct H as [<-|[<-|[<-|[<-|[<-|[]]]]]]; vm_compute; repeat split; congruence.
Qed.

(** deflateInit2_'s five ZALLOC return addresses are ZC_DMALLOCS *)
Lemma di_ras_inZ :
  In A_diStmt.A_DI_RA_S ZcStmtA.ZC_DMALLOCS /\ In A_diStmt.A_DI_RA_W ZcStmtA.ZC_DMALLOCS
  /\ In A_diStmt.A_DI_RA_P ZcStmtA.ZC_DMALLOCS /\ In A_diStmt.A_DI_RA_H ZcStmtA.ZC_DMALLOCS
  /\ In A_diStmt.A_DI_RA_B ZcStmtA.ZC_DMALLOCS.
Proof.
  unfold ZcStmtA.ZC_DMALLOCS, A_diStmt.A_DI_RA_S, A_diStmt.A_DI_RA_W, A_diStmt.A_DI_RA_P, A_diStmt.A_DI_RA_H,
    A_diStmt.A_DI_RA_B.
  cbn [In]. repeat split; tauto.
Qed.

Section HookStep.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation RP := (replayD (amallocD RESV) afreeD (T:=DslZlib.zt) (H:=DslZlib.zobj)).

  (** the hook at tick [t] against any one-event run of zalloc under hooksD at req_zc (ZdInitA1.za_replay_genA, the
      hook's run a premise) *)
  Lemma za_replay_genZ : forall {C} (t : Z) (ev : zev) (res : option (N * (Z -> Z))) (RNG : footprint) (d : DS)
      (s : PStateA) (ms : machine_state) (items size : Z) (rest : list zev) (K : MDA C) Q
      (P : option (N * (Z -> Z)) * DS -> PStateA -> footprint -> machine_state -> Prop),
    zalloc (hooksD req_zc G0) items size (mkG t (d_sched32 d) (d_cfg d) [])
      = Prog.MRet (res, mkG (DslBytes.m32 (t + 1)) (d_sched32 d) (d_cfg d) [ev]) ->
    implMDA RNG (zliftD (amallocD RESV) afreeD req_zc G0 (fun hk => zalloc hk items size) (sd_alloc_n d t)) s P ms ->
    (forall d' s' RNG' ms', P (res, d') s' RNG' ms' ->
       implMDA RNG' (bindD (RP rest) (fun _ => K) (sd_alloc_n d' (d_alloc_n d))) s' Q ms') ->
    implMDA RNG (bindD (RP (ev :: rest)) (fun _ => K) d) s Q ms.
  Proof.
    intros C t ev res RNG d s ms items size rest K Q P RUN H KONT.
    apply (proj1 (ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_zc G0 (fun hk => zalloc hk items size) (sd_alloc_n d t)
                    res _ RNG s _ _ RUN)) in H.
    cbn [zg_log zg_tick rev app] in H.
    apply ZLiftSplitA.implMDA_bindD_invA in H.
    pose proof (ZLiftSplitA.replayD_trevA (amallocD RESV) afreeD (fun d0 => sd_alloc_n d0 t)
                  ltac:(intros d0; reflexivity) ltac:(intros d0 bs; destruct d0; reflexivity) [ev] RNG d s _ _ H) as H'.
    clear H.
    apply (ZLiftSplitA.replayD_keepsA (amallocD RESV) afreeD [ev]) in H'.
    refine (ZLiftSplitA.implMDA_bindD_congA _ _ (bindD (RP [ev]) (fun _ => RP rest)) _ _ _ _ _ _ _ _ _).
    { intros Q1 sX RNG1 ms1 HQ. exact (ZLiftSplitA.replayD_appA (amallocD RESV) afreeD [ev] rest RNG1 d sX Q1 ms1 HQ). }
    { intros a1 d1 sX RNG1 ms1 HX. exact HX. }
    apply ZLiftSplitA.implMDA_bindD_assoc_revA.
    eapply ZLiftSplitA.implMDA_bindD_fwdA; [exact H'|].
    intros [] d1 sX RNG1 ms1 ((ES & EC & EN) & H1). cbn [fst snd ZLiftSplitA.liftTA] in ES, EC, EN, H1.
    apply A_zallocA.implMDA_prefix. eapply evtF_mono; [exact H1|]. intros ms' HQ.
    pose proof (KONT _ _ _ _ HQ) as K1.
    rewrite (ZdInitA1.sd_alloc_n_back3A d1 (d_alloc_n d) t _ EN) in K1. exact K1.
  Qed.

  (** a zero shadow inside a listed block, across a hook call that keeps the client view off [X] (X in the image) *)
  Lemma hk_shz0Z : forall L RNG st L' RNG' st' (LH NL : list ablock) SP X (m m' : mem) (blk : ablock) P len,
    AHEAPa L RNG st LH m -> AHEAPa L' RNG' st' (NL ++ LH) m' -> In blk LH ->
    A_hookStmt.hpresA CI LH SP X m m' -> (forall a, X a -> a < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI) ->
    ab_addr blk <= P -> P + len <= ab_addr blk + ab_size blk -> 0 <= P -> 0 < len ->
    shz0 psegs m P len -> shz0 psegs m' P len.
  Proof.
    intros L RNG st L' RNG' st' LH NL SP X m m' blk P len HA HA' IN KP XI B1 B2 P0 L0 SZ.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKitE0.shz0_keepA m m' P len SZ P0 L0).
    intros a' Ha'.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA IN) as (BB0 & _ & BBT).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BB0.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    destruct blk as [[p|cl] A n]; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr
                                     OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in *.
    - destruct (A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a' HA IN HA' (in_or_app _ _ _ (or_intror IN))
                  ltac:(lia)) as [E W].
      apply A_zallocA.rd_keep_eq; [exact E| intros _; exact W].
    - assert (SB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= shadow_of a').
      { unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI.
        rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      destruct (KP (shadow_of a')) as [E W].
      + unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      + right; right; right. exists a'. split.
        * right; right. exists cl, A, n. split; [exact IN| lia].
        * symmetry. apply A_sitesA.shad_shadow_of.
      + intros XA. specialize (XI _ XA). lia.
      + apply A_zallocA.rd_keep_eq; assumption.
  Qed.

  Lemma hook_stepZ : forall {C} (t : Z) (L : alayout) (RNG : footprint) (D : DS) (s : PStateA) (LH : list ablock)
      (m : mem) (rr : Z) (gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (SP lo items size : Z) (rest : list zev) (K : MDA C) Q
      (CL : list (Z * list cell)) (SH : list (Z * Z)),
    AHEAPa L RNG (psa_m s) LH m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
    ZdInitLibZcA.hook_ciZ CI ->
    mem_inv psegs m -> stk psegs m lo SP -> ATOP + 4096 <= lo -> lo <= SP - A_hookStmt.HOOK_STACK_A -> SP mod 16 = 0 ->
    SP <= al_top L ->
    (* the unwinder at malloc: the call site's chain, stopping at s0 (below SP) *)
    Forall (fun r => In [AMALLOC_PC; r] (al_U L)) ZcStmtA.ZC_DMALLOCS ->
    In [AMALLOC_PC] (al_U L) ->
    In rr ZcStmtA.ZC_DMALLOCS -> bv_unsigned s0 <= SP -> SP + 16 < al_top L ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m ->
    ZdInitLibZcA.aefE m (sd_alloc_n D t) ->
    0 <= d_sched32 D < 2^32 -> 0 <= t < 2^32 -> Forall (fun b => 0 <= b < 256) (d_cfg D) ->
    0 <= items < 2^32 -> 0 <= size < 2^32 ->
    items * size <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX -> 1 <= items * size ->
    rng RNG lo (al_top L - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (* the caller's cells: in a block of LH, or on the stack at or above SP *)
    Forall (fun c => rw_cells psegs m (fst c) (snd c)
                     /\ ((exists blk, In blk LH /\ ab_addr blk <= fst c
                                      /\ fst c + Z.of_nat (cells_size (snd c)) <= ab_addr blk + ab_size blk)
                         \/ (SP <= fst c /\ fst c + Z.of_nat (cells_size (snd c)) <= 2^47))) CL ->
    (* the caller's shadow-zero ranges, in blocks of LH (heap blocks or fake frames) *)
    Forall (fun r => shz0 psegs m (fst r) (snd r)
                     /\ (exists blk, In blk LH /\ ab_addr blk <= fst r /\ fst r + snd r <= ab_addr blk + ab_size blk)
                     /\ 0 <= fst r /\ 0 < snd r) SH ->
    (forall (og : option (aptrA * Z * list byte)) s' RNG' (m' : mem)
            (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word),
       ZdInitLibZcA.isnoneA og = aef_bit (d_sched32 D) (sched_ext (d_cfg D)) t ->
       ITreeAU2.fp_le RNG RNG' ->
       AHEAPa L RNG' (psa_m s') (map to_ablock (ZdInitLibZcA.onlA og (items * size)) ++ LH) m' ->
       psa_so s' = psa_so s ->
       ZdInitLibZcA.obodyA m' og (Z.to_nat (items * size)) ->
       ZdInitLibZcA.aefE m' (sd_alloc_n D (DslBytes.m32 (t + 1))) ->
       mem_inv psegs m' -> stk psegs m' lo SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m' ->
       A_hookStmt.hpresA CI LH SP ZcHkStmtIA.zcXA m m' ->
       Forall (fun c => rw_cells psegs m' (fst c) (snd c)) CL ->
       Forall (fun r => shz0 psegs m' (fst r) (snd r)) SH ->
       implMDA RNG' (bindD (RP rest) (fun _ => K)
                           (sd_blocks D (ZdInitLibZcA.onbA og t (items * size) ++ d_blocks D))) s' Q
         (MS (mkR (Z_to_bv 64 rr) (Z_to_bv 64 SP) gp (Z_to_bv 64 RATP_A) u0 u1 u2 s0 s1
                  (Z_to_bv 64 (ZdInitLibZcA.ovalA og)) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
             F (ret_pc (Z_to_bv 64 rr)) fc None m' (seg_rom psegs))) ->
    implMDA RNG
      (bindD (RP (ZdInitModelHzU.zev_of_r req_zc (aef_bit (d_sched32 D) (sched_ext (d_cfg D)) t) t items size :: rest))
             (fun _ => K) D)
      s Q
      (MS (mkR (Z_to_bv 64 rr) (Z_to_bv 64 SP) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items)
               (Z_to_bv 64 size) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 ZcHookA.A_ZCALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros C t L RNG D s LH m rr gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
      SP lo items size rest K Q CL SH HA RV (CIH & CIE) MI ST LOA LOS SP16 STOP U2 U1 IRR S0B SPT RT (AEF & EERR) SCH TR
      CFG HI HS HN HN1 FSTK FIMG FCL FSH KONT.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    pose proof (proj1 ST) as LO0.
    unfold A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in LOS.
    destruct (dmallocs_okZ rr IRR) as (RR1 & RR2 & RR3).
    assert (EREQ : req_zc items size = items * size)
      by (apply ZcHookA.zc_reqA; [lia| lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX in HN; lia]).
    (* the unwinder at malloc *)
    assert (UNW : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aunw m L RNG lo AMALLOC_PC (Z_to_bv 64 SP) s0
                    (Z_to_bv 64 rr) []).
    { left. rewrite !unsigned_lit by lia. split; [lia|]. split.
      - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.uc_stop. intros (X1 & _). lia.
      - split; [cbn; lia|]. split; [exact (proj1 (Forall_forall _ _) U2 rr IRR)| exact FSTK]. }
    (* the hook's run, then the replay of its one event *)
    pose proof (ZcHookA.zc_zalloc_hookA_ok AI RESV G0 L RNG (sd_alloc_n D t) s LH m (Z_to_bv 64 rr) gp t0 t1 t2 s0 s1 a0
                  a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc SP lo items size [] HA RV CIH CIE MI ST
                  LOA ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK; lia) SP16 STOP UNW ltac:(lia) ltac:(rewrite unsigned_lit by lia; lia)
                  ltac:(rewrite unsigned_lit by lia; exact RR3) RT EERR AEF SCH ltac:(cbn [d_alloc_n sd_alloc_n]; lia) CFG
                  HI HS ltac:(lia) FSTK FIMG) as HK.
    destruct (aef_bit (d_sched32 D) (sched_ext (d_cfg D)) t) eqn:BIT; cbn [ZdInitModelHzU.zev_of_r];
      [ eapply (za_replay_genZ t (ZD t) None RNG D s _ items size rest K Q _); [cbn; rewrite BIT; reflexivity| exact HK|]
      | eapply (za_replay_genZ t (ZA (Z.to_N t) (req_zc items size)) (Some (Z.to_N t, G0 t)) RNG D s _ items size rest K Q _);
          [cbn; rewrite BIT; reflexivity| exact HK|] ].
    all: intros d' s' RNG' ms' POST.
    all: unfold ZcHookA.zc_zalloc_postA in POST.
    all: destruct POST as (FPLE & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & nb & NL & EMS & ED
                           & HNB & HP' & PSO & HBLK & AEF' & MI' & ST' & RT' & ERR' & HPR).
    all: subst ms' d'; rewrite ZdInitHookA1.cont_dA.
    (* the caller's cells and shadow across the hook *)
    all: assert (FCL' : Forall (fun c => rw_cells psegs m' (fst c) (snd c)) CL).
    all: try (eapply Forall_impl; [| exact FCL]; intros [A cs] [RW BL]; cbn [fst snd] in RW, BL |- *;
              eapply (ZdInitHookA1.hk_rw_cellsA AI); [exact HPR| exact RW|]; intros x Hx;
              destruct BL as [(blk & IN & B1 & B2)|(B1 & B2)];
              [ pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA IN)
                  as (BB & _ & BT);
                split; [right; right; left; exists blk; split; [exact IN| lia]|];
                unfold ZcHkStmtIA.zcXA, PAEF_BLOCK, RERRNO_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in *;
                lia
              | split; [left; lia|];
                unfold ZcHkStmtIA.zcXA, PAEF_BLOCK, RERRNO_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in *;
                lia ]).
    all: assert (FSH' : Forall (fun r => shz0 psegs m' (fst r) (snd r)) SH).
    all: try (eapply Forall_impl; [| exact FSH]; intros [P len] (SZ & (blk & IN & B1 & B2) & P0 & L0); cbn [fst snd] in *;
              eapply (hk_shz0Z L RNG (psa_m s) L RNG' (psa_m s') LH NL SP ZcHkStmtIA.zcXA m m' blk P len HA HP' IN HPR);
              [ intros a XA; unfold ZcHkStmtIA.zcXA, PAEF_BLOCK, RERRNO_A,
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in *; lia
              | exact B1| exact B2| exact P0| exact L0| exact SZ ]).
    (* the outcome *)
    - (* denied *)
      destruct HNB as [-> ->].
      exact (KONT None s' RNG' m' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 eq_refl FPLE HP' PSO I (conj AEF' ERR')
                  MI' ST' RT' HPR FCL' FSH').
    - (* granted: the grant's block and body *)
      destruct HNB as (EB & p & A & -> & ->).
      destruct (HBLK _ (or_introl eq_refl)) as ((body & BODY) & FRB & FRBS).
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr] in BODY, FRB, FRBS.
      assert (LBODY : length body = Z.to_nat (items * size)) by (destruct BODY as [[[W _] _] _]; exact W).
      rewrite EREQ in HP'.
      rewrite EREQ.
      exact (KONT (Some (p, A, body)) s' RNG' m' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 eq_refl FPLE HP' PSO
                  (conj BODY LBODY) (conj AEF' ERR') MI' ST' RT' HPR FCL' FSH').
  Qed.
End HookStep.

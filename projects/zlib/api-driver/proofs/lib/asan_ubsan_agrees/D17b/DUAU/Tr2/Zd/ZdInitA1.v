(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                               1 border Require(s) re-pointed at the twin's D17b/ texts, 3 line(s) changed; nothing else differs *)
(* BOTH-image text Both/DUA/Zd/ZdInitA1.v (b5 (                ), seat of             ,           ), handed in in
                            NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts, judged literals (rules r7), return addresses by the function map
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* reloc14 352ef6a4a33249eee80a2d97483e3f7e *)
(*              (ASan deflate, deflateInit2_'s whole call,           ): one zalloc hook call at the REPLAY level (U's
   DU/Zd/ZdInitHookU.di_za on the ASan image). deflateInit2_'s model run is a function of five schedule bits
   (ZdInitModelU.dinit_run, model only) whose log is replayed while the machine runs; at each zalloc hook the next event
   is ZdInitHookU.zev_of (a denial ZD, or a grant ZA). The replay's table keeps the counter of the call's start, while
   the machine's           tick has advanced by one per hook: [za_replayA] runs pc-inflate's A_hookFW.zalloc_hookA_ok at
   the table with the counter set to the hook's tick t (U's dd beside d): the hook's run under zliftD is the replay of
   its one event, then the tick store; the replay is moved back to the table at the call's counter
   (ZLiftSplitA.replayD_trevA), the counter is kept (replayD_keepsA), and the replay of the rest runs at the hook's
   table. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZLiftSplitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookFW.   (* b5: the walk's result is in the W text *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitHookU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj).

(** the counter written back over a table whose counter it was *)
Lemma sd_alloc_n_back3A : forall (d1 : DS) n t x, d_alloc_n d1 = n -> sd_alloc_n (sd_alloc_n (sd_alloc_n d1 t) x) n = d1.
Proof. intros d1 n t x E. destruct d1. cbn in E |- *. subst. reflexivity. Qed.

Section ZaReplay.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation RP := (replayD (amallocD RESV) afreeD (T:=DslZlib.zt) (H:=DslZlib.zobj)).

  (** the hook at tick [t] against any one-event run of zalloc under hooksD *)
  Lemma za_replay_genA : forall {C} (t : Z) (ev : zev) (res : option (N * (Z -> Z)))
      (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB : list ablock) (m : mem)
      (ra gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (sp lo items size : Z) (rest : list zev) (K : MDA C) Q,
    zalloc (hooksD req_fa G0) items size (mkG t (d_sched32 d) (d_cfg d) [])
      = Prog.MRet (res, mkG (DslBytes.m32 (t + 1)) (d_sched32 d) (d_cfg d) [ev]) ->
    A_hookStmt.zalloc_hookA AI RESV G0 ->
    AHEAPa L RNG (psa_m s) LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
    A_hookStmt.hook_ciA CI ->
    mem_inv psegs m -> stk psegs m lo sp -> ATOP + 4096 <= lo -> lo <= sp - A_hookStmt.HOOK_STACK_A -> sp mod 16 = 0 ->
    sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA]
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m (sd_alloc_n d t) ->
    0 <= d_sched32 d < 2^32 -> 0 <= t < 2^32 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
    0 <= items < 2^32 -> 0 <= size < 2^32 ->
    A_hookStmt.HOOK_HDR_A + items * size <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AREQMAX ->
    rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    (forall d' s' RNG' ms',
       A_hookStmt.zalloc_hook_postA AI ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG (sd_alloc_n d t) s LB sp lo
         items size m (res, d') s' RNG' ms' ->
       implMDA RNG' (bindD (RP rest) (fun _ => K) (sd_alloc_n d' (d_alloc_n d))) s' Q ms') ->
    implMDA RNG (bindD (RP (ev :: rest)) (fun _ => K) d) s Q
      (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items) (Z_to_bv 64 size)
               a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_hookStmt.A_FA_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros C t ev res L RNG d s LB m ra gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
      sp lo items size rest K Q RUN ZAH HA RV CIH MI ST LOA LOS SP16 STOP U2 U1 RT AEF SCH AN CFG HI HS HN FSTK FIMG KONT.
    pose proof (ZAH L RNG (sd_alloc_n d t) s LB m ra gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 F fc sp lo items size HA RV CIH MI ST LOA LOS SP16 STOP U2 U1 RT AEF SCH AN CFG HI HS HN FSTK
                  FIMG) as H.
    apply (proj1 (ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_fa G0 (fun hk => zalloc hk items size) (sd_alloc_n d t)
                    res _ RNG s _ _ RUN)) in H.
    cbn [zg_log zg_tick rev app] in H.
    apply ZLiftSplitA.implMDA_bindD_invA in H.
    pose proof (ZLiftSplitA.replayD_trevA (amallocD RESV) afreeD (fun d0 => sd_alloc_n d0 t)
                  ltac:(intros d0; reflexivity) ltac:(intros d0 bs; destruct d0; reflexivity) [ev] RNG d s _ _ H) as H'.
    clear H.
    apply (ZLiftSplitA.replayD_keepsA (amallocD RESV) afreeD [ev]) in H'.
    (* the goal: the event's replay, then the rest's, then K *)
    refine (ZLiftSplitA.implMDA_bindD_congA _ _ (bindD (RP [ev]) (fun _ => RP rest)) _ _ _ _ _ _ _ _ _).
    { intros Q1 sX RNG1 ms1 HQ. exact (ZLiftSplitA.replayD_appA (amallocD RESV) afreeD [ev] rest RNG1 d sX Q1 ms1 HQ). }
    { intros a1 d1 sX RNG1 ms1 HX. exact HX. }
    apply ZLiftSplitA.implMDA_bindD_assoc_revA.
    eapply ZLiftSplitA.implMDA_bindD_fwdA; [exact H'|].
    intros [] d1 sX RNG1 ms1 ((ES & EC & EN) & H1). cbn [fst snd ZLiftSplitA.liftTA] in ES, EC, EN, H1.
    change (evtF psegs RNG1 (A_hookStmt.zalloc_hook_postA AI ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG
                               (sd_alloc_n d t) s LB sp lo items size m
                               (res, sd_alloc_n (sd_alloc_n d1 t) (DslBytes.m32 (t + 1))) sX RNG1) ms1) in H1.
    apply A_zallocA.implMDA_prefix. eapply evtF_mono; [exact H1|]. intros ms' HQ.
    pose proof (KONT _ _ _ _ HQ) as K1.
    rewrite (sd_alloc_n_back3A d1 (d_alloc_n d) t _ EN) in K1. exact K1.
  Qed.

  (** [za_replayA]: at the zalloc hook's entry at tick [t], the replay of the event the schedule bit gives *)
  Lemma za_replayA : forall {C} (t : Z) (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB : list ablock) (m : mem)
      (ra gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (sp lo items size : Z) (rest : list zev) (K : MDA C) Q,
    AHEAPa L RNG (psa_m s) LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
    A_hookStmt.hook_ciA CI ->
    mem_inv psegs m -> stk psegs m lo sp -> ATOP + 4096 <= lo -> lo <= sp - A_hookStmt.HOOK_STACK_A -> sp mod 16 = 0 ->
    sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA]
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m (sd_alloc_n d t) ->
    0 <= d_sched32 d < 2^32 -> 0 <= t < 2^32 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
    0 <= items < 2^32 -> 0 <= size < 2^32 ->
    A_hookStmt.HOOK_HDR_A + items * size <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AREQMAX ->
    rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    (* the hook's result is the model's: NULL exactly when the schedule bit denies *)
    (forall d' s' RNG' ms',
       A_hookStmt.zalloc_hook_postA AI ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG (sd_alloc_n d t) s LB sp lo
         items size m (if aef_bit (d_sched32 d) (sched_ext (d_cfg d)) t then None else Some (Z.to_N t, G0 t), d')
         s' RNG' ms' ->
       implMDA RNG' (bindD (RP rest) (fun _ => K) (sd_alloc_n d' (d_alloc_n d))) s' Q ms') ->
    implMDA RNG
      (bindD (RP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitHookU.zev_of (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) t) t items size :: rest)) (fun _ => K) d)
      s Q
      (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items) (Z_to_bv 64 size)
               a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_hookStmt.A_FA_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros C t L RNG d s LB m ra gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
      sp lo items size rest K Q HA RV CIH MI ST LOA LOS SP16 STOP U2 U1 RT AEF SCH AN CFG HI HS HN FSTK FIMG KONT.
    revert KONT. destruct (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) t) eqn:BIT; intros KONT; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitHookU.zev_of].
    - eapply (za_replay_genA t (ZD t) None); [cbn; rewrite BIT; reflexivity| exact (A_hookFW.zalloc_hookA_ok AI RESV G0)
        | exact HA| exact RV| exact CIH| exact MI| exact ST| exact LOA| exact LOS| exact SP16| exact STOP| exact U2| exact U1
        | exact RT| exact AEF| exact SCH| exact AN| exact CFG| exact HI| exact HS| exact HN| exact FSTK| exact FIMG| exact KONT].
    - eapply (za_replay_genA t (ZA (Z.to_N t) (req_fa items size)) (Some (Z.to_N t, G0 t)));
        [cbn; rewrite BIT; reflexivity| exact (A_hookFW.zalloc_hookA_ok AI RESV G0)
        | exact HA| exact RV| exact CIH| exact MI| exact ST| exact LOA| exact LOS| exact SP16| exact STOP| exact U2| exact U1
        | exact RT| exact AEF| exact SCH| exact AN| exact CFG| exact HI| exact HS| exact HN| exact FSTK| exact FIMG| exact KONT].
  Qed.
End ZaReplay.

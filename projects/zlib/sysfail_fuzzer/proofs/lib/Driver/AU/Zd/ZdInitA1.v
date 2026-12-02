(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import FreeShadowLaw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.

 

 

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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ZLiftSplitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require HookStateAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookFWS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdInitHookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA DslZlibS.zt DslZlibS.zobj).

 
Lemma sd_alloc_n_back3A : forall (d1 : DS) n t x, d_alloc_n d1 = n -> sd_alloc_n (sd_alloc_n (sd_alloc_n d1 t) x) n = d1.
Proof. intros d1 n t x E. destruct d1. cbn in E |- *. subst. reflexivity. Qed.

Section ZaReplay.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Context `{!FreeShadowLaw AI}.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation RP := (replayD (amallocD RESV) afreeD (T:=DslZlibS.zt) (H:=DslZlibS.zobj)).

   
  Lemma za_replay_genA : forall {C} (t : Z) (ev : zev) (res : option (N * (Z -> Z)))
      (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB : list ablock) (m : mem)
      (ra gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (sp lo items size : Z) (rest : list zev) (K : MDA C) Q,
    zalloc (hooksD req_fa G0) items size (mkG t (d_sched32 d) (d_cfg d) [])
      = Prog.MRet (res, mkG (DslBytes.m32 (t + 1)) (d_sched32 d) (d_cfg d) [ev]) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmtS.zalloc_hookA AI RESV G0 ->
    AHEAPa L RNG (psa_m s) LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L RESV ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_ciA CI ->
    mem_inv psegsAUS m -> stk psegsAUS m lo sp -> ATOP + 4096 <= lo -> lo <= sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_STACK_A -> sp mod 16 = 0 ->
    sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_HOOK_MRA]
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L) ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
    aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m (sd_alloc_n d t) ->
    0 <= d_sched32 d < 2^32 -> 0 <= t < 2^32 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
    0 <= items < 2^32 -> 0 <= size < 2^32 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_HDR_A + items * size <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX ->
    rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (forall d' s' RNG' ms',
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmtS.zalloc_hook_postA AI ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG (sd_alloc_n d t) s LB sp lo
         items size m (res, d') s' RNG' ms' ->
       implMDA RNG' (bindD (RP rest) (fun _ => K) (sd_alloc_n d' (d_alloc_n d))) s' Q ms') ->
    implMDA RNG (bindD (RP (ev :: rest)) (fun _ => K) d) s Q
      (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items) (Z_to_bv 64 size)
               a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_FA_ZALLOC) fc None m (seg_rom psegsAUS)).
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
     
    refine (ZLiftSplitA.implMDA_bindD_congA _ _ (bindD (RP [ev]) (fun _ => RP rest)) _ _ _ _ _ _ _ _ _).
    { intros Q1 sX RNG1 ms1 HQ. exact (ZLiftSplitA.replayD_appA (amallocD RESV) afreeD [ev] rest RNG1 d sX Q1 ms1 HQ). }
    { intros a1 d1 sX RNG1 ms1 HX. exact HX. }
    apply ZLiftSplitA.implMDA_bindD_assoc_revA.
    eapply ZLiftSplitA.implMDA_bindD_fwdA; [exact H'|].
    intros [] d1 sX RNG1 ms1 ((ES & EC & EN) & H1). cbn [fst snd ZLiftSplitA.liftTA] in ES, EC, EN, H1.
    change (evtF psegsAUS RNG1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmtS.zalloc_hook_postA AI ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG
                               (sd_alloc_n d t) s LB sp lo items size m
                               (res, sd_alloc_n (sd_alloc_n d1 t) (DslBytes.m32 (t + 1))) sX RNG1) ms1) in H1.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. eapply evtF_mono; [exact H1|]. intros ms' HQ.
    pose proof (KONT _ _ _ _ HQ) as K1.
    rewrite (sd_alloc_n_back3A d1 (d_alloc_n d) t _ EN) in K1. exact K1.
  Qed.

   
  Lemma za_replayA : forall {C} (t : Z) (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB : list ablock) (m : mem)
      (ra gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (sp lo items size : Z) (rest : list zev) (K : MDA C) Q,
    AHEAPa L RNG (psa_m s) LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L RESV ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_ciA CI ->
    mem_inv psegsAUS m -> stk psegsAUS m lo sp -> ATOP + 4096 <= lo -> lo <= sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_STACK_A -> sp mod 16 = 0 ->
    sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_HOOK_MRA]
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L) ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
    aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m (sd_alloc_n d t) ->
    0 <= d_sched32 d < 2^32 -> 0 <= t < 2^32 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
    0 <= items < 2^32 -> 0 <= size < 2^32 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_HDR_A + items * size <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX ->
    rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
     
    (forall d' s' RNG' ms',
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmtS.zalloc_hook_postA AI ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG (sd_alloc_n d t) s LB sp lo
         items size m (if aef_bit (d_sched32 d) (sched_ext (d_cfg d)) t then None else Some (Z.to_N t, G0 t), d')
         s' RNG' ms' ->
       implMDA RNG' (bindD (RP rest) (fun _ => K) (sd_alloc_n d' (d_alloc_n d))) s' Q ms') ->
    implMDA RNG
      (bindD (RP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitHookU.zev_of (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) t) t items size :: rest)) (fun _ => K) d)
      s Q
      (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items) (Z_to_bv 64 size)
               a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_FA_ZALLOC) fc None m (seg_rom psegsAUS)).
  Proof.
    intros C t L RNG d s LB m ra gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
      sp lo items size rest K Q HA RV CIH MI ST LOA LOS SP16 STOP U2 U1 RT AEF SCH AN CFG HI HS HN FSTK FIMG KONT.
    revert KONT. destruct (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) t) eqn:BIT; intros KONT; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitHookU.zev_of].
    - eapply (za_replay_genA t (ZD t) None); [cbn; rewrite BIT; reflexivity| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookFWS.zalloc_hookA_ok AI RESV G0)
        | exact HA| exact RV| exact CIH| exact MI| exact ST| exact LOA| exact LOS| exact SP16| exact STOP| exact U2| exact U1
        | exact RT| exact AEF| exact SCH| exact AN| exact CFG| exact HI| exact HS| exact HN| exact FSTK| exact FIMG| exact KONT].
    - eapply (za_replay_genA t (ZA (Z.to_N t) (req_fa items size)) (Some (Z.to_N t, G0 t)));
        [cbn; rewrite BIT; reflexivity| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookFWS.zalloc_hookA_ok AI RESV G0)
        | exact HA| exact RV| exact CIH| exact MI| exact ST| exact LOA| exact LOS| exact SP16| exact STOP| exact U2| exact U1
        | exact RT| exact AEF| exact SCH| exact AN| exact CFG| exact HI| exact HS| exact HN| exact FSTK| exact FIMG| exact KONT].
  Qed.
End ZaReplay.

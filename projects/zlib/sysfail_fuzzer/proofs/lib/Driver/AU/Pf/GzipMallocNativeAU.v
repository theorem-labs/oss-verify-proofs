(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_hookStmt A_aefDenyA A_tmallocStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_aefDenyAW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require F_errno_location.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipMallocNativeSpecAU.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
Local Notation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n).
#[local] Abbreviation MDSA := (DslMonad.MD PStateA aptrA DslZlibS.zt DslZlibS.zobj).

Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

Section TmKit.
  Context {rc : runConstT}.

   
  Lemma tmk_uchain_stop : forall (m m' : mem) top pc prev frame k tr,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.uchain m top pc prev frame k tr ->
    ~ (prev < frame /\ frame < top - 16 /\ frame mod 8 = 0 /\ (0 < k)%nat) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.uchain m' top pc prev frame k tr.
  Proof.
    intros m m' top pc prev frame k tr H N.
    destruct H; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.uc_stop; assumption | exfalso; apply N; repeat split; assumption..].
  Qed.

   
  Lemma tmk_getD : forall {A} RNG (f : DSA -> MDSA A) (d : DSA) s Q ms,
    implMDA RNG (f d d) s Q ms -> implMDA RNG (bindD getD f d) s Q ms.
  Proof.
    intros A RNG f d s Q ms H. unfold bindD, getD.
    eapply (implMDA_bind RNG _ _ s (fun a s' RNG' ms' => a = (d, d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.

  Lemma tmk_modify_ret : forall {B} RNG (f : DSA -> DSA) (b : B) (d : DSA) s Q ms,
    evtF psegsAUS RNG (Q (b, f d) s RNG) ms ->
    implMDA RNG (bindD (DslPrimD.modify f) (fun _ => DslPrimD.ret b) d) s Q ms.
  Proof.
    intros B RNG f b d s Q ms H. unfold bindD, DslPrimD.modify, modifyD, DslPrimD.ret, retD.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, f d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. apply implMDA_ret. exact H.
  Qed.

  Lemma tmk_liftP_bind : forall {A B} RNG (ma : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) (f : A -> MDSA B)
      (d : DSA) s (Q1 : A -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG ma s Q1 ms ->
    (forall a s' RNG' ms', Q1 a s' RNG' ms' -> implMDA RNG' (f a d) s' Q ms') ->
    implMDA RNG (bindD (liftP ma) f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD, liftP.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => snd p = d /\ Q1 (fst p) s' RNG' ms')).
    - eapply implMDA_bind; [exact H|]. intros a s' RNG' ms' HQ. apply implMDA_ret. apply evtF_done.
      split; [reflexivity| exact HQ].
    - intros [a d'] s' RNG' ms' [E HQ]. cbn [fst snd] in E, HQ |- *. subst d'. apply K. exact HQ.
  Qed.

  Lemma tmk_bindD : forall {A B} RNG (ma : MDSA A) (f : A -> MDSA B) (d : DSA) s
      (Q1 : A * DSA -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply implMDA_bind; [exact H|]. intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.

  Lemma tmk_ret_then : forall {B} RNG (X : unit -> MDSA B) (d : DSA) s Q ms,
    implMDA RNG (X tt d) s Q ms -> implMDA RNG (bindD (DslPrimD.ret tt) X d) s Q ms.
  Proof.
    intros B RNG X d s Q ms H. unfold bindD, DslPrimD.ret, retD.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.
End TmKit.

Section TmallocF.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

   
  Local Ltac tm_hide_l a b c d e f g h i j k l m n :=
    hide a; hide b; hide c; hide d; hide e; hide f; hide g; hide h; hide i; hide j; hide k; hide l; hide m; hide n.
  Local Ltac tm_unhide_l a b c d e f g h i j k l m n :=
    unhide a; unhide b; unhide c; unhide d; unhide e; unhide f; unhide g; unhide h; unhide i; unhide j; unhide k; unhide l; unhide m; unhide n.

  Theorem tramp_mallocA_ok : GzipMallocNativeSpecAU.tramp_mallocA AI RESV.
  Proof.
    unfold GzipMallocNativeSpecAU.tramp_mallocA.
    intros L RNG d s LB m ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
      sp lo n tr HA RV CIH MI ST LOA LOS SP16 STOP UNW S0N RALO RANE RT AEF ERN SCH AN CFG HN FSTK FIMG FERR.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    unfold TMALLOC_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK in LOS.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
    assert (SPI : AddrAUS.img_hi <= sp - 16) by lia.
     
    let v := eval vm_compute in tm_errno in assert (EAV : tm_errno = v) by (vm_compute; reflexivity).
    rewrite EAV in ERN, FERR.
    destruct AEF as (AR0 & NC0 & EL0 & (rest & RL & EXT0)).
    unfold PAEF_BLOCK, PAEF_EXT in AR0, NC0, EL0, EXT0.
     
    match type of EXT0 with rw_cells _ _ _ [CB ?k ?l] =>
      let v := eval vm_compute in (Z.of_nat k) in
      assert (XSZ : Z.of_nat (cells_size [CB k l]) = v) by (vm_compute; reflexivity) end.
    destruct CIH as ((iva & Hiva & Av1 & Av2) & (ivx & Hivx & Xv1 & Xv2) & (ive & Hive & Ev1 & Ev2)).
    unfold PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX in Av1, Av2, Xv1, Xv2.
    rewrite EAV in Ev1, Ev2.
    pose proof (munch_refl [(sp - 16, sp); (tm_errno, tm_errno + 4)] m) as MU. rewrite EAV in MU.
    pose proof (wmono_refl psegsAUS m) as WM.
     
    assert (FFR : rng RNG (sp - 16) 16) by (eapply rng_sub; [exact FSTK| lia| lia]).

    unfold ZHooksS.zliftS. apply tmk_getD.
    cbn [ZHooksS.gh_malloc ZHooksS.hooksS ZHooksS.tramp_alloc ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sched32
         ZHooksS.gs_cfg ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_log ZHooksS.gs_with].
    unfold ZHooksS.tramp_alloc, ZHooksS.gs0.
    cbn [ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_log ZHooksS.gs_with].
    apply A_zallocA.implMDA_prefix.
    unfold A_TRAMP_MALLOC.

     
    hide AR0; hide NC0; hide EL0; hide EXT0.
    zstep. carve_frame 16%nat ST. zstep. zstep. zstep.
    zstep.
    unhide AR0; unhide NC0; unhide EL0; unhide EXT0.
    lazymatch type of MU with munch _ _ ?mc =>
      assert (AR : rw_cells psegsAUS mc AddrAUS.d_tramp_armed [C1 (Z_to_bv 8 1)])
        by (eapply rw_cells_transport; [exact AR0| exact MU| exact WM| cbn; lia]);
      (match type of NC0 with rw_cells _ _ ?X ?cs =>
         assert (NC : rw_cells psegsAUS mc X cs) by (eapply rw_cells_transport; [exact NC0| exact MU| exact WM| cbn; lia]) end);
      (match type of EL0 with rw_cells _ _ ?X ?cs =>
         assert (EL : rw_cells psegsAUS mc X cs) by (eapply rw_cells_transport; [exact EL0| exact MU| exact WM| cbn; lia]) end);
      (match type of EXT0 with rw_cells _ _ ?X ?cs =>
         assert (EXT : rw_cells psegsAUS mc X cs)
           by (eapply rw_cells_transport; [exact EXT0| exact MU| exact WM| rewrite XSZ; cbn; lia]) end)
    end.
    clear AR0 NC0 EL0 EXT0.
    eapply evtF_cut.
    { eapply aef_alloc_deny_specA; [exact AR | exact NC | exact EL | exact EXT | exact SCH | exact AN
                                   | apply A_hookF.sched_ext_okA; exact CFG | exact MI | exact FIMG]. }
    cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mD & E1 & MUD & WMD & MID & NCD).
    subst ms1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k)) with (Z_to_bv 64 k) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    unfold PAEF_BLOCK in MUD, NCD.

    assert (ST2 : stk psegsAUS mD lo (sp + -16)) by (eapply stk_transport_disjoint; [exact ST| exact MUD| exact WMD| cbn; lia]).
    assert (AR2 : rw_cells psegsAUS mD AddrAUS.d_tramp_armed [C1 (Z_to_bv 8 1)])
      by (eapply rw_cells_transport; [exact AR| exact MUD| exact WMD| cbn; lia]).
    match type of EL with rw_cells _ _ ?X ?cs =>
      assert (EL2 : rw_cells psegsAUS mD X cs) by (eapply rw_cells_transport; [exact EL| exact MUD| exact WMD| cbn; lia]) end.
    match type of EXT with rw_cells _ _ ?X ?cs =>
      assert (EXT2 : rw_cells psegsAUS mD X cs)
        by (eapply rw_cells_transport; [exact EXT| exact MUD| exact WMD| rewrite XSZ; cbn; lia]) end.
    match type of FR with rw_cells _ _ ?X ?cs =>
      assert (FR2 : rw_cells psegsAUS mD X cs) by (eapply rw_cells_transport; [exact FR| exact MUD| exact WMD| cbn; lia]) end.
    match type of ERN with rw_cells _ _ ?X ?cs =>
      assert (ERN2 : rw_cells psegsAUS mD X cs) by (eapply rw_cells_transport; [exact ERN| exact MUD| exact WMD| cbn; lia]) end.
    clear AR EL EXT FR ST ERN.
    pose proof (A_hookF.munch_app2A _ _ _ _ _ MU MUD) as MUA. pose proof (wmono_trans psegsAUS _ _ _ WM WMD) as WMA.
    clear MU MUD WM WMD. cbn [app] in MUA.

    assert (HAD : AHEAPa L RNG (psa_m s) LB mD).
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI L RNG (psa_m s) LB m mD _ HA MUA WMA _).
      cbn [app]. constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd].
      - left; left; lia.
      - left; right; left. exists ive. split; [exact Hive| lia].
      - left; right; left. exists iva. split; [exact Hiva| lia]. }
    destruct (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:BIT.
    - cbn [Z.b2z].
        zstep. brF_f Br. clear Br.
      zstep.
      eapply evtF_cut.
      { change psegsAUS with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_errno_location.errno_location_spec. exact FIMG. }
      cbv beta. intros ms2 E2.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_errno_location.errno_location_post in E2. subst ms2.
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs with psegsAUS.
      lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
        replace (ret_pc (Z_to_bv 64 k)) with (Z_to_bv 64 k) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      lazymatch type of EAV with _ = ?v =>
        replace (bv_unsigned (Z_to_bv 64 RATP_A) + -164) with v by (vm_compute; reflexivity) end.
      zstep. zstep.
      zstep. zstep. zstep. release_frame FR2 ST2 sp. zstep. zstep.
        apply evtF_done.
      cbn [rev app ZHooksS.gs_log ZHooksS.gs_with ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs_errno replayD].
      apply tmk_ret_then. apply tmk_modify_ret. apply evtF_done.
      unfold tramp_malloc_postA. cbv beta iota.
      split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl|].
      do 15 eexists. exists (@nil (N * (aptrA * Z))), (@nil ablock), SysState.ENOMEM.
      rewrite ?EAV.
      split; [reflexivity|].
      split; [cbn [app]; destruct d; reflexivity|].
      split; [repeat split; reflexivity|].
      assert (HAF : AHEAPa L RNG (psa_m s) LB ltac:(lazymatch type of MUA with munch _ _ ?mf => exact mf end)).
      { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI L RNG (psa_m s) LB m _ _ HA MUA WMA _).
        constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd].
        - left; left; lia.
        - left; right; left. exists ive. split; [exact Hive| lia].
        - left; right; left. exists iva. split; [exact Hiva| lia]. }
      split; [cbn [app]; exact HAF|].
      split; [reflexivity|].
      split; [intros ? []|].
      split.
      { unfold aef_cells. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_t sd_blocks].
        split; [exact AR2|]. split; [exact NCD|]. split; [exact EL2|]. exists rest. split; [exact RL| exact EXT2]. }
      split; [eassumption|].
      split; [eassumption|]. split; [eassumption|].
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HAF RT)|].
      intros a Ha HC HX. unfold tm_XA, PAEF_BLOCK in HX. rewrite EAV in HX.
      destruct (A_zallocA.client_lo AI _ _ _ _ _ _ _ HA HC) as [HS'|HS'];
        (split; [apply MUA; rewrite wa_unsigned by lia; cbn [outside app]; repeat split; try exact I; lia| apply WMA]).
    - cbn [Z.b2z].
        zstep. brF_t Br. clear Br.
      zstep. zstep. zstep. release_frame FR2 ST2 sp. zstep.
      zstep.
        apply evtF_done.
      cbn [rev app ZHooksS.gs_log ZHooksS.gs_with ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs_errno replayD].
       
      specialize (UNW eq_refl).
      assert (UNW2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aunw mD L RNG lo
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC (Z_to_bv 64 sp) s0 ra tr).
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aunw in UNW |- *.
        rewrite ?unsigned_lit in UNW |- * by lia.
        destruct UNW as [(U1 & UC & UL & UI & UR) | U]; [left | right; exact U].
        split; [exact U1|]. split; [| split; [exact UL| split; [exact UI| exact UR]]].
        destruct (Z_lt_ge_dec (bv_unsigned s0) (sp + 16)) as [NEAR | FAR].
        - apply (tmk_uchain_stop _ _ _ _ _ _ _ _ UC). intros (P1 & _ & P3 & _).
          clear - NEAR S0N SP16 P1 P3. Z.div_mod_to_equations; lia.
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.uchain_frame; [exact UC|].
          intros x Hx. apply MUA. rewrite wa_unsigned by lia. cbn [outside]. repeat split; try exact I; lia. }
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC in RANE.
      pose (MP := fun (st' : astate) (RNG' : footprint) (ms' : machine_state) (p : aptrA) =>
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.amalloc_post CI AHEAPa L RNG
          ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          F fc (psa_m s) LB n lo mD (st', Some p) RNG' ms').
      eapply (tmk_bindD RNG _ _ d s (fun pr s' RNG' ms' => exists p,
        snd pr = sd_blocks d ((Z.to_N (d_alloc_n d), (p, n)) :: d_blocks d) /\ psa_so s' = psa_so s
        /\ MP (psa_m s') RNG' ms' p)).
      { eapply (tmk_liftP_bind RNG (amallocD RESV n) _ d s
                 (fun (r : option aptrA) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
                    match r with
                    | Some p => psa_so s' = psa_so s /\ MP (psa_m s') RNG' ms' p
                    | None => False
                    end)).
        { apply implMDA_amalloc.
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_epost_mono.
          - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_malloc AI L RNG
                      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (psa_m s) LB n lo tr RESV);
              rewrite ?unsigned_lit by lia;
              unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK,
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC.
            all: first [ exact HAD | exact MID | exact ST2 | exact RV | exact UNW2 | reflexivity | (f_equal; lia)
                       | (eapply rng_sub; [exact FSTK| lia| lia])
                       | (Z.div_mod_to_equations; lia) | lia ].
          - intros [st' r] RNG' ms' PO. destruct r as [p|]; [|exact I]. cbn [fst snd]. split; [reflexivity| exact PO]. }
        { intros r s' RNG' ms' HQ1. destruct r as [p|]; [|contradiction]. destruct HQ1 as [SOE PO].
          apply tmk_modify_ret. apply evtF_done. exists p. split; [reflexivity|]. split; [exact SOE| exact PO]. } }
      intros u d1 s' RNG' ms' (p & E & SOE & PO). unfold MP in PO. clear MP.
      destruct PO as (LE & t0m & t1m & t2m & a0m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & m2
                      & EMS & MI2 & ST3 & HPR & RR).
      subst ms'. cbn [snd] in RR, E. subst d1.
      destruct RR as (A & junk2 & EA & BR & HA2 & BLK & RA & RAS & _). subst a0m.
      apply tmk_modify_ret.
      change (seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs) with (seg_rom psegsAUS).
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs with psegsAUS in MI2, ST3, BLK.
      rewrite unsigned_lit in HPR, ST3 by lia.
      apply evtF_done.
      assert (KP : forall x, 0 <= x < 2^64 ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LB sp x ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS mD m2 x)
        by (intros x Hx HC; destruct (HPR x Hx HC) as [E2 W2]; apply A_zallocA.rd_keep_eq; [exact E2| exact W2]).
      assert (AR3 : rw_cells psegsAUS m2 AddrAUS.d_tramp_armed [C1 (Z_to_bv 8 1)])
        by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep psegsAUS mD m2 _ _ AR2);
            intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply KP; [lia| right; left; exists iva; split; [exact Hiva| lia]]).
      match type of NCD with rw_cells _ _ ?X ?cs =>
        assert (NC3 : rw_cells psegsAUS m2 X cs)
          by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep psegsAUS mD m2 _ _ NCD);
              intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply KP; [lia| right; left; exists iva; split; [exact Hiva| lia]]) end.
      match type of EL2 with rw_cells _ _ ?X ?cs =>
        assert (EL3 : rw_cells psegsAUS m2 X cs)
          by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep psegsAUS mD m2 _ _ EL2);
              intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply KP; [lia| right; left; exists iva; split; [exact Hiva| lia]]) end.
      match type of ERN2 with rw_cells _ _ ?X ?cs =>
        assert (ERN3 : rw_cells psegsAUS m2 X cs)
          by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep psegsAUS mD m2 _ _ ERN2);
              intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply KP; [lia| right; left; exists ive; split; [exact Hive| lia]]) end.
      match type of EXT2 with rw_cells _ _ ?X ?cs =>
        assert (EXT3 : rw_cells psegsAUS m2 X cs)
          by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep psegsAUS mD m2 _ _ EXT2);
              intros x Hx; rewrite XSZ in Hx; apply KP; [lia| right; left; exists ivx; split; [exact Hivx| lia]]) end.
      unfold tramp_malloc_postA. cbv beta iota.
      split; [exact LE|].
      exists t0m, t1m, t2m, a1m, a2m, a3m, a4m, a5m, a6m, a7m, t3m, t4m, t5m, t6m, m2,
             [(Z.to_N (d_alloc_n d), (p, n))], [HB p A n], (DslZlibS.zt_errno (d_t d)).
      rewrite ?EAV.
      split; [reflexivity|].
      split; [cbn [app]; destruct d; reflexivity|].
      split; [split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; exists p, A; split; reflexivity|].
      split; [cbn [app]; exact HA2|].
      split; [exact SOE|].
      split.
      { intros blk [<-|[]]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr].
        split; [exists junk2; exact BLK|]. split; [exact RA| exact RAS]. }
      split.
      { unfold aef_cells. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_t sd_blocks].
        split; [exact AR3|]. split; [exact NC3|]. split; [exact EL3|]. exists rest. split; [exact RL| exact EXT3]. }
      split; [exact ERN3|].
      split; [exact MI2|]. split; [exact ST3|].
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA2 RT)|].
      intros a Ha HC HX. unfold tm_XA, PAEF_BLOCK in HX. rewrite EAV in HX.
      destruct (HPR a Ha HC) as [E2 W2].
      destruct (A_zallocA.client_lo AI _ _ _ _ _ _ _ HA HC) as [HS'|HS'];
        (split; [rewrite E2; apply MUA; rewrite wa_unsigned by lia; cbn [outside app]; repeat split; try exact I; lia
                | intro WV; apply W2; exact (WMA _ WV)]).
  Qed.

End TmallocF.

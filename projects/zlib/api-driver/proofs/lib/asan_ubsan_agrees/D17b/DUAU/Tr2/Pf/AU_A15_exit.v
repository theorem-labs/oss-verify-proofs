(*                        (AU_A15,               owner2; for          's ArmTopKitA v3 on request): module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A15_exit. ArmTopKitA v2's exit_genA (         , word for word
   in its proof) with the end memory's frame facts as premises in place of the entry's: exit_genA takes pslotsA F m0,
   pscratchA F m0 and presFA AI F (winVA F) m0 m4; an arm whose own steps write a scratch word of the real frame
   (arm 15: `sd zero,504(s1)`, then want_inf's `*hn = ..`) has no presFA (winVA) from m0, so exit_hnA takes
   pslotsA F m4, pscratchA F m4 and presFA AI F (winArmA F) m0 m4 (the arm builds them with Pf.AU_A15_hn). The tail's own
   step (V's record, presF_armA's presFA (winVA)) carries the three to the join as exit_genA does. Symbol + offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit FrameA FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA A_hsiteS A_hsiteA ArmFrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA ArmReadA A_zallocA PenvKeepA RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_flag_specA_r2 dsl_flag_specA_r2_proof dsl_u8_specA_r2 dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 dsl_hclear_segA_r2 acct_tailK_r2 acct_tailK_r2_proof AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure ASpPureL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require P_fr_core.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require P_aflag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpPres ShadowKitA LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ArmKit25A.   (* dvcbn, vm_rel_from *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmTopKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST of the vocabulary *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import AFpkTacA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Module TK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.

Section ExitHnA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.

  (** the join from the END memory's frame facts (exit_genA's proof; the last three conjuncts from m4) *)
  Lemma exit_hnA : forall (k : N) (F : actxA) RNG RNG4 (d d4 : DS) s4 (m0 m4 : mem) c4 (rcv : Z)
      (ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> 0 <= rcv <= 2 ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    AFpZone.fpk (ac_L F) RNG RNG4 ->
    MemInvAc librep hp AI glob_shzA F RNG4 d4 s4 m4 c4 -> pslotsA F m4 -> pscratchA F m4 ->
    presFA AI F (winArmA F) m0 m4 -> dinv d4 -> arm_frame d d4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tailKA
      (fun ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG4
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD (Z.of_N k) rcv d4) s4
                    (fun r1 s1 R1 ms1 => AFpZone.fpk (ac_L F) RNG R1 /\ arm_postA librep hp AI glob_shzA F k d m0 gp tp s0 r1 s1 R1 ms1) ms')
      F RNG4 c4 FR fc m4 (Z.of_N k) rcv ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6.
  Proof.
    intros k F RNG RNG4 d d4 s4 m0 m4 c4 rcv ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc
           AOK S1SP SLT FRM RCB NOK NLE NSK FK4 MC4 PSL4 PSC4 PR04 DI4 AF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tailKA.
    intros m5 y10 y11 y12 V5 MU5 WM5 MI5.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPureL.accountD_eqA.
    apply (A_hsiteA.implMDA_run RNG4 _ (fun d0 => (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N k) rcv d0)));
      [intros st0; reflexivity|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    split; [exact FK4|].
    pose proof (actx_okA_site F AOK) as AS.
    destruct (proj1 (A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG4 d4 s4 m4 c4) MC4) as (LA & LBL & errv & MO).
    pose proof MO as (V4 & REL4 & WF4 & _ & _ & HP4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST4 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & _ & _ & _ & _ & VIM & VAB & _).
    pose proof (@ATOP_lo rc) as AL.
    pose proof (FKA _ INF) as FK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FK.
    unfold A_V_OFF, A_V_SIZE in VSZ.
    assert (VT : V_A F + A_V_SIZE <= ac_sp F) by (unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *; lia).
    set (c5 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_vmc c4 (Z.of_N k) rcv) in *.
    set (d5 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N k) rcv d4).
    assert (HW : Forall (TK.VSw F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_fpA F)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_fpA, TK.VSw.
      constructor; [right; cbn [fst snd]; unfold A_V_SIZE; lia|]. constructor; [right; cbn [fst snd]; unfold A_V_SIZE; lia| constructor]. }
    assert (ST5 : stk psegs m5 (ac_lo F) (ac_sp F)).
    { eapply Frame.stk_transport_disjoint; [exact ST4| exact MU5| exact WM5|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.tail_fpA. cbn [disjoint_from].
      unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *. repeat split; try lia. }
    pose proof (TK.account_keepA d4 (Z.of_N k) rcv) as (EA & EH & ET & EB & EP & EC & ES & EN). fold d5 in EA, EH, ET, EB, EP, EC, ES, EN.
    assert (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5).
    { unfold c5, d5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_vmc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.P_fr_core.norm_rc_small rcv) by exact RCB.
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.P_fr_core.fnv_fold2_acct. unfold DSL_OK, DSL_LIBERR.
      destruct (Z.eqb_spec rcv 0); [subst rcv| destruct (Z.eqb_spec rcv 1); [subst rcv|]]; cbn [orb Z.eqb]; vm_rel_from REL4. }
    assert (WF5 : vm_wf d5).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_digest_range (d_digest d4) (Z.of_N k) rcv) as DR0.
      unfold d5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.P_fr_core.norm_rc_small rcv) by exact RCB.
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.P_fr_core.fnv_fold2_acct. unfold DSL_OK, DSL_LIBERR.
      pose proof (af_n_ok _ _ AF) as AN1. pose proof (af_n_liberr _ _ AF) as AN2. pose proof (af_n_skip _ _ AF) as AN3.
      pose proof (af_budget _ _ AF) as AB0.
      destruct WF4; destruct (Z.eqb_spec rcv 0); [subst rcv| destruct (Z.eqb_spec rcv 1); [subst rcv|]]; constructor; dvcbn;
        try assumption; try lia. }
    assert (MC5 : MemInvAc librep hp AI glob_shzA F RNG4 d5 s4 m5 c5).
    { eapply (TK.closeVS librep hp AI glob_shzA LR_FRAMEc LR_VM LAWS F RNG4 d4 d5 s4 m4 m5 _ c4 c5 LA LBL errv MO AS MU5 WM5 HW MI5 ST5 V5 REL5 WF5);
        first [reflexivity| assumption]. }
    assert (PR45 : presFA AI F (winVA F) m4 m5).
    { apply (A_minvA.presF_armA AI F RNG4 s4 LA LBL m4 m5 _ [] HP4 AS MU5 WM5 (TK.VS_warm F _ HW)). intros iv []. }
    unfold arm_postA. cbv beta iota.
    exists ra, t0, t1, t2, y10, y11, y12, a3, a4, a5, a6, a7, s2, s3, (wz rcv), (wz (Z.of_N k)), s9, t3, t4, t5, t6, FR, fc, m5.
    split; [reflexivity|]. split; [exact FRM|].
    split; [exists c5; exact MC5|].
    split; [eapply (TK.pslotsA_presF AI F m4 m5); [unfold ARM_STACK_A in *; lia| lia| exact SLT| exact VT| exact PR45| exact PSL4]|].
    split; [eapply (TK.pscratchA_presF AI F m4 m5); [exact AS| exact S1SP| exact SLT| exact PR45| exact PSC4]|].
    split; [eapply (ASpPres.presFA_trans AI); [exact PR04| eapply (ASpPres.presFA_weaken AI F (winVA F) (winArmA F) m4 m5 PR45); intros a Ha; left; exact Ha]|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.fl_relA. exists rcv, d4.
    split; [exact RCB|]. split; [exact DI4|]. split; [exact AF| reflexivity].
  Qed.

  (** one dsl_u8 call of an inlined arm at sp = ac_sp F (the placed Sites.dsl_u8_specA_r2_proof's post: V's pc cell and
      the 16 bytes below sp written): the model's byte, MemInvAc at the model's next D-state with V's pc advanced
      (ArmTopKitA.closeVS), and presFA over V (A_minvA.presF_armA) *)
  Lemma u8_closeA : forall F RNG (d : DS) s (m m' : mem) c,
    MemInvAc librep hp AI glob_shzA F RNG d s m c -> actx_okA F ->
    VAT psegs m' (V_A F) (set_pc c (U_u8.u8_pc c)) -> Mem.mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    munch [(V_A F + 16, V_A F + 24); (ac_sp F - 16, ac_sp F)] m m' -> wmono psegs m m' ->
    fst (A_hsiteS.u8DA d) = U_u8.u8_val c (to_bytes (d_prog d))
    /\ MemInvAc librep hp AI glob_shzA F RNG (snd (A_hsiteS.u8DA d)) s m' (set_pc c (U_u8.u8_pc c))
    /\ presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG d s m m' c MC AOK V' MI' ST' MU WM.
    pose proof (actx_okA_site F AOK) as AS.
    destruct (proj1 (A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & _ & _ & HP & _).
    pose proof (A_hsiteA.u8_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (UB & REL2 & WF2 & K2).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). unfold ARM_STACK_A in ALS.
    assert (HW : Forall (TK.VSw F) [(V_A F + 16, V_A F + 24); (ac_sp F - 16, ac_sp F)]).
    { unfold TK.VSw. constructor; [right; cbn [fst snd]; unfold A_V_SIZE; lia|].
      constructor; [left; cbn [fst snd]; lia| constructor]. }
    split; [exact UB|]. split.
    - unfold A_hsiteA.dkeepA in K2.
      repeat match type of K2 with _ /\ _ => let X := fresh "KE" in destruct K2 as [X K2] end.
      eapply (TK.closeVS librep hp AI glob_shzA LR_FRAMEc LR_VM LAWS F RNG d (snd (A_hsiteS.u8DA d)) s m m' _ c
                (set_pc c (U_u8.u8_pc c)) LA LBL errv MO AS MU WM HW MI' ST' V' REL2 WF2);
        first [reflexivity| assumption].
    - apply (A_minvA.presF_armA AI F RNG s LA LBL m m' _ [] HP AS MU WM (TK.VS_warm F _ HW)). intros iv [].
  Qed.
End ExitHnA.

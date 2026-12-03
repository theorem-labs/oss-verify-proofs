(*                      (claim AU_A21;         R1, R3,    ,    ,     ,     ): the PROOF of                  (ASan+UBSan arm 21,
   OP_INF_QUERY; AU_A21_stmt = ArmStmtA.arm_stmtAxB 21, RA-1 EDITION 2           at the AU instance LibRepA.librepA .. /
   LibRepA.hpA) on the r2 ASAN+UBSAN pin (            82286177), symbol plus offset. Top theorem: AU_A21_proof (Section ArmAU21I).
   Route: this seat's UBSan U_A21_proof.v query_U21 (l.370-476) over the AU vocabulary: arm_stmtA 21 from the AU sites as Section
   hypotheses, then ArmBudA.arm_stmtAxB_of0 with BK21 / BKK21 (   ). The machine pieces: AU_A21_walkF (evtF form); the pure facts:
   AU_A21_lib; the frame facts: AU_A21_libF.
   SECTION HYPOTHESES (each the published AU site at the free librep / hp / AI / glob_shzA):
     want_inf_siteA_r2 (sites/au/want_inf_siteA_r2.v dc2818d2, this seat; 11-15 A21A.v WSITE l.107),
     inflateMark_siteA_r2 (sites/au/inflateMark_siteA_r2.v b84b94f1, this seat; 11-15 MARK + REFILE_S l.109-111),
     note_siteA_r2 (sites/au/note_siteA_r2.v,          ; 11-15 NSITE l.117),
     acct_post_rc2_r2A / acct_post_generic_r2A (sites/au/acct_post_r2.v 7ede2e35, this seat) with their five law premises
       LRF LRV GSF ACIF ACIB (the 11-15 LibRepA ll_frameA / ll_vmA, A21A GS_FRAME / ACI_FILE / ACI_BUF),
     Z21 : zstepD 21 = Op21_r2.op_inf_query_r2 (amallocD RESV) afreeD psa_so set_so_psa (11-15 A21A.v l.85; R4 r2 op),
     BK21 / BKK21 : ArmBudA.bud_keepA / blk_keepA at 21 (   ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure ASpPureL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA ShadowA StackA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require VmCells VmRepA DState ArmSpecA DslMonad DslRunD DslZlibD DslZlibDA ZArmsGen BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_ksiteS AFpZoneA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Op21_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require want_inf_siteA_r2 inflateMark_siteA_r2 note_siteA_r2 acct_tailK_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require acct_tailK_r2_proof.   (* tail_sepA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.   (* RA-1 ed.2: the AU instance *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A21.   (* the row statement, ed.2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_walkF AU_A21_lib AU_A21_libF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Lemma AU21_ENTRY_arm : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_walkF.AU21_ENTRY = A_ARM_ENTRY 21.
Proof. vm_compute. reflexivity. Qed.

Section ArmAU21.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.

  Hypothesis want_inf_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.want_inf_siteA_r2_stmt RESV librep hp AI glob_shzA.
  Hypothesis inflateMark_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateMark_siteA_r2.inflateMark_siteA_r2_stmt librep hp AI glob_shzA.
  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt librep hp AI glob_shzA.
  Hypothesis acct_post_rc2_r2A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_rc2_r2A_stmt librep hp AI glob_shzA.
  Hypothesis acct_post_generic_r2A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_generic_r2A_stmt librep hp AI glob_shzA.
  Hypothesis LRF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA librep.
  Hypothesis LRV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA librep.
  Hypothesis GSF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis ACIF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_file_factA AI.
  Hypothesis ACIB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_buf_factA AI.
  Hypothesis Z21 : zstepD 21%N = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops.Op21_r2.op_inf_query_r2
                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD
                                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa.
  Hypothesis BK21 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 21%N.
  Hypothesis BKK21 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 21%N.

  Theorem query_AU21 : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA 21%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK S1SP S1TOP FP [c MIc] PSL PSC DI ROOM RESVOK NOK NLE NSK NB0 -> -> -> -> FRM.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG d s m c) MIc)
      as (LA & LBL & errv & MO).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD.
    (* ==== the accounting after the op: accountD = modify account_funA ==== *)
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind RNG _ _ s
              (fun p s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG'
                 (fun ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                    /\ arm_postA librep hp AI glob_shzA F 21 d m (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0
                         (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 21) (fst p) (snd p)) s' RNG' ms'') ms')).
    2: { intros p s' RNG' ms' H. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPureL.accountD_eqA.
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify. cbv beta.
         apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret. exact H. }
    (* ==== the op: dtD_step 21 = zstepD 21 = op_inf_query_r2 ==== *)
    match goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step ?T 21%N d] =>
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step T 21%N d) with (zstepD 21%N d) end.
    rewrite Z21. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops.Op21_r2.op_inf_query_r2.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC & SMF3 & UZ2 & UZ1 & RV & VIM & VAB & SMF0 & SMF23 & ATR).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & TOP47 & _).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    assert (ALS' : ac_lo F + 131072 <= ac_sp F) by (unfold ARM_STACK_A in ALS; exact ALS).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_sepA F AOK S1SP) as SEP.
    unfold V_A, A_V_OFF, A_V_SIZE in SEP.
    destruct ROOM as (RM & PROG0). pose proof RM as (RM1 & RM2 & RM3).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_TICKS_MAX in RM2, RM3.
    unfold arm_regsA. rewrite <- AU21_ENTRY_arm.
    (* ==== +0x1a04: want_inf(V, NULL) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.implMDA_walk.
      { intros P HPw. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_walkF.au21F_s0. exact HPw. }
      eapply (want_inf_siteA_r2 F RNG d s m c LA LBL errv 0).
      - exact AOKs.
      - exact FP.
      - exact MO.
      - exact DI.
      - exact SMF0.
      - exact SMF3.
      - apply atraces_inA; [exact ATR| left; reflexivity].
      - exact PROG0.
      - exact RM.
      - exact RESVOK.
      - exact S1SP.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub _ _ (ac_sp F - ARM_STACK_A) ARM_STACK_A);
          [| | | | | exact SZ0]; unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.WI_STACK_A, KILL_STACK_A in *; lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw in *.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub _ _ (ac_sp F - ARM_STACK_A) ARM_STACK_A);
          [| | | | | exact SW]; unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.WI_STACK_A, KILL_STACK_A in *; lia.
      - left. reflexivity.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_walkF.AU21_RET_WI. vm_compute. reflexivity.
      - exact FRM. }
    cbv beta. intros [w d1] s1 RNG1 ms1 [FPK1 PO1].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.wiA_postA in PO1. cbv beta iota in PO1.
    destruct PO1 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR1 & fc1 & m1 & c1 & pv
                     & -> & FRM1 & MC1 & PR1 & DI1 & MF1 & BW1 & HNC1 & WRES).
    cbn [fst snd].
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_walkF.AU21_RET_WI)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_walkF.AU21_RET_WI; cbn; lia).
    (* the frame facts after want_inf: its window is V (the hn word is NULL) *)
    assert (PR1V : presFA AI F (winVA F) m m1).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F); [| exact PR1].
      intros x [X|[X _]]; [exact X| exfalso; apply X; reflexivity]. }
    destruct w as [[[[slot hnv] z] ist]|].
    - (* ===== a stream: inflateMark, the note, the generic tail ===== *)
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL). subst pv.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI librep hp glob_shzA F RNG RNG1 RNG1 d1 s1 m1 c1 AOKs MC1 FPK1 FP) as FP1.
      (* ---- +0x1a10 bnez ; +0x1a18 jal inflateMark (pure: an evtF over RNG1) ---- *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.implMDA_evtF.
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_walkF.au21F_s1 _ RNG1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (pws c1) 0) m1 FR1 fc1);
          [lia| intros PZ; lia| intros _].
        eapply (inflateMark_siteA_r2 F RNG1 d1 s1 m1 c1 slot z ist hnv);
          [exact AOK| exact S1SP| exact FP1| exact MC1| exact SLT| exact NTH
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_walkF.AU21_RET_MARK; vm_compute; reflexivity| exact FRM1]. }
      intros ms2 [MK2 (u0 & u1 & u2 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & u3 & u4 & u5 & u6 & fc2 & m2 & -> & FRM2 & MC2 & PR2)].
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_walkF.AU21_RET_MARK)
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_walkF.AU21_RET_MARK; cbn; lia).
      set (mark := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateApi2.inflateMark_m ist) in *.
      (* ---- +0x1a1c: s2 := mark ; dsl_note(V, fmt, mark) ---- *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.implMDA_walk.
      { intros P HPw. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_walkF.au21F_s2. exact HPw. }
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind.
      { eapply (note_siteA_r2 F RNG1 d1 s1 m2 c1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.FMT_inf_query_markA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.query_line_r2A mark)
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_li mark] OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_walkF.AU21_FMT (ac_sp F) []).
        - exact AOKs.
        - exact FP1.
        - exact MC2.
        - exact SMF0.
        - exact SMF3.
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A, ARM_STACK_A. lia.
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength. cbn [List.length Z.of_nat]. lia.
        - lia.
        - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil. lia.
        - exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.fmt_static_inf_queryA.
        - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA app].
          split; [| exact I]. split; [exact MK2| rewrite Z_to_bv_unsigned; reflexivity].
        - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.line_inf_query_markA. exact MK2.
        - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.fp_calls_inf_queryA.
        - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.query_line_r2A_len.
        - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.query_line_r2A_bytes.
        - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_out_bytes _ _ _ MF1). lia.
        - exact FRM2. }
      cbv beta. intros [[] d4] st3 RNG3 ms3 [FPK3 PO3].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_postA in PO3.
      destruct PO3 as (r0 & r1 & r2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & r3 & r4 & r5 & r6 & FR3 & fc3 & m3
                       & -> & FRM3 & Ed3 & MC3 & PR3 & MU3 & WM3 & KP3).
      cbn [snd] in Ed3. subst d4. cbn [snd] in MC3.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_walkF.AU21_RET_NOTE)
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_walkF.AU21_RET_NOTE; cbn; lia).
      (* ---- the frame facts at m3 ---- *)
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.query_line_r2A_len mark) as LL.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_out_bytes _ _ _ MF1) as MOB1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_pc _ _ _ MF1) as MPC1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_fe _ _ _ MF1) as MFE1.
      assert (PR03 : presFA AI F (winVA F) m m3).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [| exact PR3].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PR1V|].
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F); [| exact PR2]. intros x []. }
      (* ---- ret rc ; +0x1a34 seqz s4 ; j +0x35f0 (the generic tail) ---- *)
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_walkF.au21F_s3 _ RNG3 mark m3 FR3 fc3); [exact MK2|]. intros y10.
      assert (RC : (if mark =? - 65536 then DSL_LIBERR else DSL_OK) = (if mark =? - 65536 then 1 else 0))
        by (unfold DSL_LIBERR, DSL_OK; destruct (mark =? - 65536); reflexivity).
      rewrite RC.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono;
        [| intros ms'' H''; split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK1 FPK3)| exact H'']].
      eapply (acct_post_generic_r2A LRF LRV GSF ACIF ACIB F RNG3 21%N d
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.query_line_r2A mark) d1)
                m m3 st3 _ (if mark =? - 65536 then 1 else 0)).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA.
      split; [exact AOK|]. split; [exact S1SP|]. split; [exact S1TOP|].
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI librep hp glob_shzA F RNG RNG3 RNG3 _ st3 m3 _ AOKs MC3
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK1 FPK3) FP)|].
      split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|].
      split; [destruct (mark =? - 65536); lia|]. split; [cbn; lia|].
      split; [exact MC3|].
      split.
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) m m3); [exact S1SP| lia| | exact PR03| exact PSL].
        intros a Ha Hw. unfold winVA, V_A, A_V_OFF, A_V_SIZE in Hw. lia. }
      split.
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pscratchA_presFA AI F (winVA F) m m3); [exact AOK| exact S1SP| lia| | | exact PR03| exact PSC].
        - intros a Ha Hw. unfold winVA, V_A, A_V_OFF, A_V_SIZE in Hw. lia.
        - intros a Ha Hw. unfold winVA, V_A, A_V_OFF in Hw. lia. }
      split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F);
              [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.winVA_arm F)| exact PR03]|].
      split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_dinv; [lia| lia| exact DI1]|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.arm_frame_mfA2; [exact MF1| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_mf; lia]| exact FRM3].
    - (* ===== NULL: the rc-2 tail ===== *)
      subst pv. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_walkF.au21F_s1 _ RNG1 0 m1 FR1 fc1); [lia| intros _| intros PNZ; exfalso; exact (PNZ eq_refl)].
      change DSL_SKIP with 2.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono; [| intros ms'' H''; split; [exact FPK1| exact H'']].
      eapply (acct_post_rc2_r2A LRF LRV GSF ACIF ACIB F RNG1 21%N d d1 m m1 s1 c1).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA.
      split; [exact AOK|]. split; [exact S1SP|]. split; [exact S1TOP|].
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI librep hp glob_shzA F RNG RNG1 RNG1 d1 s1 m1 c1 AOKs MC1 FPK1 FP)|].
      split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [lia|]. split; [cbn; lia|].
      split; [exact MC1|].
      split.
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) m m1); [exact S1SP| lia| | exact PR1V| exact PSL].
        intros a Ha Hw. unfold winVA, V_A, A_V_OFF, A_V_SIZE in Hw. lia. }
      split.
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pscratchA_presFA AI F (winVA F) m m1); [exact AOK| exact S1SP| lia| | | exact PR1V| exact PSC].
        - intros a Ha Hw. unfold winVA, V_A, A_V_OFF, A_V_SIZE in Hw. lia.
        - intros a Ha Hw. unfold winVA, V_A, A_V_OFF in Hw. lia. }
      split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F); [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.winVA_arm F)| exact PR1V]|].
      split; [exact DI1|]. split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.arm_frame_mfA1 d d1 MF1)| exact FRM1].
  Qed.
End ArmAU21.

(** ---- the row statement, RA-1 EDITION 2 (                         ): taken AT THE AU INSTANCE
   librep := LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA, hp := LibRepA.hpA.
   query_AU21 above stays at the free librep / hp; here it is used at the instance, and every Section hypothesis is the same
   published statement as above, taken at that instance (the composition discharges it there). ---- *)
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.

Section ArmAU21I.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.

  Hypothesis want_inf_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.want_inf_siteA_r2_stmt RESV LIBA HPA AI glob_shzA.
  Hypothesis inflateMark_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateMark_siteA_r2.inflateMark_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis acct_post_rc2_r2A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_rc2_r2A_stmt LIBA HPA AI glob_shzA.
  Hypothesis acct_post_generic_r2A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_generic_r2A_stmt LIBA HPA AI glob_shzA.
  Hypothesis LRF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA LIBA.
  Hypothesis LRV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA LIBA.
  Hypothesis GSF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis ACIF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_file_factA AI.
  Hypothesis ACIB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_buf_factA AI.
  Hypothesis Z21 : zstepD 21%N = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops.Op21_r2.op_inf_query_r2
                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD
                                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa.
  Hypothesis BK21 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 21%N.
  Hypothesis BKK21 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 21%N.

  Theorem AU_A21_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A21.AU_A21_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A21.AU_A21_stmt.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxB_of0; [exact BK21| exact BKK21|].
    eapply query_AU21; eassumption.
  Qed.
End ArmAU21I.

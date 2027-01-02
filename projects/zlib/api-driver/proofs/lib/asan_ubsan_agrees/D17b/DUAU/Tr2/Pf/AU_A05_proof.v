(*                      (             ;         R1, R3,    ,    ,    ,     ,     ): the PROOF of                  (ASan+UBSan
   arm 5, OP_DEF_TUNE; AU_A05_stmt = ArmStmtA.arm_stmtAxB 5 at the AU instance LibRepA.librepA .. / LibRepA.hpA) on the r2
   ASAN+UBSAN pin, symbol plus offset. Top theorem: AU_A05_proof (Section ArmAU5I).
   Route: this seat's UBSan U_A05_proof.v over the AU vocabulary, the AU_A21 row proof's frame (         ): arm_stmtA 5 from
   the AU sites as Section hypotheses, then ArmBudA.arm_stmtAxB_of0 with BK5 / BKK5 (   ). The machine pieces: AU_A05_walkF
   (evtF form); the pure, frame and read facts: AU_A05_lib; the seven dsl_u8 calls by the PLACED AU site proof
   Sites/dsl_u8_specA_r2_proof (through AU_A05_lib.au5_reads), no hypothesis.
   The op word: arm 5 stores s6 (= 5) at s1 + A_SCR3 at its entry (`sd s6,360(s1)`) and reloads it at +0x28d8; the store
   is closed by          's A_hnslotA (minvo_hnA / presFA_hnA / hn_cell_keepA, the hn-word lemmas: the word is the same
   shape), the slots and scratch across it by AU_A05_lib.pslotsA_store / pscratchA_store.
   SECTION HYPOTHESES (each the published AU site at the free librep / hp / AI / glob_shzA):
     want_def_siteA_r2 (Sites/want_def_siteA_r2.v,          ; 11-15 A5_tuneA.v WSITE),
     deflateTune_siteA_r2 (Sites/deflateTune_siteA_r2.v, this seat; 11-15 TUNE + REFILE_S),
     note_siteA_r2 (Sites/note_siteA_r2.v,          ; 11-15 NSITE),
     acct_post_generic_r2A (Sites/acct_post_r2.v,          ) with its five law premises LRF LRV GSF ACIF ACIB (the 11-15
       LibRepA ll_frameA / ll_vmA, A5_tuneA GS_FRAME / ACI_FILE / ACI_BUF),
     Z5 : zstepD 5 = ZArmsGen.op_def_tune (amallocD RESV) afreeD psa_so set_so_psa (no r2 op override for arm 5),
     BK5 / BKK5 : ArmBudA.bud_keepA / blk_keepA at 5 (   ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Monad Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure ASpPureL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA ShadowA StackA ShadowWrA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require VmCells VmRepA DState ArmSpecA DslMonad DslPrimD DslRunD DslZlibD DslZlibDA ZArmsD ZArmsGen BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_ksiteS AFpZoneA ShadowKitA AKitDefs A_hsiteA A_zallocA
  A_hnslotA A_cstrWA ArmKitM1A ArmTopKitA ArmKit25A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require want_def_siteA_r2 deflateTune_siteA_r2 note_siteA_r2 acct_tailK_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require acct_tailK_r2_proof.   (* tail_sepA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.   (* RA-1 ed.2: the AU instance *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A05.   (* the row statement *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_lib AU_A21_libF AU_A05_walkF AU_A05_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Module W5 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A05_walkF.
Module L5 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A05_lib.
Module L21 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.
Module LF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.
Module HS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.
Module IK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.
Module EX := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.
Module K25 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.
Module HN := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.
Module NS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.
Module WD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.
Module DT := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateTune_siteA_r2.
Module AP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.
Module DSt := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.

Lemma AU5_ENTRY_arm : W5.P_AU5_ENTRY = A_ARM_ENTRY 5.
Proof. vm_compute. reflexivity. Qed.

Lemma au5_good_rng : forall x y, 0 <= W5.au5_good x y <= 258.
Proof. intros x y. unfold W5.au5_good. pose proof (Z.mod_pos_bound (x + 256 * y) 259 ltac:(lia)). lia. Qed.
Lemma au5_chain_rng : forall x, 1 <= W5.au5_chain x <= 128.
Proof. intros x. unfold W5.au5_chain. pose proof (Z.mod_pos_bound x 128 ltac:(lia)). lia. Qed.

(** a numeric note argument in its register (note_siteA_r2.arg_staticA's PA_i clause) *)
Lemma arg_i_wz : forall v, -2^31 <= v < 2^31 -> NS.arg_staticA (wz v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i v).
Proof.
  intros v H. cbn [NS.arg_staticA]. split; [exact H|]. rewrite Z_to_bv_unsigned.
  assert (E : bv_wrap 64 v = v mod 2^64) by reflexivity. rewrite E.
  assert (E2 : v mod 2^64 = v + (- (2^32 * (v / 2^64))) * 2^32).
  { rewrite (Z.mod_eq v (2^64)) by lia. change (2^64) with (2^32 * 2^32) at 1. ring. }
  rewrite E2, Z.mod_add by lia. reflexivity.
Qed.

Lemma rc_okZ_bit : forall rcv, (if rcv =? 0 then 0 else 1) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ rcv.
Proof. intros rcv. reflexivity. Qed.

Section ArmAU5.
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

  Hypothesis want_def_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.want_def_siteA_r2_stmt RESV librep hp AI glob_shzA.
  Hypothesis deflateTune_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateTune_siteA_r2.deflateTune_siteA_r2_stmt librep hp AI glob_shzA.
  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt librep hp AI glob_shzA.
  Hypothesis acct_post_generic_r2A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_generic_r2A_stmt librep hp AI glob_shzA.
  Hypothesis LRF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA librep.
  Hypothesis LRV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA librep.
  Hypothesis GSF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis ACIF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_file_factA AI.
  Hypothesis ACIB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_buf_factA AI.
  Hypothesis Z5 : zstepD 5%N = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.op_def_tune
                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa.

  Theorem tune_AU5 : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA 5%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK S1SP S1TOP FP [c MIc] PSL PSC DI ROOM RESVOK NOK NLE NSK NB0 -> -> -> -> FRM.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG d s m c) MIc)
      as (LA & LBL & errv & MO).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD.
    (* ==== the accounting after the op: accountD = modify account_funA ==== *)
    eapply (IK.implMDA_bind RNG _ _ s
              (fun p s' RNG' ms' => EX.evtF psegs RNG'
                 (fun ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                    /\ arm_postA librep hp AI glob_shzA F 5 d m (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0
                         (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 5) (fst p) (snd p)) s' RNG' ms'') ms')).
    2: { intros p s' RNG' ms' H. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPureL.accountD_eqA.
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify. cbv beta.
         apply IK.implMDA_ret. exact H. }
    (* ==== the op: dtD_step 5 = zstepD 5 = op_def_tune ==== *)
    match goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step ?T 5%N d] =>
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step T 5%N d) with (zstepD 5%N d) end.
    rewrite Z5. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.op_def_tune.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC & SMF3 & UZ2 & UZ1 & RVA & VIM & VAB
                       & SMF0 & SMF23 & ATR).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & TOP47 & _).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    unfold ARM_STACK_A in ALS.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_sepA F AOK S1SP) as SEP.
    unfold V_A, A_V_OFF, A_V_SIZE in SEP.
    destruct ROOM as (RM & PROG0). pose proof RM as (RM1 & RM2 & RM3).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_TICKS_MAX in RM2, RM3.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    assert (SLT47 : ac_s1 F + 536 <= 2^47) by lia.
    unfold arm_regsA. rewrite <- AU5_ENTRY_arm.
    (* ==== +0x18cc: sd s6,360(s1) (the op word into target_run's scratch word SCR3) ; want_def(V, NULL) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    pose proof PSC as (_ & _ & (j3 & C3) & _).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_cstrWA.rw_cells_CB8_C8A in C3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3 in C3.
    eapply (W5.au5_s0 FR fc _ RNG m (ac_s1 F) (V_A F) _);
      [ lia | lia | exact MI | exact C3 | eapply EX.rng_sub; [exact FSTK| lia| lia] | ].
    intros m1 MU1 WM1 MI1 C1.
    apply EX.evtF_done.
    assert (MU1' : munch [(ac_s1 F + 360, ac_s1 F + 360 + 8)] m m1)
      by (replace (ac_s1 F + 360 + 8) with (ac_s1 F + 368) by lia; exact MU1).
    pose proof (HN.minvo_hnA librep hp AI glob_shzA LRF GSF F RNG d s m m1 c LA LBL errv (ac_s1 F + 360) AOKs MO MU1' WM1 MI1
                  ltac:(lia) ltac:(lia)) as MO1.
    pose proof (HN.presFA_hnA AI F RNG s LA LBL m m m1 (ac_s1 F + 360) AOKs HP MU1' WM1 ltac:(lia) ltac:(lia)) as PR01.
    pose proof (L5.pslotsA_store F m m1 MU1 WM1 PSL) as PSL1.
    pose proof (L5.pscratchA_store F m m1 _ AOKs S1SP MU1 WM1 C1 PSC) as PSC1.
    pose proof MO1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ01 & SW1 & _).
    apply HS.implMDA_bindD_cps.
    eapply IK.implMDA_mono.
    { eapply (want_def_siteA_r2 F RNG d s m1 c LA LBL errv 0).
      - exact AOKs.
      - exact FP.
      - exact MO1.
      - exact DI.
      - exact SMF0.
      - exact SMF3.
      - apply atraces_inA; [exact ATR| left; reflexivity].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AKitDefs.D2W_FREE_RAS.
        repeat constructor; apply atraces_inA; try exact ATR; unfold ATRACES_A; cbn [In];
          repeat (first [left; reflexivity| right]).
      - exact PROG0.
      - exact RM.
      - exact RESVOK.
      - exact S1SP.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in SZ01 |- *.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub _ _ (ac_sp F - ARM_STACK_A) ARM_STACK_A);
          [| | | | | exact SZ01]; unfold ARM_STACK_A, WD.WD_STACK_A, KILL_STACK_A; lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw in SW1 |- *.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub _ _ (ac_sp F - ARM_STACK_A) ARM_STACK_A);
          [| | | | | exact SW1]; unfold ARM_STACK_A, WD.WD_STACK_A, KILL_STACK_A; lia.
      - left. reflexivity.
      - unfold W5.P_AU5_RET_WD. vm_compute. reflexivity.
      - exact FRM. }
    cbv beta. intros [w d1] s1 RNG1 ms1 [FPK1 PO1].
    unfold WD.wdA_postA in PO1. cbv beta iota in PO1.
    destruct PO1 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR1 & fc1 & m2 & c1 & pv
                     & -> & FRM1 & MC1 & PR12 & DI1 & MF1 & BW1 & HNC1 & WRES).
    cbn [fst snd].
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W5.P_AU5_RET_WD) by (unfold W5.P_AU5_RET_WD; cbn; lia).
    assert (PR12V : presFA AI F (winVA F) m1 m2).
    { eapply (LF.presFA_widen AI F); [| exact PR12]. intros x [X|[X _]]; [exact X| exfalso; apply X; reflexivity]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI librep hp glob_shzA F RNG RNG1 RNG1 d1 s1 m2 c1
                  AOKs MC1 FPK1 FP) as FP1.
    pose proof (L5.mf_of_mfA _ _ _ MF1) as MF1'.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG1 d1 s1 m2 c1) MC1)
      as (LA1 & LBL1 & errv1 & MO2).
    pose proof MO2 as (V2 & REL1 & WF1 & _ & _ & HP2 & _).
    (* ==== the model's four reads (three dsl_bounded 258, one dsl_choice 128): seven u8 ==== *)
    apply (HS.implMDA_run_bind RNG1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_bounded OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.TUNE_LEN_MAX)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.boundedDA 258));
      [intros st0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.dsl_bounded_runA|].
    cbv beta.
    apply (HS.implMDA_run_bind RNG1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_bounded OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.TUNE_LEN_MAX)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.boundedDA 258));
      [intros st0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.dsl_bounded_runA|].
    cbv beta.
    apply (HS.implMDA_run_bind RNG1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_bounded OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.TUNE_LEN_MAX)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.boundedDA 258));
      [intros st0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.dsl_bounded_runA|].
    cbv beta.
    apply (HS.implMDA_run_bind RNG1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.TUNE_CHAIN_MAX)
             (HS.choiceDA 128)); [intros st0; apply HS.dsl_choice_runA|].
    cbv beta zeta.
    pose proof (L5.u5_reads_simA hp (ac_pay F) (ac_cfg F) d1 c1 REL1 WF1) as RS. cbv zeta in RS.
    destruct RS as (E7 & EG & EL & EN & EC).
    change (L5.u5_dsA d1 0) with d1 in E7, EG, EL, EN, EC.
    rewrite EG, EL, EN, EC, E7.
    (* ==== +0x18dc .. +0x1930: s2 := the stream word ; seven dsl_u8(V) (the placed AU site proof) ==== *)
    assert (PLP1 : 0 < Z.of_nat (length (DSt.d_prog d1))) by (rewrite (K25.mf_prog _ _ _ MF1'); exact PROG0).
    pose proof (ArmTopKitA.entry_sitesA librep hp AI glob_shzA F RNG1 d1 s1 m2 c1 AOK FP1 MC1 PLP1) as ES. cbv zeta in ES.
    destruct ES as (V0 & PB0 & MI0 & PRE0 & FOK0 & STK0 & LO4096 & ATL & VLO & PLO & PLEN & SHB0 & SZV0 & SZP0 & AMV & AMP & IHV
                    & RST & RIM & RV1 & RVS & RP1 & RPS).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (L5.au5_reads _ RNG1 FR1 fc1 (ac_lo F) (ac_sp F) (V_A F) (VmCells.mv_prog c1) (VmCells.mv_prog_len c1) c1
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (DSt.d_prog d1)) m2 pv);
      [ reflexivity | reflexivity | exact V0 | exact PB0 | exact MI0 | exact PRE0 | exact STK0 | lia | exact ATL
      | right; lia | exact PLO | exact PLEN | exact SHB0 | exact SZV0 | exact SZP0 | exact AMV | exact AMP
      | exact IHV | exact RST | exact RIM | exact RV1 | exact RVS | exact RP1 | exact RPS | ].
    intros y1 y11 y12 y13 y14 y15 m3 MU3 WM3 MI3 V3 PB3 ST3 SHB3 SZV3 SZP3.
    set (P := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (DSt.d_prog d1)) in *.
    set (b0 := u8_val (L5.u5_vsA c1 0) P) in *. set (b1 := u8_val (L5.u5_vsA c1 1) P) in *.
    set (b2 := u8_val (L5.u5_vsA c1 2) P) in *. set (b3 := u8_val (L5.u5_vsA c1 3) P) in *.
    set (b4 := u8_val (L5.u5_vsA c1 4) P) in *. set (b5 := u8_val (L5.u5_vsA c1 5) P) in *.
    set (b6 := u8_val (L5.u5_vsA c1 6) P) in *.
    (* ---- the invariant after the reads: V's cursor (u5_vsA c1 7) and the model's (u5_dsA d1 7) ---- *)
    pose proof (L5.u5_simA hp (ac_pay F) (ac_cfg F) d1 c1 7 REL1 WF1) as (REL7 & WF7 & K17 & MF17 & DI17 & _).
    pose proof (L5.u5_vsA_keep c1 7) as (EAR7 & EH7 & _ & EP7 & EL7).
    pose proof K17 as (KP & KC & KF & KH & KT & KA & KB & KS & KN & KOB & KOW & KD & KTE & KL & KB2).
    set (W3 := [(V_A F + 16, V_A F + 24); (ac_sp F - 16, ac_sp F)]) in MU3.
    assert (HW3 : Forall (ArmTopKitA.VSw F) W3).
    { unfold W3, ArmTopKitA.VSw. unfold V_A, A_V_OFF, A_V_SIZE in *.
      constructor; [right; cbn [fst snd]; lia|]. constructor; [left; cbn [fst snd]; lia| constructor]. }
    assert (MC3 : MemInvAc librep hp AI glob_shzA F RNG1 (L5.u5_dsA d1 7) s1 m3 (L5.u5_vsA c1 7)).
    { eapply (L5.closeVS5 librep hp AI glob_shzA LRF LRV GSF ACIF ACIB F RNG1 d1 (L5.u5_dsA d1 7) s1 m2 m3 W3 c1 (L5.u5_vsA c1 7)
                LA1 LBL1 errv1 MO2 AOKs MU3 WM3 HW3 MI3 ST3 V3 REL7 WF7 EAR7 EH7); assumption. }
    assert (PR23 : presFA AI F (winVA F) m2 m3).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.presF_armA AI F RNG1 s1 LA1 LBL1 m2 m3 W3 [] HP2 AOKs MU3 WM3
               (ArmTopKitA.VS_warm F _ HW3)). intros iv []. }
    assert (PR13 : presFA AI F (winVA F) m1 m3) by (eapply (LF.presFA_trans AI); [exact PR12V| exact PR23]).
    assert (NWs : forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a)
      by (intros a Ha Hw; unfold winVA, V_A, A_V_OFF, A_V_SIZE in Hw; lia).
    assert (NWf : forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ winVA F a)
      by (intros a Ha Hw; unfold winVA, V_A, A_V_OFF in Hw; lia).
    pose proof (LF.pslotsA_presFA AI F (winVA F) m1 m3 S1SP SLT47 NWs PR13 PSL1) as PSL3.
    pose proof (LF.pscratchA_presFA AI F (winVA F) m1 m3 AOK S1SP SLT47 NWs NWf PR13 PSC1) as PSC3.
    pose proof (HN.hn_cell_keepA AI F m1 m3 (ac_s1 F + 360) _ AOKs PR13 ltac:(lia) ltac:(lia) C1) as C13.
    assert (DI7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv (L5.u5_dsA d1 7)) by exact (DI17 DI1).
    assert (MF07 : K25.mf (6 + 0) d (L5.u5_dsA d1 7)) by (eapply K25.mf_trans; [exact MF1'| exact MF17| lia| lia]).
    (* the arm window from the entry: the op word, then V's window *)
    assert (PRA3 : presFA AI F (winArmA F) m m3).
    { eapply (LF.presFA_trans AI).
      - eapply (LF.presFA_widen AI F); [| exact PR01].
        intros x [X|[_ X]]; [left; exact X| right; right; right; left; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3; lia].
      - eapply (LF.presFA_widen AI F); [exact (LF.winVA_arm F)| exact PR13]. }
    destruct w as [[[[slot hnv] z] ds]|].
    - (* ===== a stream: deflateTune, the slot re-filed, the note, the generic tail ===== *)
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      assert (R0 : 0 <= b0 < 256) by apply u8_val_range. assert (R1 : 0 <= b1 < 256) by apply u8_val_range.
      assert (R2 : 0 <= b2 < 256) by apply u8_val_range. assert (R3 : 0 <= b3 < 256) by apply u8_val_range.
      assert (R4 : 0 <= b4 < 256) by apply u8_val_range. assert (R5 : 0 <= b5 < 256) by apply u8_val_range.
      assert (R6 : 0 <= b6 < 256) by apply u8_val_range.
      assert (PWSL7 : DslBytes.nthN slot (pws (L5.u5_vsA c1 7)) 0 = pv) by (rewrite L5.u5_pwsA; exact PWSL).
      destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG1 _ s1 m3 _) MC3)
        as (LA3 & LBL3 & errv3 & MO3).
      pose proof MO3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ03 & _).
      (* the D-state and V's record after the reads, and the bytes, as VARIABLES from here: every later step meets
         them only through the facts above, so the kernel never unfolds the nested readers u5_dsA / u5_vsA (a
         record update compared with the bare state cost 12 - 24 s of Qed time each,       rounds q1 / q2) *)
      set (d7 := L5.u5_dsA d1 7) in *. clearbody d7.
      set (c7 := L5.u5_vsA c1 7) in *. clearbody c7.
      clearbody b0 b1 b2 b3 b4 b5 b6.
      eapply (W5.au5_test FR1 fc1 _ RNG1 m3 pv); [lia| intros PZ; lia| intros _].
      cbv beta iota.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflateTune_m ds (W5.au5_good b0 b1) (W5.au5_good b2 b3)
                  (W5.au5_good b4 b5) (W5.au5_chain b6)) as [ds' rcv] eqn:TM.
      cbv beta iota.
      pose proof FP1 as (FSTK1 & _).
      (* ---- +0x1934 .. +0x19d0: the chain, the three u16 mod 259, deflateTune(s, good, lazy, nice, chain) ---- *)
      eapply (W5.au5_args FR1 fc1 _ RNG1 m3 (ac_s1 F) (V_A F) pv b0 b1 b2 b3 b4 b5 b6);
        [ lia | lia | exact MI3 | exact (L5.slot88A F m3 PSL3) | eapply EX.rng_sub; [exact FSTK1| lia| lia]
        | lia | lia | lia | lia | lia | lia | lia | ].
      intros z5 z6 z15 z16 z17.
      pose proof (au5_good_rng b0 b1) as G1. pose proof (au5_good_rng b2 b3) as G2. pose proof (au5_good_rng b4 b5) as G3.
      pose proof (au5_chain_rng b6) as G4.
      rewrite <- PWSL7.
      eapply EX.evtF_cut.
      { eapply (deflateTune_siteA_r2 F RNG1 d7 s1 m3 c7 slot z ds hnv
                  (W5.au5_good b0 b1) (W5.au5_good b2 b3) (W5.au5_good b4 b5) (W5.au5_chain b6)).
        - exact AOKs.
        - exact FP1.
        - exact MC3.
        - exact DI7.
        - exact SLT.
        - rewrite KH. exact NTH.
        - lia.
        - lia.
        - lia.
        - lia.
        - split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. intros _. lia.
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in SZ03 |- *.
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub _ _ (ac_sp F - ARM_STACK_A) ARM_STACK_A);
            [| | | | | exact SZ03]; unfold ARM_STACK_A, DT.TUNE_STACK_A; lia.
        - unfold W5.P_AU5_RET_TUNE. vm_compute. reflexivity.
        - exact FRM1. }
      intros ms4 PO4. unfold DT.dtune_postA_r2 in PO4. rewrite TM in PO4. cbv beta iota zeta in PO4.
      destruct PO4 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & fc4 & m4 & -> & FRM4 & RCR & MC4 & DI4 & PR34).
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W5.P_AU5_RET_TUNE) by (unfold W5.P_AU5_RET_TUNE; cbn; lia).
      set (d8 := DSt.sd_h d7
                   (DslBytes.set_nthN slot (DSt.d_h d7)
                      {| DslState.h_kind := DslZlib.K_DEF; DslState.h_p := Some (DslZlib.ZO_def z ds'); DslState.h_n := hnv |})) in *.
      (* ---- +0x19d4: s2 := rc ; dsl_note(V, "def_tune ..", good, lazy, nice, chain, rc) ---- *)
      eapply (W5.au5_note FR1 fc4 _ RNG1 m4 (V_A F)).
      apply EX.evtF_done.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.hstore.
      apply HS.implMDA_modify_bind. cbv beta. fold d8.
      assert (PC7 : DSt.d_pc d7 <= DSt.d_fe d7) by exact (K25.mf_pcfe _ _ _ MF17).
      assert (OB8 : DSt.d_out_bytes d8 + 239 < 2^63).
      { unfold d8. cbn [DSt.d_out_bytes DSt.sd_h]. rewrite KOB.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_out_bytes _ _ _ MF1). lia. }
      assert (MF78 : K25.mf 0 d7 d8) by (apply K25.sd_h_mf; exact PC7).
      assert (PC8 : DSt.d_pc d8 <= DSt.d_fe d8) by (unfold d8; cbn [DSt.d_pc DSt.d_fe DSt.sd_h]; exact PC7).
      clearbody d8.
      (* the note's text as a variable too, with its three facts *)
      fold (L5.tune_lineA (W5.au5_good b0 b1) (W5.au5_good b2 b3) (W5.au5_good b4 b5) (W5.au5_chain b6) rcv).
      set (line := L5.tune_lineA (W5.au5_good b0 b1) (W5.au5_good b2 b3) (W5.au5_good b4 b5) (W5.au5_chain b6) rcv).
      assert (LL : 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength line <= 239) by apply L5.tune_lineA_len.
      assert (LRD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines.renders
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_tune_g
                     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i (W5.au5_good b0 b1);
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i (W5.au5_good b2 b3);
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i (W5.au5_good b4 b5);
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i (W5.au5_chain b6);
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i rcv] line)
        by (apply L5.tune_lineA_renders; lia).
      assert (LB : Forall (fun ch => 0 <= ch < 256) line) by apply L5.tune_lineA_bytes.
      clearbody line.
      apply HS.implMDA_bindD_cps.
      eapply IK.implMDA_mono.
      { eapply (note_siteA_r2 F RNG1 d8 s1 m4 c7 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_tune_g line
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i (W5.au5_good b0 b1);
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i (W5.au5_good b2 b3);
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i (W5.au5_good b4 b5);
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i (W5.au5_chain b6);
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i rcv]
                  W5.P_AU5_FMT (ac_sp F) []).
        - exact AOKs.
        - exact FP1.
        - exact MC4.
        - exact SMF0.
        - exact SMF3.
        - unfold NS.NOTE_STACK_A, ARM_STACK_A. lia.
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength. cbn [List.length Z.of_nat]. lia.
        - lia.
        - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil. lia.
        - exact L5.fmt_static_def_tuneA.
        - cbn [NS.args_staticA app].
          split; [apply arg_i_wz; lia|]. split; [apply arg_i_wz; lia|]. split; [apply arg_i_wz; lia|].
          split; [apply arg_i_wz; lia|]. split; [apply arg_i_wz; lia| exact I].
        - exact LRD.
        - apply L5.fp_calls_def_tuneA.
        - exact LL.
        - exact LB.
        - exact OB8.
        - exact FRM4. }
      cbv beta. intros [[] d9] st5 RNG3 ms5 [FPK3 PO5].
      unfold NS.note_postA in PO5.
      destruct PO5 as (r0 & r1 & r2 & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & r3 & r4 & r5 & r6 & FR5 & fc5 & m5
                       & -> & FRM5 & Ed5 & MC5 & PR45 & MU5 & WM5 & KP5).
      (* rewrites, not `cbn [snd] in ..`: a conversion-only change of MC5 is redone by the kernel at each use of MC5
         (snd (tt, vnote_dA ..) against vnote_dA ..: 9 - 12 s per use,       round q4) *)
      assert (PSE : forall (A B : Type) (a : A) (b : B), snd (a, b) = b) by reflexivity.
      rewrite PSE in Ed5. subst d9. rewrite PSE in MC5.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W5.P_AU5_RET_NOTE) by (unfold W5.P_AU5_RET_NOTE; cbn; lia).
      cbv beta. apply HS.implMDA_retD'. apply EX.evtF_done. cbv beta. cbn [fst snd].
      (* ---- the frame facts at m5 ---- *)
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI librep hp glob_shzA F RNG1 RNG3 RNG3 _ st5 m5 _
                    AOKs MC5 FPK3 FP1) as FP3.
      pose proof FP3 as (FSTK3 & _).
      destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG3 _ st5 m5 _) MC5)
        as (LA5 & LBL5 & errv5 & MO5).
      pose proof MO5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI5 & _).
      assert (PR15 : presFA AI F (winVA F) m1 m5).
      { eapply (LF.presFA_trans AI); [exact PR13|]. eapply (LF.presFA_trans AI); [exact PR34| exact PR45]. }
      pose proof (LF.pslotsA_presFA AI F (winVA F) m1 m5 S1SP SLT47 NWs PR15 PSL1) as PSL5.
      pose proof (LF.pscratchA_presFA AI F (winVA F) m1 m5 AOK S1SP SLT47 NWs NWf PR15 PSC1) as PSC5.
      pose proof (HN.hn_cell_keepA AI F m1 m5 (ac_s1 F + 360) _ AOKs PR15 ltac:(lia) ltac:(lia) C1) as C15.
      assert (PRA5 : presFA AI F (winArmA F) m m5).
      { eapply (LF.presFA_trans AI); [exact PRA3|].
        eapply (LF.presFA_widen AI F); [exact (LF.winVA_arm F)|].
        eapply (LF.presFA_trans AI); [exact PR34| exact PR45]. }
      assert (MF89 : K25.mf 1 d8 (NS.vnote_dA true line d8))
        by (apply L5.mf_of_mfA; apply L21.vnote_dA_mf; [lia| exact PC8]).
      assert (MF09 : K25.mf (6 + 0 + 0 + 1) d (NS.vnote_dA true line d8)).
      { eapply K25.mf_trans; [eapply K25.mf_trans; [exact MF07| exact MF78| lia| lia]| exact MF89| lia| lia]. }
      (* ---- +0x19fc: snez s4,s2 ; +0x28d8: s5, s8, s6 back ; +0x35f0 (the generic tail, rc = rc_okZ rc) ---- *)
      eapply (W5.au5_post FR5 fc5 _ RNG3 m5 rcv); [lia|].
      eapply (W5.au5_t28d8 FR5 fc5 _ RNG3 m5 (ac_s1 F) (wz (ac_fr F + 160)) (wz (Z.of_N 5)));
        [ lia | lia | exact MI5 | exact C15 | eapply EX.rng_sub; [exact FSTK3| lia| lia]
        | exact (L5.slot368A F m5 PSL5) | eapply EX.rng_sub; [exact FSTK3| lia| lia] | ].
      replace (wz W5.P_AU5_ACCT) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_GENERIC)
        by (apply bv_eq; vm_compute; reflexivity).
      rewrite rc_okZ_bit.
      eapply EX.evtF_mono;
        [| intros ms'' H''; split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK1 FPK3)| exact H'']].
      eapply (acct_post_generic_r2A LRF LRV GSF ACIF ACIB F RNG3 5%N d (NS.vnote_dA true line d8) m m5 st5 _
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ rcv)).
      unfold AP.acct_preA.
      split; [exact AOK|]. split; [exact S1SP|]. split; [exact S1TOP|]. split; [exact FP3|].
      split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|].
      split; [rewrite <- rc_okZ_bit; destruct (rcv =? 0); lia|]. split; [cbn; lia|].
      split; [exact MC5|]. split; [exact PSL5|]. split; [exact PSC5|]. split; [exact PRA5|].
      split; [apply L21.vnote_dA_dinv; [lia| exact OB8| exact DI4]|].
      split; [eapply (K25.mf_arm_frame (6 + 0 + 0 + 1)); [exact MF09| unfold ArmSpecA.ARM_OUT_MAX, ArmSpecA.ARM_NOTES_MAX; lia]| exact FRM5].
    - (* ===== NULL: li s4,2 ; +0x28d8 ; the generic tail with rc 2 ===== *)
      subst pv.
      eapply (W5.au5_test FR1 fc1 _ RNG1 m3 0); [lia| intros _| intros PNZ; exfalso; exact (PNZ eq_refl)].
      eapply (W5.au5_skip FR1 fc1).
      pose proof FP1 as (FSTK1 & _).
      eapply (W5.au5_t28d8 FR1 fc1 _ RNG1 m3 (ac_s1 F) (wz (ac_fr F + 160)) (wz (Z.of_N 5)));
        [ lia | lia | exact MI3 | exact C13 | eapply EX.rng_sub; [exact FSTK1| lia| lia]
        | exact (L5.slot368A F m3 PSL3) | eapply EX.rng_sub; [exact FSTK1| lia| lia] | ].
      apply EX.evtF_done. cbv beta iota.
      apply HS.implMDA_retD'. apply EX.evtF_done. cbv beta. cbn [fst snd].
      replace (wz W5.P_AU5_ACCT) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_GENERIC)
        by (apply bv_eq; vm_compute; reflexivity).
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.DSL_SKIP with 2.
      eapply EX.evtF_mono; [| intros ms'' H''; split; [exact FPK1| exact H'']].
      eapply (acct_post_generic_r2A LRF LRV GSF ACIF ACIB F RNG1 5%N d (L5.u5_dsA d1 7) m m3 s1 _ 2).
      unfold AP.acct_preA.
      split; [exact AOK|]. split; [exact S1SP|]. split; [exact S1TOP|]. split; [exact FP1|].
      split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [lia|]. split; [cbn; lia|].
      split; [exact MC3|]. split; [exact PSL3|]. split; [exact PSC3|]. split; [exact PRA3|].
      split; [exact DI7|].
      split; [eapply (K25.mf_arm_frame (6 + 0)); [exact MF07| unfold ArmSpecA.ARM_OUT_MAX, ArmSpecA.ARM_NOTES_MAX; lia]| exact FRM1].
  Qed.
End ArmAU5.

(** ---- the row statement (                ): taken AT THE AU INSTANCE
   librep := LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA, hp := LibRepA.hpA.
   tune_AU5 above stays at the free librep / hp; here it is used at the instance, and every Section hypothesis is the same
   published statement as above, taken at that instance (the composition discharges it there). ---- *)
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.

Section ArmAU5I.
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

  Hypothesis want_def_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.want_def_siteA_r2_stmt RESV LIBA HPA AI glob_shzA.
  Hypothesis deflateTune_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateTune_siteA_r2.deflateTune_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis acct_post_generic_r2A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_generic_r2A_stmt LIBA HPA AI glob_shzA.
  Hypothesis LRF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA LIBA.
  Hypothesis LRV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA LIBA.
  Hypothesis GSF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis ACIF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_file_factA AI.
  Hypothesis ACIB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_buf_factA AI.
  Hypothesis Z5 : zstepD 5%N = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.op_def_tune
                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa.
  Hypothesis BK5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 5%N.
  Hypothesis BKK5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 5%N.

  Theorem AU_A05_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A05.AU_A05_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A05.AU_A05_stmt.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxB_of0; [exact BK5| exact BKK5|].
    eapply tune_AU5; eassumption.
  Qed.
End ArmAU5I.

(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step CellBridge Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA FrameOccA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ExitKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ASpPresSAU ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation C1v := (fun v : Z => C1 (Z_to_bv 8 v)).
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.

 
Local Ltac cszSC := repeat lazymatch goal with |- context [Z.of_nat (cells_size ?cs)] =>
  let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n end.

 
Lemma disj2SC : forall l1 h1 l2 h2 A n,
  A + n <= l1 \/ h1 <= A -> A + n <= l2 \/ h2 <= A -> disjoint_from [(l1, h1); (l2, h2)] A n.
Proof.
  intros l1 h1 l2 h2 A n H1 H2. cbn.
  first [ split; [exact H1| split; [exact H2| exact I]]
        | split; [lia| split; [lia| exact I]]
        | split; [exact H1| exact H2]
        | lia ].
Qed.

Section ArmSlotCallSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  #[local] Ltac abnums := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in *.

   
  Hypothesis LR_FRAME :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with ?A -> _ => exact A end).
  Hypothesis LR_VM :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with _ -> ?A -> _ => exact A end).
  Hypothesis GS_FRAME :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with _ -> _ -> ?A -> _ => exact A end).
  Hypothesis ACI_FILE :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with _ -> _ -> _ -> ?A -> _ => exact A end).
  Hypothesis ACI_BUF :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with _ -> _ -> _ -> _ -> ?A -> _ => exact A end).

   
  Lemma stkwin_stksh_apartSC : forall (F : actxA) sl,
    actx_okA F -> ac_lo F + 4096 <= sl ->
    shadow_of (ac_sp F - ARM_STACK_A) + Z.of_nat (nshz (ac_sp F - ARM_STACK_A) ARM_STACK_A) <= sl.
  Proof using Type.
    intros F sl AOK SL1.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    unfold ARM_STACK_A in *.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
    rewrite !shadow_of_div. abnums. unfold SHB in *.
    Z.div_mod_to_equations. lia.
  Qed.

  

  Lemma slot_store2A : forall F FB RNG (d : DS) s (m m1 : mem) c sv (lo0 mid0 : list byte) lo hi sl sh,
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    FB mod 64 = 0 -> length sv = 13%nat ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dframeA F FB lo0 mid0 sv m ->
    rw_cells psegsAUS m FB [C8 (wz SAU_DS_MAGIC); C8 (wz SAU_DS_DESC); C8 (wz SAU_DSL_STEP)] ->
    LK.slot_winA FB lo hi ->
    ac_lo F + 4096 <= sl -> sl <= sh -> sh <= ac_s1 F ->
    munch [(lo, hi); (sl, sh)] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
    stk psegsAUS m1 (ac_lo F) (ac_s1 F) ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m1 c /\ dframeA F FB lo0 mid0 sv m1
    /\ rw_cells psegsAUS m1 FB [C8 (wz SAU_DS_MAGIC); C8 (wz SAU_DS_DESC); C8 (wz SAU_DSL_STEP)]
    /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m1.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F FB RNG d s m m1 c sv lo0 mid0 lo hi sl sh AOK ESP BK0 F64 LSV MC DF HD WIN SL1 SL2 SL3 MU WM MI1 STKB.
    pose proof BK0 as BK.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in BK.
    pose proof (LK.slot_bandsA FB BK) as (B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (LK.fk_bandsLK FB BK) as BD.
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC)
      as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN & ERRV & SYS & SB & GZ).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INBUF & ATP & FAKE & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (WIN' := WIN). unfold LK.slot_winA, SAU_DS_LOC, SAU_DS_FKN in WIN'.
     
    assert (LOI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= lo) by lia.
    assert (HIS : hi <= ac_lo F) by (unfold ARM_STACK_A in *; lia).
    assert (ES1 : ac_lo F <= ac_s1 F) by (unfold ARM_STACK_A, SAU_DS_FRAME in *; lia).
    assert (SLI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= sl) by lia.
    assert (SLT : ATOP <= sl) by lia.
     
    assert (WARM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.warmLA (arm_ctxA F FB) FB [(lo, hi); (sl, sh)] []).
    { destruct WIN as [W1|W1].
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.warmLA_cons_loc; [lia| lia|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.warmLA_cons_stk;
          [ unfold arm_ctxA, push_fkA; cbn [ac_lo]; exact SL1
          | unfold arm_ctxA, push_fkA; cbn [ac_sp]; unfold SAU_DS_FRAME in *; lia
          | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.warmLA_nil ].
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.warmLA_cons_locsh;
          [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.A_FK_LSH_LO; lia
          | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.A_FK_LSH_HI; lia|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.warmLA_cons_stk;
          [ unfold arm_ctxA, push_fkA; cbn [ac_lo]; exact SL1
          | unfold arm_ctxA, push_fkA; cbn [ac_sp]; unfold SAU_DS_FRAME in *; lia
          | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.warmLA_nil ]. }
    assert (SCRIV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.scr_ivsA LA []).
    { intros iv H. destruct H. }
    assert (DS1 : disjoint_from [(lo, hi); (sl, sh)] (ac_s1 F) 224) by (apply disj2SC; right; lia).
    assert (DFB : disjoint_from [(lo, hi); (sl, sh)] FB 24) by (apply disj2SC; lia).
    assert (ST1 : stk psegsAUS m1 (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsAUS m (ac_lo F) (ac_s1 F) (ac_sp F) STK ltac:(unfold SAU_DS_FRAME in *; lia)) as (_ & STU).
      eapply (stk_merge psegsAUS m1 (ac_lo F) (ac_s1 F) (ac_sp F)); [exact STKB| | unfold SAU_DS_FRAME in *; lia].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.stk_munchA; [exact STU| exact MU| exact WM|].
      apply disj2SC; right; lia. }
    assert (RS1 : RSTDOUT + 232 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI
                  /\ RSTDOUT_BUF + 1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI.
      split; first [lia | (intro X; vm_compute in X; discriminate X)]. }
    assert (SO1 : stdout_file m1 (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.stdout_file_munchA; [exact SO| exact MU| |];
        apply disj2SC; left; lia. }
    assert (SZ1 : stk_shz0 psegsAUS m1 (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0 in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.shz0_munchA; [exact SZS0| exact MU|].
      assert (XS : hi <= shadow_of (ac_sp F - ARM_STACK_A)
                   \/ shadow_of (ac_sp F - ARM_STACK_A) + Z.of_nat (nshz (ac_sp F - ARM_STACK_A) ARM_STACK_A) <= lo)
        by (eapply LK.slot_stksh_apartA; [exact AOK| exact BK| exact WIN]).
      apply disj2SC.
      - destruct XS as [X|X]; [right; exact X| left; exact X].
      - left. exact (stkwin_stksh_apartSC F sl AOK SL1). }
    assert (SCR1 : scratch_okA m1 d LA).
    { destruct SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                       & C1 & C2 & C3 & C4 & K1 & K2 & K3).
      assert (INL : forall b, In b LA -> In b (ac_lb (arm_ctxA F FB) ++ LA ++ LBL))
        by (intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb).
      assert (APT : forall b, In b LA -> hi <= ab3_addr b \/ ab3_addr b + ab3_size b <= lo).
      { intros b Hb. eapply LK.slot_blk_apartA; [exact HP| exact (INL _ Hb)| exact BK| exact WIN]. }
      assert (TOPB : forall b, In b LA -> ab3_addr b + ab3_size b <= ATOP).
      { intros b Hb.
        exact (proj2 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ _ _ _ _ _ HP (INL _ Hb)))). }
      assert (IN1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; cbn; auto 10).
      pose proof (APT _ IN1) as P1. pose proof (TOPB _ IN1) as T1'.
      lazymatch type of ELA with _ = _ ++ [(_, _, ?s4); (_, _, ?s3); (_, _, ?s2); _] =>
        assert (IN2 : In (p2, A2, s2) LA) by (rewrite ELA; apply in_or_app; right; cbn; auto 10);
        assert (IN3 : In (p3, A3, s3) LA) by (rewrite ELA; apply in_or_app; right; cbn; auto 10)
      end.
      pose proof (APT _ IN2) as P2. pose proof (TOPB _ IN2) as T2'.
      pose proof (APT _ IN3) as P3. pose proof (TOPB _ IN3) as T3'.
      unfold ab3_addr, ab3_size in P1, P2, P3, T1', T2', T3'. cbn [fst snd] in P1, P2, P3, T1', T2', T3'.
      assert (IMS : AddrAUS.d_sc_in + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI
                    /\ AddrAUS.d_sc_out + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI
                    /\ AddrAUS.d_sc_dict + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI
                    /\ AddrAUS.d_sc_win + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI).
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI.
        repeat split; first [lia | (intro X; vm_compute in X; discriminate X)]. }
      split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3.
      split; [exact ELA|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact C1| exact MU|];
              cbn [cells_size csize]; apply disj2SC; left; lia|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact C2| exact MU|];
              cbn [cells_size csize]; apply disj2SC; left; lia|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact C3| exact MU|];
              cbn [cells_size csize]; apply disj2SC; left; lia|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact C4| exact MU|];
              cbn [cells_size csize]; apply disj2SC; left; lia|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact K1| exact MU|];
              cszSC; apply disj2SC; lia|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact K2| exact MU|];
              cszSC; apply disj2SC; lia|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact K3| exact MU|].
      cszSC; apply disj2SC; lia. }
    assert (V1 : VAT psegsAUS m1 (V_A F) c).
    { destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA librep hp AI F FB RNG d s m c LA LBL errv AOK MO)
        as (_ & K2).
      destruct VFK as (cf & INF & VSZ).
      pose proof (FKA _ INF) as FBK.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FBK.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ FBK) as (L1 & L2 & L3 & L4).
      unfold VAT in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact V| exact MU|].
      assert (XV : hi <= V_A F \/ V_A F + VSIZE <= lo)
        by (eapply LK.slot_V_apartA; [exact AOK| exact BK| exact WIN| exact K2]).
      rewrite vcells_size. apply disj2SC.
      - destruct XV as [X|X]; [right; exact X| left; exact X].
      - left. clear XV. unfold V_A in *. unfold SAU_V_OFF, SAU_V_SIZE, VSIZE in *. abnums. lia. }
    assert (OUT : forall x, 0 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI -> outside [(lo, hi); (sl, sh)] x).
    { intros x Hx. cbn. first [split; [lia| split; [lia| exact I]] | split; lia | lia]. }
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_close_loc_imgSA librep hp AI LR_FRAME LR_VM GS_FRAME
                ACI_FILE ACI_BUF F FB RNG d d s s m m1 [(lo, hi); (sl, sh)] [] c c LA LBL errv lo0 mid0 sv
                AOK BK0 F64 MO LSV DF HD MU WM WARM SCRIV DS1 DFB MI1 ST1 SO1 eq_refl SZ1 SCR1 V1 REL WF eq_refl eq_refl
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl OUT GZ) as (MC1 & DF1 & HD1 & PR1).
    exact (conj MC1 (conj DF1 (conj HD1 PR1))).
  Qed.

  

  Lemma arm_slot_call2A : forall F FB RNG (d : DS) s (m m1 : mem) c sv off k (cl cl' : list cell) (sbs : list (bv 8)) sl sh,
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    FB mod 64 = 0 -> length sv = 13%nat ->
    LK.slot_okA off (Z.of_nat (cells_size cl)) k (Z.of_nat (length sbs)) ->
    LK.arm_slotA librep hp AI F FB RNG d s m c sv off k cl sbs ->
    ac_lo F + 4096 <= sl -> sl <= sh -> sh <= ac_s1 F ->
    munch [(FB + off, FB + off + Z.of_nat (cells_size cl)); (sl, sh)] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
    stk psegsAUS m1 (ac_lo F) (ac_s1 F) ->
    rw_cells psegsAUS m1 (FB + off) cl' -> cells_size cl' = cells_size cl ->
    LK.arm_slotA librep hp AI F FB RNG d s m1 c sv off k cl' sbs /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m1.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F FB RNG d s m m1 c sv off k cl cl' sbs sl sh AOK ESP BK F64 LSV OK (FP & MC & (lo0 & mid0 & DF) & RS & RL & RSH)
           SL1 SL2 SL3 MU WM MI1 STKB RL1 SZ.
    pose proof OK as (O1 & O2 & O3 & O4 & O5 & O6).
    pose proof RS as (HD & (b0 & RB0) & (b1 & RB1) & S0 & S1).
    pose proof BK as BK1.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in BK1.
    pose proof (LK.fk_bandsLK FB BK1) as BD.
    pose proof (LK.slot_bandsA FB BK1) as (B1 & B2 & B3 & B4 & B5 & B6).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & _).
    destruct (slot_store2A F FB RNG d s m m1 c sv lo0 mid0 (FB + off) (FB + off + Z.of_nat (cells_size cl)) sl sh
                AOK ESP BK F64 LSV MC DF HD ltac:(unfold LK.slot_winA; left; unfold SAU_DS_LOC, SAU_DS_FKN in *; lia)
                SL1 SL2 SL3 MU WM MI1 STKB)
      as (MC1 & DF1 & HD1 & PR1).
    split; [| exact PR1].
    unfold LK.arm_slotA. split; [exact FP|]. split; [exact MC1|]. split; [exists lo0, mid0; exact DF1|].
    rewrite SZ.
    split; [| split; [exact RL1|]].
    - unfold LK.dfk_rest2A. unfold SAU_DS_LOC, SAU_DS_FKN in *. abnums.
      split; [exact HD1| split; [| split; [| split]]].
      + exists b0. eapply rw_cells_transport; [exact RB0| exact MU| exact WM|].
        cbn [cells_size csize]. apply disj2SC; lia.
      + exists b1. eapply rw_cells_transport; [exact RB1| exact MU| exact WM|].
        cbn [cells_size csize]. apply disj2SC; lia.
      + eapply rw_cells_transport; [exact S0| exact MU| exact WM|].
        rewrite LK.cells_size_mapC1LK, length_firstn, LK.SAU_DS_SHPAT_len108.
        apply disj2SC; lia.
      + eapply rw_cells_transport; [exact S1| exact MU| exact WM|].
        rewrite LK.cells_size_mapC1LK, length_skipn, LK.SAU_DS_SHPAT_len108.
        apply disj2SC; lia.
    - eapply rw_cells_transport; [exact RSH| exact MU| exact WM|].
      rewrite LK.cells_size_mapC1bLK. unfold SAU_DS_LOC, SAU_DS_FKN in *. abnums. apply disj2SC; lia.
  Qed.
End ArmSlotCallSA.

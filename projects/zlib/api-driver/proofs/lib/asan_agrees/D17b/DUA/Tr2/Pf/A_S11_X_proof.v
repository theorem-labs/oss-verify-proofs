(*                        edition 2 (RECHECK red from                      over       l0rt, which placed RTlsA ed.2):
   proof text only, one destruct: RTlsA ed.2's rauxv_okA has 4 witnesses (av, the value list, the flag, rnd) in place of
   ed.1's 10, with the same 9 conjuncts in the same order; the hand-back gives the same 4. Edition 1 =           *)
(*                        (              ,     ): PROOF of the fixed statement                   (          ),
   frag_X_stmtA: target_run+0x6310 .. ret, "return any_failed ? 3 : 0" (r2: one flag word, no status), V's shadow
   poisoned (__asan_set_shadow_f8), the fake frame's retired magic, __asan_stack_free_5, the 13 saves, ret.
   Route: the 11-15         D17b/DUA/Sp/A_fr_X.v (relabel/e5 base), retargeted to the r2 ASan vocabulary:
   - the register file is r2's (ASpInv.hregsA = A_tr_J.lregs0 over the fake frame base FB, a0 = rep + 1);
   - the walk is libA D17b/DUA/Tr2/Sp/A_tr_X (A_tr_X: the branch-free return value from the ONE flag word s1 + 256;
     A_tr_X1: target_run+0x6320 .. ret);
   - the frame words X reads come out of ArmStmtA.aflo_cells (s1 + 40 .. 56; the flag at s1 + 256);
   - the three ASan laws the 11-15 file took as Section hypotheses (A_fr_X.v:60 SFREE, :61 FFL, :63-67 GS_FRAME) are ONE
     site hypothesis LAWS : sites/asan/AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA (          's word       , R3 /    ).
   The stack's zero shadow is joined by ASpKitG.stk_shz0_join3 (            ,         ; 11-15 ASpKitG word for word). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a FrameFreeOccA RtMemsetA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ASpKit ASpKitF A_tr_T0 A_tr_J A_tr_X.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitB ASpKitS ASpKitW ASpKitG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts DslMonad VmCells VmRepA ArmSpecA DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S11_X.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation fflag := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag.

Section FrX.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  (** the ASan laws (sites/asan/AsanLawsA_r2; 11-15 A_fr_X.v:60, :61, :63-67) *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.

  (** the frame words X reads (r2 ArmStmtA.aflo_cells): V's shadow address and the fake frame twice (40 .. 64), the
      ONE flag word (256) *)
  Lemma slots_xA : forall m A FB T X, rw_cells psegs m A (aflo_cells FB T X) ->
    rw_cells psegs m (A + 40) [C8 (Z_to_bv 64 (shadow_of FB + 60)); C8 (Z_to_bv 64 FB); C8 (Z_to_bv 64 FB)]
    /\ rw_cells psegs m (A + 256) [C8 (Z_to_bv 64 (at_f256 T))].
  Proof.
    intros m A FB T X H. unfold aflo_cells in H. split.
    - pose proof (rw_cells_takeT _ _ _ 3 (rw_cells_skipT _ _ _ 5 H)) as H1.
      cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1. exact H1.
    - pose proof (rw_cells_takeT _ _ _ 1 (rw_cells_skipT _ _ _ 32 H)) as H1.
      cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1. exact H1.
  Qed.

  (** the 13 saves, out of sprestA's equation: the frame's last 104 bytes, then the bytes above the frame, are the
      pad and the saves (11-15 A_fr_X.v:84-97, unchanged) *)
  Lemma sprestA_savesA : forall F SPE sv fsv m, cells_size fsv = 104%nat -> sprestA F SPE sv fsv m ->
    rw_cells psegs m (ac_s1 F + 600) fsv -> ac_sp F = ac_s1 F + 704 ->
    rw_cells psegs m (SPE - 104) (sv_cells sv).
  Proof.
    intros F SPE sv fsv m SZ ((top & pad & TS & EQ & TP) & _) HF ESP.
    assert (ALL : rw_cells psegs m (ac_s1 F + 600) (fsv ++ top)).
    { apply rw_cells_app. split; [exact HF|]. rewrite SZ. change (Z.of_nat 104) with 104.
      replace (ac_s1 F + 600 + 104) with (ac_sp F) by lia. exact TP. }
    rewrite EQ in ALL. apply rw_cells_app in ALL. destruct ALL as [_ SV].
    assert (S104 : cells_size (sv_cells sv) = 104%nat) by (destruct sv; reflexivity).
    assert (PS : Z.of_nat (cells_size pad) = SPE - ac_sp F).
    { pose proof (f_equal cells_size EQ) as E. rewrite !cells_size_app, SZ, S104 in E. lia. }
    rewrite PS in SV. replace (ac_s1 F + 600 + (SPE - ac_sp F)) with (SPE - 104) in SV by lia. exact SV.
  Qed.

  (** a u8ro run above the image is mapped (11-15 A_fr_X.v:99-110, unchanged) *)
  Lemma u8ro_mappedX : forall (m : mem) P bs, u8ro psegs m P bs -> AddrA.img_hi <= P ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m P (Z.of_nat (length bs)).
  Proof.
    intros m P bs (B0 & B1 & B) HI x Hx.
    pose proof (bv_unsigned_in_range 64 x) as XR.
    assert (Hi : (Z.to_nat (bv_unsigned x - P) < length bs)%nat) by lia.
    pose proof (B _ Hi) as E. rewrite Z2Nat.id in E by lia.
    replace (P + (bv_unsigned x - P)) with (bv_unsigned x) in E by lia.
    unfold wa in E. rewrite (Z_to_bv_bv_unsigned x) in E. rewrite ref_mrd_overlay in E by lia.
    destruct (nth_error bs (Z.to_nat (bv_unsigned x - P))) eqn:EN; [| apply nth_error_None in EN; lia].
    rewrite E. discriminate.
  Qed.

  Lemma frag_X_proofA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_S11_X.frag_X_stmtA AI glob_shzA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_S11_X.frag_X_stmtA.
    intros F K SPE RNG d st m T sv rep af LF x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP RH SPR SLI RLS FL EFK FRM.
    (* projections of the record's first three fields (the same in editions 1 and 2 of the site) *)
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_stack_free _ _ _ LAWS) as SFREE.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_fake_flag _ _ _ LAWS) as FFL.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ _ LAWS) as GS_FRAME.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.stack_free_lawA_r2 in SFREE.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.fake_flag_lawA_r2 in FFL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.gs_frame_lawA_r2 in GS_FRAME.
    destruct RH as ((vjunk & VJ & VJS) & SZV & S0 & HP & BASE & VHU).
    pose proof BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                        & GLOBS & SHWD & PENV).
    pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3b & _).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in FKR.
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'.
    unfold ARM_STACK_A in ALS.
    (* where the frame base lies under the entry sp: as a range for lia, the two cases kept aside *)
    rewrite <- ES1 in TS.
    assert (TSR : SPE - 720 <= ac_s1 F <= SPE - 704) by lia.
    assert (TSD : SPE = ac_sp F \/ SPE = ac_sp F + 16) by lia.
    clear TS.
    destruct (frame_ctxA _ _ _ _ SP FP) as (S1L & S1H & RS1).
    (* the frame predicate, opened: the contract's frame, the rest *)
    destruct (sprivXA_open _ _ _ _ _ SPR) as (X0 & hv0 & sn0 & sw0 & h20 & fsv0 & FSZ & AF0 & SR0 & AK0).
    pose proof (aframe_loA _ _ _ _ _ _ _ _ _ AF0) as P1.
    pose proof SR0 as ((top & pad & TSZ & EQT & TP) & FK & Z1 & Z2 & SWR).
    pose proof FK as (K1 & (j2 & K2) & (j3 & K3) & (ln & K4) & (j5 & K5) & K6 & K7 & K8).
    destruct (slots_xA _ _ _ _ _ P1) as (SX1 & SX2).
    (* r2: the ONE flag word *)
    rewrite FL in SX2.
    assert (SX2' : rw_cells psegs m (ac_s1 F + 256) [C8 (Z_to_bv 64 (if af then 1 else 0))]) by (destruct af; exact SX2).
    (* the 13 saves *)
    assert (P5 : rw_cells psegs m (SPE - 104) (sv_cells sv)).
    { pose proof (rw_cells_skipT _ _ _ 4 (aframe_hiA _ _ _ _ _ _ _ _ _ AF0)) as HF.
      cbn [afhi_cells firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in HF.
      replace (ac_s1 F + 568 + 32) with (ac_s1 F + 600) in HF by lia.
      exact (sprestA_savesA F SPE sv fsv0 m FSZ SR0 HF ESP'). }
    (* the heap list with target_run's frame last, and its flag *)
    assert (HP' : AHEAPa (ac_L F) RNG (psa_m st)
                    ((map to_ablock (ac_lb F) ++ LF)
                     ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 5)
                           (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 5)]) m)
      by (rewrite <- app_assoc; change 5 with A_TR_FKC; rewrite <- EFK; exact HP).
    destruct (FFL _ _ _ _ _ 5 (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 5) HP'
                ltac:(apply in_or_app; right; left; reflexivity)) as (_ & _ & _ & _ & FLB & _ & FLL & FLF & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & _ & _ & _ & _ & FKL1 & FKL2).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKL1.
    (* the shadow arithmetic, once (r2: the shadow base and the high-memory bound by name, unfolded after each assert) *)
    pose proof (div8_bounds (ac_fr F)). pose proof (div8_bounds (ac_sp F)). pose proof (div8_bounds (ac_s1 F)).
    pose proof (div8_bounds (ac_s1 F - 4096)). pose proof (div8_bounds (ac_sp F - 131072)). pose proof (div8_bounds SPE).
    assert (SHV4 : shadow_of (V_A F) = shadow_of (ac_fr F) + 60)
      by (unfold V_A, A_V_OFF; rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
    assert (SHF0 : SHB <= shadow_of (ac_fr F)) by (rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
    unfold SHB in SHF0.
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0. Z.div_mod_to_equations. lia. }
    assert (SHF1 : shadow_of (ac_fr F) + 256 <= shadow_of (ac_s1 F - 4096))
      by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
    assert (SHW : shadow_of (ac_s1 F - 4096) + Z.of_nat (nshz (ac_s1 F - 4096) 4096) <= shadow_of (ac_s1 F)).
    { rewrite nshz_val by lia. rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (SHS : shadow_of (ac_s1 F) <= HIGHMEM_LO /\ shadow_of (ac_s1 F) + 1 <= ac_s1 F - 4096)
      by (rewrite shadow_of_div; unfold SHB, HIGHMEM_LO; Z.div_mod_to_equations; lia).
    unfold HIGHMEM_LO in SHS.
    (* the frame's own shadow, above the callee window's *)
    assert (SHM : shadow_of (ac_s1 F) + Z.of_nat (nshz (ac_s1 F) (ac_sp F - ac_s1 F)) <= ac_s1 F - 4096
                  /\ shadow_of (ac_s1 F) + Z.of_nat (nshz (ac_s1 F) (ac_sp F - ac_s1 F)) <= HIGHMEM_LO
                  /\ shadow_of (ac_s1 F) <= shadow_of (ac_sp F) <= HIGHMEM_LO).
    { rewrite nshz_val by lia. rewrite !shadow_of_div. unfold SHB, HIGHMEM_LO. Z.div_mod_to_equations. lia. }
    unfold HIGHMEM_LO in SHM.
    (* the frame in low application memory (below the shadow) or in high memory (above all of it) *)
    assert (FSEP : ac_fr F + 2048 <= SHB \/ HIGHMEM_LO <= ac_fr F) by (unfold SHB, HIGHMEM_LO; lia).
    unfold SHB, HIGHMEM_LO in FSEP.
    assert (GSEP : fflag (ac_L F) 5 (ac_fr F) + 1 <= SHB \/ HIGHMEM_LO <= fflag (ac_L F) 5 (ac_fr F))
      by (unfold SHB, HIGHMEM_LO; lia).
    assert (FBND : AddrA.img_hi <= ac_fr F /\ ac_fr F + 2048 <= ATOP) by lia.
    unfold SHB, HIGHMEM_LO in GSEP.
    (* the tuned lia splits every disjunction in sight: keep only FSEP / GSEP *)
    lazymatch type of FKF with ?T => change (id T) in FKF end. lazymatch type of FKR with ?T => change (id T) in FKR end.
    lazymatch type of FSEP with ?T => change (id T) in FSEP end. lazymatch type of GSEP with ?T => change (id T) in GSEP end.
    lazymatch type of TSD with ?T => change (id T) in TSD end.
    (* the walk (r2: hregsA = A_tr_J.lregs0 over the fake frame base, a0 = rep + 1) *)
    change (hregsA F SPE (rep + 1) x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
      with (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 (wz (rep + 1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31).
    change (Z_to_bv 64 A_TR_X) with (Z_to_bv 64 A_TR_XE0).
    apply (A_tr_X RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) af m FR fc
             x1 x5 x6 x7 (wz (rep + 1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31).
    { exact SX2'. }
    { exact RS1. }
    intros y10.
    rewrite <- SHV4 in SX1.
    apply (A_tr_X1 AI SFREE RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) (if af then 3 else 0)
             (shadow_of (V_A F)) (ac_fr F) (ac_L F) (psa_m st) (map to_ablock (ac_lb F) ++ LF) (wz A_TR_MAGIC) sv m FR fc
             x1 x5 x6 x7 y10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31).
    (*       lia only on the arithmetic premises (lia on the others searched the whole context for a contradiction) *)
    all: try (lazymatch goal with
              | |- @eq Z _ _ => lia | |- Z.le _ _ => lia | |- Z.lt _ _ => lia | |- _ /\ _ => lia | |- _ \/ _ => lia
              end).
    - unfold id in FSEP. lia.
    - exact SX1.
    - exact (rw_cells_takeT _ _ _ 1 K1).
    - change 5 with A_TR_FKC. exact K6.
    - exact P5.
    - pose proof (u8ro_mappedX m _ _ SZV) as MP. rewrite repeat_length in MP. rewrite nshz_val in MP by (unfold V_A, A_V_OFF, A_V_SIZE; lia).
      unfold V_A, A_V_OFF, A_V_SIZE in *. replace ((ac_fr F + 480 + 648 - 1) / 8 - (ac_fr F + 480) / 8 + 1) with 81 in MP
        by (Z.div_mod_to_equations; lia).
      apply MP. rewrite shadow_of_div. unfold SHB. lia.
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtMemsetA.rt_real_memsetA m
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP) RTC).
    - exact MEMI.
    - exact HP'.
    - unfold stk_shz0 in *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0]; unfold ARM_STACK_A; lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.stk_mapped; [exact STK| lia| lia| lia].
    - exact FP3.
    - rewrite SHV4. eapply ExecF.rng_sub'; [exact FP9| lia].
    - exact FP5.
    - eapply ExecF.rng_sub'; [exact FP1| lia].
    - exact RS1.
    - exact FP8.
    - eapply ExecF.rng_sub'; [exact RLS| lia].
    - (* the return *)
      intros m' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MU WM MI' SZ' HP2 U5 HD'.
      apply ExecF.evtF_done.
      exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR, fc, m', errv, (wz (d_sched32 d)).
      split; [reflexivity|]. split; [exact FRM|]. split; [exact MI'|].
      set (W := x_ws (ac_L F) (shadow_of (V_A F)) (ac_fr F) (ac_s1 F)) in MU.
      (* the window's pieces against the image (below its top) and against the stack at and above the frame's top *)
      assert (DX : forall A k, 0 <= k -> A + k <= AddrA.img_hi -> 0 <= A -> disjoint_from W A k).
      { intros A k K0 K1' K2'. subst W. unfold x_ws. cbn [disjoint_from]. rewrite SHV4. repeat split; lia. }
      assert (DHI : forall A k, ac_sp F <= A -> 0 <= k -> disjoint_from W A k).
      { intros A k K0 K1'. subst W. unfold x_ws. cbn [disjoint_from]. rewrite SHV4. repeat split; lia. }
      split.
      { eapply stk_merge; [eapply stk_wmono_hi; [exact STK| exact WM| lia] | eapply stk_wmono_hi; [exact Z2| exact WM| lia] | lia]. }
      split; [eapply rw_cells_munchD; [exact ERR| exact MU| apply DX; cbn; unfold RERRNO_A; lia]|].
      split.
      { destruct AUX as (av & avs & arb & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
        exists av, avs, arb, rnd. split; [| split; [| split]].
        - eapply rw_cells_munchD; [exact C1| exact MU| apply DX; cbn; unfold RAUXV_CELL; lia].
        - eapply bytes_at_munchD; [exact B1| exact MU| apply DHI; lia].
        - eapply bytes_at_munchD; [exact B2| exact MU| apply DHI; lia].
        - repeat (split; [assumption|]). exact XS. }
      split; [exact HP2|].
      split; [eapply stdout_file_munchA; [exact SO| exact MU| apply DX; lia| apply DX; lia]|].
      split.
      { destruct AEF as (_ & AEF2 & _). eapply rw_cells_munchD; [exact AEF2| exact MU| apply DX; cbn; unfold PAEF_BLOCK; lia]. }
      (* the stack's zero shadow under the frame's top: below the callee window (kept), the window's (stack_free's
         post), the frame's own (kept) *)
      assert (SHA : shadow_of (ac_sp F - 131072) + Z.of_nat (nshz (ac_sp F - 131072) (131072 - 4096 - (ac_sp F - ac_s1 F)))
                    <= shadow_of (ac_s1 F - 4096)
                    /\ shadow_of (ac_fr F) + 256 <= shadow_of (ac_sp F - 131072)).
      { rewrite nshz_val by lia. rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
      assert (ZA : stk_shz0 psegs m' (ac_sp F) ARM_STACK_A).
      { eapply (stk_shz0_join3 W m m' (ac_sp F) (ac_s1 F) 4096);
          [lia| reflexivity| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia| lia| unfold ARM_STACK_A; lia
          | unfold ARM_STACK_A; lia| lia| exact SZ0| exact MU| | | exact SZ'].
        - subst W. unfold x_ws, ARM_STACK_A. cbn [disjoint_from]. rewrite SHV4. unfold id in FSEP, GSEP. repeat split; lia.
        - subst W. unfold x_ws. cbn [disjoint_from]. rewrite SHV4. unfold id in FSEP, GSEP. repeat split; lia. }
      (* below SPE: the same when no byte lies above the contract's frame; else its 16 bytes joined on *)
      assert (ZK : stk_shz0 psegs m' SPE A_TR_KEEP /\ stk_shw psegs m' SPE A_TR_KEEP).
      { unfold id in TSD.
        destruct (Z.eq_dec SPE (ac_sp F)) as [ETOP|NTOP].
        - split; [unfold A_TR_KEEP; rewrite ETOP; exact ZA|].
          unfold stk_shw, A_TR_KEEP in *. rewrite ETOP. unfold shw in *. eapply wr_at_transport; [exact SW| exact WM].
        - assert (E16 : SPE - ac_sp F = 16) by lia.
          assert (SHE : shadow_of (ac_sp F) + Z.of_nat (nshz (ac_sp F) (SPE - ac_sp F)) <= ac_s1 F - 4096
                        /\ shadow_of (ac_sp F) + Z.of_nat (nshz (ac_sp F) (SPE - ac_sp F)) <= HIGHMEM_LO).
          { rewrite nshz_val by lia. rewrite !shadow_of_div. unfold SHB, HIGHMEM_LO. Z.div_mod_to_equations. lia. }
          unfold HIGHMEM_LO in SHE.
          assert (ZC : shz0 psegs m' (ac_sp F) (SPE - ac_sp F)).
          { eapply shz0_munchA; [exact Z1| exact MU|]. subst W. unfold x_ws. cbn [disjoint_from]. rewrite SHV4.
            unfold id in FSEP, GSEP. clear - SHE SHF0 SHF1 SHW SHM FSEP GSEP. repeat split; lia. }
          split.
          + unfold stk_shz0, A_TR_KEEP, ARM_STACK_A in *.
            assert (ZAC : shz0 psegs m' (ac_sp F - 131072) (131072 + (SPE - ac_sp F))).
            { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_app;
                [ clear - E16 A32 ALS ALO AL AAB AB47; lia | clear - E16 A32 ALS ALO AL AAB AB47; lia
                | clear - E16 A32 ALS ALO AL AAB AB47; lia | clear - E16 A32 ALS ALO AL AAB AB47; Z.div_mod_to_equations; lia
                | clear - E16 A32 ALS ALO AL AAB AB47; Z.div_mod_to_equations; lia | clear - E16 A32 ALS ALO AL AAB AB47; lia
                | exact ZA |].
              replace (ac_sp F - 131072 + 131072) with (ac_sp F) by lia. exact ZC. }
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact ZAC]; lia.
          + unfold stk_shw, A_TR_KEEP, ARM_STACK_A in *.
            assert (WAC : shw psegs m (ac_sp F - 131072) (131072 + (SPE - ac_sp F))).
            { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shw_app;
                [ clear - E16 A32 ALS ALO AL AAB AB47; lia | clear - E16 A32 ALS ALO AL AAB AB47; lia
                | clear - E16 A32 ALS ALO AL AAB AB47; lia | clear - E16 A32 ALS ALO AL AAB AB47; Z.div_mod_to_equations; lia
                | clear - E16 A32 ALS ALO AL AAB AB47; Z.div_mod_to_equations; lia | clear - E16 A32 ALS ALO AL AAB AB47; lia
                | exact SW |].
              replace (ac_sp F - 131072 + 131072) with (ac_sp F) by lia. exact SWR. }
            unfold shw in *. eapply wr_at_transport; [| exact WM].
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shw_sub; [| | | | | exact WAC]; lia. }
      destruct ZK as (ZK1 & ZK2).
      split; [exact ZK1|]. split; [exact ZK2|].
      (* the globals' shadow: the window misses the shadow of every image range *)
      assert (GL' : glob_shzA m').
      { apply (GS_FRAME m m' GLOB). intros a (iv & Hiv & Hr).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HI0.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI1.
        assert (SA : SHB <= shadow_of a < SHB + AddrA.img_hi / 8)
          by (rewrite shadow_of_div; unfold SHB; clear - Hr HI0 HI1; Z.div_mod_to_equations; lia).
        assert (SF2 : SHB + AddrA.img_hi / 8 <= shadow_of (ac_fr F))
          by (rewrite shadow_of_div; unfold SHB; clear - FBND; Z.div_mod_to_equations; lia).
        assert (ST2 : SHB + AddrA.img_hi / 8 <= shadow_of (ac_s1 F - 4096))
          by (rewrite shadow_of_div; unfold SHB; clear - ALO ALS AL ESP'; Z.div_mod_to_equations; lia).
        unfold SHB in SA, SF2, ST2.
        split; [| apply WM]. apply MU. rewrite Mem.wa_unsigned by lia.
        subst W. unfold x_ws. cbn [outside]. rewrite SHV4. unfold id in FSEP, GSEP.
        (* r2: the image shadow's top is SHB + img_hi / 8 (11-15 wrote the number); its division as equations for lia *)
        clear - SA SF2 ST2 FSEP GSEP FBND ALO ALS AL ESP'. Z.div_mod_to_equations. repeat split; lia. }
      split; [| exact GL'].
      (* presFA: every piece of the window is outside the caller's view *)
      intros a Ha HC. split; [| apply WM]. apply MU. rewrite Mem.wa_unsigned by lia.
      subst W. unfold x_ws. cbn [outside]. rewrite SHV4.
      destruct HC as [(HC1 & HW)|[(b & Hb & Hr)|[(b & Hb & Hr & HW)|[((iv & Hiv & Hr) & HNL)|(a' & HA' & HW & ->)]]]].
      + clear - HC1 Ha FBND ALO ALS AL FLL FLF SHF1 SHW SHS ESP'. repeat split; lia.
      + destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
        assert (INb : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap q) A0 n0)
                         (map to_ablock (ac_lb F) ++ ac_fk F))
          by (apply in_or_app; left; change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                                (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap q) A0 n0)
                                       with (to_ablock (q, A0, n0)); apply in_map; exact Hb).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ q A0 n0 HP INb)
          as (_ & (BK0 & _) & _).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK0.
        assert (FKin : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake A_TR_FKC)
                             (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC))
                          (map to_ablock (ac_lb F) ++ ac_fk F)) by (apply in_or_app; right; exact FK5).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb FKin
                      ltac:(discriminate)) as DJF.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in DJF.
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in DJF.
        assert (INb' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap q) A0 n0)
                          ((map to_ablock (ac_lb F) ++ LF)
                           ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 5) (ac_fr F)
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 5)]))
          by (rewrite <- app_assoc; change 5 with A_TR_FKC; rewrite <- EFK; exact INb).
        pose proof (FLB _ INb') as DJG.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in DJG.
        clear - Hr BK0 DJF DJG SHF0 SHF1 SHW SHS ALO ALS AL ESP'. repeat split; lia.
      + assert (HbL : In b ((map to_ablock (ac_lb F) ++ LF)
                            ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 5) (ac_fr F)
                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 5)]))
          by (rewrite <- app_assoc; change 5 with A_TR_FKC; rewrite <- EFK; apply in_or_app; right; exact Hb).
        pose proof (FLB _ HbL) as DJG. pose proof (FKA _ Hb) as BKb.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BKb.
        unfold winFA in HW. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in HW.
        clear - Hr BKb DJG HW SHF0 SHF1 SHW SHS ALO ALS AL ESP'. repeat split; lia.
      + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HI0.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI1.
        clear - Hr HI1 HI0 FBND FLL FKL1 SHF0 SHF1 SHW SHS ALO ALS AL ESP'. repeat split; lia.
      + unfold winFA in HW. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in HW.
        assert (A'B : 0 <= a' < 2^47 /\ (ac_sp F <= a' \/ a' + 1 <= ATOP)).
        { destruct HA' as [X|(b & Hb & Hr)]; [lia|]. pose proof (FKA _ Hb) as BKb.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BKb. clear - Hr BKb AL AH. lia. }
        clear HA'.
        assert (S5 : (shadow_of a' < shadow_of (ac_fr F) \/ shadow_of (ac_fr F) + 256 <= shadow_of a')
                     /\ (shadow_of a' < shadow_of (ac_s1 F - 4096) \/ shadow_of (ac_s1 F) <= shadow_of a')
                     /\ SHB <= shadow_of a' <= HIGHMEM_LO - 1).
        { clear - HW A'B FR32 A32 ALO ALS AL ESP'. pose proof (div8_bounds a'). rewrite !shadow_of_div. unfold SHB, HIGHMEM_LO.
          Z.div_mod_to_equations. lia. }
        unfold SHB, HIGHMEM_LO in S5.
        clear - S5 FSEP GSEP SHF0 SHF1 SHW SHS AL ALO ALS FBND FLL FLF ESP'. unfold id in FSEP, GSEP. repeat split; lia.
  Qed.
End FrX.

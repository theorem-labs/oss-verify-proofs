(*                        (the RTlsA ed.2 round,            ): DUAU edition for D17b/DUAU/Tr2/RTlsA ed.2          (rauxv_okA keeps its name and arity; its body is the 7706-true form). PROOF-ONLY: the rauxv_okA binders are auvs / aur and LN comes from Lib.Arr.u64s_length (as in the DUA editions); no statement changed. SUPERSEDES                                   *)
(*                         AU_S11_X, the FRAGMENT PROOF (api r2          ASAN+UBSAN pin                     , lps         ;
   module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S11_X_proof). Statement                    (AU_S11_X_stmt =
   ASpFrags.frag_X_stmtA). Port of the 11-15 ASan+UBSan fragment proof                                                        
   A_fr_X.v (frag_X_proofA, l.96-323) over the AU walk src/AU_S11_X_walk.v (tr_X0_au, tr_X1_au: the 11-15 A_tr_X / A_tr_X1),
   with the r2 values: V = F + 480 (11-15 F + 32), so V's shadow = shadow_of F + 60 (11-15 + 4); the slots X reads at s1 + 32
   (F, V's shadow, the stack_malloc result) and s1 + 240 (any_failed); r2 has no status word (return any_failed ? 3 : 0); the
   image top AddrAU.img_hi and its shadow's length img_hi / 8 (11-15: its own image top and       ); A_TR_KEEP = 640 + ARM_STACK_A.
   Section Hypotheses: exactly 11-15 A_fr_X's (l.74-81): SFREE, FFL, GS_FRAME. The two callees are the AU kit lemmas through
   the AU sites' proofs (sites/au/setshA_spec_r2_proof, sfreeA_spec_r2_proof at SFREE). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a FrameFreeOccA RtMemsetA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame ASpInv SpineStmtA ArmStmtA ASpFrags FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA ASpPres ASpKitB ASpKitW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require setshA_spec_r2_proof sfreeA_spec_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require Import AU_S11_X.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require Import AU_S11_X_walk.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz z := (Z_to_bv 64 z).
Local Notation fflag := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag.
Local Notation ac_sp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp.
Local Notation ac_s1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_s1.
Local Notation ac_fr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fr.
Local Notation ac_L := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L.
Local Notation ac_lo := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo.
Local Notation V_A := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A.

(** the slots X reads: run 1's cells 4 .. 6 at s1 + 32 (F, V's shadow, the stack_malloc result) and run 3's first cell at
    s1 + 240 (any_failed); 11-15 slots_xA (A_fr_X.v l.55) read 80 .. 120 of its single run *)
Lemma slots_xA : forall F s m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.slots_cellsA F s m ->
  rw_cells psegs m (ac_s1 F + 32)
    [C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_fr s));
     C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_shv s));
     C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_fkr s))]
  /\ rw_cells psegs m (ac_s1 F + 240) [C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_any_failed s))].
Proof.
  intros F s m (R1 & _ & R3 & _). split.
  - pose proof (rw_cells_takeB _ _ _ 3 (rw_cells_skipB _ _ _ 4 R1)) as H1.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run1,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1 in H1.
    cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1.
    replace (ac_s1 F + 0 + 32) with (ac_s1 F + 32) in H1 by lia. exact H1.
  - pose proof (rw_cells_takeB _ _ _ 1 R3) as H3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run3,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3 in H3.
    cbn [firstn map] in H3. exact H3.
Qed.

Section FrX.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  (** 11-15 A_fr_X.v l.74-81, unchanged up to the AU vocabulary *)
  Hypothesis SFREE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameFreeOccA.stack_free_occ6a AHEAPa 5.
  Hypothesis FFL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameFlagA.fake_flag_a AI.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of a)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of a))
       /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of a)) <> None ->
           wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.

  (** the callees, through the AU sites' proofs *)
  Let SETSH := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.setshA_spec_r2_proof.setshA_spec_r2_proof rc.
  Let SFR := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.sfreeA_spec_r2_proof.sfreeA_spec_r2_proof rc AI SFREE.

  Lemma u8ro_mappedX : forall (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) P bs,
    u8ro psegs m P bs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= P ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m P (Z.of_nat (length bs)).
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

  Theorem AU_S11_X_proof : AU_S11_X_stmt AI glob_shzA.
  Proof.
    unfold AU_S11_X_stmt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.frag_X_stmtA.
    intros F K SPE RNG d st m s sv rep af LF x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
      SP FP RH SPR SLI RLS FL EFK FRM.
    destruct RH as ((vjunk & VJ & VJS) & SZV & S0 & HP & BASE & VHU).
    pose proof BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                        & GLOBS & SHWD & PENV).
    pose proof SP as (AOK & FK5 & ES1 & ESP & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3b & _).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in FKR.
    assert (SPA : 1024 <= SPE)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.SpineStmtA.TR_STACK_A,
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.SpineStmtA.A_TR_FRAME,
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A in LOS; lia).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.tr_s1_cases SPE SPA SPE16) as (TS & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A in ALS.
    pose proof SPR as (P1 & (j1 & P2) & P3 & P4 & P5 & FK & Z1 & Z2 & SWR).
    pose proof FK as (K1 & (j2 & K2) & (ln & K3) & (j3 & K4) & K5 & K6 & K7).
    pose proof SLI as (SCX & _).
    pose proof SCX as (_ & _ & _ & _ & EFR & ESHV & EFKR & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.flags_slotsA in FL.
    destruct (slots_xA _ _ _ P1) as (SX1 & SX2).
    rewrite ESHV, EFR, EFKR, ES1 in SX1. rewrite FL, ES1 in SX2.
    (* the heap list with target_run's frame last, and its flag *)
    assert (HP' : AHEAPa (ac_L F) RNG (psa_m st)
                    ((map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F) ++ LF)
                     ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 5)
                           (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 5)]) m)
      by (rewrite <- app_assoc; change 5 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_FKC; rewrite <- EFK; exact HP).
    destruct (FFL _ _ _ _ _ 5 (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 5) HP'
                ltac:(apply in_or_app; right; left; reflexivity)) as (_ & _ & _ & _ & FLB & _ & FLL & FLF & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & _ & _ & _ & _ & FKL1 & FKL2).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKL1.
    (* the shadow arithmetic, once *)
    pose proof (div8_bounds (ac_fr F)). pose proof (div8_bounds (ac_sp F)). pose proof (div8_bounds (ac_sp F - 4096)).
    pose proof (div8_bounds (ac_sp F - 131072)). pose proof (div8_bounds SPE).
    assert (SHV60 : shadow_of (V_A F) = shadow_of (ac_fr F) + 60)
      by (unfold V_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_OFF; rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
    assert (SHF0 : 2147450880 <= shadow_of (ac_fr F)) by (rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
    assert (SHF1 : shadow_of (ac_fr F) + 256 <= shadow_of (ac_sp F - 4096))
      by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
    assert (SHW : shadow_of (ac_sp F - 4096) + Z.of_nat (nshz (ac_sp F - 4096) 4096) <= shadow_of (ac_sp F)).
    { rewrite nshz_val by lia. rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (SHS : shadow_of (ac_sp F) <= HIGHMEM_LO /\ shadow_of (ac_sp F) + 1 <= ac_sp F - 4096)
      by (rewrite shadow_of_div; unfold SHB, HIGHMEM_LO; Z.div_mod_to_equations; lia).
    unfold HIGHMEM_LO in SHS.
    (* the frame in low application memory (below the shadow) or in high memory (above all of it) *)
    assert (FSEP : ac_fr F + 2048 <= 2147450880 \/ 17594333495296 <= ac_fr F) by lia.
    assert (GSEP : fflag (ac_L F) 5 (ac_fr F) + 1 <= SHB \/ HIGHMEM_LO <= fflag (ac_L F) 5 (ac_fr F))
      by (unfold SHB, HIGHMEM_LO; lia).
    assert (FBND : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= ac_fr F /\ ac_fr F + 2048 <= ATOP) by lia.
    unfold SHB, HIGHMEM_LO in GSEP.
    (* the tuned lia splits every disjunction in sight: keep only FSEP / GSEP *)
    lazymatch type of FKF with ?T => change (id T) in FKF end. lazymatch type of FKR with ?T => change (id T) in FKR end.
    lazymatch type of FSEP with ?T => change (id T) in FSEP end. lazymatch type of GSEP with ?T => change (id T) in GSEP end.
    (* the walk: the status prefix, then the return *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.hregsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.lregsA.
    rewrite ES1. change (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_X) with (wz AU_TR_X).
    apply (tr_X0_au RNG _ (ac_sp F) SPE af m FR fc x1 _ _ x5 x6 x7 _ x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 _ x22 _ _ x25 _ _
             x28 x29 x30 x31).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.zb in SX2. exact SX2. }
    { eapply ExecF.rng_sub'; [exact RLS| lia]. }
    intros y10 y18 ->.
    apply (tr_X1_au AI SETSH SFR RNG _ (ac_sp F) SPE (xretA af) (shadow_of (V_A F)) (ac_fr F) (ac_L F) (psa_m st)
             (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F) ++ LF)
             (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_MAGIC) sv m FR fc
             x1 _ _ x5 x6 x7 y10 x11 x12 x13 x14 x15 x16 x17 x19 x20 _ x22 _ _ x25 _ _ x28 x29 x30 x31).
    (*       the arithmetic premises in two passes (one sentence was 1.96 s u) *)
    1-7: try lia.
    all: try lia.
    - unfold id in FSEP. lia.
    - exact SX1.
    - exact (rw_cells_takeB _ _ _ 1 K1).
    - change 5 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_FKC. exact K5.
    - exact P5.
    - pose proof (u8ro_mappedX m _ _ SZV) as MP. rewrite repeat_length in MP.
      rewrite nshz_val in MP by (unfold V_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_OFF, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_SIZE; lia).
      unfold V_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_OFF, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_SIZE in *.
      replace ((ac_fr F + 480 + 648 - 1) / 8 - (ac_fr F + 480) / 8 + 1) with 81 in MP by (Z.div_mod_to_equations; lia).
      apply MP. rewrite shadow_of_div. unfold SHB. lia.
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtMemsetA.rt_real_memsetA m
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP) RTC).
    - exact MEMI.
    - exact HP'.
    - unfold stk_shz0 in *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A; lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.stk_mapped; [exact STK| lia| lia| lia].
    - eapply ExecF.rng_sub'; [exact FP3| lia].
    - rewrite SHV60. eapply ExecF.rng_sub'; [exact FP9| lia].
    - exact FP5.
    - eapply ExecF.rng_sub'; [exact FP1| lia].
    - eapply ExecF.rng_sub'; [exact RLS| lia].
    - exact FP8.
    - eapply ExecF.rng_sub'; [exact RLS| lia].
    - (* the return *)
      intros m' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MU WM MI' SZ' HP2 U5 HD'.
      apply ExecF.evtF_done.
      exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR, fc, m', errv, (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d)).
      split; [unfold xretA; reflexivity|]. split; [exact FRM|]. split; [exact MI'|].
      set (W := x_ws (ac_L F) (shadow_of (V_A F)) (ac_fr F) (ac_sp F)) in MU.
      (* the window's pieces against the image (below img_hi) and against the stack at and above sp *)
      assert (DX : forall A k, 0 <= k -> A + k <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi -> 0 <= A -> disjoint_from W A k).
      { intros A k K0 K1' K2'. subst W. unfold x_ws. cbn [disjoint_from]. rewrite SHV60. repeat split; lia. }
      assert (DHI : forall A k, ac_sp F <= A -> 0 <= k -> disjoint_from W A k).
      { intros A k K0 K1'. subst W. unfold x_ws. cbn [disjoint_from]. rewrite SHV60. repeat split; lia. }
      split.
      { eapply stk_merge; [eapply stk_wmono_hi; [exact STK| exact WM| lia] | eapply stk_wmono_hi; [exact Z2| exact WM| lia] | lia]. }
      split; [eapply rw_cells_munchD; [exact ERR| exact MU| apply DX; cbn; unfold RERRNO_A; lia]|].
      split.
      { destruct AUX as (av & auvs & aur & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
        exists av, auvs, aur, rnd. split; [| split; [| split]].
        - eapply rw_cells_munchD; [exact C1| exact MU| apply DX; cbn; unfold RAUXV_CELL; lia].
        - eapply bytes_at_munchD; [exact B1| exact MU| apply DHI; lia].
        - eapply bytes_at_munchD; [exact B2| exact MU| apply DHI; lia].
        - repeat (split; [assumption|]). exact XS. }
      split; [exact HP2|].
      split; [eapply stdout_file_munchA; [exact SO| exact MU| apply DX; lia| apply DX; lia]|].
      split.
      { destruct AEF as (_ & AEF2 & _). eapply rw_cells_munchD; [exact AEF2| exact MU| apply DX; cbn; unfold PAEF_BLOCK; lia]. }
      (* the stack's zero shadow: callee's top 4096 bytes, the rest of ARM_STACK_A kept, then target_run's frame [sp, SPE) *)
      assert (SHA : shadow_of (ac_sp F - 131072) + Z.of_nat (nshz (ac_sp F - 131072) (131072 - 4096)) <= shadow_of (ac_sp F - 4096)
                    /\ shadow_of (ac_fr F) + 256 <= shadow_of (ac_sp F - 131072)).
      { rewrite nshz_val by lia. rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
      assert (SHE : shadow_of (ac_sp F) + Z.of_nat (nshz (ac_sp F) (SPE - ac_sp F)) <= ac_sp F - 4096
                    /\ shadow_of (ac_sp F) + Z.of_nat (nshz (ac_sp F) (SPE - ac_sp F)) <= 17594333495296).
      { rewrite nshz_val by lia. rewrite !shadow_of_div. unfold SHB. Z.div_mod_to_equations. lia. }
      assert (ZA : stk_shz0 psegs m' (ac_sp F) 131072).
      { eapply (stk_shz0_join W m m' (ac_sp F) 4096);
          [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A; lia| reflexivity| Z.div_mod_to_equations; lia
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A; lia| lia| exact SZ0| exact MU| | exact SZ'].
        subst W. unfold x_ws, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A. cbn [disjoint_from].
        rewrite SHV60. unfold id in FSEP, GSEP. repeat split; lia. }
      assert (ZC : shz0 psegs m' (ac_sp F) (SPE - ac_sp F)).
      { eapply shz0_munchA; [exact Z1| exact MU|]. subst W. unfold x_ws. cbn [disjoint_from]. rewrite SHV60.
        unfold id in FSEP, GSEP. repeat split; lia. }
      split.
      { unfold stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.SpineStmtA.A_TR_KEEP,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A in *.
        assert (ZAC : shz0 psegs m' (ac_sp F - 131072) (131072 + (SPE - ac_sp F))).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_app; [lia| lia| lia| Z.div_mod_to_equations; lia
                                                                              | Z.div_mod_to_equations; lia| lia| exact ZA|].
          replace (ac_sp F - 131072 + 131072) with (ac_sp F) by lia. exact ZC. }
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact ZAC]; lia. }
      split.
      { unfold stk_shw, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.SpineStmtA.A_TR_KEEP,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A in *.
        assert (WAC : shw psegs m (ac_sp F - 131072) (131072 + (SPE - ac_sp F))).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_app; [lia| lia| lia| Z.div_mod_to_equations; lia
                                                                             | Z.div_mod_to_equations; lia| lia| exact SW|].
          replace (ac_sp F - 131072 + 131072) with (ac_sp F) by lia. exact SWR. }
        unfold shw in *. eapply wr_at_transport; [| exact WM].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub; [| | | | | exact WAC]; lia. }
      (* the globals' shadow: the window misses the shadow of every image range *)
      assert (GL' : glob_shzA m').
      { apply (GS_FRAME m m' GLOB). intros a (iv & Hiv & Hr).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HI0.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI1.
        (* the image's shadow length img_hi / 8 (11-15:       ), named, then opaque for the final lia *)
        pose (ISL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi / 8).
        assert (SA : 2147450880 <= shadow_of a < 2147450880 + ISL)
          by (unfold ISL; rewrite shadow_of_div; unfold SHB; clear - Hr HI0 HI1; Z.div_mod_to_equations; lia).
        assert (SF2 : 2147450880 + ISL <= shadow_of (ac_fr F))
          by (unfold ISL; rewrite shadow_of_div; unfold SHB; clear - FBND; Z.div_mod_to_equations; lia).
        assert (ST2 : 2147450880 + ISL <= shadow_of (ac_sp F - 4096))
          by (unfold ISL; rewrite shadow_of_div; unfold SHB; clear - ALO ALS AL; Z.div_mod_to_equations; lia).
        assert (ISLB : 0 <= ISL < 2 ^ 20) by (unfold ISL; Z.div_mod_to_equations; lia).
        clearbody ISL.
        split; [| apply WM]. apply MU. rewrite Mem.wa_unsigned by lia.
        subst W. unfold x_ws. cbn [outside]. rewrite SHV60. unfold id in FSEP, GSEP.
        clear - SA SF2 ST2 ISLB FSEP GSEP FBND ALO ALS AL. repeat split; lia. }
      split; [| exact GL'].
      (* presFA: every piece of the window is outside the caller's view *)
      intros a Ha HC. split; [| apply WM]. apply MU. rewrite Mem.wa_unsigned by lia.
      subst W. unfold x_ws. cbn [outside]. rewrite SHV60.
      destruct HC as [(HC1 & HW)|[(b & Hb & Hr)|[(b & Hb & Hr & HW)|[((iv & Hiv & Hr) & HNL)|(a' & HA' & HW & ->)]]]].
      + clear - HC1 Ha FBND ALO ALS AL FLL FLF SHF1 SHW SHS. repeat split; lia.
      + destruct b as [[q A0] n0].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size in Hr.
        cbn [fst snd] in Hr.
        assert (INb : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap q) A0 n0)
                         (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F)
                          ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F))
          by (apply in_or_app; left; change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap q) A0 n0)
                                       with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (q, A0, n0)); apply in_map; exact Hb).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ q A0 n0 HP INb)
          as (_ & (BK0 & _) & _).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK0.
        assert (FKin : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_FKC)
                             (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_FKC))
                          (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F)
                           ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F)) by (apply in_or_app; right; exact FK5).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb FKin
                      ltac:(discriminate)) as DJF.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJF.
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_FKC) with 2048 in DJF.
        assert (INb' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap q) A0 n0)
                          ((map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F) ++ LF)
                           ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 5) (ac_fr F)
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 5)]))
          by (rewrite <- app_assoc; change 5 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_FKC; rewrite <- EFK; exact INb).
        pose proof (FLB _ INb') as DJG.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJG.
        clear - Hr BK0 DJF DJG SHF0 SHF1 SHW SHS ALO ALS AL. repeat split; lia.
      + assert (HbL : In b ((map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F) ++ LF)
                            ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 5) (ac_fr F)
                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 5)]))
          by (rewrite <- app_assoc; change 5 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_FKC; rewrite <- EFK; apply in_or_app; right; exact Hb).
        pose proof (FLB _ HbL) as DJG. pose proof (FKA _ Hb) as BKb.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKb.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.winFA in HW.
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_FKC) with 2048 in HW.
        clear - Hr BKb DJG HW SHF0 SHF1 SHW SHS ALO ALS AL. repeat split; lia.
      + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HI0.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI1.
        clear - Hr HI1 HI0 FBND FLL FKL1 SHF0 SHF1 SHW SHS ALO ALS AL. repeat split; lia.
      + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.winFA in HW.
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_FKC) with 2048 in HW.
        assert (A'B : 0 <= a' < 2^47 /\ (ac_sp F <= a' \/ a' + 1 <= ATOP)).
        { destruct HA' as [X|(b & Hb & Hr)]; [lia|]. pose proof (FKA _ Hb) as BKb.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKb. clear - Hr BKb AH AL. lia. }
        clear HA'.
        assert (S5 : (shadow_of a' < shadow_of (ac_fr F) \/ shadow_of (ac_fr F) + 256 <= shadow_of a')
                     /\ (shadow_of a' < shadow_of (ac_sp F - 4096) \/ shadow_of (ac_sp F) <= shadow_of a')
                     /\ 2147450880 <= shadow_of a' <= 17594333495295).
        { clear - HW A'B FR32 A32 ALO ALS AL. pose proof (div8_bounds a'). rewrite !shadow_of_div. unfold SHB.
          Z.div_mod_to_equations. lia. }
        clear - S5 FSEP GSEP SHF0 SHF1 SHW SHS AL ALO ALS FBND FLL FLF. unfold id in FSEP, GSEP. repeat split; lia.
  Qed.
End FrX.

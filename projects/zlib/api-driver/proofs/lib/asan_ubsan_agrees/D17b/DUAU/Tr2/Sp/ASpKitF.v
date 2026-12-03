(*                         (              ;             approved the statements       ; api r2          ASAN+UBSAN, lps
           ):                           , a NEW AU text (no 11-15 Both              's arms ran out of line). Over the AU
   vocabulary in       (ArmStmtA be727230 = RE-DESIGN r4, ASpInv c72e506e):
   - sprivA_openA: at FL's jump, the spine-private cells give the inlined arm its pslotsA and pscratchA;
   - sprivA_closeA: at the join, the spine-private cells come back from the arm's post (its pscratchA at m', r4: with the
     scratch runs' shadow, and its presFA over winArmA). The real frame's shadow is glued from nine pieces: the five
     outside the scratch runs kept by presFA (their granules lie outside winArmA), the four scratch runs from pscratchA m'
     (ShadowKitA.shz0_app / shw_app); the stack predicate likewise;
   - spctx_closeA_side: the close's eight side conditions from spctx_okA (           's request), so FL / TD / U0
     discharge them in one step. The fake-block premise is spctx_okA's second conjunct.
   Self-contained over        D6A/RtCellsHeapA.rd_keep / rw_cells_keep, Sp/ShadowKitA, Sp/A_minvA (shadow_of_div,
   div8_bounds, nshz_val); the small transports below are new lemmas (no definition is restated). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA ShadowWrA ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrags SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** what presFA gives of one byte *)
Local Notation keepsF m m' a :=
  (m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
   /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)).

#[local] Ltac cszF H := cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize
                             sv_cells saves_cells wcells slotsA_run1 slotsA_run2 slotsA_run3 slotsA_run4 fkhdr_cells
                             map repeat app length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H.

Section KitF.
  Context {rc : runConstT}.

  Lemma rd_keep_ofF : forall (m m' : mem) a, keepsF m m' a -> RtCellsHeapA.rd_keep psegs m m' a.
  Proof. intros m m' a [E W]. unfold RtCellsHeapA.rd_keep, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd. rewrite E. split; [reflexivity| exact W]. Qed.

  Lemma rw_cells_keepsF : forall (m m' : mem) A cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A cs ->
    (forall a, A <= a < A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) -> keepsF m m' a) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' A cs.
  Proof. intros m m' A cs H K. eapply RtCellsHeapA.rw_cells_keep; [exact H|]. intros x Hx. apply rd_keep_ofF, K, Hx. Qed.

  Lemma shz0_keepsF : forall (m m' : mem) P len, shz0 psegs m P len ->
    (forall a, shadow_of P <= a < shadow_of P + Z.of_nat (nshz P len) -> keepsF m m' a) -> shz0 psegs m' P len.
  Proof.
    intros m m' P len (H0 & H1 & H) K. unfold shz0, u8ro, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at in *.
    rewrite repeat_length in *. split; [exact H0|]. split; [exact H1|]. intros i Hi.
    rewrite <- (H i Hi). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd.
    rewrite (proj1 (K (shadow_of P + Z.of_nat i) ltac:(lia))). reflexivity.
  Qed.

  Lemma shw_keepsF : forall (m m' : mem) P len, shw psegs m P len ->
    (forall a, shadow_of P <= a < shadow_of P + Z.of_nat (nshz P len) -> keepsF m m' a) -> shw psegs m' P len.
  Proof.
    intros m m' P len (H0 & H1 & H) K. unfold shw, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at in *.
    split; [exact H0|]. split; [exact H1|]. intros i Hi. apply (proj2 (K (shadow_of P + i) ltac:(lia))). apply H. exact Hi.
  Qed.

  (** a byte of a cell run is mapped, readable and writable (what stk asks of it) *)
  Lemma stk_byte_cellsF : forall (m : mem) A cs a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A cs ->
    A <= a < A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) ->
    wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None
    /\ exists b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = Some b.
  Proof.
    intros m A cs a ((WF & B0 & B1 & B) & W0 & W1 & W) Ha.
    pose proof (cells_bytes_length cs WF) as BL.
    assert (Hi : (Z.to_nat (a - A) < length (cells_bytes cs))%nat) by (rewrite BL; lia).
    split.
    - specialize (W (a - A) ltac:(lia)). replace (A + (a - A)) with a in W by lia. exact W.
    - pose proof (B _ Hi) as E. replace (A + Z.of_nat (Z.to_nat (a - A))) with a in E by lia.
      destruct (nth_error (cells_bytes cs) (Z.to_nat (a - A))) as [b|] eqn:N; [exists b; exact E|].
      exfalso. apply nth_error_None in N. lia.
  Qed.

  Lemma shadow_of_granuleF : forall a, SHB <= a -> shadow_of (8 * (a - SHB)) = a.
  Proof.
    intros a H. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
    replace (8 * (a - SHB)) with ((a - SHB) * 8) by lia. rewrite Z.div_mul by lia. lia.
  Qed.

  (** (1) at FL's jump *)
  Lemma sprivA_openA : forall (F : actxA) (K : spconst) (SPE : Z) (s : trslotsA) (sv : svregs) (m : mem),
    sprivA F SPE s sv m -> slots_invA F K s -> pslotsA F m /\ pscratchA F m.
  Proof.
    intros F K SPE s sv m (SC & _ & _ & PS & _) (CTX & _).
    split; [exists s; split; [exact CTX| exact SC]| exact PS].
  Qed.

  (** the close's eight side conditions, from the fragments' context (                  ) *)
  Lemma spctx_closeA_side : forall (F : actxA) (K : spconst) (SPE : Z), ASpFrags.spctx_okA F K SPE ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake A_TR_FKC)
          (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)) (ac_fk F)
    /\ ac_fr F mod 32 = 0 /\ 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_sp F /\ ac_s1 F = ac_sp F /\ ac_sp F mod 32 = 0
    /\ ac_sp F + A_TR_REAL <= SPE <= ac_sp F + A_TR_REAL + 32 /\ SPE <= 2^47.
  Proof.
    intros F K SPE (AOK & IN5 & ES1 & ESP & S16 & SLO & _ & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & _ & _ & _ & FKA & _).
    pose proof (FKA _ IN5) as FB.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FB.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FB.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FB.
    pose proof (@ATOP_lo rc) as AL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.SpineStmtA.TR_STACK_A,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.SpineStmtA.A_TR_FRAME, ARM_STACK_A in *.
    assert (SPA : 1024 <= SPE) by (clear - ALO ALS SLO AL; lia).
    pose proof (tr_s1_cases SPE SPA S16) as (TS & _). rewrite <- ESP in TS.
    unfold A_TR_REAL. split; [exact IN5|]. split; [exact FR32|].
    split; [lia|]. split; [lia|]. split; [exact ES1|]. split; [exact A32|]. split; lia.
  Qed.

  (** (2) at the join *)
  Lemma sprivA_closeA : forall (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface)
      (F : actxA) (SPE : Z) (s : trslotsA) (sv : svregs) (m m' : mem),
    sprivA F SPE s sv m -> pscratchA F m' -> presFA AI F (winArmA F) m m' ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake A_TR_FKC)
          (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)) (ac_fk F) ->
    ac_fr F mod 32 = 0 -> 0 <= ac_fr F -> ac_fr F + 2048 <= ac_sp F -> ac_s1 F = ac_sp F -> ac_sp F mod 32 = 0 ->
    ac_sp F + A_TR_REAL <= SPE <= ac_sp F + A_TR_REAL + 32 -> SPE <= 2^47 ->
    sprivA F SPE s sv m'.
  Proof.
    intros AI F SPE s sv m m' ((T1 & T2 & T3 & T4) & (j1 & P2) & P3 & _ & P5 & FK & Z1 & ST & SW) PS' PR IN5 FR32 F0 F1 S1 SP32 SP SP47.
    destruct PS' as ((k1 & Q1) & (k2 & Q2) & (k3 & Q3) & (k4 & Q4) & (k5 & Q5) & Q6 & Z1a & W1a & Z2a & W2a & Z3a & W3a & Z4a & W4a).
    destruct FK as (K1 & (j2 & K2) & (ln & K3) & (j3 & K4) & K5 & K6 & K7).
    unfold A_TR_REAL in SP. rewrite S1 in *.
    unfold A_SCR1, A_SCR2, A_SCR3, A_SCR4, A_TR_LOCALS, A_TR_LINE, A_TR_SLOT_FR2, A_TR_SAVES,
      A_SLOT_RUN1, A_SLOT_RUN2, A_SLOT_RUN3, A_SLOT_RUN4 in *.
    (* the real frame outside the four scratch runs: kept *)
    assert (KR : forall a, (ac_sp F) <= a < SPE -> ~ ((ac_sp F) + 112 <= a < (ac_sp F) + 176) -> ~ ((ac_sp F) + 232 <= a < (ac_sp F) + 240) -> ~ ((ac_sp F) + 360 <= a < (ac_sp F) + 368)
                 -> ~ ((ac_sp F) + 504 <= a < (ac_sp F) + 536) -> keepsF m m' a).
    { intros a Ha N1 N2 N3 N4. apply PR; [lia|]. left. split; [lia|].
      unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_SCR1, A_SCR2, A_SCR3, A_SCR4, A_TR_LOCALS. lia. }
    (* the fake frame outside the locals band and V: kept *)
    assert (KF : forall a, ac_fr F <= a < ac_fr F + 2048 -> ~ (ac_fr F + 32 <= a < ac_fr F + 1128) -> keepsF m m' a).
    { intros a Ha NV. apply PR; [lia|]. right. right. left. eexists. split; [exact IN5|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048.
      unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_SCR1, A_SCR2, A_SCR3, A_SCR4, A_TR_LOCALS. lia. }
    (* the shadow of a granule outside winArmA: kept *)
    assert (KS : forall a, SHB <= a ->
                 (((ac_sp F) <= 8 * (a - SHB) < 2^47 /\ ~ ((ac_sp F) + 112 <= 8 * (a - SHB) < (ac_sp F) + 176) /\ ~ ((ac_sp F) + 232 <= 8 * (a - SHB) < (ac_sp F) + 240)
                   /\ ~ ((ac_sp F) + 360 <= 8 * (a - SHB) < (ac_sp F) + 368) /\ ~ ((ac_sp F) + 504 <= 8 * (a - SHB) < (ac_sp F) + 536))
                  \/ (ac_fr F <= 8 * (a - SHB) < ac_fr F + 2048 /\ ~ (ac_fr F + 32 <= 8 * (a - SHB) < ac_fr F + 1128)))
                 -> keepsF m m' a).
    { intros a HS Ha. rewrite <- (shadow_of_granuleF a HS). apply PR.
      { rewrite shadow_of_granuleF by exact HS. unfold SHB in *. lia. }
      right. right. right. right. exists (8 * (a - SHB)). split; [| split; [| reflexivity]].
      - destruct Ha as [H|[H NV]]; [left; lia| right].
        eexists. split; [exact IN5|].
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048. lia.
      - unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_SCR1, A_SCR2, A_SCR3, A_SCR4, A_TR_LOCALS. lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.div8_bounds (ac_fr F)) as DF.
    (* the arithmetic the shadow pieces use, alone (    (2): each lia below sees only this and its own facts) *)
    assert (AR : 0 <= ac_sp F /\ ac_sp F mod 8 = 0 /\ ac_sp F + 536 < SPE /\ SPE <= 2^47)
      by (clear - SP SP32 F0 F1 SP47; Z.div_mod_to_equations; lia).
    #[local] Ltac krF KR := intros a Ha; cszF Ha; apply KR; lia.
    (* a keep piece of the real frame's shadow (outside the scratch runs) at m': the sub-piece of Z1 / SW (given first, so
       the sub lemma's P and len are fixed before its side conditions), its granules kept by KS *)
    #[local] Ltac zpiece Z1 KS AR :=
      eapply shz0_keepsF;
      [ refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub _ _ _ _ _ _ _ _ _ _ _ Z1); clear - AR; lia
      | intros a Ha; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val in Ha by (clear - AR; lia);
        rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in Ha;
        apply KS; [clear - Ha AR; Z.div_mod_to_equations; lia| left; clear - Ha AR; Z.div_mod_to_equations; lia] ].
    #[local] Ltac wpiece SW KS AR :=
      eapply shw_keepsF;
      [ refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub _ _ _ _ _ _ _ _ _ _ _ SW); clear - AR; lia
      | intros a Ha; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val in Ha by (clear - AR; lia);
        rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in Ha;
        apply KS; [clear - Ha AR; Z.div_mod_to_equations; lia| left; clear - Ha AR; Z.div_mod_to_equations; lia] ].
    (* the real frame's shadow at m', glued from nine pieces (offsets from (ac_sp F): 0 | 112 | 176 | 232 | 240 | 360 | 368 | 504 | 536 | SPE - (ac_sp F)) *)
    assert (ZA : shz0 psegs m' (ac_sp F) 112) by zpiece Z1 KS AR.
    assert (ZB : shz0 psegs m' ((ac_sp F) + 176) 56) by zpiece Z1 KS AR.
    assert (ZC : shz0 psegs m' ((ac_sp F) + 240) 120) by zpiece Z1 KS AR.
    assert (ZD : shz0 psegs m' ((ac_sp F) + 368) 136) by zpiece Z1 KS AR.
    assert (ZE : shz0 psegs m' ((ac_sp F) + 536) (SPE - (ac_sp F) - 536)) by zpiece Z1 KS AR.
    assert (WA : shw psegs m' (ac_sp F) 112) by wpiece SW KS AR.
    assert (WB : shw psegs m' ((ac_sp F) + 176) 56) by wpiece SW KS AR.
    assert (WC : shw psegs m' ((ac_sp F) + 240) 120) by wpiece SW KS AR.
    assert (WD : shw psegs m' ((ac_sp F) + 368) 136) by wpiece SW KS AR.
    assert (WE : shw psegs m' ((ac_sp F) + 536) (SPE - (ac_sp F) - 536)) by wpiece SW KS AR.
    #[local] Ltac zapp AR := first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_app
                                    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_app ];
                            [clear - AR; lia| clear - AR; lia| clear - AR; lia| clear - AR; lia| clear - AR; Z.div_mod_to_equations; lia| clear - AR; lia| | ].
    assert (Z1' : shz0 psegs m' (ac_sp F) (SPE - (ac_sp F))).
    { replace (SPE - (ac_sp F)) with (112 + 64 + 56 + 8 + 120 + 8 + 136 + 32 + (SPE - (ac_sp F) - 536)) by ring.
      zapp AR; [| replace ((ac_sp F) + (112 + 64 + 56 + 8 + 120 + 8 + 136 + 32)) with ((ac_sp F) + 536) by ring; exact ZE].
      zapp AR; [| replace ((ac_sp F) + (112 + 64 + 56 + 8 + 120 + 8 + 136)) with ((ac_sp F) + 504) by ring; exact Z4a].
      zapp AR; [| replace ((ac_sp F) + (112 + 64 + 56 + 8 + 120 + 8)) with ((ac_sp F) + 368) by ring; exact ZD].
      zapp AR; [| replace ((ac_sp F) + (112 + 64 + 56 + 8 + 120)) with ((ac_sp F) + 360) by ring; exact Z3a].
      zapp AR; [| replace ((ac_sp F) + (112 + 64 + 56 + 8)) with ((ac_sp F) + 240) by ring; exact ZC].
      zapp AR; [| replace ((ac_sp F) + (112 + 64 + 56)) with ((ac_sp F) + 232) by ring; exact Z2a].
      zapp AR; [| replace ((ac_sp F) + (112 + 64)) with ((ac_sp F) + 176) by ring; exact ZB].
      zapp AR; [exact ZA| exact Z1a]. }
    assert (SW' : shw psegs m' (ac_sp F) (SPE - (ac_sp F))).
    { replace (SPE - (ac_sp F)) with (112 + 64 + 56 + 8 + 120 + 8 + 136 + 32 + (SPE - (ac_sp F) - 536)) by ring.
      zapp AR; [| replace ((ac_sp F) + (112 + 64 + 56 + 8 + 120 + 8 + 136 + 32)) with ((ac_sp F) + 536) by ring; exact WE].
      zapp AR; [| replace ((ac_sp F) + (112 + 64 + 56 + 8 + 120 + 8 + 136)) with ((ac_sp F) + 504) by ring; exact W4a].
      zapp AR; [| replace ((ac_sp F) + (112 + 64 + 56 + 8 + 120 + 8)) with ((ac_sp F) + 368) by ring; exact WD].
      zapp AR; [| replace ((ac_sp F) + (112 + 64 + 56 + 8 + 120)) with ((ac_sp F) + 360) by ring; exact W3a].
      zapp AR; [| replace ((ac_sp F) + (112 + 64 + 56 + 8)) with ((ac_sp F) + 240) by ring; exact WC].
      zapp AR; [| replace ((ac_sp F) + (112 + 64 + 56)) with ((ac_sp F) + 232) by ring; exact W2a].
      zapp AR; [| replace ((ac_sp F) + (112 + 64)) with ((ac_sp F) + 176) by ring; exact WB].
      zapp AR; [exact WA| exact W1a]. }
    (* the stack over the real frame at m': the scratch runs from pscratchA m', the rest kept *)
    assert (ST' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk psegs m' (ac_sp F) SPE).
    { destruct ST as (S0 & S1' & SA). split; [exact S0|]. split; [exact S1'|]. intros a Ha.
      destruct (Z_lt_le_dec a ((ac_sp F) + 112)) as [L1|G1]; [| destruct (Z_lt_le_dec a ((ac_sp F) + 176)) as [L2|G2]].
      - destruct (SA a Ha) as (WV & b & Hb). destruct (KR a Ha ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [E1 E2].
        split; [exact (E2 WV)| exists b; rewrite <- Hb; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd; rewrite E1; reflexivity].
      - eapply stk_byte_cellsF; [exact Q1| cbn; lia].
      - destruct (Z_lt_le_dec a ((ac_sp F) + 232)) as [L3|G3]; [| destruct (Z_lt_le_dec a ((ac_sp F) + 240)) as [L4|G4]].
        + destruct (SA a Ha) as (WV & b & Hb). destruct (KR a Ha ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [E1 E2].
          split; [exact (E2 WV)| exists b; rewrite <- Hb; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd; rewrite E1; reflexivity].
        + eapply stk_byte_cellsF; [exact Q2| cbn; lia].
        + destruct (Z_lt_le_dec a ((ac_sp F) + 360)) as [L5|G5]; [| destruct (Z_lt_le_dec a ((ac_sp F) + 368)) as [L6|G6]].
          * destruct (SA a Ha) as (WV & b & Hb). destruct (KR a Ha ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [E1 E2].
            split; [exact (E2 WV)| exists b; rewrite <- Hb; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd; rewrite E1; reflexivity].
          * eapply stk_byte_cellsF; [exact Q3| cbn; lia].
          * destruct (Z_lt_le_dec a ((ac_sp F) + 504)) as [L7|G7]; [| destruct (Z_lt_le_dec a ((ac_sp F) + 536)) as [L8|G8]].
            -- destruct (SA a Ha) as (WV & b & Hb). destruct (KR a Ha ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [E1 E2].
               split; [exact (E2 WV)| exists b; rewrite <- Hb; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd; rewrite E1; reflexivity].
            -- eapply stk_byte_cellsF; [exact Q4| cbn; lia].
            -- destruct (SA a Ha) as (WV & b & Hb). destruct (KR a Ha ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [E1 E2].
               split; [exact (E2 WV)| exists b; rewrite <- Hb; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd; rewrite E1; reflexivity]. }
    unfold sprivA, fkprivA, slots_cellsA, pscratchA. rewrite S1.
    unfold A_SCR1, A_SCR2, A_SCR3, A_SCR4, A_TR_LOCALS, A_TR_LINE, A_TR_SLOT_FR2, A_TR_SAVES,
      A_SLOT_RUN1, A_SLOT_RUN2, A_SLOT_RUN3, A_SLOT_RUN4.
    split.
    { split; [eapply rw_cells_keepsF; [exact T1| krF KR]|].
      split; [eapply rw_cells_keepsF; [exact T2| krF KR]|].
      split; [eapply rw_cells_keepsF; [exact T3| krF KR]| eapply rw_cells_keepsF; [exact T4| krF KR]]. }
    split; [exists j1; eapply rw_cells_keepsF; [exact P2| krF KR]|].
    split; [eapply rw_cells_keepsF; [exact P3| krF KR]|].
    split; [exact (conj (ex_intro _ k1 Q1) (conj (ex_intro _ k2 Q2) (conj (ex_intro _ k3 Q3) (conj (ex_intro _ k4 Q4)
              (conj (ex_intro _ k5 Q5) (conj Q6 (conj Z1a (conj W1a (conj Z2a (conj W2a (conj Z3a (conj W3a (conj Z4a W4a)))))))))))))|].
    split; [eapply rw_cells_keepsF; [exact P5| krF KR]|].
    split.
    { split; [eapply rw_cells_keepsF; [exact K1|]; intros a Ha; cszF Ha; apply KF; lia|].
      split; [exists j2; eapply rw_cells_keepsF; [exact K2|]; intros a Ha; cszF Ha; apply KF; lia|].
      split; [exists ln; eapply rw_cells_keepsF; [exact K3|]; intros a Ha; cszF Ha; apply KF; lia|].
      split; [exists j3; eapply rw_cells_keepsF; [exact K4|]; intros a Ha; cszF Ha; apply KF; lia|].
      split; [eapply rw_cells_keepsF; [exact K5|]; intros a Ha; cszF Ha; apply KF; lia|].
      split; [eapply rw_cells_keepsF; [exact K6|]| eapply rw_cells_keepsF; [exact K7|]];
        intros a Ha; cszF Ha; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in Ha; apply KS;
        unfold SHB in *; first [lia| right; Z.div_mod_to_equations; lia]. }
    split; [exact Z1'|]. split; [exact ST'| exact SW'].
  Qed.
End KitF.

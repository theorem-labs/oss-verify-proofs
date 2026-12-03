(*                        (AU_A15,               owner2; for          's ArmTopKitA v3 on request): module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A15_hn. The frame facts of an inlined AU arm that passes
   hn = ac_s1 F + ASpFrame.A_SCR4 to want_inf / want_def (arms 15, 18, 20, 23): its own `sd zero,504(s1)` and the callee's
   `*hn = ..` write the hn word inside pscratchA's SCR4 run, so the arm's presFA chain runs over
     winHnA F := winVA F \/ the hn word [s1 + 504, s1 + 512)
   (no longer winVA, which exit_genA takes). This file gives what the join needs back from that chain:
   - winHnA_arm: winHnA F is inside winArmA F (arm_postA's window);
   - bkeepA: one byte kept (presFA's clause at one address), bkeepA_presF / bkeepA_storeA / hnsh_clientA: hn's SHADOW byte
     rides through a presFA (winVA) stretch (aclientA's shadow clause at a' = hn) and through the 8-byte store at hn, and
     want_inf_siteA_r2 ED.3 keeps it across the call;
   - pslotsA_presF15: the slot runs ([s1, s1 + 480)) across presFA (winHnA);
   - pscratchA_hnA: pscratchA back from presFA (winHnA), the hn cell (any word) and hn's shadow byte kept: SCR4's CB 32 is
     rebuilt as C8 w ++ CB 24 (the 24 bytes above hn kept by presFA), its four shadow bytes as byte 0 by bkeepA and
     bytes 1-3 by presFA;
   - mf_mfA: ArmKit25A.mf -> A_ksiteS.mfA (the same record fields).
   Image-free; symbol + offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Step Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA ShadowWrA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_tr_T0 A_tr_T1 ArmKit25A A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require acct_tailK_r2_proof.   (* tail_sepA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_libF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Module AF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.
Module SH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.
Module LF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.

(** the arm's chain window: V and the hn word *)
Definition winHnA (F : actxA) (a : Z) : Prop := winVA F a \/ (ac_s1 F + AF.A_SCR4 <= a < ac_s1 F + AF.A_SCR4 + 8).

Lemma winHnA_arm : forall F a, winHnA F a -> winArmA F a.
Proof. intros F a [H|H]; unfold winArmA; [left; exact H| right; right; right; right; left; unfold AF.A_SCR4 in *; lia]. Qed.

Lemma winVA_hnA : forall F a, winVA F a -> winHnA F a.
Proof. intros F a H. left. exact H. Qed.

(** want_inf's / want_def's post window, at hn = s1 + 504 *)
Lemma hnwin_hnA : forall F hn a, hn = ac_s1 F + AF.A_SCR4 -> (winVA F a \/ (hn <> 0 /\ hn <= a < hn + 8)) -> winHnA F a.
Proof. intros F hn a -> [H|(_ & H)]; [left; exact H| right; exact H]. Qed.

(** one byte kept: presFA's clause at one address *)
Definition bkeepA (m m' : mem) (a : Z) : Prop :=
  m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None).

Lemma bkeepA_refl : forall m a, bkeepA m m a.
Proof. intros m a. split; [reflexivity| exact (fun X => X)]. Qed.

Lemma bkeepA_trans : forall m1 m2 m3 a, bkeepA m1 m2 a -> bkeepA m2 m3 a -> bkeepA m1 m3 a.
Proof. intros m1 m2 m3 a [E1 W1] [E2 W2]. split; [rewrite E2; exact E1| intros X; apply W2, W1, X]. Qed.

Lemma bytes_at_bkeepA : forall (m m' : mem) A bs, (forall a, A <= a < A + Z.of_nat (length bs) -> bkeepA m m' a) ->
  Mem.bytes_at psegs m A bs -> Mem.bytes_at psegs m' A bs.
Proof.
  intros m m' A bs K (Ha & Hl & Hb). split; [lia|]. split; [lia|]. intros i Hi.
  unfold Mem.mrd in *. destruct (K (A + Z.of_nat i) ltac:(lia)) as [E _]. rewrite E. apply Hb. exact Hi.
Qed.

Lemma wr_at_bkeepA : forall (m m' : mem) A n, (forall a, A <= a < A + n -> bkeepA m m' a) ->
  Mem.wr_at psegs m A n -> Mem.wr_at psegs m' A n.
Proof.
  intros m m' A n K (Ha & Hn & Hw). split; [lia|]. split; [lia|]. intros i Hi.
  destruct (K (A + i) ltac:(lia)) as [_ W1]. apply W1, Hw, Hi.
Qed.

Section HnA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.

  (** hn's shadow byte across the 8-byte store at hn (the shadow band lies far below the stack) *)
  Lemma bkeepA_storeA : forall (m m' : mem) hn, munch [(hn, hn + 8)] m m' -> wmono psegs m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= hn -> hn + 8 <= 2^47 -> bkeepA m m' (SH.shadow_of hn).
  Proof.
    intros m m' hn MU WM H1 H2.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    assert (SR : 0 <= SH.shadow_of hn < hn).
    { rewrite A_minvA.shadow_of_div. unfold SH.SHB. pose proof (A_minvA.div8_bounds hn). lia. }
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia. cbn [outside]. split; [| exact I]. lia.
  Qed.

  Lemma bkeepA_presF : forall F W m m' a, presFA AI F W m m' -> 0 <= a < 2^64 -> aclientA AI F W a -> bkeepA m m' a.
  Proof. intros F W m m' a P R C. exact (P a R C). Qed.

  (** hn's shadow byte is a client address of presFA (winVA): the shadow of the stack word hn, outside V *)
  Lemma hnsh_clientA : forall F, actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    aclientA AI F (winVA F) (SH.shadow_of (ac_s1 F + AF.A_SCR4)).
  Proof.
    intros F AOK S1 TOP. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_sepA F AOK S1) as VS.
    unfold aclientA. right; right; right; right. exists (ac_s1 F + AF.A_SCR4).
    split; [left; unfold AF.A_SCR4; lia|]. split; [unfold winVA, AF.A_SCR4; lia| reflexivity].
  Qed.

  Lemma hnsh_presF : forall F m m', actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    presFA AI F (winVA F) m m' -> bkeepA m m' (SH.shadow_of (ac_s1 F + AF.A_SCR4)).
  Proof.
    intros F m m' AOK S1 TOP P. apply (bkeepA_presF F (winVA F)); [exact P| | exact (hnsh_clientA F AOK S1 TOP)].
    rewrite A_minvA.shadow_of_div. pose proof (A_minvA.div8_bounds (ac_s1 F + AF.A_SCR4)).
    pose proof AOK as (_ & ALO & ALS & AAB & AB47 & _). unfold ARM_STACK_A in ALS.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc). unfold SH.SHB, AF.A_SCR4 in *. lia.
  Qed.

  (** the hn word itself through a presFA (winVA) stretch *)
  Lemma hn_cell_presF : forall F m m' w, actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    presFA AI F (winVA F) m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + AF.A_SCR4) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (ac_s1 F + AF.A_SCR4) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w].
  Proof.
    intros F m m' w AOK S1 TOP P HC. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_sepA F AOK S1) as VS.
    eapply LF.rw_cells_presFA; [exact P| |exact HC]. intros a Ha.
    change (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w])) with 8 in Ha.
    apply LF.aclient_stk; [unfold AF.A_SCR4 in *; lia| unfold winVA, AF.A_SCR4 in *; lia].
  Qed.

  #[local] Ltac slot_lia :=
    unfold AF.A_SLOT_RUN1, AF.A_SLOT_RUN2, AF.A_SLOT_RUN3, AF.A_SLOT_RUN4, AF.A_SCR4 in *; lia.

  (** the slot runs [s1, s1 + 480) across presFA (winHnA) *)
  Lemma pslotsA_presF15 : forall F (m m' : mem), actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    presFA AI F (winHnA F) m m' -> pslotsA F m -> pslotsA F m'.
  Proof.
    intros F m m' AOK S1 TOP P (s & SC & R1 & R2 & R3 & R4).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_sepA F AOK S1) as VS.
    pose proof (AF.slotsA_runs_size s) as (Z1 & Z2 & Z3 & Z4).
    assert (NW : forall a, ac_s1 F <= a < ac_s1 F + 480 -> ~ winHnA F a).
    { intros a Ha [X|X]; [unfold winVA in X; lia| unfold AF.A_SCR4 in X; lia]. }
    exists s. split; [exact SC|].
    unfold AF.A_SLOT_RUN1, AF.A_SLOT_RUN2, AF.A_SLOT_RUN3, AF.A_SLOT_RUN4 in *.
    split; [|split; [|split]].
    - eapply LF.rw_cells_presFA; [exact P| |exact R1]. intros a Ha. rewrite Z1 in Ha. apply LF.aclient_stk; [slot_lia| apply NW; slot_lia].
    - eapply LF.rw_cells_presFA; [exact P| |exact R2]. intros a Ha. rewrite Z2 in Ha. apply LF.aclient_stk; [slot_lia| apply NW; slot_lia].
    - eapply LF.rw_cells_presFA; [exact P| |exact R3]. intros a Ha. rewrite Z3 in Ha. apply LF.aclient_stk; [slot_lia| apply NW; slot_lia].
    - eapply LF.rw_cells_presFA; [exact P| |exact R4]. intros a Ha. rewrite Z4 in Ha. apply LF.aclient_stk; [slot_lia| apply NW; slot_lia].
  Qed.

  #[local] Ltac scr_lia :=
    unfold AF.A_SCR1, AF.A_SCR2, AF.A_SCR3, AF.A_SCR4, AF.A_TR_LOCALS, A_V_OFF, A_V_SIZE in *; lia.

  (** pscratchA back across presFA (winHnA), given the hn cell (some word) and hn's shadow byte kept *)
  Lemma pscratchA_hnA : forall F (m m' : mem) w, actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    presFA AI F (winHnA F) m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (ac_s1 F + AF.A_SCR4) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w] ->
    bkeepA m m' (SH.shadow_of (ac_s1 F + AF.A_SCR4)) ->
    pscratchA F m -> pscratchA F m'.
  Proof.
    intros F m m' w AOK S1 TOP P HC HK (P1 & P2 & P3 & P4 & P5 & P6 & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
    pose proof (actx_okA_site F AOK) as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP' & FKR & FKA & VLOC0 & _).
    destruct VLOC0 as (cf & INF & VSZ). pose proof (FKA _ INF) as BK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
    assert (IMG0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc). unfold ARM_STACK_A in ALS.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_sepA F AOK S1) as VS.
    assert (NWs : forall a, ac_s1 F <= a < ac_s1 F + AF.A_SCR4 -> ~ winHnA F a).
    { intros a Ha [X|X]; [unfold winVA in X; lia| unfold AF.A_SCR4 in *; lia]. }
    assert (NWh : forall a, ac_s1 F + AF.A_SCR4 + 8 <= a < ac_s1 F + 536 -> ~ winHnA F a).
    { intros a Ha [X|X]; unfold AF.A_SCR4 in *; [unfold winVA in X; lia| lia]. }
    assert (NWf : forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ winHnA F a).
    { intros a Ha [X|X]; [unfold winVA, V_A, A_V_OFF in X; lia| unfold AF.A_SCR4, A_V_OFF, A_V_SIZE in *; lia]. }
    unfold SH.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in *.
    split; [destruct P1 as (j & P1); exists j; eapply LF.rw_cells_presFA; [exact P| |exact P1]; intros a Ha;
            change (Z.of_nat _) with 64 in Ha; apply LF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [destruct P2 as (j & P2); exists j; eapply LF.rw_cells_presFA; [exact P| |exact P2]; intros a Ha;
            change (Z.of_nat _) with 8 in Ha; apply LF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [destruct P3 as (j & P3); exists j; eapply LF.rw_cells_presFA; [exact P| |exact P3]; intros a Ha;
            change (Z.of_nat _) with 8 in Ha; apply LF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split.
    { (* SCR4: the hn word (C8 w at m') and the 24 bytes above it (kept), merged back into one CB 32 *)
      destruct P4 as (j & P4).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_split_CB psegs m (ac_s1 F + AF.A_SCR4) [] 32 j [] [8%nat; 24%nat] P4 eq_refl) as SP.
      cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.mk_CB_cells] in SP.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_T0.rw_cells_app_inv m (ac_s1 F + AF.A_SCR4)
                    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (firstn 8 j)]
                    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 (firstn 24 (skipn 8 j))] SP) as (_ & R24).
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in R24.
      change (Z.of_nat 8) with 8 in R24.
      assert (R24' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (ac_s1 F + AF.A_SCR4 + 8)
                       [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 (firstn 24 (skipn 8 j))]).
      { eapply LF.rw_cells_presFA; [exact P| |exact R24]. intros a Ha. change (Z.of_nat _) with 24 in Ha.
        apply LF.aclient_stk; [scr_lia| apply NWh; scr_lia]. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_T1.rw_cells_app_join m' (ac_s1 F + AF.A_SCR4) (ac_s1 F + AF.A_SCR4 + 8)
                    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 (firstn 24 (skipn 8 j))]
                    HC R24' eq_refl) as J.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_merge psegs m' (ac_s1 F + AF.A_SCR4) []
                    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 (firstn 24 (skipn 8 j))] [] J) as M.
      eexists. exact M. }
    split.
    { destruct P5 as (j & P5); exists j; eapply LF.rw_cells_presFA; [exact P| |exact P5]; intros a Ha.
      change (Z.of_nat _) with 448 in Ha. right; right; left. eexists. split; [exact INF|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
      split; [scr_lia| apply NWf; scr_lia]. }
    split.
    { eapply LF.rw_cells_presFA; [exact P| |exact P6]; intros a Ha.
      change (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size AF.fkband_cells)) with 56 in Ha.
      apply (LF.aclient_shadow_fk AI F (winHnA F) _ (ac_fr F + 32) 448 a INF);
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size];
        try scr_lia.
      - intros x Hx. apply NWf. lia.
      - rewrite A_minvA.nshz_val by lia. rewrite !A_minvA.shadow_of_div in *. lia. }
    split; [eapply LF.bytes_at_presFA; [exact P| |exact Z1]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F (winHnA F) (ac_s1 F + AF.A_SCR1) 64 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.wr_at_presFA; [exact P| |exact W1]; intros a Ha;
            apply (LF.aclient_shadow_stk AI F (winHnA F) (ac_s1 F + AF.A_SCR1) 64 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.bytes_at_presFA; [exact P| |exact Z2]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F (winHnA F) (ac_s1 F + AF.A_SCR2) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.wr_at_presFA; [exact P| |exact W2]; intros a Ha;
            apply (LF.aclient_shadow_stk AI F (winHnA F) (ac_s1 F + AF.A_SCR2) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.bytes_at_presFA; [exact P| |exact Z3]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F (winHnA F) (ac_s1 F + AF.A_SCR3) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.wr_at_presFA; [exact P| |exact W3]; intros a Ha;
            apply (LF.aclient_shadow_stk AI F (winHnA F) (ac_s1 F + AF.A_SCR3) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    (* SCR4's four shadow bytes: byte 0 = hn's (bkeepA), bytes 1-3 = the shadow of [s1 + 512, s1 + 536) (presFA) *)
    assert (A8 : (ac_s1 F + AF.A_SCR4) mod 8 = 0) by (unfold AF.A_SCR4; rewrite S1; clear - A32; Z.div_mod_to_equations; lia).
    assert (S1P : 0 <= ac_s1 F) by lia.
    assert (KS : forall a, SH.shadow_of (ac_s1 F + AF.A_SCR4) <= a
                           < SH.shadow_of (ac_s1 F + AF.A_SCR4) + Z.of_nat (SH.nshz (ac_s1 F + AF.A_SCR4) 32) -> bkeepA m m' a).
    { intros a Ha. destruct (Z.eq_dec a (SH.shadow_of (ac_s1 F + AF.A_SCR4))) as [->|NE]; [exact HK|].
      rewrite A_minvA.nshz_val in Ha by (unfold AF.A_SCR4 in *; lia).
      assert (SHN : SH.shadow_of (ac_s1 F + AF.A_SCR4 + 8) = SH.shadow_of (ac_s1 F + AF.A_SCR4) + 1).
      { rewrite !A_minvA.shadow_of_div. clear - A8. Z.div_mod_to_equations. lia. }
      apply (bkeepA_presF F (winHnA F)); [exact P| |].
      - rewrite A_minvA.shadow_of_div in Ha. unfold SH.SHB in Ha. clear - Ha TOP S1P. unfold AF.A_SCR4 in *. Z.div_mod_to_equations. lia.
      - apply (LF.aclient_shadow_stk AI F (winHnA F) (ac_s1 F + AF.A_SCR4 + 8) 24 a);
          [unfold AF.A_SCR4; lia| unfold AF.A_SCR4; lia| clear - A8; Z.div_mod_to_equations; lia| unfold AF.A_SCR4 in *; lia| lia
          | intros x Hx; apply NWh; unfold AF.A_SCR4 in *; lia|].
        rewrite A_minvA.nshz_val by (unfold AF.A_SCR4 in *; lia). rewrite SHN.
        rewrite !A_minvA.shadow_of_div in *. clear - Ha NE A8. Z.div_mod_to_equations. lia. }
    split; [eapply bytes_at_bkeepA; [| exact Z4]; intros a Ha; rewrite repeat_length in Ha; exact (KS a Ha)|].
    eapply wr_at_bkeepA; [| exact W4]; exact KS.
  Qed.

  (** the slot word the arm's join reloads into s5 (`ld s5,368(s1)`): run 4's first cell, ta_dlen223 = fr + 160 *)
  Lemma slot368A : forall F m, pslotsA F m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 368)
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (ac_fr F + 160))].
  Proof.
    intros F m (s & SC & _ & _ & _ & R4).
    unfold slots_ctxA in SC. cbv zeta in SC.
    destruct SC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                    & _ & _ & H223 & _).
    unfold AF.wcells, AF.slotsA_run4, AF.A_SLOT_RUN4 in R4. cbn [map] in R4.
    match type of R4 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ _ ?L =>
      assert (E : L = firstn 1 L ++ skipn 1 L) by (symmetry; apply firstn_skipn) end.
    rewrite E in R4. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_T0.rw_cells_app_inv in R4.
    destruct R4 as [R4 _]. cbn [firstn] in R4. rewrite H223 in R4. exact R4.
  Qed.
End HnA.

(** the two mf records agree field for field *)
Lemma mf_mfA : forall k d d', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf k d d' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA k d d'.
Proof. intros k d d' []. constructor; assumption. Qed.

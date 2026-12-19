(*                      (claim AU_A21): the frame facts the AU arm-21 proof threads through its sites' presFA posts (   ,
   mine): cells all of whose bytes are client addresses of [aclientA F W] ride through [presFA F W]; the arm's slots (the real
   frame [s1, s1 + 536)) and its scratch (pscratchA r4) ride through a site's post window when that window misses them. *)
(* Modified by Theorem Labs, 2026-12. Use the shared client memory frame. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Step Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Framework Require Client.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section FrameF.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.

  Lemma bytes_at_presFA : forall F W m m' A bs, presFA AI F W m m' ->
    (forall a, A <= a < A + Z.of_nat (length bs) -> aclientA AI F W a) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m A bs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m' A bs.
  Proof.
    intros F W m m' A bs P C (Ha & Hl & Hb). split; [lia|]. split; [lia|]. intros i Hi.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd in *.
    destruct (P (A + Z.of_nat i) ltac:(lia) (C (A + Z.of_nat i) ltac:(lia))) as [E _]. rewrite E. apply Hb. exact Hi.
  Qed.

  Lemma wr_at_presFA : forall F W m m' A n, presFA AI F W m m' ->
    (forall a, A <= a < A + n -> aclientA AI F W a) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at psegs m A n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at psegs m' A n.
  Proof.
    intros F W m m' A n P C (Ha & Hn & Hw). split; [lia|]. split; [lia|]. intros i Hi.
    destruct (P (A + i) ltac:(lia) (C (A + i) ltac:(lia))) as [_ W1]. apply W1, Hw, Hi.
  Qed.

  Lemma rw_cells_presFA : forall F W m m' A cs, presFA AI F W m m' ->
    (forall a, A <= a < A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) -> aclientA AI F W a) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A cs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' A cs.
  Proof.
    intros F W m m' A cs P C [[Hwf Hb] Hw]. split; [split; [exact Hwf|]|].
    - eapply bytes_at_presFA; [exact P| |exact Hb].
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_length by exact Hwf. exact C.
    - eapply wr_at_presFA; [exact P| exact C| exact Hw].
  Qed.

  (** an address of the real frame at / above sp, below 2^47 and outside the window, is a client address *)
  Lemma aclient_stk : forall F (W : Z -> Prop) a, ac_sp F <= a < 2^47 -> ~ W a -> aclientA AI F W a.
  Proof. intros F W a H1 H2. left. split; [exact H1| exact H2]. Qed.

  #[local] Ltac slot_lia :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *; lia.

  (** the arm's slots ride through a step that keeps the client addresses outside a window missing [s1, s1 + 536) *)
  Lemma pslotsA_presFA : forall F (W : Z -> Prop) m m', ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    (forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ W a) ->
    presFA AI F W m m' -> pslotsA F m -> pslotsA F m'.
  Proof.
    intros F W m m' S1 TOP NW P (s & SC & R1 & R2 & R3 & R4).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_runs_size s) as (Z1 & Z2 & Z3 & Z4).
    exists s. split; [exact SC|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *.
    split; [|split; [|split]].
    - eapply rw_cells_presFA; [exact P| |exact R1]. intros a Ha. rewrite Z1 in Ha. apply aclient_stk; [slot_lia| apply NW; slot_lia].
    - eapply rw_cells_presFA; [exact P| |exact R2]. intros a Ha. rewrite Z2 in Ha. apply aclient_stk; [slot_lia| apply NW; slot_lia].
    - eapply rw_cells_presFA; [exact P| |exact R3]. intros a Ha. rewrite Z3 in Ha. apply aclient_stk; [slot_lia| apply NW; slot_lia].
    - eapply rw_cells_presFA; [exact P| |exact R4]. intros a Ha. rewrite Z4 in Ha. apply aclient_stk; [slot_lia| apply NW; slot_lia].
  Qed.
  (** a shadow byte of a run [A, A + n) of client addresses at / above sp (A 8-aligned) is a client address *)
  Lemma aclient_shadow_stk : forall F (W : Z -> Prop) A n a, ac_sp F <= A -> 0 <= A -> A mod 8 = 0 -> A + n <= 2^47 -> 0 < n ->
    (forall x, A <= x < A + n -> ~ W x) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of A <= a
      < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz A n) ->
    aclientA AI F W a.
  Proof.
    intros F W A n a SP A0 A8 TOP N0 NW Ha.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val in Ha by lia.
    rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in Ha.
    right; right; right; right. exists (A + 8 * (a - (A / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB))).
    assert (E : A = 8 * (A / 8)) by (pose proof (Z.div_mod A 8 ltac:(lia)); lia).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.div8_bounds (A + n - 1)).
    split; [left; lia|]. split; [apply NW; lia|].
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
    rewrite E at 1. rewrite <- Z.mul_add_distr_l, Z.mul_comm, Z.div_mul by lia. lia.
  Qed.

  (** a shadow byte of a run [A, A + n) inside a caller's fake frame (A 8-aligned) is a client address *)
  Lemma aclient_shadow_fk : forall F (W : Z -> Prop) b A n a, In b (ac_fk F) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= A ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b ->
    A mod 8 = 0 -> 0 < n -> 0 <= A ->
    (forall x, A <= x < A + n -> ~ W x) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of A <= a
      < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz A n) ->
    aclientA AI F W a.
  Proof.
    intros F W b A n a Hb B1 B2 A8 N0 A0 NW Ha.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val in Ha by lia.
    rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in Ha.
    right; right; right; right. exists (A + 8 * (a - (A / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB))).
    assert (E : A = 8 * (A / 8)) by (pose proof (Z.div_mod A 8 ltac:(lia)); lia).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.div8_bounds (A + n - 1)).
    split; [right; exists b; split; [exact Hb| lia]|]. split; [apply NW; lia|].
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
    rewrite E at 1. rewrite <- Z.mul_add_distr_l, Z.mul_comm, Z.div_mul by lia. lia.
  Qed.

  #[local] Ltac scr_lia :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS, A_V_OFF, A_V_SIZE in *; lia.

  (** the arm's scratch (pscratchA r4) rides through a step that keeps the client addresses outside a window missing the
      real frame [s1, s1 + 536) and the locals band [fr + 32, fr + 480) *)
  Lemma pscratchA_presFA : forall F (W : Z -> Prop) m m', actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    (forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ W a) -> (forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ W a) ->
    presFA AI F W m m' -> pscratchA F m -> pscratchA F m'.
  Proof.
    intros F W m m' AOK S1 TOP NWs NWf P (P1 & P2 & P3 & P4 & P5 & P6 & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
    pose proof (actx_okA_site F AOK) as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP' & FKR & FKA & VLOC0 & _).
    destruct VLOC0 as (cf & INF & VSZ). pose proof (FKA _ INF) as BK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
    assert (IMG0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc). unfold ARM_STACK_A in ALS.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in *.
    split; [destruct P1 as (j & P1); exists j; eapply rw_cells_presFA; [exact P| |exact P1]; intros a Ha;
            change (Z.of_nat _) with 64 in Ha; apply aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [destruct P2 as (j & P2); exists j; eapply rw_cells_presFA; [exact P| |exact P2]; intros a Ha;
            change (Z.of_nat _) with 8 in Ha; apply aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [destruct P3 as (j & P3); exists j; eapply rw_cells_presFA; [exact P| |exact P3]; intros a Ha;
            change (Z.of_nat _) with 8 in Ha; apply aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [destruct P4 as (j & P4); exists j; eapply rw_cells_presFA; [exact P| |exact P4]; intros a Ha;
            change (Z.of_nat _) with 32 in Ha; apply aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split.
    { destruct P5 as (j & P5); exists j; eapply rw_cells_presFA; [exact P| |exact P5]; intros a Ha.
      change (Z.of_nat _) with 448 in Ha. right; right; left. eexists. split; [exact INF|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
      split; [scr_lia| apply NWf; scr_lia]. }
    split.
    { eapply rw_cells_presFA; [exact P| |exact P6]; intros a Ha.
      change (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)) with 56 in Ha.
      apply (aclient_shadow_fk F W _ (ac_fr F + 32) 448 a INF);
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size];
        try scr_lia.
      - intros x Hx. apply NWf. lia.
      - rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia.
        rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in *. lia. }
    split; [eapply bytes_at_presFA; [exact P| |exact Z1]; intros a Ha; rewrite repeat_length in Ha;
            apply (aclient_shadow_stk F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply wr_at_presFA; [exact P| |exact W1]; intros a Ha;
            apply (aclient_shadow_stk F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply bytes_at_presFA; [exact P| |exact Z2]; intros a Ha; rewrite repeat_length in Ha;
            apply (aclient_shadow_stk F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply wr_at_presFA; [exact P| |exact W2]; intros a Ha;
            apply (aclient_shadow_stk F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply bytes_at_presFA; [exact P| |exact Z3]; intros a Ha; rewrite repeat_length in Ha;
            apply (aclient_shadow_stk F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply wr_at_presFA; [exact P| |exact W3]; intros a Ha;
            apply (aclient_shadow_stk F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply bytes_at_presFA; [exact P| |exact Z4]; intros a Ha; rewrite repeat_length in Ha;
            apply (aclient_shadow_stk F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) 32 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    eapply wr_at_presFA; [exact P| |exact W4]; intros a Ha;
      apply (aclient_shadow_stk F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) 32 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha].
  Qed.

  (** a machine walk (in the AU footprint form, for every continuation) in front of a model action *)
  Lemma implMDA_walk : forall {A} RNG (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA A) s
      (Q : A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop) ms ms',
    (forall P : machine_state -> Prop, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG P ms' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG P ms) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG c s Q ms' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms ms' W H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA in *.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.implF_evtF.
    - apply W. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. exact (eq_refl ms').
    - intros ms'' E. cbv beta in E. subst ms''. exact H.
  Qed.

  (** a machine run (in the AU footprint form) with any post P in front of a model action *)
  Lemma implMDA_evtF : forall {A} RNG (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA A) s
      (Q : A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop)
      (P : machine_state -> Prop) ms,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG P ms ->
    (forall ms', P ms' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG c s Q ms') ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q P ms H K. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA in *.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.implF_evtF; [exact H| exact K].
  Qed.

  (** presFA: transitivity and widening (    copies of this seat's sites/au/acct_post_r2_proof.v Section PresF, so the arm
      proof does not wait on that site proof's placement) *)
  Lemma presFA_trans : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof. intros F W m n p.
    exact (Client.trans (Client.Build_interpretation (aclientA AI F W) (fun m x => wview psegs m x <> None)) m n p). Qed.

  Lemma aclientA_anti : forall F (W W' : Z -> Prop) a, (forall x, W x -> W' x) -> aclientA AI F W' a -> aclientA AI F W a.
  Proof.
    intros F W W' a HW C. unfold aclientA in *.
    destruct C as [(C1 & C2)|[C|[(b & Hb & C1 & C2)|[C|(a' & C1 & C2 & C3)]]]].
    - left. split; [exact C1| intro X; apply C2, HW, X].
    - right; left. exact C.
    - right; right; left. exists b. split; [exact Hb| split; [exact C1| intro X; apply C2, HW, X]].
    - right; right; right; left. exact C.
    - right; right; right; right. exists a'. split; [exact C1| split; [intro X; apply C2, HW, X| exact C3]].
  Qed.

  Lemma presFA_widen : forall F (W W' : Z -> Prop) m m', (forall x, W x -> W' x) -> presFA AI F W m m' -> presFA AI F W' m m'.
  Proof. intros F W W' m m' HW P a Ha C. apply P; [exact Ha|]. exact (aclientA_anti F W W' a HW C). Qed.
End FrameF.

(** the V window is in the arm window (acct_post_r2_proof.v winVA_arm,     copy) *)
Lemma winVA_arm : forall F a, winVA F a -> winArmA F a.
Proof. intros F a H. left. exact H. Qed.

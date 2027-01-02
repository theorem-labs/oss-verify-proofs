(*                        (the RTlsA ed.2 round,            ): DUAU edition for D17b/DUAU/Tr2/RTlsA ed.2          (rauxv_okA keeps its name and arity; its body is the 7706-true form). PROOF-ONLY: the rauxv_okA binders are auvs / aur and LN comes from Lib.Arr.u64s_length (as in the DUA editions); no statement changed. SUPERSEDES                                   *)
(*                          (                     , re-taken by             after              's release       ; for rows
   AU_V1_HEAD (mine) and AU_V5_SUB5 (             , its        word); api r2          ASAN+UBSAN, lps         ):
                             , module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_okitA = the AU twin of the 11-15
   Both D17b/Both/DUA/Sp/A_okitA.v (     , 0 replay lines), the pieces the AU obj and      arms need: they write S in
   target_run's REAL frame (S_A F = ac_s1 F + 504 = ac_sp F + 504, above sp) beside V and a callee's frame below sp, and no
   AU close takes a real-frame window (ASpClose.frag_closeA: ASpKit.win_vs; ASpKitW.sprivA_munchG: win_g; A_minvA.warmA).
   Carried, 11-15 names: insideb / insideb_false / outside_app_invOK / outside_appOK / munch_catA / munch_subA / munch_symA
   (l.50-86), munch_hybA (l.96-120), S_cellsA_of (l.176-202), minvc_rfA (l.228-325), sprivA_rfA (l.358-392),
   rw_cells_presFA_keep (l.396-408), sprivA_presVSA (l.410-502).
   r2 changes (counted, nothing else):
   - module paths: the AU vocabulary D17b/DUAU/{AddrAU, DAUImg}, D17b/DUAU/Tr2/{ArmStmtA, ASpFrame, ASpInv, ShadowA, StackA,
     ShadowWrA, LayoutA, StdioFilesA, RTlsA, PenvA, SpineStmtA, AsanW}, the kits D17b/DUAU/Tr2/Sp/{ASpPres, A_minvA, ASpKit,
     ASpKitB, ASpKitW, A_hclearA, ShadowKitA}, D17b/DU/Tr2/{PSpFrame, PSpInv} for D17b/DU/Sp/{USpFrame, USpInv};
   - NOT carried: set_tmpA and its lemmas, slots_tmp_splitA / slots_tmp_joinA, win_tmpA / disjoint_from_tmpA (the AU frame
     has no loop temporaries in the slot record; the arms keep them in registers). In their place win_SA / disjoint_from_SA,
     the same Forall over S alone [s1 + 504, s1 + 524);
   - NEW (the AU frame): scr4_splitA / scr4_joinA (pscratchA's A_SCR4 cell [s1 + 504, s1 + 536) as S's 20 bytes and the
     word's 12; 11-15 kept S as its own sprivA cell);
   - minvc_rfA: the AU MemInvAo's 26 conjuncts (penvA = penvA_m /\ penvA_rng); the runtime cells' range by AddrAU.seg2_lo /
     seg3_hi (as ASpKitB.BaseA_munch_rf), for the 11-15 numerals;
   - sprivA_rfA: the slot record unchanged (s for 11-15 s / s'); S's bytes by A_SCR4 (scr4_joinA); the AU sprivA's
     pscratchA shadow facts kept (shz0_munch_band / wr_at_transport); the real frame 640 / 656 (tr_s1_cases);
   - sprivA_presVSA: the AU sprivA; S's shadow groups 63 and 64 (11-15: 44 and 45) from S's own facts; the 12 bytes after S
     by presFA; the AU fake frame's V at F + 480 .. 1128 (A_V_OFF 480, A_V_SIZE 648);
   - NEW     helper pscr_shA: pscratchA's eight shadow facts from the real frame's shz0 / shw, proved once (inline in
     sprivA_presVSA's context the same tactic took 3.4 s user).
   Statement list approved by                    (its                V1 and V5 only need these).
   No hypotheses beyond minvc_rfA's LR_FRAME / GS_FRAME (11-15 l.216-227, word for word over the AU vocabulary).
   Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpKitB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA ASpKitW ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA DslZlib.zt DslZlib.zobj).

(* ------------------------------------------------------------------ *)
(** ** windows: membership as a boolean, appends (11-15 l.50-86) *)
(* ------------------------------------------------------------------ *)
Fixpoint insideb (W : list (Z * Z)) (x : Z) : bool :=
  match W with [] => false | (lo, hi) :: W' => ((lo <=? x) && (x <? hi)) || insideb W' x end.

Lemma insideb_false : forall W x, insideb W x = false -> outside W x.
Proof.
  induction W as [|[lo hi] W IH]; intros x H; cbn in *; [exact I|].
  apply orb_false_iff in H. destruct H as [H1 H2]. split; [| apply IH; exact H2].
  intros [L1 L2]. apply (proj2 (Z.leb_le _ _)) in L1. apply (proj2 (Z.ltb_lt _ _)) in L2. rewrite L1, L2 in H1. discriminate.
Qed.

Lemma outside_app_invOK : forall W1 W2 x, outside (W1 ++ W2) x -> outside W1 x /\ outside W2 x.
Proof.
  induction W1 as [|[lo hi] W1 IH]; intros W2 x H; cbn in *; [split; [exact I| exact H]|].
  destruct H as [H1 H2]. destruct (IH W2 x H2) as [O1 O2]. split; [split; [exact H1| exact O1]| exact O2].
Qed.

Lemma outside_appOK : forall W1 W2 x, outside W1 x -> outside W2 x -> outside (W1 ++ W2) x.
Proof.
  induction W1 as [|[lo hi] W1 IH]; intros W2 x H1 H2; cbn in *; [exact H2|].
  destruct H1 as [H1 H1']. split; [exact H1| apply IH; [exact H1'| exact H2]].
Qed.

Lemma munch_catA : forall W1 W2 (m1 m2 m3 : word -> option byte), munch W1 m1 m2 -> munch W2 m2 m3 -> munch (W1 ++ W2) m1 m3.
Proof.
  intros W1 W2 m1 m2 m3 H1 H2 x Hx. apply outside_app_invOK in Hx. destruct Hx as [O1 O2].
  rewrite (H2 x O2). apply H1, O1.
Qed.

Lemma munch_subA : forall W W' (m m' : word -> option byte), munch W m m' -> (forall x, outside W' x -> outside W x) ->
  munch W' m m'.
Proof. intros W W' m m' H S x Hx. apply H, S, Hx. Qed.

Lemma munch_symA : forall W (m m' : word -> option byte), munch W m m' -> munch W m' m.
Proof. intros W m m' H x Hx. symmetry. apply H, Hx. Qed.

Section Hyb.
  Context {rc : runConstT}.

  Lemma wview_extA : forall (m1 m2 : word -> option byte) x, m1 x = m2 x -> wview psegs m1 x = wview psegs m2 x.
  Proof. intros m1 m2 x H. unfold wview. rewrite H. reflexivity. Qed.

  (** a mixed write split through a hybrid memory (11-15 l.96-120) *)
  Lemma munch_hybA : forall W W1 W2 (m m' : word -> option byte),
    munch W m m' -> wmono psegs m m' -> mem_inv psegs m -> mem_inv psegs m' ->
    (forall x, outside W1 x -> outside W2 x -> outside W x) ->
    exists mi, munch W2 m mi /\ wmono psegs m mi /\ mem_inv psegs mi /\ munch W1 mi m' /\ wmono psegs mi m'
               /\ (forall x, insideb W2 (bv_unsigned x) = true -> mi x = m' x).
  Proof.
    intros W W1 W2 m m' MU WM MI MI' COV.
    exists (fun x => if insideb W2 (bv_unsigned x) then m' x else m x).
    split; [| split; [| split; [| split; [| split]]]].
    - intros x Hx. destruct (insideb W2 (bv_unsigned x)) eqn:E; [| reflexivity].
      exfalso. revert Hx E. generalize (bv_unsigned x). clear. induction W2 as [|[lo hi] W2 IH]; intros z Hx E; cbn in *.
      + discriminate.
      + destruct Hx as [H1 H2]. apply orb_true_iff in E. destruct E as [E|E]; [| exact (IH z H2 E)].
        apply andb_true_iff in E. destruct E as [E1 E2]. apply H1. split; [apply Z.leb_le; exact E1| apply Z.ltb_lt; exact E2].
    - intros x Hx. destruct (insideb W2 (bv_unsigned x)) eqn:E.
      + rewrite (wview_extA _ m' x) by (rewrite E; reflexivity). apply WM, Hx.
      + rewrite (wview_extA _ m x) by (rewrite E; reflexivity). exact Hx.
    - intros a b H. destruct (insideb W2 (bv_unsigned a)); [apply (MI' a b H)| apply (MI a b H)].
    - intros x Hx. destruct (insideb W2 (bv_unsigned x)) eqn:E; [reflexivity|].
      apply MU. apply COV; [exact Hx| apply insideb_false; exact E].
    - intros x Hx. destruct (insideb W2 (bv_unsigned x)) eqn:E.
      + rewrite (wview_extA _ m' x) in Hx by (rewrite E; reflexivity). exact Hx.
      + rewrite (wview_extA _ m x) in Hx by (rewrite E; reflexivity). apply WM, Hx.
    - intros x E. rewrite E. reflexivity.
  Qed.
End Hyb.

(* ------------------------------------------------------------------ *)
(** ** S's bytes (11-15 l.176-202) and, NEW for the AU frame, pscratchA's A_SCR4 cell as S + the word's 12 bytes *)
(* ------------------------------------------------------------------ *)
Section Slots.
  Context {rc : runConstT}.

  (** S's 20 bytes of anything, as the three cells the walks store into *)
  Lemma S_cellsA_of : forall m A (S : list byte), rw_cells psegs m A [CB 20 S] ->
    exists u0 u1 u2 : word, rw_cells psegs m A [C8 u0; C8 u1; C4 u2].
  Proof.
    intros m A S H.
    assert (L : length S = 20%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
    exists (Z_to_bv 64 (zjunk (firstn 8 S))), (Z_to_bv 64 (zjunk (firstn 8 (skipn 8 S)))),
      (Z_to_bv 64 (zjunk (skipn 16 S))).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_recast; [exact H| cbn; tauto| |reflexivity].
    assert (E4 : cells_bytes [C4 (Z_to_bv 64 (zjunk (skipn 16 S)))] = skipn 16 S).
    { assert (L4 : length (skipn 16 S) = 4%nat) by (rewrite length_skipn; lia).
      cbn [cells_bytes cbytes app]. unfold le4. rewrite app_nil_r.
      assert (R : 0 <= zjunk (skipn 16 S) < 2^64).
      { unfold zjunk. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Bytes.bytes_le_to_Z_le_val.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Bytes.le_val_range (map bv_unsigned (skipn 16 S))
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Bytes.bytes_ok_map (skipn 16 S))) as R.
        rewrite length_map, L4 in R. cbn in R. lia. }
      rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
      rewrite Z.mod_small by lia. unfold zjunk.
      pose proof (Z_to_le_bytes_to_Z (skipn 16 S)) as ZZ. rewrite L4 in ZZ. exact ZZ. }
    pose proof (junk8_C8 (firstn 8 S) ltac:(rewrite length_firstn; lia)) as E1.
    pose proof (junk8_C8 (firstn 8 (skipn 8 S)) ltac:(rewrite length_firstn, length_skipn; lia)) as E2.
    cbn [cells_bytes cbytes] in E1, E2, E4 |- *. rewrite app_nil_r in E1, E2, E4. rewrite !app_nil_r.
    rewrite E1, E2, E4.
    assert (Q : firstn 8 (skipn 8 S) ++ skipn 16 S = skipn 8 S).
    { change (skipn 16 S) with (skipn (8 + 8) S). rewrite <- skipn_skipn. apply firstn_skipn. }
    rewrite Q. apply firstn_skipn.
  Qed.

  (** NEW (the AU frame): the A_SCR4 cell (32 bytes at s1 + 504) as S (20) and the word's 12 *)
  Lemma scr4_splitA : forall m A (j : list byte), rw_cells psegs m A [CB 32 j] ->
    rw_cells psegs m A [CB 20 (firstn 20 j)] /\ rw_cells psegs m (A + 20) [CB 12 (skipn 20 j)].
  Proof.
    intros m A j H.
    assert (L : length j = 32%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
    assert (H2 : rw_cells psegs m A ([CB 20 (firstn 20 j)] ++ [CB 12 (skipn 20 j)])).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_recast; [exact H| | |reflexivity].
      - cbn. rewrite length_firstn, length_skipn. lia.
      - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn. }
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app in H2. destruct H2 as [H1 H3].
    split; [exact H1|]. cbn [cells_size csize Z.of_nat Pos.of_succ_nat Pos.succ] in H3. exact H3.
  Qed.

  Lemma scr4_joinA : forall m A (S rest : list byte), rw_cells psegs m A [CB 20 S] -> rw_cells psegs m (A + 20) [CB 12 rest] ->
    rw_cells psegs m A [CB 32 (S ++ rest)].
  Proof.
    intros m A S rest H1 H2.
    assert (H : rw_cells psegs m A ([CB 20 S] ++ [CB 12 rest])).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app. split; [exact H1|].
      cbn [cells_size csize Z.of_nat Pos.of_succ_nat Pos.succ]. exact H2. }
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitW.rw_cells_as_CB in H; [| reflexivity].
    cbn [app cells_bytes cbytes cells_size csize Nat.add] in H. rewrite !app_nil_r in H. exact H.
  Qed.
End Slots.

(* ------------------------------------------------------------------ *)
(** ** the opened invariant across a real-frame window (11-15 l.204-325) *)
(* ------------------------------------------------------------------ *)
#[local] Ltac rwi MU DB H := eapply rw_cells_munchD; [exact H| exact MU| apply DB; cbn; lia].

Section RF.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.

  Lemma minvc_rfA : forall F RNG (d : DS) st m m' (c : vmc) LA LBL errv W lo hi,
    MemInvAo librep hp AI glob_shzA F RNG d st m c LA LBL errv -> actx_okA F ->
    munch W m m' -> wmono psegs m m' -> mem_inv psegs m' -> win_rf lo hi W ->
    ac_sp F <= lo -> lo <= hi -> hi <= ac_ab F -> AddrAU.img_hi <= V_A F -> V_A F + A_V_SIZE <= ac_lo F ->
    MemInvAo librep hp AI glob_shzA F RNG d st m' c LA LBL errv.
  Proof.
    intros F RNG d st m m' c LA LBL errv W lo hi MO AOK MU WM MI' HW L1 L12 L2 VI VL.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr)).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & _). unfold ARM_STACK_A in ALS.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (win_rf_amem _ _ _ HW ltac:(unfold HIGHMEM_LO, ARM_STACK_A in *; lia) ltac:(lia)) as HA.
    assert (DB : forall A k, A + k <= lo -> disjoint_from W A k) by (intros A k H; eapply disjoint_from_in; [exact HW| lia]).
    assert (DA : forall A k, hi <= A -> disjoint_from W A k) by (intros A k H; eapply disjoint_from_in; [exact HW| lia]).
    (* the blocks lie below ATOP *)
    assert (DBK : forall b, In b (ac_lb F ++ LA ++ LBL) -> disjoint_from W (ab3_addr b) (ab3_size b)).
    { intros b Hb. pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F LA LBL m b HP Hb) as (_ & _ & BR). apply DB. lia. }
    assert (DLA : forall b, In b LA -> disjoint_from W (ab3_addr b) (ab3_size b)).
    { intros b Hb. apply DBK. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split; [unfold VAT in *; eapply rw_cells_munchD; [exact V| exact MU| rewrite vcells_size; apply DB; unfold VSIZE, A_V_SIZE in *; lia]|].
    split; [exact REL|]. split; [exact WF|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitW.arena_chain_munchA; [exact CH| exact MU| exact WM| exact DLA]|].
    split.
    { eapply scratch_okA_munchD; [exact SCR| reflexivity| exact MU| apply DB; lia| apply DB; lia| apply DB; lia| apply DB; lia
                                 | exact DLA]. }
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
      eapply Forall_impl; [| exact HW]. intros [l h] X. cbn in X |- *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      left. left. unfold ARM_STACK_A in *. lia. }
    split.
    { apply (LR_FRAME m m' d (pws c) LA LBL LR); [| eapply arena_chain_blocks_ofA; exact CH].
      intros a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite Mem.wa_unsigned by lia.
      assert (BLK : forall a0, in_ablk3 LBL a0 \/ in_ablk3 (lib_arenaA LA) a0 -> 0 <= a0 /\ a0 < ATOP).
      { intros a0 [(b & Hb & Hr)|(b & Hb & Hr)].
        - assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
          pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F LA LBL m b HP HbL) as (BK & _ & BR).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK. lia.
        - assert (HbL : In b (ac_lb F ++ LA ++ LBL))
            by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arenaA; exact Hb).
          pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F LA LBL m b HP HbL) as (BK & _ & BR).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK. lia. }
      destruct HC as [HC|[HC|[HC|(a' & Ha' & ->)]]].
      - pose proof (BLK a (or_introl HC)). eapply (disjoint_outside W a 1); [apply DB; lia| lia].
      - pose proof (BLK a (or_intror HC)). eapply (disjoint_outside W a 1); [apply DB; lia| lia].
      - eapply (disjoint_outside W a 1); [apply DB; unfold A_DSLC_HI in *; lia| lia].
      - pose proof (BLK a' Ha') as B'. pose proof (div8_bounds a').
        eapply (disjoint_outside W (shadow_of a') 1); [| lia].
        apply disjoint_from_band; [exact HA| |]; rewrite shadow_of_div; unfold SHB, HIGHMEM_LO; lia. }
    split.
    { destruct AEF as (A1 & A2 & A3 & (rest & LRs & A4)). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [rwi MU DB A1|]. split; [rwi MU DB A2|]. split; [rwi MU DB A3|]. exists rest. split; [exact LRs|].
      eapply rw_cells_munchD; [exact A4| exact MU| apply DB].
      change (Z.of_nat (cells_size [CB 4096 _])) with 4096. lia. }
    split; [eapply stdout_file_munchA; [exact SO| exact MU| apply DB; lia| apply DB; lia]|].
    pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F LA LBL m (ac_buf F) HP ltac:(apply in_or_app; left; exact INB))
      as (_ & _ & BUFR).
    split; [eapply bytes_at_munchD; [exact PAY| exact MU|]|].
    { apply DB. unfold to_bytes, Prelim.zlength in *. rewrite length_map. lia. }
    split; [eapply bytes_at_munchD; [exact CFG| exact MU|]|].
    { apply DB. unfold to_bytes, Prelim.zlength in *. rewrite length_map. lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [unfold RERRNO_A in *; rwi MU DB ERR|].
    split; [destruct SPC as [U1 U2]; unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *; split; [rwi MU DB U1| rwi MU DB U2]|].
    split; [exact MI'|].
    split; [eapply stk_munchA; [exact STK| exact MU| exact WM| apply DB; lia]|].
    split.
    { destruct AUX as (av & auvs & aur & rnd & C1 & BA1 & BA2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auvs, aur, rnd. split; [| split; [| split]].
      - unfold RAUXV_CELL in *. rwi MU DB C1.
      - eapply bytes_at_munchD; [exact BA1| exact MU| apply DA; lia].
      - eapply bytes_at_munchD; [exact BA2| exact MU| apply DA; lia].
      - repeat (split; [assumption|]). exact XS. }
    split.
    { eapply A_hclearA.rt_cellsA_munch; [exact RTC| exact MU| exact WM|]. intros x Hx.
      eapply disjoint_outside; [apply (DB AddrAU.seg2_lo (AddrAU.seg3_hi - AddrAU.seg2_lo)); lia| lia]. }
    split.
    { unfold stk_shz0 in *. eapply shz0_munch_band; [exact SZ0| exact MU| exact HA| | |]; unfold ARM_STACK_A in *; lia. }
    split; [unfold stk_shw, shw in *; eapply wr_at_transport; [exact SW| exact WM]|].
    split.
    { pose proof (div8_bounds (V_A F)). eapply shz0_munch_band; [exact SHZV| exact MU| exact HA| | |];
        unfold A_V_SIZE in *; lia. }
    split.
    { eapply GS_FRAME; [exact GLOB|]. intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HI0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI1.
      split; [| intros X; apply WM; exact X].
      pose proof (div8_bounds a). apply MU.
      rewrite Mem.wa_unsigned by (rewrite shadow_of_div; unfold SHB; lia).
      eapply (disjoint_outside W (shadow_of a) 1); [| lia].
      apply disjoint_from_band; [exact HA| |]; rewrite shadow_of_div; unfold SHB, HIGHMEM_LO; lia. }
    split; [eapply vhull_okA_mono; [exact VH| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl]|].
    split; [| exact PENr].
    eapply penvA_m_munchA; [exact PENm| exact MU| exact WM| | | | | |];
      [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashsafe; repeat split| ..]; apply DB;
      try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.got_ssp, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard; lia.
  Qed.
End RF.

(* ------------------------------------------------------------------ *)
(** ** S in the real frame (the AU twin of the 11-15 win_tmpA, l.333-346: S alone, [s1 + 504, s1 + 524)) *)
(* ------------------------------------------------------------------ *)
Definition win_SA (F : actxA) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => ac_s1 F + A_S_OFF <= fst iv /\ snd iv <= ac_s1 F + A_S_OFF + 20) W.

Lemma win_SA_in : forall F W, win_SA F W -> win_in (ac_s1 F + A_S_OFF) (ac_s1 F + A_S_OFF + 20) W.
Proof. intros F W HW. eapply Forall_impl; [| exact HW]. intros [l h] X. cbn in *. lia. Qed.

Lemma disjoint_from_SA : forall F W A k, win_SA F W ->
  (A + k <= ac_s1 F + A_S_OFF \/ ac_s1 F + A_S_OFF + 20 <= A) -> disjoint_from W A k.
Proof. intros F W A k HW H. eapply disjoint_from_in; [exact (win_SA_in F W HW)| exact H]. Qed.

Lemma nth_error_repeatA : forall {X} (x : X) k i, (i < k)%nat -> nth_error (repeat x k) i = Some x.
Proof. intros X x. induction k as [|k IH]; intros [|i] H; cbn; try lia; try reflexivity. apply IH. lia. Qed.

#[local] Ltac csz := cbn [cells_size csize sv_cells saves_cells wcells slotsA_run1 slotsA_run2 slotsA_run3 slotsA_run4
                          fkband_cells fkband_sh concat fkhdr_cells map repeat app Nat.add Z.of_nat
                          Pos.of_succ_nat Pos.succ].
#[local] Ltac shsub Z SW :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 _ _ _ _ =>
      lazymatch type of Z with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 _ _ ?P ?L =>
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub _ _ P L); [lia| lia| lia| lia| lia| exact Z] end
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw _ _ _ _ =>
      lazymatch type of SW with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw _ _ ?P ?L =>
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub _ _ P L); [lia| lia| lia| lia| lia| exact SW] end
  end.
#[local] Ltac shsub8 Z SW :=
  split; [shsub Z SW|]; split; [shsub Z SW|]; split; [shsub Z SW|]; split; [shsub Z SW|];
  split; [shsub Z SW|]; split; [shsub Z SW|]; split; [shsub Z SW| shsub Z SW].

Section SprivTmp.
  Context {rc : runConstT}.

  (**      pscratchA's eight shadow facts from the real frame's (proved once, in a small context; shsub8 inside
      sprivA_presVSA's context took 3.4 s user) *)
  Lemma pscr_shA : forall m SP SPE, 0 <= SP -> SP + 640 <= SPE <= SP + 672 -> SPE <= 2^47 ->
    shz0 psegs m SP (SPE - SP) -> shw psegs m SP (SPE - SP) ->
    shz0 psegs m (SP + 112) 64 /\ shw psegs m (SP + 112) 64 /\ shz0 psegs m (SP + 232) 8 /\ shw psegs m (SP + 232) 8
    /\ shz0 psegs m (SP + 360) 8 /\ shw psegs m (SP + 360) 8 /\ shz0 psegs m (SP + 504) 32 /\ shw psegs m (SP + 504) 32.
  Proof. intros m SP SPE H0 H1 H2 Z SW. shsub8 Z SW. Qed.

  (** S rewritten in the real frame (11-15 l.358-392's sprivA_rfA; the AU slot record unchanged): the caller gives S *)
  Lemma sprivA_rfA : forall F SPE s sv m m' W,
    sprivA F SPE s sv m -> munch W m m' -> wmono psegs m m' -> win_SA F W ->
    (exists S, rw_cells psegs m' (ac_s1 F + A_S_OFF) [CB 20 S]) ->
    ac_s1 F = ac_sp F -> ac_sp F + 640 <= SPE <= ac_sp F + 672 -> SPE <= 2^47 -> HIGHMEM_LO <= ac_sp F ->
    0 <= ac_fr F -> ac_fr F + 2048 <= ac_sp F ->
    sprivA F SPE s sv m'.
  Proof.
    intros F SPE s sv m m' W ((T1 & T2 & T3 & T4) & (j1 & P2) & P3 & ((k1 & Q1) & (k2 & Q2) & (k3 & Q3) & (k4 & Q4) & (k5 & Q5) & Q6 & _ & _ & _ & _ & _ & _ & _ & _)
      & P5 & FK & Z1 & Z2 & SW) MU WM HW (S' & SS') S1 L1 L2 L3 F0 F1.
    pose proof (win_SA_in _ _ HW) as HI. unfold HIGHMEM_LO in L3.
    assert (HA : win_amem W).
    { eapply Forall_impl; [| exact HI]. intros [l h] X. cbn in *. unfold amem_rng, HIGHMEM_LO, A_S_OFF in *. lia. }
    destruct FK as (K1 & (j2 & K2) & (ln & K3) & (j3 & K4) & K5 & K6 & K7).
    pose proof (shadow_band (ac_fr F) ltac:(lia)) as (B1 & B2). rewrite shadow_of_div in B1, B2.
    pose proof (div8_bounds (ac_fr F)). pose proof (div8_bounds (ac_sp F)).
    unfold sprivA, fkprivA, slots_cellsA, pscratchA.
    unfold A_TR_LINE, A_TR_SLOT_FR2, A_TR_SAVES, A_TR_REAL, TR_STACK_A, A_TR_FRAME, ARM_STACK_A, A_SLOT_RUN1, A_SLOT_RUN2,
      A_SLOT_RUN3, A_SLOT_RUN4, A_SCR1, A_SCR2, A_SCR3, A_SCR4, A_TR_LOCALS, A_S_OFF in *.
    pose proof (nshz_val (ac_sp F) (SPE - ac_sp F) ltac:(lia) ltac:(lia)) as NV.
    pose proof (div8_bounds (ac_sp F + (SPE - ac_sp F) - 1)).
    assert (Z1' : shz0 psegs m' (ac_sp F) (SPE - ac_sp F)).
    { eapply shz0_munch_band; [exact Z1| exact MU| exact HA| | |]; lia. }
    assert (SW' : shw psegs m' (ac_sp F) (SPE - ac_sp F)) by (unfold shw in *; eapply wr_at_transport; [exact SW| exact WM]).
    rewrite S1 in *.
    (* the A_SCR4 cell: S from the caller, the word's 12 bytes kept *)
    pose proof (scr4_splitA m _ k4 Q4) as (_ & Q4b).
    assert (Q4b' : rw_cells psegs m' (ac_sp F + 504 + 20) [CB 12 (skipn 20 k4)])
      by (eapply rw_cells_munchD; [exact Q4b| exact MU| eapply disjoint_from_SA; [exact HW|]; rewrite S1; unfold A_S_OFF; csz; lia]).
    split.
    { split; [eapply rw_cells_munchD; [exact T1| exact MU| eapply disjoint_from_SA; [exact HW|]; rewrite S1; unfold A_S_OFF; csz; lia]|].
      split; [eapply rw_cells_munchD; [exact T2| exact MU| eapply disjoint_from_SA; [exact HW|]; rewrite S1; unfold A_S_OFF; csz; lia]|].
      split; [eapply rw_cells_munchD; [exact T3| exact MU| eapply disjoint_from_SA; [exact HW|]; rewrite S1; unfold A_S_OFF; csz; lia]|
              eapply rw_cells_munchD; [exact T4| exact MU| eapply disjoint_from_SA; [exact HW|]; rewrite S1; unfold A_S_OFF; csz; lia]]. }
    split; [exists j1; eapply rw_cells_munchD; [exact P2| exact MU| eapply disjoint_from_SA; [exact HW|]; rewrite S1; unfold A_S_OFF; csz; lia]|].
    split; [eapply rw_cells_munchD; [exact P3| exact MU| eapply disjoint_from_SA; [exact HW|]; rewrite S1; unfold A_S_OFF; csz; lia]|].
    split.
    { split; [exists k1; eapply rw_cells_munchD; [exact Q1| exact MU| eapply disjoint_from_SA; [exact HW|]; rewrite S1; unfold A_S_OFF; csz; lia]|].
      split; [exists k2; eapply rw_cells_munchD; [exact Q2| exact MU| eapply disjoint_from_SA; [exact HW|]; rewrite S1; unfold A_S_OFF; csz; lia]|].
      split; [exists k3; eapply rw_cells_munchD; [exact Q3| exact MU| eapply disjoint_from_SA; [exact HW|]; rewrite S1; unfold A_S_OFF; csz; lia]|].
      split; [exists (S' ++ skipn 20 k4); apply scr4_joinA; [exact SS'| exact Q4b']|].
      split; [exists k5; eapply rw_cells_munchD; [exact Q5| exact MU| eapply disjoint_from_SA; [exact HW|]; rewrite S1; unfold A_S_OFF; csz; lia]|].
      split; [eapply rw_cells_munchD; [exact Q6| exact MU|]; apply disjoint_from_band; [exact HA| |]; rewrite ?shadow_of_div; csz;
              unfold SHB, HIGHMEM_LO in *; lia|].
      exact (pscr_shA m' (ac_sp F) SPE ltac:(clear - L3; lia) ltac:(clear - L1; lia) ltac:(clear - L2; lia) Z1' SW'). }
    split; [eapply rw_cells_munchD; [exact P5| exact MU| eapply disjoint_from_SA; [exact HW|]; rewrite S1; unfold A_S_OFF; csz; lia]|].
    split.
    { split; [eapply rw_cells_munchD; [exact K1| exact MU| eapply disjoint_from_SA; [exact HW|]; rewrite S1; unfold A_S_OFF; csz; lia]|].
      split; [exists j2; eapply rw_cells_munchD; [exact K2| exact MU| eapply disjoint_from_SA; [exact HW|]; rewrite S1; unfold A_S_OFF; csz; lia]|].
      split; [exists ln; eapply rw_cells_munchD; [exact K3| exact MU| eapply disjoint_from_SA; [exact HW|]; rewrite S1; unfold A_S_OFF; csz; lia]|].
      split; [exists j3; eapply rw_cells_munchD; [exact K4| exact MU| eapply disjoint_from_SA; [exact HW|]; rewrite S1; unfold A_S_OFF; csz; lia]|].
      split; [eapply rw_cells_munchD; [exact K5| exact MU| eapply disjoint_from_SA; [exact HW|]; rewrite S1; unfold A_S_OFF; csz; lia]|].
      split; [eapply rw_cells_munchD; [exact K6| exact MU|]| eapply rw_cells_munchD; [exact K7| exact MU|]];
        (apply disjoint_from_band; [exact HA| |]); rewrite ?shadow_of_div; csz; unfold SHB, HIGHMEM_LO in *; lia. }
    split; [exact Z1'|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitW.stk_wmono_hi; [exact Z2| exact WM| unfold HIGHMEM_LO in *; lia]|].
    exact SW'.
  Qed.

  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.

  (** cells whose every byte is a client address of a step keep across it (11-15 l.396-408) *)
  Lemma rw_cells_presFA_keep : forall F Wn m m' A cs,
    rw_cells psegs m A cs -> presFA AI F Wn m m' ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> aclientA AI F Wn a) -> rw_cells psegs m' A cs.
  Proof.
    intros F Wn m m' A cs [[Hwf HB] HW0] PR CL. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) (CL (A + Z.of_nat i) ltac:(lia))) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) (CL (A + i) ltac:(lia))) as [_ X]. apply X. apply W2. exact Hi.
  Qed.

  (** the spine-private cells across a serializer (11-15 l.410-502): its post keeps every client address outside V and
      S, rewrites S and keeps S's shadow zero and writable *)
  Lemma sprivA_presVSA : forall F SPE s sv m m' (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock),
    sprivA F SPE s sv m -> presFA AI F (winVSA F) m m' ->
    (exists S, rw_cells psegs m' (S_A F) [CB 20 S]) -> shz0 psegs m' (S_A F) 20 -> shw psegs m' (S_A F) 20 ->
    In b (ac_fk F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= ac_fr F ->
    ac_fr F + 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b ->
    ac_s1 F = ac_sp F -> ac_sp F mod 32 = 0 -> ac_sp F + 640 <= SPE <= ac_sp F + 672 -> SPE mod 16 = 0 -> SPE <= 2^47 ->
    0 <= ac_fr F -> ac_fr F mod 32 = 0 -> ac_fr F + 2048 <= ac_sp F ->
    sprivA F SPE s sv m'.
  Proof.
    intros F SPE s sv m m' b ((T1 & T2 & T3 & T4) & (j1 & P2) & P3 & ((k1 & Q1) & (k2 & Q2) & (k3 & Q3) & (k4 & Q4) & (k5 & Q5) & Q6 & _ & _ & _ & _ & _ & _ & _ & _)
      & P5 & FK & Z1 & Z2 & SW) PR (S' & SC') SZS SWS FKB FB1 FB2 S1 A32 L1 SP16 L2 F0 F32 F1.
    destruct FK as (K1 & (j2 & K2) & (ln & K3) & (j3 & K4) & K5 & K6 & K7).
    unfold S_A, A_S_OFF in SC', SZS, SWS. rewrite S1 in SC', SZS, SWS.
    (* the real frame outside S, the fake frame outside V, and their shadows are client addresses *)
    assert (CF : forall a, ac_sp F <= a < 2^47 -> ~ (ac_sp F + 504 <= a < ac_sp F + 524) -> aclientA AI F (winVSA F) a).
    { intros a H1 H2. left. split; [exact H1|]. intros [H|H]; unfold winVA, V_A, A_V_OFF, A_V_SIZE, S_A, A_S_OFF in H; lia. }
    assert (CK : forall a, ac_fr F <= a < ac_fr F + 2048 -> ~ (ac_fr F + 480 <= a < ac_fr F + 1128) -> aclientA AI F (winVSA F) a).
    { intros a H1 H2. right. right. left. exists b. split; [exact FKB|]. split; [lia|].
      intros [H|H]; unfold winVA, V_A, A_V_OFF, A_V_SIZE, S_A, A_S_OFF in H; lia. }
    assert (CKS : forall k, 0 <= k < 256 -> ~ (60 <= k < 141) ->
                  aclientA AI F (winVSA F) (shadow_of (ac_fr F) + k)).
    { intros k H1 H2. right. right. right. right. exists (ac_fr F + 8 * k). split; [right; exists b; split; [exact FKB| lia]|].
      split; [intros [H|H]; unfold winVA, V_A, A_V_OFF, A_V_SIZE, S_A, A_S_OFF in H; lia|].
      rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    pose proof (div8_bounds (ac_fr F)). pose proof (div8_bounds (ac_sp F)).
    unfold sprivA, fkprivA, slots_cellsA, pscratchA.
    unfold A_TR_LINE, A_TR_SLOT_FR2, A_TR_SAVES, A_TR_REAL, A_SLOT_RUN1, A_SLOT_RUN2, A_SLOT_RUN3, A_SLOT_RUN4, A_SCR1, A_SCR2,
      A_SCR3, A_SCR4, A_TR_LOCALS in *. rewrite !S1 in *.
    (* the frame's shadow: the two groups inside S from S's own shadow facts, the rest by presFA *)
    pose proof (nshz_val (ac_sp F) (SPE - ac_sp F) ltac:(lia) ltac:(lia)) as NV.
    pose proof (nshz_val (ac_sp F + 504) 20 ltac:(lia) ltac:(lia)) as NVS.
    assert (SHS : shadow_of (ac_sp F + 504) = shadow_of (ac_sp F) + 63) by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
    assert (CS : forall i, 0 <= i -> 8 * i < SPE - ac_sp F -> i <> 63 -> i <> 64 ->
                 aclientA AI F (winVSA F) (shadow_of (ac_sp F) + i)).
    { intros i J0 J1 J2 J3. right. right. right. right. exists (ac_sp F + 8 * i + 7).
      split; [left; lia|]. split; [intros [X|X]; unfold winVA, V_A, A_V_OFF, A_V_SIZE, S_A, A_S_OFF in X; lia|].
      rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (Z1' : shz0 psegs m' (ac_sp F) (SPE - ac_sp F)).
    { unfold shz0, u8ro, bytes_at in Z1, SZS |- *. destruct Z1 as (B0 & B1 & B2). destruct SZS as (C0 & C1 & C2).
      rewrite repeat_length in B1, C1. split; [exact B0|]. split; [rewrite repeat_length; exact B1|].
      intros i Hi. rewrite repeat_length in Hi. rewrite (nth_error_repeatA _ _ _ Hi).
      assert (Hi' : 8 * Z.of_nat i < SPE - ac_sp F) by (Z.div_mod_to_equations; lia).
      destruct (Z.eq_dec (Z.of_nat i) 63) as [E63|N63]; [| destruct (Z.eq_dec (Z.of_nat i) 64) as [E64|N64]].
      - assert (I0 : (0 < nshz (ac_sp F + 504) 20)%nat) by (Z.div_mod_to_equations; lia).
        pose proof (C2 0%nat ltac:(rewrite repeat_length; exact I0)) as C. rewrite (nth_error_repeatA _ _ _ I0) in C.
        rewrite SHS in C. rewrite <- C. f_equal. f_equal. lia.
      - assert (I1 : (1 < nshz (ac_sp F + 504) 20)%nat) by (Z.div_mod_to_equations; lia).
        pose proof (C2 1%nat ltac:(rewrite repeat_length; exact I1)) as C. rewrite (nth_error_repeatA _ _ _ I1) in C.
        rewrite SHS in C. rewrite <- C. f_equal. f_equal. lia.
      - pose proof (B2 i ltac:(rewrite repeat_length; exact Hi)) as B. rewrite (nth_error_repeatA _ _ _ Hi) in B.
        rewrite <- B. unfold mrd.
        destruct (PR (shadow_of (ac_sp F) + Z.of_nat i) ltac:(rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia)
                    (CS (Z.of_nat i) ltac:(lia) Hi' N63 N64)) as [E _].
        rewrite E. reflexivity. }
    assert (SW' : shw psegs m' (ac_sp F) (SPE - ac_sp F)).
    { unfold shw, wr_at in SW, SWS |- *. destruct SW as (W0 & W1 & W2). destruct SWS as (V0 & V1 & V2).
      split; [exact W0|]. split; [exact W1|]. intros i Hi.
      assert (Hi' : 8 * i < SPE - ac_sp F) by (rewrite NV in Hi; Z.div_mod_to_equations; lia).
      destruct (Z.eq_dec i 63) as [E63|N63]; [| destruct (Z.eq_dec i 64) as [E64|N64]].
      - subst i. rewrite <- SHS. replace (shadow_of (ac_sp F + 504)) with (shadow_of (ac_sp F + 504) + 0) by lia.
        apply V2. rewrite NVS. Z.div_mod_to_equations. lia.
      - subst i. replace (shadow_of (ac_sp F) + 64) with (shadow_of (ac_sp F + 504) + 1) by lia.
        apply V2. rewrite NVS. Z.div_mod_to_equations. lia.
      - destruct (PR (shadow_of (ac_sp F) + i) ltac:(rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia)
                    (CS i ltac:(lia) Hi' N63 N64)) as [_ X].
        apply X, W2, Hi. }
    (* the A_SCR4 cell: S from the post, the word's 12 bytes kept *)
    pose proof (scr4_splitA m _ k4 Q4) as (_ & Q4b).
    assert (Q4b' : rw_cells psegs m' (ac_sp F + 504 + 20) [CB 12 (skipn 20 k4)])
      by (eapply rw_cells_presFA_keep; [exact Q4b| exact PR| csz; intros a Ha; apply CF; lia]).
    split.
    { split; [eapply rw_cells_presFA_keep; [exact T1| exact PR| csz; intros a Ha; apply CF; lia]|].
      split; [eapply rw_cells_presFA_keep; [exact T2| exact PR| csz; intros a Ha; apply CF; lia]|].
      split; [eapply rw_cells_presFA_keep; [exact T3| exact PR| csz; intros a Ha; apply CF; lia]|
              eapply rw_cells_presFA_keep; [exact T4| exact PR| csz; intros a Ha; apply CF; lia]]. }
    split; [exists j1; eapply rw_cells_presFA_keep; [exact P2| exact PR| csz; intros a Ha; apply CF; lia]|].
    split; [eapply rw_cells_presFA_keep; [exact P3| exact PR| csz; intros a Ha; apply CF; lia]|].
    split.
    { split; [exists k1; eapply rw_cells_presFA_keep; [exact Q1| exact PR| csz; intros a Ha; apply CF; lia]|].
      split; [exists k2; eapply rw_cells_presFA_keep; [exact Q2| exact PR| csz; intros a Ha; apply CF; lia]|].
      split; [exists k3; eapply rw_cells_presFA_keep; [exact Q3| exact PR| csz; intros a Ha; apply CF; lia]|].
      split; [exists (S' ++ skipn 20 k4); apply scr4_joinA; [exact SC'| exact Q4b']|].
      split; [exists k5; eapply rw_cells_presFA_keep; [exact Q5| exact PR| csz; intros a Ha; apply CK; lia]|].
      split; [eapply rw_cells_presFA_keep; [exact Q6| exact PR| csz];
              intros a Ha; replace a with (shadow_of (ac_fr F) + (a - shadow_of (ac_fr F))) by lia; apply CKS; lia|].
      exact (pscr_shA m' (ac_sp F) SPE ltac:(clear - F0 F1; lia) ltac:(clear - L1; lia) ltac:(clear - L2; lia) Z1' SW'). }
    split; [eapply rw_cells_presFA_keep; [exact P5| exact PR| csz; intros a Ha; apply CF; lia]|].
    split.
    { split; [eapply rw_cells_presFA_keep; [exact K1| exact PR| csz; intros a Ha; apply CK; lia]|].
      split; [exists j2; eapply rw_cells_presFA_keep; [exact K2| exact PR| csz; intros a Ha; apply CK; lia]|].
      split; [exists ln; eapply rw_cells_presFA_keep; [exact K3| exact PR| csz; intros a Ha; apply CK; lia]|].
      split; [exists j3; eapply rw_cells_presFA_keep; [exact K4| exact PR| csz; intros a Ha; apply CK; lia]|].
      split; [eapply rw_cells_presFA_keep; [exact K5| exact PR| csz; intros a Ha; apply CK; lia]|].
      split; [eapply rw_cells_presFA_keep; [exact K6| exact PR| csz]| eapply rw_cells_presFA_keep; [exact K7| exact PR| csz]];
        intros a Ha; replace a with (shadow_of (ac_fr F) + (a - shadow_of (ac_fr F))) by lia; apply CKS; lia. }
    split; [exact Z1'|].
    split.
    { destruct Z2 as (T0 & T1' & T2'). split; [exact T0|]. split; [exact T1'|]. intros a Ha.
      destruct (Z_lt_le_dec a (ac_sp F + 504)) as [LT|GE]; [| destruct (Z_lt_le_dec a (ac_sp F + 524)) as [LT'|GE']].
      - destruct (PR a ltac:(lia) (CF a ltac:(lia) ltac:(lia))) as [E X]. destruct (T2' a Ha) as [Tw (bb & Tb)].
        split; [apply X, Tw|]. exists bb. unfold mrd in *. rewrite E. exact Tb.
      - destruct SC' as [[SW0 (SB0 & SB1 & SB2)] (SW1 & SW2 & SW3)].
        cbn [cells_size csize Z.of_nat Pos.of_succ_nat Pos.succ] in SW3.
        split; [replace a with (ac_sp F + 504 + (a - (ac_sp F + 504))) by lia; apply SW3; lia|].
        assert (LB : (Z.to_nat (a - (ac_sp F + 504)) < length (cells_bytes [CB 20 S']))%nat).
        { rewrite cells_bytes_length by exact SW0. cbn [cells_size csize]. lia. }
        pose proof (SB2 _ LB) as SB. rewrite Z2Nat.id in SB by lia. replace (ac_sp F + 504 + (a - (ac_sp F + 504))) with a in SB by lia.
        destruct (nth_error (cells_bytes [CB 20 S']) (Z.to_nat (a - (ac_sp F + 504)))) as [bb|] eqn:NE.
        + exists bb. exact SB.
        + apply nth_error_None in NE. lia.
      - destruct (PR a ltac:(lia) (CF a ltac:(lia) ltac:(lia))) as [E X]. destruct (T2' a Ha) as [Tw (bb & Tb)].
        split; [apply X, Tw|]. exists bb. unfold mrd in *. rewrite E. exact Tb. }
    exact SW'.
  Qed.
End SprivTmp.

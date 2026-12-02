(*                          (                    ,             ; api r2          ASan pin         , lps         ): r2 port
   D17b/DUA/Tr2/Sp/A_okitA.v of         D17b/DUA/Sp/A_okitA.v =           's relabel base (e4         , e9 identical). 11-15
   names and statements kept. r2 edits: (1) the 11-15 ASpFrags import becomes D17b.DUA.Tr2.Seg.A_SegBase (as       ASpKitF /
   ASpClose); (2) ADDED for the r2 obj arm, which spills b0 to 424(s1) and want_h to 248(s1), two scratch words of
   target_run's frame (ArmStmtA.ascrA; the 11-15 arm kept them in registers): win_fs1 / win_fs1_vs / outside_fs1,
   setX424 / setX248, sframe_hiK (sframe_closeK's upper half), sframe_closeK1, closeFSX1, closeFS424, closeFS248.
   The 11-15 header follows. *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER TEXT, WRITTEN NEW under the
   twin's name (the round's twin,       's kit for the patched frame, is kept beside it as A_okitA.v.source and is NOT
   USED: it splits a write of the patched real frame, which lay ABOVE ac_sp F, through a hybrid memory). What VOP's
   obj and      sub-ops need of the ORIGINAL's frame beyond the spine kit:
   - S, dsl_serialize's (hash, n, truncated) at s1 + 568, is the contract's out slot word hv, the word sn and FOUR
     bytes of the word st (ArmStmtA.aframe_cells: `C8 hv :: C8 sn :: C8 st :: ..`). [sframe_openK] reads S's three
     cells [C8; C8; C4] out of the frame; [sframe_closeK] puts three new cells back (some new third word): the
     fragment predicate ASpFrags.sprivXA quantifies these three words, so the frame record T does not change;
   - under way (A) the real frame lies BELOW ac_sp F, inside the stack window the invariant already speaks of, so a
     window with a piece in S is one of ASpKit's [win_vs] windows: [closeFS] is ASpClose.frag_closeA for a window of
     pieces of V, of a callee's frame below the frame base, and of S (the MemInvA and presFA halves are frag_closeA's
     lines; the private half goes through sframe_closeK);
   - [sprivXA_serK]: the fragment predicate across dsl_serialize (its post's presFA over winVSA and ser_frameA). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv.
(*               r2 (             ): the 11-15 ASpFrags is not an r2 module; sprivXA / spctx_okA are in Tr2/Seg/A_SegBase
   (as in       ASpKitF,          ,           's (4)) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpKitS ASpKitF ASpClose.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpKitW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

(** the low four bytes of a word cell *)
Lemma le8_first4K : forall w : word, firstn 4 (le8 w) = le4 w.
Proof. intros w. reflexivity. Qed.

(** a window of pieces of V, of a callee's frame below the frame base, and of S *)
Definition win_fs (F : actxA) (LOW : Z) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE) \/ (LOW <= fst iv /\ snd iv <= ac_s1 F)
                            \/ (S_A F <= fst iv /\ snd iv <= S_A F + 20)) W.

Lemma win_fs_vs : forall F LOW W, win_fs F LOW W -> LOW <= ac_s1 F -> ac_sp F = ac_s1 F + 704 -> win_vs F LOW W.
Proof.
  intros F LOW W HW LS ESP. eapply Forall_impl; [| exact HW].
  intros [l h] [X|[X|X]]; cbn in *; [left; exact X| right; lia| right; unfold S_A, A_S_OFF in *; lia].
Qed.

Lemma outside_fs : forall F LOW W x, win_fs F LOW W ->
  ~ (V_A F <= x < V_A F + A_V_SIZE) -> ~ (LOW <= x < ac_s1 F) -> ~ (S_A F <= x < S_A F + 20) -> outside W x.
Proof.
  intros F LOW W x HW H1 H2 H3. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

(** r2 (             ): the r2 obj arm spills b0 to 424(s1) and want_h to 248(s1), two of the scratch words of target_run's
    frame (ArmStmtA.ascrA ax_424 / ax_248; 11-15 kept them in registers). [win_fs1]: a [win_fs] window that may also hold
    the frame word at s1 + o *)
Definition win_fs1 (F : actxA) (LOW o : Z) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE) \/ (LOW <= fst iv /\ snd iv <= ac_s1 F)
                            \/ (S_A F <= fst iv /\ snd iv <= S_A F + 20)
                            \/ (ac_s1 F + o <= fst iv /\ snd iv <= ac_s1 F + o + 8)) W.

Lemma win_fs1_vs : forall F LOW o W, win_fs1 F LOW o W -> LOW <= ac_s1 F -> 0 <= o -> o + 8 <= 568 ->
  ac_sp F = ac_s1 F + 704 -> win_vs F LOW W.
Proof.
  intros F LOW o W HW LS O0 O8 ESP. eapply Forall_impl; [| exact HW].
  intros [l h] [X|[X|[X|X]]]; cbn in *; [left; exact X| right; lia| right; unfold S_A, A_S_OFF in *; lia| right; lia].
Qed.

(** the scratch record with its 424 / 248 word replaced (ArmStmtA.aflo_cells: low words 53 / 31) *)
Definition setX424 (X : ascrA) (z : Z) : ascrA :=
  ASCRA (ax_112 X) (ax_120 X) (ax_128 X) (ax_136 X) (ax_144 X) (ax_152 X) (ax_160 X) (ax_168 X) (ax_176 X) (ax_248 X) z.
Definition setX248 (X : ascrA) (z : Z) : ascrA :=
  ASCRA (ax_112 X) (ax_120 X) (ax_128 X) (ax_136 X) (ax_144 X) (ax_152 X) (ax_160 X) (ax_168 X) (ax_176 X) z (ax_424 X).

Lemma outside_fs1 : forall F LOW o W x, win_fs1 F LOW o W ->
  ~ (V_A F <= x < V_A F + A_V_SIZE) -> ~ (LOW <= x < ac_s1 F) -> ~ (S_A F <= x < S_A F + 20) ->
  ~ (ac_s1 F + o <= x < ac_s1 F + o + 8) -> outside W x.
Proof.
  intros F LOW o W x HW H1 H2 H3 H4. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

Section KitO0.
  Context {rc : runConstT}.

  (** a word cell as its low four bytes' cell and its high four bytes *)
  Lemma c8_open4K : forall m A (w : word), rw_cells psegs m A [C8 w] -> rw_cells psegs m A [C4 w; CB 4 (skipn 4 (le8 w))].
  Proof.
    intros m A w H.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.InitMem.rw_cells_recast; [exact H| | |].
    - cbn [cells_wf cell_wf]. split; [exact I|]. split; [| exact I]. rewrite length_skipn, length_le8. reflexivity.
    - cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite <- le8_first4K. apply firstn_skipn.
    - reflexivity.
  Qed.
  Lemma c8_close4K : forall m A (x : word) (hi : list byte),
    rw_cells psegs m A [C4 x; CB 4 hi] -> rw_cells psegs m A [C8 (le_bytes_to_word (le4 x ++ hi))].
  Proof.
    intros m A x hi H. pose proof H as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (_ & HL & _).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.InitMem.rw_cells_recast; [exact H| | |].
    - cbn [cells_wf cell_wf]. split; exact I.
    - cbn [cells_bytes cbytes]. rewrite !app_nil_r.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.le8_of_bytes. rewrite length_app, length_le4, HL. reflexivity.
    - reflexivity.
  Qed.

  (** S's three cells, out of the contract's frame *)
  Lemma sframe_openK : forall F T X hv sn sw h2 fsv m, aframeA F T X hv sn sw h2 fsv m ->
    rw_cells psegs m (S_A F) [C8 hv; C8 sn; C4 sw].
  Proof.
    intros F T X hv sn sw h2 fsv m AF.
    pose proof (aframe_hiA _ _ _ _ _ _ _ _ _ AF) as HI. unfold afhi_cells in HI.
    change (C8 hv :: C8 sn :: C8 sw :: C8 h2 :: fsv) with ([C8 hv; C8 sn] ++ ([C8 sw] ++ (C8 h2 :: fsv))) in HI.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app in HI. destruct HI as [H01 HI2].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app in HI2. destruct HI2 as [HSW _].
    apply c8_open4K in HSW.
    change [C4 sw; CB 4 (skipn 4 (le8 sw))] with ([C4 sw] ++ [CB 4 (skipn 4 (le8 sw))]) in HSW.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app in HSW. destruct HSW as [H4 _].
    change [C8 hv; C8 sn; C4 sw] with ([C8 hv; C8 sn] ++ [C4 sw]).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app. unfold S_A, A_S_OFF. split; [exact H01| exact H4].
  Qed.

  (** the contract's frame at a new memory that keeps it outside S, with S's three new cells *)
  Lemma sframe_closeK : forall F T X hv sn sw h2 fsv m m' (h' n' t' : word),
    cells_size fsv = 104%nat -> aframeA F T X hv sn sw h2 fsv m ->
    (forall a, ac_s1 F <= a < ac_s1 F + 704 -> ~ (S_A F <= a < S_A F + 20) -> eqon m m' a) ->
    rw_cells psegs m' (S_A F) [C8 h'; C8 n'; C4 t'] ->
    exists sw' : word, aframeA F T X h' n' sw' h2 fsv m'.
  Proof.
    intros F T X hv sn sw h2 fsv m m' h' n' t' FSZ AF K SC.
    (* the 71 low words *)
    assert (LO' : rw_cells psegs m' (ac_s1 F) (aflo_cells (ac_fr F) T X)).
    { eapply rw_cells_eqon; [exact (aframe_loA _ _ _ _ _ _ _ _ _ AF)|]. intros a Ha. rewrite aflo_cells_size in Ha.
      change (Z.of_nat 568) with 568 in Ha. apply K; [lia| unfold S_A, A_S_OFF; lia]. }
    (* the third word's high half and what follows, kept *)
    pose proof (aframe_hiA _ _ _ _ _ _ _ _ _ AF) as HI. unfold afhi_cells in HI.
    change (C8 hv :: C8 sn :: C8 sw :: C8 h2 :: fsv) with ([C8 hv; C8 sn] ++ ([C8 sw] ++ (C8 h2 :: fsv))) in HI.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app in HI. destruct HI as [_ HI2].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app in HI2. destruct HI2 as [HSW HT].
    cbn [cells_size csize Nat.add] in HSW, HT.
    apply c8_open4K in HSW.
    change [C4 sw; CB 4 (skipn 4 (le8 sw))] with ([C4 sw] ++ [CB 4 (skipn 4 (le8 sw))]) in HSW.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app in HSW. destruct HSW as [_ HHI].
    cbn [cells_size csize Nat.add] in HHI.
    set (hi4 := skipn 4 (le8 sw)) in *.
    assert (WFT : cells_wf (C8 h2 :: fsv)) by (destruct HT as [[W _] _]; exact W).
    assert (HHI' : rw_cells psegs m' (S_A F + 20) [CB 4 hi4]).
    { replace (S_A F + 20) with (ac_s1 F + 568 + Z.of_nat 16 + Z.of_nat 4) by (unfold S_A, A_S_OFF; lia).
      eapply rw_cells_eqon; [exact HHI|]. intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      apply K; unfold S_A, A_S_OFF; lia. }
    assert (HT' : rw_cells psegs m' (S_A F + 24) (C8 h2 :: fsv)).
    { replace (S_A F + 24) with (ac_s1 F + 568 + Z.of_nat 16 + Z.of_nat 8) by (unfold S_A, A_S_OFF; lia).
      eapply rw_cells_eqon; [exact HT|]. intros a Ha. cbn [cells_size csize] in Ha. rewrite FSZ in Ha.
      apply K; unfold S_A, A_S_OFF; lia. }
    (* the cells from S on, joined and re-cut *)
    assert (J : rw_cells psegs m' (S_A F) ([C8 h'; C8 n'; C4 t'] ++ ([CB 4 hi4] ++ (C8 h2 :: fsv)))).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app. split; [exact SC|].
      cbn [cells_size csize Nat.add].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app. split.
      - replace (S_A F + Z.of_nat 20) with (S_A F + 20) by lia. exact HHI'.
      - cbn [cells_size csize Nat.add]. replace (S_A F + Z.of_nat 20 + Z.of_nat 4) with (S_A F + 24) by lia. exact HT'. }
    cbn [app] in J.
    assert (HL4 : length hi4 = 4%nat) by (unfold hi4; rewrite length_skipn, length_le8; reflexivity).
    exists (le_bytes_to_word (le4 t' ++ hi4)).
    apply aframe_ofA; [exact LO'|]. unfold afhi_cells. fold (S_A F). unfold S_A, A_S_OFF in J |- *.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.InitMem.rw_cells_recast; [exact J| | |].
    - cbn [cells_wf cell_wf] in WFT |- *. destruct WFT as (_ & WF). repeat (split; [exact I|]). exact WF.
    - cbn [cells_bytes cbytes].
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.le8_of_bytes (le4 t' ++ hi4))
        by (rewrite length_app, length_le4, HL4; reflexivity).
      rewrite <- app_assoc. reflexivity.
    - cbn [cells_size csize]. lia.
  Qed.

  (** r2 (             ): sframe_closeK's upper half alone: the frame from the out slot on, at a new memory that keeps
      [s1 + 568, s1 + 704) outside S, with S's three new cells (the proof is sframe_closeK's, cut at aframe_ofA) *)
  Lemma sframe_hiK : forall F T X hv sn sw h2 fsv m m' (h' n' t' : word),
    cells_size fsv = 104%nat -> aframeA F T X hv sn sw h2 fsv m ->
    (forall a, ac_s1 F + 568 <= a < ac_s1 F + 704 -> ~ (S_A F <= a < S_A F + 20) -> eqon m m' a) ->
    rw_cells psegs m' (S_A F) [C8 h'; C8 n'; C4 t'] ->
    exists sw' : word, rw_cells psegs m' (ac_s1 F + 568) (C8 h' :: afhi_cells n' sw' h2 fsv).
  Proof.
    intros F T X hv sn sw h2 fsv m m' h' n' t' FSZ AF K SC.
    pose proof (aframe_hiA _ _ _ _ _ _ _ _ _ AF) as HI. unfold afhi_cells in HI.
    change (C8 hv :: C8 sn :: C8 sw :: C8 h2 :: fsv) with ([C8 hv; C8 sn] ++ ([C8 sw] ++ (C8 h2 :: fsv))) in HI.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app in HI. destruct HI as [_ HI2].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app in HI2. destruct HI2 as [HSW HT].
    cbn [cells_size csize Nat.add] in HSW, HT.
    apply c8_open4K in HSW.
    change [C4 sw; CB 4 (skipn 4 (le8 sw))] with ([C4 sw] ++ [CB 4 (skipn 4 (le8 sw))]) in HSW.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app in HSW. destruct HSW as [_ HHI].
    cbn [cells_size csize Nat.add] in HHI.
    set (hi4 := skipn 4 (le8 sw)) in *.
    assert (WFT : cells_wf (C8 h2 :: fsv)) by (destruct HT as [[W _] _]; exact W).
    assert (HHI' : rw_cells psegs m' (S_A F + 20) [CB 4 hi4]).
    { replace (S_A F + 20) with (ac_s1 F + 568 + Z.of_nat 16 + Z.of_nat 4) by (unfold S_A, A_S_OFF; lia).
      eapply rw_cells_eqon; [exact HHI|]. intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      apply K; unfold S_A, A_S_OFF; lia. }
    assert (HT' : rw_cells psegs m' (S_A F + 24) (C8 h2 :: fsv)).
    { replace (S_A F + 24) with (ac_s1 F + 568 + Z.of_nat 16 + Z.of_nat 8) by (unfold S_A, A_S_OFF; lia).
      eapply rw_cells_eqon; [exact HT|]. intros a Ha. cbn [cells_size csize] in Ha. rewrite FSZ in Ha.
      apply K; unfold S_A, A_S_OFF; lia. }
    assert (J : rw_cells psegs m' (S_A F) ([C8 h'; C8 n'; C4 t'] ++ ([CB 4 hi4] ++ (C8 h2 :: fsv)))).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app. split; [exact SC|].
      cbn [cells_size csize Nat.add].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app. split.
      - replace (S_A F + Z.of_nat 20) with (S_A F + 20) by lia. exact HHI'.
      - cbn [cells_size csize Nat.add]. replace (S_A F + Z.of_nat 20 + Z.of_nat 4) with (S_A F + 24) by lia. exact HT'. }
    cbn [app] in J.
    assert (HL4 : length hi4 = 4%nat) by (unfold hi4; rewrite length_skipn, length_le8; reflexivity).
    exists (le_bytes_to_word (le4 t' ++ hi4)).
    unfold afhi_cells. unfold S_A, A_S_OFF in J.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.InitMem.rw_cells_recast; [exact J| | |].
    - cbn [cells_wf cell_wf] in WFT |- *. destruct WFT as (_ & WF). repeat (split; [exact I|]). exact WF.
    - cbn [cells_bytes cbytes].
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.le8_of_bytes (le4 t' ++ hi4))
        by (rewrite length_app, length_le4, HL4; reflexivity).
      rewrite <- app_assoc. reflexivity.
    - cbn [cells_size csize]. lia.
  Qed.

  (** r2 (             ): the contract's frame at a new memory that keeps it outside S and outside the low word of index
      k, with S's three new cells and that word's new value z: the scratch record becomes X'. The four list facts are
      reflexivity at a concrete k (closeFS424 / closeFS248 below) *)
  Lemma sframe_closeK1 : forall F T X X' hv sn sw h2 fsv m m' (h' n' t' : word) (k : nat) (zo z : Z),
    cells_size (firstn k (aflo_cells (ac_fr F) T X)) = (8 * k)%nat ->
    skipn k (aflo_cells (ac_fr F) T X) = [C8 (Z_to_bv 64 zo)] ++ skipn (S k) (aflo_cells (ac_fr F) T X) ->
    cells_size (skipn (S k) (aflo_cells (ac_fr F) T X)) = (560 - 8 * k)%nat -> (k <= 70)%nat ->
    aflo_cells (ac_fr F) T X' = firstn k (aflo_cells (ac_fr F) T X) ++ [C8 (Z_to_bv 64 z)] ++ skipn (S k) (aflo_cells (ac_fr F) T X) ->
    cells_size fsv = 104%nat -> aframeA F T X hv sn sw h2 fsv m ->
    (forall a, ac_s1 F <= a < ac_s1 F + 704 -> ~ (S_A F <= a < S_A F + 20) ->
       ~ (ac_s1 F + Z.of_nat (8 * k) <= a < ac_s1 F + Z.of_nat (8 * k) + 8) -> eqon m m' a) ->
    rw_cells psegs m' (S_A F) [C8 h'; C8 n'; C4 t'] ->
    rw_cells psegs m' (ac_s1 F + Z.of_nat (8 * k)) [C8 (Z_to_bv 64 z)] ->
    exists sw' : word, aframeA F T X' h' n' sw' h2 fsv m'.
  Proof.
    intros F T X X' hv sn sw h2 fsv m m' h' n' t' k zo z SZ1 SK SZ3 K70 EQX FSZ AF K SC SW.
    destruct (sframe_hiK F T X hv sn sw h2 fsv m m' h' n' t' FSZ AF) as (sw' & HI'); [| exact SC|].
    { intros a Ha NS. apply K; [lia| exact NS| lia]. }
    exists sw'. apply aframe_ofA; [| exact HI']. rewrite EQX.
    pose proof (aframe_loA _ _ _ _ _ _ _ _ _ AF) as LO.
    rewrite <- (firstn_skipn k (aflo_cells (ac_fr F) T X)) in LO. rewrite SK in LO.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app in LO. destruct LO as [L1 LO]. rewrite SZ1 in LO.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app in LO. destruct LO as [_ L3].
    cbn [cells_size csize Nat.add] in L3.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app. split.
    - eapply rw_cells_eqon; [exact L1|]. intros a Ha. rewrite SZ1 in Ha. apply K; unfold S_A, A_S_OFF; lia.
    - rewrite SZ1. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app. split; [exact SW|].
      cbn [cells_size csize Nat.add].
      eapply rw_cells_eqon; [exact L3|]. intros a Ha. rewrite SZ3 in Ha. apply K; unfold S_A, A_S_OFF; lia.
  Qed.
End KitO0.

Section KitO.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  (** ASpClose.frag_closeA for a window that also has pieces in S: the caller gives S's three cells at the new
      memory. The stack below ac_sp F at the new memory is kept by wmono (ASpKitW.stk_wmono_hi). The invariant comes
      back AT THE RECORD c' (MemInvAc): the obj arm calls dsl_serialize with a word of that record *)
  Lemma closeFS : forall F K SPE RNG (d d' : DS) st m m' T sv (c c' : vmc) LA LBL errv W LOW (h' n' t' : word),
    spctx_okA F K SPE -> MemInvAo librep hp AI glob_shzA F RNG d st m c LA LBL errv -> sprivXA F SPE T sv m ->
    munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    win_fs F LOW W -> ac_lo F + 4096 <= LOW -> LOW <= ac_s1 F ->
    rw_cells psegs m' (S_A F) [C8 h'; C8 n'; C4 t'] ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvAc librep hp AI glob_shzA F RNG d' st m' c' /\ sprivXA F SPE T sv m' /\ presFA AI F (winFA F SPE) m m'.
  Proof.
    intros F K SPE RNG d d' st m m' T sv c c' LA LBL errv W LOW h' n' t' SP MO SPR MU WM MI' HWF HL1 HL2 SC' V' REL' WF'
           EAR EHV EA EH ET EB EP EC ES EN.
    pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF3b & _).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                      & SZ0 & SW & SHZV & GLOB & VHU & PENA).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'.
    assert (VF : 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF in *; lia).
    assert (HW : win_vs F LOW W) by (apply (win_fs_vs F LOW W HWF HL2 ESP')).
    assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKitW.stk_wmono_hi; [exact STK| exact WM|]. lia. }
    pose proof (warmA_of_vs _ _ _ HW HL1) as WA.
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (HA : win_amem W) by (eapply win_vs_amem; [exact HW| exact RV| unfold HIGHMEM_LO; lia| lia]).
    assert (DJ : forall A k, A + k <= ac_lo F -> (A + k <= V_A F \/ V_A F + A_V_SIZE <= A) -> disjoint_from W A k).
    { intros A k H1 H2. eapply disjoint_from_vs; [exact HW| exact H2| lia]. }
    assert (DJI : forall A k, A + k <= V_A F -> A + k <= ac_lo F -> disjoint_from W A k) by (intros A k H1 H2; apply DJ; lia).
    (* a byte outside V, the callee's frame and S is kept *)
    assert (KEEP : forall a, 0 <= a < 2^64 -> ~ (V_A F <= a < V_A F + A_V_SIZE) -> ~ (LOW <= a < ac_s1 F) ->
                     ~ (S_A F <= a < S_A F + 20) -> eqon m m' a).
    { intros a Ha H1 H2 H3. apply (eqon_munchA W); [exact MU| exact WM| exact Ha|]. exact (outside_fs F LOW W a HWF H1 H2 H3). }
    split; [| split].
    - refine (minvc_close_armA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG d d' st st m m'
                W [] c c' LA LBL errv MO (actx_okA_site F AOK) MU WM WA SI MI' ST' _ eq_refl _ _ V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN).
      + eapply stdout_file_munchA; [exact SO| exact MU| apply DJI| apply DJI]; unfold V_A, A_V_OFF in *; lia.
      + unfold stk_shz0 in *. eapply shz0_munch_band; [exact SZ0| exact MU| exact HA| | |]; unfold ARM_STACK_A in *; lia.
      + eapply scratch_okA_munchD; [exact SCR| exact ET| exact MU| apply DJI; unfold V_A, A_V_OFF in *; lia..|].
        intros b Hb. assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
        pose proof (V_apart_blk AI F RNG st LA LBL m HP (actx_okA_site F AOK) b HbL) as VB.
        pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F LA LBL m b HP HbL) as (_ & _ & BR).
        apply DJ; lia.
    - destruct (sprivXA_open _ _ _ _ _ SPR) as (X & hv & sn & sw & h2 & fsv & FSZ & AF & SR & AK).
      destruct (sframe_closeK F T X hv sn sw h2 fsv m m' h' n' t' FSZ AF) as (sw' & AF'); [| exact SC'|].
      { intros a Ha NS. apply KEEP; [lia| unfold V_A, A_V_OFF, A_V_SIZE; lia| lia| exact NS]. }
      eapply (sprivXA_close F SPE T X h' n' sw' h2 fsv sv m' FSZ AF').
      (*     (2) (             , r2): each lia below is scoped by clear - to the frame's bounds (4-5.7 s u over the whole
         context at load 200); the assertions proved are the 11-15 ones *)
      + unfold amem_rng in RV.
        pose proof (div8_bounds (ac_fr F)) as D1. pose proof (div8_bounds LOW) as D2. pose proof (div8_bounds (ac_s1 F)) as D3.
        pose proof (div8_bounds (ac_sp F)) as D4. pose proof (div8_bounds SPE) as D5.
        eapply sprestA_eqonA; [exact SR| | | |].
        * intros a Ha. apply KEEP; clear - Ha ESP' VF ALS ALO AL AH SAB AAB AB47 HL1 HL2 RV D1 D2 D3 D4 D5;
            unfold V_A, A_V_OFF, A_V_SIZE, S_A, A_S_OFF, TR_STACK_A, A_TR_FRAME, ARM_STACK_A in *; lia.
        * intros a Ha. apply KEEP; clear - Ha ESP' VF ALS ALO AL AH SAB AAB AB47 HL1 HL2 RV D1 D2 D3 D4 D5;
            unfold V_A, A_V_OFF, A_V_SIZE, S_A, A_S_OFF, TR_STACK_A, A_TR_FRAME, ARM_STACK_A, HIGHMEM_LO in *; lia.
        * intros a Ha. rewrite shadow_of_div in Ha.
          apply KEEP; clear - Ha ESP' VF ALS ALO AL AH SAB AAB AB47 HL1 HL2 RV D1 D2 D3 D4 D5;
            unfold V_A, A_V_OFF, A_V_SIZE, S_A, A_S_OFF, TR_STACK_A, A_TR_FRAME, ARM_STACK_A, SHB, HIGHMEM_LO in *; lia.
        * intros a Ha. unfold nshz in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
          rewrite shadow_of_div in Ha.
          apply KEEP; clear - Ha ESP' VF ALS ALO AL AH SAB AAB AB47 HL1 HL2 RV D1 D2 D3 D4 D5;
            unfold V_A, A_V_OFF, A_V_SIZE, S_A, A_S_OFF, TR_STACK_A, A_TR_FRAME, ARM_STACK_A, SHB, HIGHMEM_LO in *;
            Z.div_mod_to_equations; lia.
      + destruct AK as ((bs & HB) & HS). unfold amem_rng in RV.
        pose proof (div8_bounds (ac_fr F)) as D1. pose proof (div8_bounds LOW) as D2. pose proof (div8_bounds (ac_s1 F)) as D3.
        assert (KA : forall a, (ac_fr F + 32 <= a < ac_fr F + 480)
                               \/ (shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60) -> eqon m m' a).
        { intros a Ha. rewrite shadow_of_div in Ha.
          apply KEEP; clear - Ha ESP' VF ALS ALO AL AH SAB AAB AB47 HL1 HL2 RV D1 D2 D3;
            unfold V_A, A_V_OFF, A_V_SIZE, S_A, A_S_OFF, TR_STACK_A, A_TR_FRAME, ARM_STACK_A, SHB, HIGHMEM_LO in *; lia. }
        split.
        * exists bs. eapply rw_cells_eqon; [exact HB|]. intros a Ha. cbn [cells_size csize] in Ha.
          unfold A_FK_LOC, A_FK_LOCSZ in Ha. rewrite Nat.add_0_r in Ha. change (Z.of_nat 448) with 448 in Ha. apply KA. left. lia.
        * eapply rw_cells_eqon; [exact HS|]. intros a Ha. rewrite fkloc_shcells_size in Ha. change (Z.of_nat 56) with 56 in Ha.
          apply KA. right. lia.
    - eapply presFA_weaken; [exact (presF_armA AI F RNG st LA LBL m m' _ _ HP (actx_okA_site F AOK) MU WM WA SI)|].
      intros a Ha. unfold winFA. right. unfold winVA, V_A, A_V_OFF, A_V_SIZE in Ha.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048. lia.
  Qed.

  (** r2 (             ): closeFS for a window that may also write ONE scratch word of the contract's frame, the low word
      of index k (s1 + 8 k); the caller gives its new value z at the new memory, and sprivXA comes back with the scratch
      record [upd X z] (T unchanged; X is sprivXA's own witness). The five list facts are reflexivity at a concrete k
      (closeFS424, closeFS248). The MemInvA and presFA halves are closeFS's, line for line *)
  Lemma closeFSX1 : forall (k : nat) (get : ascrA -> Z) (upd : ascrA -> Z -> ascrA),
    (forall FB T X, cells_size (firstn k (aflo_cells FB T X)) = (8 * k)%nat) ->
    (forall FB T X, skipn k (aflo_cells FB T X) = [C8 (Z_to_bv 64 (get X))] ++ skipn (S k) (aflo_cells FB T X)) ->
    (forall FB T X, cells_size (skipn (S k) (aflo_cells FB T X)) = (560 - 8 * k)%nat) -> (k <= 70)%nat ->
    (forall FB T X z, aflo_cells FB T (upd X z)
                      = firstn k (aflo_cells FB T X) ++ [C8 (Z_to_bv 64 z)] ++ skipn (S k) (aflo_cells FB T X)) ->
    forall F K SPE RNG (d d' : DS) st m m' T sv (c c' : vmc) LA LBL errv W LOW (h' n' t' : word) (z : Z),
    spctx_okA F K SPE -> MemInvAo librep hp AI glob_shzA F RNG d st m c LA LBL errv -> sprivXA F SPE T sv m ->
    munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    win_fs1 F LOW (Z.of_nat (8 * k)) W -> ac_lo F + 4096 <= LOW -> LOW <= ac_s1 F ->
    rw_cells psegs m' (S_A F) [C8 h'; C8 n'; C4 t'] ->
    rw_cells psegs m' (ac_s1 F + Z.of_nat (8 * k)) [C8 (Z_to_bv 64 z)] ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvAc librep hp AI glob_shzA F RNG d' st m' c' /\ sprivXA F SPE T sv m' /\ presFA AI F (winFA F SPE) m m'.
  Proof.
    intros k get upd SZ1 SK SZ3 K70 EQX F K SPE RNG d d' st m m' T sv c c' LA LBL errv W LOW h' n' t' z SP MO SPR MU WM MI'
           HWF HL1 HL2 SC' SW' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN.
    pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF3b & _).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                      & SZ0 & SW & SHZV & GLOB & VHU & PENA).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'.
    assert (VF : 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF in *; lia).
    assert (HW : win_vs F LOW W) by (apply (win_fs1_vs F LOW (Z.of_nat (8 * k)) W HWF HL2); lia).
    assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKitW.stk_wmono_hi; [exact STK| exact WM|]. lia. }
    pose proof (warmA_of_vs _ _ _ HW HL1) as WA.
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (HA : win_amem W) by (eapply win_vs_amem; [exact HW| exact RV| unfold HIGHMEM_LO; lia| lia]).
    assert (DJ : forall A k, A + k <= ac_lo F -> (A + k <= V_A F \/ V_A F + A_V_SIZE <= A) -> disjoint_from W A k).
    { intros A k0 H1 H2. eapply disjoint_from_vs; [exact HW| exact H2| lia]. }
    assert (DJI : forall A k, A + k <= V_A F -> A + k <= ac_lo F -> disjoint_from W A k) by (intros A k0 H1 H2; apply DJ; lia).
    (* a byte outside V, the callee's frame, S and the scratch word is kept *)
    assert (KEEP : forall a, 0 <= a < 2^64 -> ~ (V_A F <= a < V_A F + A_V_SIZE) -> ~ (LOW <= a < ac_s1 F) ->
                     ~ (S_A F <= a < S_A F + 20) -> ~ (ac_s1 F + Z.of_nat (8 * k) <= a < ac_s1 F + Z.of_nat (8 * k) + 8) ->
                     eqon m m' a).
    { intros a Ha H1 H2 H3 H4. apply (eqon_munchA W); [exact MU| exact WM| exact Ha|].
      exact (outside_fs1 F LOW (Z.of_nat (8 * k)) W a HWF H1 H2 H3 H4). }
    split; [| split].
    - refine (minvc_close_armA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG d d' st st m m'
                W [] c c' LA LBL errv MO (actx_okA_site F AOK) MU WM WA SI MI' ST' _ eq_refl _ _ V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN).
      + eapply stdout_file_munchA; [exact SO| exact MU| apply DJI| apply DJI]; unfold V_A, A_V_OFF in *; lia.
      + unfold stk_shz0 in *. eapply shz0_munch_band; [exact SZ0| exact MU| exact HA| | |]; unfold ARM_STACK_A in *; lia.
      + eapply scratch_okA_munchD; [exact SCR| exact ET| exact MU| apply DJI; unfold V_A, A_V_OFF in *; lia..|].
        intros b Hb. assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
        pose proof (V_apart_blk AI F RNG st LA LBL m HP (actx_okA_site F AOK) b HbL) as VB.
        pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F LA LBL m b HP HbL) as (_ & _ & BR).
        apply DJ; lia.
    - destruct (sprivXA_open _ _ _ _ _ SPR) as (X & hv & sn & sw & h2 & fsv & FSZ & AF & SR & AK).
      destruct (sframe_closeK1 F T X (upd X z) hv sn sw h2 fsv m m' h' n' t' k (get X) z (SZ1 _ _ _) (SK _ _ _) (SZ3 _ _ _) K70
                  (EQX _ _ _ _) FSZ AF) as (sw' & AF'); [| exact SC'| exact SW'|].
      { intros a Ha NS NW. apply KEEP; [lia| unfold V_A, A_V_OFF, A_V_SIZE; lia| lia| exact NS| exact NW]. }
      eapply (sprivXA_close F SPE T (upd X z) h' n' sw' h2 fsv sv m' FSZ AF').
      + unfold amem_rng in RV.
        pose proof (div8_bounds (ac_fr F)) as D1. pose proof (div8_bounds LOW) as D2. pose proof (div8_bounds (ac_s1 F)) as D3.
        pose proof (div8_bounds (ac_sp F)) as D4. pose proof (div8_bounds SPE) as D5.
        eapply sprestA_eqonA; [exact SR| | | |].
        * intros a Ha. apply KEEP; clear - Ha ESP' VF ALS ALO AL AH SAB AAB AB47 HL1 HL2 RV D1 D2 D3 D4 D5 K70;
            unfold V_A, A_V_OFF, A_V_SIZE, S_A, A_S_OFF, TR_STACK_A, A_TR_FRAME, ARM_STACK_A in *; lia.
        * intros a Ha. apply KEEP; clear - Ha ESP' VF ALS ALO AL AH SAB AAB AB47 HL1 HL2 RV D1 D2 D3 D4 D5 K70;
            unfold V_A, A_V_OFF, A_V_SIZE, S_A, A_S_OFF, TR_STACK_A, A_TR_FRAME, ARM_STACK_A, HIGHMEM_LO in *; lia.
        * intros a Ha. rewrite shadow_of_div in Ha.
          apply KEEP; clear - Ha ESP' VF ALS ALO AL AH SAB AAB AB47 HL1 HL2 RV D1 D2 D3 D4 D5 K70;
            unfold V_A, A_V_OFF, A_V_SIZE, S_A, A_S_OFF, TR_STACK_A, A_TR_FRAME, ARM_STACK_A, SHB, HIGHMEM_LO in *; lia.
        * intros a Ha. unfold nshz in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
          rewrite shadow_of_div in Ha.
          apply KEEP; clear - Ha ESP' VF ALS ALO AL AH SAB AAB AB47 HL1 HL2 RV D1 D2 D3 D4 D5 K70;
            unfold V_A, A_V_OFF, A_V_SIZE, S_A, A_S_OFF, TR_STACK_A, A_TR_FRAME, ARM_STACK_A, SHB, HIGHMEM_LO in *;
            Z.div_mod_to_equations; lia.
      + destruct AK as ((bs & HB) & HS). unfold amem_rng in RV.
        pose proof (div8_bounds (ac_fr F)) as D1. pose proof (div8_bounds LOW) as D2. pose proof (div8_bounds (ac_s1 F)) as D3.
        assert (KA : forall a, (ac_fr F + 32 <= a < ac_fr F + 480)
                               \/ (shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60) -> eqon m m' a).
        { intros a Ha. rewrite shadow_of_div in Ha.
          apply KEEP; clear - Ha ESP' VF ALS ALO AL AH SAB AAB AB47 HL1 HL2 RV D1 D2 D3 K70;
            unfold V_A, A_V_OFF, A_V_SIZE, S_A, A_S_OFF, TR_STACK_A, A_TR_FRAME, ARM_STACK_A, SHB, HIGHMEM_LO in *; lia. }
        split.
        * exists bs. eapply rw_cells_eqon; [exact HB|]. intros a Ha. cbn [cells_size csize] in Ha.
          unfold A_FK_LOC, A_FK_LOCSZ in Ha. rewrite Nat.add_0_r in Ha. change (Z.of_nat 448) with 448 in Ha. apply KA. left. lia.
        * eapply rw_cells_eqon; [exact HS|]. intros a Ha. rewrite fkloc_shcells_size in Ha. change (Z.of_nat 56) with 56 in Ha.
          apply KA. right. lia.
    - eapply presFA_weaken; [exact (presF_armA AI F RNG st LA LBL m m' _ _ HP (actx_okA_site F AOK) MU WM WA SI)|].
      intros a Ha. unfold winFA. right. unfold winVA, V_A, A_V_OFF, A_V_SIZE in Ha.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048. lia.
  Qed.

  (** r2: the obj arm's two instances: b0 at 424(s1) (after its reads), want_h at 248(s1) (before dsl_serialize) *)
  Lemma closeFS424 : forall F K SPE RNG (d d' : DS) st m m' T sv (c c' : vmc) LA LBL errv W LOW (h' n' t' : word) (z : Z),
    spctx_okA F K SPE -> MemInvAo librep hp AI glob_shzA F RNG d st m c LA LBL errv -> sprivXA F SPE T sv m ->
    munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    win_fs1 F LOW 424 W -> ac_lo F + 4096 <= LOW -> LOW <= ac_s1 F ->
    rw_cells psegs m' (S_A F) [C8 h'; C8 n'; C4 t'] -> rw_cells psegs m' (ac_s1 F + 424) [C8 (Z_to_bv 64 z)] ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvAc librep hp AI glob_shzA F RNG d' st m' c' /\ sprivXA F SPE T sv m' /\ presFA AI F (winFA F SPE) m m'.
  Proof.
    intros F K SPE RNG d d' st m m' T sv c c' LA LBL errv W LOW h' n' t' z SP MO SPR MU WM MI' HWF HL1 HL2 SC' SW' V' REL' WF'
           EAR EHV EA EH ET EB EP EC ES EN.
    exact (closeFSX1 53 ax_424 setX424 (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl) ltac:(lia)
             (fun _ _ _ _ => eq_refl) F K SPE RNG d d' st m m' T sv c c' LA LBL errv W LOW h' n' t' z SP MO SPR MU WM MI'
             HWF HL1 HL2 SC' SW' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN).
  Qed.
  Lemma closeFS248 : forall F K SPE RNG (d d' : DS) st m m' T sv (c c' : vmc) LA LBL errv W LOW (h' n' t' : word) (z : Z),
    spctx_okA F K SPE -> MemInvAo librep hp AI glob_shzA F RNG d st m c LA LBL errv -> sprivXA F SPE T sv m ->
    munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    win_fs1 F LOW 248 W -> ac_lo F + 4096 <= LOW -> LOW <= ac_s1 F ->
    rw_cells psegs m' (S_A F) [C8 h'; C8 n'; C4 t'] -> rw_cells psegs m' (ac_s1 F + 248) [C8 (Z_to_bv 64 z)] ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvAc librep hp AI glob_shzA F RNG d' st m' c' /\ sprivXA F SPE T sv m' /\ presFA AI F (winFA F SPE) m m'.
  Proof.
    intros F K SPE RNG d d' st m m' T sv c c' LA LBL errv W LOW h' n' t' z SP MO SPR MU WM MI' HWF HL1 HL2 SC' SW' V' REL' WF'
           EAR EHV EA EH ET EB EP EC ES EN.
    exact (closeFSX1 31 ax_248 setX248 (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl) ltac:(lia)
             (fun _ _ _ _ => eq_refl) F K SPE RNG d d' st m m' T sv c c' LA LBL errv W LOW h' n' t' z SP MO SPR MU WM MI'
             HWF HL1 HL2 SC' SW' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN).
  Qed.

  (** the fragment predicate across dsl_serialize: what its post keeps (presFA over winVSA: every client address
      outside V and S; ser_frameA: target_run's frame outside S) and S's three new cells *)
  Lemma sprivXA_serK : forall F K SPE T sv m m' (h' n' t' : word),
    spctx_okA F K SPE -> sprivXA F SPE T sv m -> presFA AI F (winVSA F) m m' -> ser_frameA F m m' ->
    rw_cells psegs m' (S_A F) [C8 h'; C8 n'; C4 t'] -> sprivXA F SPE T sv m'.
  Proof.
    intros F K SPE T sv m m' h' n' t' SP SPR PR SF SC'.
    pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'. rewrite <- ES1 in TS.
    assert (VF : 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF in *; lia).
    unfold ARM_STACK_A in ALS.
    destruct (sprivXA_open _ _ _ _ _ SPR) as (X & hv & sn & sw & h2 & fsv & FSZ & AF & SR & AK).
    destruct (sframe_closeK F T X hv sn sw h2 fsv m m' h' n' t' FSZ AF) as (sw' & AF'); [| exact SC'|].
    { intros a Ha NS. apply SF; [lia| exact NS]. }
    eapply (sprivXA_close F SPE T X h' n' sw' h2 fsv sv m' FSZ AF').
    - (* ASpKitS.sprestA_presFA's proof, with the window winVSA *)
      assert (KR : forall a, ac_sp F <= a < SPE -> eqon m m' a).
      { intros a Ha. apply PR; [lia|]. left. split; [lia|]. unfold winVSA, winVA, S_A, A_S_OFF, V_A, A_V_OFF, A_V_SIZE. lia. }
      assert (KF : forall a, ac_fr F <= a < ac_fr F + 32 \/ ac_fr F + 1128 <= a < ac_fr F + 2048 -> eqon m m' a).
      { intros a Ha. apply PR; [lia|]. right. right. left.
        eexists. split; [exact FK5|]. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048.
        unfold winVSA, winVA, S_A, A_S_OFF, V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *. lia. }
      assert (KS : forall a, SHB <= a ->
                     (ac_sp F <= 8 * (a - SHB) < 2^47
                      \/ (ac_fr F <= 8 * (a - SHB) < ac_fr F + 2048 /\ ~ (ac_fr F + 32 <= 8 * (a - SHB) < ac_fr F + 1128)))
                     -> eqon m m' a).
      { intros a HS Ha. rewrite <- (shadow_of_granule a HS). apply PR.
        { rewrite shadow_of_granule by exact HS. unfold SHB in *. lia. }
        right. right. right. right. exists (8 * (a - SHB)). split; [| split; [| reflexivity]].
        - destruct Ha as [H|[H NV]]; [left; lia| right].
          eexists. split; [exact FK5|]. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
          change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048. lia.
        - unfold winVSA, winVA, S_A, A_S_OFF, V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *. lia. }
      eapply sprestA_eqonA; [exact SR| exact KR| exact KF| |].
      + intros a Ha. rewrite shadow_of_div in Ha. apply KS; unfold SHB in *; [Z.div_mod_to_equations; lia|].
        right. Z.div_mod_to_equations. lia.
      + intros a Ha. unfold nshz in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
        rewrite shadow_of_div in Ha. apply KS; unfold SHB in *; [Z.div_mod_to_equations; lia|].
        left. Z.div_mod_to_equations. lia.
    - (* ASpKitS.afk_keepVA's proof, with the window winVSA *)
      destruct AK as ((bs & LOC) & SH).
      assert (SHF0 : shadow_of (ac_fr F) = ac_fr F / 8 + SHB) by apply shadow_of_div.
      unfold A_V_OFF, A_V_SIZE in VSZ.
      split.
      + exists bs. eapply rw_cells_eqon; [exact LOC|]. intros a Ha. cbn [cells_size csize] in Ha.
        unfold A_FK_LOC, A_FK_LOCSZ in Ha. rewrite Nat.add_0_r in Ha. change (Z.of_nat 448) with 448 in Ha.
        apply PR; [lia|]. right. right. left. eexists. split; [exact FK5|].
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048.
        split; [lia|]. unfold winVSA, winVA, S_A, A_S_OFF, V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *. lia.
      + eapply rw_cells_eqon; [exact SH|]. intros a Ha. rewrite fkloc_shcells_size in Ha. change (Z.of_nat 56) with 56 in Ha.
        apply PR.
        * rewrite SHF0 in Ha. unfold SHB in *. clear - Ha FKF AH. Z.div_mod_to_equations. lia.
        * right. right. right. right.
          exists (ac_fr F + 8 * (a - shadow_of (ac_fr F))).
          assert (EQS : shadow_of (ac_fr F + 8 * (a - shadow_of (ac_fr F))) = a).
          { rewrite (shadow_of_div (ac_fr F + 8 * (a - shadow_of (ac_fr F)))).
            clear - Ha FR32 SHF0. Z.div_mod_to_equations. lia. }
          split; [right; eexists; split; [exact FK5|]|].
          -- cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
             change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048.
             clear - Ha. lia.
          -- split; [unfold winVSA, winVA, S_A, A_S_OFF, V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *; clear - Ha FKF ALO ALS ESP'; lia
                    | symmetry; exact EQS].
  Qed.
End KitO.

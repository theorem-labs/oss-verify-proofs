(*                      (claim               ; api r2         , ASan pin         , lps         ): the r2 TWIN of the 11-15
   ASan text D17b/DUA/Sp/AFrameWA.v r4 (       ,       ; replay count 0), same names, over the r2 contract
   D17b/DUA/Tr2/ArmStmtA (aframeA, aframe_cells, aflo_cells, atrsA, ascrA;       7781039b). What changed, and why:
   - the scratch record: r2's ascrA has ELEVEN words, 112 .. 176, 248, 424 (11-15: ten, 112 .. 160, 224, 240, 496), so the
     one-word setters and lemmas are ascr_set112 .. ascr_set176, ascr_set248, ascr_set424 and aframe_set112A ..
     aframe_set176A, aframe_set248A, aframe_set424A (word indexes 14 .. 22, 31, 53). The 11-15 ascr_set224 / 240 / 496 and
     aframe_set224A / 240A / 496A have no r2 word (r2's 224, 240 are fake-frame addresses, 496 is V + 176).
   - aflo_wordsS: r2's 71 words below the out slot, word for word from r2 ArmStmtA l.258-278 (checked by reflexivity in
     aflo_cells_wordsS, as 11-15); the five live-cap constants by their ASpFrame names A_ZCAP_80 / 4010 / 2010 / 8010 /
     CMP (the same terms by delta; addr-audit v2,    ).
   - kept word for word (generic in the frame): rw_cells_set_cellS, aframe_sizeA, the aframe_setT recipe, stk_frame_wA,
     wsetS / wsetsS and their lemmas, c8s_nthS, c8s_updS, aframe_wordA, aframe_keepA, aframe_setsA.
   - NOT carried: aframe_slotsA and aframe_set4wA (11-15 arm 4's instances, words 152, 160, 224, 240, 496 and the shadow
     base at 512) and aframe_slots38A (11-15 A38_kitA's opening words 440, 496, 512). Their words are not scratch or
     shadow words in r2 (r2: the shadow base is 456 and the op index is in s4 at an arm's entry, ArmStmtA.arm_regsA).
     An r2 arm states its instance with aframe_wordA / aframe_setsA (the recipe: aframe_set4wA's proof, 11-15 l.438-451).
   Symbol plus offset only; no addresses in this text. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ASpFrame.   (* the live-cap constants A_ZCAP_*, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section FrW.
  Context {rc : runConstT}.

  (** one cell of a cell list rewritten in place: the cells before and after it ride through the store *)
  Lemma rw_cells_set_cellS : forall (m m' : mem) A (pre post : list cell) (old new : cell),
    rw_cells psegs m A (pre ++ old :: post) -> csize new = csize old ->
    munch [(A + Z.of_nat (cells_size pre), A + Z.of_nat (cells_size pre) + Z.of_nat (csize old))] m m' ->
    wmono psegs m m' ->
    rw_cells psegs m' (A + Z.of_nat (cells_size pre)) [new] ->
    rw_cells psegs m' A (pre ++ new :: post).
  Proof.
    intros m m' A pre post old new H SZ MU WM HN.
    apply (proj1 (rw_cells_app psegs m A pre (old :: post))) in H. destruct H as [HP HR].
    change (old :: post) with ([old] ++ post) in HR.
    apply (proj1 (rw_cells_app psegs m _ [old] post)) in HR. destruct HR as [_ HT].
    apply (proj2 (rw_cells_app psegs m' A pre (new :: post))). split.
    - eapply rw_cells_transport; [exact HP| exact MU| exact WM|]. cbn [disjoint_from]. split; [left; lia| exact I].
    - change (new :: post) with ([new] ++ post).
      apply (proj2 (rw_cells_app psegs m' _ [new] post)). split; [exact HN|].
      replace (cells_size [new]) with (cells_size [old]) by (cbn [cells_size]; rewrite SZ; reflexivity).
      eapply rw_cells_transport; [exact HT| exact MU| exact WM|]. cbn [disjoint_from cells_size].
      split; [right; lia| exact I].
  Qed.

  (** the frame's cells are 704 bytes *)
  Lemma aframe_sizeA : forall FB T X (hv sn st h2 : word) (fsv : list cell), cells_size fsv = 104%nat ->
    Z.of_nat (cells_size (aframe_cells FB T X hv sn st h2 fsv)) = 704.
  Proof.
    intros FB T X hv sn st h2 fsv FSV. unfold aframe_cells, afhi_cells.
    rewrite cells_size_app, aflo_cells_size. cbn [cells_size csize]. rewrite FSV. reflexivity.
  Qed.

  (* the proof of an instance: the frame's low list split at the word i (by `change`, so that the split form
     stays), then rw_cells_set_cellS. getf = the scratch record's field of that word *)
  Ltac aframe_setT i getf :=
    let H := fresh "H" in let MU := fresh "MU" in let WM := fresh "WM" in let HN := fresh "HN" in
    intros ? ? ? ? ? ? ? ? ? ? ? H MU WM HN; unfold aframeA, aframe_cells in *;
    lazymatch type of H with
    | rw_cells _ ?m ?A (aflo_cells ?FB ?T ?X ++ ?tl) =>
      lazymatch type of HN with
      | rw_cells _ ?m' _ [?new] =>
        lazymatch type of MU with
        | munch [(?lo, ?hi)] _ _ =>
          let pre := constr:(firstn i (aflo_cells FB T X)) in
          let post := constr:(skipn (S i) (aflo_cells FB T X) ++ tl) in
          let old := constr:(C8 (Z_to_bv 64 (getf X))) in
          change (rw_cells psegs m A (pre ++ old :: post)) in H;
          change (rw_cells psegs m' A (pre ++ new :: post));
          replace hi with (lo + 8) in MU by lia;
          exact (rw_cells_set_cellS m m' A pre post old new H eq_refl MU WM HN)
        end
      end
    end.

  (** the scratch record with one word set (r2: eleven words, ArmStmtA.ascrA) *)
  Definition ascr_set112 (X : ascrA) (w : Z) : ascrA :=
    ASCRA w (ax_120 X) (ax_128 X) (ax_136 X) (ax_144 X) (ax_152 X) (ax_160 X) (ax_168 X) (ax_176 X) (ax_248 X) (ax_424 X).
  Definition ascr_set120 (X : ascrA) (w : Z) : ascrA :=
    ASCRA (ax_112 X) w (ax_128 X) (ax_136 X) (ax_144 X) (ax_152 X) (ax_160 X) (ax_168 X) (ax_176 X) (ax_248 X) (ax_424 X).
  Definition ascr_set128 (X : ascrA) (w : Z) : ascrA :=
    ASCRA (ax_112 X) (ax_120 X) w (ax_136 X) (ax_144 X) (ax_152 X) (ax_160 X) (ax_168 X) (ax_176 X) (ax_248 X) (ax_424 X).
  Definition ascr_set136 (X : ascrA) (w : Z) : ascrA :=
    ASCRA (ax_112 X) (ax_120 X) (ax_128 X) w (ax_144 X) (ax_152 X) (ax_160 X) (ax_168 X) (ax_176 X) (ax_248 X) (ax_424 X).
  Definition ascr_set144 (X : ascrA) (w : Z) : ascrA :=
    ASCRA (ax_112 X) (ax_120 X) (ax_128 X) (ax_136 X) w (ax_152 X) (ax_160 X) (ax_168 X) (ax_176 X) (ax_248 X) (ax_424 X).
  Definition ascr_set152 (X : ascrA) (w : Z) : ascrA :=
    ASCRA (ax_112 X) (ax_120 X) (ax_128 X) (ax_136 X) (ax_144 X) w (ax_160 X) (ax_168 X) (ax_176 X) (ax_248 X) (ax_424 X).
  Definition ascr_set160 (X : ascrA) (w : Z) : ascrA :=
    ASCRA (ax_112 X) (ax_120 X) (ax_128 X) (ax_136 X) (ax_144 X) (ax_152 X) w (ax_168 X) (ax_176 X) (ax_248 X) (ax_424 X).
  Definition ascr_set168 (X : ascrA) (w : Z) : ascrA :=
    ASCRA (ax_112 X) (ax_120 X) (ax_128 X) (ax_136 X) (ax_144 X) (ax_152 X) (ax_160 X) w (ax_176 X) (ax_248 X) (ax_424 X).
  Definition ascr_set176 (X : ascrA) (w : Z) : ascrA :=
    ASCRA (ax_112 X) (ax_120 X) (ax_128 X) (ax_136 X) (ax_144 X) (ax_152 X) (ax_160 X) (ax_168 X) w (ax_248 X) (ax_424 X).
  Definition ascr_set248 (X : ascrA) (w : Z) : ascrA :=
    ASCRA (ax_112 X) (ax_120 X) (ax_128 X) (ax_136 X) (ax_144 X) (ax_152 X) (ax_160 X) (ax_168 X) (ax_176 X) w (ax_424 X).
  Definition ascr_set424 (X : ascrA) (w : Z) : ascrA :=
    ASCRA (ax_112 X) (ax_120 X) (ax_128 X) (ax_136 X) (ax_144 X) (ax_152 X) (ax_160 X) (ax_168 X) (ax_176 X) (ax_248 X) w.

  (** the frame after `sd x,o(s1)`, one lemma a scratch word (word index = o / 8) *)
  Lemma aframe_set112A : forall F T X hv sn st h2 fsv (m m' : mem) w,
    aframeA F T X hv sn st h2 fsv m ->
    munch [(ac_s1 F + 112, ac_s1 F + 120)] m m' -> wmono psegs m m' ->
    rw_cells psegs m' (ac_s1 F + 112) [C8 (Z_to_bv 64 w)] ->
    aframeA F T (ascr_set112 X w) hv sn st h2 fsv m'.
  Proof. aframe_setT 14%nat ax_112. Qed.
  Lemma aframe_set120A : forall F T X hv sn st h2 fsv (m m' : mem) w,
    aframeA F T X hv sn st h2 fsv m ->
    munch [(ac_s1 F + 120, ac_s1 F + 128)] m m' -> wmono psegs m m' ->
    rw_cells psegs m' (ac_s1 F + 120) [C8 (Z_to_bv 64 w)] ->
    aframeA F T (ascr_set120 X w) hv sn st h2 fsv m'.
  Proof. aframe_setT 15%nat ax_120. Qed.
  Lemma aframe_set128A : forall F T X hv sn st h2 fsv (m m' : mem) w,
    aframeA F T X hv sn st h2 fsv m ->
    munch [(ac_s1 F + 128, ac_s1 F + 136)] m m' -> wmono psegs m m' ->
    rw_cells psegs m' (ac_s1 F + 128) [C8 (Z_to_bv 64 w)] ->
    aframeA F T (ascr_set128 X w) hv sn st h2 fsv m'.
  Proof. aframe_setT 16%nat ax_128. Qed.
  Lemma aframe_set136A : forall F T X hv sn st h2 fsv (m m' : mem) w,
    aframeA F T X hv sn st h2 fsv m ->
    munch [(ac_s1 F + 136, ac_s1 F + 144)] m m' -> wmono psegs m m' ->
    rw_cells psegs m' (ac_s1 F + 136) [C8 (Z_to_bv 64 w)] ->
    aframeA F T (ascr_set136 X w) hv sn st h2 fsv m'.
  Proof. aframe_setT 17%nat ax_136. Qed.
  Lemma aframe_set144A : forall F T X hv sn st h2 fsv (m m' : mem) w,
    aframeA F T X hv sn st h2 fsv m ->
    munch [(ac_s1 F + 144, ac_s1 F + 152)] m m' -> wmono psegs m m' ->
    rw_cells psegs m' (ac_s1 F + 144) [C8 (Z_to_bv 64 w)] ->
    aframeA F T (ascr_set144 X w) hv sn st h2 fsv m'.
  Proof. aframe_setT 18%nat ax_144. Qed.
  Lemma aframe_set152A : forall F T X hv sn st h2 fsv (m m' : mem) w,
    aframeA F T X hv sn st h2 fsv m ->
    munch [(ac_s1 F + 152, ac_s1 F + 160)] m m' -> wmono psegs m m' ->
    rw_cells psegs m' (ac_s1 F + 152) [C8 (Z_to_bv 64 w)] ->
    aframeA F T (ascr_set152 X w) hv sn st h2 fsv m'.
  Proof. aframe_setT 19%nat ax_152. Qed.
  Lemma aframe_set160A : forall F T X hv sn st h2 fsv (m m' : mem) w,
    aframeA F T X hv sn st h2 fsv m ->
    munch [(ac_s1 F + 160, ac_s1 F + 168)] m m' -> wmono psegs m m' ->
    rw_cells psegs m' (ac_s1 F + 160) [C8 (Z_to_bv 64 w)] ->
    aframeA F T (ascr_set160 X w) hv sn st h2 fsv m'.
  Proof. aframe_setT 20%nat ax_160. Qed.
  Lemma aframe_set168A : forall F T X hv sn st h2 fsv (m m' : mem) w,
    aframeA F T X hv sn st h2 fsv m ->
    munch [(ac_s1 F + 168, ac_s1 F + 176)] m m' -> wmono psegs m m' ->
    rw_cells psegs m' (ac_s1 F + 168) [C8 (Z_to_bv 64 w)] ->
    aframeA F T (ascr_set168 X w) hv sn st h2 fsv m'.
  Proof. aframe_setT 21%nat ax_168. Qed.
  Lemma aframe_set176A : forall F T X hv sn st h2 fsv (m m' : mem) w,
    aframeA F T X hv sn st h2 fsv m ->
    munch [(ac_s1 F + 176, ac_s1 F + 184)] m m' -> wmono psegs m m' ->
    rw_cells psegs m' (ac_s1 F + 176) [C8 (Z_to_bv 64 w)] ->
    aframeA F T (ascr_set176 X w) hv sn st h2 fsv m'.
  Proof. aframe_setT 22%nat ax_176. Qed.
  Lemma aframe_set248A : forall F T X hv sn st h2 fsv (m m' : mem) w,
    aframeA F T X hv sn st h2 fsv m ->
    munch [(ac_s1 F + 248, ac_s1 F + 256)] m m' -> wmono psegs m m' ->
    rw_cells psegs m' (ac_s1 F + 248) [C8 (Z_to_bv 64 w)] ->
    aframeA F T (ascr_set248 X w) hv sn st h2 fsv m'.
  Proof. aframe_setT 31%nat ax_248. Qed.
  Lemma aframe_set424A : forall F T X hv sn st h2 fsv (m m' : mem) w,
    aframeA F T X hv sn st h2 fsv m ->
    munch [(ac_s1 F + 424, ac_s1 F + 432)] m m' -> wmono psegs m m' ->
    rw_cells psegs m' (ac_s1 F + 424) [C8 (Z_to_bv 64 w)] ->
    aframeA F T (ascr_set424 X w) hv sn st h2 fsv m'.
  Proof. aframe_setT 53%nat ax_424. Qed.

  (** the stack after an arm's own frame stores: W touches nothing below the frame, and the frame stands at m' *)
  Lemma stk_frame_wA : forall F T X hv sn st h2 fsv (W : list (Z * Z)) (m m' : mem),
    cells_size fsv = 104%nat -> ac_sp F = ac_s1 F + A_TRF_SIZE -> ac_lo F <= ac_s1 F ->
    stk psegs m (ac_lo F) (ac_sp F) -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W (ac_lo F) (ac_s1 F - ac_lo F) ->
    aframeA F T X hv sn st h2 fsv m' ->
    stk psegs m' (ac_lo F) (ac_sp F).
  Proof.
    intros F T X hv sn st h2 fsv W m m' FSV ESP LO ST MU WM DJ AF. unfold A_TRF_SIZE in ESP.
    destruct (stk_split psegs m (ac_lo F) (ac_s1 F) (ac_sp F) ST ltac:(lia)) as [SL _].
    pose proof (stk_transport_disjoint psegs W m m' (ac_lo F) (ac_s1 F) SL MU WM DJ) as SL'.
    unfold aframeA in AF. pose proof (stk_of_rw_cells psegs m' (ac_s1 F) _ AF) as SU.
    rewrite (aframe_sizeA (ac_fr F) T X hv sn st h2 fsv FSV) in SU.
    replace (ac_s1 F + 704) with (ac_sp F) in SU by lia.
    eapply stk_merge; [exact SL'| exact SU| lia].
  Qed.

  (* ================= 11-15 r1: MANY WORDS UNDER ONE MEMORY CHANGE; READING ANY WORD; THE FRAME KEPT ================= *)

  (** a word list with one word set / with a list of (index, word) pairs set (the first pair of an index wins) *)
  Fixpoint wsetS (i : nat) (v : Z) (l : list Z) {struct l} : list Z :=
    match l with
    | [] => []
    | x :: r => match i with O => v :: r | S j => x :: wsetS j v r end
    end.
  Definition wsetsS (us : list (nat * Z)) (l : list Z) : list Z :=
    fold_right (fun u acc => wsetS (fst u) (snd u) acc) l us.

  Lemma wsetS_length : forall l i v, length (wsetS i v l) = length l.
  Proof.
    induction l as [|x r IH]; intros [|j] v; cbn [wsetS length]; try reflexivity.
    rewrite IH. reflexivity.
  Qed.
  Lemma wsetS_nth_same : forall l i v, (i < length l)%nat -> nth i (wsetS i v l) 0 = v.
  Proof.
    induction l as [|x r IH]; intros [|j] v Hi; cbn [length] in Hi; try lia; cbn [wsetS nth]; [reflexivity|].
    apply IH. lia.
  Qed.
  Lemma wsetS_nth_other : forall l i j v, i <> j -> nth j (wsetS i v l) 0 = nth j l 0.
  Proof.
    induction l as [|x r IH]; intros [|i] [|j] v Hn; cbn [wsetS nth]; try reflexivity;
      try (exfalso; apply Hn; reflexivity).
    apply IH. intros E. apply Hn. rewrite E. reflexivity.
  Qed.
  Lemma wsetsS_length : forall us l, length (wsetsS us l) = length l.
  Proof.
    induction us as [|u r IH]; intros l; [reflexivity|].
    change (wsetsS (u :: r) l) with (wsetS (fst u) (snd u) (wsetsS r l)).
    rewrite wsetS_length. exact (IH l).
  Qed.
  Lemma wsetsS_nth_out : forall us l j, ~ In j (map fst us) -> nth j (wsetsS us l) 0 = nth j l 0.
  Proof.
    induction us as [|u r IH]; intros l j Hn; [reflexivity|].
    change (wsetsS (u :: r) l) with (wsetS (fst u) (snd u) (wsetsS r l)).
    rewrite wsetS_nth_other; [apply IH; intros H; apply Hn; right; exact H|].
    intros E. apply Hn. left. exact E.
  Qed.
  Lemma wsetsS_nth_in : forall us l u, List.NoDup (map fst us) -> In u us -> (fst u < length l)%nat ->
    nth (fst u) (wsetsS us l) 0 = snd u.
  Proof.
    induction us as [|u0 r IH]; intros l u ND IN LT; [destruct IN|].
    change (wsetsS (u0 :: r) l) with (wsetS (fst u0) (snd u0) (wsetsS r l)).
    cbn [map] in ND. inversion ND as [|? ? NI ND']; subst.
    destruct IN as [<-|IN].
    - apply wsetS_nth_same. rewrite wsetsS_length. exact LT.
    - rewrite wsetS_nth_other; [exact (IH l u ND' IN LT)|].
      intros E. apply NI. rewrite E. exact (List.in_map fst r u IN).
  Qed.

  Local Notation c8S := (fun z : Z => C8 (Z_to_bv 64 z)).

  (** a list of words followed by other cells: the word i *)
  Lemma c8s_nthS : forall (m : mem) (tl : list cell) (ws : list Z) A i, (i < length ws)%nat ->
    rw_cells psegs m A (map c8S ws ++ tl) ->
    rw_cells psegs m (A + 8 * Z.of_nat i) [C8 (Z_to_bv 64 (nth i ws 0))].
  Proof.
    intros m tl. induction ws as [|w r IH]; intros A i Hi H; cbn [length] in Hi; [lia|].
    change (rw_cells psegs m A ([C8 (Z_to_bv 64 w)] ++ (map c8S r ++ tl))) in H.
    apply (proj1 (rw_cells_app psegs m A _ _)) in H. destruct H as [H0 HR].
    change (Z.of_nat (cells_size [C8 (Z_to_bv 64 w)])) with 8 in HR.
    destruct i as [|j].
    - replace (A + 8 * Z.of_nat 0) with A by lia. exact H0.
    - replace (A + 8 * Z.of_nat (S j)) with (A + 8 + 8 * Z.of_nat j) by lia.
      exact (IH (A + 8) j ltac:(lia) HR).
  Qed.

  (** THE GENERAL FORM. A list of words followed by other cells, across ONE memory change with write windows W:
      the new list [ws'] is given word by word: a word either keeps its value and W is apart from it, or its cell
      is given at the new memory; the cells after the words ride through (W apart from them). W may hold windows
      anywhere outside the list as well. *)
  Lemma c8s_updS : forall (W : list (Z * Z)) (m m' : mem) (tl : list cell), munch W m m' -> wmono psegs m m' ->
    forall (ws ws' : list Z) A, length ws' = length ws ->
    rw_cells psegs m A (map c8S ws ++ tl) ->
    (forall i, (i < length ws)%nat ->
       (nth i ws' 0 = nth i ws 0 /\ disjoint_from W (A + 8 * Z.of_nat i) 8)
       \/ rw_cells psegs m' (A + 8 * Z.of_nat i) [C8 (Z_to_bv 64 (nth i ws' 0))]) ->
    disjoint_from W (A + 8 * Z.of_nat (length ws)) (Z.of_nat (cells_size tl)) ->
    rw_cells psegs m' A (map c8S ws' ++ tl).
  Proof.
    intros W m m' tl MU WM. induction ws as [|w r IH]; intros ws' A EL H PW DT.
    - destruct ws' as [|w' r']; [|cbn [length] in EL; discriminate EL].
      change (rw_cells psegs m A tl) in H. change (rw_cells psegs m' A tl).
      assert (EA : A + 8 * Z.of_nat (@length Z []) = A) by (cbn [length]; lia). rewrite EA in DT.
      eapply rw_cells_transport; [exact H| exact MU| exact WM| exact DT].
    - destruct ws' as [|w' r']; [cbn [length] in EL; discriminate EL|]. cbn [length] in EL.
      change (rw_cells psegs m A ([C8 (Z_to_bv 64 w)] ++ (map c8S r ++ tl))) in H.
      change (rw_cells psegs m' A ([C8 (Z_to_bv 64 w')] ++ (map c8S r' ++ tl))).
      apply (proj1 (rw_cells_app psegs m A _ _)) in H. destruct H as [H0 HR].
      change (Z.of_nat (cells_size [C8 (Z_to_bv 64 w)])) with 8 in HR.
      apply (proj2 (rw_cells_app psegs m' A _ _)). split.
      + destruct (PW 0%nat ltac:(cbn [length]; lia)) as [[E D]|C].
        * cbn [nth] in E. subst w'. replace (A + 8 * Z.of_nat 0) with A in D by lia.
          eapply rw_cells_transport; [exact H0| exact MU| exact WM| exact D].
        * replace (A + 8 * Z.of_nat 0) with A in C by lia. exact C.
      + change (Z.of_nat (cells_size [C8 (Z_to_bv 64 w')])) with 8.
        apply (IH r' (A + 8) ltac:(lia) HR).
        * intros i Hi. destruct (PW (S i) ltac:(cbn [length]; lia)) as [[E D]|C].
          -- left. split; [exact E|].
             replace (A + 8 + 8 * Z.of_nat i) with (A + 8 * Z.of_nat (S i)) by lia. exact D.
          -- right. replace (A + 8 + 8 * Z.of_nat i) with (A + 8 * Z.of_nat (S i)) by lia. exact C.
        * replace (A + 8 + 8 * Z.of_nat (length r)) with (A + 8 * Z.of_nat (length (w :: r)))
            by (cbn [length]; lia).
          exact DT.
  Qed.

  (** the 71 words of the frame below the out slot: THE r2 CONTRACT's LIST, word for word (D17b/DUA/Tr2/ArmStmtA
      7781039b l.258-278): [aflo_cells_wordsS] is by reflexivity, so a change of the contract's list turns this text red *)
  Definition aflo_wordsS (FB : Z) (T : atrsA) (X : ascrA) : list Z :=
    [at_j0 T; at_j8 T; at_j16 T;                                                     (*   0,   8,  16 *)
     FB + 576; FB + 408;                                                             (*  24,  32 *)
     shadow_of FB + 60; FB; FB;                                                      (*  40,  48,  56 *)
     FB + 400; FB + 96; FB + 256; FB + 224; FB + 208; FB + 64;                       (*  64 .. 104 *)
     ax_112 X; ax_120 X; ax_128 X; ax_136 X; ax_144 X; ax_152 X; ax_160 X;           (* 112 .. 160 *)
     ax_168 X; ax_176 X;                                                             (* 168, 176 *)
     AddrA.p_target_run__394;                                                        (* 184 *)
     FB + A_V_OFF + 208; FB + 192; FB + 32; FB + 240; FB + 144; FB + 128; FB + 176;  (* 192 .. 240 *)
     ax_248 X; at_f256 T;                                                            (* 248, 256 *)
     ASpFrame.A_ZCAP_80; FB + A_V_OFF + 16; at_repeats T;                            (* 264 .. 280 *)
     ASpFrame.A_ZCAP_4010; ASpFrame.A_ZCAP_2010;                                     (* 288, 296 *)
     16400; at_step_max T; at_terse T;                                               (* 304 .. 320 *)
     at_cfg T; at_cfg_len T; at_pay T; at_pay_len T; at_seed T; at_c03 T;            (* 328 .. 368 *)
     AddrA.d_ihdr; FB + 568; 8208; FB + 1264; 32784; FB + 584;                       (* 376 .. 416 *)
     ax_424 X;                                                                       (* 424 *)
     AddrA.d_dsl____str__3; ASpFrame.A_ZCAP_8010; AddrA.p_target_run__52c;           (* 432, 440, 448 *)
     SHB; AddrA.p_target_run__524; AddrA.p_target_run__51c;                          (* 456, 464, 472 *)
     at_rep T; AddrA.p_target_run__514;                                              (* 480, 488 *)
     FB + A_V_OFF + 176; FB + 560; ASpFrame.A_ZCAP_CMP; FB + 160;                    (* 496 .. 520 *)
     fnv_prime; fnv_basis;                                                           (* 528, 536 *)
     at_j544 T; at_j552 T; FB].                                                      (* 544, 552, 560 *)
  Lemma aflo_cells_wordsS : forall FB T X, aflo_cells FB T X = map c8S (aflo_wordsS FB T X).
  Proof. reflexivity. Qed.
  Lemma aflo_wordsS_length : forall FB T X, length (aflo_wordsS FB T X) = 71%nat.
  Proof. reflexivity. Qed.

  (** ANY WORD OF THE FRAME BELOW THE OUT SLOT, by its index (offset / 8): for a literal index the address and the
      word reduce by conversion: `exact (aframe_wordA F T X hv sn st h2 fsv m 19 ltac:(lia) AF)` closes
      `rw_cells psegs m (ac_s1 F + 152) [C8 (Z_to_bv 64 (ax_152 X))]` *)
  Lemma aframe_wordA : forall F T X hv sn st h2 fsv (m : mem) (i : nat), (i < 71)%nat ->
    aframeA F T X hv sn st h2 fsv m ->
    rw_cells psegs m (ac_s1 F + 8 * Z.of_nat i) [C8 (Z_to_bv 64 (nth i (aflo_wordsS (ac_fr F) T X) 0))].
  Proof.
    intros F T X hv sn st h2 fsv m i Hi H. unfold aframeA, aframe_cells in H.
    rewrite aflo_cells_wordsS in H.
    exact (c8s_nthS m _ (aflo_wordsS (ac_fr F) T X) (ac_s1 F) i Hi H).
  Qed.

  (** the frame across a memory change that touches none of its 704 bytes *)
  Lemma aframe_keepA : forall F T X hv sn st h2 fsv (W : list (Z * Z)) (m m' : mem),
    cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W (ac_s1 F) 704 -> aframeA F T X hv sn st h2 fsv m'.
  Proof.
    intros F T X hv sn st h2 fsv W m m' FSV AF MU WM DJ. unfold aframeA in *.
    eapply rw_cells_transport; [exact AF| exact MU| exact WM|].
    rewrite (aframe_sizeA (ac_fr F) T X hv sn st h2 fsv FSV). exact DJ.
  Qed.

  (** THE FRAME AFTER ONE MEMORY CHANGE THAT STORES SEVERAL OF ITS WORDS (and may write outside the frame).
      [us]: the (index, new word) pairs, index = offset / 8, each index once; each new cell is given at the new
      memory; W is apart from every other word below the out slot and from the 136 bytes from the out slot up;
      [X'] is the scratch record after the stores: the last premise closes by `reflexivity` for literal indexes
      among the eleven r2 scratch words (14 .. 22, 31, 53). The eleven one-word lemmas above are the case of one
      pair and the window of that word alone. *)
  Lemma aframe_setsA : forall F T X X' hv sn st h2 fsv (W : list (Z * Z)) (m m' : mem) (us : list (nat * Z)),
    cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> munch W m m' -> wmono psegs m m' ->
    List.NoDup (map fst us) ->
    Forall (fun u => (fst u < 71)%nat
                     /\ rw_cells psegs m' (ac_s1 F + 8 * Z.of_nat (fst u)) [C8 (Z_to_bv 64 (snd u))]) us ->
    (forall i, (i < 71)%nat -> ~ In i (map fst us) -> disjoint_from W (ac_s1 F + 8 * Z.of_nat i) 8) ->
    disjoint_from W (ac_s1 F + 568) 136 ->
    aflo_wordsS (ac_fr F) T X' = wsetsS us (aflo_wordsS (ac_fr F) T X) ->
    aframeA F T X' hv sn st h2 fsv m'.
  Proof.
    intros F T X X' hv sn st h2 fsv W m m' us FSV AF MU WM ND CE DJ DH EX.
    unfold aframeA, aframe_cells in AF |- *.
    rewrite aflo_cells_wordsS in AF. rewrite aflo_cells_wordsS, EX.
    apply (c8s_updS W m m' _ MU WM (aflo_wordsS (ac_fr F) T X) _ (ac_s1 F)).
    - apply wsetsS_length.
    - exact AF.
    - intros i Hi. rewrite aflo_wordsS_length in Hi.
      destruct (List.in_dec Nat.eq_dec i (map fst us)) as [IN|NI].
      + right. apply List.in_map_iff in IN. destruct IN as (u & EU & IU). subst i.
        pose proof (proj1 (List.Forall_forall _ us) CE u IU) as CU. cbv beta in CU. destruct CU as (LT & CU).
        rewrite (wsetsS_nth_in us (aflo_wordsS (ac_fr F) T X) u ND IU
                   ltac:(rewrite aflo_wordsS_length; exact LT)).
        exact CU.
      + left. split; [exact (wsetsS_nth_out us _ i NI)| exact (DJ i Hi NI)].
    - rewrite aflo_wordsS_length. cbn [afhi_cells cells_size csize]. rewrite FSV. exact DH.
  Qed.
End FrW.

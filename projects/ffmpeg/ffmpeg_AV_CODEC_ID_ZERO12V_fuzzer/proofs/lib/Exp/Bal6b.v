(* RIloop_iter with satisfiable premises.  Bal6a shows that Bal4a's KB_malloc/KB_free/head_bound, stated for
   every malloc from every KB state, force rb_hand bH >= 1015 (any fixed bound is beaten by a longer run).
   Here the run lemma carries an indexed invariant J j (j = allocations so far), so KB_malloc is needed only for
   states with at most |H| + k live blocks and sizes <= N, which is what the packet-loop iteration produces.
   free_EMP is Bal5c's (proved). *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0g YO0q YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResA ReaAllocRealloc ReaAllocReallocOK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaRes RnBig1 Bal2 Bal3 Bal4a Bal5c.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Local Open Scope mm_scope.
Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Section J.
Variable J : nat -> astate -> Prop.
Variable b0 : rbound.
Variable k : nat.
Variable N : Z.
Hypothesis J_malloc : forall j A n tr r A', (j <= k)%nat -> 0 <= n <= N -> WF A -> J j A ->
  cpath (malloc n A) tr (r, A') -> WF A' -> J (S j) A'.
Hypothesis J_free : forall j A p n tr u A', WF A -> In (p, n) (user_blocks A) -> J j A ->
  cpath (free (Some p) A) tr (u, A') -> WF A' -> J j A'.
Hypothesis ROOM : room (rb_iterB N k b0) N.
Lemma side_okRB_genJi : forall evs j A, sizes_leRB N evs -> noRe evs -> (j + nmalR evs <= S k)%nat ->
WF A -> J j A -> res_ok A (rb_iterB N j b0) ->
side_okRB A evs (fun A' => WF A' /\ J (j + nmalR evs)%nat A' /\ res_ok A' (rb_iterB N (j + nmalR evs) b0)).
Proof.
induction evs as [|ev evs IH]; intros j A HS HNR Hj HW HJ HR.
- cbn. rewrite Nat.add_0_r. auto.
- pose proof (sizes_leRB_tl _ _ _ HS) as HS'. assert (HNR' : noRe evs) by (intros p0 n0 Hi; apply (HNR p0 n0); right; exact Hi).
  destruct HS as [HSz HSr].
  assert (HRm : forall n, 0 <= n <= N -> (j <= k)%nat -> room (rb_iterB N j b0) n).
  { intros n Hn Hjk. apply (room_mono _ (rb_iterB N k b0) n N); [apply rb_iterB_le; lia | exact Hn | exact ROOM]. }
  assert (Step : forall n A', 0 <= n <= N -> res_ok A' (rb_malloc (rb_iterB N j b0) n) -> res_ok A' (rb_iterB N (S j) b0)).
  { intros n A' Hn H. eapply res_ok_mono; [apply (rb_malloc_le_stepB _ n N Hn) | exact H]. }
  destruct ev as [n|p| |p n|n].
  + cbn [nmalR] in Hj |- *.
    assert (Hn : 0 <= n <= N) by (apply (proj1 HSz); left; reflexivity).
    specialize (HRm n Hn ltac:(lia)).
    pose proof (room_size n _ HRm) as [Ho Hn62].
    split; [exact (malloc_ok04_res A _ n HW HR HRm)|].
    split; [apply malloc_safe; [exact HW | lia]|].
    split; [apply malloc_reqs_ok; [exact HW | lia]|].
    split; [exact Ho|]. split; [exact Hn62|].
    intros tr r A' Hp HW'.
    pose proof (Step n A' Hn (malloc_cpath_res A _ n tr r A' HW HR HRm Hp)) as HR'.
    replace (j + S (nmalR evs))%nat with (S j + nmalR evs)%nat by lia.
    apply IH; [exact HS' | exact HNR' | lia | exact HW' | exact (J_malloc j A n tr r A' ltac:(lia) Hn HW HJ Hp HW') | exact HR'].
  + cbn [nmalR] in Hj |- *. intros n Hin.
    split; [apply gtree_free_any|].
    split; [eapply free_safe; [exact HW | exact Hin]|].
    split; [eapply free_reqs_ok; [exact HW | exact Hin]|].
    split; [eapply free_ok04_res; [eapply free_reqs_ok; [exact HW | exact Hin] | exact HR]|].
    intros tr u A' Hp HW'.
    apply IH; [exact HS' | exact HNR' | lia | exact HW' | exact (J_free j A p n tr u A' HW Hin HJ Hp HW') |].
    eapply free_cpath_keep; [exact HW | exact Hin | exact HR | exact Hp].
  + cbn [nmalR] in Hj |- *. split; [apply gtree_free_any|].
    apply IH; [exact HS' | exact HNR' | lia | exact HW | exact HJ | exact HR].
  + exfalso. apply (HNR p n). left. reflexivity.
  + cbn [nmalR] in Hj |- *.
    assert (Hn : 0 <= n <= N) by (apply (proj2 (proj2 HSz)); left; reflexivity).
    specialize (HRm n Hn ltac:(lia)).
    pose proof (room_size n _ HRm) as [_ Hn62].
    cbn [realloc].
    split; [exact (malloc_ok04_res A _ n HW HR HRm)|].
    split; [apply malloc_safe; [exact HW | lia]|].
    split; [exact Hn62|].
    intros tr r A' Hp HW'.
    pose proof (Step n A' Hn (malloc_cpath_res A _ n tr r A' HW HR HRm Hp)) as HR'.
    replace (j + S (nmalR evs))%nat with (S j + nmalR evs)%nat by lia.
    apply IH; [exact HS' | exact HNR' | lia | exact HW' | exact (J_malloc j A n tr r A' ltac:(lia) Hn HW HJ Hp HW') | exact HR'].
Qed.
End J.

Lemma ub_len_malloc A n tr r A' : WF A -> 0 <= n -> cpath (malloc n A) tr (r, A') ->
  (length (user_blocks A') <= S (length (user_blocks A)))%nat.
Proof.
intros HW Hn Hp. pose proof (malloc_blocks A n tr r A' HW Hn (cpath_yields _ _ _ Hp)) as H.
destruct r as [q|].
- destruct H as (l1 & l2 & E1 & E2 & _). rewrite E1, E2, !length_app. cbn [length]. lia.
- rewrite H. lia.
Qed.
Lemma ub_len_free A p n tr u A' : WF A -> In (p, n) (user_blocks A) -> cpath (free (Some p) A) tr (u, A') ->
  (length (user_blocks A') <= length (user_blocks A))%nat.
Proof.
intros HW Hin Hp. destruct u. destruct (free_blocks A p n tr A' HW Hin (cpath_yields _ _ _ Hp)) as (l1 & l2 & E1 & E2).
rewrite E1, E2, !length_app. cbn [length]. lia.
Qed.

Section loop.
Variable KB : astate -> Prop.
Variable H : list (sptr * Z).
Variable bH : rbound.
Variable k : nat.
Variable N : Z.
(* KB_malloc is needed only within an iteration: at most |H| + k live blocks before the call, size <= N. *)
Hypothesis KB_malloc : forall A n tr r A', 0 <= n <= N -> WF A -> EMP A -> KB A ->
  (length (user_blocks A) <= length H + k)%nat ->
  cpath (malloc n A) tr (r, A') -> WF A' -> KB A'.
Hypothesis KB_free : forall A p n tr u A', WF A -> In (p, n) (user_blocks A) -> EMP A -> KB A ->
  (length (user_blocks A) <= length H + S k)%nat ->
  cpath (free (Some p) A) tr (u, A') -> WF A' -> KB A'.
Hypothesis head_bound : forall A, WF A -> EMP A -> KB A -> user_blocks A = H -> res_ok A bH.
Theorem RIloop_iter1 : forall evs A, RIloop KB H A -> room (rb_iterB N k bH) N -> sizes_leRB N evs -> noRe evs -> (nmalR evs <= S k)%nat ->
side_okRB A evs (fun A' => WF A' /\ (EMP A' /\ KB A') /\ res_ok A' (rb_iterB N (S k) bH)).
Proof.
intros evs A (HW & HE & HK & HU) ROOM HS HNR Hk.
assert (G : forall evs A (F F' : astate -> Prop), (forall s, F s -> F' s) -> side_okRB A evs F -> side_okRB A evs F').
{ clear. induction evs as [|[n|p| |p n|n] evs IH]; intros A F F' HF H; cbn in H |- *.
  - apply HF, H.
  - destruct H as (H1 & H2 & H3 & H4 & H5 & H6). repeat (split; [assumption|]). intros tr r A' Hp HW'. eapply IH; [exact HF | exact (H6 tr r A' Hp HW')].
  - intros n Hin. destruct (H n Hin) as (H1 & H2 & H3 & H4 & H6). repeat (split; [assumption|]). intros tr u A' Hp HW'. eapply IH; [exact HF | exact (H6 tr u A' Hp HW')].
  - destruct H as [H1 H2]. split; [exact H1|]. eapply IH; [exact HF | exact H2].
  - intros nold Hin. destruct (H nold Hin) as (H1 & H2 & H3 & H6). repeat (split; [assumption|]). intros tr r A' Hp HW'. eapply IH; [exact HF | exact (H6 tr r A' Hp HW')].
  - destruct H as (H1 & H2 & H3 & H6). repeat (split; [assumption|]). intros tr r A' Hp HW'. eapply IH; [exact HF | exact (H6 tr r A' Hp HW')]. }
set (J := fun (j : nat) (A : astate) => EMP A /\ KB A /\ (length (user_blocks A) <= length H + j)%nat /\ (j <= S k)%nat).
eapply G; [|apply (side_okRB_genJi J bH k N) with (j := O);
  [ | | exact ROOM | exact HS | exact HNR | lia | exact HW | | exact (head_bound A HW HE HK HU) ]].
- intros s (HW' & (HE' & HK' & _) & HR'). split; [exact HW'|]. split; [split; assumption|].
  eapply res_ok_mono; [apply rb_iterB_le; exact Hk | exact HR'].
- intros j A0 n tr r A' Hj Hn HW0 (HE0 & HK0 & HL0 & _) Hp HW'. unfold J.
  pose proof (ub_len_malloc A0 n tr r A' HW0 (proj1 Hn) Hp). split; [exact (EMP_malloc A0 n tr r A' HE0 Hp)|].
  split; [exact (KB_malloc A0 n tr r A' Hn HW0 HE0 HK0 ltac:(lia) Hp HW')|]. lia.
- intros j A0 p n tr u A' HW0 Hin (HE0 & HK0 & HL0 & Hj) Hp HW'. unfold J. pose proof (ub_len_free A0 p n tr u A' HW0 Hin Hp).
  split; [exact (free_EMP A0 p n tr u A' HW0 Hin HE0 Hp HW')|].
  split; [exact (KB_free A0 p n tr u A' HW0 Hin HE0 HK0 ltac:(lia) Hp HW')|]. lia.
- unfold J. rewrite HU. split; [exact HE|]. split; [exact HK|]. lia.
Qed.
End loop.
End a.
Print Assumptions RIloop_iter1.

(* Allocator balance, part 2: a loop-head resource invariant whose bound does not depend on the iteration count.
   RIloop H A: WF, EMP (Bal2), a further structural invariant KB, and the head's live block list H.
   At every head the bound bH is recomputed from the structure (hypothesis head_bound), so one iteration is charged
   only its own allocations (rb_iterB N k bH), never the iterations before it.
   Proved here: the run lemma carrying any invariant J preserved by the calls; EMP's malloc and realloc(NULL)
   cases (Bal2); EMP at the allocator's initial state.  Left as hypotheses (named, not axioms): EMP across free,
   KB across the calls, and head_bound. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0g YO0q YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResA ReaAllocRealloc ReaAllocReallocOK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require ReaW02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaRes RnBig1 Bal2.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Local Open Scope mm_scope.
Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.

Lemma EMP_init : EMP init_state.
Proof. intros q1 a1 q2 a2 L1. unfold lookup_used in L1. cbn in L1. discriminate. Qed.
Lemma EMP_malloc A n tr r A' : EMP A -> cpath (malloc n A) tr (r, A') -> EMP A'.
Proof. intros HE Hp. exact (malloc_cpath_EMP n A tr r A' HE Hp). Qed.
Lemma EMP_realloc_null A n tr r A' : EMP A -> cpath (realloc None n A) tr (r, A') -> EMP A'.
Proof. intros HE Hp. cbn [realloc] in Hp. exact (malloc_cpath_EMP n A tr r A' HE Hp). Qed.

(** * Runs that carry an invariant J *)
Section J.
Variable J : astate -> Prop.
Hypothesis J_malloc : forall A n tr r A', WF A -> J A -> cpath (malloc n A) tr (r, A') -> WF A' -> J A'.
Hypothesis J_free : forall A p n tr u A', WF A -> In (p, n) (user_blocks A) -> J A ->
  cpath (free (Some p) A) tr (u, A') -> WF A' -> J A'.
Hypothesis J_realloc : forall A p nold n tr r A', WF A -> In (p, nold) (user_blocks A) -> J A ->
  cpath (realloc (Some p) n A) tr (r, A') -> WF A' -> J A'.

Variable b0 : rbound.
Variable k : nat.
Variable N : Z.
Hypothesis ROOM : room (rb_iterB N k b0) N.

Lemma side_okRB_genJ : forall evs j A, sizes_leRB N evs -> (j + nmalR evs <= S k)%nat ->
WF A -> J A -> res_ok A (rb_iterB N j b0) ->
side_okRB A evs (fun A' => WF A' /\ J A' /\ res_ok A' (rb_iterB N (j + nmalR evs) b0)).
Proof.
induction evs as [|ev evs IH]; intros j A HS Hj HW HJ HR.
- cbn. rewrite Nat.add_0_r. auto.
- pose proof (sizes_leRB_tl _ _ _ HS) as HS'.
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
    apply IH; [exact HS' | lia | exact HW' | exact (J_malloc A n tr r A' HW HJ Hp HW') | exact HR'].
  + cbn [nmalR] in Hj |- *. intros n Hin.
    split; [apply gtree_free_any|].
    split; [eapply free_safe; [exact HW | exact Hin]|].
    split; [eapply free_reqs_ok; [exact HW | exact Hin]|].
    split; [eapply free_ok04_res; [eapply free_reqs_ok; [exact HW | exact Hin] | exact HR]|].
    intros tr u A' Hp HW'.
    apply IH; [exact HS' | lia | exact HW' | exact (J_free A p n tr u A' HW Hin HJ Hp HW') |].
    eapply free_cpath_keep; [exact HW | exact Hin | exact HR | exact Hp].
  + cbn [nmalR] in Hj |- *. split; [apply gtree_free_any|].
    apply IH; [exact HS' | lia | exact HW | exact HJ | exact HR].
  + cbn [nmalR] in Hj |- *. intros nold Hin.
    assert (Hn : 0 <= n <= N) by (apply (proj1 (proj2 HSz)) with p; left; reflexivity).
    assert (Hlt : n < MMAP_THRESHOLD) by (apply (HSr p n); left; reflexivity).
    specialize (HRm n Hn ltac:(lia)).
    split; [exact (realloc_ok04_res A _ p nold n HW Hin HR HRm Hlt)|].
    split; [apply (ReaW02.realloc_safe_p_ok A p nold n HW Hin); unfold MMAP_THRESHOLD in Hlt; lia|].
    split; [lia|].
    intros tr r A' Hp HW'.
    pose proof (Step n A' Hn (realloc_cpath_res A _ p nold n tr r A' HW Hin HR HRm Hlt Hp)) as HR'.
    replace (j + S (nmalR evs))%nat with (S j + nmalR evs)%nat by lia.
    apply IH; [exact HS' | lia | exact HW' | exact (J_realloc A p nold n tr r A' HW Hin HJ Hp HW') | exact HR'].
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
    apply IH; [exact HS' | lia | exact HW' | exact (J_malloc A n tr r A' HW HJ Hp HW') | exact HR'].
Qed.
End J.

(** * The loop-head invariant *)
Section loop.
Variable KB : astate -> Prop.            (* further structure the bound needs (see the report) *)
Variable H : list (sptr * Z).            (* the live blocks at the loop head *)
Variable bH : rbound.                    (* the head bound, fixed for the whole loop *)
Variable k : nat.                        (* an iteration makes at most k+1 allocations *)
Variable N : Z.                          (* of at most N bytes each *)
Hypothesis free_EMP : forall A p n tr u A', WF A -> In (p, n) (user_blocks A) -> EMP A ->
  cpath (free (Some p) A) tr (u, A') -> WF A' -> EMP A'.
Hypothesis realloc_EMP : forall A p nold n tr r A', WF A -> In (p, nold) (user_blocks A) -> EMP A ->
  cpath (realloc (Some p) n A) tr (r, A') -> WF A' -> EMP A'.
Hypothesis KB_malloc : forall A n tr r A', WF A -> EMP A -> KB A -> cpath (malloc n A) tr (r, A') -> WF A' -> KB A'.
Hypothesis KB_free : forall A p n tr u A', WF A -> In (p, n) (user_blocks A) -> EMP A -> KB A ->
  cpath (free (Some p) A) tr (u, A') -> WF A' -> KB A'.
Hypothesis KB_realloc : forall A p nold n tr r A', WF A -> In (p, nold) (user_blocks A) -> EMP A -> KB A ->
  cpath (realloc (Some p) n A) tr (r, A') -> WF A' -> KB A'.
Hypothesis head_bound : forall A, WF A -> EMP A -> KB A -> user_blocks A = H -> res_ok A bH.

Definition RIloop (A : astate) : Prop := WF A /\ EMP A /\ KB A /\ user_blocks A = H.

(** One iteration: from RIloop at the head, every call of the iteration's events (at most k+1 allocations of at
    most N bytes) meets its side conditions; the state it ends in keeps WF, EMP and KB, and the iteration's own
    charge is within rb_iterB N (S k) bH.  The bound at the next head is bH again, by head_bound, whatever the
    number of iterations before. *)
Theorem RIloop_iter : forall evs A, RIloop A -> room (rb_iterB N k bH) N -> sizes_leRB N evs -> (nmalR evs <= S k)%nat ->
side_okRB A evs (fun A' => WF A' /\ (EMP A' /\ KB A') /\ res_ok A' (rb_iterB N (S k) bH)).
Proof.
intros evs A (HW & HE & HK & HU) ROOM HS Hk.
assert (G : forall evs A (F F' : astate -> Prop), (forall s, F s -> F' s) -> side_okRB A evs F -> side_okRB A evs F').
{ clear. induction evs as [|[n|p| |p n|n] evs IH]; intros A F F' HF H; cbn in H |- *.
  - apply HF, H.
  - destruct H as (H1 & H2 & H3 & H4 & H5 & H6). repeat (split; [assumption|]). intros tr r A' Hp HW'. eapply IH; [exact HF | exact (H6 tr r A' Hp HW')].
  - intros n Hin. destruct (H n Hin) as (H1 & H2 & H3 & H4 & H6). repeat (split; [assumption|]). intros tr u A' Hp HW'. eapply IH; [exact HF | exact (H6 tr u A' Hp HW')].
  - destruct H as [H1 H2]. split; [exact H1|]. eapply IH; [exact HF | exact H2].
  - intros nold Hin. destruct (H nold Hin) as (H1 & H2 & H3 & H6). repeat (split; [assumption|]). intros tr r A' Hp HW'. eapply IH; [exact HF | exact (H6 tr r A' Hp HW')].
  - destruct H as (H1 & H2 & H3 & H6). repeat (split; [assumption|]). intros tr r A' Hp HW'. eapply IH; [exact HF | exact (H6 tr r A' Hp HW')]. }
eapply G; [|apply (side_okRB_genJ (fun A => EMP A /\ KB A)) with (j := O) (b0 := bH) (k := k) (N := N);
  [ | | | exact ROOM | exact HS | lia | exact HW | split; assumption | exact (head_bound A HW HE HK HU) ]].
- intros s (HW' & HJ' & HR'). split; [exact HW'|]. split; [exact HJ'|].
  eapply res_ok_mono; [apply rb_iterB_le; exact Hk | exact HR'].
- intros A0 n tr r A' HW0 [HE0 HK0] Hp HW'. split; [exact (EMP_malloc A0 n tr r A' HE0 Hp) | exact (KB_malloc A0 n tr r A' HW0 HE0 HK0 Hp HW')].
- intros A0 p n tr u A' HW0 Hin [HE0 HK0] Hp HW'. split; [exact (free_EMP A0 p n tr u A' HW0 Hin HE0 Hp HW') | exact (KB_free A0 p n tr u A' HW0 Hin HE0 HK0 Hp HW')].
- intros A0 p nold n tr r A' HW0 Hin [HE0 HK0] Hp HW'. split; [exact (realloc_EMP A0 p nold n tr r A' HW0 Hin HE0 Hp HW') | exact (KB_realloc A0 p nold n tr r A' HW0 Hin HE0 HK0 Hp HW')].
Qed.

(** The back edge: the iteration's end state is the next head's RIloop once its live blocks are H again. *)
Corollary RIloop_back A' : WF A' -> EMP A' -> KB A' -> user_blocks A' = H -> RIloop A'.
Proof. intros; unfold RIloop; auto. Qed.
Corollary RIloop_res A : RIloop A -> res_ok A bH.
Proof. intros (HW & HE & HK & HU). exact (head_bound A HW HE HK HU). Qed.
End loop.
End a.
Print Assumptions Bal2.E_malloc.
Print Assumptions RIloop_iter.

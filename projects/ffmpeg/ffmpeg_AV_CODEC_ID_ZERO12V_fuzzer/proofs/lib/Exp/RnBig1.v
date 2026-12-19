(* ReaRes.side_okR with realloc(NULL, n) for any size: side_okRB's AReallocNull n asks 0 <= n < 2^62 in place of
   n < MMAP_THRESHOLD, which is what RnBig0.realloc_null_site04_big takes.  The mmap path's cost is already in the
   kit's accounting: rb_malloc b n charges mdelta n = page_round (n + IB + UNIT) bytes for n >= MMAP_THRESHOLD
   (YO0n/YO0o), and room b n bounds one request by MG_REQ.  A run whose allocations are all at most N bytes is
   charged rb_stepB N per allocation: MAXD N = max MMAX (page_round (N + IB + UNIT)) bytes, one map, 65 metas,
   two brk pages.  realloc of a live block (ARealloc) keeps its small-size bound. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0g YO0q YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0h YO0w YO0s YO11 YO15 YO12 YO0z YO14 YO0u YO0v YO0t.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResA.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaAllocRealloc ReaAllocReallocOK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require ReaW02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaRes.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Local Open Scope mm_scope.
Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.

Definition MAXD (N : Z) : Z := Z.max MMAX (page_round (N + IB + UNIT)).
Definition rb_stepB (N : Z) (b : rbound) : rbound :=
RB (rb_bytes b + MAXD N) (rb_cnt b + 1) (rb_hand b + 65) (rb_brk b + 2 * PGSZ).
Fixpoint rb_iterB (N : Z) (k : nat) (b : rbound) : rbound :=
match k with O => b | S k' => rb_stepB N (rb_iterB N k' b) end.

Lemma MAXD_nonneg N : 0 <= MAXD N.
Proof. unfold MAXD, MMAX. lia. Qed.
Lemma rb_le_stepB N b : rb_le b (rb_stepB N b).
Proof. pose proof (MAXD_nonneg N). unfold rb_le, rb_stepB, PGSZ. cbn. lia. Qed.
Lemma rb_iterB_le N i j b : (i <= j)%nat -> rb_le (rb_iterB N i b) (rb_iterB N j b).
Proof.
intros H. induction H as [|j H IH]; [apply rb_le_refl|].
eapply rb_le_trans; [exact IH | apply rb_le_stepB].
Qed.
Lemma mdelta_le_MAXD n N : 0 <= n <= N -> mdelta n <= MAXD N.
Proof.
intros Hn. unfold mdelta, MAXD. destruct (MMAP_THRESHOLD <=? n); [|lia].
pose proof (page_round_mono (n + IB + UNIT) (N + IB + UNIT) ltac:(lia)). lia.
Qed.
Lemma rb_malloc_le_stepB b n N : 0 <= n <= N -> rb_le (rb_malloc b n) (rb_stepB N b).
Proof. intros Hn. pose proof (mdelta_le_MAXD n N Hn). unfold rb_le, rb_malloc, rb_stepB. cbn. lia. Qed.
(* The small-size bound is the case N < MMAP_THRESHOLD. *)
Lemma rb_iterB_small N k b : N < MMAP_THRESHOLD -> rb_iterB N k b = rb_iter k b.
Proof.
intros HN. induction k as [|k IH]; [reflexivity|]. cbn [rb_iterB rb_iter]. rewrite IH.
unfold rb_stepB, rb_step, MAXD. f_equal.
assert (H : page_round (N + IB + UNIT) <= MMAX); [|lia].
unfold page_round, PGSZ, MMAP_THRESHOLD, IB, UNIT, MMAX in *.
pose proof (Z.mul_div_le (N + 4 + 16 + 4096 - 1) 4096 ltac:(lia)). lia.
Qed.

Fixpoint side_okRB (A : astate) (evs : list aevR) (Fin : astate -> Prop) : Prop :=
match evs with
| [] => Fin A
| RMalloc n :: e =>
    ok04 mgrant (malloc n A) /\ safe (malloc n A) /\ reqs_ok (malloc n A) /\
    size_overflows n = false /\ 0 <= n < 2 ^ 62 /\
    (forall tr r A', cpath (malloc n A) tr (r, A') -> WF A' -> side_okRB A' e Fin)
| RFree p :: e =>
    forall n, In (p, n) (user_blocks A) ->
    gtree mgrant (free (Some p) A) /\ safe (free (Some p) A) /\ reqs_ok (free (Some p) A) /\
    ok04 mgrant (free (Some p) A) /\
    (forall tr u A', cpath (free (Some p) A) tr (u, A') -> WF A' -> side_okRB A' e Fin)
| RFreeNull :: e => gtree mgrant (free None A) /\ side_okRB A e Fin
| ARealloc p n :: e =>
    forall nold, In (p, nold) (user_blocks A) ->
    ok04 mgrant (realloc (Some p) n A) /\ safe (realloc (Some p) n A) /\ 0 <= n < MMAP_THRESHOLD /\
    (forall tr r A', cpath (realloc (Some p) n A) tr (r, A') -> WF A' -> side_okRB A' e Fin)
| AReallocNull n :: e =>
    ok04 mgrant (realloc None n A) /\ safe (realloc None n A) /\ 0 <= n < 2 ^ 62 /\
    (forall tr r A', cpath (realloc None n A) tr (r, A') -> WF A' -> side_okRB A' e Fin)
end.

(* Every side_okR obligation is a side_okRB one. *)
Lemma side_okR_B : forall evs A Fin, side_okR A evs Fin -> side_okRB A evs Fin.
Proof.
induction evs as [|[n|p| |p n|n] evs IH]; intros A Fin H; cbn in H |- *.
- exact H.
- destruct H as (H1 & H2 & H3 & H4 & H5 & H6). repeat (split; [assumption|]). intros tr r A' Hp HW'. apply IH, (H6 tr r A' Hp HW').
- intros n Hin. destruct (H n Hin) as (H1 & H2 & H3 & H4 & H6). repeat (split; [assumption|]). intros tr u A' Hp HW'. apply IH, (H6 tr u A' Hp HW').
- destruct H as [H1 H2]. split; [exact H1|]. apply IH, H2.
- intros nold Hin. destruct (H nold Hin) as (H1 & H2 & H3 & H6). repeat (split; [assumption|]). intros tr r A' Hp HW'. apply IH, (H6 tr r A' Hp HW').
- destruct H as (H1 & H2 & H3 & H6). split; [exact H1|]. split; [exact H2|]. split; [unfold MMAP_THRESHOLD in H3; lia|].
  intros tr r A' Hp HW'. apply IH, (H6 tr r A' Hp HW').
Qed.

Definition sizes_leRB (N : Z) (evs : list aevR) : Prop :=
sizes_leR N evs /\ (forall p n, In (ARealloc p n) evs -> n < MMAP_THRESHOLD).
Lemma sizes_leRB_tl N ev evs : sizes_leRB N (ev :: evs) -> sizes_leRB N evs.
Proof. intros [H1 H2]. split; [exact (sizes_leR_tl _ _ _ H1) | intros p n Hin; apply (H2 p n); right; exact Hin]. Qed.

Section run.
Variable b0 : rbound.
Variable k : nat.
Variable N : Z.
Hypothesis ROOM : room (rb_iterB N k b0) N.

Lemma side_okRB_gen : forall evs j A, sizes_leRB N evs -> (j + nmalR evs <= S k)%nat ->
WF A -> res_ok A (rb_iterB N j b0) ->
side_okRB A evs (fun A' => res_ok A' (rb_iterB N (j + nmalR evs) b0)).
Proof.
induction evs as [|ev evs IH]; intros j A HS Hj HW HR.
- cbn. rewrite Nat.add_0_r. exact HR.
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
    apply IH; [exact HS' | lia | exact HW' | exact HR'].
  + cbn [nmalR] in Hj |- *. intros n Hin.
    split; [apply gtree_free_any|].
    split; [eapply free_safe; [exact HW | exact Hin]|].
    split; [eapply free_reqs_ok; [exact HW | exact Hin]|].
    split; [eapply free_ok04_res; [eapply free_reqs_ok; [exact HW | exact Hin] | exact HR]|].
    intros tr u A' Hp HW'.
    apply IH; [exact HS' | lia | exact HW' |].
    eapply free_cpath_keep; [exact HW | exact Hin | exact HR | exact Hp].
  + cbn [nmalR] in Hj |- *. split; [apply gtree_free_any|].
    apply IH; [exact HS' | lia | exact HW | exact HR].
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
    apply IH; [exact HS' | lia | exact HW' | exact HR'].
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
    apply IH; [exact HS' | lia | exact HW' | exact HR'].
Qed.

(** From the entry's res_ok, every call of a run with at most k+1 allocations or reallocations of at most N bytes
    (N may exceed MMAP_THRESHOLD; room bounds it by MG_REQ) meets its side conditions, and the run ends within
    rb_iterB N (S k) b0. *)
Theorem side_okRB_run : forall evs A, sizes_leRB N evs -> (nmalR evs <= S k)%nat ->
WF A -> res_ok A b0 -> side_okRB A evs (fun A' => res_ok A' (rb_iterB N (S k) b0)).
Proof.
intros evs A HS Hk HW HR.
assert (G : forall evs A (F F' : astate -> Prop), (forall s, F s -> F' s) -> side_okRB A evs F -> side_okRB A evs F').
{ clear. induction evs as [|[n|p| |p n|n] evs IH]; intros A F F' HF H; cbn in H |- *.
  - apply HF, H.
  - destruct H as (H1 & H2 & H3 & H4 & H5 & H6). repeat (split; [assumption|]). intros tr r A' Hp HW'. eapply IH; [exact HF | exact (H6 tr r A' Hp HW')].
  - intros n Hin. destruct (H n Hin) as (H1 & H2 & H3 & H4 & H6). repeat (split; [assumption|]). intros tr u A' Hp HW'. eapply IH; [exact HF | exact (H6 tr u A' Hp HW')].
  - destruct H as [H1 H2]. split; [exact H1|]. eapply IH; [exact HF | exact H2].
  - intros nold Hin. destruct (H nold Hin) as (H1 & H2 & H3 & H6). repeat (split; [assumption|]). intros tr r A' Hp HW'. eapply IH; [exact HF | exact (H6 tr r A' Hp HW')].
  - destruct H as (H1 & H2 & H3 & H6). repeat (split; [assumption|]). intros tr r A' Hp HW'. eapply IH; [exact HF | exact (H6 tr r A' Hp HW')]. }
eapply G; [|apply (side_okRB_gen evs 0 A HS ltac:(lia) HW HR)].
intros s Hs. eapply res_ok_mono; [apply rb_iterB_le; exact Hk | exact Hs].
Qed.
End run.

(* The single largest realloc(NULL, n) that room allows: one request is at most MG_REQ bytes. *)
Lemma room_cap b n : room b n -> n <= MG_REQ - IB - UNIT.
Proof.
intros (_ & _ & _ & _ & R4). pose proof (page_round_bounds (n + IB + UNIT)).
unfold MG_REQ, IB, UNIT in *. destruct (Z_le_gt_dec 0 (n + 4 + 16)); [specialize (H ltac:(lia)); lia | lia].
Qed.
End a.
Print Assumptions side_okRB_run.
Print Assumptions side_okR_B.

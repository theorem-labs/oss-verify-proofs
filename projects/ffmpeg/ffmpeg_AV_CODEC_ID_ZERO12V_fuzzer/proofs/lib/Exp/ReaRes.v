(* ResA's side conditions for a run of allocator events, extended with realloc: ARealloc p n (realloc of a live
   block) and AReallocNull n (realloc(NULL, n), which is malloc n).  A realloc of a small size costs one allocation
   step (rb_step), as malloc does: by ra_cases (ReaAllocRealloc.v) it either resizes in place (the regions, hence
   map_bytes / map_count / brk_bytes and hand, are unchanged), or is malloc n followed by free p; the big-block
   mremap cases need MMAP_THRESHOLD <= n.  ok04 for realloc is ReaAllocReallocOK.realloc_ok04, fed from res_ok and
   room as malloc's is (res_room). *)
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
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Local Open Scope mm_scope.
Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.

Lemma cpath_rpath {A} (t : itree astate A) tr a : cpath t tr a -> rpath canswer t tr a.
Proof.
  revert tr. induction t as [a' | q sn k IH | f]; intros [|[q' z] tr] H; cbn in *; try exact H; try contradiction.
  destruct H as (E & Hz & H). split; [exact E|]. split; [exact Hz | apply IH; exact H].
Qed.
Lemma rpath_cpath {A} (t : itree astate A) tr a : rpath canswer t tr a -> cpath t tr a.
Proof.
  revert tr. induction t as [a' | q sn k IH | f]; intros [|[q' z] tr] H; cbn in *; try exact H; try contradiction.
  destruct H as (E & Hz & H). split; [exact E|]. split; [exact Hz | apply IH; exact H].
Qed.

(** The budget facts realloc needs, from res_ok and room. *)
Lemma realloc_req_small n : 0 <= n < MMAP_THRESHOLD -> page_round (n + IB + UNIT) + PGSZ <= MG_REQ.
Proof.
  intros Hn. pose proof (page_round_bounds (n + IB + UNIT) ltac:(unfold IB, UNIT; lia)) as [_ H].
  unfold MMAP_THRESHOLD, IB, UNIT, PGSZ, MG_REQ in *. lia.
Qed.
Lemma realloc_ok04_res A b p k n : WF A -> In (p, k) (user_blocks A) -> res_ok A b -> room b n ->
  n < MMAP_THRESHOLD -> ok04 mgrant (realloc (Some p) n A).
Proof.
  intros HW Hin HR HRm Hlt. pose proof (room_size n b HRm) as [_ Hn].
  apply (realloc_ok04 A p k n HW Hin (proj1 HR) Hn (res_room A b n HR HRm)).
  apply realloc_req_small. lia.
Qed.
Lemma res_ok_upd_meta A b g x : res_ok A b -> res_ok (upd_meta g x A) b.
Proof. intros H. exact H. Qed.

(** Leaves on every path (cpath): realloc of a small size lands within rb_malloc. *)
Lemma realloc_cpath_res A b p k n tr r A' : WF A -> In (p, k) (user_blocks A) -> res_ok A b -> room b n ->
  n < MMAP_THRESHOLD -> cpath (realloc (Some p) n A) tr (r, A') -> res_ok A' (rb_malloc b n).
Proof.
  intros HW Hin HR HRm Hlt Hp. pose proof (room_size n b HRm) as [Ho Hn].
  assert (Hle : rb_le b (rb_malloc b n)) by (unfold rb_le, rb_malloc; cbn; pose proof (mdelta_nonneg n ltac:(lia)); unfold PGSZ; lia).
  destruct (ra_cases canswer A p k n tr r A' HW Hin (cpath_rpath _ _ _ Hp))
    as [[-> ->] | (g & am & i & fr & Hu & Hi & Hfr & Hk & En & Ep & C)];
    [exact (res_ok_mono _ _ _ Hle HR)|].
  destruct C as [(Hc & -> & ->) | [(Hsc & Hbig & Hml & -> & ->) | [(Hsc & Hbig & Hne & -> & ->) | (tr' & Hm)]]].
  - exact (res_ok_mono _ _ _ Hle (res_ok_upd_meta A b g _ HR)).
  - exfalso. lia.
  - exfalso. lia.
  - destruct (ra_move canswer p n A tr' r A' Hm) as (tr1 & q & s1 & H1 & Hq).
    pose proof (rpath_cpath _ _ _ H1) as C1.
    pose proof (malloc_cpath_res A b n tr1 q s1 HW HR HRm C1) as HR1.
    destruct q as [q|].
    + destruct Hq as (_ & tr2 & H2).
      pose proof (malloc_wf A n tr1 (Some q) s1 HW (proj1 Hn) (cpath_yields _ _ _ C1)) as HW1.
      destruct (malloc_blocks A n tr1 (Some q) s1 HW (proj1 Hn) (cpath_yields _ _ _ C1)) as (l1 & l2 & E1 & E2 & _).
      exact (free_cpath_keep s1 _ p k tr2 tt A' HW1 (in_after_malloc A s1 l1 l2 q n (p, k) E1 E2 Hin) HR1
        (rpath_cpath _ _ _ H2)).
    + destruct Hq as (_ & ->). exact HR1.
Qed.
Lemma realloc_wf_cpath A p k n tr r A' : WF A -> In (p, k) (user_blocks A) -> 0 <= n ->
  cpath (realloc (Some p) n A) tr (r, A') -> WF A'.
Proof. intros HW Hin Hn Hp. exact (realloc_wf A p k n tr r A' HW Hin Hn (cpath_yields _ _ _ Hp)). Qed.

(** * A run with realloc. *)
Inductive aevR := RMalloc (n : Z) | RFree (p : sptr) | RFreeNull | ARealloc (p : sptr) (n : Z) | AReallocNull (n : Z).
Fixpoint nmalR (evs : list aevR) : nat :=
match evs with
| [] => O
| RMalloc _ :: e | ARealloc _ _ :: e | AReallocNull _ :: e => S (nmalR e)
| _ :: e => nmalR e
end.
Definition sizes_leR (N : Z) (evs : list aevR) : Prop :=
(forall n, In (RMalloc n) evs -> 0 <= n <= N) /\ (forall p n, In (ARealloc p n) evs -> 0 <= n <= N) /\
(forall n, In (AReallocNull n) evs -> 0 <= n <= N).
Lemma sizes_leR_tl N ev evs : sizes_leR N (ev :: evs) -> sizes_leR N evs.
Proof. intros (H1 & H2 & H3). split; [|split]; intros; [apply H1 | eapply H2 | apply H3]; right; eassumption. Qed.

(** What every call needs: malloc and free as in ResA.side_ok; realloc(p, n) needs, for the live block p, the ok04
    tree (realloc_site04), safety and the size bound; realloc(NULL, n) needs malloc's. *)
Fixpoint side_okR (A : astate) (evs : list aevR) (Fin : astate -> Prop) : Prop :=
match evs with
| [] => Fin A
| RMalloc n :: e =>
    ok04 mgrant (malloc n A) /\ safe (malloc n A) /\ reqs_ok (malloc n A) /\
    size_overflows n = false /\ 0 <= n < 2 ^ 62 /\
    (forall tr r A', cpath (malloc n A) tr (r, A') -> WF A' -> side_okR A' e Fin)
| RFree p :: e =>
    forall n, In (p, n) (user_blocks A) ->
    gtree mgrant (free (Some p) A) /\ safe (free (Some p) A) /\ reqs_ok (free (Some p) A) /\
    ok04 mgrant (free (Some p) A) /\
    (forall tr u A', cpath (free (Some p) A) tr (u, A') -> WF A' -> side_okR A' e Fin)
| RFreeNull :: e => gtree mgrant (free None A) /\ side_okR A e Fin
| ARealloc p n :: e =>
    forall nold, In (p, nold) (user_blocks A) ->
    ok04 mgrant (realloc (Some p) n A) /\ safe (realloc (Some p) n A) /\ 0 <= n < MMAP_THRESHOLD /\
    (forall tr r A', cpath (realloc (Some p) n A) tr (r, A') -> WF A' -> side_okR A' e Fin)
| AReallocNull n :: e =>
    ok04 mgrant (realloc None n A) /\ safe (realloc None n A) /\ 0 <= n < MMAP_THRESHOLD /\
    (forall tr r A', cpath (realloc None n A) tr (r, A') -> WF A' -> side_okR A' e Fin)
end.

Section run.
Variable b0 : rbound.
Variable k : nat.
Variable N : Z.
Hypothesis HN : N < MMAP_THRESHOLD.
Hypothesis ROOM : room (rb_iter k b0) N.

Lemma side_okR_gen : forall evs j A, sizes_leR N evs -> (j + nmalR evs <= S k)%nat ->
WF A -> res_ok A (rb_iter j b0) ->
side_okR A evs (fun A' => res_ok A' (rb_iter (j + nmalR evs) b0)).
Proof.
induction evs as [|ev evs IH]; intros j A HS Hj HW HR.
- cbn. rewrite Nat.add_0_r. exact HR.
- pose proof (sizes_leR_tl _ _ _ HS) as HS'.
  assert (HRm : forall n, 0 <= n <= N -> (j <= k)%nat -> room (rb_iter j b0) n).
  { intros n Hn Hjk. apply (room_mono _ (rb_iter k b0) n N); [apply rb_iter_le; lia | exact Hn | exact ROOM]. }
  destruct ev as [n|p| |p n|n].
  + cbn [nmalR] in Hj |- *.
    assert (Hn : 0 <= n <= N) by (apply (proj1 HS); left; reflexivity).
    specialize (HRm n Hn ltac:(lia)).
    pose proof (room_size n _ HRm) as [Ho Hn62].
    split; [exact (malloc_ok04_res A _ n HW HR HRm)|].
    split; [apply malloc_safe; [exact HW | lia]|].
    split; [apply malloc_reqs_ok; [exact HW | lia]|].
    split; [exact Ho|]. split; [exact Hn62|].
    intros tr r A' Hp HW'.
    pose proof (malloc_cpath_res A _ n tr r A' HW HR HRm Hp) as HR'.
    rewrite rb_malloc_small in HR' by lia. change (rb_step (rb_iter j b0)) with (rb_iter (S j) b0) in HR'.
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
    assert (Hn : 0 <= n <= N) by (apply (proj1 (proj2 HS)) with p; left; reflexivity).
    specialize (HRm n Hn ltac:(lia)).
    split; [exact (realloc_ok04_res A _ p nold n HW Hin HR HRm ltac:(lia))|].
    split; [apply (ReaW02.realloc_safe_p_ok A p nold n HW Hin); unfold MMAP_THRESHOLD in HN; lia|].
    split; [lia|].
    intros tr r A' Hp HW'.
    pose proof (realloc_cpath_res A _ p nold n tr r A' HW Hin HR HRm ltac:(lia) Hp) as HR'.
    rewrite rb_malloc_small in HR' by lia. change (rb_step (rb_iter j b0)) with (rb_iter (S j) b0) in HR'.
    replace (j + S (nmalR evs))%nat with (S j + nmalR evs)%nat by lia.
    apply IH; [exact HS' | lia | exact HW' | exact HR'].
  + cbn [nmalR] in Hj |- *.
    assert (Hn : 0 <= n <= N) by (apply (proj2 (proj2 HS)); left; reflexivity).
    specialize (HRm n Hn ltac:(lia)).
    cbn [realloc].
    split; [exact (malloc_ok04_res A _ n HW HR HRm)|].
    split; [apply malloc_safe; [exact HW | lia]|].
    split; [lia|].
    intros tr r A' Hp HW'.
    pose proof (malloc_cpath_res A _ n tr r A' HW HR HRm Hp) as HR'.
    rewrite rb_malloc_small in HR' by lia. change (rb_step (rb_iter j b0)) with (rb_iter (S j) b0) in HR'.
    replace (j + S (nmalR evs))%nat with (S j + nmalR evs)%nat by lia.
    apply IH; [exact HS' | lia | exact HW' | exact HR'].
Qed.

(** From the entry's res_ok, every call of a run with at most k+1 allocations or reallocations of at most N bytes
    meets its side conditions, and the run ends within rb_iter (S k) b0. *)
Theorem side_okR_run : forall evs A, sizes_leR N evs -> (nmalR evs <= S k)%nat ->
WF A -> res_ok A b0 -> side_okR A evs (fun A' => res_ok A' (rb_iter (S k) b0)).
Proof.
intros evs A HS Hk HW HR.
assert (G : forall evs A (F F' : astate -> Prop), (forall s, F s -> F' s) -> side_okR A evs F -> side_okR A evs F').
{ clear. induction evs as [|[n|p| |p n|n] evs IH]; intros A F F' HF H; cbn in H |- *.
  - apply HF, H.
  - destruct H as (H1 & H2 & H3 & H4 & H5 & H6). repeat (split; [assumption|]). intros tr r A' Hp HW'. eapply IH; [exact HF | exact (H6 tr r A' Hp HW')].
  - intros n Hin. destruct (H n Hin) as (H1 & H2 & H3 & H4 & H6). repeat (split; [assumption|]). intros tr u A' Hp HW'. eapply IH; [exact HF | exact (H6 tr u A' Hp HW')].
  - destruct H as [H1 H2]. split; [exact H1|]. eapply IH; [exact HF | exact H2].
  - intros nold Hin. destruct (H nold Hin) as (H1 & H2 & H3 & H6). repeat (split; [assumption|]). intros tr r A' Hp HW'. eapply IH; [exact HF | exact (H6 tr r A' Hp HW')].
  - destruct H as (H1 & H2 & H3 & H6). repeat (split; [assumption|]). intros tr r A' Hp HW'. eapply IH; [exact HF | exact (H6 tr r A' Hp HW')]. }
eapply G; [|apply (side_okR_gen evs 0 A HS ltac:(lia) HW HR)].
intros s Hs. eapply res_ok_mono; [apply rb_iter_le; exact Hk | exact Hs].
Qed.
End run.
End a.
Print Assumptions side_okR_run.

From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import SmallMapBudget.
(* DrvB, the resource part: a per-state allocator invariant in place of DrvL's allocation budget.
   RK A g := WF A /\ EMP A /\ KB hmax Lm A /\ |user_blocks A| <= Ub + g, where g is the length of the driver's ghost
   heap and Ub counts the blocks the driver does not track (live at its entry).
   - RK_malloc / RK_rnull / RK_free: every call the driver makes keeps RK, and malloc/realloc(NULL) meet ok04, as
     long as the ghost heap has at most Mg entries before the call (so |user_blocks| <= M := Ub + Mg).  The bound
     comes from the structure at the call (Bal7a.struct_res), not from the allocations before it, so a loop costs
     nothing: a loop head needs only RK again at its back edge, which gs = gsI gives.
   - RK_init: RK at the allocator's initial state; startup_KB: a start-up run of at most k+1 allocations from
     init_state meets side_okRB and ends in WF /\ EMP /\ KB (Bal7j.RIloop_iter_KB with H = []). *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0g YO0q YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResA ReaAllocRealloc ReaAllocReallocOK ReaRes RnBig1 Bal2 Bal3 Bal4a Bal5c Bal6b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Bal7a Bal7b Bal7i Bal7j.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.

Section k.
Variables (hmax Lm sb : Z) (N : Z) (Ub Mg : nat).

Definition RK (A : astate) (g : nat) : Prop :=
  WF A /\ EMP A /\ KB hmax Lm A /\ small_maps A /\ (length (user_blocks A) <= Ub + g)%nat.

Hypothesis HLm : 2 ^ 20 <= Lm.
Hypothesis HLN : page_round (N + IB + UNIT) <= Lm.
Hypothesis Hsb : 0 <= sb.
Hypothesis Hsbh : hmax < 101 * (2 ^ (sb + 1) - 2 - sb).
Hypothesis Hhmax : Z.of_nat (64 * (S (Ub + Mg) + 48) + 130) <= hmax.
Hypothesis ROOMK : room (SmallMapBudget.bnd_small (Ub + Mg) hmax Lm sb) N.

Lemma RK_res : forall A g, RK A g -> (g <= Mg)%nat -> res_ok A (SmallMapBudget.bnd_small (Ub + Mg) hmax Lm sb).
Proof. intros A g (HW & HE & HK & HSM & Hl) Hg. apply struct_res_small; try assumption; lia. Qed.

Theorem RK_malloc : forall A g n, RK A g -> (g <= Mg)%nat -> 0 <= n <= N ->
  ok04 mgrant (malloc n A) /\
  (forall tr q A', cpath (malloc n A) tr (Some q, A') -> WF A' ->
     (exists b1 b2, user_blocks A' = b1 ++ (q, n) :: b2 /\ user_blocks A = b1 ++ b2) -> RK A' (S g)).
Proof.
intros A g n HR Hg Hn. pose proof (RK_res A g HR Hg) as Hres. destruct HR as (HW & HE & HK & HSM & Hl).
split.
- apply (malloc_ok04_res A _ n HW Hres). apply (room_mono _ _ n N (rb_le_refl _) Hn ROOMK).
- intros tr q A' Hp HW' (b1 & b2 & E1 & E2). split; [exact HW'|]. split; [exact (EMP_malloc A n tr _ A' HE Hp)|].
  pose proof (KB_malloc_small hmax Lm sb (Ub + Mg) N HLm HLN Hsb Hsbh Hhmax ROOMK A n tr _ A' Hn HW HE HK HSM ltac:(lia) Hp HW') as [HKP HSMP].
  split; [exact HKP|]. split; [exact HSMP|].
  rewrite E1. rewrite E2 in Hl. rewrite length_app in *. cbn [length]. lia.
Qed.

Theorem RK_rnull : forall A g n, RK A g -> (g <= Mg)%nat -> 0 <= n <= N ->
  ok04 mgrant (realloc None n A) /\
  (forall tr q A', cpath (realloc None n A) tr (Some q, A') -> WF A' ->
     (exists b1 b2, user_blocks A' = b1 ++ (q, n) :: b2 /\ user_blocks A = b1 ++ b2) -> RK A' (S g)).
Proof. intros A g n HR Hg Hn. cbn [realloc]. exact (RK_malloc A g n HR Hg Hn). Qed.

End k.

Theorem RK_free hmax Lm Ub : forall A g p n tr u A', RK hmax Lm Ub A g -> In (p, n) (user_blocks A) ->
  cpath (free (Some p) A) tr (u, A') -> WF A' ->
  (exists b1 b2, user_blocks A = b1 ++ (p, n) :: b2 /\ user_blocks A' = b1 ++ b2) -> RK hmax Lm Ub A' (pred g).
Proof.
intros A g p n tr u A' (HW & HE & HK & HSM & Hl) Hin Hp HW' (b1 & b2 & E1 & E2).
split; [exact HW'|]. split; [exact (free_EMP A p n tr u A' HW Hin HE Hp HW')|].
split; [exact (KB_free_thm hmax Lm A p n tr u A' HW Hin HE HK Hp HW')|].
split; [exact (leaves_cpath _ _ _ _ (free_small_maps p A HW HSM) Hp)|].
rewrite E2. rewrite E1 in Hl. rewrite length_app in *. cbn [length] in Hl. lia.
Qed.

Lemma RK_mono hmax Lm Ub g g' A : (g <= g')%nat -> RK hmax Lm Ub A g -> RK hmax Lm Ub A g'.
Proof. intros Hg (HW & HE & HK & HSM & Hl). split; [exact HW|]. split; [exact HE|]. split; [exact HK|]. split; [exact HSM|]. lia. Qed.

(** * The initial state *)
Lemma KB_init hmax Lm : 0 <= hmax -> KB hmax Lm init_state.
Proof.
intros Hh.
assert (NU : forall g am, ~ usedX [] init_state g am) by (intros g am H; unfold usedX, MTX, MT in H; cbn in H; discriminate).
split; [exact II_init|]. split; [unfold hand, nareas, METAS_PER_AREA; cbn; lia|].
split; [unfold HK, hand, nareas, METAS_PER_AREA; cbn; lia|].
split; [intros q; unfold MT; cbn; discriminate|].
split; [intros g a i Hu; exfalso; exact (NU g a Hu)|].
split; intros k rg Hr; unfold region_of in Hr; cbn in Hr; destruct k; discriminate.
Qed.

Lemma RK_init hmax Lm Ub : 0 <= hmax -> RK hmax Lm Ub init_state 0.
Proof.
intros Hh. split; [exact wf_init|]. split; [exact EMP_init|]. split; [exact (KB_init hmax Lm Hh)|]. split; [exact small_maps_init|]. cbn. lia.
Qed.

(** A start-up run from init_state (at most k+1 allocations of at most N bytes, no realloc of a live block): every
    call meets its side conditions and the run ends in WF /\ EMP /\ KB, i.e. in RK with Ub = its live blocks. *)
Theorem startup_KB hmax Lm sb (k : nat) (N : Z) :
  2 ^ 20 <= Lm -> page_round (N + IB + UNIT) <= Lm -> 0 <= sb -> hmax < 101 * (2 ^ (sb + 1) - 2 - sb) ->
  Z.of_nat (64 * (S k + 48) + 130) <= hmax -> room (bnd k hmax Lm sb) N -> room (rb_iterB N k (bnd 0 hmax Lm sb)) N ->
  forall evs, sizes_leRB N evs -> noRe evs -> (nmalR evs <= S k)%nat ->
  side_okRB init_state evs (fun A' => WF A' /\ EMP A' /\ KB hmax Lm A').
Proof.
intros HLm HLN Hsb Hsbh Hhm R1 R2 evs HS HN Hk.
assert (G : forall evs A (F F' : astate -> Prop), (forall s, F s -> F' s) -> side_okRB A evs F -> side_okRB A evs F').
{ clear. induction evs as [|[n|p| |p n|n] evs IH]; intros A F F' HF H; cbn in H |- *.
  - apply HF, H.
  - destruct H as (H1 & H2 & H3 & H4 & H5 & H6). repeat (split; [assumption|]). intros tr r A' Hp HW'. eapply IH; [exact HF | exact (H6 tr r A' Hp HW')].
  - intros n Hin. destruct (H n Hin) as (H1 & H2 & H3 & H4 & H6). repeat (split; [assumption|]). intros tr u A' Hp HW'. eapply IH; [exact HF | exact (H6 tr u A' Hp HW')].
  - destruct H as [H1 H2]. split; [exact H1|]. eapply IH; [exact HF | exact H2].
  - intros nold Hin. destruct (H nold Hin) as (H1 & H2 & H3 & H6). repeat (split; [assumption|]). intros tr r A' Hp HW'. eapply IH; [exact HF | exact (H6 tr r A' Hp HW')].
  - destruct H as (H1 & H2 & H3 & H6). repeat (split; [assumption|]). intros tr r A' Hp HW'. eapply IH; [exact HF | exact (H6 tr r A' Hp HW')]. }
eapply G; [|apply (RIloop_iter_KB hmax Lm sb [] k N HLm HLN Hsb Hsbh Hhm R1 evs init_state); try assumption].
- intros s (HW & (HE & HK) & _). auto.
- split; [exact wf_init|]. split; [exact EMP_init|]. split; [apply KB_init; lia|]. reflexivity.
Qed.
End a.
Print Assumptions RK_malloc.
Print Assumptions RK_free.
Print Assumptions RK_init.
Print Assumptions startup_KB.

(* Loop-stable allocator budget, part 9: KB across malloc, for the states an iteration reaches. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0g YO0h YO0w YO0s YO11 YO15 YO12 YO0z YO14 YO0u YO0q YO0v YO0t YO0y YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResA Bal2 Bal3 Bal6b Bal7a Bal7c Bal7e Bal7h.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Local Open Scope mm_scope.
Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.

(** KB after a step that satisfies REL [] c Lb, with Lb <= Lm. *)
Lemma KB_REL_struct hmax Lm c Lb A A' : Lb <= Lm -> WF A -> KB hmax Lm A -> REL [] c Lb A A' ->
  HK A' /\ NR A' /\ GF A' /\ MO A' /\ RL Lm A'.
Proof.
intros HLb HW (HII & Hh & HHK & HNR & HG & HM & HR) (P1 & P2 & P3 & P4 & P5 & _).
split; [unfold HK in *; lia|].
split; [intros q Hq; destruct (P5 q Hq) as [E|[]]; exact (HNR q E)|].
split.
{ intros g a' i Hu Hi F. destruct (P2 g a' i Hu Hi F) as [(a & Ha & Fa) | HC]; [|exact HC].
  destruct (P1 g a Ha) as (a2 & Ha2 & G). pose proof (usedX_fun _ _ _ _ _ Ha2 Hu) as <-.
  destruct (HG g a i Ha ltac:(destruct G as (_ & _ & _ & E); lia) Fa) as (c0 & ac & Hc & Mc & Ec).
  destruct (P1 c0 ac Hc) as (ac' & Hc' & (G1 & G2 & _)). exists c0, ac'. split; [exact Hc'|]. split; [congruence|].
  rewrite G1, Ec. symmetry. apply slot_start_geom. exact G. }
split.
{ intros k rg' E L K. destruct (P3 k rg' E L K) as [(rg & E1 & L1 & K1 & _) | (Ho & _)]; [|exact Ho].
  destruct (HM k rg E1 L1 K1) as (g & a & Ha & Hml & Hp). destruct (P1 g a Ha) as (a' & Ha' & (G1 & G2 & _)).
  exists g, a'. split; [exact Ha'|]. split; congruence. }
intros k rg' E L K. destruct (P3 k rg' E L K) as [(rg & E1 & L1 & K1 & N1) | (_ & N)]; [|lia].
pose proof (HR k rg E1 L1 K1). lia.
Qed.

Section m.
Variables (hmax Lm sb : Z) (M : nat) (N : Z).
Hypothesis HLm : 2 ^ 20 <= Lm.
Hypothesis HLN : page_round (N + IB + UNIT) <= Lm.
Hypothesis Hsb : 0 <= sb.
Hypothesis Hsbh : hmax < 101 * (2 ^ (sb + 1) - 2 - sb).
Hypothesis Hhmax : Z.of_nat (64 * (S M + 48) + 130) <= hmax.
Hypothesis ROOMK : room (bnd M hmax Lm sb) N.

Theorem KB_malloc_thm : forall A n tr r A', 0 <= n <= N -> WF A -> EMP A -> KB hmax Lm A ->
  (length (user_blocks A) <= M)%nat -> cpath (malloc n A) tr (r, A') -> WF A' -> KB hmax Lm A'.
Proof.
intros A n tr r A' Hn HW HE HK Hub Hp HW'.
assert (HNR0 : NRX [] A) by (intros q Hq; destruct HK as (_ & _ & _ & HNR & _); exfalso; exact (HNR q Hq)).
assert (Lnb : MMAP_THRESHOLD <= n -> page_round (n + IB + UNIT) <= Lm).
{ intros _. pose proof (page_round_mono (n + IB + UNIT) (N + IB + UNIT) ltac:(lia)). lia. }
pose proof (itok_leaves _ _ (malloc_spec7 Lm U0 A n (malloc_post7 Lm U0 A n) HLm Lnb HW HNR0 (proj1 Hn) (fun r H => H))) as HL.
destruct (leaves_cpath _ _ _ _ HL Hp) as [_ HREL]. cbn [snd] in HREL.
pose proof (KB_REL_struct hmax Lm 130 Lm A A' ltac:(lia) HW HK HREL) as (HK' & HNR' & HG' & HM' & HR').
pose proof (struct_res hmax Lm sb M A Hsb Hsbh ltac:(lia) HW HE HK Hub) as HRes.
pose proof (malloc_cpath_res A _ n tr r A' HW HRes (room_mono _ _ n N (rb_le_refl _) Hn ROOMK) Hp) as (HII' & _).
pose proof (ub_len_malloc A n tr r A' HW (proj1 Hn) Hp) as Hub'.
pose proof (EMP_malloc A n tr r A' HE Hp) as HE'.
split; [exact HII'|]. split; [|split; [exact HK' | split; [exact HNR' | split; [exact HG' | split; [exact HM' | exact HR']]]]].
destruct HREL as (_ & _ & _ & _ & _ & L & HLc & _ & Hgrow).
destruct Hgrow as [Hle|Hall]; [destruct HK as (_ & Hh & _); lia|].
pose proof (hand_used_bound A' L HK' (proj1 (inv_keys HW')) (fun q Hq => match Hall q Hq with or_introl F => match F with end | or_intror H => H end)) as Hb.
pose proof (used_bound A' (S M) HW' HE' HG' ltac:(lia)) as Hu. lia.
Qed.
End m.
End a.
Print Assumptions KB_malloc_thm.

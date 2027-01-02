(* Loop-stable allocator budget, part 10: RIloop_iter1 (Bal6b) with KB := KB hmax Lm, its three premises discharged;
   only numeric side conditions remain, checked here for |H| = 16..20, k = 4 and two payload bounds N. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0g YO0q YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResA ReaAllocRealloc ReaAllocReallocOK ReaRes RnBig1 Bal2 Bal3 Bal4a Bal5c Bal6b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Bal7a Bal7b Bal7i.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.

Theorem RIloop_iter_KB hmax Lm sb (H : list (sptr * Z)) (k : nat) (N : Z) :
  2 ^ 20 <= Lm -> page_round (N + IB + UNIT) <= Lm -> 0 <= sb -> hmax < 101 * (2 ^ (sb + 1) - 2 - sb) ->
  Z.of_nat (64 * (S (length H + k) + 48) + 130) <= hmax -> room (bnd (length H + k) hmax Lm sb) N ->
  forall evs A, RIloop (KB hmax Lm) H A -> room (rb_iterB N k (bnd (length H) hmax Lm sb)) N ->
  sizes_leRB N evs -> noRe evs -> (nmalR evs <= S k)%nat ->
  side_okRB A evs (fun A' => WF A' /\ (EMP A' /\ KB hmax Lm A') /\ res_ok A' (rb_iterB N (S k) (bnd (length H) hmax Lm sb))).
Proof.
intros HLm HLN Hsb Hsbh Hhmax ROOMK.
apply (RIloop_iter1 (KB hmax Lm) H (bnd (length H) hmax Lm sb) k N).
- intros A n tr r A' Hn HW HE HK Hl Hp HW'.
  exact (KB_malloc_thm hmax Lm sb (length H + k) N HLm HLN Hsb Hsbh Hhmax ROOMK A n tr r A' Hn HW HE HK Hl Hp HW').
- intros A p n tr u A' HW Hin HE HK _ Hp HW'. exact (KB_free_thm hmax Lm A p n tr u A' HW Hin HE HK Hp HW').
- apply head_bound_KB; [exact Hsb | exact Hsbh | lia].
Qed.

(** The numeric side conditions for hmax = 5000, sb = 6, k = 4 and |H| = 16..20. *)
Definition hm : Z := 5000.
Lemma side_ok (L : nat) (N Lm : Z) : (16 <= L <= 20)%nat -> (N = 2 ^ 20 - 20 /\ Lm = 2 ^ 20) \/ (N = 2 ^ 24 - 20 /\ Lm = 2 ^ 24) ->
  2 ^ 20 <= Lm /\ page_round (N + IB + UNIT) <= Lm /\ 0 <= 6 /\ hm < 101 * (2 ^ (6 + 1) - 2 - 6) /\
  Z.of_nat (64 * (S (L + 4) + 48) + 130) <= hm /\ room (bnd (L + 4) hm Lm 6) N /\ room (rb_iterB N 4 (bnd L hm Lm 6)) N.
Proof.
intros HL HN.
assert (E : L = 16%nat \/ L = 17%nat \/ L = 18%nat \/ L = 19%nat \/ L = 20%nat) by lia.
destruct HN as [ [ -> -> ] | [ -> -> ] ];
destruct E as [ -> | [ -> | [ -> | [ -> | -> ] ] ] ];
unfold room, bnd, brkb, rb_iterB, rb_stepB, MAXD, shcap, page_round, hm, MG_LIVE, MG_SLOTS, MG_REQ, MMAX, PGSZ, IB, UNIT, METAS_PER_AREA;
cbn; lia.
Qed.
End a.
Print Assumptions RIloop_iter_KB.
Print Assumptions side_ok.

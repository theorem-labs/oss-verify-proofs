(* SPDX-License-Identifier: MIT *)
(* zero12v-pipe3 SCRATCH (B155 link 3; PLAYBOOK rule 9): ported from runs/aura2-walks2-root/theories/Composition/Aura2FullSkel.v by the installed
   retarget_decoder_next.py --add (tag Aura2=ZERO12V; literal decisions runs/zero12v-pipe3/port/a2-z12-decisions2.json) and
   runs/zero12v-pipe3/scripts/fix_names.py (AURA2 rule-table modules -> Codec.Rule.Z12Check / Z12Inst; a2_ -> z12_).  Run
   names 'zero12v-skel*', 'zero12v-walks*', 'zero12v-entry*' in the comments below are AURA2's runs (aura2-...), renamed by
   the tag pass; AURA2 job / certificate names in comments describe AURA2's data, not ZERO12V's. *)
(* Layer D (composition).  ZERO12V-SKEL3 SCRATCH (runs/zero12v-skel3, job zero12v-skel3, B109 link 3, 2026-11-27; PLAYBOOK
   rule 9: built in a scratch root, unreviewed, not a checked result).
   ZERO12VFullSkel: the open-failure classes and the open-class tail over named walk verdicts, and the top theorem
   restated over every input class, with the length ranges split by the coverage lemma (ZERO12VCoverage, brought from
   runs/zero12v-walks3-root).
     - Open-failure classes (CLJR OpenFail/ClassDims, ClassBpcs and CljrClassPremises.dims/bpcs_covered_of_verdicts,
       cljr_P_openfail_*_of_verdicts): first and later entry verdicts with NO heads (the entries end in the failed-open
       return), for the main range 1025..268435449 and the tail 268435450..268435455, through
       ZERO12VRangeClasses.zero12v_contract_from_range_entriesK (the CLJR range theorem ported in link 1) at Mh = 30;
       class truth from ZERO12VClassEnv.open_fails_conds / bpcs_conditions (CLJR's, ported).  CLJR joins the main range
       and the tail with large_range_join; here the join uses ZERO12VCoverage.zero12v_dims_split / zero12v_bpcs_split.
     - Open-class tail (CLJR OpenTail/TailFinal): first and later tail entries with three held heads, the same range
       theorem as the positive class (ZERO12VSkel.z12_skel_pos) at lo = 268435450, hi = 268435455, Mh = 45, class truth
       from PositiveFacts.positive_entry_truth.
   Every verdict is a premise (native-first: kernel verdicts pending); certificates, heads and stop lists are
   quantified parameters, not bound here to the named jobs' files (see runs/zero12v-skel3/STATUS-draft.md for the job
   each premise is meant for and its certificate hash). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP09 YP0l YM05 YK14 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvUDefs DrvWDefs DrvPDefs DrvJ2Defs DrvJ2LDefs DrvJCDefs DrvJCGDefs DrvLRDefs DrvBDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ZERO12VNetStart.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer Require Statements.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Import ZERO12VTop ZERO12VClasses ZERO12VOpenCond ZERO12VSkel ZERO12VShortSkel ZERO12VCoverage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.Open.ZERO12VRangeClasses OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.Open.PositiveFacts.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.WalkData.ZERO12VClassData OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VClassEnv OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VHarnessFacts OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2EntOk.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Export Z12WalkDefs.
Import ListNotations. Open Scope Z_scope.

Section Image.
Context `{image : NativeRunImage}.

(* the harness precondition bounds the payload length (as in ZERO12VRangeClasses) *)
Lemma z12_pre_len_lt : forall (Q : Z -> list byte -> Prop),
  (forall n pl, n < 2 ^ 28 -> Q n pl -> zero12v_contract_nl_onQ RIa BdA (fun n' pl' => n' = n /\ pl' = pl /\ Q n pl)) ->
  zero12v_contract_nl_onQ RIa BdA Q.
Proof.
intros Q H rc fx L A regs mem md p n pl b K HQ Hpre.
assert (R : n < 2 ^ 28).
{ destruct Hpre as [[HP _] _]. destruct HP as [_ [_ [_ [_ [HR _]]]]]. exact HR. }
exact (H n pl R HQ rc fx L A regs mem md p n pl b K (conj eq_refl (conj eq_refl HQ)) Hpre).
Qed.

(* main range and tail joined by the coverage lemma's split (CLJR: large_range_join) *)
Lemma z12_join_main_tail : forall (Q : Z -> list byte -> Prop),
  (forall n pl, n < 2 ^ 28 -> Q n pl -> exactly_one2 (R_main n) (R_tail n)) ->
  zero12v_contract_nl_onQ RIa BdA (fun n pl => Q n pl /\ R_main n) ->
  zero12v_contract_nl_onQ RIa BdA (fun n pl => Q n pl /\ R_tail n) ->
  zero12v_contract_nl_onQ RIa BdA Q.
Proof.
intros Q S M T. apply z12_pre_len_lt. intros n pl R HQ.
destruct (proj1 (S n pl R HQ)) as [Hm|Ht].
- intros rc fx L A regs mem md p n' pl' b K [E1 [E2 _]]. subst n' pl'. exact (M rc fx L A regs mem md p n pl b K (conj HQ Hm)).
- intros rc fx L A regs mem md p n' pl' b K [E1 [E2 _]]. subst n' pl'. exact (T rc fx L A regs mem md p n pl b K (conj HQ Ht)).
Qed.

(* an entry pair without heads (failed-open classes): CLJR cljr_contract_from_entries with HS = [] *)
Lemma z12_noheads_range : forall (Q : Z -> list byte -> Prop) lo hi cs (xsE : list Z) (cf cl : certC),
  1025 <= lo -> hi <= 2 ^ 28 ->
  (forall n pl, Q n pl -> lo <= n <= hi) ->
  (forall regs fregs v40 v41 v43 pl p, Q (Z.of_nat (length pl)) pl ->
     OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VHarnessFacts.conditions_hold (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2EntOk.l_envJ regs fregs v40 v41 v43 pl p) cs) ->
  entry_onA xsE [] cf (first_startA lo hi cs) -> entry_onA xsE [] cl (later_startA lo hi cs) ->
  sideA z12_Mg_entry cf [] -> sideA z12_Mg_entry cl [] ->
  zero12v_contract_nl_onQ RIa BdA Q.
Proof.
intros Q lo hi cs xsE cf cl Hlo Hhi R C VF VL SF SL.
apply (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.Open.ZERO12VRangeClasses.zero12v_contract_from_range_entriesK Q lo hi cs [] cf cl xsE xsE 30
  ltac:(clear; lia) z12_room30).
- intros n pl _ _ HQ. split; [exact (R n pl HQ)|]. right. split; assumption.
- exact C.
- exact VF.
- exact VL.
- exact SF.
- exact SL.
- intros i P k g H. destruct i; discriminate H.
Qed.
End Image.


(** Dimensions over max_pixels (C_openfail_dims): main range and tail entries. *)
Section Dims.
Variables (xsD xsDT : list Z) (df dl dtf dtl : certC).
Hypothesis VD_first : forall image : NativeRunImage, entry_onA xsD [] df (first_startA 1025 268435449 z12_dims_cs).
Hypothesis VD_later : forall image : NativeRunImage, entry_onA xsD [] dl (later_startA 1025 268435449 z12_dims_cs).
Hypothesis VDT_first : forall image : NativeRunImage, entry_onA xsDT [] dtf (first_startA z12_tail_lo z12_tail_hi z12_dims_cs).
Hypothesis VDT_later : forall image : NativeRunImage, entry_onA xsDT [] dtl (later_startA z12_tail_lo z12_tail_hi z12_dims_cs).
Hypothesis SD_first : sideA z12_Mg_entry df []. Hypothesis SD_later : sideA z12_Mg_entry dl [].
Hypothesis SDT_first : sideA z12_Mg_entry dtf []. Hypothesis SDT_later : sideA z12_Mg_entry dtl [].
Theorem zero12v_dims_main : forall image : NativeRunImage,
  @zero12v_contract_nl_onQ image RIa BdA (fun n pl => C_openfail_dims n pl /\ R_main n).
Proof.
intros image. apply (z12_noheads_range _ 1025 268435449 z12_dims_cs xsD df dl ltac:(clear; lia) ltac:(clear; lia)).
- intros n pl [_ Hr]. exact Hr.
- intros regs fregs v40 v41 v43 pl p [HC _]. exact (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VClassEnv.open_fails_conds regs fregs v40 v41 v43 pl p HC).
- exact (VD_first image). - exact (VD_later image). - exact SD_first. - exact SD_later.
Qed.
Theorem zero12v_dims_tail : forall image : NativeRunImage,
  @zero12v_contract_nl_onQ image RIa BdA (fun n pl => C_openfail_dims n pl /\ R_tail n).
Proof.
intros image. apply (z12_noheads_range _ z12_tail_lo z12_tail_hi z12_dims_cs xsDT dtf dtl ltac:(unfold z12_tail_lo; clear; lia) ltac:(unfold z12_tail_hi; clear; lia)).
- intros n pl [_ Hr]. exact Hr.
- intros regs fregs v40 v41 v43 pl p [HC _]. exact (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VClassEnv.open_fails_conds regs fregs v40 v41 v43 pl p HC).
- exact (VDT_first image). - exact (VDT_later image). - exact SDT_first. - exact SDT_later.
Qed.
Theorem zero12v_P_openfail_dims_of_verdicts : zero12v_P_openfail_dims.
Proof.
intros image. apply z12_join_main_tail.
- intros n pl R H. exact (zero12v_dims_split n pl R H).
- exact (zero12v_dims_main image).
- exact (zero12v_dims_tail image).
Qed.
End Dims.

(** Negative bits per component (C_openfail_bpcs): main range and tail entries. *)
Section Bpcs.
Variables (xsB xsBT : list Z) (bf bl btf btl : certC).
Hypothesis VB_first : forall image : NativeRunImage, entry_onA xsB [] bf (first_startA 1025 268435449 z12_bpcs_cs).
Hypothesis VB_later : forall image : NativeRunImage, entry_onA xsB [] bl (later_startA 1025 268435449 z12_bpcs_cs).
Hypothesis VBT_first : forall image : NativeRunImage, entry_onA xsBT [] btf (first_startA z12_tail_lo z12_tail_hi z12_bpcs_cs).
Hypothesis VBT_later : forall image : NativeRunImage, entry_onA xsBT [] btl (later_startA z12_tail_lo z12_tail_hi z12_bpcs_cs).
Hypothesis SB_first : sideA z12_Mg_entry bf []. Hypothesis SB_later : sideA z12_Mg_entry bl [].
Hypothesis SBT_first : sideA z12_Mg_entry btf []. Hypothesis SBT_later : sideA z12_Mg_entry btl [].
Lemma z12_bpcs_truth : forall (image : NativeRunImage) (R : Z -> Prop) regs fregs v40 v41 v43 pl p,
  (fun n pl => C_openfail_bpcs n pl /\ R n) (Z.of_nat (length pl)) pl ->
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VHarnessFacts.conditions_hold (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2EntOk.l_envJ regs fregs v40 v41 v43 pl p) z12_bpcs_cs.
Proof.
intros image R regs fregs v40 v41 v43 pl p [[Hn [HN _]] _].
exact (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VClassEnv.bpcs_conditions regs fregs v40 v41 v43 pl p Hn HN).
Qed.
Theorem zero12v_bpcs_main : forall image : NativeRunImage,
  @zero12v_contract_nl_onQ image RIa BdA (fun n pl => C_openfail_bpcs n pl /\ R_main n).
Proof.
intros image. apply (z12_noheads_range _ 1025 268435449 z12_bpcs_cs xsB bf bl ltac:(clear; lia) ltac:(clear; lia)).
- intros n pl [_ Hr]. exact Hr.
- exact (z12_bpcs_truth image R_main).
- exact (VB_first image). - exact (VB_later image). - exact SB_first. - exact SB_later.
Qed.
Theorem zero12v_bpcs_tail : forall image : NativeRunImage,
  @zero12v_contract_nl_onQ image RIa BdA (fun n pl => C_openfail_bpcs n pl /\ R_tail n).
Proof.
intros image. apply (z12_noheads_range _ z12_tail_lo z12_tail_hi z12_bpcs_cs xsBT btf btl ltac:(unfold z12_tail_lo; clear; lia) ltac:(unfold z12_tail_hi; clear; lia)).
- intros n pl [_ Hr]. exact Hr.
- exact (z12_bpcs_truth image R_tail).
- exact (VBT_first image). - exact (VBT_later image). - exact SBT_first. - exact SBT_later.
Qed.
Theorem zero12v_P_openfail_bpcs_of_verdicts : zero12v_P_openfail_bpcs.
Proof.
intros image. apply z12_join_main_tail.
- intros n pl R H. exact (zero12v_bpcs_split n pl R H).
- exact (zero12v_bpcs_main image).
- exact (zero12v_bpcs_tail image).
Qed.
End Bpcs.

(** The open-class tail (open_tail: C_open and 268435450 <= n <= 268435455): tail entries plus three held heads,
    exactly the positive class's shape (ZERO12VSkel.z12_skel_pos) on the tail interval. *)
Section OpenTail.
Variables (xsTE xsTH : list Z) (HT : list walk_head) (tf tl : certC).
Variables (T0 T1 T2 : sstate) (j0 j1 j2 : nat) (h0 h1 h2 : list (nat * sv)) (t0 t1 t2 : certC).
Hypothesis TAIL_EQ : HT = [(T0, j0, h0); (T1, j1, h1); (T2, j2, h2)].
Hypothesis TAIL_K : (KLR <= j0)%nat /\ (KLR <= j1)%nat /\ (KLR <= j2)%nat.
Hypothesis VT_first : forall image : NativeRunImage, entry_onA xsTE HT tf (first_startA z12_tail_lo z12_tail_hi z12_pos_cs).
Hypothesis VT_later : forall image : NativeRunImage, entry_onA xsTE HT tl (later_startA z12_tail_lo z12_tail_hi z12_pos_cs).
Hypothesis VT_held0 : forall image : NativeRunImage, z12_walk_on xsTH z12_Mg_held [] t0 T0 j0 h0.
Hypothesis VT_held1 : forall image : NativeRunImage, z12_walk_on xsTH z12_Mg_held [] t1 T1 j1 h1.
Hypothesis VT_held2 : forall image : NativeRunImage, z12_walk_on xsTH z12_Mg_held [] t2 T2 j2 h2.
Hypothesis ST_first : sideA z12_Mg_entry tf []. Hypothesis ST_later : sideA z12_Mg_entry tl [].
Hypothesis ST_held0 : sideA z12_Mg_held t0 h0. Hypothesis ST_held1 : sideA z12_Mg_held t1 h1.
Hypothesis ST_held2 : sideA z12_Mg_held t2 h2.
Theorem zero12v_open_tail_of_verdicts : forall image : NativeRunImage, @zero12v_contract_nl_onQ image RIa BdA open_tail.
Proof.
intros image.
apply (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.Open.ZERO12VRangeClasses.zero12v_contract_from_range_entriesK image open_tail z12_tail_lo z12_tail_hi
  z12_pos_cs HT tf tl xsTE xsTH 45 ltac:(clear; lia) z12_room45).
- intros n pl _ _ [_ R]. split; [exact R|]. right. unfold z12_tail_lo, z12_tail_hi. clear. split; lia.
- intros regs fregs v40 v41 v43 pl p [Q _]. exact (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.Open.PositiveFacts.positive_entry_truth regs fregs v40 v41 v43 pl p Q).
- exact (VT_first image).
- exact (VT_later image).
- exact ST_first.
- exact ST_later.
- intros i P k g H. rewrite TAIL_EQ in H.
  destruct i as [|[|[|i]]]; cbn [nth_error] in H; [| | |destruct i; cbn in H; discriminate H];
    injection H as <- <- <-; (split; [clear - TAIL_K; lia|]).
  + exists t0. split; [exact (VT_held0 image)|exact ST_held0].
  + exists t1. split; [exact (VT_held1 image)|exact ST_held1].
  + exists t2. split; [exact (VT_held2 image)|exact ST_held2].
Qed.
End OpenTail.

(** The coverage gate, as used by the top theorem: every harness input length 0 <= n < 2^28 lies in exactly one of the
    five classes (ZERO12VCoverage.zero12v_partition), and in each of dims / bpcs / open in exactly one of the main range and
    the tail; the small class is split 0 | 1..1024 by ZERO12VShortSkel.zero12v_P_small_of_short_empty. *)
Theorem zero12v_cover_cells : forall (n : Z) (pl : list byte), 0 <= n < 2 ^ 28 ->
  (n = 0) \/ (0 < n <= 1024) \/ C_zeroed n pl \/
  (C_openfail_dims n pl /\ R_main n) \/ (C_openfail_dims n pl /\ R_tail n) \/
  (C_openfail_bpcs n pl /\ R_main n) \/ (C_openfail_bpcs n pl /\ R_tail n) \/
  walked_open n pl \/ open_tail n pl.
Proof.
intros n pl R. destruct (zero12v_coverage n pl R) as [[C _] [_ [_ [D [B O]]]]].
assert (R' : n < 2 ^ 28) by (clear - R; lia).
destruct C as [S|[Zd|[Dm|[Bm|Om]]]].
- unfold C_small in S. destruct (Z.eq_dec n 0) as [E|E]; [left; exact E|right; left; clear - S E; lia].
- do 2 right. left. exact Zd.
- destruct (proj1 (D Dm)) as [M|T]; [do 3 right; left; split; assumption|do 4 right; left; split; assumption].
- destruct (proj1 (B Bm)) as [M|T]; [do 5 right; left; split; assumption|do 6 right; left; split; assumption].
- destruct (proj1 (O Om)) as [M|T].
  + do 7 right. left. split; [exact M|exact Om].
  + do 8 right. split; [exact Om|exact T].
Qed.

(** The top theorem over every input class: plain_halts /\ exact per-call preservation of the live (address, size)
    multiset, for every harness input (0 <= n < 2^28: the cell split above), from
      positive class:   A2Pos first / later entry verdicts, three held-head verdicts, sides, head bindings;
      small 1..1024:    short-runner verdicts of A2Zero_first / A2Zero_later / the small body (sB-0), sides, head binding;
      empty payload:    W-driver verdicts of A2Empty_first / A2Empty_later, zero sides;
      dims main / tail: A2Dims_first / later, A2DimsTail_first / later verdicts and sides;
      bpcs main / tail: A2Bpcs_first / later, A2BpcsTail_first / later verdicts and sides;
      open tail:        A2PosTail_first / later verdicts, three tail held-head verdicts, sides, head binding;
      zeroed:           the class premise zero12v_P_zeroed (its ZERO12V composition and body walks are not done). *)
Theorem zero12v_top_full :
  forall (xsE xsH : list Z) (HS : list walk_head) (cf cl : certC)
         (P0 P1 P2 : sstate) (k0 k1 k2 : nat) (g0 g1 g2 : list (nat * sv)) (n0 n1 n2 : certC)
         (ysE ysB : list Z) (sf sl sb : certC) (Q : sstate) (kq : nat) (gq : list (nat * sv)) (HQ : list walk_head)
         (xs0 : list Z) (ef el : certU)
         (xsD xsDT : list Z) (df dl dtf dtl : certC) (xsB xsBT : list Z) (bf bl btf btl : certC)
         (xsTE xsTH : list Z) (HT : list walk_head) (tf tl : certC)
         (T0 T1 T2 : sstate) (j0 j1 j2 : nat) (h0 h1 h2 : list (nat * sv)) (t0 t1 t2 : certC),
  (* positive class *)
  HS = [(P0, k0, g0); (P1, k1, g1); (P2, k2, g2)] ->
  (KLR <= k0)%nat /\ (KLR <= k1)%nat /\ (KLR <= k2)%nat ->
  (forall image : NativeRunImage, entry_onA xsE HS cf (first_startA 1025 268435449 z12_pos_cs)) ->
  (forall image : NativeRunImage, entry_onA xsE HS cl (later_startA 1025 268435449 z12_pos_cs)) ->
  (forall image : NativeRunImage, z12_walk_on xsH z12_Mg_held [] n0 P0 k0 g0) ->
  (forall image : NativeRunImage, z12_walk_on xsH z12_Mg_held [] n1 P1 k1 g1) ->
  (forall image : NativeRunImage, z12_walk_on xsH z12_Mg_held [] n2 P2 k2 g2) ->
  sideA z12_Mg_entry cf [] -> sideA z12_Mg_entry cl [] ->
  sideA z12_Mg_held n0 g0 -> sideA z12_Mg_held n1 g1 -> sideA z12_Mg_held n2 g2 ->
  (* small class, 1..1024 bytes *)
  HQ = [(Q, kq, gq)] -> (KLR <= kq)%nat ->
  (forall image : NativeRunImage, z12_short_on ysE (map tjA HQ) sf (first_startA 0 1024 z12_small_cs) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen.K0 []) ->
  (forall image : NativeRunImage, z12_short_on ysE (map tjA HQ) sl (later_startA 0 1024 z12_small_cs) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen.K0 []) ->
  (forall image : NativeRunImage, z12_short_on ysB [] sb Q kq gq) ->
  sideA z12_Mg_entry sf [] -> sideA z12_Mg_entry sl [] -> sideA z12_Mg_entry sb gq ->
  (* empty payload *)
  (forall image : NativeRunImage, z12_empty_on xs0 ef OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt.v_first0) ->
  (forall image : NativeRunImage, z12_empty_on xs0 el OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt.v_later0) ->
  z12_zero_side ef -> z12_zero_side el ->
  (* dimensions over max_pixels: main range, tail *)
  (forall image : NativeRunImage, entry_onA xsD [] df (first_startA 1025 268435449 z12_dims_cs)) ->
  (forall image : NativeRunImage, entry_onA xsD [] dl (later_startA 1025 268435449 z12_dims_cs)) ->
  (forall image : NativeRunImage, entry_onA xsDT [] dtf (first_startA z12_tail_lo z12_tail_hi z12_dims_cs)) ->
  (forall image : NativeRunImage, entry_onA xsDT [] dtl (later_startA z12_tail_lo z12_tail_hi z12_dims_cs)) ->
  sideA z12_Mg_entry df [] -> sideA z12_Mg_entry dl [] -> sideA z12_Mg_entry dtf [] -> sideA z12_Mg_entry dtl [] ->
  (* negative bpcs: main range, tail *)
  (forall image : NativeRunImage, entry_onA xsB [] bf (first_startA 1025 268435449 z12_bpcs_cs)) ->
  (forall image : NativeRunImage, entry_onA xsB [] bl (later_startA 1025 268435449 z12_bpcs_cs)) ->
  (forall image : NativeRunImage, entry_onA xsBT [] btf (first_startA z12_tail_lo z12_tail_hi z12_bpcs_cs)) ->
  (forall image : NativeRunImage, entry_onA xsBT [] btl (later_startA z12_tail_lo z12_tail_hi z12_bpcs_cs)) ->
  sideA z12_Mg_entry bf [] -> sideA z12_Mg_entry bl [] -> sideA z12_Mg_entry btf [] -> sideA z12_Mg_entry btl [] ->
  (* open-class tail *)
  HT = [(T0, j0, h0); (T1, j1, h1); (T2, j2, h2)] ->
  (KLR <= j0)%nat /\ (KLR <= j1)%nat /\ (KLR <= j2)%nat ->
  (forall image : NativeRunImage, entry_onA xsTE HT tf (first_startA z12_tail_lo z12_tail_hi z12_pos_cs)) ->
  (forall image : NativeRunImage, entry_onA xsTE HT tl (later_startA z12_tail_lo z12_tail_hi z12_pos_cs)) ->
  (forall image : NativeRunImage, z12_walk_on xsTH z12_Mg_held [] t0 T0 j0 h0) ->
  (forall image : NativeRunImage, z12_walk_on xsTH z12_Mg_held [] t1 T1 j1 h1) ->
  (forall image : NativeRunImage, z12_walk_on xsTH z12_Mg_held [] t2 T2 j2 h2) ->
  sideA z12_Mg_entry tf [] -> sideA z12_Mg_entry tl [] ->
  sideA z12_Mg_held t0 h0 -> sideA z12_Mg_held t1 h1 -> sideA z12_Mg_held t2 h2 ->
  (* the one remaining class premise *)
  zero12v_P_zeroed ->
  Statements.plain_halts /\
  (forall image : NativeRunImage, @zero12v_contract_exact_on image RIa BdA (fun _ => True)).
Proof.
intros xsE xsH HS cf cl P0 P1 P2 k0 k1 k2 g0 g1 g2 n0 n1 n2 ysE ysB sf sl sb Q kq gq HQ xs0 ef el
  xsD xsDT df dl dtf dtl xsB xsBT bf bl btf btl xsTE xsTH HT tf tl T0 T1 T2 j0 j1 j2 h0 h1 h2 t0 t1 t2
  HE HK VF VL V0 V1 V2 SF SL S0 S1 S2 HQE HQK WF WL WB TF TL TB EF EL ZF ZL
  DF DL DTF DTL SDF SDL SDTF SDTL BF BL BTF BTL SBF SBL SBTF SBTL
  HTE HTK OF OL O0 O1 O2 SOF SOL SO0 SO1 SO2 HZ.
exact (zero12v_top_skel_small xsE xsH HS cf cl P0 P1 P2 k0 k1 k2 g0 g1 g2 n0 n1 n2 ysE ysB sf sl sb Q kq gq HQ xs0 ef el
  HE HK VF VL V0 V1 V2 SF SL S0 S1 S2 HQE HQK WF WL WB TF TL TB EF EL ZF ZL HZ
  (zero12v_P_openfail_dims_of_verdicts xsD xsDT df dl dtf dtl DF DL DTF DTL SDF SDL SDTF SDTL)
  (zero12v_P_openfail_bpcs_of_verdicts xsB xsBT bf bl btf btl BF BL BTF BTL SBF SBL SBTF SBTL)
  (zero12v_open_tail_of_verdicts xsTE xsTH HT tf tl T0 T1 T2 j0 j1 j2 h0 h1 h2 t0 t1 t2 HTE HTK OF OL O0 O1 O2
     SOF SOL SO0 SO1 SO2)).
Qed.

Print Assumptions zero12v_P_openfail_dims_of_verdicts.
Print Assumptions zero12v_P_openfail_bpcs_of_verdicts.
Print Assumptions zero12v_open_tail_of_verdicts.
Print Assumptions zero12v_cover_cells.
Print Assumptions zero12v_top_full.

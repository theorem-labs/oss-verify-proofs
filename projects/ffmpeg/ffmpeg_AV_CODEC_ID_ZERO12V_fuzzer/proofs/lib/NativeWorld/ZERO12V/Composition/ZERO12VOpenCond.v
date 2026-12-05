(* SPDX-License-Identifier: MIT *)
(* zero12v-pipe3 SCRATCH (B155 link 3; PLAYBOOK rule 9): ported from runs/aura2-walks2-root/theories/Composition/Aura2OpenCond.v by the installed
   retarget_decoder_next.py --add (tag Aura2=ZERO12V; literal decisions runs/zero12v-pipe3/port/a2-z12-decisions2.json) and
   runs/zero12v-pipe3/scripts/fix_names.py (AURA2 rule-table modules -> Codec.Rule.Z12Check / Z12Inst; a2_ -> z12_).  Run
   names 'zero12v-skel*', 'zero12v-walks*', 'zero12v-entry*' in the comments below are AURA2's runs (aura2-...), renamed by
   the tag pass; AURA2 job / certificate names in comments describe AURA2's data, not ZERO12V's. *)
(* Layer D (composition).  ZERO12V-WALKS2 SCRATCH (runs/zero12v-walks2, job zero12v-walks2, 2026-11-27; PLAYBOOK rule 9).
   ZERO12VOpenCond: the walk verdict interface of ZERO12V's class walks (definitions only: the exact boolean each native
   run accepted) and the CONDITIONAL class theorems for the positive class (C_open on the walked range) and the
   small class (payloads of at most 1024 bytes), in the form of CLJR's installed compositions
   (Harness/Structure/Open/{OpenInterfaces,OpenRange,HeadsGeneric,ConcretePending}.v and CljrVerdicts.v).

   Native-first (PLAYBOOK stage 11): every kernel verdict of a walk is a NAMED HYPOTHESIS here (section variables
   V_..., S_...); none has been run.  The rule table is NOT a hypothesis: it is discharged by the Dune-built
   Z12Inst.z12_table_closed.  Two kinds of hypothesis are NOT verdicts and are open proof obligations:
     - Z12_SKEL_POS / Z12_SKEL_SMALL: ZERO12V's harness skeleton, i.e. the analogue of CLJR's
       RangeClassesK.cljr_contract_from_range_entriesK (+ ClassEquality.positive_entry_truth, the class conditions hold
       in the entry environment) and of CljrSmallInlineCompose / CljrShortRunner for the small class.  ZERO12V has no
       skeleton layer (CLJR's Harness/Structure, 56 modules: cut graph, harness facts, VsBridge, piece lemmas); it
       must be ported (cloned with the tag renamed and addresses rebound) before these can be proved.
     - the data bindings (HEADS_EQ, HEADS_K): reflexivity / vm_compute once the certificate data modules are compiled
       in the root (CLJR CkHeadEq, cke_head_bounds); stated as hypotheses because the data modules are not compiled here.
   The goto check in every walk is GhostRen.goto_chkR 8, whose specification GhostRen.goto_chkR_spec is a THEOREM of
   this root (the same checker CLJR's proved open class uses: CkOpenDefs.ck_open_on); it is therefore not a premise. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP09 YP0l YM05 YK14 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvUDefs DrvJ2Defs DrvJ2LDefs DrvJCDefs DrvJCGDefs DrvLRDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvU OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2Ent OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Inst.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ZERO12VNetStart.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer Require Statements.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Import ZERO12VTop ZERO12VClasses.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Export Z12WalkDefs.
Import ListNotations. Open Scope Z_scope.


(** The table fact the walks consume: exactly Z12Inst.z12_table_closed's statement. *)
Definition z12_table_ok : Prop := forall (image : NativeRunImage) (rc : YM05.RunCeil),
  ltac:(let T := type of (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Inst.z12_table_closed image rc) in exact T).
Lemma z12_table_ok_holds : z12_table_ok.
Proof. intros image rc. exact (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Inst.z12_table_closed image rc). Qed.


(** The skeleton obligations (NOT verdicts; open).  Z12_SKEL_POS: ZERO12V's analogue of CLJR's
    cljr_contract_from_range_entriesK at the positive class (lo = 1025, hi = 268435449, conditions cs), including the
    class-truth bridge (walked_open n pl -> the conditions cs hold in the harness entry environment) and taking the
    rule table's soundness as an argument. *)
Definition Z12_SKEL_POS (cs : list acond) (xsE xsH : list Z) : Prop :=
  forall (HS : list walk_head) (cf cl : certC),
  z12_table_ok ->
  (forall image : NativeRunImage, entry_onA xsE HS cf (first_startA 1025 268435449 cs)) ->
  (forall image : NativeRunImage, entry_onA xsE HS cl (later_startA 1025 268435449 cs)) ->
  sideA z12_Mg_entry cf [] -> sideA z12_Mg_entry cl [] ->
  (forall image : NativeRunImage, heads_onA xsH z12_Mg_held HS) ->
  forall image : NativeRunImage, @zero12v_contract_nl_onQ image RIa BdA walked_open.

(** The same for the small class (n <= 1024): CLJR's CljrSmallAfterEntries / CljrSmallInlineCompose shape: first and
    later entries from p_entryJ 0 1024, one body certificate from the single head, and the zero-length payload
    contract (CLJR: CljrEmptyComplete, W-driver verdicts) as a separate argument. *)
Definition Z12_SKEL_SMALL (cs : list acond) (xsE xsB : list Z) : Prop :=
  forall (HS : list walk_head) (cf cl : certC),
  z12_table_ok ->
  (forall image : NativeRunImage, entry_onA xsE HS cf (first_startA 0 1024 cs)) ->
  (forall image : NativeRunImage, entry_onA xsE HS cl (later_startA 0 1024 cs)) ->
  sideA z12_Mg_entry cf [] -> sideA z12_Mg_entry cl [] ->
  (forall image : NativeRunImage, heads_onA xsB z12_Mg_entry HS) ->
  (forall image : NativeRunImage, @zero12v_contract_nl_on image RIa BdA (fun n : Z => n = 0)) ->
  zero12v_P_small.

(** The positive class over its walks (CLJR ConcretePending.cljr_P_open_range_conditional + HeadsGeneric). *)
Section Positive.
Variables (cs : list acond) (xsE xsH : list Z) (HS : list walk_head) (cf cl : certC).
Variables (P0 P1 P2 : sstate) (k0 k1 k2 : nat) (g0 g1 g2 : list (nat * sv)) (n0 n1 n2 : certC).
(* data bindings: the emitted heads are the three held heads; their atom bounds are at least KLR *)
Hypothesis HEADS_EQ : HS = [(P0, k0, g0); (P1, k1, g1); (P2, k2, g2)].
Hypothesis HEADS_K : (KLR <= k0)%nat /\ (KLR <= k1)%nat /\ (KLR <= k2)%nat.
(* kernel verdicts (pending): entry first (A2Pos_first), entry later (A2Pos_later), held heads 0..2 (HL<h>-X NEST) *)
Hypothesis V_first : forall image : NativeRunImage, entry_onA xsE HS cf (first_startA 1025 268435449 cs).
Hypothesis V_later : forall image : NativeRunImage, entry_onA xsE HS cl (later_startA 1025 268435449 cs).
Hypothesis V_held0 : forall image : NativeRunImage, z12_walk_on xsH z12_Mg_held [] n0 P0 k0 g0.
Hypothesis V_held1 : forall image : NativeRunImage, z12_walk_on xsH z12_Mg_held [] n1 P1 k1 g1.
Hypothesis V_held2 : forall image : NativeRunImage, z12_walk_on xsH z12_Mg_held [] n2 P2 k2 g2.
(* side conditions (cheap kernel computations on the same data; pending with the data modules) *)
Hypothesis S_first : sideA z12_Mg_entry cf [].
Hypothesis S_later : sideA z12_Mg_entry cl [].
Hypothesis S_held0 : sideA z12_Mg_held n0 g0.
Hypothesis S_held1 : sideA z12_Mg_held n1 g1.
Hypothesis S_held2 : sideA z12_Mg_held n2 g2.
(* the skeleton (open, not a verdict) *)
Hypothesis SKEL : Z12_SKEL_POS cs xsE xsH.

Lemma z12_heads_of_three : forall image : NativeRunImage, heads_onA xsH z12_Mg_held HS.
Proof.
intros image i P k g H. rewrite HEADS_EQ in H. destruct HEADS_K as [K0 [K1 K2]].
destruct i as [|[|[|i]]]; cbn [nth_error] in H; [| | | destruct i; discriminate H]; injection H as <- <- <-.
- split; [exact K0|]. exists n0. split; [exact (V_held0 image) | exact S_held0].
- split; [exact K1|]. exists n1. split; [exact (V_held1 image) | exact S_held1].
- split; [exact K2|]. exists n2. split; [exact (V_held2 image) | exact S_held2].
Qed.

Theorem zero12v_open_range_conditional : forall image : NativeRunImage, @zero12v_contract_nl_onQ image RIa BdA walked_open.
Proof.
exact (SKEL HS cf cl z12_table_ok_holds V_first V_later S_first S_later z12_heads_of_three).
Qed.

(* the positive class with the six-length tail as its one further class obligation (CLJR needed three more walks) *)
Theorem zero12v_P_open_conditional_with_tail :
  (forall image : NativeRunImage, @zero12v_contract_nl_onQ image RIa BdA open_tail) -> zero12v_P_open.
Proof. intro Tail. exact (zero12v_P_open_from_range_and_tail zero12v_open_range_conditional Tail). Qed.
End Positive.

(** The small class over its walks. *)
Section Small.
Variables (cs : list acond) (xsE xsB : list Z) (cf cl cb : certC) (P : sstate) (k : nat) (g : list (nat * sv)).
Variable HS : list walk_head.
Hypothesis HEADS_EQ1 : HS = [(P, k, g)].
Hypothesis HEADS_K1 : (KLR <= k)%nat.
(* kernel verdicts: entry first (A2Zero_first, accepted natively), entry later (NOT RUN: no certificate), body sAX-0 *)
Hypothesis V_first : forall image : NativeRunImage, entry_onA xsE HS cf (first_startA 0 1024 cs).
Hypothesis V_later : forall image : NativeRunImage, entry_onA xsE HS cl (later_startA 0 1024 cs).
Hypothesis V_body : forall image : NativeRunImage, z12_walk_on xsB z12_Mg_entry [] cb P k g.
Hypothesis S_first : sideA z12_Mg_entry cf [].
Hypothesis S_later : sideA z12_Mg_entry cl [].
Hypothesis S_body : sideA z12_Mg_entry cb g.
(* open, not verdicts: the zero-length payload contract and the skeleton *)
Hypothesis EMPTY : forall image : NativeRunImage, @zero12v_contract_nl_on image RIa BdA (fun n : Z => n = 0).
Hypothesis SKEL : Z12_SKEL_SMALL cs xsE xsB.

Theorem zero12v_P_small_conditional : zero12v_P_small.
Proof.
apply (SKEL HS cf cl z12_table_ok_holds V_first V_later S_first S_later); [|exact EMPTY].
intros image i P' k' g' H. rewrite HEADS_EQ1 in H.
destruct i as [|i]; cbn [nth_error] in H; [|destruct i; discriminate H]. injection H as <- <- <-.
split; [exact HEADS_K1|]. exists cb. split; [exact (V_body image) | exact S_body].
Qed.
End Small.

(** The top theorem over the class walks: plain_halts and exact per-call preservation of the live-block multiset,
    conditional on the positive- and small-class hypotheses above and on the three classes not walked for ZERO12V. *)
Theorem zero12v_top_conditional :
  zero12v_P_small -> zero12v_P_zeroed -> zero12v_P_openfail_dims -> zero12v_P_openfail_bpcs ->
  (forall image : NativeRunImage, @zero12v_contract_nl_onQ image RIa BdA walked_open) ->
  (forall image : NativeRunImage, @zero12v_contract_nl_onQ image RIa BdA open_tail) ->
  Statements.plain_halts /\
  (forall image : NativeRunImage, @zero12v_contract_exact_on image RIa BdA (fun _ => True)).
Proof.
intros HS HZ HD HB HW HT. apply zero12v_top_of_classes; try assumption.
exact (zero12v_P_open_from_range_and_tail HW HT).
Qed.

Print Assumptions z12_table_ok_holds.
Print Assumptions zero12v_open_range_conditional.
Print Assumptions zero12v_P_small_conditional.
Print Assumptions zero12v_top_conditional.

(* SPDX-License-Identifier: MIT *)
(* zero12v-pipe3 SCRATCH (B155 link 3; PLAYBOOK rule 9): ported from runs/aura2-walks2-root/theories/Composition/Aura2Skel.v by the installed
   retarget_decoder_next.py --add (tag Aura2=ZERO12V; literal decisions runs/zero12v-pipe3/port/a2-z12-decisions2.json) and
   runs/zero12v-pipe3/scripts/fix_names.py (AURA2 rule-table modules -> Codec.Rule.Z12Check / Z12Inst; a2_ -> z12_).  Run
   names 'zero12v-skel*', 'zero12v-walks*', 'zero12v-entry*' in the comments below are AURA2's runs (aura2-...), renamed by
   the tag pass; AURA2 job / certificate names in comments describe AURA2's data, not ZERO12V's. *)
(* Layer D (composition).  ZERO12V-SKEL SCRATCH (runs/zero12v-skel, job zero12v-skel, 2026-11-27; PLAYBOOK rule 9).
   ZERO12VSkel: the ZERO12V harness skeleton obligation Z12_SKEL_POS of ZERO12VOpenCond, PROVED at the positive class's actual
   conditions z12_pos_cs = CF_POSITIVE ++ frame_entry_conds (the start-state conditions of the A2Pos_first / A2Pos_later
   jobs), from the CLJR Harness/Structure layer ported to this world (ZERO12VRangeClasses.zero12v_contract_from_range_entriesK
   over RangeHarnessK / ZERO12VCutGraphK / ZERO12VSkelU / ZERO12VDrvUC, the last of which instantiates the shared driver with
   Z12Check.RULES_Z12X, GROW_CANON p_a, Z12Inst.z12_table_closed, Dec4Room.q4_zero12v and GhostRen.goto_chkR_spec) and the
   class-truth lemma PositiveFacts.positive_entry_truth (C_open n pl -> the conditions hold in the entry environment).
   Then the positive class and the top theorem re-stated with the positive skeleton discharged. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP09 YP0l YM05 YK14 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require SmallMapBudget.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvUDefs DrvJ2Defs DrvJ2LDefs DrvJCDefs DrvJCGDefs DrvLRDefs.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer Require Statements.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ZERO12VNetStart.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Import ZERO12VTop ZERO12VClasses ZERO12VOpenCond.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.Open.ZERO12VRangeClasses OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.Open.PositiveFacts OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.OpenCK.CkPosData.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Export Z12WalkDefs.
Import ListNotations. Open Scope Z_scope.

(** The positive class's entry conditions (exactly the A2Pos jobs' START: CF_POSITIVE ++ frame_entry_conds). *)

(* the room fact at the held walks' tracked limit (CLJR proves the same numeral fact in RangeHarnessK by vm_compute) *)
Lemma z12_room45 : room (SmallMapBudget.bnd_small (2+45) 8000 (2^28+8192) 6) (2^28+64).
Proof. vm_compute; repeat split; congruence. Qed.

Theorem z12_skel_pos : forall xsE xsH : list Z, Z12_SKEL_POS z12_pos_cs xsE xsH.
Proof.
intros xsE xsH HS cf cl _ VF VL SF SL VH image.
apply (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.Open.ZERO12VRangeClasses.zero12v_contract_from_range_entriesK image walked_open 1025 268435449
  z12_pos_cs HS cf cl xsE xsH 45 ltac:(clear; lia) z12_room45).
- intros n pl _ _ [R _]. split; [exact R|]. right. clear. split; lia.
- intros regs fregs v40 v41 v43 pl p [_ Q]. exact (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.Open.PositiveFacts.positive_entry_truth regs fregs v40 v41 v43 pl p Q).
- exact (VF image).
- exact (VL image).
- exact SF.
- exact SL.
- exact (VH image).
Qed.

(** The positive class over its walks with the skeleton discharged: the remaining premises are the named kernel verdicts
    (V_first, V_later, V_held0..2), the side conditions on the certificates (S_first .. S_held2) and the data bindings (HEADS_EQ, HEADS_K). *)
Section Positive.
Variables (xsE xsH : list Z) (HS : list walk_head) (cf cl : certC).
Variables (P0 P1 P2 : sstate) (k0 k1 k2 : nat) (g0 g1 g2 : list (nat * sv)) (n0 n1 n2 : certC).
Hypothesis HEADS_EQ : HS = [(P0, k0, g0); (P1, k1, g1); (P2, k2, g2)].
Hypothesis HEADS_K : (KLR <= k0)%nat /\ (KLR <= k1)%nat /\ (KLR <= k2)%nat.
Hypothesis V_first : forall image : NativeRunImage, entry_onA xsE HS cf (first_startA 1025 268435449 z12_pos_cs).
Hypothesis V_later : forall image : NativeRunImage, entry_onA xsE HS cl (later_startA 1025 268435449 z12_pos_cs).
Hypothesis V_held0 : forall image : NativeRunImage, z12_walk_on xsH z12_Mg_held [] n0 P0 k0 g0.
Hypothesis V_held1 : forall image : NativeRunImage, z12_walk_on xsH z12_Mg_held [] n1 P1 k1 g1.
Hypothesis V_held2 : forall image : NativeRunImage, z12_walk_on xsH z12_Mg_held [] n2 P2 k2 g2.
Hypothesis S_first : sideA z12_Mg_entry cf [].
Hypothesis S_later : sideA z12_Mg_entry cl [].
Hypothesis S_held0 : sideA z12_Mg_held n0 g0.
Hypothesis S_held1 : sideA z12_Mg_held n1 g1.
Hypothesis S_held2 : sideA z12_Mg_held n2 g2.
Theorem zero12v_open_range_skel : forall image : NativeRunImage, @zero12v_contract_nl_onQ image RIa BdA walked_open.
Proof.
exact (zero12v_open_range_conditional z12_pos_cs xsE xsH HS cf cl P0 P1 P2 k0 k1 k2 g0 g1 g2 n0 n1 n2 HEADS_EQ HEADS_K
  V_first V_later V_held0 V_held1 V_held2 S_first S_later S_held0 S_held1 S_held2 (z12_skel_pos xsE xsH)).
Qed.

(** The top theorem with the positive skeleton discharged: plain_halts and exact per-call preservation of the live
    (address, size) multiset, from the positive-class verdict facts above and the class premises that have no
    composition yet (small, zeroed, openfail_dims, openfail_bpcs, the six-length tail of the open class). *)
Theorem zero12v_top_skel :
  zero12v_P_small -> zero12v_P_zeroed -> zero12v_P_openfail_dims -> zero12v_P_openfail_bpcs ->
  (forall image : NativeRunImage, @zero12v_contract_nl_onQ image RIa BdA open_tail) ->
  Statements.plain_halts /\
  (forall image : NativeRunImage, @zero12v_contract_exact_on image RIa BdA (fun _ => True)).
Proof.
intros HSm HZ HD HB HT. exact (zero12v_top_conditional HSm HZ HD HB zero12v_open_range_skel HT).
Qed.
End Positive.

(** The small class at its one length where the entry walks' run wrapper is sound (n = 1024).  The small entry walks
    (A2Zero_first; the later entry is not run) use DrvJ2Defs.runJ, whose soundness (DrvJ2Cfg.node_runJ) needs
    cfg_ed (ed E0), i.e. a payload of at least 1024 bytes (ZERO12VHarnessFacts.cfg_ed_small_impossible): for
    0 <= n <= 1023 these walks prove nothing.  CLJR covers 1..1023 with a separate run wrapper (CljrShortRunner.runS)
    and its own walks, and n = 0 by the empty-payload composition (CljrEmptyComplete); ZERO12V has neither, so that part of
    the small class stays a class premise (small_short below).  This is CLJR's CljrClassPremises.small_endpoint_of_verdicts. *)
Lemma z12_small_cs_valid : forall E, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VHarnessFacts.conditions_hold E z12_small_cs.
Proof. intros E. vm_compute; auto. Qed.
Lemma z12_room30 : room (SmallMapBudget.bnd_small (2+30) 8000 (2^28+8192) 6) (2^28+64).
Proof. vm_compute; repeat split; congruence. Qed.

Section Small.
Variables (xsE xsB : list Z) (cf cl cb : certC) (P : sstate) (k : nat) (g : list (nat * sv)) (HS : list walk_head).
Hypothesis HEADS_EQ1 : HS = [(P, k, g)].
Hypothesis HEADS_K1 : (KLR <= k)%nat.
Hypothesis V_first : forall image : NativeRunImage, entry_onA xsE HS cf (first_startA 0 1024 z12_small_cs).
Hypothesis V_later : forall image : NativeRunImage, entry_onA xsE HS cl (later_startA 0 1024 z12_small_cs).
Hypothesis V_body : forall image : NativeRunImage, z12_walk_on xsB z12_Mg_entry [] cb P k g.
Hypothesis S_first : sideA z12_Mg_entry cf [].
Hypothesis S_later : sideA z12_Mg_entry cl [].
Hypothesis S_body : sideA z12_Mg_entry cb g.
Theorem zero12v_small_endpoint : forall image : NativeRunImage, @zero12v_contract_nl_onQ image RIa BdA (fun n _ => n = 1024).
Proof.
intros image.
apply (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.Open.ZERO12VRangeClasses.zero12v_contract_from_range_entriesK image (fun n _ => n = 1024) 0 1024
  z12_small_cs HS cf cl xsE xsB 30 ltac:(clear; lia) z12_room30).
- intros n pl _ _ ->. split; [clear; lia|]. left. repeat split.
- intros regs fregs v40 v41 v43 pl p _. apply z12_small_cs_valid.
- exact (V_first image).
- exact (V_later image).
- exact S_first.
- exact S_later.
- intros i P' k' g' H. rewrite HEADS_EQ1 in H.
  destruct i as [|i]; cbn [nth_error] in H; [|destruct i; discriminate H]. injection H as <- <- <-.
  split; [exact HEADS_K1|]. exists cb. split; [exact (V_body image) | exact S_body].
Qed.
Theorem zero12v_P_small_skel :
  (forall image : NativeRunImage, @zero12v_contract_nl_on image RIa BdA (fun n : Z => n <= 1023)) -> zero12v_P_small.
Proof.
intros Short image rc fx L A regs mem md p n pl b K Hn Hpre Hf HK.
destruct (Z.eq_dec n 1024) as [E|E].
- exact (zero12v_small_endpoint image rc fx L A regs mem md p n pl b K E Hpre Hf HK).
- assert (Hn' : n <= 1023) by (clear - Hn E; lia). exact (Short image rc fx L A regs mem md p n pl b K Hn' Hpre Hf HK).
Qed.
End Small.

Print Assumptions z12_skel_pos.
Print Assumptions zero12v_open_range_skel.
Print Assumptions zero12v_top_skel.
Print Assumptions zero12v_small_endpoint.
Print Assumptions zero12v_P_small_skel.

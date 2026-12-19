(* SPDX-License-Identifier: MIT *)
(* zero12v-pipe3 SCRATCH (B155 link 3; PLAYBOOK rule 9): ported from runs/aura2-walks2-root/theories/Composition/Aura2ShortSkel.v by the installed
   retarget_decoder_next.py --add (tag Aura2=ZERO12V; literal decisions runs/zero12v-pipe3/port/a2-z12-decisions2.json) and
   runs/zero12v-pipe3/scripts/fix_names.py (AURA2 rule-table modules -> Codec.Rule.Z12Check / Z12Inst; a2_ -> z12_).  Run
   names 'zero12v-skel*', 'zero12v-walks*', 'zero12v-entry*' in the comments below are AURA2's runs (aura2-...), renamed by
   the tag pass; AURA2 job / certificate names in comments describe AURA2's data, not ZERO12V's. *)
(* Layer D (composition).  ZERO12V-SKEL2 SCRATCH (runs/zero12v-skel2, job zero12v-skel2, 2026-11-27; PLAYBOOK rule 9).
   ZERO12VShortSkel: the small class (payloads of 0 to 1024 bytes) over named walk verdicts, in CLJR's form
   (CljrSmallInlineCompose / CljrShortComplete for 1..1024, CljrEmptyComplete for n = 0):
     - 0 < n <= 1024: ZERO12VShortClass.short_contract_from_entries_at (CLJR's short-class composition ported) from the
       first and later small entry certificates and the one body certificate, each checked by the SHORT RUNNER's driver
       (ZERO12VShortPiece.short_ok: DrvU.driveU_ok with ZERO12VShortRunner.short_run, sound without cfg_ed, i.e. for
       payloads shorter than 1024 bytes; ZERO12VShortRunner.short_closed instantiates it with Z12Check.RULES_Z12X,
       Z12Inst.z12_table_closed via ZERO12VDrvUC.zero12v_rulesg and Dec4Room.q4_zero12v via ZERO12VDrvUC.zero12v_q4);
     - n = 0: ZERO12VEmptyClass.empty_contract_of_verdicts (CLJR's empty-payload composition ported) from the two
       W-driver entry certificates (no rule table: the W-driver checks no call).
   Then the top theorem with the whole small class discharged down to named verdicts and side conditions. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP09 YP0l YM05 YK14 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvUDefs DrvWDefs DrvPDefs DrvJ2Defs DrvJ2LDefs DrvJCDefs DrvJCGDefs DrvLRDefs DrvBDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ZERO12VNetStart.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ResB.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer Require Statements.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Import ZERO12VTop ZERO12VClasses ZERO12VOpenCond ZERO12VSkel.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VShortPiece OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VShortClass.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VEmptyHarness OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VEmptyClass.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Export Z12WalkDefs.
Import ListNotations. Open Scope Z_scope.


(** Payloads of 1 to 1024 bytes. *)
Section Short.
Variables (xsE xsB : list Z) (cf cl cb : certC) (P : sstate) (k : nat) (g : list (nat * sv)) (HS : list walk_head).
Hypothesis HEADS_EQ1 : HS = [(P, k, g)].
Hypothesis HEADS_K1 : (KLR <= k)%nat.
(* kernel verdicts (pending; natively accepted by A2ShortCheck) *)
Hypothesis VS_first : forall image : NativeRunImage, z12_short_on xsE (map tjA HS) cf (first_startA 0 1024 z12_small_cs) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen.K0 [].
Hypothesis VS_later : forall image : NativeRunImage, z12_short_on xsE (map tjA HS) cl (later_startA 0 1024 z12_small_cs) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen.K0 [].
Hypothesis VS_body : forall image : NativeRunImage, z12_short_on xsB [] cb P k g.
(* side conditions (cheap kernel computations; natively true) *)
Hypothesis S_first : sideA z12_Mg_entry cf [].
Hypothesis S_later : sideA z12_Mg_entry cl [].
Hypothesis S_body : sideA z12_Mg_entry cb g.
Theorem zero12v_small_short : forall image : NativeRunImage, @zero12v_contract_nl_onQ image RIa BdA (fun n _ => 0 < n <= 1024).
Proof.
intros image.
apply (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VShortClass.short_contract_from_entries_at image (fun n _ => 0 < n <= 1024) 0 1024
  z12_small_cs HS cf cl xsE xsB).
- intros n pl _ H. split; [clear - H; lia|]. split; [reflexivity|]. split; [reflexivity|]. exact (proj1 H).
- intros regs fregs v40 v41 v43 pl p _. apply z12_small_cs_valid.
- exact (VS_first image).
- exact (VS_later image).
- exact S_first.
- exact S_later.
- intros i P' k' g' H. rewrite HEADS_EQ1 in H.
  destruct i as [|i]; cbn [nth_error] in H; [|destruct i; discriminate H]. injection H as <- <- <-.
  split; [exact HEADS_K1|]. exists cb. split; [exact (VS_body image) | exact S_body].
Qed.
End Short.

(** The empty payload (n = 0). *)
Section Empty.
Variables (xs0 : list Z) (ef el : certU).
Hypothesis VE_first : forall image : NativeRunImage, z12_empty_on xs0 ef OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt.v_first0.
Hypothesis VE_later : forall image : NativeRunImage, z12_empty_on xs0 el OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt.v_later0.
Hypothesis SE_first : z12_zero_side ef.
Hypothesis SE_later : z12_zero_side el.
Theorem zero12v_empty : forall image : NativeRunImage, @zero12v_contract_nl_on image RIa BdA (fun n : Z => n = 0).
Proof.
intros image.
exact (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VEmptyClass.empty_contract_of_verdicts image xs0 ef el (VE_first image) (VE_later image)
  SE_first SE_later).
Qed.
End Empty.

(** The small class from the two. *)
Theorem zero12v_P_small_of_short_empty :
  (forall image : NativeRunImage, @zero12v_contract_nl_onQ image RIa BdA (fun n _ => 0 < n <= 1024)) ->
  (forall image : NativeRunImage, @zero12v_contract_nl_on image RIa BdA (fun n : Z => n = 0)) ->
  zero12v_P_small.
Proof.
intros Sh Z0 image rc fx L A regs mem md p n pl b K Hn Hpre Hf HK.
assert (H0 : 0 <= n) by (destruct Hpre as [[[_ [Hlen _]] _] _]; rewrite Hlen; clear; lia).
destruct (Z.eq_dec n 0) as [E|E].
- exact (Z0 image rc fx L A regs mem md p n pl b K E Hpre Hf HK).
- assert (H : 0 < n <= 1024) by (clear - Hn H0 E; lia).
  exact (Sh image rc fx L A regs mem md p n pl b K H Hpre Hf HK).
Qed.

(** The top theorem with the positive skeleton and the whole small class discharged: premises = named kernel verdicts
    (positive: first entry, later entry, three held heads; small: short-runner first entry, later entry, body; empty:
    W-driver first and later entries), their side conditions and data bindings, and the class premises for the classes no
    ZERO12V composition covers yet (zeroed, the two open-failure classes, the open-class tail). *)
Theorem zero12v_top_skel_small :
  forall (xsE xsH : list Z) (HS : list walk_head) (cf cl : certC)
         (P0 P1 P2 : sstate) (k0 k1 k2 : nat) (g0 g1 g2 : list (nat * sv)) (n0 n1 n2 : certC)
         (ysE ysB : list Z) (sf sl sb : certC) (Q : sstate) (kq : nat) (gq : list (nat * sv)) (HQ : list walk_head)
         (xs0 : list Z) (ef el : certU),
  (* positive class: data bindings, kernel verdicts (pending), side conditions *)
  HS = [(P0, k0, g0); (P1, k1, g1); (P2, k2, g2)] ->
  (KLR <= k0)%nat /\ (KLR <= k1)%nat /\ (KLR <= k2)%nat ->
  (forall image : NativeRunImage, entry_onA xsE HS cf (first_startA 1025 268435449 z12_pos_cs)) ->
  (forall image : NativeRunImage, entry_onA xsE HS cl (later_startA 1025 268435449 z12_pos_cs)) ->
  (forall image : NativeRunImage, z12_walk_on xsH z12_Mg_held [] n0 P0 k0 g0) ->
  (forall image : NativeRunImage, z12_walk_on xsH z12_Mg_held [] n1 P1 k1 g1) ->
  (forall image : NativeRunImage, z12_walk_on xsH z12_Mg_held [] n2 P2 k2 g2) ->
  sideA z12_Mg_entry cf [] -> sideA z12_Mg_entry cl [] ->
  sideA z12_Mg_held n0 g0 -> sideA z12_Mg_held n1 g1 -> sideA z12_Mg_held n2 g2 ->
  (* small class, 1..1024 bytes: data bindings, short-runner kernel verdicts (pending), side conditions *)
  HQ = [(Q, kq, gq)] -> (KLR <= kq)%nat ->
  (forall image : NativeRunImage, z12_short_on ysE (map tjA HQ) sf (first_startA 0 1024 z12_small_cs) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen.K0 []) ->
  (forall image : NativeRunImage, z12_short_on ysE (map tjA HQ) sl (later_startA 0 1024 z12_small_cs) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen.K0 []) ->
  (forall image : NativeRunImage, z12_short_on ysB [] sb Q kq gq) ->
  sideA z12_Mg_entry sf [] -> sideA z12_Mg_entry sl [] -> sideA z12_Mg_entry sb gq ->
  (* empty payload: W-driver kernel verdicts (pending), side conditions *)
  (forall image : NativeRunImage, z12_empty_on xs0 ef OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt.v_first0) ->
  (forall image : NativeRunImage, z12_empty_on xs0 el OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt.v_later0) ->
  z12_zero_side ef -> z12_zero_side el ->
  (* class premises: inputs without an ZERO12V composition *)
  zero12v_P_zeroed -> zero12v_P_openfail_dims -> zero12v_P_openfail_bpcs ->
  (forall image : NativeRunImage, @zero12v_contract_nl_onQ image RIa BdA open_tail) ->
  Statements.plain_halts /\
  (forall image : NativeRunImage, @zero12v_contract_exact_on image RIa BdA (fun _ => True)).
Proof.
intros xsE xsH HS cf cl P0 P1 P2 k0 k1 k2 g0 g1 g2 n0 n1 n2 ysE ysB sf sl sb Q kq gq HQ xs0 ef el
  HE HK VF VL V0 V1 V2 SF SL S0 S1 S2 HQE HQK WF WL WB TF TL TB EF EL ZF ZL HZ HD HB HT.
apply (zero12v_top_skel xsE xsH HS cf cl P0 P1 P2 k0 k1 k2 g0 g1 g2 n0 n1 n2 HE HK VF VL V0 V1 V2 SF SL S0 S1 S2);
  try assumption.
apply zero12v_P_small_of_short_empty.
- exact (zero12v_small_short ysE ysB sf sl sb Q kq gq HQ HQE HQK WF WL WB TF TL TB).
- exact (zero12v_empty xs0 ef el EF EL ZF ZL).
Qed.

Print Assumptions zero12v_small_short.
Print Assumptions zero12v_empty.
Print Assumptions zero12v_P_small_of_short_empty.
Print Assumptions zero12v_top_skel_small.

(* SPDX-License-Identifier: MIT *)
(* zero12v-pipe3 SCRATCH (B155 link 3; PLAYBOOK rule 9): ported from runs/aura2-walks2-root/theories/Composition/Aura2VerdictDefs.v by the installed
   retarget_decoder_next.py --add (tag Aura2=ZERO12V; literal decisions runs/zero12v-pipe3/port/a2-z12-decisions2.json) and
   runs/zero12v-pipe3/scripts/fix_names.py (AURA2 rule-table modules -> Codec.Rule.Z12Check / Z12Inst; a2_ -> z12_).  Run
   names 'zero12v-skel*', 'zero12v-walks*', 'zero12v-entry*' in the comments below are AURA2's runs (aura2-...), renamed by
   the tag pass; AURA2 job / certificate names in comments describe AURA2's data, not ZERO12V's. *)
(* Layer D (composition).  ZERO12V-SKEL5 SCRATCH (runs/zero12v-skel5, job zero12v-skel5, B109 link 5, 2026-11-28; PLAYBOOK
   rule 9: built in a scratch root, unreviewed, not a checked result).
   ZERO12VVerdictDefs: definitions only (and one conversion lemma, xs_b_rules).
     - the stop lists of ZERO12V's walks as concrete constants (XS_E: the three class stops; XS_B: XS_E followed by the
       first pc of every RULES_Z12X rule group, the construction A2FBodyTools.XSB / A2ZTools.XSB the native checks used;
       XS_0: the empty-payload W-driver stops);
     - the five verdict statement SHAPES (one closed proposition per certificate once its data is named): the walk
       boolean for every image and FP state, in the form of the CLJR root's verdict lemmas (CkEntryDefs.ck_entry_on,
       CkOpenDefs.ck_open_on: forall image fx, driveU_ok ... = true), conjoined with the certificate's own side
       condition (a cheap computation on the same certificate);
     - Z12Data: the data interface (module type) naming every certificate and head constant the top theorem needs.
       Head atom bounds K are manifest numerals (checked by conversion when a data module is supplied), so the KLR
       bounds are discharged by computation in ZERO12VVerdictAssembly; states, ghost lists and certificates are opaque
       parameters (no certificate data is compiled in this link).
   Rule 8 note: this module imports the walk interface of ZERO12VOpenCond / ZERO12VShortSkel (composition modules); the
   production verdict modules need the lean split of runs/rule8-split-plan-dx4 (A2WalkDefs), with these statement
   texts unchanged. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Sites Require Import Zero12vHarness.
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP09 YP0l YM05 YK14 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvUDefs DrvWDefs DrvPDefs DrvJ2Defs DrvJ2LDefs DrvJCDefs DrvJCGDefs DrvLRDefs DrvBDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import VLDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0s.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Import Z12WalkDefs.
Import ListNotations. Open Scope Z_scope.

(** Stop lists. *)
Definition XS_E : list Z := [CA_export_LLVMFuzzerTestOneInput_pc9c; CA_export_LLVMFuzzerTestOneInput_p1250; CA_export_target_run_pd8].
(* XS_B is a literal: the walks' construction XS_E ++ (first pc of every RULES_Z12X group) depends on the image context
   through RULES_Z12X, while the top theorem's stop lists are image-independent.  The four values are the ones the native
   checks printed (ZERO12V: runs/zero12v-pipe3/walk/zeroed-body/zZB-0.log: stops=520908,522368,517404,610244,640520,633200,633520);
   xs_b_rules below proves the construction equal to this literal for every image. *)
Definition XS_B : list Z := XS_E ++ [CA_decode_frame; CA_export_av_refstruct_unref; CA_export_av_frame_move_ref; CA_export_av_frame_apply_cropping].
Definition XS_0 : list Z := [VL_SCAN; CA_export_LLVMFuzzerTestOneInput_p1250; RA_LIB].

Lemma xs_b_rules : forall image : NativeRunImage,
  XS_B = XS_E ++ map (fun rs => match rs with r :: _ => r2_pc r | [] => 0 end) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.RULES_Z12X.
Proof. intros image. reflexivity. Qed.

(** Verdict statement shapes. *)
(* entry certificate c from start state st to the heads HS (targets), tracked limit 30, and its side condition *)
Definition v_entry (xs : list Z) (HS : list walk_head) (c : certC) (st : sstate) : Prop :=
  (forall image : NativeRunImage, entry_onA xs HS c st) /\ sideA z12_Mg_entry c [].
(* loop certificate c from head (P, k, g), no outer targets, tracked limit 45 (held NESTs and zeroed bodies) *)
Definition v_held (xs : list Z) (c : certC) (P : sstate) (k : nat) (g : list (nat * sv)) : Prop :=
  (forall image : NativeRunImage, z12_walk_on xs z12_Mg_held [] c P k g) /\ sideA z12_Mg_held c g.
(* short-runner entry certificate (small class) to the heads HS *)
Definition v_short_entry (xs : list Z) (HS : list walk_head) (c : certC) (st : sstate) : Prop :=
  (forall image : NativeRunImage, z12_short_on xs (map tjA HS) c st OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen.K0 []) /\ sideA z12_Mg_entry c [].
(* short-runner body certificate from head (P, k, g), no outer targets *)
Definition v_short_body (xs : list Z) (c : certC) (P : sstate) (k : nat) (g : list (nat * sv)) : Prop :=
  (forall image : NativeRunImage, z12_short_on xs [] c P k g) /\ sideA z12_Mg_entry c g.
(* W-driver certificate of the empty payload from st *)
Definition v_empty (xs : list Z) (c : certU) (st : sstate) : Prop :=
  (forall image : NativeRunImage, z12_empty_on xs c st) /\ z12_zero_side c.

(** The data interface: every certificate and head the top theorem is applied to.  Names follow the data files
    (runs/zero12v-skel5/VERDICT-QUEUE.md lists file, sha256, size and node count of each). *)
(* zero12v-pipe4: the manifest head bounds K are top-level numerals (were Definitions inside Module Type Z12Data). *)
Definition POS_K0 : nat := 1837.
Definition POS_K1 : nat := 2293.
Definition POS_K2 : nat := 2277.
Definition SM_KQ : nat := 1764.
Definition TAIL_K0 : nat := 1837.
Definition TAIL_K1 : nat := 2293.
Definition TAIL_K2 : nat := 2277.
Definition ZK_0 : nat := 1836.
Definition ZK_1 : nat := 2292.
Definition ZK_2 : nat := 2276.
(* zero12v-pipe4: data interface as a record (was Module Type Z12Data; see runs/zero12v-pipe4/scripts/defunctor.py). *)
Record Z12Data : Type := {
  (* positive class, 1025..268435449: re-signed entries (A2PosFirstR / A2PosLaterR), held heads and NESTs HL0..2-X *)
  POS_FIRST : certC;
  POS_LATER : certC;
  POS_P0 : sstate;
  POS_P1 : sstate;
  POS_P2 : sstate;
  POS_G0 : list (nat * sv);
  POS_G1 : list (nat * sv);
  POS_G2 : list (nat * sv);
  HL0_NEST : certC;
  HL1_NEST : certC;
  HL2_NEST : certC;
  (* small class, 1..1024: short-runner entries A2Zero_first / A2Zero_later, body sBF-0, head Q = forgetA A2Z_HEADS[0] *)
  SM_FIRST : certC;
  SM_LATER : certC;
  SM_BODY : certC;
  SM_Q : sstate;
  SM_GQ : list (nat * sv);
  (* empty payload: W-driver certificates A2Empty_first / A2Empty_later *)
  EM_FIRST : certU;
  EM_LATER : certU;
  (* dimensions failure, main and tail ranges *)
  DIMS_FIRST : certC;
  DIMS_LATER : certC;
  DIMST_FIRST : certC;
  DIMST_LATER : certC;
  (* negative bits_per_coded_sample, main and tail ranges *)
  BPCS_FIRST : certC;
  BPCS_LATER : certC;
  BPCST_FIRST : certC;
  BPCST_LATER : certC;
  (* open tail, 268435450..268435455: re-signed entries (A2TailFirstR / A2TailLaterR), held heads and NESTs HT0..2 *)
  TAIL_FIRST : certC;
  TAIL_LATER : certC;
  TAIL_P0 : sstate;
  TAIL_P1 : sstate;
  TAIL_P2 : sstate;
  TAIL_G0 : list (nat * sv);
  TAIL_G1 : list (nat * sv);
  TAIL_G2 : list (nat * sv);
  HT0_NEST : certC;
  HT1_NEST : certC;
  HT2_NEST : certC;
  (* zeroed: branch i < 4 entries (CZ_CASE_CERTS[i], C_LATER[i]); heads ZH_ij = forgetA of the emitted heads; bodies zAX-(3i+j) *)
  ZF0 : certC;
  ZF1 : certC;
  ZF2 : certC;
  ZF3 : certC;
  ZL0 : certC;
  ZL1 : certC;
  ZL2 : certC;
  ZL3 : certC;
  ZP00 : sstate;
  ZP01 : sstate;
  ZP02 : sstate;
  ZP10 : sstate;
  ZP11 : sstate;
  ZP12 : sstate;
  ZP20 : sstate;
  ZP21 : sstate;
  ZP22 : sstate;
  ZP30 : sstate;
  ZP31 : sstate;
  ZP32 : sstate;
  ZG00 : list (nat * sv);
  ZG01 : list (nat * sv);
  ZG02 : list (nat * sv);
  ZG10 : list (nat * sv);
  ZG11 : list (nat * sv);
  ZG12 : list (nat * sv);
  ZG20 : list (nat * sv);
  ZG21 : list (nat * sv);
  ZG22 : list (nat * sv);
  ZG30 : list (nat * sv);
  ZG31 : list (nat * sv);
  ZG32 : list (nat * sv);
  ZB00 : certC;
  ZB01 : certC;
  ZB02 : certC;
  ZB10 : certC;
  ZB11 : certC;
  ZB12 : certC;
  ZB20 : certC;
  ZB21 : certC;
  ZB22 : certC;
  ZB30 : certC;
  ZB31 : certC;
  ZB32 : certC
}.

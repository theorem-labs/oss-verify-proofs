(* SPDX-License-Identifier: MIT *)
(* zero12v-pipe3 SCRATCH (B155 link 3; PLAYBOOK rule 9): ported from runs/aura2-walks2-root/theories/Composition/Aura2Classes.v by the installed
   retarget_decoder_next.py --add (tag Aura2=ZERO12V; literal decisions runs/zero12v-pipe3/port/a2-z12-decisions2.json) and
   runs/zero12v-pipe3/scripts/fix_names.py (AURA2 rule-table modules -> Codec.Rule.Z12Check / Z12Inst; a2_ -> z12_).  Run
   names 'zero12v-skel*', 'zero12v-walks*', 'zero12v-entry*' in the comments below are AURA2's runs (aura2-...), renamed by
   the tag pass; AURA2 job / certificate names in comments describe AURA2's data, not ZERO12V's. *)
(* Layer D (composition).  ZERO12V-WALKS2 SCRATCH (runs/zero12v-walks2, job zero12v-walks2, 2026-11-27; PLAYBOOK rule 9:
   nothing here is a checked result until built under Dune in a maintained root).
   ZERO12VClasses: the run-level input classes of the ZERO12V harness and the top theorem from one named premise per class.
   The class predicates are CLJR's (in-progress-proofs/ffmpeg-cljr-main/theories/Composition/CljrPremises.v, copied
   with the tag renamed): both binaries run the same harness (tools/target_dec_fuzzer.c: option trailer in the last
   1024 bytes, av_image_check_size on the trailer dimensions, max_pixels 2^24, bits_per_coded_sample), and ZERO12V's
   positive-class entry walk was ported from CLJR's (via R210) with the same class conditions (CF_POSITIVE ++
   frame_entry_conds).  ZERO12V's own decode_init failure (width & 3 <> 0, -22) is INSIDE C_open: the entry walk runs
   aura_decode_init inline and its failure return is an ordinary path to avcodec_open2's failure and the harness exit
   (runs/zero12v-entry/PROGRESS.md, final state item 1).  Rule 10 (class boundaries tested on THIS binary) is open.
   Nothing here is proved about the binary: each premise is a statement still to be proved. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VHI.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ZERO12VHI.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VNetStart.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZNet.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation src0_msyms := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation tgt_API := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.tgt_API native_image_ctx) (only parsing).
Local Notation tgt_harness_contract_r := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZNet.tgt_harness_contract_r native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YM05 YO10 YI16 YK02 YK0o YK0s.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP08.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0i YL0s.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YI14 YI5b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YI5c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO05 YH03 YL00 YI06 YO09 YO0j YO0m YO0o YO0l YO0k YO03 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a YL1c.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer Require Statements.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib Require Import ZComplete ZAllocator ZNet.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.VFinish Require Import ExactBlocks.
From Stdlib Require Import Classical_Prop.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Import ZERO12VTop.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ZERO12VNetStart.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

(** The harness contract with leak count restricted to a class of calls given by the payload length n and the payload
    bytes pl (CljrPremises.cljr_contract_nl_onQ over ZERO12V's harness invariant). *)
Definition zero12v_contract_nl_onQ (IP : RunCeil -> astate -> Prop) (Bd : rbound) (Q : Z -> list byte -> Prop) : Prop :=
  forall (rc : RunCeil) (fx : FPState) L A regs mem md p n pl b (K : lleaf -> TSet),
  Q n pl ->
  lib_pre_xr (LS:=net_shape Bd) (SH:=src0_sink_head) (SK:=src0_sink) src0_msyms ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.tgt_API native_image_ctx) rc) (zero12v_HI zsegs) (IP rc)
    LIB_STACK EMPTY L A regs mem md RA_LIB p n pl b ->
  frm_zero fp_csr ->
  (forall (l : lleaf) (c' : config),
    (exists (fx' : FPState) L' A' regs' mem' md',
      c' = mkCfg (@mkst fx' regs' (Z_to_bv 64 RA_LIB) mem' (seg_rom zsegs)) md' /\
      frm_zero (@fp_csr fx') /\
      lib_post_xr (LS:=net_shape Bd) (SH:=src0_sink_head) (SK:=src0_sink) src0_msyms ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.tgt_API native_image_ctx) rc) (zero12v_HI zsegs)
        (IP rc) LIB_STACK L A regs mem md p n b l L' A' regs' mem' md' /\ zero12v_no_leak A A') ->
    realizes zsegs c' (K l)) ->
  realizes zsegs (mkCfg (mkst regs (Z_to_bv 64 LIBPC) mem (seg_rom zsegs)) md) (@LIBK (net_shape Bd) pl (m_fs md) K).

(** The option trailer (target_dec_fuzzer.c: the last 1024 bytes when size > 1024): width at offset 0, height at 4,
    bits_per_coded_sample at 16, each read little-endian and stored to an int. *)
Definition byte_at (pl : list byte) (o : Z) : Z := match nth_error pl (Z.to_nat o) with Some x => bv_unsigned x | None => 0 end.
Definition le32s (pl : list byte) (o : Z) : Z :=
  let u := byte_at pl o + 256 * byte_at pl (o + 1) + 2 ^ 16 * byte_at pl (o + 2) + 2 ^ 24 * byte_at pl (o + 3) in
  if u <? 2 ^ 31 then u else u - 2 ^ 32.
Definition trailer_w (n : Z) (pl : list byte) : Z := le32s pl (n - 1024).
Definition trailer_h (n : Z) (pl : list byte) : Z := le32s pl (n - 1020).
Definition trailer_bpcs (n : Z) (pl : list byte) : Z := le32s pl (n - 1008).
Definition dims_pass (w h : Z) : Prop := 0 < w /\ 0 < h /\ (w + 128) * (h + 128) < 2 ^ 28.

(** The run-level classes above 1024 bytes (CLJR's four; for ZERO12V, C_open contains decode_init's width & 3 failure). *)
Definition C_zeroed (n : Z) (pl : list byte) : Prop :=
  1024 < n /\ ~ dims_pass (trailer_w n pl) (trailer_h n pl) /\ 0 <= trailer_bpcs n pl.
Definition C_openfail_dims (n : Z) (pl : list byte) : Prop :=
  1024 < n /\ dims_pass (trailer_w n pl) (trailer_h n pl) /\ 2 ^ 24 < trailer_w n pl * trailer_h n pl.
Definition C_openfail_bpcs (n : Z) (pl : list byte) : Prop :=
  1024 < n /\ trailer_bpcs n pl < 0 /\
  ~ (dims_pass (trailer_w n pl) (trailer_h n pl) /\ 2 ^ 24 < trailer_w n pl * trailer_h n pl).
Definition C_open (n : Z) (pl : list byte) : Prop :=
  1024 < n /\ dims_pass (trailer_w n pl) (trailer_h n pl) /\ trailer_w n pl * trailer_h n pl <= 2 ^ 24 /\
  0 <= trailer_bpcs n pl.

Lemma large_cover : forall n pl, 1024 < n ->
  C_zeroed n pl \/ C_openfail_dims n pl \/ C_openfail_bpcs n pl \/ C_open n pl.
Proof.
intros n pl Hn. unfold C_zeroed, C_openfail_dims, C_openfail_bpcs, C_open.
destruct (classic (dims_pass (trailer_w n pl) (trailer_h n pl))) as [D|D].
- destruct (Z_lt_le_dec (2 ^ 24) (trailer_w n pl * trailer_h n pl)) as [M|M].
  + right; left. tauto.
  + destruct (Z_lt_le_dec (trailer_bpcs n pl) 0) as [Bn|Bn].
    * right; right; left. split; [exact Hn|]. split; [exact Bn|]. intros [_ Q]. clear - M Q. lia.
    * right; right; right. tauto.
- destruct (Z_lt_le_dec (trailer_bpcs n pl) 0) as [Bn|Bn].
  + right; right; left. split; [exact Hn|]. split; [exact Bn|]. intros [Q _]. exact (D Q).
  + left. tauto.
Qed.

Lemma zero12v_large_of_classes : forall IP Bd,
  zero12v_contract_nl_onQ IP Bd C_zeroed -> zero12v_contract_nl_onQ IP Bd C_openfail_dims ->
  zero12v_contract_nl_onQ IP Bd C_openfail_bpcs -> zero12v_contract_nl_onQ IP Bd C_open ->
  zero12v_contract_nl_on IP Bd (fun n => 1024 < n).
Proof.
intros IP Bd HZ HD HB HO rc fx L A regs mem md p n pl b K Hn.
destruct (large_cover n pl Hn) as [Q|[Q|[Q|Q]]];
  [exact (HZ rc fx L A regs mem md p n pl b K Q) | exact (HD rc fx L A regs mem md p n pl b K Q) |
   exact (HB rc fx L A regs mem md p n pl b K Q) | exact (HO rc fx L A regs mem md p n pl b K Q)].
Qed.

(** The positive class split at the walked range (CLJR ClassEquality.walked_open / open_length_split). *)
Definition walked_open (n : Z) (pl : list byte) : Prop := 1025 <= n <= 268435449 /\ C_open n pl.
Definition open_tail (n : Z) (pl : list byte) : Prop := C_open n pl /\ 268435450 <= n <= 268435455.
Lemma open_length_split : forall n pl, n < 2 ^ 28 -> C_open n pl -> walked_open n pl \/ open_tail n pl.
Proof.
intros n pl R Q. unfold walked_open, open_tail. destruct (Z_le_gt_dec n 268435449) as [H|H].
- left. split; [|exact Q]. destruct Q as [Q _]. clear - Q H. lia.
- right. split; [exact Q|]. change (n < 268435456) in R. clear - R H. lia.
Qed.

End NativeWorldImage.
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Import ZERO12VTop.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ZERO12VNetStart.
Open Scope Z_scope.

(** The class premises (one per class; CljrPremises' names with the tag renamed). *)
Definition zero12v_P_small : Prop := forall image : NativeRunImage, @zero12v_contract_nl_on image RIa BdA (fun n : Z => (n <= 1024)%Z).
Definition zero12v_P_zeroed : Prop := forall image : NativeRunImage, @zero12v_contract_nl_onQ image RIa BdA C_zeroed.
Definition zero12v_P_openfail_dims : Prop := forall image : NativeRunImage, @zero12v_contract_nl_onQ image RIa BdA C_openfail_dims.
Definition zero12v_P_openfail_bpcs : Prop := forall image : NativeRunImage, @zero12v_contract_nl_onQ image RIa BdA C_openfail_bpcs.
Definition zero12v_P_open : Prop := forall image : NativeRunImage, @zero12v_contract_nl_onQ image RIa BdA C_open.

(** The positive class from its walked range and its six-length tail (CLJR OpenRange.cljr_P_open_from_range_and_tail). *)
Theorem zero12v_P_open_from_range_and_tail :
  (forall image : NativeRunImage, @zero12v_contract_nl_onQ image RIa BdA walked_open) ->
  (forall image : NativeRunImage, @zero12v_contract_nl_onQ image RIa BdA open_tail) ->
  zero12v_P_open.
Proof.
intros Main Tail image rc fx L A regs mem md p n pl b K Q HP.
assert (R : n < 2 ^ 28).
{ destruct HP as [[HP _] _]. destruct HP as [_ [_ [_ [_ [R _]]]]]. exact R. }
destruct (open_length_split n pl R Q) as [W|T].
- exact (Main image rc fx L A regs mem md p n pl b K W HP).
- exact (Tail image rc fx L A regs mem md p n pl b K T HP).
Qed.

(** The top theorem from the five class premises: ZERO12VTop.zero12v_final_netbound (VNULL's driver bound RIa / BdA, whose
    driver-side establishment is proved) with the large half split into the four classes. *)
Theorem zero12v_top_of_classes :
  zero12v_P_small -> zero12v_P_zeroed -> zero12v_P_openfail_dims -> zero12v_P_openfail_bpcs -> zero12v_P_open ->
  Statements.plain_halts /\
  (forall image : NativeRunImage, @zero12v_contract_exact_on image RIa BdA (fun _ => True)).
Proof.
intros HS HZ HD HB HO. apply zero12v_final_netbound. constructor.
- exact HS.
- intro image. apply zero12v_large_of_classes; [apply HZ | apply HD | apply HB | apply HO].
Qed.
Print Assumptions zero12v_P_open_from_range_and_tail.
Print Assumptions zero12v_top_of_classes.

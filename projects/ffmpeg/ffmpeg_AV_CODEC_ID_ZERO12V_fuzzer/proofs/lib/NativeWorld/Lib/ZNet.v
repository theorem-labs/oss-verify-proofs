(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Trevor Hansen, 2026-11: written for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer; the whole-program step of
   ZComplete.v/ZAllocator.v (plain_halts_from_runtime_contracts_h, plain_halts_from_harness_h) restated over the
   harness contract with an allocator invariant RI (lib_contract_xr_all, Reusable/YL1c.v), and ZShape.v's trace
   lemmas restated over a net shape.  Its proofs follow those files'. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YI5c.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0g.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0i.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0j.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0s.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1c.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZComplete.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation HI := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1u.HI native_image_ctx) (only parsing).
Local Notation src0_msyms := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation tgt_API := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.tgt_API native_image_ctx) (only parsing).


(** Net per-call resource accounting.
    The harness contract's resource clause is the allocator invariant RI, assumed of the state at entry and
    re-established at return (YL1c.v), instead of a count of the call's allocations.  The shape net_shape Bd's room
    is only a bound on the payload, n < 2 ^ 28 (lib_room), which holds of every payload the driver hands over because
    the catalogue driver loads files of fewer than MAX_INPUT = 2 ^ 26 bytes (YO05.v). The bound after a call is the absolute
    bound Bd (lib_delta := fun _ _ => Bd), so the composition over the driver's 1-4 calls is trivial
    (net_room_calls).  The harness meets res_ok A' Bd at return
    from RI A' (with RI := WF /\ EMP /\ KB hmax Lm /\ |user_blocks| <= Ub and Bd := bnd Ub hmax Lm sb, by
    Bal7a.struct_res).  The driver must show RI at every leaf of its allocator tree (the premise RS). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import MustExit.
From OSSVerify.Core Require Import Shapes.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer Require Statements Images.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM05 YM0b YM02 YO0i YO0f YK11 YK15 YM06 YM02 YM05 YO0i YO0f YO0x.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YO05 YO09 YO06 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YI14 YI5b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YI5c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL01 YL04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0g YL0i YL0s YL0j YL1a YL1c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YO05 YO03 YO0p YO0j YO0m YO0n YO0o YO09 YO04 YO06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import TraceHalting ZTraceSpec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib Require Import ZComplete ZAllocator.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.
#[local] Existing Instance PropExec.fx0.

(** * The net shape *)
Definition net_shape (Bd : rbound) : lib_shape.
Proof.
refine {| LIBK := fun pl fs K => K (LL 0 fs []);
  lib_delta := fun n b => Bd; lib_room := fun b n => n < 2 ^ 28 |}.
intros pl fs K K' H. apply H.
Defined.
Lemma net_room_calls : forall Bd n k b, n < 2 ^ 28 -> @room_calls (net_shape Bd) n k b.
Proof. intros Bd n k. induction k; intros b Hn; cbn [room_calls lib_room lib_delta net_shape]; auto. Qed.
Lemma net_room_payload : forall Bd data b, dlen data < 268435456 -> @room_calls (net_shape Bd) (payload_len data) (calls data) b.
Proof.
intros Bd data b H. apply net_room_calls. pose proof (config_len_bound data) as Hc.
unfold payload_len, HDR_MIN in *. lia.
Qed.

Section t. Context {rc : YM05.RunCeil}. Variable Bd : rbound.
Lemma net_iter_identity : forall pl j K fs, lib_iter (LS:=net_shape Bd) pl j K fs = K fs.
Proof. intros pl j. induction j; intros; cbn [lib_iter LIBK net_shape ll_fs]; auto. Qed.
Lemma net_permitted_run : forall pl k fs, permitted_traces zallowed (run_shape (LS:=net_shape Bd) pl k fs).
Proof.
intros pl [|k] fs; cbn [run_shape LIBK net_shape ll_fs].
- apply permitted_ex. left; reflexivity.
- apply permitted_wr. rewrite net_iter_identity.
  unfold run_tail. destruct k; try apply permitted_wr; apply permitted_ex; left; reflexivity.
Qed.
Lemma net_permitted_leafX : forall data fs r, permitted_traces zallowed (leaf_shapeX (LS:=net_shape Bd) data fs r).
Proof.
intros data fs [dl a]. destruct dl; cbn [leaf_shapeX fst]; try apply zpermitted_leaf; apply net_permitted_run.
Qed.
Theorem net_SPECX_exits_allowed : forall inp, permitted_traces zallowed (SPECX (LS:=net_shape Bd) inp).
Proof.
intros inp. unfold SPECX, SPECX_args.
destruct (in_argv inp) as [|a [|p [|b rest]]]; try solve [apply zpermitted_diag].
destruct (classify_open p (in_fs inp)) as [| |data].
- apply zpermitted_diag.
- apply permitted_alt2; [apply zpermitted_diag|].
  unfold SPEC_dir. apply permitted_tset. intros [b s]. destruct b; apply zpermitted_diag.
- apply permitted_alt2; [apply zpermitted_diag|].
  unfold SPECX_loaded. apply permitted_tset. apply net_permitted_leafX.
Qed.
End t.

(** * The whole-program step over the contract with RI *)
(* RI may depend on the run ceiling, as the allocator's own predicates do *)
Definition tgt_runtime_contracts_r (HI : (word -> option byte) -> Prop) (RI : RunCeil -> astate -> Prop) (Bd : rbound) : Prop :=
  forall rc : RunCeil, exists API : @AllocAPI rc src0_msyms,
    AllocExtra src0_msyms (aa_MR API) /\
    lib_contract_xr_all (rc:=rc) (LS:=net_shape Bd)
      src0_msyms API HI (RI rc) LIBPC RA_LIB EMPTY LIB_STACK.
(* RI at every leaf of the driver's allocator tree, for every input file *)
Definition driver_RI (RI : RunCeil -> astate -> Prop) : Prop :=
  forall (rc : RunCeil) data, leaves (fun r => RI rc (snd r)) (driver_tree data).


(** * The same over the allocator in the library (ZAllocator.tgt_API) *)
Definition tgt_harness_contract_r (HI : (word -> option byte) -> Prop) (RI : RunCeil -> astate -> Prop) (Bd : rbound) : Prop :=
  forall rc : RunCeil,
  @lib_contract_xr_all rc (net_shape Bd) src0_msyms ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.tgt_API native_image_ctx) rc)
    src0_sink_head src0_sink HI (RI rc) LIBPC RA_LIB EMPTY LIB_STACK.


End NativeWorldImage.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import MustExit.
From OSSVerify.Core Require Import Shapes.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer Require Statements Images.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM05 YM0b YM02 YO0i YO0f YK11 YK15 YM06 YM02 YM05 YO0i YO0f YO0x.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YO05 YO09 YO06 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YI14 YI5b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YI5c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL01 YL04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0g YL0i YL0s YL0j YL1a YL1c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YO05 YO03 YO0p YO0j YO0m YO0n YO0o YO09 YO04 YO06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import TraceHalting ZTraceSpec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib Require Import ZComplete ZAllocator.
Import ListNotations.
Open Scope Z_scope.

(* Global official composition: specialize the proved family at the actual run. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage OfficialEntryFacts.
#[local] Existing Instance PropExec.fx0.

Theorem plain_halts_from_runtime_contracts_r : forall
  (HI : NativeRunImage -> (word -> option byte) -> Prop)
  (IP : NativeRunImage -> RunCeil -> astate -> Prop) Bd,
  (forall image, hi_local (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms image) (HI image)) ->
  (forall image, hw_check (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms image) = true) ->
  (forall image, HI_img (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms image) (HI image)) ->
  (forall image, driver_RI (IP image)) ->
  (forall image, @tgt_runtime_contracts_r image (HI image) (IP image) Bd) -> Statements.plain_halts.
Proof.
  intros HI IP Bd Hloc Hhw Himg RS HC. unfold Statements.plain_halts, halts_within_budget.
  intros [sp brk0 mbase rnd] inp Hentry Hinput Hbudget.
  apply (valid_entry_sv48 _ _ inp (valid_input_va_size inp Hinput)) in Hentry.
  destruct Hentry as [Hsp [Hbrk [Hmb [Hfits Hlau]]]].
  set (image := native_run_image inp sp mbase).
  assert (Hbrk_native : valid_brk (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs image) brk0).
  { apply valid_brk_actual_world. exact Hbrk. }
  set (rc := RunCeilOf (bv_unsigned sp) (valid_sp_window_for_ceil sp Hsp)).
  destruct (HC image rc) as [API [AX LX]].
  change (must_exit_in_at_cfg forced_only_cfg (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs image) zallowed
    (init_config (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs image) Plain.M.init_pc Plain.M.phdrs
      sp brk0 mbase rnd Budgets.Standard.lim_source inp)).
  eapply realizes_must_exit_forced_closed with (T:=SPECX (LS:=net_shape Bd) inp).
  - apply (src0_realizes_specX (native_image_ctx:=image) (rc:=rc) (LS:=net_shape Bd)
      API AX (HI image) (IP image rc) LX (RS image rc) (Hloc image) (Hhw image) (Himg image)
      driver_obligationsX_proved (fun data H => net_room_payload Bd data _ H) sp brk0 mbase rnd
      Budgets.Standard.lim_source inp Hsp Hbrk_native Hmb (valid_input_launch inp Hinput) Hlau Hinput).
    + apply SRC_LIM_MIN_le_source.
    + unfold rc. apply ceil_of_top_run.
  - unfold permitted_halt. cbn [init_config cfg_model init_model]. exact I.
  - apply net_SPECX_exits_allowed.
Qed.

Theorem plain_halts_from_harness_r : forall
  (HI : NativeRunImage -> (word -> option byte) -> Prop)
  (IP : NativeRunImage -> RunCeil -> astate -> Prop) Bd,
  (forall image, hi_local (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms image) (HI image)) ->
  (forall image, hw_check (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms image) = true) ->
  (forall image, HI_img (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms image) (HI image)) ->
  (forall image, driver_RI (IP image)) ->
  (forall image, @tgt_harness_contract_r image (HI image) (IP image) Bd) -> Statements.plain_halts.
Proof.
  intros HI IP Bd Hloc Hhw Himg RS H.
  apply (plain_halts_from_runtime_contracts_r HI IP Bd Hloc Hhw Himg RS).
  intros image rc. exists (@tgt_API image rc). split.
  - apply tgt_allocator_extra.
  - apply H.
Qed.

(* SPDX-License-Identifier: MIT *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/ZComplete.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and the glue names that carried the source's name (adpcm_ prefix) made generic (tgt_ prefix). *)
(* Modified by Trevor Hansen, 2026-11: the whole-program step also taken over the harness contract with a harness-state invariant HI (Reusable/YL0i.v), given that HI is local to the harness's written globals, that those globals pass hw_check, and that HI holds of the image's bytes of them (plain_halts_from_runtime_contracts_h); the old step is now its instance with HI := True. *)
(* Modified by Trevor Hansen, 2026-11: the driver theorem (YL0j.v) now takes the harness contract with an allocator invariant RI (YL1c.v); the theorems here use it with RI := True (leaves_true). *)
(* Modified by Trevor Hansen, 2026-11: the harness's lib_shape is VNULL's (ZShape.vnull_shape: room for and a bound after 5 small allocations per call) in place of the checksum harness's. *)
(* Modified by Trevor Hansen, 2026-11: ROOMX passed in the form YL0j.v now takes (for files of fewer than 2 ^ 28 bytes). *)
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
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation src0_msyms := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).






(** Composition for the unchanged full catalog statement.
    The remaining runtime contracts below are premises to be proved, not axioms
    and not an accepted proof of plain_halts. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import MustExit.
From OSSVerify.Core Require Import Shapes.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer Require Statements Images.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM05 YM0b YO0i YO0f YM02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YO05 YO09 YO06 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YI14 YI5b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YI5c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL01.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0g YL0i YL0s YL0j YL1a YL1c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import TraceHalting ZTraceSpec ZShape.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.
#[local] Existing Instance PropExec.fx0.
Lemma leaves_true {S A : Type} (t : itree S A) : leaves (fun _ => True) t.
Proof. induction t; cbn; auto. Qed.
Definition tgt_runtime_contracts : Prop :=
  forall rc : RunCeil, exists API : @AllocAPI rc src0_msyms,
    AllocExtra src0_msyms (aa_MR API) /\
    lib_contract_x_all (rc:=rc) (LS:=vnull_shape)
      src0_msyms API LIBPC RA_LIB EMPTY LIB_STACK.
Lemma checksum_room_calls : forall n k b,
  @room_calls checksum_shape n k b.
Proof. intros n k. induction k; intros b; cbn [room_calls lib_room lib_delta checksum_shape]; auto. Qed.
Lemma valid_sp_window_for_ceil : forall sp,
  valid_sp sp -> sp_window_lo <= bv_unsigned sp <= sp_window_hi.
Proof. intros sp [Hlo [Hhi Hal]]. auto. Qed.
Definition tgt_runtime_contracts_h (HI : (word -> option byte) -> Prop) : Prop :=
  forall rc : RunCeil, exists API : @AllocAPI rc src0_msyms,
    AllocExtra src0_msyms (aa_MR API) /\
    lib_contract_xh_all (rc:=rc) (LS:=vnull_shape)
      src0_msyms API HI LIBPC RA_LIB EMPTY LIB_STACK.



End NativeWorldImage.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import MustExit.
From OSSVerify.Core Require Import Shapes.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer Require Statements Images.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM05 YM0b YO0i YO0f YM02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YO05 YO09 YO06 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YI14 YI5b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YI5c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL01.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0g YL0i YL0s YL0j YL1a YL1c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import TraceHalting ZTraceSpec ZShape.
Import ListNotations.
Open Scope Z_scope.

(* Global official composition: specialize the proved family at the actual run. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage OfficialEntryFacts.
#[local] Existing Instance PropExec.fx0.

Theorem plain_halts_from_runtime_contracts_h : forall HI : NativeRunImage -> (word -> option byte) -> Prop,
  (forall image, hi_local (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms image) (HI image)) ->
  (forall image, hw_check (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms image) = true) ->
  (forall image, HI_img (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms image) (HI image)) ->
  (forall image, @tgt_runtime_contracts_h image (HI image)) -> Statements.plain_halts.
Proof.
  intros HI Hloc Hhw Himg HC. unfold Statements.plain_halts, halts_within_budget.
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
  eapply realizes_must_exit_forced_closed with (T:=SPECX (LS:=vnull_shape) inp).
  - apply (src0_realizes_specX (native_image_ctx:=image) (rc:=rc) (LS:=vnull_shape)
      API AX (HI image) (fun _ => True)
      (lib_contract_xr_all_of_xh _ _ _ _ _ _ _ LX) (fun data => leaves_true _)
      (Hloc image) (Hhw image) (Himg image)
      driver_obligationsX_proved (fun data _ => vnull_ROOMX data) sp brk0 mbase rnd
      Budgets.Standard.lim_source inp Hsp Hbrk_native Hmb (valid_input_launch inp Hinput) Hlau Hinput).
    + apply SRC_LIM_MIN_le_source.
    + unfold rc. apply ceil_of_top_run.
  - unfold permitted_halt. cbn [init_config cfg_model init_model]. exact I.
  - apply vnull_SPECX_exits_allowed.
Qed.

Theorem plain_halts_from_runtime_contracts :
  (forall image, @tgt_runtime_contracts image) -> Statements.plain_halts.
Proof.
  intros HC. apply (plain_halts_from_runtime_contracts_h (fun _ _ => True)).
  - intros image. apply hi_local_true.
  - intros image. vm_compute. reflexivity.
  - intros image. apply HI_img_true.
  - intros image rc. destruct (HC image rc) as [API [AX LX]].
    exists API. split; [exact AX|]. apply lib_contract_xh_all_of_x, LX.
Qed.

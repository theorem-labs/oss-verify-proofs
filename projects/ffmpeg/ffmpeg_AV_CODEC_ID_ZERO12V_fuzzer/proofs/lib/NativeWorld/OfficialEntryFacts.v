From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import MustExit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.StartupScratch Require NativeRunSegments.

Lemma valid_brk_native_run : forall segs inp sp mbase brk,
valid_brk (run_segments segs inp sp mbase) brk <-> valid_brk segs brk.
Proof.
intros. unfold valid_brk. rewrite NativeRunSegments.run_segments_reserved. reflexivity.
Qed.
Lemma valid_brk_actual_world : forall inp sp mbase brk,
valid_brk loader_segments brk ->
valid_brk (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs (native_run_image inp sp mbase)) brk.
Proof. intros. apply valid_brk_native_run. exact H. Qed.

Lemma official_obligation_actual_world : forall cfg allowed lim pc ph sp brk mbase draw inp,
must_exit_in_scfg cfg allowed (mkImage loader_segments pc ph) lim (mkEntry sp brk mbase draw) inp
= must_exit_in_at_cfg cfg (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs (native_run_image inp sp mbase)) allowed
 (init_config (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs (native_run_image inp sp mbase)) pc ph sp brk mbase draw lim inp).
Proof. intros. reflexivity. Qed.

Lemma official_initial_model : forall pc ph sp brk mbase draw lim inp,
cfg_model (init_config (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs (native_run_image inp sp mbase)) pc ph sp brk mbase draw lim inp)
= cfg_model (init_config loader_segments pc ph sp brk mbase draw lim inp).
Proof. intros. apply NativeRunSegments.run_initial_model. Qed.
Definition official_entry_bundle := (valid_brk_actual_world, official_obligation_actual_world, official_initial_model).
Print Assumptions official_entry_bundle.

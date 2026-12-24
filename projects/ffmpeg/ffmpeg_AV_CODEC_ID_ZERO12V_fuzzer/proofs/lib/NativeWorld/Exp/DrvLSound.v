From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2PmSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Sound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Lem.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Site.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Sound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvCoal.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvMR.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPost.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPostS.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset0.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset1.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmGlue.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RnBig0.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation FNULL_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPost.FNULL_ok native_image_ctx) (only parsing).
Local Notation FREE_POST_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPost.FREE_POST_ok native_image_ctx) (only parsing).
Local Notation G10 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY01.G10 native_image_ctx) (only parsing).
Local Notation HI := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1u.HI native_image_ctx) (only parsing).
Local Notation HI1 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN06.HI1 native_image_ctx) (only parsing).
Local Notation HL1 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0n.HL1 native_image_ctx) (only parsing).
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
Local Notation HW' := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN06.HW' native_image_ctx) (only parsing).
Local Notation Ha0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.Ha0 native_image_ctx) (only parsing).
Local Notation Hbs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hbs native_image_ctx) (only parsing).
Local Notation Hin := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.Hin native_image_ctx) (only parsing).
Local Notation Hmd := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hmd native_image_ctx) (only parsing).
Local Notation Hn := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hn native_image_ctx) (only parsing).
Local Notation Inv2 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Sound.Inv2 native_image_ctx) (only parsing).
Local Notation Inv_add_cond := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.Inv_add_cond native_image_ctx) (only parsing).
Local Notation Inv_coalesce := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.Inv_coalesce native_image_ctx) (only parsing).
Local Notation MC_siteA := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLSite.MC_siteA native_image_ctx) (only parsing).
Local Notation MR_RUN_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvMR.MR_RUN_ok native_image_ctx) (only parsing).
Local Notation MS_siteA := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLSite.MS_siteA native_image_ctx) (only parsing).
Local Notation PM_SOME_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPostS.PM_SOME_ok native_image_ctx) (only parsing).
Local Notation REA_NULL_ok5 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Sound.REA_NULL_ok5 native_image_ctx) (only parsing).
Local Notation drive6_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLDefs.drive6_ok native_image_ctx) (only parsing).
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation free_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints native_image_ctx) (only parsing).
Local Notation free_hints_spec := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.free_hints_spec native_image_ctx) (only parsing).
Local Notation free_site_hw := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.free_site_hw native_image_ctx) (only parsing).
Local Notation pm_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check native_image_ctx) (only parsing).
Local Notation pm_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints native_image_ctx) (only parsing).
Local Notation pm_hints_spec := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.pm_hints_spec native_image_ctx) (only parsing).
Local Notation pm_site04 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2PmSite.pm_site04 native_image_ctx) (only parsing).
Local Notation rn_check5 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.rn_check5 native_image_ctx) (only parsing).
Local Notation rn_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.rn_hints native_image_ctx) (only parsing).
Local Notation rn_hints_spec := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRSound.rn_hints_spec native_image_ctx) (only parsing).
Local Notation run_stopsP := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.run_stopsP native_image_ctx) (only parsing).
Local Notation run_stopsP_sound := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Lem.run_stopsP_sound native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation wr_checkb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
(* Soundness of drive6_ok (DrvLDefs): Drv5Sound.drive5_sound with joins (JoinSound) and loops.
   The induction carries, for the stack of targets ts with budgets gs, a continuation per target (tsem): from any
   state the target covers (Inv2 under an env that agrees with the reference env Ef on the frozen atoms outside the
   target; for a loop target also with a smaller rank than Ef's), the machine realizes T.  The frozen atoms are the
   measure atoms of the loops on the stack; they lie below k, so the call sites keep them (env_agree k), and a goto's
   renaming fixes those of the loops outside its target.
   A loop is proved by an induction on a bound r of the head's rank: the body's continuation for its own head is the
   induction hypothesis at r - 1, with budget Bf (r - 1), Bf r = f^(r+1)(0), f x = the body's cost when the way back
   costs x. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a YL1b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK AvSite PmGlue PmPre AlPre PmSiteA PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvSound DrvPost DrvPostS DrvCoal DrvMR.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResA ResB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv2PmSite Drv2Defs Drv2Sound.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ReaSite.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaRes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require YN2b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvRDefs DrvRSound.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Mset0 Mset1 RnBig0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import RnBig1.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv5Defs Drv5Lem Drv5Site Drv5Sound DrvLSite.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN3v YL0c YL0a.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov LoopX JoinCov.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import JoinSound DrvLDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require JoinDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

(* ---------- frozen atoms ---------- *)
Definition fagree (fz : list nat) (E E' : env) : Prop := (forall a, In a fz -> ew E' a = ew E a) /\ ed E' = ed E.

Lemma fagree_refl : forall fz E, fagree fz E E.
Proof. intros fz E. split; reflexivity. Qed.
Lemma fagree_trans : forall fz E1 E2 E3, fagree fz E1 E2 -> fagree fz E2 E3 -> fagree fz E1 E3.
Proof. intros fz E1 E2 E3 [H1 D1] [H2 D2]. split; [intros a Ha; rewrite (H2 a Ha); exact (H1 a Ha) | congruence]. Qed.
Lemma fagree_sub : forall fz fz' E E', (forall a, In a fz' -> In a fz) -> fagree fz E E' -> fagree fz' E E'.
Proof. intros fz fz' E E' Hi [H D]. split; [intros a Ha; exact (H a (Hi a Ha)) | exact D]. Qed.
Lemma fz_lt_In : forall fz k a, fz_lt fz k = true -> In a fz -> (a < k)%nat.
Proof. intros fz k a H Ha. unfold fz_lt in H. rewrite forallb_forall in H. apply Nat.ltb_lt. exact (H a Ha). Qed.
Lemma fz_lt_mono : forall fz k k', fz_lt fz k = true -> (k <= k')%nat -> fz_lt fz k' = true.
Proof.
intros fz k k' H Hk. unfold fz_lt. rewrite forallb_forall. intros a Ha. apply Nat.ltb_lt.
pose proof (fz_lt_In fz k a H Ha). lia.
Qed.
Lemma fz_lt_app : forall l1 l2 k, fz_lt l1 k = true -> fz_lt l2 k = true -> fz_lt (l1 ++ l2) k = true.
Proof. intros l1 l2 k H1 H2. unfold fz_lt in *. rewrite forallb_app, H1, H2. reflexivity. Qed.
(* the call sites keep every atom below k *)
Lemma fagree_step : forall fz Ef E E' k, fagree fz Ef E -> fz_lt fz k = true -> env_agree k E E' -> fagree fz Ef E'.
Proof.
intros fz Ef E E' k [H D] Hl [HA HD]. split; [|congruence].
intros a Ha. rewrite (HA a (fz_lt_In fz k a Hl Ha)). exact (H a Ha).
Qed.
Lemma fagree_ren : forall fz Ef E s, fagree fz Ef E -> (forall n, In n fz -> ew (renv E s) n = ew E n) ->
  fagree fz Ef (renv E s).
Proof. intros fz Ef E s [H D] Hf. split; [intros a Ha; rewrite (Hf a Ha); exact (H a Ha) | exact D]. Qed.

Lemma offs_pd : forall fz v, (forall a, In a (sv_offs v) -> In a fz) ->
  sv_atoms_pd (fun n => existsb (Nat.eqb n) fz) (fun _ => true) v = true.
Proof.
intros fz v. induction v; cbn [sv_offs sv_atoms_pd]; intros H; try reflexivity;
repeat rewrite andb_true_iff; repeat split;
try (first [apply IHv1 | apply IHv2 | apply IHv3 | apply IHv]; intros a Ha; apply H; rewrite ?in_app_iff; tauto).
apply existsb_exists. exists n. split; [apply H; left; reflexivity | apply Nat.eqb_refl].
Qed.
Lemma sv_offs_denot : forall E E' v, (forall a, In a (sv_offs v) -> ew E' a = ew E a) -> ed E' = ed E ->
  sv_denot E' v = sv_denot E v.
Proof.
intros E E' v HA HD. apply (sv_denot_agree_pd (fun n => existsb (Nat.eqb n) (sv_offs v)) (fun _ => true)).
- split; [|intros d _; rewrite HD; reflexivity].
  intros n Hn. apply existsb_exists in Hn as (x & Hx & Hb). apply Nat.eqb_eq in Hb. subst x. exact (HA n Hx).
- apply offs_pd. tauto.
Qed.
Lemma rank_agree : forall E E' m, (forall a, In a (meas_atoms m) -> ew E' a = ew E a) -> ed E' = ed E ->
  rank E' m = rank E m.
Proof. intros E E' [v|v b] HA HD; cbn [rank meas_atoms] in *; rewrite (sv_offs_denot E E' v HA HD); reflexivity. Qed.
Lemma rank_fagree : forall fz E E' m, fagree fz E E' -> (forall a, In a (meas_atoms m) -> In a fz) ->
  rank E' m = rank E m.
Proof. intros fz E E' m [H D] Hi. apply rank_agree; [intros a Ha; exact (H a (Hi a Ha)) | exact D]. Qed.

Lemma meas_bnd_sound : forall E G m mb, facts_ok E G -> meas_bnd G m mb = true -> (rank E m <= mb)%nat.
Proof.
intros E G [v|v b] mb HG H; cbn [meas_bnd rank] in *;
destruct (sv_range G v) as [[l h]|] eqn:Hs; try discriminate;
pose proof (sv_range_sound E G v l h HG Hs) as Hr.
- apply andb_prop in H as [H0 H1]. apply Z.leb_le in H0. apply Z.leb_le in H1. lia.
- apply Z.leb_le in H. lia.
Qed.

Lemma tfz_skipn : forall i ts a, In a (tfz (skipn i ts)) -> In a (tfz ts).
Proof.
induction i as [|i IH]; intros ts a H; [exact H|]. destruct ts as [|t ts]; [exact H|].
cbn [skipn] in H. unfold tfz in *. cbn [flat_map]. apply in_or_app. right. exact (IH ts a H).
Qed.
Lemma tfz_nth : forall i ts t a, nth_error ts i = Some t -> In a (tfz1 t) -> In a (tfz (skipn i ts)).
Proof.
induction i as [|i IH]; intros ts t a Hn Ha; destruct ts as [|t' ts]; try discriminate.
- injection Hn as ->. cbn [skipn]. unfold tfz. cbn [flat_map]. apply in_or_app. left. exact Ha.
- cbn [skipn]. exact (IH ts t a Hn Ha).
Qed.

Section m. Context {fx : FPState} {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis PMR : forall fx' : FPState, @pm16_realizes fx' rc B MR PM_ENTRY REPL.
Hypothesis TABS : forall L A m md E, MR L A m md -> chunk_ok zsegs E m 0 (mkChunk TDEB (CImg TLEN)).
Hypothesis RN : forall fx' : FPState, @realloc_null_realizes fx' rc B MR.
Variable thr N : Z.
Variable xs : list Z.
Variable Fin : astate -> Prop.
Definition RI6 (j : nat) (A : astate) : Prop :=
forall evs, sizes_leRB N evs -> (nmalR evs <= j)%nat -> side_okRB A evs Fin.
Lemma RI6_mono : forall j j' A, (j' <= j)%nat -> RI6 j A -> RI6 j' A.
Proof. intros j j' A Hle H evs Hs Hn. apply H; [exact Hs | lia]. Qed.

Variable T : TSet.
Variable leaf_chk : nat -> list (nat * Z) -> sstate -> bool.
Hypothesis LEAF6 : forall k gb ss E ms md L A, leaf_chk k gb ss = true -> Inv2 API E ss ms md L A gb k -> Fin A ->
  realizes zsegs (mkCfg ms md) T.

(* ---------- the targets' continuations ---------- *)
Definition tcomp (t : target) (fz : list nat) (g : nat) (Ef : env) : Prop :=
match t with
| TJ J kJ gbJ => forall E ms md L A, Inv2 API E J ms md L A gbJ kJ -> fagree fz Ef E -> RI6 g A ->
    realizes zsegs (mkCfg ms md) T
| TL P kI gbI m => forall E ms md L A, Inv2 API E P ms md L A gbI kI -> fagree fz Ef E ->
    (rank E m < rank Ef m)%nat -> RI6 g A -> realizes zsegs (mkCfg ms md) T
end.
Fixpoint tsem (ts : list target) (gs : list nat) (Ef : env) : Prop :=
match ts, gs with
| [], _ => True
| t :: ts', g :: gs' => tcomp t (tfz ts') g Ef /\ tsem ts' gs' Ef
| _ :: _, [] => False
end.

Lemma tcomp_agree : forall t fz g Ef Ef', tcomp t fz g Ef -> fagree (tfz1 t ++ fz) Ef Ef' -> tcomp t fz g Ef'.
Proof.
intros [J kJ gbJ | P kI gbI m] fz g Ef Ef' H Ha0;
pose proof (fagree_sub _ fz _ _ (fun a Hin => in_or_app _ _ a (or_intror Hin)) Ha0) as Ha; cbn [tcomp] in *.
- intros E ms md L A HI Hf HR. exact (H E ms md L A HI (fagree_trans fz _ _ _ Ha Hf) HR).
- intros E ms md L A HI Hf Hr HR. apply (H E ms md L A HI (fagree_trans fz _ _ _ Ha Hf)); [|exact HR].
  rewrite <- (rank_fagree _ Ef Ef' m Ha0 (fun a Hin => in_or_app _ _ a (or_introl Hin))). exact Hr.
Qed.
Lemma tsem_agree : forall ts gs Ef Ef', tsem ts gs Ef -> fagree (tfz ts) Ef Ef' -> tsem ts gs Ef'.
Proof.
induction ts as [|t ts IH]; intros gs Ef Ef' H Ha; [exact I|]. destruct gs as [|g gs]; [destruct H|].
destruct H as [Ht Hs]. split.
- exact (tcomp_agree t _ g Ef Ef' Ht Ha).
- apply (IH gs Ef Ef' Hs). apply (fagree_sub _ _ _ _ (fun a Hin => in_or_app _ _ a (or_intror Hin)) Ha).
Qed.
Lemma tsem_nth : forall i ts gs Ef t, tsem ts gs Ef -> nth_error ts i = Some t ->
  tcomp t (tfz (skipn (S i) ts)) (nth i gs 0%nat) Ef.
Proof.
induction i as [|i IH]; intros ts gs Ef t H Hn; destruct ts as [|t' ts]; try discriminate;
destruct gs as [|g gs]; try (destruct H; fail).
- injection Hn as ->. exact (proj1 H).
- exact (IH ts gs Ef t (proj2 H) Hn).
Qed.

(* the invariant moves to the target state, and the renaming fixes the frozen atoms *)
Lemma Inv2_goto6 : forall s J L E ms md Ly A gb k fz, goto6_ok s J L gb fz = true -> Inv2 API E L ms md Ly A gb k ->
  Inv2 API (renv E s) J ms md Ly A gb k /\ (forall n, In n fz -> ew (renv E s) n = ew E n).
Proof.
intros s J L E ms md Ly A gb k fz Hg ((HS & HSA & HMR & HW & HB & HH) & Hid).
unfold goto6_ok in Hg. apply andb_prop in Hg as [Hc Ha].
destruct (ss_covers3_sound zsegs _ s J L E ms Hc HS) as (HS' & Hfix & _).
split; [|intros n Hn; apply Hfix; rewrite !in_app_iff; tauto].
split; [| exact Hid]. split; [exact HS'|]. split.
- apply (anch_sub_sound E _ (ss_facts L) _ HSA Ha). intros n Hn. apply Hfix. rewrite !in_app_iff. tauto.
- split; [exact HMR|]. split; [exact HW|]. split; [exact HB|].
  apply (HeapInv_fix E _ Ly A gb k HH). intros n Hn. apply Hfix. rewrite !in_app_iff. tauto.
Qed.

Lemma node_run6 : forall fuel stop E ss ms md L A gb k s1 st,
Inv2 API E ss ms md L A gb k -> wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss) = true ->
anch_eqb (ss_facts ss) (ss_facts s1) = true -> run_stopsP fuel stop ss = (s1, st) -> st <> RS_ecall ->
(forall ms1, Inv2 API E s1 ms1 md L A gb k -> realizes zsegs (mkCfg ms1 md) T) -> realizes zsegs (mkCfg ms md) T.
Proof.
intros fuel stop E ss ms md L A gb k s1 st ((HS & HSA & HMR & HW & HB & HH) & Hid) Hwr Han Hrun Hne HK.
destruct (run_stopsP_sound fuel stop E ss s1 st ms HS Hrun) as (ms1 & Hms & HS1 & Hsk & Hfr).
assert (HS1' : st_okF zsegs E s1 ms1) by (destruct st; [exact HS1 | exfalso; apply Hne; reflexivity | exact HS1]).
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh & Hlz & _).
apply (rz_msteps zsegs ms ms1 md T Hh Hlz Hms). apply HK.
split; [| exact Hid]. split; [exact HS1'|]. split; [exact (anch_eqb_sound E _ _ Han HSA)|].
split; [| exact (conj HW (conj HB HH))].
destruct HS as (_ & _ & _ & _ & _ & _ & _ & _ & HG). destruct HS1' as (_ & _ & _ & _ & _ & _ & _ & HM1 & _).
exact (MR_RUN_ok MR LAWS AX E (ss_facts ss) gb k L A (ms_mem ms) (ms_mem ms1) md (ss_mem ss) (ss_mem s1) HH HMR HG HSA Hwr Hfr Hsk HM1).
Qed.

Lemma Inv2_coal : forall E ss0 ms md L A gb k, Inv2 API E ss0 ms md L A gb k -> Inv2 API E (coalesce_ss ss0) ms md L A gb k.
Proof.
intros E ss0 ms md L A gb k (HI0 & Hid). split; [| exact Hid].
exact (Inv_coalesce API (fun E m rs H => mem_ok_coalesce zsegs E m rs H) E ss0 ms md L A gb k HI0).
Qed.

Theorem drive6_sound : forall c ts gs Ef ss0 k gb E ms md L A j,
drive6_ok leaf_chk thr N xs ts c ss0 k gb = true -> Inv2 API E ss0 ms md L A gb k ->
fagree (tfz ts) Ef E -> fz_lt (tfz ts) k = true ->
(cert6_allocs gs c <= j)%nat -> RI6 j A -> tsem ts gs Ef ->
realizes zsegs (mkCfg ms md) T.
Proof.
induction c as [| t IHt f IHf | cs IHs | c' IH | c' IH | cs IHr | c' IHm | c' IHc | J kJ gbJ sub IHsub rest IHrest
  | m mb body IHb | i s];
intros ts gs Ef ss0 k gb E ms md L A j Hd HI0 Hfa Hfl Hm HR HT.
(* the join: rest once from J, then sub with J as the innermost target *)
9:{ cbn [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLDefs.drive6_ok cert6_allocs] in Hd, Hm. apply andb_prop in Hd as [Hd Hs]. apply andb_prop in Hd as [Hkj Hr].
  apply (IHsub (TJ J kJ gbJ :: ts) (cert6_allocs gs rest :: gs) Ef ss0 k gb E ms md L A j Hs HI0 Hfa Hfl Hm HR).
  split; [| exact HT]. cbn [tcomp]. intros E' ms' md' L' A' HI' Hfa' HR'.
  exact (IHrest ts gs Ef J kJ gbJ E' ms' md' L' A' (cert6_allocs gs rest) Hr HI' Hfa' Hkj (le_n _) HR' HT). }
(* the loop: induction on a bound of the head's rank *)
9:{ cbn [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLDefs.drive6_ok cert6_allocs] in Hd, Hm.
  revert Hd. destruct (run_stopsP 1 (fun _ => false) (coalesce_ss ss0)) as [s1 st] eqn:Hrun. intros Hd.
  apply andb_prop in Hd as [Hd Hb]. apply andb_prop in Hd as [Hd Han]. apply andb_prop in Hd as [Hd Hwr].
  apply andb_prop in Hd as [Hmb Hml].
  destruct st as [| |why]; [| discriminate Hb | discriminate Hb].
  set (f := fun x => cert6_allocs (x :: gs) body) in *.
  assert (Hfl' : fz_lt (tfz (TL ss0 k gb m :: ts)) k = true) by exact (fz_lt_app _ _ k Hml Hfl).
  assert (CL : forall r E1 ms1 md1 L1 A1, Inv2 API E1 ss0 ms1 md1 L1 A1 gb k -> fagree (tfz ts) Ef E1 ->
    (rank E1 m <= r)%nat -> RI6 (Nat.iter (S r) f 0%nat) A1 -> realizes zsegs (mkCfg ms1 md1) T).
  { induction r as [|r IHr]; intros E1 ms1 md1 L1 A1 HI1 Hfa1 Hr1 HR1;
    apply (node_run6 1 (fun _ => false) E1 _ ms1 md1 L1 A1 gb k s1 RS_running (Inv2_coal E1 ss0 ms1 md1 L1 A1 gb k HI1)
      Hwr Han Hrun ltac:(discriminate));
    intros ms2 HI2.
    - apply (IHb (TL ss0 k gb m :: ts) (0%nat :: gs) E1 s1 k gb E1 ms2 md1 L1 A1 _ Hb HI2 (fagree_refl _ _) Hfl'
        (le_n _) HR1).
      split; [| exact (tsem_agree ts gs Ef E1 HT Hfa1)].
      cbn [tcomp]. intros E' ms' md' L' A' _ _ Hrk _. lia.
    - apply (IHb (TL ss0 k gb m :: ts) (Nat.iter (S r) f 0%nat :: gs) E1 s1 k gb E1 ms2 md1 L1 A1 _ Hb HI2
        (fagree_refl _ _) Hfl' (le_n _) HR1).
      split; [| exact (tsem_agree ts gs Ef E1 HT Hfa1)].
      cbn [tcomp]. intros E' ms' md' L' A' HI' Hfa' Hrk HR'.
      exact (IHr E' ms' md' L' A' HI' (fagree_trans _ _ E1 _ Hfa1 Hfa') ltac:(lia) HR'). }
  apply (CL mb E ms md L A HI0 Hfa).
  - destruct HI0 as ((HS & _) & _). destruct HS as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
    exact (meas_bnd_sound E _ m mb HG Hmb).
  - exact (RI6_mono j _ A Hm HR). }
all: cbn [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLDefs.drive6_ok cert6_allocs] in Hd, Hm;
pose proof (Inv2_coal E ss0 ms md L A gb k HI0) as HI;
revert Hd; destruct (run_stopsP FUEL (stop6 thr xs ts) (coalesce_ss ss0)) as [s1 st] eqn:Hrun; intros Hd;
apply andb_prop in Hd as [Hd Hc]; apply andb_prop in Hd as [Hwr Han];
(destruct st as [| |why]; [| cbv beta iota in Hc; discriminate Hc | destruct why]); try (cbv beta iota in Hc; discriminate Hc).
- (* leaf *)
apply (node_run6 _ _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. apply (LEAF6 k gb s1 E ms1 md L A Hc HI1).
exact (HR [] (sizes_leRB_nil N) ltac:(cbn; lia)).
- (* branch *)
apply andb_prop in Hc as [Ht Hf].
apply (node_run6 _ _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 (HI1 & Hid). pose proof HI1 as (HS1 & _).
apply (st_okF_branch zsegs E s1 ms1 _ c a b HS1); intros _ HSc.
+ apply (IHt ts gs Ef _ k gb E ms1 md L A j Ht (conj (Inv_add_cond API E s1 ms1 md L A gb k _ HI1 HSc) Hid) Hfa Hfl);
    [lia | exact HR | exact HT].
+ apply (IHf ts gs Ef _ k gb E ms1 md L A j Hf (conj (Inv_add_cond API E s1 ms1 md L A gb k _ HI1 HSc) Hid) Hfa Hfl);
    [lia | exact HR | exact HT].
- (* posix_memalign: the block *)
destruct (pm_hints s1 k) as [pi|] eqn:Hpi; [|discriminate Hc].
apply andb_prop in Hc as [Hc Hs]. apply andb_prop in Hc as [Hpc HN]. apply Z.leb_le in HN.
destruct j as [|j]; [lia|].
apply (node_run6 _ _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as ((HS1 & HSA1 & HMR1 & HW & HB & HH) & Hid).
destruct (pm_hints_spec s1 k pi Hpi) as (H12 & Hst0 & Hst2).
pose proof Hpc as Hpc'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check in Hpc'. repeat rewrite andb_true_iff in Hpc'.
destruct Hpc' as (((((((Hck & Hat) & Hn0) & Hn1) & Hz) & Hfr) & HK) & Hsep).
apply Z.ltb_lt in Hn0. apply Z.ltb_lt in Hn1.
assert (HRm : side_okRB A [RMalloc (pi_n pi)] Fin)
  by (apply HR; [apply sizes_leRB_mal; [lia | apply sizes_leRB_nil] | cbn; lia]).
destruct HRm as (Hok & _ & _ & _ & _ & _).
pose proof (st_okF_to_legacy zsegs E s1 ms1 HS1) as HL1.
apply ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2PmSite.pm_site04 native_image_ctx) (fp_of ms1) rc B MR LAWS AX PM_ENTRY REPL (PMR (fp_of ms1)) E s1 ms1 md L A (pi_n pi) (pi_sp pi)
  (pi_slot pi) DKEEP gb k (pi_l0 pi) (pi_l1 pi) (pi_rs0 pi) (pi_rs2 pi) (pi_ra pi) T HL1 HSA1 Hck Hst0 Hst2 Hat
  HMR1 HW HB).
+ intros Hf. rewrite Hid in Hf. discriminate.
+ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 12%bv). change (sr_get (ss_regs s1) 12%bv) with (sr_get (ss_regs s1) 12).
  rewrite H12. reflexivity.
+ exact (conj Hn0 Hn1).
+ intros i Hi. destruct HS1 as (_ & _ & _ & _ & _ & _ & _ & HM & _).
  pose proof (zero_check_sound src0segs E (ms_mem ms1) (ss_mem s1) (SLit REPL) 4 HM Hz i ltac:(lia)) as Hb.
  cbn [sv_denot] in Hb. rewrite u64_id in Hb by (unfold REPL; lia). exact Hb.
+ intros kb sz Hin. destruct HH as (HH1 & _). destruct (HH1 kb sz Hin) as (_ & _ & p & Hp & Ha). exists p. auto.
+ exact Hok.
+ intros q A' L' ms' md' g tr HS' HSA' HMR' HW' HB' _ Hpath Hkeep _ _ Ha0 Hnz Hsplit _.
  assert (Hqin : In (q, pi_n pi) (user_blocks A'))
    by (destruct Hsplit as (b1 & b2 & Hb1 & _); rewrite Hb1; apply in_or_app; right; left; reflexivity).
  eapply (IHs ts gs Ef _ _ _ _ ms' md' L' A' j Hs).
  * split; [exact (PM_SOME_ok API AX TABS E s1 ms1 md L A gb k pi q A' L' ms' md' g (proj1 HI1) Hpi Hpc HS' HSA' HMR' HW' HB' Hkeep Ha0 Hnz Hsplit)|].
    exact (init_done_of_block A' _ HW' Hqin).
  * exact (fagree_step _ Ef E _ k Hfa Hfl (pm_env_agree E k _ _ _)).
  * apply (fz_lt_mono _ k _ Hfl). lia.
  * lia.
  * intros evs Hse Hne.
    destruct (HR (RMalloc (pi_n pi) :: evs) (sizes_leRB_mal N (pi_n pi) evs ltac:(lia) Hse) ltac:(cbn; lia)) as (_ & _ & _ & _ & _ & Hnext).
    exact (Hnext tr (Some q) A' (cpath04_cpath _ _ _ Hpath) HW').
  * exact HT.
- (* free(p) *)
destruct (free_hints s1 k) as [fi|] eqn:Hfi; [|discriminate Hc].
apply andb_prop in Hc as [Hfc Hc].
apply (node_run6 _ _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as ((HS1 & HSA1 & HMR1 & HW & HB & HH) & Hid).
destruct (free_hints_spec s1 k fi Hfi) as (Hfold & Hst2).
pose proof Hfc as Hfc'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check in Hfc'.
apply andb_prop in Hfc' as [Hfc' _]. apply andb_prop in Hfc' as [Hfc' _]. apply andb_prop in Hfc' as [Hbs Hck].
destruct (blk_size gb (fi_kb fi)) as [n|] eqn:Hbsz; [|discriminate Hbs].
destruct HH as (HH1 & HND & HDA).
destruct (HH1 (fi_kb fi) n (blk_size_In _ _ _ Hbsz)) as (_ & _ & p & Hp & Hpa).
pose proof (st_okF_to_legacy zsegs E s1 ms1 HS1) as HL1.
apply ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.free_site_hw native_image_ctx) (fp_of ms1) rc B API AX E s1 ms1 md L A p n (fi_sp fi) DKEEP (drop_gb (fi_kb fi) gb) k (fi_l1 fi)
  (fi_rs2 fi) (fi_ra fi) T HL1 HSA1 Hck Hst2 HMR1 HW HB Hid Hp).
+ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 10%bv).
  destruct HS1 as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
  rewrite <- (fold_bytes_sound E (ss_facts s1) _ HG). change (sr_get (ss_regs s1) 10%bv) with (sr_get (ss_regs s1) 10).
  rewrite Hfold, denot_off0, Hpa. symmetry. apply lit_of_unsigned.
+ intros kb' sz Hin. unfold drop_gb in Hin. apply filter_In in Hin as [Hin Hne]. cbn [fst] in Hne.
  apply negb_true_iff in Hne. apply Nat.eqb_neq in Hne.
  destruct (HH1 kb' sz Hin) as (_ & _ & q & Hq & Hqa). exists q. split; [exact Hq|]. split; [exact Hqa|].
  intros ->. apply (HDA kb' sz (fi_kb fi) n Hin (blk_size_In _ _ _ Hbsz) Hne). rewrite <- Hqa, <- Hpa. reflexivity.
+ intros A' L' ms' md' g tr HS' HSA' HMR' HW' HB' _ Hpath Hsplit Hkeep _ _.
  eapply (IH ts gs Ef _ _ _ _ ms' md' L' A' j Hc).
  * split; [exact (FREE_POST_ok API TABS E s1 ms1 md L A gb k fi p n A' L' ms' md' g (proj1 HI1) Hfi Hfc Hbsz Hp Hpa HS' HSA' HMR' HW' HB' Hsplit Hkeep)|].
    exact (free_keeps_init_done (Some p) A tr tt A' Hid (cpath_yields _ _ _ Hpath)).
  * exact (fagree_step _ Ef E _ k Hfa Hfl (post_env_agree E k _ _)).
  * apply (fz_lt_mono _ k _ Hfl). lia.
  * lia.
  * intros evs Hse Hne.
    destruct (HR (RFree p :: evs) (sizes_leRB_free N p evs Hse) ltac:(cbn; lia) n Hp) as (_ & _ & _ & _ & Hnext).
    exact (Hnext tr tt A' Hpath HW').
  * exact HT.
- (* free(NULL) *)
apply andb_prop in Hc as [Hfn Hc].
apply (node_run6 _ _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 (HI1 & Hid). pose proof HI1 as (HS1 & HSA1 & HMR1 & HW & HB & HH).
pose proof Hfn as Hfn'. unfold fnull_check in Hfn'.
destruct (lit_of (sr_get (ss_regs s1) 1)) as [ra|] eqn:Hra; [|rewrite andb_false_r in Hfn'; discriminate].
assert (Hra' : sr_get (ss_regs s1) 1 = SLit ra) by (destruct (sr_get (ss_regs s1) 1); try discriminate; injection Hra as ->; reflexivity).
apply andb_prop in Hfn' as [Hfn' Hj]. apply andb_prop in Hj as [Hj Hra2]. apply andb_prop in Hj as [Hj Hra1].
apply andb_prop in Hfn' as [Hfn' Hrv]. apply andb_prop in Hfn' as [Hpc Ha0].
apply Z.eqb_eq in Hpc. apply sv_eqb_eq in Ha0.
destruct (mr_model B MR LAWS _ _ _ _ HMR1) as (Hh & Hlz & _).
pose proof (st_okF_to_legacy zsegs E s1 ms1 HS1) as HL1.
assert (G10 : getr (ms_regs ms1) 10%bv = Z_to_bv 64 0).
{ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 10%bv).
  destruct HS1 as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
  rewrite <- (fold_bytes_sound E (ss_facts s1) _ HG). change (sr_get (ss_regs s1) 10%bv) with (sr_get (ss_regs s1) 10).
  rewrite Ha0. reflexivity. }
assert (G1 : getr (ms_regs ms1) 1%bv = Z_to_bv 64 ra).
{ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 1%bv). change (sr_get (ss_regs s1) 1%bv) with (sr_get (ss_regs s1) 1).
  rewrite Hra'. reflexivity. }
assert (Gr : Hoare.ret_ok (Z_to_bv 64 ra)) by (unfold Hoare.ret_ok; apply bv_eqb_eq; exact Hj).
apply (SR_realizes zsegs _ _ _ (@jfree_null (fp_of ms1) B (@aa_free_null _ _ API (fp_of ms1)) E s1 ms1 md (Z_to_bv 64 ra) HL1
  ltac:(rewrite Hpc; reflexivity) ltac:(destruct (ss_resv s1); [discriminate | reflexivity]) Hh Hlz G10 G1 Gr)).
intros cc ->. apply (IH ts gs Ef _ k gb E _ md L A j Hc (conj (FNULL_ok API E s1 ms1 md L A gb k ra HI1 Hfn Hra') Hid)
  Hfa Hfl Hm HR HT).
- (* realloc(NULL, n): the block *)
destruct (rn_hints s1 k) as [ri|] eqn:Hri; [|discriminate Hc].
apply andb_prop in Hc as [Hrc Hs].
destruct j as [|j]; [lia|].
apply (node_run6 _ _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as ((HS1 & HSA1 & HMR1 & HW & HB & HH) & Hid).
destruct (rn_hints_spec s1 k ri Hri) as (Hf0 & H11 & Hst2 & _).
pose proof Hrc as Hrc'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.rn_check5 in Hrc'. repeat rewrite andb_true_iff in Hrc'.
destruct Hrc' as ((((((Hck & Hn0) & Hn1) & HN) & Hfr) & HK) & Hsep).
apply Z.ltb_lt in Hn0. apply Z.ltb_lt in Hn1. apply Z.leb_le in HN.
assert (HRm : side_okRB A [AReallocNull (ri_n ri)] Fin)
  by (apply HR; [apply sizes_leRB_rnull; [lia | apply sizes_leRB_nil] | cbn; lia]).
destruct HRm as (Hok & _ & _ & _).
pose proof (st_okF_to_legacy zsegs E s1 ms1 HS1) as HL1.
assert (G10 : getr (ms_regs ms1) 10%bv = Z_to_bv 64 0).
{ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 10%bv). pose proof HS1 as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
  rewrite <- (fold_bytes_sound E (ss_facts s1) _ HG). change (sr_get (ss_regs s1) 10%bv) with (sr_get (ss_regs s1) 10).
  rewrite Hf0. reflexivity. }
assert (G11 : getr (ms_regs ms1) 11%bv = Z_to_bv 64 (ri_n ri)).
{ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 11%bv). change (sr_get (ss_regs s1) 11%bv) with (sr_get (ss_regs s1) 11).
  rewrite H11. reflexivity. }
apply (@realloc_null_site04_big (fp_of ms1) rc B MR LAWS AX REA_PC eq_refl (RN (fp_of ms1)) E s1 ms1 md L A (ri_n ri)
  (ri_sp ri) DKEEP gb k (ri_l1 ri) (ri_rs2 ri) (ri_ra ri) T HL1 HSA1 Hck Hst2 HMR1 HW HB
  ltac:(intros Hf; rewrite Hid in Hf; discriminate) G10 G11 ltac:(lia)).
+ intros kb sz Hin. destruct HH as (HH1 & _). destruct (HH1 kb sz Hin) as (_ & _ & p & Hp & Ha). exists p. auto.
+ exact Hok.
+ intros q A' L' ms' md' g tr HS' HSA' HMR' HW' HB' _ Hpath Hkeep _ _ Ha0 Hnz Hsplit.
  assert (Hqin : In (q, ri_n ri) (user_blocks A'))
    by (destruct Hsplit as (b1 & b2 & Hb1 & _); rewrite Hb1; apply in_or_app; right; left; reflexivity).
  eapply (IHr ts gs Ef _ _ _ _ ms' md' L' A' j Hs).
  * split; [exact (REA_NULL_ok5 API AX TABS N E s1 ms1 md L A gb k ri q A' L' ms' md' g (proj1 HI1) Hri Hrc HS' HSA' HMR' HW' HB' Hkeep Ha0 Hsplit)|].
    exact (init_done_of_block A' _ HW' Hqin).
  * exact (fagree_step _ Ef E _ k Hfa Hfl (post_env_agree E k _ _)).
  * apply (fz_lt_mono _ k _ Hfl). lia.
  * lia.
  * intros evs Hse Hne.
    destruct (HR (AReallocNull (ri_n ri) :: evs) (sizes_leRB_rnull N (ri_n ri) evs ltac:(lia) Hse) ltac:(cbn; lia))
      as (_ & _ & _ & Hnext).
    exact (Hnext tr (Some q) A' (cpath04_cpath _ _ _ Hpath) HW').
  * exact HT.
- (* memset *)
destruct (ms_hints s1 gb) as [mi|] eqn:Hmi; [|discriminate Hc].
apply andb_prop in Hc as [Hmc Hs].
apply (node_run6 _ _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 (HI1 & Hid).
apply (MS_siteA API AX E s1 ms1 md L A gb k mi T HI1 Hmi Hmc).
intros E' ms' HEa HI'. apply (IHm ts gs Ef _ (k + KSTEP)%nat gb E' ms' md L A j Hs (conj HI' Hid)
  (fagree_step _ Ef E E' k Hfa Hfl HEa) (fz_lt_mono _ k _ Hfl (Nat.le_add_r k KSTEP)) Hm HR HT).
- (* memcpy *)
destruct (mc_hints s1 gb) as [ci|] eqn:Hci; [|discriminate Hc].
apply andb_prop in Hc as [Hcc Hs].
apply (node_run6 _ _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 (HI1 & Hid).
apply (MC_siteA API AX E s1 ms1 md L A gb k ci T HI1 Hci Hcc).
intros E' ms' HEa HI'. apply (IHc ts gs Ef _ (k + KSTEP)%nat gb E' ms' md L A j Hs (conj HI' Hid)
  (fagree_step _ Ef E E' k Hfa Hfl HEa) (fz_lt_mono _ k _ Hfl (Nat.le_add_r k KSTEP)) Hm HR HT).
- (* goto: the i-th target covers the state *)
unfold goto_chk in Hc. destruct (nth_error ts i) as [tg|] eqn:Hnth; [|discriminate Hc].
pose proof (tsem_nth i ts gs Ef tg HT Hnth) as Hcomp.
apply (node_run6 _ _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as ((HS1 & _) & _). pose proof HS1 as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
assert (HRg : RI6 (nth i gs 0%nat) A) by exact (RI6_mono j _ A Hm HR).
destruct tg as [J kJ gbJ | P kI gbI mm]; cbn [tcomp] in Hcomp.
+ apply andb_prop in Hc as [Hc Hg]. apply andb_prop in Hc as [Hk Hgb].
  apply Nat.eqb_eq in Hk. apply nzl_eqb_eq in Hgb. subst kJ gbJ.
  destruct (Inv2_goto6 s J s1 E ms1 md L A gb k _ Hg HI1) as (HI' & Hfix).
  apply (Hcomp _ ms1 md L A HI'); [| exact HRg].
  exact (fagree_ren _ Ef E s (fagree_sub _ _ _ _ (tfz_skipn (S i) ts) Hfa) Hfix).
+ apply andb_prop in Hc as [Hc Hmd]. apply andb_prop in Hc as [Hc Hg]. apply andb_prop in Hc as [Hk Hgb].
  apply Nat.eqb_eq in Hk. apply nzl_eqb_eq in Hgb. subst kI gbI.
  destruct (Inv2_goto6 s P s1 E ms1 md L A gb k _ Hg HI1) as (HI' & Hfix).
  apply (Hcomp _ ms1 md L A HI'); [| | exact HRg].
  * exact (fagree_ren _ Ef E s (fagree_sub _ _ _ _ (tfz_skipn (S i) ts) Hfa) Hfix).
  * pose proof (meas_dec_sound E (ss_facts s1) s mm HG Hmd) as Hlt.
    rewrite (rank_fagree (tfz ts) Ef E mm Hfa) in Hlt; [exact Hlt|].
    intros a Ha. apply (tfz_skipn i ts). exact (tfz_nth i ts (TL P k gb mm) a Hnth Ha).
Qed.
End m.

(* at the entry: no targets *)
Corollary drive6_top {fx : FPState} {rc : RunCeil} : forall (API : AllocAPI B),
AllocExtra B (aa_MR API) -> (forall fx' : FPState, @pm16_realizes fx' rc B (aa_MR API) PM_ENTRY REPL) ->
(forall L A m md E, aa_MR API L A m md -> chunk_ok zsegs E m 0 (mkChunk TDEB (CImg TLEN))) ->
(forall fx' : FPState, @realloc_null_realizes fx' rc B (aa_MR API)) ->
forall thr N xs Fin (T : TSet) leaf_chk,
(forall k gb ss E ms md L A, leaf_chk k gb ss = true -> Inv2 API E ss ms md L A gb k -> Fin A ->
   realizes zsegs (mkCfg ms md) T) ->
forall c ss k gb E ms md L A j,
drive6_ok leaf_chk thr N xs [] c ss k gb = true -> Inv2 API E ss ms md L A gb k ->
(cert6_allocs [] c <= j)%nat -> RI6 N Fin j A ->
realizes zsegs (mkCfg ms md) T.
Proof.
intros API AX PMR TABS RN thr N xs Fin T leaf_chk LEAF c ss k gb E ms md L A j Hd HI Hc HR.
exact (drive6_sound API AX PMR TABS RN thr N xs Fin T leaf_chk LEAF c [] [] E ss k gb E ms md L A j Hd HI
  (fagree_refl _ _) eq_refl Hc HR I).
Qed.

Print Assumptions drive6_sound.
Print Assumptions drive6_top.

End NativeWorldImage.

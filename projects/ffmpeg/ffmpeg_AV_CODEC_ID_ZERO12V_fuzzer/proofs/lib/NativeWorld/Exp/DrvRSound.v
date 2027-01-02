From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2PmSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Sound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvCoal.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvMR.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPost.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPostS.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmGlue.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaTop.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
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
Local Notation Hn := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hn native_image_ctx) (only parsing).
Local Notation Inv := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.Inv native_image_ctx) (only parsing).
Local Notation Inv2 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Sound.Inv2 native_image_ctx) (only parsing).
Local Notation Inv_add_cond := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.Inv_add_cond native_image_ctx) (only parsing).
Local Notation Inv_coalesce := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.Inv_coalesce native_image_ctx) (only parsing).
Local Notation MR_RUN_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvMR.MR_RUN_ok native_image_ctx) (only parsing).
Local Notation PM_SOME_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPostS.PM_SOME_ok native_image_ctx) (only parsing).
Local Notation blocks_mid_distinct := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPostS.blocks_mid_distinct native_image_ctx) (only parsing).
Local Notation drive4_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.drive4_ok native_image_ctx) (only parsing).
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation free_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints native_image_ctx) (only parsing).
Local Notation free_hints_spec := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.free_hints_spec native_image_ctx) (only parsing).
Local Notation free_site_hw := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.free_site_hw native_image_ctx) (only parsing).
Local Notation pm_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check native_image_ctx) (only parsing).
Local Notation pm_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints native_image_ctx) (only parsing).
Local Notation pm_hints_spec := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.pm_hints_spec native_image_ctx) (only parsing).
Local Notation pm_site04 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2PmSite.pm_site04 native_image_ctx) (only parsing).
Local Notation post_F := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPost.post_F native_image_ctx) (only parsing).
Local Notation rea_realloc_null := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaTop.rea_realloc_null native_image_ctx) (only parsing).
Local Notation rn_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.rn_check native_image_ctx) (only parsing).
Local Notation rn_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.rn_hints native_image_ctx) (only parsing).
Local Notation run_stops := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.run_stops native_image_ctx) (only parsing).
Local Notation run_stops_sound := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.run_stops_sound native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation wr_checkb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
(* Soundness of drive4_ok: Drv2Sound.drive2_sound plus realloc(NULL, n) sites, which go through
   ReaSite.realloc_null_site04 (ok04 form, so there is no NULL continuation), as C2Pm goes through pm_site04.
   - The ghost heap after the site: (k+4, n) added, k+4 being the atom post_state gives a0 (REA_NULL_ok).
   - The resource invariant RI4 is over ReaRes.side_okR, charged one allocation per realloc (AReallocNull).
   - REALLOC_STACK fits below the frame: site_check_k at REALLOC_STACK (call_pre_check_k), checked per site.
   Explicit, as in Drv2Sound: AX, PMR, TABS, LEAF4; and RN, realloc(NULL)'s contract, which ReaTop.rea_realloc_null
   gives for MRx (drive4_RN_MRx). *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require ReaTop.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require YN2b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvRDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

Lemma sizes_leR_nil : forall N, sizes_leR N [].
Proof. intros N. split; [|split]; intros; contradiction. Qed.
Lemma sizes_leR_free : forall N p evs, sizes_leR N evs -> sizes_leR N (RFree p :: evs).
Proof.
intros N p evs (H1 & H2 & H3). split; [|split].
- intros n [E|Hin]; [discriminate | exact (H1 n Hin)].
- intros q n [E|Hin]; [discriminate | exact (H2 q n Hin)].
- intros n [E|Hin]; [discriminate | exact (H3 n Hin)].
Qed.
Lemma sizes_leR_mal : forall N n evs, 0 <= n <= N -> sizes_leR N evs -> sizes_leR N (RMalloc n :: evs).
Proof.
intros N n evs Hn (H1 & H2 & H3). split; [|split].
- intros x [E|Hin]; [injection E as <-; exact Hn | exact (H1 x Hin)].
- intros q x [E|Hin]; [discriminate | exact (H2 q x Hin)].
- intros x [E|Hin]; [discriminate | exact (H3 x Hin)].
Qed.
Lemma sizes_leR_rnull : forall N n evs, 0 <= n <= N -> sizes_leR N evs -> sizes_leR N (AReallocNull n :: evs).
Proof.
intros N n evs Hn (H1 & H2 & H3). split; [|split].
- intros x [E|Hin]; [discriminate | exact (H1 x Hin)].
- intros q x [E|Hin]; [discriminate | exact (H2 q x Hin)].
- intros x [E|Hin]; [injection E as <-; exact Hn | exact (H3 x Hin)].
Qed.

Lemma rn_hints_spec : forall s k ri, rn_hints s k = Some ri ->
fold_bytes (ss_facts s) (sr_get (ss_regs s) 10) = SLit 0 /\
sr_get (ss_regs s) 11 = SLit (ri_n ri) /\
drv_add_statics B (map snd (ri_l1 ri)) (k + 16) = Some (ri_rs2 ri) /\
add_tabs (ri_rs2 ri) = Some (ri_rt2 ri).
Proof.
intros s k ri H. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.rn_hints in H.
destruct (lit_of (sr_get (ss_regs s) 1)) as [ra|]; [|discriminate].
destruct (sp_of (sr_get (ss_regs s) 2)) as [sp|]; [|discriminate].
destruct (fold_bytes (ss_facts s) (sr_get (ss_regs s) 10)) eqn:Hf; try discriminate.
match type of Hf with _ = SLit ?z => destruct z; try discriminate end.
destruct (lit_of (sr_get (ss_regs s) 11)) as [n|] eqn:Hn; [|discriminate]. apply lit_of_some in Hn.
destruct (drv_add_statics _ _ _) as [rs2|] eqn:H2; [|discriminate].
destruct (add_tabs rs2) eqn:Ht; [|discriminate]. injection H as <-. cbn. auto.
Qed.

Section m. Context {fx : FPState} {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis PMR : forall fx' : FPState, @pm16_realizes fx' rc B MR PM_ENTRY REPL.
Hypothesis TABS : forall L A m md E, MR L A m md -> chunk_ok zsegs E m 0 (mkChunk TDEB (CImg TLEN)).
Hypothesis RN : forall fx' : FPState, @realloc_null_realizes fx' rc B MR.

(* the Inv after a realloc(NULL, n) site: the block is atom k+4 (a0 after the call) *)
Theorem REA_NULL_ok : forall E s1 ms md L A gb k ri q A' L' ms' md' g,
  Inv API E s1 ms md L A gb k -> rn_hints s1 k = Some ri -> rn_check s1 ri k gb = true ->
  @st_ok zsegs (fp_of ms) (post_env E k (ms_regs ms') g) (post_state s1 (ri_ra ri) k (ri_rs2 ri)) ms' ->
  stack_anchored (post_env E k (ms_regs ms') g) (ss_facts s1) ->
  MR L' A' (ms_mem ms') md' -> WF A' -> bounded A' ->
  (forall p sz, In (p, sz) (user_blocks A) -> In (p, sz) (user_blocks A') /\ ptr_addr L' p = ptr_addr L p) ->
  getr (ms_regs ms') 10%bv = Z_to_bv 64 (ptr_addr L' q) ->
  (exists b1 b2, user_blocks A' = b1 ++ (q, ri_n ri) :: b2 /\ user_blocks A = b1 ++ b2) ->
  Inv API (post_env E k (ms_regs ms') g) (rn_state s1 ri k) ms' md' L' A' (((k + 4)%nat, ri_n ri) :: gb) (k + KSTEP).
Proof.
intros E s1 ms md L A gb k ri q A' L' ms' md' g (HS & HSA & HMR & HW & HB & HH) Hri Hrc HS' HSA' HMR' HW' HB' Hk Ha0
  (b1 & b2 & Hb1 & Hb2).
set (E2 := post_env E k (ms_regs ms') g) in *.
pose proof Hrc as Hrc'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.rn_check in Hrc'. repeat rewrite andb_true_iff in Hrc'.
destruct Hrc' as ((((((Hck & Hn0) & Hn1) & HN) & Hfr) & HK) & Hsep).
apply Z.ltb_lt in Hn0. apply Z.ltb_lt in Hn1.
assert (HA2 : env_agree k E E2) by apply post_env_agree.
assert (Hqin : In (q, ri_n ri) (user_blocks A')) by (rewrite Hb1; apply in_or_app; right; left; reflexivity).
destruct (mr_blocks B MR LAWS L' A' _ md' q (ri_n ri) 0 HMR' Hqin ltac:(lia)) as (_ & Hq1 & Hq2 & _).
pose proof (mr_blocks_aligned B MR LAWS L' A' _ md' q (ri_n ri) HMR' Hqin) as Hal.
pose proof YM05.alloc_ceiling_val as ACV.
assert (Hewu : bv_unsigned (ew E2 (k + 4)) = ptr_addr L' q)
  by (unfold E2; rewrite post_env_a0, Ha0; apply u64_id; lia).
destruct (rn_hints_spec s1 k ri Hri) as (_ & _ & _ & Ht2).
pose proof (post_F API TABS E E2 s1 ms ms' _ k _ _ L' A' md' HS HA2 Hfr HS' Ht2 HMR') as HF.
assert (Haf : afact_ok E2 (k + 4) blk_fact).
{ unfold afact_ok, blk_fact; cbn [af_lo af_hi af_al2]. rewrite Hewu. split; [lia|]. split; [|lia].
  change (2 ^ 4) with 16. exact Hal. }
assert (HF2 : st_okF zsegs E2 (rn_pre s1 ri k) ms').
{ destruct HF as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9). unfold rn_pre, add_atom.
  unfold st_okF; cbn [ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts].
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (facts_ok_add_atom E2 _ _ _ H9 Haf))))))))). }
assert (HSA2 : stack_anchored E2 (ss_facts (rn_pre s1 ri k))).
{ unfold stack_anchored, anchored_atoms, rn_pre, add_atom, post_stateF in *. cbn [ss_facts f_atoms List.filter] in *.
  replace (CEIL_MIN <=? af_lo blk_fact) with false by (unfold blk_fact; cbn; reflexivity). exact HSA'. }
assert (Hold : forall a s, In (a, s) gb -> exists p, In (p, s) (user_blocks A') /\ ptr_addr L' p = bv_unsigned (ew E2 a) /\
  ptr_addr L' p <> ptr_addr L' q /\ (a < k)%nat).
{ intros a s Hin. destruct HH as (H1 & _). destruct (H1 a s Hin) as (Ha & Hs & p & Hp & Hpa).
  destruct (Hk p s Hp) as (Hp' & Hpa'). exists p. split; [exact Hp'|]. split; [rewrite Hpa', (proj1 HA2 a Ha); exact Hpa|].
  split; [| exact Ha]. rewrite Hb2 in Hp.
  exact (blocks_mid_distinct API L' A' _ md' b1 b2 q (ri_n ri) p s HMR' Hb1 Hp ltac:(lia) Hs). }
split.
- destruct HF2 as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  unfold st_okF, rn_state, with_mem; cbn [ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts].
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj _ H9)))))))).
  change (ri_rt2 ri) with (ss_mem (rn_pre s1 ri k)).
  apply (mem_ok_add_wblock B MR LAWS AX E2 _ _ (ss_facts (rn_pre s1 ri k)) L' A' md' q (ri_n ri) (k + 4) gb []
    H8 H9 HSA2 HMR' Hqin Hewu ltac:(lia) ltac:(discriminate) Hsep).
  + intros a s Hin. destruct (Hold a s Hin) as (p & Hp & Hpa & Hne & _). exists p. split; [exact Hp|]. split; [exact Hpa|].
    intros ->. exact (Hne eq_refl).
  + constructor.
  + reflexivity.
- split; [exact HSA2|]. split; [exact HMR'|]. split; [exact HW'|]. split; [exact HB'|].
  destruct HH as (H1 & H2 & H3). split; [| split].
  + intros a s [Heq|Hin].
    * injection Heq as <- <-. split; [unfold KSTEP; lia|]. split; [lia|]. exists q. split; [exact Hqin | symmetry; exact Hewu].
    * destruct (Hold a s Hin) as (p & Hp & Hpa & _ & Ha). destruct (H1 a s Hin) as (_ & Hs & _).
      split; [lia|]. split; [exact Hs|]. exists p. auto.
  + cbn [map fst]. constructor; [| exact H2]. intros Hin. apply list_elem_of_In in Hin.
    apply in_map_iff in Hin as ([a s] & Ha & Hin). cbn [fst] in Ha. subst a.
    destruct (H1 _ s Hin) as (Hlt & _). lia.
  + intros a1 s1' a2 s2 [E1|Hi1] [E2'|Hi2] Hne.
    * injection E1 as <- <-. injection E2' as <- <-. exfalso. apply Hne. reflexivity.
    * injection E1 as <- <-. destruct (Hold a2 s2 Hi2) as (p & _ & Hpa & Hne' & _). rewrite Hewu, <- Hpa. intros Heq. apply Hne'. symmetry. exact Heq.
    * injection E2' as <- <-. destruct (Hold a1 s1' Hi1) as (p & _ & Hpa & Hne' & _). rewrite Hewu, <- Hpa. exact Hne'.
    * destruct (H1 a1 s1' Hi1) as (Ha1 & _). destruct (H1 a2 s2 Hi2) as (Ha2 & _).
      rewrite (proj1 HA2 a1 Ha1), (proj1 HA2 a2 Ha2). exact (H3 a1 s1' a2 s2 Hi1 Hi2 Hne).
Qed.

Variable Fin : astate -> Prop.
(* resources: any run of at most j allocations / reallocations of at most RES_N bytes meets side_okR *)
Definition RI4 (j : nat) (A : astate) : Prop :=
forall evs, sizes_leR RES_N evs -> (nmalR evs <= j)%nat -> side_okR A evs Fin.

Variable T : TSet.
Variable leaf_chk : nat -> list (nat * Z) -> sstate -> bool.
Hypothesis LEAF4 : forall k gb ss E ms md L A, leaf_chk k gb ss = true -> Inv2 API E ss ms md L A gb k -> Fin A ->
  realizes zsegs (mkCfg ms md) T.

Lemma node_run4 : forall E ss ms md L A gb k s1 st,
Inv2 API E ss ms md L A gb k -> wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss) = true ->
anch_eqb (ss_facts ss) (ss_facts s1) = true -> run_stops FUEL STOPS4 ss = (s1, st) -> st <> RS_ecall ->
(forall ms1, Inv2 API E s1 ms1 md L A gb k -> realizes zsegs (mkCfg ms1 md) T) -> realizes zsegs (mkCfg ms md) T.
Proof.
intros E ss ms md L A gb k s1 st ((HS & HSA & HMR & HW & HB & HH) & Hid) Hwr Han Hrun Hne HK.
destruct (run_stops_sound FUEL STOPS4 E ss s1 st ms HS Hrun) as (ms1 & Hms & HS1 & Hsk & Hfr).
assert (HS1' : st_okF zsegs E s1 ms1) by (destruct st; [exact HS1 | exfalso; apply Hne; reflexivity | exact HS1]).
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh & Hlz & _).
apply (rz_msteps zsegs ms ms1 md T Hh Hlz Hms). apply HK.
split; [| exact Hid]. split; [exact HS1'|]. split; [exact (anch_eqb_sound E _ _ Han HSA)|].
split; [| exact (conj HW (conj HB HH))].
destruct HS as (_ & _ & _ & _ & _ & _ & _ & _ & HG). destruct HS1' as (_ & _ & _ & _ & _ & _ & _ & HM1 & _).
exact (MR_RUN_ok MR LAWS AX E (ss_facts ss) gb k L A (ms_mem ms) (ms_mem ms1) md (ss_mem ss) (ss_mem s1) HH HMR HG HSA Hwr Hfr Hsk HM1).
Qed.

Theorem drive4_sound : forall c ss0 k gb E ms md L A j,
drive4_ok leaf_chk c ss0 k gb = true -> Inv2 API E ss0 ms md L A gb k ->
(cert4_allocs c <= j)%nat -> RI4 j A ->
realizes zsegs (mkCfg ms md) T.
Proof.
induction c as [| t IHt f IHf | cs IHs | c' IH | c' IH | cs IHr];
intros ss0 k gb E ms md L A j Hd HI0 Hm HR; cbn [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.drive4_ok cert4_allocs] in Hd, Hm;
assert (HI : Inv2 API E (coalesce_ss ss0) ms md L A gb k) by
  (destruct HI0 as (HI0 & Hid); split; [| exact Hid];
   exact (Inv_coalesce API (fun E m rs H => mem_ok_coalesce zsegs E m rs H) E ss0 ms md L A gb k HI0));
revert Hd; destruct (run_stops FUEL STOPS4 (coalesce_ss ss0)) as [s1 st] eqn:Hrun; intros Hd;
apply andb_prop in Hd as [Hd Hc]; apply andb_prop in Hd as [Hwr Han];
(destruct st as [| |why]; [| cbv beta iota in Hc; discriminate Hc | destruct why]); try (cbv beta iota in Hc; discriminate Hc).
- (* leaf *)
apply (node_run4 E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. apply (LEAF4 k gb s1 E ms1 md L A Hc HI1).
exact (HR [] (sizes_leR_nil RES_N) ltac:(cbn; lia)).
- (* branch *)
apply andb_prop in Hc as [Ht Hf].
apply (node_run4 E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 (HI1 & Hid). pose proof HI1 as (HS1 & _).
apply (st_okF_branch zsegs E s1 ms1 _ c a b HS1); intros _ HSc.
+ apply (IHt _ k gb E ms1 md L A j Ht (conj (Inv_add_cond API E s1 ms1 md L A gb k _ HI1 HSc) Hid)); [lia | exact HR].
+ apply (IHf _ k gb E ms1 md L A j Hf (conj (Inv_add_cond API E s1 ms1 md L A gb k _ HI1 HSc) Hid)); [lia | exact HR].
- (* posix_memalign: the block *)
destruct (pm_hints s1 k) as [pi|] eqn:Hpi; [|discriminate Hc].
apply andb_prop in Hc as [Hc Hs]. apply andb_prop in Hc as [Hpc HN]. apply Z.leb_le in HN.
destruct j as [|j]; [lia|].
apply (node_run4 E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as ((HS1 & HSA1 & HMR1 & HW & HB & HH) & Hid).
destruct (pm_hints_spec s1 k pi Hpi) as (H12 & Hst0 & Hst2).
pose proof Hpc as Hpc'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check in Hpc'. repeat rewrite andb_true_iff in Hpc'.
destruct Hpc' as (((((((Hck & Hat) & Hn0) & Hn1) & Hz) & Hfr) & HK) & Hsep).
apply Z.ltb_lt in Hn0. apply Z.ltb_lt in Hn1.
assert (HRm : side_okR A [RMalloc (pi_n pi)] Fin)
  by (apply HR; [apply sizes_leR_mal; [lia | apply sizes_leR_nil] | cbn; lia]).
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
  eapply (IHs _ _ _ _ ms' md' L' A' j Hs).
  * split; [exact (PM_SOME_ok API AX TABS E s1 ms1 md L A gb k pi q A' L' ms' md' g (proj1 HI1) Hpi Hpc HS' HSA' HMR' HW' HB' Hkeep Ha0 Hnz Hsplit)|].
    exact (init_done_of_block A' _ HW' Hqin).
  * lia.
  * intros evs Hse Hne.
    destruct (HR (RMalloc (pi_n pi) :: evs) (sizes_leR_mal RES_N (pi_n pi) evs ltac:(lia) Hse) ltac:(cbn; lia)) as (_ & _ & _ & _ & _ & Hnext).
    exact (Hnext tr (Some q) A' (cpath04_cpath _ _ _ Hpath) HW').
- (* free(p) *)
destruct (free_hints s1 k) as [fi|] eqn:Hfi; [|discriminate Hc].
apply andb_prop in Hc as [Hfc Hc].
apply (node_run4 E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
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
  eapply (IH _ _ _ _ ms' md' L' A' j Hc).
  * split; [exact (FREE_POST_ok API TABS E s1 ms1 md L A gb k fi p n A' L' ms' md' g (proj1 HI1) Hfi Hfc Hbsz Hp Hpa HS' HSA' HMR' HW' HB' Hsplit Hkeep)|].
    exact (free_keeps_init_done (Some p) A tr tt A' Hid (cpath_yields _ _ _ Hpath)).
  * lia.
  * intros evs Hse Hne.
    destruct (HR (RFree p :: evs) (sizes_leR_free RES_N p evs Hse) ltac:(cbn; lia) n Hp) as (_ & _ & _ & _ & Hnext).
    exact (Hnext tr tt A' Hpath HW').
- (* free(NULL) *)
apply andb_prop in Hc as [Hfn Hc].
apply (node_run4 E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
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
intros c ->. apply (IH _ k gb E _ md L A j Hc (conj (FNULL_ok API E s1 ms1 md L A gb k ra HI1 Hfn Hra') Hid) Hm HR).
- (* realloc(NULL, n): the block *)
destruct (rn_hints s1 k) as [ri|] eqn:Hri; [|discriminate Hc].
apply andb_prop in Hc as [Hrc Hs].
destruct j as [|j]; [lia|].
apply (node_run4 E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as ((HS1 & HSA1 & HMR1 & HW & HB & HH) & Hid).
destruct (rn_hints_spec s1 k ri Hri) as (Hf0 & H11 & Hst2 & _).
pose proof Hrc as Hrc'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.rn_check in Hrc'. repeat rewrite andb_true_iff in Hrc'.
destruct Hrc' as ((((((Hck & Hn0) & Hn1) & HN) & Hfr) & HK) & Hsep).
apply Z.ltb_lt in Hn0. apply Z.ltb_lt in Hn1. apply Z.leb_le in HN.
assert (HRm : side_okR A [AReallocNull (ri_n ri)] Fin)
  by (apply HR; [apply sizes_leR_rnull; [lia | apply sizes_leR_nil] | cbn; lia]).
destruct HRm as (Hok & _ & _ & _).
pose proof (st_okF_to_legacy zsegs E s1 ms1 HS1) as HL1.
assert (G10 : getr (ms_regs ms1) 10%bv = Z_to_bv 64 0).
{ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 10%bv). pose proof HS1 as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
  rewrite <- (fold_bytes_sound E (ss_facts s1) _ HG). change (sr_get (ss_regs s1) 10%bv) with (sr_get (ss_regs s1) 10).
  rewrite Hf0. reflexivity. }
assert (G11 : getr (ms_regs ms1) 11%bv = Z_to_bv 64 (ri_n ri)).
{ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 11%bv). change (sr_get (ss_regs s1) 11%bv) with (sr_get (ss_regs s1) 11).
  rewrite H11. reflexivity. }
apply (@realloc_null_site04 (fp_of ms1) rc B MR LAWS AX REA_PC eq_refl (RN (fp_of ms1)) E s1 ms1 md L A (ri_n ri)
  (ri_sp ri) DKEEP gb k (ri_l1 ri) (ri_rs2 ri) (ri_ra ri) T HL1 HSA1 Hck Hst2 HMR1 HW HB
  ltac:(intros Hf; rewrite Hid in Hf; discriminate) G10 G11 ltac:(lia)).
+ intros kb sz Hin. destruct HH as (HH1 & _). destruct (HH1 kb sz Hin) as (_ & _ & p & Hp & Ha). exists p. auto.
+ exact Hok.
+ intros q A' L' ms' md' g tr HS' HSA' HMR' HW' HB' _ Hpath Hkeep _ _ Ha0 Hnz Hsplit.
  assert (Hqin : In (q, ri_n ri) (user_blocks A'))
    by (destruct Hsplit as (b1 & b2 & Hb1 & _); rewrite Hb1; apply in_or_app; right; left; reflexivity).
  eapply (IHr _ _ _ _ ms' md' L' A' j Hs).
  * split; [exact (REA_NULL_ok E s1 ms1 md L A gb k ri q A' L' ms' md' g (proj1 HI1) Hri Hrc HS' HSA' HMR' HW' HB' Hkeep Ha0 Hsplit)|].
    exact (init_done_of_block A' _ HW' Hqin).
  * lia.
  * intros evs Hse Hne.
    destruct (HR (AReallocNull (ri_n ri) :: evs) (sizes_leR_rnull RES_N (ri_n ri) evs ltac:(lia) Hse) ltac:(cbn; lia))
      as (_ & _ & _ & Hnext).
    exact (Hnext tr (Some q) A' (cpath04_cpath _ _ _ Hpath) HW').
Qed.
End m.

(* at the entry: from res_ok A b and room for j+1 allocations, a certificate with at most j+1 allocations and
   reallocations ends within rb_iter (S j) b (ReaRes.side_okR_run) *)
Corollary drive4_res {fx : FPState} {rc : RunCeil} : forall (API : AllocAPI B),
AllocExtra B (aa_MR API) -> (forall fx' : FPState, @pm16_realizes fx' rc B (aa_MR API) PM_ENTRY REPL) ->
(forall L A m md E, aa_MR API L A m md -> chunk_ok zsegs E m 0 (mkChunk TDEB (CImg TLEN))) ->
(forall fx' : FPState, @realloc_null_realizes fx' rc B (aa_MR API)) ->
forall j b (T : TSet) leaf_chk,
(forall k gb ss E ms md L A, leaf_chk k gb ss = true -> Inv2 API E ss ms md L A gb k ->
   res_ok A (rb_iter (S j) b) -> realizes zsegs (mkCfg ms md) T) ->
forall c ss k gb E ms md L A,
drive4_ok leaf_chk c ss k gb = true -> Inv2 API E ss ms md L A gb k -> (cert4_allocs c <= S j)%nat ->
room (rb_iter j b) RES_N -> res_ok A b ->
realizes zsegs (mkCfg ms md) T.
Proof.
intros API AX PMR TABS RN j b T leaf_chk LEAF c ss k gb E ms md L A Hd HI Hc HRm HRo.
apply (drive4_sound API AX PMR TABS RN _ T leaf_chk LEAF c ss k gb E ms md L A (S j) Hd HI Hc).
intros evs Hs Hn. destruct HI as ((_ & _ & _ & HW & _) & _).
exact (side_okR_run b j RES_N ltac:(unfold RES_N, MMAP_THRESHOLD; lia) HRm evs A Hs Hn HW HRo).
Qed.

(* ANULL's shape: at most 5 allocations and reallocations, lib_room / lib_delta of ResB *)
Corollary drive4_anull {fx : FPState} {rc : RunCeil} : forall (API : AllocAPI B),
AllocExtra B (aa_MR API) -> (forall fx' : FPState, @pm16_realizes fx' rc B (aa_MR API) PM_ENTRY REPL) ->
(forall L A m md E, aa_MR API L A m md -> chunk_ok zsegs E m 0 (mkChunk TDEB (CImg TLEN))) ->
(forall fx' : FPState, @realloc_null_realizes fx' rc B (aa_MR API)) ->
forall n b (T : TSet) leaf_chk,
(forall k gb ss E ms md L A, leaf_chk k gb ss = true -> Inv2 API E ss ms md L A gb k ->
   res_ok A (@lib_delta anull_shape n b) -> realizes zsegs (mkCfg ms md) T) ->
forall c ss k gb E ms md L A,
drive4_ok leaf_chk c ss k gb = true -> Inv2 API E ss ms md L A gb k -> (cert4_allocs c <= 5)%nat ->
@lib_room anull_shape b n -> res_ok A b ->
realizes zsegs (mkCfg ms md) T.
Proof.
intros API AX PMR TABS RN n b T leaf_chk LEAF. cbn [lib_room lib_delta anull_shape] in *.
exact (drive4_res API AX PMR TABS RN 4 b T leaf_chk LEAF).
Qed.

(* RN for the kit's allocator model MRx: ReaTop.rea_realloc_null *)
Corollary drive4_RN_MRx {fx : FPState} {rc : RunCeil} : forall (API : AllocAPI B), aa_MR API = YN2b.MRx B ->
forall fx' : FPState, @realloc_null_realizes fx' rc B (aa_MR API).
Proof. intros API E fx'. rewrite E. exact ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaTop.rea_realloc_null native_image_ctx) fx' rc). Qed.

Print Assumptions REA_NULL_ok.
Print Assumptions drive4_sound.
Print Assumptions drive4_res.
Print Assumptions drive4_anull.
Print Assumptions drive4_RN_MRx.

End NativeWorldImage.

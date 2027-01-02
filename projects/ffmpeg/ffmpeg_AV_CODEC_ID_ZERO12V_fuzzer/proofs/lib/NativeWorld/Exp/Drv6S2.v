(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YL0o.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YL0o.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YL0o.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/YL0o.v: its memcpy_check0 and src0_memcpy_from_abs, renamed memcpy0_check and src0_memcpy0_site and restated for a copy of length 0; the rest is new. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2PmSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Sound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Lem.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S0.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S1.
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
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN3b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
Local Notation HW' := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN06.HW' native_image_ctx) (only parsing).
Local Notation Ha0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.Ha0 native_image_ctx) (only parsing).
Local Notation Hin := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.Hin native_image_ctx) (only parsing).
Local Notation Inv := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.Inv native_image_ctx) (only parsing).
Local Notation block_sep_check_mono := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S1.block_sep_check_mono native_image_ctx) (only parsing).
Local Notation blocks_disj := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Lem.blocks_disj native_image_ctx) (only parsing).
Local Notation blocks_mid_distinct := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPostS.blocks_mid_distinct native_image_ctx) (only parsing).
Local Notation post_F := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPost.post_F native_image_ctx) (only parsing).
Local Notation src0_memcpy := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN3b.src0_memcpy native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation wb_keep := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wb_keep native_image_ctx) (only parsing).
Local Notation wb_mem := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wb_mem native_image_ctx) (only parsing).
Local Notation wpost := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost native_image_ctx) (only parsing).
Local Notation wpost_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost_check native_image_ctx) (only parsing).
Local Notation wpre := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpre native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
(* Drv6's post-call invariants with a symbolic size: the block of posix_memalign / realloc(NULL, n) is added with its
   exact size n (PM6_SOME_ok, REA6_ok: DrvPostS.PM_SOME_ok / Drv5Sound.REA_NULL_ok5 with n in place of the literal
   hint) and the caller shrinks its region to the checker's lower bound (mem_ok_shrink); a write into a block
   (WB6_post: Drv5Lem.WB_post with the checker's ghost list gbk below the exact one and the block's region at a lower
   bound qlo); memcpy(d, s, 0) (src0_memcpy0_site, from the kit's memcpy contract with no bytes). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK1a YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03 YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YN3v.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN3b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL0c YL0a.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK AvSite PmGlue PmPre AlPre PmSiteA PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvSound DrvPost DrvPostS DrvCoal DrvMR.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResA ResB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv2PmSite Drv2Defs Drv2Sound.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ReaSite.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaRes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvRDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv5Defs Drv5Lem Drv6Defs Drv6S0 Drv6S1.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

Lemma chunk_inside_mono : forall n lo hi cs, lo <= hi ->
  forallb (chunk_inside (wblock_region n lo cs)) cs = true -> forallb (chunk_inside (wblock_region n hi cs)) cs = true.
Proof.
intros n lo hi cs Hl H. rewrite forallb_forall in *. intros c Hc. specialize (H c Hc).
unfold chunk_inside, wblock_region in *; cbn [YP09.r_lo YP09.r_hi] in *. repeat rewrite andb_true_iff, Z.leb_le in *. lia.
Qed.

Section m. Context {fx : FPState} {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis TABS : forall L A m md E, MR L A m md -> chunk_ok zsegs E m 0 (mkChunk TDEB (CImg TLEN)).

Theorem PM6_SOME_ok : forall E s1 ms md L A gb k pi n q A' L' ms' md' g,
  Inv API E s1 ms md L A gb k -> add_tabs (pi_rs2 pi) = Some (pi_rt2 pi) -> regs_atoms_lt k (ss_fregs s1) = true ->
  block_sep_check B (ss_facts (pm_some_pre s1 pi k)) gb (ss_mem (pm_some_pre s1 pi k)) = true -> 0 < n ->
  @st_ok zsegs (fp_of ms) (pm_env E k (ms_regs ms') g (ptr_addr L' q))
    (post_state s1 (pi_ra pi) k (slot_region (pi_slot pi) (k + 17) :: pi_rs2 pi)) ms' ->
  stack_anchored (pm_env E k (ms_regs ms') g (ptr_addr L' q)) (ss_facts s1) ->
  MR L' A' (ms_mem ms') md' -> WF A' -> bounded A' ->
  (forall p sz, In (p, sz) (user_blocks A) -> In (p, sz) (user_blocks A') /\ ptr_addr L' p = ptr_addr L p) ->
  getr (ms_regs ms') 10%bv = Z_to_bv 64 0 -> ptr_addr L' q <> 0 ->
  (exists b1 b2, user_blocks A' = b1 ++ (q, n) :: b2 /\ user_blocks A = b1 ++ b2) ->
  Inv API (pm_env E k (ms_regs ms') g (ptr_addr L' q))
    (with_mem (pm_some_pre s1 pi k) (wblock_region (k + 17) n [] :: slot_region (pi_slot pi) (k + 17) :: pi_rt2 pi)) ms' md' L' A'
    (((k + 17)%nat, n) :: gb) (k + KSTEP).
Proof.
intros E s1 ms md L A gb k pi n q A' L' ms' md' g (HS & HSA & HMR & HW & HB & HH) Ht2 Hfr Hsep Hn0 HS' HSA' HMR' HW' HB' Hk Ha0 Hnz
  (b1 & b2 & Hb1 & Hb2).
set (E2 := pm_env E k (ms_regs ms') g (ptr_addr L' q)) in *.
assert (HA2 : env_agree k E E2) by apply pm_env_agree.
assert (Hqin : In (q, n) (user_blocks A')) by (rewrite Hb1; apply in_or_app; right; left; reflexivity).
destruct (mr_blocks B MR LAWS L' A' _ md' q (n) 0 HMR' Hqin ltac:(lia)) as (_ & Hq1 & Hq2 & _).
pose proof (mr_blocks_aligned B MR LAWS L' A' _ md' q (n) HMR' Hqin) as Hal.
pose proof YM05.alloc_ceiling_val as ACV.
assert (Hew : ew E2 (k + 17) = Z_to_bv 64 (ptr_addr L' q)) by (unfold E2, pm_env; apply ew_ewset_same).
assert (Hewu : bv_unsigned (ew E2 (k + 17)) = ptr_addr L' q) by (rewrite Hew; apply u64_id; lia).
(* the post state with the tables, then st_okF *)
assert (Ht2' : add_tabs (slot_region (pi_slot pi) (k + 17) :: pi_rs2 pi) = Some (slot_region (pi_slot pi) (k + 17) :: pi_rt2 pi))
  by (apply add_tabs_cons; [discriminate | exact Ht2]).
pose proof (post_F API TABS E E2 s1 ms ms' _ k _ _ L' A' md' HS HA2 Hfr HS' Ht2' HMR') as HF.
(* a0 = 0 *)
assert (HF1 : st_okF zsegs E2 (add_cond (post_stateF s1 (pi_ra pi) k (slot_region (pi_slot pi) (k + 17) :: pi_rt2 pi)) (a0_zero k)) ms').
{ unfold a0_zero. apply st_okF_add_cond; [exact HF|].
  assert (E4 : sv_denot E2 (SOff (k + 4) 0) = getr (ms_regs ms') 10%bv).
  { rewrite denot_off0. unfold E2, pm_env. rewrite ew_ewset_other by lia. apply post_env_a0. }
  rewrite E4, Ha0. reflexivity. }
(* the block's atom fact *)
assert (Haf : afact_ok E2 (k + 17) blk_fact).
{ unfold afact_ok, blk_fact; cbn [af_lo af_hi af_al2]. rewrite Hewu. split; [lia|]. split; [|lia].
  change (2 ^ 4) with 16. exact Hal. }
assert (HF2 : st_okF zsegs E2 (pm_some_pre s1 pi k) ms').
{ destruct HF1 as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9). unfold pm_some_pre, add_atom.
  unfold st_okF; cbn [ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts].
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (facts_ok_add_atom E2 _ _ _ H9 Haf))))))))). }
assert (HSA2 : stack_anchored E2 (ss_facts (pm_some_pre s1 pi k))).
{ unfold stack_anchored, anchored_atoms, pm_some_pre, add_atom, add_cond, post_stateF in *. cbn [ss_facts f_atoms List.filter] in *.
  replace (CEIL_MIN <=? af_lo blk_fact) with false by (unfold blk_fact; cbn; reflexivity). exact HSA'. }
(* the ghost heap's other blocks are other pointers *)
assert (Hold : forall a s, In (a, s) gb -> exists p, In (p, s) (user_blocks A') /\ ptr_addr L' p = bv_unsigned (ew E2 a) /\
  ptr_addr L' p <> ptr_addr L' q /\ (a < k)%nat).
{ intros a s Hin. destruct HH as (H1 & _). destruct (H1 a s Hin) as (Ha & Hs & p & Hp & Hpa).
  destruct (Hk p s Hp) as (Hp' & Hpa'). exists p. split; [exact Hp'|]. split; [rewrite Hpa', (proj1 HA2 a Ha); exact Hpa|].
  split; [| exact Ha]. rewrite Hb2 in Hp.
  exact (blocks_mid_distinct API L' A' _ md' b1 b2 q (n) p s HMR' Hb1 Hp ltac:(lia) Hs). }
split.
- (* memory: the block's region *)
  destruct HF2 as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  unfold st_okF, with_mem; cbn [ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts].
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj _ H9)))))))).
  change (slot_region (pi_slot pi) (k + 17) :: pi_rt2 pi) with (ss_mem (pm_some_pre s1 pi k)).
  apply (mem_ok_add_wblock B MR LAWS AX E2 _ _ (ss_facts (pm_some_pre s1 pi k)) L' A' md' q (n) (k + 17) gb []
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

Theorem REA6_ok : forall E s1 ms md L A gb k ri n q A' L' ms' md' g,
  Inv API E s1 ms md L A gb k -> add_tabs (ri_rs2 ri) = Some (ri_rt2 ri) -> regs_atoms_lt k (ss_fregs s1) = true ->
  block_sep_check B (ss_facts (rn_pre s1 ri k)) gb (ss_mem (rn_pre s1 ri k)) = true -> 0 < n ->
  @st_ok zsegs (fp_of ms) (post_env E k (ms_regs ms') g) (post_state s1 (ri_ra ri) k (ri_rs2 ri)) ms' ->
  stack_anchored (post_env E k (ms_regs ms') g) (ss_facts s1) ->
  MR L' A' (ms_mem ms') md' -> WF A' -> bounded A' ->
  (forall p sz, In (p, sz) (user_blocks A) -> In (p, sz) (user_blocks A') /\ ptr_addr L' p = ptr_addr L p) ->
  getr (ms_regs ms') 10%bv = Z_to_bv 64 (ptr_addr L' q) ->
  (exists b1 b2, user_blocks A' = b1 ++ (q, n) :: b2 /\ user_blocks A = b1 ++ b2) ->
  Inv API (post_env E k (ms_regs ms') g) (with_mem (rn_pre s1 ri k) (wblock_region (k + 4) n [] :: ri_rt2 ri)) ms' md' L' A'
    (((k + 4)%nat, n) :: gb) (k + KSTEP).
Proof.
intros E s1 ms md L A gb k ri n q A' L' ms' md' g (HS & HSA & HMR & HW & HB & HH) Ht2 Hfr Hsep Hn0 HS' HSA' HMR' HW' HB' Hk Ha0
  (b1 & b2 & Hb1 & Hb2).
set (E2 := post_env E k (ms_regs ms') g) in *.
assert (HA2 : env_agree k E E2) by apply post_env_agree.
assert (Hqin : In (q, n) (user_blocks A')) by (rewrite Hb1; apply in_or_app; right; left; reflexivity).
destruct (mr_blocks B MR LAWS L' A' _ md' q (n) 0 HMR' Hqin ltac:(lia)) as (_ & Hq1 & Hq2 & _).
pose proof (mr_blocks_aligned B MR LAWS L' A' _ md' q (n) HMR' Hqin) as Hal.
pose proof YM05.alloc_ceiling_val as ACV.
assert (Hewu : bv_unsigned (ew E2 (k + 4)) = ptr_addr L' q)
  by (unfold E2; rewrite post_env_a0, Ha0; apply u64_id; lia).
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
  exact (blocks_mid_distinct API L' A' _ md' b1 b2 q (n) p s HMR' Hb1 Hp ltac:(lia) Hs). }
split.
- destruct HF2 as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  unfold st_okF, with_mem; cbn [ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts].
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj _ H9)))))))).
  change (ri_rt2 ri) with (ss_mem (rn_pre s1 ri k)).
  apply (mem_ok_add_wblock B MR LAWS AX E2 _ _ (ss_facts (rn_pre s1 ri k)) L' A' md' q (n) (k + 4) gb []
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


Theorem WB6_post : forall E s1 ms1 md L A gb gbk k k' ra clob nq qsz qlo q lo hi zc E' ms' d pl,
Inv API E s1 ms1 md L A gb k -> le_gb gbk gb ->
blk_size gb nq = Some qsz -> In (q, qsz) (user_blocks A) -> ptr_addr L q = bv_unsigned (ew E nq) ->
0 <= lo -> d + pl <= ptr_addr L q + qsz -> 0 <= qlo <= qsz -> ptr_addr L q + lo <= d -> d + pl <= ptr_addr L q + hi ->
wpost_check s1 k gbk nq qlo (zc ++ keep_chunks s1 nq lo hi) = true ->
env_agree k E E' -> (k <= k')%nat ->
@st_ok zsegs (fp_of ms1) E' (cpost (wpre s1) ra k clob) ms' ->
MR L A (ms_mem ms') md ->
(forall a, 0 <= a < 2 ^ 64 -> ~ (d <= a < d + pl) -> ms_mem ms' (Z_to_bv 64 a) = ms_mem ms1 (Z_to_bv 64 a)) ->
Forall (chunk_ok zsegs E' (ms_mem ms') (ptr_addr L q)) zc ->
Inv API E' (wpost s1 ra k clob gbk nq qlo (zc ++ keep_chunks s1 nq lo hi)) ms' md L A gb k'.
Proof.
intros E s1 ms1 md L A gb gbk k k' ra clob nq qsz qlo q lo hi zc E' ms' d pl
  (HS & HSA & HMR & HW & HB & HH) Hle Hbq Hq Hqa Hlo Hhi Hql Hd1 Hd2 Hwc HA Hk HS' HMR' Hout Hzc.
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost_check in Hwc. apply andb_prop in Hwc as [Hwc Hci]. apply andb_prop in Hwc as [Hwc Hsep].
apply andb_prop in Hwc as [Hat Hfr].
set (G := ss_facts s1) in *.
destruct HS' as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
cbn [cpost OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpre with_mem ss_pc ss_regs ss_mem ss_resv ss_facts] in F2, F4, F7, F8, F9.
pose proof (st_okF_regs_ok zsegs E s1 ms1 HS) as _.
destruct HH as (HH1 & HH2 & HH3).
destruct (HH1 nq qsz (blk_size_In _ _ _ Hbq)) as (Hnq & Hqsz & _).
destruct (mr_blocks B MR LAWS L A (ms_mem ms1) md q qsz 0 HMR Hq ltac:(lia)) as (_ & Hqlo & Hqhi & _).
pose proof YM05.alloc_ceiling_val as ACV.
assert (Hat' := Hat). unfold ss_atoms_lt in Hat'. apply andb_prop in Hat' as [Hat' _].
apply andb_prop in Hat' as [Hat' Hfa]. apply andb_prop in Hat' as [_ Hma].
assert (HSA' : stack_anchored E' G) by exact (stack_anchored_agree_ss k E E' s1 HA Hat HSA).
assert (Eq' : bv_unsigned (ew E' nq) = ptr_addr L q) by (rewrite (proj1 HA nq Hnq); symmetry; exact Hqa).
pose proof HS as (_ & _ & _ & _ & _ & _ & _ & HM1 & HG1).
assert (Hnot : forall x, ~ (d <= x < d + pl) -> 0 <= x < 2 ^ 64 -> ms_mem ms' (Z_to_bv 64 x) = ms_mem ms1 (Z_to_bv 64 x))
  by (intros x Hx Hr; exact (Hout x Hr Hx)).
(* the kept regions *)
assert (HK : mem_ok zsegs E' (ms_mem ms') (wb_mem s1 gbk nq)).
{ apply (mem_ok_agree zsegs k E E'); [exact HA | apply mem_atoms_lt_filter; exact Hma|].
  pose proof (mem_ok_filter zsegs E (ms_mem ms1) (wb_keep G gbk nq) (ss_mem s1) HM1) as HMf.
  apply (mem_ok_ext_same zsegs E (ms_mem ms1) (ms_mem ms') _ HMf).
  intros r x Hr Hx.
  pose proof HMf as (_ & HFo & _). rewrite Forall_forall in HFo. destruct (HFo r Hr) as (Hr1 & Hr2 & _).
  apply Hnot; [|lia].
  apply filter_In in Hr as [Hr Hkeep]. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wb_keep in Hkeep. apply orb_true_iff in Hkeep as [Hs|Ho].
  - destruct (Z_le_gt_dec pl 0) as [Hp0|Hp0]; [lia|].
    pose proof (sep_check_disjoint B MR LAWS AX E (ms_mem ms1) G L A md q qsz [r]
      (YP09.mkRegion (Some nq) (d - ptr_addr L q) (d - ptr_addr L q + pl) 0 0 []) nq HG1 HSA HMR Hq eq_refl
      ltac:(cbn; lia) ltac:(cbn [YP09.r_lo]; lia) ltac:(cbn [YP09.r_hi]; lia)
      ltac:((first [lazymatch goal with |- _ <> @nil _ => discriminate end | vm_compute; discriminate])) Hs r
      (or_introl eq_refl)) as Hdj.
    unfold extent_disjoint in Hdj. cbn [YP09.r_base YP09.r_lo YP09.r_hi base_val] in Hdj. rewrite <- Hqa in Hdj. lia.
  - unfold oth_blk in Ho. destruct (r_base r) as [kb|] eqn:Hrb; [|discriminate].
    apply andb_prop in Ho as [Hne Ho]. apply negb_true_iff in Hne. apply Nat.eqb_neq in Hne.
    pose proof (blk_size_le gbk gb kb Hle) as Hx0.
    destruct (blk_size gbk kb) as [sz0|] eqn:Hbk0; [|discriminate].
    destruct (blk_size gb kb) as [sz'|] eqn:Hbk; [|contradiction]. cbn [osz_le] in Hx0.
    apply andb_prop in Ho as [Ho1 Ho2]. apply Z.leb_le in Ho1. apply Z.leb_le in Ho2.
    destruct (HH1 kb sz' (blk_size_In _ _ _ Hbk)) as (_ & _ & p' & Hp' & Hpa').
    assert (Hne' : ptr_addr L q <> ptr_addr L p').
    { rewrite Hqa, Hpa'. intros Heq. apply (HH3 kb sz' nq qsz (blk_size_In _ _ _ Hbk) (blk_size_In _ _ _ Hbq) Hne).
      symmetry. exact Heq. }
    pose proof (blocks_disj MR LAWS L A (ms_mem ms1) md q qsz p' sz' HMR Hq Hp' Hne') as Hdj.
    cbn [base_val] in Hx. rewrite <- Hpa' in Hx. lia. }
(* q's chunks *)
assert (HC : Forall (chunk_ok zsegs E' (ms_mem ms') (ptr_addr L q)) (zc ++ keep_chunks s1 nq lo hi)).
{ apply Forall_app. split; [exact Hzc|]. rewrite Forall_forall. intros c Hc.
  pose proof Hc as Hc'. unfold keep_chunks in Hc'. apply filter_In in Hc' as [Hc' Hout'].
  apply in_flat_map in Hc' as (c0 & Hc0 & Htr).
  unfold blk_chunks in Hc0. apply in_flat_map in Hc0 as (r & Hr & Hc0).
  destruct (r_base r) as [n|] eqn:Hrb; [|destruct Hc0]. destruct (Nat.eqb_spec n nq) as [->|]; [|destruct Hc0].
  pose proof HM1 as (_ & HFo & _). rewrite Forall_forall in HFo.
  assert (Hra : region_atoms_lt k r = true) by (exact (proj1 (forallb_forall _ _) Hma r Hr)).
  pose proof (region_ok_agree zsegs k E E' (ms_mem ms1) r HA Hra (HFo r Hr)) as (_ & _ & _ & Hcs).
  rewrite Forall_forall in Hcs. specialize (Hcs c0 Hc0). rewrite Hrb in Hcs. cbn [base_val] in Hcs. rewrite Eq' in Hcs.
  pose proof (chunk_ok_trim zsegs E' (ms_mem ms1) _ lo hi c0 c Hcs Htr) as Hc1.
  pose proof (proj1 (forallb_forall _ _) Hci c (in_or_app _ _ _ (or_intror Hc))) as Hin.
  unfold chunk_inside, wblock_region in Hin; cbn [YP09.r_lo YP09.r_hi] in Hin.
  apply andb_prop in Hin as [Hin Hl0]. apply andb_prop in Hin as [Hi1 Hi2].
  apply Z.leb_le in Hi1. apply Z.leb_le in Hi2. apply Z.leb_le in Hl0.
  unfold chunk_out in Hout'. apply orb_true_iff in Hout' as [Ho|Ho]; apply Z.leb_le in Ho;
  apply (chunk_ok_frame zsegs E' (ms_mem ms1) (ms_mem ms') _ c Hc1); intros i Hi; apply Hnot; lia. }
(* the invariant *)
split.
- unfold st_okF, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost; cbn [ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts].
  split; [rewrite F1; cbn [fp_regs fp_of]; exact (fregs_ok_agree k E E' _ _ HA Hfr (st_okF_fregs_ok zsegs E s1 ms1 HS))|].
  split; [exact F2|]. split; [exact F3|]. split; [exact F4|].
  split; [rewrite F5; cbn [fp_csr fp_of]; exact (st_okF_frm zsegs E s1 ms1 HS)|].
  split; [exact F6|]. split; [exact F7|]. split; [| exact F9].
  apply (mem_ok_shrink zsegs E' (ms_mem ms') nq qsz qlo); [| lia | exact Hci].
  apply (mem_ok_add_wblock B MR LAWS AX E' (ms_mem ms') _ G L A md q qsz nq (drop_gb nq gb) _ HK F9 HSA' HMR' Hq Eq' Hqsz
    ltac:(discriminate) (block_sep_check_mono _ _ (le_gb_drop nq _ _ Hle) _ _ Hsep)).
  + intros a s Hin. unfold drop_gb in Hin. apply filter_In in Hin as [Hin Hne]. cbn [fst] in Hne.
    apply negb_true_iff in Hne. apply Nat.eqb_neq in Hne.
    destruct (HH1 a s Hin) as (Ha & _ & p & Hp & Hpa). exists p. split; [exact Hp|].
    split; [rewrite (proj1 HA a Ha); exact Hpa|].
    intros ->. apply (HH3 a s nq qsz Hin (blk_size_In _ _ _ Hbq) Hne). rewrite <- Hpa, <- Hqa. reflexivity.
  + exact HC.
  + exact (chunk_inside_mono nq qlo qsz _ ltac:(lia) Hci).
- split; [exact HSA'|]. split; [exact HMR'|]. split; [exact HW|]. split; [exact HB|].
  exact (HeapInv_agree E E' L A gb k k' (conj HH1 (conj HH2 HH3)) HA Hk).
Qed.

(* memcpy(d, s, 0): nothing is written *)
Definition memcpy0_check (ss : sstate) (ra : Z) (k : nat) : bool :=
(ss_pc ss =? src0_A_memcpy) &&
match ss_resv ss with None => true | Some _ => false end &&
sv_eqb (sr_get (ss_regs ss) 1) (SLit ra) && bv_eqb (v_jalr (Z_to_bv 64 ra) 0) (Z_to_bv 64 ra) &&
ss_atoms_lt k ss.
Theorem src0_memcpy0_site : forall E ss ms md L A k ra T,
st_ok src0segs E ss ms -> memcpy0_check ss ra k = true -> MR L A (ms_mem ms) md ->
getr (ms_regs ms) 12%bv = Z_to_bv 64 0 ->
(forall ms', st_ok src0segs (havoc E k (map (getr (ms_regs ms')) memcpy_clob)) (memcpy_post ss ra k) ms' ->
   ms_mem ms' = ms_mem ms -> realizes src0segs (mkCfg ms' md) T) ->
realizes src0segs (mkCfg ms md) T.
Proof.
intros E ss ms md L A k ra T HS Hck HMR Ha2 HK.
unfold memcpy0_check in Hck.
apply andb_prop in Hck as [Hck Hat].
apply andb_prop in Hck as [Hck Hjr]. apply andb_prop in Hck as [Hck Hra]. apply andb_prop in Hck as [Hpc Hrv].
apply Z.eqb_eq in Hpc. apply sv_eqb_eq in Hra. apply bv_eqb_eq in Hjr.
destruct (ss_resv ss) eqn:Hrv'; [discriminate|].
destruct (mr_model _ _ LAWS _ _ _ _ HMR) as (Hh & Hlz & Hmat).
pose proof (st_ok_mkst src0segs E ss ms HS Hrv') as Hshape.
rewrite Hshape in HS |- *. rewrite Hpc in HS |- *. cbn [ms_regs ms_mem mkst] in *.
pose proof (u64_range (getr (ms_regs ms) 10%bv)) as Hd. pose proof (u64_range (getr (ms_regs ms) 11%bv)) as Hs.
destruct (src0_memcpy [] (getr (ms_regs ms) 10%bv) (getr (ms_regs ms) 11%bv) (Z_to_bv 64 0) (ms_mem ms) (seg_rom src0segs) (ms_regs ms)
  eq_refl eq_refl Ha2 eq_refl eq_refl
  ltac:(apply store_ok_of_all; [cbn; lia | intros x Hx; cbn in Hx; lia])
  ltac:(cbn; lia) ltac:(cbn; lia) ltac:(cbn; lia)) as (regs' & Hms & Hd' & Hfr).
apply (rz_msteps src0segs _ _ md T Hh Hlz Hms).
apply HK; [| reflexivity].
replace (v_jalr (getr (ms_regs ms) 1%bv) 0) with (Z_to_bv 64 ra).
2:{ destruct HS as (_ & _ & _ & _ & _ & _ & Hregs & _). rewrite (Hregs 1%bv), Hra. cbn [sv_denot ms_regs]. symmetry. exact Hjr. }
unfold memcpy_post. change (junk_upd k memcpy_clob) with ([] ++ junk_upd k memcpy_clob).
eapply (st_ok_splice_havoc src0segs k E ss (ms_regs ms) regs' _ ra (ms_mem ms) _ (ss_mem ss) [] memcpy_clob HS Hat).
* vm_compute. reflexivity.
* vm_compute. reflexivity.
* reflexivity.
* unfold ss_atoms_lt in Hat. apply andb_prop in Hat as [Hat _]. apply andb_prop in Hat as [Hat _]. apply andb_prop in Hat as [_ Hm]. exact Hm.
* cbn [map fst app]. intros r Hr. apply Hfr; intros ->; cbn in Hr; discriminate.
* constructor.
* destruct HS as (_ & _ & _ & _ & _ & _ & _ & HM & _). exact HM.
Qed.
End m.

Print Assumptions PM6_SOME_ok.
Print Assumptions REA6_ok.
Print Assumptions WB6_post.
Print Assumptions src0_memcpy0_site.

End NativeWorldImage.

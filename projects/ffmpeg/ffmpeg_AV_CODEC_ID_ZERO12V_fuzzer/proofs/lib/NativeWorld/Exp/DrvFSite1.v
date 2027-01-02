(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YL0d.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YL0d.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YL0d.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/YL0d.v: its malloc_site, restated for posix_memalign and realloc(NULL, n) on the granted paths only, with the frame clause of the callee's contract passed on (pm_site04_allf, realloc_null_site04_bigf). *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlBig4.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2PmSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmGlue.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaTop.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation G10 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY01.G10 native_image_ctx) (only parsing).
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
Local Notation HW' := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN06.HW' native_image_ctx) (only parsing).
Local Notation Ha0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.Ha0 native_image_ctx) (only parsing).
Local Notation Hctx := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1s.Hctx native_image_ctx) (only parsing).
Local Notation Herr := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0d.Herr native_image_ctx) (only parsing).
Local Notation Hin := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.Hin native_image_ctx) (only parsing).
Local Notation Hn := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hn native_image_ctx) (only parsing).
Local Notation Hn62 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.Hn62 native_image_ctx) (only parsing).
Local Notation S1 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.S1 native_image_ctx) (only parsing).
Local Notation S2 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.S2 native_image_ctx) (only parsing).
Local Notation S3 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.S3 native_image_ctx) (only parsing).
Local Notation S4 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.S4 native_image_ctx) (only parsing).
Local Notation S5 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.S5 native_image_ctx) (only parsing).
Local Notation S7 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.S7 native_image_ctx) (only parsing).
Local Notation S8 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.S8 native_image_ctx) (only parsing).
Local Notation call_post_frame_ks := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.call_post_frame_ks native_image_ctx) (only parsing).
Local Notation chunk_ok_rebase := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.chunk_ok_rebase native_image_ctx) (only parsing).
Local Notation site_check_ks_sound := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.site_check_ks_sound native_image_ctx) (only parsing).
Local Notation slot_avoid_sound := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.slot_avoid_sound native_image_ctx) (only parsing).
Local Notation st_ok_after_call_ks := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.st_ok_after_call_ks native_image_ctx) (only parsing).
Local Notation st_ok_mkst := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1d.st_ok_mkst native_image_ctx) (only parsing).
(* DrvFSite1: the allocator sites of the frame layer: AlBig7.pm_site04_all and RnBig0.realloc_null_site04_big
   with call_post_k's frame clause passed on (pm_site04_allf, realloc_null_site04_bigf), as LeafSite.pm_site04f does
   for pm_site04: outside the callee's scratch (and the slot), memory above alloc_ceiling and the image's bytes that are
   neither the allocator's statics nor its context keep their bytes and their writability; the scratch (and the slot)
   is writable after the call.  The proofs are those lemmas' proofs, plus the clause (copied from LeafSite). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK14 YK1b YK1a YK0s YK15 YM06 YM02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP0m YP0e YP09 YP0l YP06 YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP04 YP01 YN3v.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0i YO0f YO0x.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03 YL07 YL01 YL0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require YL0c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK PmGlue AvSite PmSiteA PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResA ResB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv2PmSite AlBig4.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaDefs ReaW02 ReaAllocReallocOK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ReaTop.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0n YO0p YO0j.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope bv_scope.
Open Scope Z_scope.
Section c. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Section e.
Variable B : malloc_syms.
Variable MR : MR_t.
Hypothesis LAWS : MR_laws B MR.
Hypothesis AX : AllocExtra B MR.
Let segs := ms_segs B.
Variables (pmpc repl : Z).
Hypothesis PMR : pm16_realizes_all B MR pmpc repl.
Theorem pm_site04_allf : forall E ss ms md L A n sp_off slot_off keep blks k l0 l1 rs0 rs2 ra (T : TSet),
st_ok segs E ss ms -> stack_anchored E (ss_facts ss) ->
site_check_ks B ss pmpc ra sp_off slot_off keep blks k l0 l1 = true ->
drv_add_statics B (map snd l0) (k + 16) = Some rs0 ->
drv_add_statics B (map snd l1) (k + 16) = Some rs2 ->
ss_atoms_lt (k + 17) (post_state ss ra k rs2) = true ->
MR L A (ms_mem ms) md -> WF A -> bounded A ->
(st_init_done A = false -> auxv_pre B (ly_sec L) (bv_unsigned (ew E 0) + sp_off) (ms_mem ms)) ->
getr (ms_regs ms) 12%bv = Z_to_bv 64 n -> 0 < n < 2 ^ 62 ->
(forall i, 0 <= i < 4 -> mbyte segs (ms_mem ms) (repl + i) = Some (Z_to_bv 8 0)) ->
(forall kb sz, In (kb, sz) blks -> exists p, In (p, sz) (user_blocks A) /\ ptr_addr L p = bv_unsigned (ew E kb)) ->
ok04 mgrant (malloc n A) ->
(* a block: stored in the slot, a0 = 0 *)
(forall q A' L' ms' md' g tr,
st_ok segs (pm_env E k (ms_regs ms') g (ptr_addr L' q)) (post_state ss ra k (slot_region slot_off (k + 17) :: rs2)) ms' ->
stack_anchored (pm_env E k (ms_regs ms') g (ptr_addr L' q)) (ss_facts ss) ->
MR L' A' (ms_mem ms') md' -> WF A' -> bounded A' ->
(exists vm', md' = with_vmmaps vm' md) ->
cpath04 (malloc n A) tr (Some q, A') ->
(forall p sz, In (p, sz) (user_blocks A) -> In (p, sz) (user_blocks A') /\ ptr_addr L' p = ptr_addr L p) ->
(forall a, alloc_ceiling <= a -> a < 2 ^ 64 ->
~ (bv_unsigned (ew E 0) + sp_off - PM_STACK <= a < bv_unsigned (ew E 0) + sp_off) ->
~ (bv_unsigned (ew E 0) + slot_off <= a < bv_unsigned (ew E 0) + slot_off + 8) ->
mbyte segs (ms_mem ms') a = mbyte segs (ms_mem ms) a) ->
(forall p sz i, In (p, sz) (user_blocks A) -> 0 <= i < sz ->
mbyte segs (ms_mem ms') (ptr_addr L p + i) = mbyte segs (ms_mem ms) (ptr_addr L p + i)) ->
getr (ms_regs ms') 10%bv = Z_to_bv 64 0 -> ptr_addr L' q <> 0 ->
(exists b1 b2, user_blocks A' = b1 ++ (q, n) :: b2 /\ user_blocks A = b1 ++ b2) ->
(allzero_block A' q = true ->
forall i, 0 <= i < n -> mbyte segs (ms_mem ms') (ptr_addr L' q + i) = Some (Z_to_bv 8 0)) ->
(forall a, (alloc_ceiling <= a < 2 ^ 64 \/ (in_img B a /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE))) ->
~ (bv_unsigned (ew E 0) + sp_off - PM_STACK <= a < bv_unsigned (ew E 0) + sp_off) ->
~ (errno_addr B <= a < errno_addr B + 4) ->
~ (bv_unsigned (ew E 0) + slot_off <= a < bv_unsigned (ew E 0) + slot_off + 8) ->
mbyte segs (ms_mem ms') a = mbyte segs (ms_mem ms) a /\ (writable_at segs (ms_mem ms) a <-> writable_at segs (ms_mem ms') a)) ->
(forall a, (bv_unsigned (ew E 0) + sp_off - PM_STACK <= a < bv_unsigned (ew E 0) + sp_off) \/
  (errno_addr B <= a < errno_addr B + 4) -> writable_at segs (ms_mem ms') a) ->
(forall a, bv_unsigned (ew E 0) + slot_off <= a < bv_unsigned (ew E 0) + slot_off + 8 -> writable_at segs (ms_mem ms') a) ->
realizes segs (mkCfg ms' md') T) ->

realizes segs (mkCfg ms md) T.
Proof.
assert (Hs0 : 0 <= PM_STACK) by (unfold PM_STACK, CALLOC_STACK, ALLOC_STACK; lia).
intros E ss ms md L A n sp_off slot_off keep blks k l0 l1 rs0 rs2 ra T HS HSA Hck Hrs0 Hrs2 Hat17 HMR HW HB Haux Ha2 Hn Hrepl
  Hblks Hok HKs.
destruct (site_check_ks_sound B _ _ _ _ _ _ _ _ _ _ Hck) as (Hck0 & Hrl1 & Hma1 & Hat21 & Hcf1 & Hsa1 & H10 & H11 & Hsl &
  (f0 & Hf0 & Hfhi) & (rw & Hrw & Hrwb & Hrw1 & Hrw2) & Herr0 & Hk0).
destruct (site_check_k_sound B PM_STACK _ _ _ _ _ _ _ _ Hck0) as (Hpc & Hra & Hrv & Hcp & Hkc & Herr & Hrl0 & Hat & Hma0 & Hat20 & Hcf0).
pose proof (st_ok_mkst segs E ss ms HS Hrv) as Hshape.
destruct (call_pre_intro_k B MR PM_STACK Hs0 E ss ms L A md sp_off HS HSA HMR HW HB Haux Hcp) as (Hpre & Hsp & Hsplo).
pose proof YM05.alloc_ceiling_val as ACV.
pose proof HS as (_ & _ & _ & _ & _ & _ & Hregs & HM & HG).
pose proof (fact_of_sound E _ 0%nat f0 (proj1 HG) Hf0) as (Hlohi & _ & _).
destruct (ex_intro (fun s => s = bv_unsigned (ew E 0) + slot_off) _ eq_refl) as (res & Hresd).
assert (Hsres : spZ (ms_regs ms) <= res) by (unfold spZ; lia).
assert (Hres8 : res + 8 <= 2 ^ 64) by lia.
assert (Hres0 : 0 <= res) by (pose proof (bv_unsigned_in_range _ (getr (ms_regs ms) 2)); lia).
assert (G10 : getr (ms_regs ms) 10 = Z_to_bv 64 res) by (rewrite (Hregs 10%bv), H10; cbn [sv_denot]; rewrite Hresd; reflexivity).
assert (G11 : getr (ms_regs ms) 11 = Z_to_bv 64 16) by (rewrite (Hregs 11%bv), H11; reflexivity).
assert (Hwr : forall i, 0 <= i < 8 -> writable_at segs (ms_mem ms) (res + i)).
{ intros i Hi. destruct (mem_ok_region segs E _ _ rw HM Hrw) as (_ & _ & Hw & _). rewrite Hrwb in Hw. cbn [base_val] in Hw.
  replace (res + i) with (bv_unsigned (ew E 0%nat) + (slot_off + i)) by lia. apply Hw. lia. }
rewrite Hshape in HS |- *. rewrite Hpc in HS |- *. cbn [ms_regs ms_mem mkst] in *.
apply (mreal_const04 segs _ _ _ T (PMR L A (ms_regs ms) (ms_mem ms) md n res Hpre G10 G11 Ha2 Hn Hsres Hres8 Hwr Hrepl));
  [apply malloc_safe; [exact HW | lia] | exact Hok |].
intros [r A'] c' tr Hpath (L' & regs' & mem' & md' & -> & Hpost & Hres). cbn [fst snd] in Hres.
assert (Hincl : forall p sz, In (p, sz) (user_blocks A) -> In (p, sz) (user_blocks A')).
{ intros p sz Hin. destruct r as [q|].
- destruct Hres as (_ & _ & (b1 & b2 & Ea & Eb) & _). rewrite Eb in Hin. rewrite Ea.
apply in_app_iff in Hin. apply in_app_iff. destruct Hin; [left; assumption | right; right; assumption].
- rewrite Hres. exact Hin. }
pose proof Hpost as (HMR' & HW' & HB' & Hly & Hstab & Hregs' & Hvm & _).
assert (Hblks' : forall kb sz, In (kb, sz) blks -> exists p, In (p, sz) (user_blocks A) /\ In (p, sz) (user_blocks A') /\
  ptr_addr L p = bv_unsigned (ew E kb))
  by (intros kb sz Hin; destruct (Hblks kb sz Hin) as (p & Hp & Ha); exists p; auto).
destruct r as [q|].
- (* a block *)
destruct Hres as (Ha0 & Hnz & (b1 & b2 & Hb1 & Hb2) & Hzero & Hwm & Hwr').
assert (HE : forall a, pm_E res (Some q, A') a -> (0 <= a < alloc_ceiling /\ ~ in_img B a) \/
  (bv_unsigned (ew E 0) + slot_off <= a < bv_unsigned (ew E 0) + slot_off + 8))
  by (intros a Ha; cbn [pm_E fst] in Ha; right; lia).
assert (HS1 := st_ok_after_call_ks B MR LAWS AX PM_STACK Hs0 k E ss (ms_regs ms) _ (ms_mem ms) md (pm_E res (Some q, A')) L A L' A'
  regs' mem' md' sp_off slot_off ra keep blks l1 HS HSA Hat HMR Hpost Hkc Herr Herr0 Hsp Hsplo Hsl ltac:(lia) HE Hblks'
  Hrl1 Hma1 Hcf1 Hsa1 Hra).
pose proof Hrs2 as Hext. apply drv_add_statics_ext in Hext.
unfold drv_add_statics in Hrs2.
destruct (abs_region_index (map snd l1) (ms_got_guard B) 0) as [i1|]; [|discriminate].
destruct (abs_region_index (map snd l1) (ms_libc B + 3) 0) as [i2|]; [|discriminate].
destruct (abs_region_index (map snd l1) (ms_guard B) 0) as [i3|]; [|discriminate].
destruct (st_ok_statics B MR AX _ _ (mkst regs' (getr (ms_regs ms) 1%bv) mem' (seg_rom segs)) L' A' md' (k + 16) i1 i2 i3 rs2
HS1 HMR' Hat21 Hrs2) as (g & Hg01 & HS2).
set (E2 := pm_env E k regs' g (ptr_addr L' q)).
assert (HA2 : env_agree k E E2).
{ unfold E2, pm_env. eapply env_agree_trans; [apply post_env_agree|]. eapply env_agree_le; [| apply env_agree_ewset]. lia. }
assert (HS3 : st_ok segs E2 (post_state ss ra k rs2) (mkst regs' (getr (ms_regs ms) 1%bv) mem' (seg_rom segs)))
  by (apply (st_ok_agree segs (k + 17) (post_env E k regs' g)); [exact HS2 | apply env_agree_ewset | exact Hat17]).
assert (Hin' : In (q, n) (user_blocks A')) by (rewrite Hb1; apply in_or_app; right; left; reflexivity).
destruct (mr_blocks B MR LAWS L' A' mem' md' q n 0 HMR' Hin' ltac:(lia)) as (_ & Hq1 & Hq2 & _).
assert (E20 : ew E2 0 = ew E 0) by (apply (proj1 HA2); lia).
apply (HKs q A' L' (mkst regs' (getr (ms_regs ms) 1%bv) mem' (seg_rom segs)) md' g tr).
+ destruct HS3 as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9).
  unfold st_ok. cbn [ms_regs mkst]. fold E2.
  repeat (split; [assumption|]). split; [| exact S9].
  apply (YL0c.mem_ok_cons B); [exact S8 | | |].
  * unfold slot_region, region_wf, chunk_inside, c_len, cv_len. cbn [r_lo r_hi r_wlo r_whi r_chunks c_off c_val forallb].
    repeat match goal with |- context [?a <=? ?b] => replace (a <=? b) with true by (symmetry; apply Z.leb_le; lia) end.
    cbn. rewrite ?orb_true_r. reflexivity.
  * unfold region_ok, slot_region. cbn [r_base r_lo r_hi r_wlo r_whi r_chunks base_val]. cbn [ms_mem mkst]. rewrite E20.
    split; [lia|]. split; [lia|]. split.
    { intros o Ho. apply Hwr'. lia. }
    constructor; [| constructor].
    apply chunk_ok_rebase. replace (bv_unsigned (ew E 0) + slot_off) with res by lia.
    apply (atom_chunk_ok B E2 mem' res (k + 17) (ptr_addr L' q)); [lia | apply ew_ewset_same | exact Hwm].
  * intros r' Hr'. destruct (in_extent_of _ _ r' Hext Hr') as (r0 & Hr0 & Eb & El & Eh).
    pose proof (forallb_In _ _ r0 Hma1 Hr0) as Hra0. unfold region_atoms_lt in Hra0. apply andb_prop in Hra0 as [Hob _].
    assert (Hav := slot_avoid_sound B MR LAWS E (ss_facts ss) L A (ms_mem ms) md blks slot_off (map snd l1) r0 HG HMR Hblks
      ltac:(lia) Hsa1 Hr0).
    rewrite <- (base_val_agree k E E2 (r_base r0) HA2 Hob) in Hav.
    unfold extent_disjoint, slot_region. cbn [r_base r_lo r_hi base_val]. rewrite E20. rewrite <- Eb, <- El, <- Eh. lia.
+ apply (stack_anchored_agree_ss k E _ ss HA2 Hat HSA).
+ exact HMR'.
+ exact HW'.
+ exact HB'.
+ exact Hvm.
+ exact Hpath.
+ intros p sz Hin. split; [apply Hincl; exact Hin | apply (Hstab p sz Hin (Hincl p sz Hin))].
+ cbn [ms_mem mkst]. intros a Ha Ha64 Hns Hnsl.
  destruct (call_post_frame_ks B MR LAWS AX PM_STACK Hs0 L A (ms_regs ms) (ms_mem ms) md (pm_E res (Some q, A')) L' A' regs' mem' md'
    E sp_off slot_off keep blks HMR Hpost Hkc Herr Hsp Hsplo Hsl HE Hblks') as (F1 & _).
  exact (proj1 (F1 a Ha Ha64 Hns Hnsl)).
+ cbn [ms_mem mkst]. intros p sz i Hin Hi. destruct Hpost as (_ & _ & _ & _ & _ & _ & _ & _ & Hbk & _).
  exact (Hbk p sz i Hin (Hincl p sz Hin) Hi).
+ exact Ha0.
+ exact Hnz.
+ exists b1, b2. split; assumption.
+ exact Hzero.
+ cbn [ms_mem ms_regs mkst]. intros a Ha Hns Hne Hnsl.
  destruct Hpost as (_ & _ & _ & _ & _ & _ & _ & Hfr & _).
  destruct (Hfr a) as [F1 F2].
  * destruct Ha as [Ha|(Ha & _)]; [left; exact Ha | right; exact Ha].
  * intros Ho. destruct Ha as [Ha|(Ha & Hst & Hctx)].
    -- pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho). lia.
    -- destruct Ho as [Ho|Ho]; [exact (Hctx (ax_img AX L A (ms_mem ms) md a HMR Ha Ho)) | exact (Hst Ho)].
  * intros Ho. destruct Ha as [Ha|(Ha & Hst & Hctx)].
    -- pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR' Ho). lia.
    -- destruct Ho as [Ho|Ho]; [exact (Hctx (ax_img AX L' A' mem' md' a HMR' Ha Ho)) | exact (Hst Ho)].
  * unfold scratch_k, spZ. rewrite Hsp. intros [Hs|Hs]; [exact (Hns Hs) | exact (Hne Hs)].
  * cbn [pm_E fst]. intros Hs. apply Hnsl. lia.
  * split; [exact F1 | exact F2].
+ cbn [ms_mem ms_regs mkst]. intros a Ha. destruct Hpost as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hscr). apply Hscr.
  unfold scratch_k, spZ. rewrite Hsp. exact Ha.
+ cbn [ms_mem mkst]. intros a Ha. apply Hwr'. lia.
- (* no block: not on a granted path *)
exfalso. assert (Hov : size_overflows n = false) by (unfold size_overflows in *; apply Z.leb_gt; lia).
destruct (malloc_cpath04_some n A tr (None, A') Hov Hpath) as (p & Hp). discriminate Hp.
Qed.
End e.
End c.
Section c. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Section e.
Variable B : malloc_syms.
Variable MR : MR_t.
Hypothesis LAWS : MR_laws B MR.
Hypothesis AX : AllocExtra B MR.
Let segs := ms_segs B.
Variable rpc : Z.
Hypothesis Hrpc : rea_ms_realloc = Some rpc.
Section n.
Hypothesis RN : realloc_null_realizes B MR.
Theorem realloc_null_site04_bigf : forall E ss ms md L A n sp_off keep blks k l1 rs2 ra (T : TSet),
st_ok segs E ss ms -> stack_anchored E (ss_facts ss) ->
site_check_k B REALLOC_STACK ss rpc ra sp_off keep blks k l1 = true ->
drv_add_statics B (map snd l1) (k + 16) = Some rs2 ->
MR L A (ms_mem ms) md -> WF A -> bounded A ->
(st_init_done A = false -> auxv_pre B (ly_sec L) (bv_unsigned (ew E 0) + sp_off) (ms_mem ms)) ->
getr (ms_regs ms) 10%bv = Z_to_bv 64 0 ->
getr (ms_regs ms) 11%bv = Z_to_bv 64 n -> 0 <= n < 2 ^ 62 ->
(forall kb sz, In (kb, sz) blks -> exists p, In (p, sz) (user_blocks A) /\ ptr_addr L p = bv_unsigned (ew E kb)) ->
ok04 mgrant (realloc None n A) ->
(forall q A' L' ms' md' g tr,
st_ok segs (post_env E k (ms_regs ms') g) (post_state ss ra k rs2) ms' ->
stack_anchored (post_env E k (ms_regs ms') g) (ss_facts ss) ->
MR L' A' (ms_mem ms') md' -> WF A' -> bounded A' ->
(exists vm', md' = with_vmmaps vm' md) ->
cpath04 (realloc None n A) tr (Some q, A') ->
(forall p sz, In (p, sz) (user_blocks A) -> In (p, sz) (user_blocks A') /\ ptr_addr L' p = ptr_addr L p) ->
(forall a, alloc_ceiling <= a -> a < 2 ^ 64 ->
~ (bv_unsigned (ew E 0) + sp_off - REALLOC_STACK <= a < bv_unsigned (ew E 0) + sp_off) ->
mbyte segs (ms_mem ms') a = mbyte segs (ms_mem ms) a) ->
(forall p sz i, In (p, sz) (user_blocks A) -> 0 <= i < sz ->
mbyte segs (ms_mem ms') (ptr_addr L p + i) = mbyte segs (ms_mem ms) (ptr_addr L p + i)) ->
getr (ms_regs ms') 10%bv = Z_to_bv 64 (ptr_addr L' q) -> ptr_addr L' q <> 0 ->
(exists b1 b2, user_blocks A' = b1 ++ (q, n) :: b2 /\ user_blocks A = b1 ++ b2) ->
(forall a, (alloc_ceiling <= a < 2 ^ 64 \/ (in_img B a /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE))) ->
~ (bv_unsigned (ew E 0) + sp_off - REALLOC_STACK <= a < bv_unsigned (ew E 0) + sp_off) ->
~ (errno_addr B <= a < errno_addr B + 4) ->
mbyte segs (ms_mem ms') a = mbyte segs (ms_mem ms) a /\ (writable_at segs (ms_mem ms) a <-> writable_at segs (ms_mem ms') a)) ->
(forall a, (bv_unsigned (ew E 0) + sp_off - REALLOC_STACK <= a < bv_unsigned (ew E 0) + sp_off) \/
  (errno_addr B <= a < errno_addr B + 4) -> writable_at segs (ms_mem ms') a) ->
realizes segs (mkCfg ms' md') T) ->
realizes segs (mkCfg ms md) T.
Proof.
assert (Hs0 : 0 <= REALLOC_STACK) by (unfold REALLOC_STACK, ALLOC_STACK; lia).
intros E ss ms md L A n sp_off keep blks k l1 rs2 ra T HS HSA Hck Hrs2 HMR HW HB Haux Ha0 Ha1 Hn Hblks Hok HK.
destruct (site_check_k_sound B REALLOC_STACK _ _ _ _ _ _ _ _ Hck)
  as (Hpc & Hra & Hrv & Hcp & Hkc & Herr & Hrl & Hat & Hma & Hat2 & Hcf).
pose proof (st_ok_mkst segs E ss ms HS Hrv) as Hshape.
destruct (call_pre_intro_k B MR REALLOC_STACK Hs0 E ss ms L A md sp_off HS HSA HMR HW HB Haux Hcp) as (Hpre & Hsp & Hsplo).
rewrite Hshape in HS |- *. rewrite Hpc in HS |- *. cbn [ms_regs ms_mem mkst] in *.
pose proof Hn as Hn62.
apply (mreal_const04 segs _ _ _ T (RN rpc L A (ms_regs ms) (ms_mem ms) md n Hrpc Hpre Ha0 Ha1 Hn62));
  [cbn [realloc]; apply malloc_safe; [exact HW | lia] | exact Hok |].
intros [r A'] c' tr Hpath (L' & regs' & mem' & md' & -> & Hpost & Hres). cbn [fst snd] in Hres.
destruct r as [q|].
2:{ exfalso. assert (Hov : size_overflows n = false) by (unfold size_overflows, MMAP_THRESHOLD in *; apply Z.leb_gt; lia).
    cbn [realloc] in Hpath. destruct (malloc_cpath04_some n A tr (None, A') Hov Hpath) as (p & Hp). discriminate Hp. }
destruct Hres as (Ha0' & Hnz & (b1 & b2 & Ea & Eb)).
assert (Hincl : forall p sz, In (p, sz) (user_blocks A) -> In (p, sz) (user_blocks A')).
{ intros p sz Hin. rewrite Eb in Hin. rewrite Ea.
  apply in_app_iff in Hin. apply in_app_iff. destruct Hin; [left; assumption | right; right; assumption]. }
pose proof Hpost as (HMR' & HW' & HB' & Hly & Hstab & Hregs & Hvm & _ & Hbk & _).
assert (Hblks' : forall kb sz, In (kb, sz) blks -> exists p, In (p, sz) (user_blocks A) /\ In (p, sz) (user_blocks A') /\
  ptr_addr L p = bv_unsigned (ew E kb))
  by (intros kb sz Hin; destruct (Hblks kb sz Hin) as (p & Hp & Ha); exists p; auto).
assert (HS1 := st_ok_after_call_k B MR LAWS AX REALLOC_STACK k E ss (ms_regs ms) _ (ms_mem ms) md (fun _ => False) L A L' A'
  regs' mem' md' sp_off ra keep blks l1 HS HSA Hat HMR Hpost Hkc Herr Hsp Hsplo
  ltac:(intros a F; destruct F) Hblks' Hrl Hma Hcf Hra).
unfold drv_add_statics in Hrs2.
destruct (abs_region_index (map snd l1) (ms_got_guard B) 0) as [i1|]; [|discriminate].
destruct (abs_region_index (map snd l1) (ms_libc B + 3) 0) as [i2|]; [|discriminate].
destruct (abs_region_index (map snd l1) (ms_guard B) 0) as [i3|]; [|discriminate].
destruct (st_ok_statics B MR AX _ _ (mkst regs' (getr (ms_regs ms) 1%bv) mem' (seg_rom segs)) L' A' md' (k + 16) i1 i2 i3 rs2
  HS1 HMR' Hat2 Hrs2) as (g & Hg01 & HS2).
apply (HK q A' L' (mkst regs' (getr (ms_regs ms) 1%bv) mem' (seg_rom segs)) md' g tr).
- exact HS2.
- apply (stack_anchored_agree_ss k E _ ss (post_env_agree E k regs' g) Hat HSA).
- exact HMR'.
- exact HW'.
- exact HB'.
- exact Hvm.
- exact Hpath.
- intros p sz Hin. split; [apply Hincl; exact Hin | apply (Hstab p sz Hin (Hincl p sz Hin))].
- cbn [ms_mem mkst]. intros a Ha Ha64 Hns.
  destruct (call_post_frame_k B MR LAWS AX REALLOC_STACK L A (ms_regs ms) (ms_mem ms) md (fun _ => False) L' A' regs' mem' md'
    E sp_off keep blks HMR Hpost Hkc Herr Hsp Hsplo ltac:(intros b F; destruct F) Hblks') as (F1 & _).
  exact (proj1 (F1 a Ha Ha64 Hns)).
- cbn [ms_mem mkst]. intros p sz i Hin Hi. exact (Hbk p sz i Hin (Hincl p sz Hin) Hi).
- exact Ha0'.
- exact Hnz.
- exists b1, b2. split; assumption.
- cbn [ms_mem ms_regs mkst]. intros a Ha Hns Hne.
  destruct Hpost as (_ & _ & _ & _ & _ & _ & _ & Hfr & _).
  destruct (Hfr a) as [F1 F2].
  + destruct Ha as [Ha|(Ha & _)]; [left; exact Ha | right; exact Ha].
  + intros Ho. destruct Ha as [Ha|(Ha & Hst & Hctx)].
    * pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho). lia.
    * destruct Ho as [Ho|Ho]; [exact (Hctx (ax_img AX L A (ms_mem ms) md a HMR Ha Ho)) | exact (Hst Ho)].
  + intros Ho. destruct Ha as [Ha|(Ha & Hst & Hctx)].
    * pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR' Ho). lia.
    * destruct Ho as [Ho|Ho]; [exact (Hctx (ax_img AX L' A' mem' md' a HMR' Ha Ho)) | exact (Hst Ho)].
  + unfold scratch_k, spZ. rewrite Hsp. intros [Hs|Hs]; [exact (Hns Hs) | exact (Hne Hs)].
  + intros F. exact F.
  + split; [exact F1 | exact F2].
- cbn [ms_mem ms_regs mkst]. intros a Ha. destruct Hpost as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hscr). apply Hscr.
  unfold scratch_k, spZ. rewrite Hsp. exact Ha.
Qed.
End n.
End e.
End c.
Print Assumptions pm_site04_allf.
Print Assumptions realloc_null_site04_bigf.

End NativeWorldImage.

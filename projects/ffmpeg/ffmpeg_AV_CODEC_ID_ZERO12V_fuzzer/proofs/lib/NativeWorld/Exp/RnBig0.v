(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YL0d.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YL0d.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YL0d.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/YL0d.v: its malloc_site, renamed realloc_null_site04_big and restated for realloc(NULL, n) on the granted paths only. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaTop.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
Local Notation HW' := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN06.HW' native_image_ctx) (only parsing).
Local Notation Ha0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.Ha0 native_image_ctx) (only parsing).
Local Notation Herr := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0d.Herr native_image_ctx) (only parsing).
Local Notation Hin := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.Hin native_image_ctx) (only parsing).
Local Notation Hn := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hn native_image_ctx) (only parsing).
Local Notation Hn62 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.Hn62 native_image_ctx) (only parsing).
(* realloc(NULL, n) at a call site inside a symbolic run, ok04 form, for every 0 <= n < 2^62: ReaSite.realloc_null_site04
   without its n < MMAP_THRESHOLD bound.  ReaDefs.realloc_null_realizes (rea_realloc_null) already covers any
   n < 2^62, the mmap path included (malloc's YN0e), and malloc_safe / malloc_cpath04_some need only
   size_overflows n = false.  Which sizes the grant model lets through (mgrant: one request <= MG_REQ) is the caller's
   ok04 hypothesis; RnBig1.v discharges it from res_ok / room for large n. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK14 YK1b YK1a YK0s YK15 YM06 YM02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP0m YP0e YP09 YP0l YP06 YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP04 YP01 YN3v.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0i YO0f YO0x.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03 YL07 YL01 YL0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0n YO0p YO0j.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK AvSite.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaDefs ReaW02 ReaAllocReallocOK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ReaTop.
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
Variable rpc : Z.
Hypothesis Hrpc : rea_ms_realloc = Some rpc.
Section n.
Hypothesis RN : realloc_null_realizes B MR.
Theorem realloc_null_site04_big : forall E ss ms md L A n sp_off keep blks k l1 rs2 ra (T : TSet),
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
Qed.
End n.
End e.
End c.
Print Assumptions realloc_null_site04_big.

End NativeWorldImage.

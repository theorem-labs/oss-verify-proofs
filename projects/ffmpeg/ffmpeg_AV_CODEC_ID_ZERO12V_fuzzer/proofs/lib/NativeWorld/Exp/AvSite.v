(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YL0d.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YL0d.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YL0d.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/YL0d.v: its site_check, site_check_sound and malloc_site, renamed site_check_k, site_check_k_sound and av_site, for a call of av_malloc, with the callee's stack allowance as a parameter. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvGlue.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmGlue.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
(* A call to av_malloc inside a symbolic run: malloc_site (YL0d.v) with the callee's stack allowance AV_STACK
   (the _k glue of CallK.v) and av_malloc's contract (av_realizes) in place of malloc's. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK14 YK1b YK1a YK0s YK15 YM06 YM02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP0m YP0e YP09 YP0l YP06 YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP04 YP01 YN3v.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0i YO0f YO0x.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03 YL07 YL01 YL0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a YL1b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK AvPre PmGlue AvGlue.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope bv_scope.
Open Scope Z_scope.
Section c. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Section d.
Variable B : malloc_syms.
Variable MR : MR_t.
Hypothesis LAWS : MR_laws B MR.
Hypothesis AX : AllocExtra B MR.
Let segs := ms_segs B.
Variables (stk : Z).
Hypothesis Hstk0 : 0 <= stk.
Definition site_check_k (ss : sstate) (pc ra : Z) (sp_off : Z) (keep : ivl) (blks : list (nat * Z))
(k : nat) (l1 : list (nat * YP09.region)) : bool :=
(ss_pc ss =? pc) && sv_eqb (sr_get (ss_regs ss) 1) (SLit ra) &&
match ss_resv ss with None => true | Some _ => false end &&
call_pre_check_k B stk ss sp_off &&
keep_check (B_nohw B) keep && (errno_addr B + 4 <=? CEIL_MIN) &&
relayout_ok segs (ss_mem ss) l1 &&
ss_atoms_lt k ss && mem_atoms_lt k (map snd l1) &&
ss_atoms_lt (k + 16) (mkSS ra (sr_sets (ss_regs ss) (junk_upd k caller_saved)) (map snd l1) None (ss_facts ss)) &&
call_frame_check (ss_facts ss) sp_off stk keep [(errno_addr B, errno_addr B + 4)] blks (map snd l1).
Lemma site_check_k_sound : forall ss pc ra sp_off keep blks k l1,
site_check_k ss pc ra sp_off keep blks k l1 = true ->
ss_pc ss = pc /\ sr_get (ss_regs ss) 1 = SLit ra /\ ss_resv ss = None /\
call_pre_check_k B stk ss sp_off = true /\ keep_check (B_nohw B) keep = true /\ errno_addr B + 4 <= alloc_ceiling /\
relayout_ok segs (ss_mem ss) l1 = true /\ ss_atoms_lt k ss = true /\ mem_atoms_lt k (map snd l1) = true /\
ss_atoms_lt (k + 16) (mkSS ra (sr_sets (ss_regs ss) (junk_upd k caller_saved)) (map snd l1) None (ss_facts ss)) = true /\
call_frame_check (ss_facts ss) sp_off stk keep [(errno_addr B, errno_addr B + 4)] blks (map snd l1) = true.
Proof.
intros ss pc ra sp_off keep blks k l1 H. unfold site_check_k in H.
repeat match type of H with _ && _ = true => apply andb_prop in H as [H ?X] end.
apply Z.eqb_eq in H. apply sv_eqb_eq in X8.
destruct (ss_resv ss); [discriminate|]. apply Z.leb_le in X4.
pose proof YM05.alloc_ceiling_val.
repeat split; try assumption. lia.
Qed.
End d.
Section e.
Variable B : malloc_syms.
Variable MR : MR_t.
Hypothesis LAWS : MR_laws B MR.
Hypothesis AX : AllocExtra B MR.
Let segs := ms_segs B.
Variables (avpc maxa repl : Z).
Hypothesis AVR : av_realizes B MR avpc maxa repl.
Theorem av_site : forall E ss ms md L A n sp_off keep blks k l1 rs2 ra (K : option sptr * astate -> TSet),
st_ok segs E ss ms -> stack_anchored E (ss_facts ss)   ->
site_check_k B AV_STACK ss avpc ra sp_off keep blks k l1 = true ->
drv_add_statics B (map snd l1) (k + 16) = Some rs2 ->
MR L A (ms_mem ms) md -> WF A -> bounded A ->
(st_init_done A = false -> auxv_pre B (ly_sec L) (bv_unsigned (ew E 0) + sp_off) (ms_mem ms)) ->
getr (ms_regs ms) 10%bv = Z_to_bv 64 n -> 0 < n < MMAP_THRESHOLD ->
word_mem segs (ms_mem ms) maxa MAXV ->
(forall i, 0 <= i < 4 -> mbyte segs (ms_mem ms) (repl + i) = Some (Z_to_bv 8 0)) ->
(forall kb sz, In (kb, sz) blks -> exists p, In (p, sz) (user_blocks A) /\ ptr_addr L p = bv_unsigned (ew E kb)) ->
jinv K (malloc n A) -> gtree mgrant (malloc n A) ->
(forall res A' L' ms' md' g tr,
st_ok segs (post_env E k (ms_regs ms') g) (post_state ss ra k rs2) ms' ->
stack_anchored (post_env E k (ms_regs ms') g) (ss_facts ss)   ->
MR L' A' (ms_mem ms') md' -> WF A' -> bounded A' ->
(exists vm', md' = with_vmmaps vm' md) ->
cpath (malloc n A) tr (res, A') ->
(forall p sz, In (p, sz) (user_blocks A) -> In (p, sz) (user_blocks A') /\ ptr_addr L' p = ptr_addr L p) ->
(forall a, alloc_ceiling <= a -> a < 2 ^ 64 ->
~ (bv_unsigned (ew E 0) + sp_off - AV_STACK <= a < bv_unsigned (ew E 0) + sp_off) ->
mbyte segs (ms_mem ms') a = mbyte segs (ms_mem ms) a) ->
(forall p sz i, In (p, sz) (user_blocks A) -> 0 <= i < sz ->
mbyte segs (ms_mem ms') (ptr_addr L p + i) = mbyte segs (ms_mem ms) (ptr_addr L p + i)) ->
match res with
| None => getr (ms_regs ms') 10%bv = Z_to_bv 64 0 /\ user_blocks A' = user_blocks A
| Some q => getr (ms_regs ms') 10%bv = Z_to_bv 64 (ptr_addr L' q) /\ ptr_addr L' q <> 0 /\
exists b1 b2, user_blocks A' = b1 ++ (q, n) :: b2 /\ user_blocks A = b1 ++ b2
end ->
realizes segs (mkCfg ms' md') (K (res, A'))) ->
realizes segs (mkCfg ms md) (tset (malloc n A) K).
Proof.
assert (Hs0 : 0 <= AV_STACK) by (unfold AV_STACK, PM_STACK, CALLOC_STACK, ALLOC_STACK; lia).
intros E ss ms md L A n sp_off keep blks k l1 rs2 ra K HS HSA Hck Hrs2 HMR HW HB Haux Ha0 Hn Hmax Hrepl Hblks Hj Hg HK.
destruct (site_check_k_sound B AV_STACK _ _ _ _ _ _ _ _ Hck) as (Hpc & Hra & Hrv & Hcp & Hkc & Herr & Hrl & Hat & Hma & Hat2 & Hcf).
pose proof (st_ok_mkst segs E ss ms HS Hrv) as Hshape.
destruct (call_pre_intro_k B MR AV_STACK Hs0 E ss ms L A md sp_off HS HSA HMR HW HB Haux Hcp) as (Hpre & Hsp & Hsplo).
rewrite Hshape in HS |- *. rewrite Hpc in HS |- *. cbn [ms_regs ms_mem mkst] in *.
apply (mreal_tset segs _ _ _ K (AVR L A (ms_regs ms) (ms_mem ms) md n Hpre Ha0 Hn Hmax Hrepl));
  [apply malloc_safe; [exact HW | lia] | exact Hj | exact Hg |].
intros [res A'] c' tr Hpath (L' & regs' & mem' & md' & -> & Hpost & Hres). cbn [fst snd] in Hres.
assert (Hincl : forall p sz, In (p, sz) (user_blocks A) -> In (p, sz) (user_blocks A')).
{ intros p sz Hin. destruct res as [q|].
- destruct Hres as (_ & _ & (b1 & b2 & Ea & Eb) & _). rewrite Eb in Hin. rewrite Ea.
apply in_app_iff in Hin. apply in_app_iff. destruct Hin; [left; assumption | right; right; assumption].
- destruct Hres as [_ Eb]. rewrite Eb. exact Hin. }
pose proof Hpost as (HMR' & HW' & HB' & Hly & Hstab & Hregs & Hvm & _).
assert (HS1 := st_ok_after_call_k B MR LAWS AX AV_STACK k E ss (ms_regs ms) _ (ms_mem ms) md (fun _ => False) L A L' A' regs' mem' md'
sp_off ra keep blks l1 HS HSA Hat HMR Hpost Hkc Herr Hsp Hsplo
ltac:(intros a F; destruct F)
ltac:(intros kb sz Hin; destruct (Hblks kb sz Hin) as (p & Hp & Ha); exists p; auto)
Hrl Hma Hcf Hra).
unfold drv_add_statics in Hrs2.
destruct (abs_region_index (map snd l1) (ms_got_guard B) 0) as [i1|]; [|discriminate].
destruct (abs_region_index (map snd l1) (ms_libc B + 3) 0) as [i2|]; [|discriminate].
destruct (abs_region_index (map snd l1) (ms_guard B) 0) as [i3|]; [|discriminate].
destruct (st_ok_statics B MR AX _ _ (mkst regs' (getr (ms_regs ms) 1%bv) mem' (seg_rom segs)) L' A' md' (k + 16) i1 i2 i3 rs2
HS1 HMR' Hat2 Hrs2) as (g & Hg01 & HS2).
apply (HK res A' L' (mkst regs' (getr (ms_regs ms) 1%bv) mem' (seg_rom segs)) md' g tr).
- exact HS2.
- apply (stack_anchored_agree_ss k E _ ss (post_env_agree E k regs' g) Hat HSA).
- exact HMR'.
- exact HW'.
- exact HB'.
- exact Hvm.
- exact Hpath.
- intros p sz Hin. split; [apply Hincl; exact Hin | apply (Hstab p sz Hin (Hincl p sz Hin))].
- cbn [ms_mem mkst]. intros a Ha Ha64 Hns.
destruct (call_post_frame_k B MR LAWS AX AV_STACK L A (ms_regs ms) (ms_mem ms) md (fun _ => False) L' A' regs' mem' md' E sp_off keep blks
HMR Hpost Hkc Herr Hsp Hsplo ltac:(intros b F; destruct F)
ltac:(intros kb sz Hin; destruct (Hblks kb sz Hin) as (p & Hp & Hb); exists p; auto)) as (F1 & _).
exact (proj1 (F1 a Ha Ha64 Hns)).
- cbn [ms_mem mkst]. intros p sz i Hin Hi. destruct Hpost as (_ & _ & _ & _ & _ & _ & _ & _ & Hbk & _).
exact (Hbk p sz i Hin (Hincl p sz Hin) Hi).
- destruct res as [q|]; [| exact Hres].
destruct Hres as (H1 & H2 & H3 & _). exact (conj H1 (conj H2 H3)).
Qed.
End e.
End c.
Print Assumptions av_site.

End NativeWorldImage.

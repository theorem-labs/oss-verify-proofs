(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YL0d.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YL0d.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YL0d.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/YL0d.v: its site_check and malloc_site, renamed site_check_ks and pm_site and restated for posix_memalign, which stores the block's address in a slot of the caller's frame. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmGlue.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
Local Notation call_post_frame_ks := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.call_post_frame_ks native_image_ctx) (only parsing).
Local Notation slot_avoid_sound := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.slot_avoid_sound native_image_ctx) (only parsing).
Local Notation st_ok_after_call_ks := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.st_ok_after_call_ks native_image_ctx) (only parsing).
(* A call to posix_memalign(res, 16, n) inside a symbolic run, res = sp-relative slot (atom 0 + slot_off):
   av_site (AvSite.v) with pm16_realizes (PmGlue.v) and the slot glue of PmSiteA.v. On Some q the slot comes back
   as its own region holding a fresh atom k+17 whose value is q; on None the caller's relayout l0 (which may keep
   the slot's old chunks) is used unchanged. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK PmGlue AvSite PmSiteA.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope bv_scope.
Open Scope Z_scope.
Definition slot_region (slot_off : Z) (kq : nat) : YP09.region :=
YP09.mkRegion (Some 0%nat) slot_off (slot_off + 8) slot_off (slot_off + 8) [mkChunk slot_off (CVal 8 (SOff kq 0))].
Definition pm_env (E : env) (k : nat) (regs' : bvmap 5 word) (g q : Z) : env :=
ewset (post_env E k regs' g) (k + 17) (Z_to_bv 64 q).
Lemma add_chunk_at_ext : forall rs i c rs', add_chunk_at rs i c = Some rs' -> map extent_of rs' = map extent_of rs.
Proof.
induction rs as [|r rs IH]; intros i c rs' H; [destruct i; discriminate|].
destruct i as [|i]; cbn in H.
- destruct (r_base r) as [n|] eqn:Hb; [discriminate|].
  destruct (chunk_inside r c); [|discriminate]. injection H as <-. cbn. unfold extent_of at 1 3. cbn. rewrite Hb. reflexivity.
- destruct (add_chunk_at rs i c) as [rs''|] eqn:E; [|discriminate]. injection H as <-. cbn. rewrite (IH i c rs'' E). reflexivity.
Qed.
Lemma drv_add_statics_ext : forall B rs kg rs', drv_add_statics B rs kg = Some rs' -> map extent_of rs' = map extent_of rs.
Proof.
intros B rs kg rs' H. unfold drv_add_statics in H.
destruct (abs_region_index rs (ms_got_guard B) 0) as [i1|]; [|discriminate].
destruct (abs_region_index rs (ms_libc B + 3) 0) as [i2|]; [|discriminate].
destruct (abs_region_index rs (ms_guard B) 0) as [i3|]; [|discriminate].
unfold add_statics in H.
destruct (add_chunk_at rs i1 _) as [r1|] eqn:E1; [|discriminate].
destruct (add_chunk_at r1 i2 _) as [r2|] eqn:E2; [|discriminate].
rewrite (add_chunk_at_ext _ _ _ _ H), (add_chunk_at_ext _ _ _ _ E2), (add_chunk_at_ext _ _ _ _ E1). reflexivity.
Qed.
Lemma in_extent_of : forall rs rs' r', map extent_of rs' = map extent_of rs -> In r' rs' ->
exists r, In r rs /\ r_base r = r_base r' /\ r_lo r = r_lo r' /\ r_hi r = r_hi r'.
Proof.
intros rs rs' r' Hm Hin. assert (H : In (extent_of r') (map extent_of rs)) by (rewrite <- Hm; apply in_map; exact Hin).
apply in_map_iff in H as (r & He & Hr). exists r. unfold extent_of in He. injection He as -> -> ->. auto.
Qed.
Section c. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Section d.
Variable B : malloc_syms.
Let segs := ms_segs B.
Lemma chunk_ok_rebase : forall E m b o v, chunk_ok segs E m 0 (mkChunk (b + o) v) -> chunk_ok segs E m b (mkChunk o v).
Proof using native_image_ctx.
intros E m b o v H i Hi. destruct (H i Hi) as (x & H1 & H2). cbn [c_off c_val] in *. rewrite Z.add_0_l in H1, H2.
exists x. split; [exact H1 | exact H2].
Qed.
Definition site_check_ks (ss : sstate) (pc ra sp_off slot_off : Z) (keep : ivl) (blks : list (nat * Z))
(k : nat) (l0 l1 : list (nat * YP09.region)) : bool :=
site_check_k B PM_STACK ss pc ra sp_off keep blks k l0 &&
relayout_ok segs (ss_mem ss) l1 && mem_atoms_lt k (map snd l1) &&
ss_atoms_lt (k + 16) (mkSS ra (sr_sets (ss_regs ss) (junk_upd k caller_saved)) (map snd l1) None (ss_facts ss)) &&
call_frame_check (ss_facts ss) sp_off PM_STACK keep [(errno_addr B, errno_addr B + 4)] blks (map snd l1) &&
slot_avoid_check (ss_facts ss) blks slot_off (map snd l1) &&
sv_eqb (sr_get (ss_regs ss) 10) (SOff 0 slot_off) && sv_eqb (sr_get (ss_regs ss) 11) (SLit 16) &&
(sp_off <=? slot_off) &&
match fact_of (f_atoms (ss_facts ss)) 0 with Some f => af_hi f + slot_off + 8 <=? 2 ^ 64 | None => false end &&
existsb (fun r => obase_eqb (r_base r) (Some 0%nat) && (r_wlo r <=? slot_off) && (slot_off + 8 <=? r_whi r)) (ss_mem ss) &&
(0 <=? errno_addr B) && (0 <? k)%nat.
Lemma site_check_ks_sound : forall ss pc ra sp_off slot_off keep blks k l0 l1,
site_check_ks ss pc ra sp_off slot_off keep blks k l0 l1 = true ->
site_check_k B PM_STACK ss pc ra sp_off keep blks k l0 = true /\
relayout_ok segs (ss_mem ss) l1 = true /\ mem_atoms_lt k (map snd l1) = true /\
ss_atoms_lt (k + 16) (mkSS ra (sr_sets (ss_regs ss) (junk_upd k caller_saved)) (map snd l1) None (ss_facts ss)) = true /\
call_frame_check (ss_facts ss) sp_off PM_STACK keep [(errno_addr B, errno_addr B + 4)] blks (map snd l1) = true /\
slot_avoid_check (ss_facts ss) blks slot_off (map snd l1) = true /\
sr_get (ss_regs ss) 10 = SOff 0 slot_off /\ sr_get (ss_regs ss) 11 = SLit 16 /\ sp_off <= slot_off /\
(exists f, fact_of (f_atoms (ss_facts ss)) 0 = Some f /\ af_hi f + slot_off + 8 <= 2 ^ 64) /\
(exists r, In r (ss_mem ss) /\ r_base r = Some 0%nat /\ r_wlo r <= slot_off /\ slot_off + 8 <= r_whi r) /\
0 <= errno_addr B /\ (0 < k)%nat.
Proof using native_image_ctx.
intros ss pc ra sp_off slot_off keep blks k l0 l1 H. unfold site_check_ks in H.
apply andb_prop in H as [H Hk]. apply andb_prop in H as [H He]. apply andb_prop in H as [H Hw].
apply andb_prop in H as [H Hf]. apply andb_prop in H as [H Hso]. apply andb_prop in H as [H H11].
apply andb_prop in H as [H H10]. apply andb_prop in H as [H Hsa]. apply andb_prop in H as [H Hcf].
apply andb_prop in H as [H Hat]. apply andb_prop in H as [H Hma]. apply andb_prop in H as [H0 Hrl].
apply Nat.ltb_lt in Hk. apply Z.leb_le in He. apply Z.leb_le in Hso. apply sv_eqb_eq in H10. apply sv_eqb_eq in H11.
repeat (split; [assumption|]).
split; [destruct (fact_of (f_atoms (ss_facts ss)) 0) as [f|]; [exists f; split; [reflexivity | apply Z.leb_le; exact Hf] | discriminate]|].
split; [|split; assumption].
apply existsb_In in Hw as (r & Hr & Hc). apply andb_prop in Hc as [Hc Hw2]. apply andb_prop in Hc as [Hb Hw1].
apply obase_eqb_eq in Hb. apply Z.leb_le in Hw1. apply Z.leb_le in Hw2. exists r. auto.
Qed.
End d.
Section e.
Variable B : malloc_syms.
Variable MR : MR_t.
Hypothesis LAWS : MR_laws B MR.
Hypothesis AX : AllocExtra B MR.
Let segs := ms_segs B.
Variables (pmpc repl : Z).
Hypothesis PMR : pm16_realizes B MR pmpc repl.
Theorem pm_site : forall E ss ms md L A n sp_off slot_off keep blks k l0 l1 rs0 rs2 ra (K : option sptr * astate -> TSet),
st_ok segs E ss ms -> stack_anchored E (ss_facts ss) ->
site_check_ks B ss pmpc ra sp_off slot_off keep blks k l0 l1 = true ->
drv_add_statics B (map snd l0) (k + 16) = Some rs0 ->
drv_add_statics B (map snd l1) (k + 16) = Some rs2 ->
ss_atoms_lt (k + 17) (post_state ss ra k rs2) = true ->
MR L A (ms_mem ms) md -> WF A -> bounded A ->
(st_init_done A = false -> auxv_pre B (ly_sec L) (bv_unsigned (ew E 0) + sp_off) (ms_mem ms)) ->
getr (ms_regs ms) 12%bv = Z_to_bv 64 n -> 0 < n < MMAP_THRESHOLD ->
(forall i, 0 <= i < 4 -> mbyte segs (ms_mem ms) (repl + i) = Some (Z_to_bv 8 0)) ->
(forall kb sz, In (kb, sz) blks -> exists p, In (p, sz) (user_blocks A) /\ ptr_addr L p = bv_unsigned (ew E kb)) ->
jinv K (malloc n A) -> gtree mgrant (malloc n A) ->
(* a block: stored in the slot, a0 = 0 *)
(forall q A' L' ms' md' g tr,
st_ok segs (pm_env E k (ms_regs ms') g (ptr_addr L' q)) (post_state ss ra k (slot_region slot_off (k + 17) :: rs2)) ms' ->
stack_anchored (pm_env E k (ms_regs ms') g (ptr_addr L' q)) (ss_facts ss) ->
MR L' A' (ms_mem ms') md' -> WF A' -> bounded A' ->
(exists vm', md' = with_vmmaps vm' md) ->
cpath (malloc n A) tr (Some q, A') ->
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
realizes segs (mkCfg ms' md') (K (Some q, A'))) ->
(* no block: the slot untouched, the caller's relayout l0 kept *)
(forall A' L' ms' md' g tr,
st_ok segs (post_env E k (ms_regs ms') g) (post_state ss ra k rs0) ms' ->
stack_anchored (post_env E k (ms_regs ms') g) (ss_facts ss) ->
MR L' A' (ms_mem ms') md' -> WF A' -> bounded A' ->
(exists vm', md' = with_vmmaps vm' md) ->
cpath (malloc n A) tr (None, A') ->
(forall p sz, In (p, sz) (user_blocks A) -> In (p, sz) (user_blocks A') /\ ptr_addr L' p = ptr_addr L p) ->
(forall a, alloc_ceiling <= a -> a < 2 ^ 64 ->
~ (bv_unsigned (ew E 0) + sp_off - PM_STACK <= a < bv_unsigned (ew E 0) + sp_off) ->
mbyte segs (ms_mem ms') a = mbyte segs (ms_mem ms) a) ->
(forall p sz i, In (p, sz) (user_blocks A) -> 0 <= i < sz ->
mbyte segs (ms_mem ms') (ptr_addr L p + i) = mbyte segs (ms_mem ms) (ptr_addr L p + i)) ->
user_blocks A' = user_blocks A ->
realizes segs (mkCfg ms' md') (K (None, A'))) ->
realizes segs (mkCfg ms md) (tset (malloc n A) K).
Proof.
assert (Hs0 : 0 <= PM_STACK) by (unfold PM_STACK, CALLOC_STACK, ALLOC_STACK; lia).
intros E ss ms md L A n sp_off slot_off keep blks k l0 l1 rs0 rs2 ra K HS HSA Hck Hrs0 Hrs2 Hat17 HMR HW HB Haux Ha2 Hn Hrepl
  Hblks Hj Hg HKs HKn.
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
apply (mreal_tset segs _ _ _ K (PMR L A (ms_regs ms) (ms_mem ms) md n res Hpre G10 G11 Ha2 Hn Hsres Hres8 Hwr Hrepl));
  [apply malloc_safe; [exact HW | lia] | exact Hj | exact Hg |].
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
- (* no block *)
assert (HS1 := st_ok_after_call_k B MR LAWS AX PM_STACK k E ss (ms_regs ms) _ (ms_mem ms) md (pm_E res (None, A')) L A L' A'
  regs' mem' md' sp_off ra keep blks l0 HS HSA Hat HMR Hpost Hkc Herr Hsp Hsplo
  ltac:(intros a F; cbn [pm_E fst] in F; destruct F) Hblks' Hrl0 Hma0 Hcf0 Hra).
unfold drv_add_statics in Hrs0.
destruct (abs_region_index (map snd l0) (ms_got_guard B) 0) as [i1|]; [|discriminate].
destruct (abs_region_index (map snd l0) (ms_libc B + 3) 0) as [i2|]; [|discriminate].
destruct (abs_region_index (map snd l0) (ms_guard B) 0) as [i3|]; [|discriminate].
destruct (st_ok_statics B MR AX _ _ (mkst regs' (getr (ms_regs ms) 1%bv) mem' (seg_rom segs)) L' A' md' (k + 16) i1 i2 i3 rs0
HS1 HMR' Hat20 Hrs0) as (g & Hg01 & HS2).
apply (HKn A' L' (mkst regs' (getr (ms_regs ms) 1%bv) mem' (seg_rom segs)) md' g tr).
+ exact HS2.
+ apply (stack_anchored_agree_ss k E _ ss (post_env_agree E k regs' g) Hat HSA).
+ exact HMR'.
+ exact HW'.
+ exact HB'.
+ exact Hvm.
+ exact Hpath.
+ intros p sz Hin. split; [apply Hincl; exact Hin | apply (Hstab p sz Hin (Hincl p sz Hin))].
+ cbn [ms_mem mkst]. intros a Ha Ha64 Hns.
  destruct (call_post_frame_k B MR LAWS AX PM_STACK L A (ms_regs ms) (ms_mem ms) md (pm_E res (None, A')) L' A' regs' mem' md' E sp_off keep blks
    HMR Hpost Hkc Herr Hsp Hsplo ltac:(intros b F; cbn [pm_E fst] in F; destruct F) Hblks') as (F1 & _).
  exact (proj1 (F1 a Ha Ha64 Hns)).
+ cbn [ms_mem mkst]. intros p sz i Hin Hi. destruct Hpost as (_ & _ & _ & _ & _ & _ & _ & _ & Hbk & _).
  exact (Hbk p sz i Hin (Hincl p sz Hin) Hi).
+ exact Hres.
Qed.
End e.
End c.
Print Assumptions pm_site.

End NativeWorldImage.

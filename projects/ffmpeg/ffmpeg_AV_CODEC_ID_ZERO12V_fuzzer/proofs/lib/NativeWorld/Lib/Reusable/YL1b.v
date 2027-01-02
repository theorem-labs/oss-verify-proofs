From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1a.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Trevor Hansen, 2026-11: adapted from Reusable/YL01.v (call_post_frame, st_ok_after_call) and Reusable/YL0d.v (site_check, site_check_sound, malloc_site, free_post, free_site, free_site_tset): variants of the allocator call site whose kept image ranges may include the harness's written globals [ms_hw], checked by keep_check of B_nohw B (Reusable/YL1a.v); sound because an allocator call preserves image bytes outside its statics, its context and errno. The shared lemmas are unchanged. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK14 YK1b YK1a YK0s YK15 YM06 YM02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP0m YP0e YP09 YP0l YP06 YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP04 YP01 YN3v.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0i YO0f YO0x.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03 YL07 YL01 YL0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM05.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope bv_scope.
Open Scope Z_scope.
Section c. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
(* keep_check of B_nohw B gives keep_check_sound's facts for B: none of them mentions [ms_hw] *)
Lemma keep_check_nohw_sound : forall B keep a,
keep_check (B_nohw B) keep = true -> in_ivl keep a = true ->
in_img B a /\ 0 <= a < alloc_ceiling /\ ~ static_owned B a /\
~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE) /\ ~ (errno_addr B <= a < errno_addr B + 4).
Proof. intros B keep a H Ha. exact (keep_check_sound (B_nohw B) keep a H Ha). Qed.
Section u.
Variable B : malloc_syms.
Variable MR : MR_t.
Hypothesis LAWS : MR_laws B MR.
Hypothesis AX : AllocExtra B MR.
Let segs := ms_segs B.
Lemma call_post_frame_nh :
forall L A regs mem md Efree L' A' regs' mem' md' (E : env) sp_off keep (blks : list (nat * Z)),
MR L A mem md ->
call_post B MR L A regs mem md Efree L' A' regs' mem' md' ->
keep_check (B_nohw B) keep = true ->
errno_addr B + 4 <= alloc_ceiling ->
bv_unsigned (getr regs 2) = bv_unsigned (ew E 0) + sp_off ->
alloc_ceiling + ALLOC_STACK <= bv_unsigned (getr regs 2) ->
(forall a, Efree a -> 0 <= a < alloc_ceiling /\ ~ in_img B a) ->
(forall n sz, In (n, sz) blks -> exists p, In (p, sz) (user_blocks A) /\ In (p, sz) (user_blocks A') /\
ptr_addr L p = bv_unsigned (ew E n)) ->
(forall a, alloc_ceiling <= a -> a < 2 ^ 64 -> ~ (bv_unsigned (ew E 0) + sp_off - ALLOC_STACK <= a < bv_unsigned (ew E 0) + sp_off) ->
mbyte segs mem' a = mbyte segs mem a /\ (writable_at segs mem a -> writable_at segs mem' a)) /\
(forall a, bv_unsigned (ew E 0) + sp_off - ALLOC_STACK <= a < bv_unsigned (ew E 0) + sp_off -> writable_at segs mem' a) /\
(forall a, in_ivl keep a = true ->
mbyte segs mem' a = mbyte segs mem a /\ (writable_at segs mem a -> writable_at segs mem' a)) /\
(forall a, in_ivl [(errno_addr B, errno_addr B + 4)] a = true -> writable_at segs mem' a) /\
(forall n sz i, In (n, sz) blks -> 0 <= i < sz ->
mbyte segs mem' (bv_unsigned (ew E n) + i) = mbyte segs mem (bv_unsigned (ew E n) + i) /\
writable_at segs mem' (bv_unsigned (ew E n) + i)).
Proof using native_image_ctx AX LAWS.
intros L A regs mem md Efree L' A' regs' mem' md' E sp_off keep blks HMR0 HP Hkc Herr Hsp Hsplo HE Hblks.
unfold ALLOC_STACK in *.
destruct HP as (HMR' & HW' & HB' & Hly & Hstab & Hregs & Hvm & Hfr & Hbk & Hscr).
pose proof (mr_owned_low B MR LAWS) as Holow.
split; [| split; [| split; [| split]]].
- intros a Ha Ha64 Hns.
destruct (Hfr a) as [H1 H2].
+ left. exact (conj Ha Ha64).
+ intros Ho. pose proof (Holow _ _ _ _ a HMR0 Ho). lia.
+ intros Ho. pose proof (Holow _ _ _ _ a HMR' Ho). lia.
+ unfold scratch, spZ, ALLOC_STACK. rewrite Hsp. intros [Hs|Hs]; lia.
+ intros He. destruct (HE a He). lia.
+ split; [exact H1 | intros W; apply H2; exact W].
- intros a Ha. apply Hscr. unfold scratch, spZ, ALLOC_STACK. rewrite Hsp. left. exact Ha.
- intros a Ha. destruct (keep_check_nohw_sound B keep a Hkc Ha) as (Himg & Hlow & Hst & Hctx & Herrno).
destruct (Hfr a) as [H1 H2].
+ right. exact Himg.
+ intros [Ho|Ho]; [| exact (Hst Ho)]. apply Hctx. exact (ax_img AX L A mem md a HMR0 Himg Ho).
+ intros [Ho|Ho]; [| exact (Hst Ho)]. apply Hctx. exact (ax_img AX L' A' mem' md' a HMR' Himg Ho).
+ unfold scratch, spZ, ALLOC_STACK. rewrite Hsp. intros [Hs|Hs]; [lia | exact (Herrno Hs)].
+ intros He. exact (proj2 (HE a He) Himg).
+ split; [exact H1 | intros W; apply H2; exact W].
- intros a Ha. destruct (in_ivl_In _ a Ha) as (q & Hq & Haq). destruct Hq as [<-|[]]. cbn [fst snd] in Haq.
apply Hscr. unfold scratch. right. exact Haq.
- intros n sz i Hin Hi. destruct (Hblks n sz Hin) as (p & HinA & HinA' & Hp). rewrite <- Hp. split.
+ apply (Hbk p sz i HinA HinA' Hi).
+ apply present_writable. rewrite <- (Hstab p sz HinA HinA').
exact (proj1 (mr_blocks B MR LAWS L' A' mem' md' p sz i HMR' HinA' Hi)).
Qed.
Theorem st_ok_after_call_nh :
forall k E ss regs pc mem md Efree L A L' A' regs' mem' md' (sp_off ra : Z) keep
(blks : list (nat * Z)) (l1 : list (nat * YP09.region)),
st_ok segs E ss (mkst regs pc mem (seg_rom segs)) -> stack_anchored E (ss_facts ss)   ->
ss_atoms_lt k ss = true ->
MR L A mem md ->
call_post B MR L A regs mem md Efree L' A' regs' mem' md' ->
keep_check (B_nohw B) keep = true -> errno_addr B + 4 <= alloc_ceiling ->
bv_unsigned (getr regs 2) = bv_unsigned (ew E 0) + sp_off ->
alloc_ceiling + ALLOC_STACK <= bv_unsigned (getr regs 2) ->
(forall a, Efree a -> 0 <= a < alloc_ceiling /\ ~ in_img B a) ->
(forall n sz, In (n, sz) blks -> exists p, In (p, sz) (user_blocks A) /\ In (p, sz) (user_blocks A') /\
ptr_addr L p = bv_unsigned (ew E n)) ->
relayout_ok segs (ss_mem ss) l1 = true ->
mem_atoms_lt k (map snd l1) = true ->
call_frame_check (ss_facts ss) sp_off ALLOC_STACK keep [(errno_addr B, errno_addr B + 4)] blks (map snd l1) = true ->
sr_get (ss_regs ss) 1 = SLit ra ->
st_ok segs (havoc E k (map (getr regs') caller_saved))
(mkSS ra (sr_sets (ss_regs ss) (junk_upd k caller_saved)) (map snd l1) None (ss_facts ss))
(mkst regs' (getr regs 1) mem' (seg_rom segs)).
Proof.
intros k E ss regs pc mem md Efree L A L' A' regs' mem' md' sp_off ra keep blks l1
HS HSA Hat HMR0 HP Hkc Herr Hsp Hsplo HE Hblks Hrl Hma Hcf Hra.
assert (Hra' : getr regs 1 = Z_to_bv 64 ra).
{ destruct HS as (_ & _ & _ & _ & _ & _ & Hregs & _). rewrite (Hregs 1%bv). cbn [ms_regs mkst]. rewrite Hra. reflexivity. }
rewrite Hra'.
change (junk_upd k caller_saved) with ([] ++ junk_upd k caller_saved).
eapply (st_ok_splice_havoc segs k E ss regs regs' pc ra mem mem' (map snd l1) [] caller_saved HS Hat).
- vm_compute. reflexivity.
- vm_compute. reflexivity.
- reflexivity.
- exact Hma.
- cbn [map fst app]. apply regs_preserved_frame. destruct HP as (_ & _ & _ & _ & _ & Hregs & _). exact Hregs.
- constructor.
- destruct HS as (_ & _ & _ & _ & _ & _ & _ & HM & HG). cbn [ms_mem mkst] in HM.
destruct (call_post_frame_nh L A regs mem md Efree L' A' regs' mem' md' E sp_off keep blks
HMR0 HP Hkc Herr Hsp Hsplo HE Hblks) as (F1 & F2 & F3 & F5 & F4).
apply (mem_ok_call_frame segs (ss_facts ss) sp_off ALLOC_STACK keep [(errno_addr B, errno_addr B + 4)] blks E mem mem' F1 F2 F3 F5 F4 HG HSA).
+ eapply mem_ok_relayout; [exact HM | exact Hrl].
+ exact Hcf.
Qed.
End u.
Section d.
Variable B : malloc_syms.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Hypothesis AX : AllocExtra B MR.
Let segs := ms_segs B.
Let LAWS := aa_laws API.
Definition site_check_hw (ss : sstate) (pc ra : Z) (sp_off : Z) (keep : ivl) (blks : list (nat * Z))
(k : nat) (l1 : list (nat * YP09.region)) : bool :=
(ss_pc ss =? pc) && sv_eqb (sr_get (ss_regs ss) 1) (SLit ra) &&
match ss_resv ss with None => true | Some _ => false end &&
call_pre_check B ss sp_off &&
keep_check (B_nohw B) keep && (errno_addr B + 4 <=? CEIL_MIN) &&
relayout_ok segs (ss_mem ss) l1 &&
ss_atoms_lt k ss && mem_atoms_lt k (map snd l1) &&
ss_atoms_lt (k + 16) (mkSS ra (sr_sets (ss_regs ss) (junk_upd k caller_saved)) (map snd l1) None (ss_facts ss)) &&
call_frame_check (ss_facts ss) sp_off ALLOC_STACK keep [(errno_addr B, errno_addr B + 4)] blks (map snd l1).
Lemma site_check_hw_sound : forall ss pc ra sp_off keep blks k l1,
site_check_hw ss pc ra sp_off keep blks k l1 = true ->
ss_pc ss = pc /\ sr_get (ss_regs ss) 1 = SLit ra /\ ss_resv ss = None /\
call_pre_check B ss sp_off = true /\ keep_check (B_nohw B) keep = true /\ errno_addr B + 4 <= alloc_ceiling /\
relayout_ok segs (ss_mem ss) l1 = true /\ ss_atoms_lt k ss = true /\ mem_atoms_lt k (map snd l1) = true /\
ss_atoms_lt (k + 16) (mkSS ra (sr_sets (ss_regs ss) (junk_upd k caller_saved)) (map snd l1) None (ss_facts ss)) = true /\
call_frame_check (ss_facts ss) sp_off ALLOC_STACK keep [(errno_addr B, errno_addr B + 4)] blks (map snd l1) = true.
Proof.
intros ss pc ra sp_off keep blks k l1 H. unfold site_check_hw in H.
repeat match type of H with _ && _ = true => apply andb_prop in H as [H ?X] end.
apply Z.eqb_eq in H. apply sv_eqb_eq in X8.
destruct (ss_resv ss); [discriminate|]. apply Z.leb_le in X4.
pose proof YM05.alloc_ceiling_val.
repeat split; try assumption. lia.
Qed.
Theorem malloc_site_hw : forall E ss ms md L A n sp_off keep blks k l1 rs2 ra (K : option sptr * astate -> TSet),
st_ok segs E ss ms -> stack_anchored E (ss_facts ss)   ->
site_check_hw ss (ms_malloc B) ra sp_off keep blks k l1 = true ->
drv_add_statics B (map snd l1) (k + 16) = Some rs2 ->
MR L A (ms_mem ms) md -> WF A -> bounded A ->
(st_init_done A = false -> auxv_pre B (ly_sec L) (bv_unsigned (ew E 0) + sp_off) (ms_mem ms)) ->
getr (ms_regs ms) 10%bv = Z_to_bv 64 n -> 0 <= n < 2 ^ 62 ->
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
~ (bv_unsigned (ew E 0) + sp_off - ALLOC_STACK <= a < bv_unsigned (ew E 0) + sp_off) ->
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
Proof using native_image_ctx AX LAWS.
intros E ss ms md L A n sp_off keep blks k l1 rs2 ra K HS HSA Hck Hrs2 HMR HW HB Haux Ha0 Hn Hblks Hj Hg HK.
destruct (site_check_hw_sound _ _ _ _ _ _ _ _ Hck) as (Hpc & Hra & Hrv & Hcp & Hkc & Herr & Hrl & Hat & Hma & Hat2 & Hcf).
pose proof (st_ok_mkst segs E ss ms HS Hrv) as Hshape.
destruct (call_pre_intro B MR E ss ms L A md sp_off HS HSA HMR HW HB Haux Hcp) as (Hpre & Hsp & Hsplo).
rewrite Hshape in HS |- *. rewrite Hpc in HS |- *. cbn [ms_regs ms_mem mkst] in *.
apply (malloc_tset B MR (aa_malloc API) L A (ms_regs ms) (ms_mem ms) md n K Hpre Ha0 Hn Hj Hg).
intros [res A'] c' tr Hpath (L' & regs' & mem' & md' & -> & Hpost & Hres). cbn [fst snd] in Hres.
assert (Hincl : forall p sz, In (p, sz) (user_blocks A) -> In (p, sz) (user_blocks A')).
{ intros p sz Hin. destruct res as [q|].
- destruct Hres as (_ & _ & (b1 & b2 & Ea & Eb) & _). rewrite Eb in Hin. rewrite Ea.
apply in_app_iff in Hin. apply in_app_iff. destruct Hin; [left; assumption | right; right; assumption].
- destruct Hres as [_ Eb]. rewrite Eb. exact Hin. }
pose proof Hpost as (HMR' & HW' & HB' & Hly & Hstab & Hregs & Hvm & _).
assert (HS1 := st_ok_after_call_nh B MR LAWS AX k E ss (ms_regs ms) _ (ms_mem ms) md (fun _ => False) L A L' A' regs' mem' md'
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
destruct (call_post_frame_nh B MR LAWS AX L A (ms_regs ms) (ms_mem ms) md (fun _ => False) L' A' regs' mem' md' E sp_off keep blks
HMR Hpost Hkc Herr Hsp Hsplo ltac:(intros b F; destruct F)
ltac:(intros kb sz Hin; destruct (Hblks kb sz Hin) as (p & Hp & Hb); exists p; auto)) as (F1 & _).
exact (proj1 (F1 a Ha Ha64 Hns)).
- cbn [ms_mem mkst]. intros p sz i Hin Hi. destruct Hpost as (_ & _ & _ & _ & _ & _ & _ & _ & Hbk & _).
exact (Hbk p sz i Hin (Hincl p sz Hin) Hi).
- destruct res as [q|]; [| exact Hres].
destruct Hres as (H1 & H2 & H3 & _). exact (conj H1 (conj H2 H3)).
Qed.
Lemma free_post_hw : forall E ss ms md L A p n sp_off keep blks k l1 rs2 ra regs' mem' md' L' A',
st_ok segs E ss (mkst (ms_regs ms) (Z_to_bv 64 (ms_free B)) (ms_mem ms) (seg_rom segs)) ->
stack_anchored E (ss_facts ss)   ->
site_check_hw ss (ms_free B) ra sp_off keep blks k l1 = true ->
drv_add_statics B (map snd l1) (k + 16) = Some rs2 ->
MR L A (ms_mem ms) md -> In (p, n) (user_blocks A) ->
bv_unsigned (getr (ms_regs ms) 2) = bv_unsigned (ew E 0) + sp_off ->
alloc_ceiling + ALLOC_STACK <= bv_unsigned (getr (ms_regs ms) 2) ->
(forall kb sz, In (kb, sz) blks -> exists q, In (q, sz) (user_blocks A) /\ ptr_addr L q = bv_unsigned (ew E kb) /\ q <> p) ->
call_post B MR L A (ms_regs ms) (ms_mem ms) md (fun a => ptr_addr L p <= a < ptr_addr L p + n) L' A' regs' mem' md' ->
(exists b1 b2, user_blocks A = b1 ++ (p, n) :: b2 /\ user_blocks A' = b1 ++ b2) ->
exists g,
st_ok segs (post_env E k regs' g) (post_state ss ra k rs2) (mkst regs' (getr (ms_regs ms) 1%bv) mem' (seg_rom segs)) /\
stack_anchored (post_env E k regs' g) (ss_facts ss) /\
MR L' A' mem' md' /\ WF A' /\ bounded A' /\ (exists vm', md' = with_vmmaps vm' md) /\
(forall q sz, In (q, sz) (user_blocks A) -> q <> p -> In (q, sz) (user_blocks A') /\ ptr_addr L' q = ptr_addr L q) /\
(forall a, alloc_ceiling <= a -> a < 2 ^ 64 ->
~ (bv_unsigned (ew E 0) + sp_off - ALLOC_STACK <= a < bv_unsigned (ew E 0) + sp_off) ->
mbyte segs mem' a = mbyte segs (ms_mem ms) a) /\
(forall q sz i, In (q, sz) (user_blocks A) -> q <> p -> 0 <= i < sz ->
mbyte segs mem' (ptr_addr L q + i) = mbyte segs (ms_mem ms) (ptr_addr L q + i)).
Proof using native_image_ctx AX LAWS.
intros E ss ms md L A p n sp_off keep blks k l1 rs2 ra regs' mem' md' L' A' HS HSA Hck Hrs2 HMR Hin Hsp Hsplo Hblks Hpost (b1 & b2 & Ea & Eb).
destruct (site_check_hw_sound _ _ _ _ _ _ _ _ Hck) as (Hpc & Hra & Hrv & Hcp & Hkc & Herr & Hrl & Hat & Hma & Hat2 & Hcf).
assert (Hincl : forall q sz, In (q, sz) (user_blocks A) -> q <> p -> In (q, sz) (user_blocks A')).
{ intros q sz Hq Hqp. rewrite Eb. rewrite Ea in Hq. apply in_app_iff in Hq. apply in_app_iff.
destruct Hq as [H|[H|H]]; [left; exact H | exfalso; apply Hqp; congruence | right; exact H]. }
pose proof Hpost as (HMR' & HW' & HB' & Hly & Hstab & Hregs & Hvm & _ & Hbk & _).
pose proof (mr_blocks B MR LAWS L A (ms_mem ms) md p n) as HBp.
assert (HE : forall a, ptr_addr L p <= a < ptr_addr L p + n -> 0 <= a < alloc_ceiling /\ ~ in_img B a).
{ intros a Ha. destruct (HBp (a - ptr_addr L p) HMR Hin ltac:(lia)) as (_ & H1 & H2 & _). split; [lia|].
replace a with (ptr_addr L p + (a - ptr_addr L p)) by lia. apply (ax_blocks_img AX L A (ms_mem ms) md p n _ HMR Hin). lia. }
assert (HS1 := st_ok_after_call_nh B MR LAWS AX k E ss (ms_regs ms) _ (ms_mem ms) md _ L A L' A' regs' mem' md'
sp_off ra keep blks l1 HS HSA Hat HMR Hpost Hkc Herr Hsp Hsplo HE
ltac:(intros kb sz Hkb; destruct (Hblks kb sz Hkb) as (q & Hq & Ha & Hqp); exists q; split; [exact Hq|]; split; [apply Hincl; assumption | exact Ha])
Hrl Hma Hcf Hra).
unfold drv_add_statics in Hrs2.
destruct (abs_region_index (map snd l1) (ms_got_guard B) 0) as [i1|]; [|discriminate].
destruct (abs_region_index (map snd l1) (ms_libc B + 3) 0) as [i2|]; [|discriminate].
destruct (abs_region_index (map snd l1) (ms_guard B) 0) as [i3|]; [|discriminate].
destruct (st_ok_statics B MR AX _ _ (mkst regs' (getr (ms_regs ms) 1%bv) mem' (seg_rom segs)) L' A' md' (k + 16) i1 i2 i3 rs2
HS1 HMR' Hat2 Hrs2) as (g & Hg01 & HS2).
exists g. split; [exact HS2|].
split; [apply (stack_anchored_agree_ss k E _ ss (post_env_agree E k regs' g) Hat HSA)|].
split; [exact HMR'|]. split; [exact HW'|]. split; [exact HB'|]. split; [exact Hvm|].
split; [intros q sz Hq Hqp; split; [apply Hincl; assumption | apply (Hstab q sz Hq (Hincl q sz Hq Hqp))]|].
split.
- intros a Ha Ha64 Hns.
destruct (call_post_frame_nh B MR LAWS AX L A (ms_regs ms) (ms_mem ms) md _ L' A' regs' mem' md' E sp_off keep blks
HMR Hpost Hkc Herr Hsp Hsplo HE
ltac:(intros kb sz Hkb; destruct (Hblks kb sz Hkb) as (q & Hq & Ha' & Hqp); exists q; split; [exact Hq|]; split; [apply Hincl; assumption | exact Ha'])) as (F1 & _).
exact (proj1 (F1 a Ha Ha64 Hns)).
- intros q sz i Hq Hqp Hi. exact (Hbk q sz i Hq (Hincl q sz Hq Hqp) Hi).
Qed.
Theorem free_site_hw : forall E ss ms md L A p n sp_off keep blks k l1 rs2 ra T,
st_ok segs E ss ms -> stack_anchored E (ss_facts ss)   ->
site_check_hw ss (ms_free B) ra sp_off keep blks k l1 = true ->
drv_add_statics B (map snd l1) (k + 16) = Some rs2 ->
MR L A (ms_mem ms) md -> WF A -> bounded A -> st_init_done A = true ->
In (p, n) (user_blocks A) ->
getr (ms_regs ms) 10%bv = Z_to_bv 64 (ptr_addr L p) ->
(forall kb sz, In (kb, sz) blks -> exists q, In (q, sz) (user_blocks A) /\ ptr_addr L q = bv_unsigned (ew E kb) /\ q <> p) ->
(forall A' L' ms' md' g tr,
st_ok segs (post_env E k (ms_regs ms') g) (post_state ss ra k rs2) ms' ->
stack_anchored (post_env E k (ms_regs ms') g) (ss_facts ss)   ->
MR L' A' (ms_mem ms') md' -> WF A' -> bounded A' ->
(exists vm', md' = with_vmmaps vm' md) ->
cpath (free (Some p) A) tr (tt, A') ->
(exists b1 b2, user_blocks A = b1 ++ (p, n) :: b2 /\ user_blocks A' = b1 ++ b2) ->
(forall q sz, In (q, sz) (user_blocks A) -> q <> p -> In (q, sz) (user_blocks A') /\ ptr_addr L' q = ptr_addr L q) ->
(forall a, alloc_ceiling <= a -> a < 2 ^ 64 ->
~ (bv_unsigned (ew E 0) + sp_off - ALLOC_STACK <= a < bv_unsigned (ew E 0) + sp_off) ->
mbyte segs (ms_mem ms') a = mbyte segs (ms_mem ms) a) ->
(forall q sz i, In (q, sz) (user_blocks A) -> q <> p -> 0 <= i < sz ->
mbyte segs (ms_mem ms') (ptr_addr L q + i) = mbyte segs (ms_mem ms) (ptr_addr L q + i)) ->
realizes segs (mkCfg ms' md') T) ->
realizes segs (mkCfg ms md) T.
Proof using native_image_ctx AX LAWS.
intros E ss ms md L A p n sp_off keep blks k l1 rs2 ra T HS HSA Hck Hrs2 HMR HW HB Hid Hin Ha0 Hblks HK.
destruct (site_check_hw_sound _ _ _ _ _ _ _ _ Hck) as (Hpc & Hra & Hrv & Hcp & _).
pose proof (st_ok_mkst segs E ss ms HS Hrv) as Hshape.
destruct (call_pre_intro B MR E ss ms L A md sp_off HS HSA HMR HW HB ltac:(intros Hf; rewrite Hid in Hf; discriminate) Hcp) as (Hpre & Hsp & Hsplo).
rewrite Hshape in HS |- *. rewrite Hpc in HS |- *. cbn [ms_regs ms_mem mkst] in *.
apply (SR_realizes segs _ _ T (free_SR B MR (aa_free API) L A (ms_regs ms) (ms_mem ms) md p n Hpre Hin Ha0)).
intros c' ([[] A'] & tr & Hpath & (L' & regs' & mem' & md' & -> & Hpost & Hub)). cbn [fst snd] in Hub.
destruct (free_post_hw E ss ms md L A p n sp_off keep blks k l1 rs2 ra regs' mem' md' L' A' HS HSA Hck Hrs2 HMR Hin Hsp Hsplo Hblks Hpost Hub)
as (g & HS2 & HSA2 & HMR' & HW' & HB' & Hvm & Hkeep & Hhi & Hbk).
exact (HK A' L' (mkst regs' (getr (ms_regs ms) 1%bv) mem' (seg_rom segs)) md' g tr HS2 HSA2 HMR' HW' HB' Hvm Hpath Hub Hkeep Hhi Hbk).
Qed.
Theorem free_site_tset_hw : forall E ss ms md L A p n sp_off keep blks k l1 rs2 ra (K : unit * astate -> TSet),
st_ok segs E ss ms -> stack_anchored E (ss_facts ss)   ->
site_check_hw ss (ms_free B) ra sp_off keep blks k l1 = true ->
drv_add_statics B (map snd l1) (k + 16) = Some rs2 ->
MR L A (ms_mem ms) md -> WF A -> bounded A -> st_init_done A = true ->
In (p, n) (user_blocks A) ->
getr (ms_regs ms) 10%bv = Z_to_bv 64 (ptr_addr L p) ->
(forall kb sz, In (kb, sz) blks -> exists q, In (q, sz) (user_blocks A) /\ ptr_addr L q = bv_unsigned (ew E kb) /\ q <> p) ->
jinv K (free (Some p) A) -> gtree mgrant (free (Some p) A) ->
(forall A' L' ms' md' g tr,
st_ok segs (post_env E k (ms_regs ms') g) (post_state ss ra k rs2) ms' ->
stack_anchored (post_env E k (ms_regs ms') g) (ss_facts ss)   ->
MR L' A' (ms_mem ms') md' -> WF A' -> bounded A' ->
(exists vm', md' = with_vmmaps vm' md) ->
cpath (free (Some p) A) tr (tt, A') ->
(exists b1 b2, user_blocks A = b1 ++ (p, n) :: b2 /\ user_blocks A' = b1 ++ b2) ->
(forall q sz, In (q, sz) (user_blocks A) -> q <> p -> In (q, sz) (user_blocks A') /\ ptr_addr L' q = ptr_addr L q) ->
(forall a, alloc_ceiling <= a -> a < 2 ^ 64 ->
~ (bv_unsigned (ew E 0) + sp_off - ALLOC_STACK <= a < bv_unsigned (ew E 0) + sp_off) ->
mbyte segs (ms_mem ms') a = mbyte segs (ms_mem ms) a) ->
(forall q sz i, In (q, sz) (user_blocks A) -> q <> p -> 0 <= i < sz ->
mbyte segs (ms_mem ms') (ptr_addr L q + i) = mbyte segs (ms_mem ms) (ptr_addr L q + i)) ->
realizes segs (mkCfg ms' md') (K (tt, A'))) ->
realizes segs (mkCfg ms md) (tset (free (Some p) A) K).
Proof using native_image_ctx AX LAWS.
intros E ss ms md L A p n sp_off keep blks k l1 rs2 ra K HS HSA Hck Hrs2 HMR HW HB Hid Hin Ha0 Hblks Hj Hg HK.
destruct (site_check_hw_sound _ _ _ _ _ _ _ _ Hck) as (Hpc & Hra & Hrv & Hcp & _).
pose proof (st_ok_mkst segs E ss ms HS Hrv) as Hshape.
destruct (call_pre_intro B MR E ss ms L A md sp_off HS HSA HMR HW HB ltac:(intros Hf; rewrite Hid in Hf; discriminate) Hcp) as (Hpre & Hsp & Hsplo).
rewrite Hshape in HS |- *. rewrite Hpc in HS |- *. cbn [ms_regs ms_mem mkst] in *.
apply (free_tset B MR (aa_free API) L A (ms_regs ms) (ms_mem ms) md p n K Hpre Hin Ha0 Hj Hg).
intros [[] A'] c' tr Hpath (L' & regs' & mem' & md' & -> & Hpost & Hub). cbn [fst snd] in Hub.
destruct (free_post_hw E ss ms md L A p n sp_off keep blks k l1 rs2 ra regs' mem' md' L' A' HS HSA Hck Hrs2 HMR Hin Hsp Hsplo Hblks Hpost Hub)
as (g & HS2 & HSA2 & HMR' & HW' & HB' & Hvm & Hkeep & Hhi & Hbk).
exact (HK A' L' (mkst regs' (getr (ms_regs ms) 1%bv) mem' (seg_rom segs)) md' g tr HS2 HSA2 HMR' HW' HB' Hvm Hpath Hub Hkeep Hhi Hbk).
Qed.
End d.
End c.

End NativeWorldImage.

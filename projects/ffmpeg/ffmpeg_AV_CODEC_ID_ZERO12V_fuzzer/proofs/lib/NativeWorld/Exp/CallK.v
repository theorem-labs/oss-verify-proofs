(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YL01.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YL01.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed, and its addresses and numbers named by Reusable/YAddr.v, which holds this fuzz target's plain binary's values; musl's vmlock, which this binary's __vm_wait reads and zlib's binary does not link, added to the static memory the proofs track, and the proofs extended to it; the fuzz target's own globals that its harness writes or reads (ms_hw, ms_hr) added. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YL01.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/YL01.v: its call_pre_check, mod16_of_al2, call_pre_intro, call_post_frame and st_ok_after_call, renamed with _k, with the callee's stack allowance as a parameter. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
(* The call-site glue of YL01.v (call_pre_check, call_pre_intro, call_post_frame, st_ok_after_call) with the
   callee's stack allowance as a parameter instead of ALLOC_STACK. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK14 YK1b YK1a YK0s YK15 YM06 YM02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP0m YP0e YP09 YP0l YP06 YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP04 YP01 YN3v.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0i YO0f YO0x.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03 YL07.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a YL1b.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL01.
Section t. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Section u.
Variable B : malloc_syms.
Variable MR : MR_t.
Hypothesis LAWS : MR_laws B MR.
Hypothesis AX : AllocExtra B MR.
Let segs := ms_segs B.
Variable stk : Z.
Hypothesis Hstk0 : 0 <= stk.
Definition call_pre_check_k (ss : sstate) (sp_off : Z) : bool :=
sv_eqb (sr_get (ss_regs ss) 2) (SOff 0 sp_off) &&
sv_eqb (sr_get (ss_regs ss) 4) (SLit (ms_tp B)) &&
match sr_get (ss_regs ss) 1 with
| SLit ra => bv_eqb (v_jalr (Z_to_bv 64 ra) 0) (Z_to_bv 64 ra)
| _ => false
end &&
(sp_off mod 16 =? 0) &&
match fact_of (f_atoms (ss_facts ss)) 0 with
| Some f =>
(CEIL_MIN <=? af_lo f) && (CEIL_MIN + stk <=? af_lo f + sp_off) && (af_hi f + sp_off <? 2 ^ 63) && (4 <=? af_al2 f)
| None => false
end &&
existsb (fun r => obase_eqb (r_base r) (Some 0%nat) && (r_wlo r <=? sp_off - stk) && (sp_off <=? r_whi r)) (ss_mem ss) &&
existsb (fun r => obase_eqb (r_base r) None && (r_wlo r <=? errno_addr B) && (errno_addr B + 4 <=? r_whi r)) (ss_mem ss).
Lemma mod16_of_al2_k : forall x al2, 4 <= al2 -> x mod 2 ^ al2 = 0 -> x mod 16 = 0.
Proof.
intros x al2 Hal H.
assert (Hp : 0 < 2 ^ (al2 - 4)) by (apply Z.pow_pos_nonneg; lia).
replace (2 ^ al2) with (16 * 2 ^ (al2 - 4)) in H
by (change 16 with (2 ^ 4); rewrite <- Z.pow_add_r by lia; f_equal; lia).
apply Z.mod_divide in H; [|lia]. destruct H as [q Hq]. rewrite Hq.
replace (q * (16 * 2 ^ (al2 - 4))) with ((q * 2 ^ (al2 - 4)) * 16) by lia. apply Z.mod_mul. lia.
Qed.
Theorem call_pre_intro_k : forall E ss ms L A md sp_off,
st_ok segs E ss ms -> stack_anchored E (ss_facts ss)   ->
MR L A (ms_mem ms) md -> WF A -> bounded A ->
(st_init_done A = false -> auxv_pre B (ly_sec L) (bv_unsigned (ew E 0) + sp_off) (ms_mem ms)) ->
call_pre_check_k ss sp_off = true ->
call_pre_k B MR stk L A (ms_regs ms) (ms_mem ms) md /\
bv_unsigned (getr (ms_regs ms) 2) = bv_unsigned (ew E 0) + sp_off /\
alloc_ceiling + stk <= bv_unsigned (getr (ms_regs ms) 2).
Proof.
intros E ss ms L A md sp_off HS HSA HMR HW HB Haux Hck.
unfold call_pre_check_k in Hck.
apply andb_prop in Hck as [Hck Herr]. apply andb_prop in Hck as [Hck Hstk]. apply andb_prop in Hck as [Hck Hf].
apply andb_prop in Hck as [Hck Hmod]. apply andb_prop in Hck as [Hck Hra]. apply andb_prop in Hck as [Hsp Htp].
apply sv_eqb_eq in Hsp. apply sv_eqb_eq in Htp. apply Z.eqb_eq in Hmod.
destruct HS as (_ & _ & _ & _ & _ & _ & Hregs & HM & HG).
destruct (fact_of (f_atoms (ss_facts ss)) 0) as [f|] eqn:Hf0; [|discriminate].
pose proof (fact_of_sound E _ 0%nat f (proj1 HG) Hf0) as (Hlohi & Hal & Hal2).
apply andb_prop in Hf as [Hf Ha4]. apply andb_prop in Hf as [Hf Hhi]. apply andb_prop in Hf as [Hmin Hlo].
apply Z.leb_le in Hlo. apply Z.ltb_lt in Hhi. apply Z.leb_le in Ha4.
pose proof (stack_anchored_sound E (ss_facts ss) 0 (af_lo f - CEIL_MIN) HSA
ltac:(unfold anch_lo; rewrite (fact_lo_of _ _ _ Hf0), Hmin; reflexivity)) as Hanc.
apply Z.leb_le in Hmin.

pose proof (mod16_of_al2_k _ _ Ha4 Hal) as H16.
assert (Hac : 0 <= alloc_ceiling) by (pose proof YM05.alloc_ceiling_val; lia).
assert (Hsp2 : bv_unsigned (getr (ms_regs ms) 2) = bv_unsigned (ew E 0) + sp_off).
{ rewrite (Hregs 2%bv), Hsp. cbn [sv_denot]. rewrite Z_to_bv_unsigned.
unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64). apply Z.mod_small. lia. }
split; [| split; [exact Hsp2 | rewrite Hsp2; lia]].
unfold call_pre_k, spZ. rewrite Hsp2.
split; [exact HMR|]. split; [exact HW|]. split; [exact HB|]. split.
{ destruct (sr_get (ss_regs ss) 1) as [ra| | | | | | | | | |] eqn:H1; try discriminate.
apply bv_eqb_eq in Hra. unfold ret_ok. rewrite (Hregs 1%bv), H1. exact Hra. }
split.
{ rewrite Z.add_mod, H16, Hmod by lia. reflexivity. }
split; [lia|]. split; [lia|]. split.
{ apply existsb_In in Hstk as (r & Hr & Hc). apply andb_prop in Hc as [Hc Hw2]. apply andb_prop in Hc as [Hb Hw1].
apply obase_eqb_eq in Hb. apply Z.leb_le in Hw1. apply Z.leb_le in Hw2.
intros a Ha. destruct (mem_ok_region segs E _ _ r HM Hr) as (_ & _ & Hw & _). rewrite Hb in Hw. cbn [base_val] in Hw.
replace a with (bv_unsigned (ew E 0%nat) + (a - bv_unsigned (ew E 0%nat))) by lia. apply Hw. lia. }
split.
{ rewrite (Hregs 4%bv), Htp. reflexivity. }
split.
{ apply existsb_In in Herr as (r & Hr & Hc). apply andb_prop in Hc as [Hc Hw2]. apply andb_prop in Hc as [Hb Hw1].
apply obase_eqb_eq in Hb. apply Z.leb_le in Hw1. apply Z.leb_le in Hw2.
intros a Ha. destruct (mem_ok_region segs E _ _ r HM Hr) as (_ & _ & Hw & _). rewrite Hb in Hw. cbn [base_val] in Hw.
replace a with (0 + a) by lia. apply Hw. lia. }
exact Haux.
Qed.
Lemma call_post_frame_k :
forall L A regs mem md Efree L' A' regs' mem' md' (E : env) sp_off keep (blks : list (nat * Z)),
MR L A mem md ->
call_post_k B MR stk L A regs mem md Efree L' A' regs' mem' md' ->
keep_check (B_nohw B) keep = true ->
errno_addr B + 4 <= alloc_ceiling ->
bv_unsigned (getr regs 2) = bv_unsigned (ew E 0) + sp_off ->
alloc_ceiling + stk <= bv_unsigned (getr regs 2) ->
(forall a, Efree a -> 0 <= a < alloc_ceiling /\ ~ in_img B a) ->
(forall n sz, In (n, sz) blks -> exists p, In (p, sz) (user_blocks A) /\ In (p, sz) (user_blocks A') /\
ptr_addr L p = bv_unsigned (ew E n)) ->
(forall a, alloc_ceiling <= a -> a < 2 ^ 64 -> ~ (bv_unsigned (ew E 0) + sp_off - stk <= a < bv_unsigned (ew E 0) + sp_off) ->
mbyte segs mem' a = mbyte segs mem a /\ (writable_at segs mem a -> writable_at segs mem' a)) /\
(forall a, bv_unsigned (ew E 0) + sp_off - stk <= a < bv_unsigned (ew E 0) + sp_off -> writable_at segs mem' a) /\
(forall a, in_ivl keep a = true ->
mbyte segs mem' a = mbyte segs mem a /\ (writable_at segs mem a -> writable_at segs mem' a)) /\
(forall a, in_ivl [(errno_addr B, errno_addr B + 4)] a = true -> writable_at segs mem' a) /\
(forall n sz i, In (n, sz) blks -> 0 <= i < sz ->
mbyte segs mem' (bv_unsigned (ew E n) + i) = mbyte segs mem (bv_unsigned (ew E n) + i) /\
writable_at segs mem' (bv_unsigned (ew E n) + i)).
Proof.
intros L A regs mem md Efree L' A' regs' mem' md' E sp_off keep blks HMR0 HP Hkc Herr Hsp Hsplo HE Hblks.

destruct HP as (HMR' & HW' & HB' & Hly & Hstab & Hregs & Hvm & Hfr & Hbk & Hscr).
pose proof (mr_owned_low B MR LAWS) as Holow.
split; [| split; [| split; [| split]]].
- intros a Ha Ha64 Hns.
destruct (Hfr a) as [H1 H2].
+ left. exact (conj Ha Ha64).
+ intros Ho. pose proof (Holow _ _ _ _ a HMR0 Ho). lia.
+ intros Ho. pose proof (Holow _ _ _ _ a HMR' Ho). lia.
+ unfold scratch_k, spZ. rewrite Hsp. intros [Hs|Hs]; lia.
+ intros He. destruct (HE a He). lia.
+ split; [exact H1 | intros W; apply H2; exact W].
- intros a Ha. apply Hscr. unfold scratch_k, spZ. rewrite Hsp. left. exact Ha.
- intros a Ha. destruct (keep_check_nohw_sound B keep a Hkc Ha) as (Himg & Hlow & Hst & Hctx & Herrno).
destruct (Hfr a) as [H1 H2].
+ right. exact Himg.
+ intros [Ho|Ho]; [| exact (Hst Ho)]. apply Hctx. exact (ax_img AX L A mem md a HMR0 Himg Ho).
+ intros [Ho|Ho]; [| exact (Hst Ho)]. apply Hctx. exact (ax_img AX L' A' mem' md' a HMR' Himg Ho).
+ unfold scratch_k, spZ. rewrite Hsp. intros [Hs|Hs]; [lia | exact (Herrno Hs)].
+ intros He. exact (proj2 (HE a He) Himg).
+ split; [exact H1 | intros W; apply H2; exact W].
- intros a Ha. destruct (in_ivl_In _ a Ha) as (q & Hq & Haq). destruct Hq as [<-|[]]. cbn [fst snd] in Haq.
apply Hscr. unfold scratch_k. right. exact Haq.
- intros n sz i Hin Hi. destruct (Hblks n sz Hin) as (p & HinA & HinA' & Hp). rewrite <- Hp. split.
+ apply (Hbk p sz i HinA HinA' Hi).
+ apply present_writable. rewrite <- (Hstab p sz HinA HinA').
exact (proj1 (mr_blocks B MR LAWS L' A' mem' md' p sz i HMR' HinA' Hi)).
Qed.
Theorem st_ok_after_call_k :
forall k E ss regs pc mem md Efree L A L' A' regs' mem' md' (sp_off ra : Z) keep
(blks : list (nat * Z)) (l1 : list (nat * YP09.region)),
st_ok segs E ss (mkst regs pc mem (seg_rom segs)) -> stack_anchored E (ss_facts ss)   ->
ss_atoms_lt k ss = true ->
MR L A mem md ->
call_post_k B MR stk L A regs mem md Efree L' A' regs' mem' md' ->
keep_check (B_nohw B) keep = true -> errno_addr B + 4 <= alloc_ceiling ->
bv_unsigned (getr regs 2) = bv_unsigned (ew E 0) + sp_off ->
alloc_ceiling + stk <= bv_unsigned (getr regs 2) ->
(forall a, Efree a -> 0 <= a < alloc_ceiling /\ ~ in_img B a) ->
(forall n sz, In (n, sz) blks -> exists p, In (p, sz) (user_blocks A) /\ In (p, sz) (user_blocks A') /\
ptr_addr L p = bv_unsigned (ew E n)) ->
relayout_ok segs (ss_mem ss) l1 = true ->
mem_atoms_lt k (map snd l1) = true ->
call_frame_check (ss_facts ss) sp_off stk keep [(errno_addr B, errno_addr B + 4)] blks (map snd l1) = true ->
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
destruct (call_post_frame_k L A regs mem md Efree L' A' regs' mem' md' E sp_off keep blks
HMR0 HP Hkc Herr Hsp Hsplo HE Hblks) as (F1 & F2 & F3 & F5 & F4).
apply (mem_ok_call_frame segs (ss_facts ss) sp_off stk keep [(errno_addr B, errno_addr B + 4)] blks E mem mem' F1 F2 F3 F5 F4 HG HSA).
+ eapply mem_ok_relayout; [exact HM | exact Hrl].
+ exact Hcf.
Qed.
End u.
End t.

End NativeWorldImage.

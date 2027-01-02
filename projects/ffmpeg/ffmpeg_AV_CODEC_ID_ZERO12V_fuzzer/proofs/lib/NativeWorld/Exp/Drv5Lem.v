(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/cgif/cgif_rgb_fuzzer/proofs/lib/YQ07.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and the modules it requires renamed to this library's (the same definitions under other file names). *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/FStep.v: its sym_run_toF_sound, renamed run_stopsP_sound, for a run that stops at a predicate on the state. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmGlue.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
Local Notation Inv := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.Inv native_image_ctx) (only parsing).
Local Notation run_stopsP := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.run_stopsP native_image_ctx) (only parsing).
Local Notation wb_keep := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wb_keep native_image_ctx) (only parsing).
Local Notation wb_mem := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wb_mem native_image_ctx) (only parsing).
Local Notation wpost := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost native_image_ctx) (only parsing).
Local Notation wpost_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost_check native_image_ctx) (only parsing).
Local Notation wpre := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpre native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok native_image_ctx) (only parsing).
(* Lemmas for drive5_sound: the predicate run (run_stopsP_sound), the address and length bounds (addr_blk_sound,
   len_itv_sound), the call's start state (wpre_ok), and the invariant after a call that writes [d, d + pl) inside a
   ghost block q and changes nothing else (WB_post): the havocked env E', the kept stack/image regions, the other
   ghost blocks' regions, and q's new region with its kept (cut) chunks plus the caller's extra chunks. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YN3v YL0c YL0a.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import PmGlue PmPre AlPre PmSiteA PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvSound.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv5Defs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require EngBr.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

Section r. Context {fx : FPState}.
Theorem run_stopsP_sound : forall fuel stop E ss ss' st ms,
st_okF zsegs E ss ms -> run_stopsP fuel stop ss = (ss', st) ->
exists ms', msteps zsegs ms ms' /\
match st with
| RS_ecall => st_okF_ecall zsegs E ss' ms'
| _ => st_okF zsegs E ss' ms'
end /\ skeleton (ss_mem ss') = skeleton (ss_mem ss) /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
induction fuel as [|fuel IH]; intros stop E ss ss' st ms HS H; cbn [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.run_stopsP] in H.
- injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl].
- destruct (stop ss).
{ injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl]. }
destruct (sym_stepX zsegs ztbl ss) as [ss1|ss1|why] eqn:Hs.
+ destruct (sym_stepX_sound zsegs ztbl ztbl_ok E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & Hfr1).
pose proof (sym_stepX_skeleton zsegs ztbl ss ss1 Hs) as Hsk1.
destruct (IH stop E ss1 ss' st ms1 HS1 H) as (ms' & Hms & HS' & Hsk & Hfr).
exists ms'. split.
{ eapply mst_step; [| exact Hstep | exact Hms]. destruct HS as (_ & _ & Hp & _). exact Hp. }
split; [exact HS'|]. split; [congruence|].
eapply frame_of_trans; [symmetry; exact Hsk1 | exact Hfr1 | exact Hfr].
+ injection H as <- <-.
destruct (sym_stepX_ecall zsegs ztbl ztbl_ok E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & Hm & Hsk).
exists ms1. split.
{ eapply mst_step; [| exact Hstep | apply mst_refl]. destruct HS as (_ & _ & Hp & _). exact Hp. }
split; [exact HS1|]. split; [exact Hsk|]. rewrite Hm. apply frame_of_refl.
+ injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS| split; [reflexivity| apply frame_of_refl]].
Qed.
End r.

(* ---------- bounds ---------- *)
Lemma lin_pick_sound : forall E gb l n sz r, lin_pick gb l = Some (n, sz, r) ->
blk_size gb n = Some sz /\ lin_denot E l = bv_unsigned (ew E n) + lin_denot E r.
Proof.
intros E gb l. induction l as [|[m c] l IH]; intros n sz r H; cbn [lin_pick] in H; [discriminate|].
destruct (c =? 1) eqn:Hc; destruct (blk_size gb m) as [s|] eqn:Hb.
- injection H as <- <- <-. apply Z.eqb_eq in Hc. subst c. split; [exact Hb|]. cbn. lia.
- destruct (lin_pick gb l) as [[[m' s'] r']|] eqn:Hp; [|discriminate]. injection H as <- <- <-.
  destruct (IH _ _ _ eq_refl) as [H1 H2]. split; [exact H1|]. cbn. rewrite H2. lia.
- destruct (lin_pick gb l) as [[[m' s'] r']|] eqn:Hp; [|discriminate]. injection H as <- <- <-.
  destruct (IH _ _ _ eq_refl) as [H1 H2]. split; [exact H1|]. cbn. rewrite H2. lia.
- destruct (lin_pick gb l) as [[[m' s'] r']|] eqn:Hp; [|discriminate]. injection H as <- <- <-.
  destruct (IH _ _ _ eq_refl) as [H1 H2]. split; [exact H1|]. cbn. rewrite H2. lia.
Qed.

Lemma lin_itv_sound : forall E G l lo hi, atoms_ok E (f_atoms G) -> lin_itv G l = Some (lo, hi) ->
lo <= lin_denot E l <= hi.
Proof.
intros E G l. induction l as [|[n c] l IH]; intros lo hi Hat H; cbn [lin_itv] in H.
- injection H as <- <-. cbn. lia.
- destruct (fact_of (f_atoms G) n) as [f|] eqn:Hf; [|discriminate].
  destruct (lin_itv G l) as [[lo' hi']|] eqn:Hl; [|discriminate].
  pose proof (fact_of_sound E _ n f Hat Hf) as (Hb & _).
  specialize (IH lo' hi' Hat eq_refl). cbn [lin_denot].
  destruct (0 <=? c) eqn:Hc; injection H as <- <-.
  + apply Z.leb_le in Hc. split; nia.
  + apply Z.leb_gt in Hc. split; nia.
Qed.

Lemma addr_blk_sound : forall E G gb v n sz lo hi, facts_ok E G -> addr_blk G gb v = Some (n, sz, lo, hi) ->
blk_size gb n = Some sz /\ exists o, lo <= o <= hi /\ U E v = (bv_unsigned (ew E n) + o) mod M64.
Proof.
intros E G gb v n sz lo hi HG H. unfold addr_blk in H.
destruct (lin_nf v) as [[l c]|] eqn:Hnf; [|discriminate].
destruct (lin_pick gb l) as [[[m s] r]|] eqn:Hp; [|discriminate].
destruct (lin_itv G r) as [[a b]|] eqn:Hi; [|discriminate]. injection H as <- <- <- <-.
destruct (lin_pick_sound E gb l m s r Hp) as [Hb Hd].
pose proof (lin_itv_sound E G r a b (proj1 HG) Hi) as Hr.
split; [exact Hb|]. exists (lin_denot E r + c). split; [lia|].
rewrite (lin_nf_sound E v l c Hnf), Hd. f_equal. lia.
Qed.

Lemma len_itv_sound : forall E G v lo hi, facts_ok E G -> len_itv G v = Some (lo, hi) -> lo <= U E v <= hi.
Proof.
intros E G v lo hi HG H. unfold len_itv in H. pose proof (proj1 (EngBr.rngY_sound E G v HG)) as Hr.
rewrite H in Hr. exact Hr.
Qed.

(* ---------- the call's start state ---------- *)
Lemma submem_filter : forall f rs, submem (List.filter f rs) rs.
Proof.
intros f rs. induction rs as [|r rs IH]; cbn; [constructor|].
destruct (f r).
- apply submem_keep; [|exact IH]. unfold subregion. split; [reflexivity|]. split; [lia|]. split; [lia|].
  split; [right; lia | auto].
- apply submem_drop. exact IH.
Qed.
Lemma regions_wf_filter : forall f rs, regions_wf rs = true -> regions_wf (List.filter f rs) = true.
Proof.
intros f rs. induction rs as [|r rs IH]; cbn; intros H; [reflexivity|].
apply andb_prop in H as [H1 H2]. destruct (f r); cbn; [rewrite H1|]; apply IH; exact H2.
Qed.
Lemma mem_ok_filter : forall segs E m f rs, mem_ok segs E m rs -> mem_ok segs E m (List.filter f rs).
Proof.
intros segs E m f rs H. apply (mem_ok_sub segs E m rs); [apply submem_filter | apply regions_wf_filter, (proj1 H) | exact H].
Qed.
Lemma mem_atoms_lt_filter : forall k f rs, mem_atoms_lt k rs = true -> mem_atoms_lt k (List.filter f rs) = true.
Proof.
intros k f rs. induction rs as [|r rs IH]; cbn; intros H; [reflexivity|].
apply andb_prop in H as [H1 H2]. destruct (f r); cbn; [rewrite H1|]; apply IH; exact H2.
Qed.

Lemma wpre_ok : forall E ss ms, st_okF zsegs E ss ms -> @st_ok zsegs (fp_of ms) E (wpre ss) ms.
Proof.
intros E ss ms HS. pose proof (st_okF_to_legacy zsegs E ss ms HS) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpre, with_mem. unfold st_ok; cbn [ss_pc ss_regs ss_mem ss_resv ss_facts].
repeat (split; [assumption|]). split; [apply mem_ok_filter; exact H8 | exact H9].
Qed.

(* ---------- chunks after the write ---------- *)
Lemma chunk_ok_piece : forall segs E m b c d l,
chunk_ok segs E m b c -> (forall w v, c_val c <> CVal w v) -> 0 <= d -> 0 <= l -> d + l <= c_len c ->
chunk_ok segs E m b (piece c d l).
Proof.
intros segs E m b [o cv] d l H Hnv Hd Hl Hdl. unfold chunk_ok in *. cbn [c_off c_val piece] in *.
destruct cv as [w v|l0|l0|dd s l0].
- exfalso. exact (Hnv w v eq_refl).
- cbn [c_len cv_len c_val c_off] in *. intros i Hi. cbn [piece c_len cv_len c_val c_off] in Hi. destruct (H (d + i) ltac:(lia)) as (bt & Hc & Hm). exists bt.
  split; [exact Hc|]. replace (b + (o + d) + i) with (b + o + (d + i)) by lia. exact Hm.
- cbn [c_len cv_len c_val c_off] in *. intros i Hi. cbn [piece c_len cv_len c_val c_off] in Hi. destruct (H (d + i) ltac:(lia)) as (bt & Hc & Hm). exists bt.
  cbn [cbyte] in *. replace (b + (o + d) + i) with (b + o + (d + i)) by lia. split; [exact Hc | exact Hm].
- cbn [c_len cv_len c_val c_off] in *. intros i Hi. cbn [piece c_len cv_len c_val c_off] in Hi. destruct (H (d + i) ltac:(lia)) as (bt & Hc & Hm). exists bt.
  cbn [cbyte] in *. replace (s + d + i) with (s + (d + i)) by lia. replace (b + (o + d) + i) with (b + o + (d + i)) by lia.
  split; [exact Hc | exact Hm].
Qed.
Lemma chunk_ok_trim : forall segs E m b lo hi c0 c,
chunk_ok segs E m b c0 -> In c (trim_chunk lo hi c0) -> chunk_ok segs E m b c.
Proof.
intros segs E m b lo hi c0 c H Hin. unfold trim_chunk in Hin.
destruct (chunk_out lo hi c0) eqn:Ho.
{ destruct Hin as [<-|[]]. exact H. }
unfold chunk_out in Ho. apply orb_false_iff in Ho as [Ho1 Ho2]. apply Z.leb_gt in Ho1. apply Z.leb_gt in Ho2.
destruct (c_val c0) as [w v|l0|l0|dd s l0] eqn:Hcv; [destruct Hin|..];
apply in_app_or in Hin; destruct Hin as [Hin|Hin];
first [ destruct (c_off c0 <? lo) eqn:Hl; [|destruct Hin]; destruct Hin as [<-|[]]; apply Z.ltb_lt in Hl
      | destruct (hi <? c_off c0 + c_len c0) eqn:Hh; [|destruct Hin]; destruct Hin as [<-|[]]; apply Z.ltb_lt in Hh ];
apply chunk_ok_piece; try exact H; try lia; intros w' v'; rewrite Hcv; discriminate.
Qed.
Lemma chunk_ok_frame : forall segs E m m' b c,
chunk_ok segs E m b c ->
(forall i, 0 <= i < c_len c -> m' (Z_to_bv 64 (b + c_off c + i)) = m (Z_to_bv 64 (b + c_off c + i))) ->
chunk_ok segs E m' b c.
Proof.
intros segs E m m' b c H Hs i Hi. destruct (H i Hi) as (bt & H1 & H2). exists bt. split; [exact H1|].
unfold mbyte in *. rewrite (Hs i Hi). exact H2.
Qed.

(* two live blocks at different addresses do not overlap *)
Lemma blocks_disj : forall {rc : RunCeil} MR (LAWS : MR_laws B MR) L A m md p n p' n',
MR L A m md -> In (p, n) (user_blocks A) -> In (p', n') (user_blocks A) -> ptr_addr L p <> ptr_addr L p' ->
ptr_addr L p + n <= ptr_addr L p' \/ ptr_addr L p' + n' <= ptr_addr L p.
Proof.
intros rc MR LAWS L A m md p n p' n' HMR H1 H2 Hne.
pose proof (mr_blocks_disjoint _ _ LAWS L A m md HMR) as HD. unfold blocks in HD.
assert (Hd : ranges_disjoint (ptr_addr L p, n) (ptr_addr L p', n')).
{ clear -HD H1 H2 Hne. induction (user_blocks A) as [|b bl IH]; [destruct H1|].
  cbn [map pairwise] in HD. destruct HD as [Hhd Htl].
  destruct H1 as [->|H1']; destruct H2 as [H2'|H2'].
  - exfalso. apply Hne. injection H2' as -> ->. reflexivity.
  - apply Hhd. apply in_map_iff. exists (p', n'). auto.
  - subst b. unfold ranges_disjoint in *. specialize (Hhd (ptr_addr L p, n) ltac:(apply in_map_iff; exists (p, n); auto)).
    cbn [fst snd] in *. lia.
  - apply IH; assumption. }
unfold ranges_disjoint in Hd. cbn [fst snd] in Hd. lia.
Qed.

Lemma HeapInv_agree : forall E E' L A gb k k', HeapInv E L A gb k -> env_agree k E E' -> (k <= k')%nat ->
HeapInv E' L A gb k'.
Proof.
intros E E' L A gb k k' (H1 & H2 & H3) [HA _] Hk. split; [|split].
- intros a s Hin. destruct (H1 a s Hin) as (Ha & Hs & p & Hp & Hpa). split; [lia|]. split; [exact Hs|].
  exists p. split; [exact Hp|]. rewrite (HA a Ha). exact Hpa.
- exact H2.
- intros a1 s1 a2 s2 Hi1 Hi2 Hne. destruct (H1 a1 s1 Hi1) as (Ha1 & _). destruct (H1 a2 s2 Hi2) as (Ha2 & _).
  rewrite (HA a1 Ha1), (HA a2 Ha2). exact (H3 a1 s1 a2 s2 Hi1 Hi2 Hne).
Qed.

(* the state after a call that writes [d, d + pl) in block q *)
Definition cpost (ss : sstate) (ra : Z) (k : nat) (clob : list reg) : sstate :=
mkSS ra (sr_sets (ss_regs ss) (junk_upd k clob)) (ss_mem ss) None (ss_facts ss).

Section m. Context {fx : FPState} {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.

Theorem WB_post : forall E s1 ms1 md L A gb k k' ra clob nq qsz q lo hi zc E' ms' d pl,
Inv API E s1 ms1 md L A gb k ->
blk_size gb nq = Some qsz -> In (q, qsz) (user_blocks A) -> ptr_addr L q = bv_unsigned (ew E nq) ->
0 <= lo -> hi <= qsz -> ptr_addr L q + lo <= d -> d + pl <= ptr_addr L q + hi ->
wpost_check s1 k gb nq qsz (zc ++ keep_chunks s1 nq lo hi) = true ->
env_agree k E E' -> (k <= k')%nat ->
@st_ok zsegs (fp_of ms1) E' (cpost (wpre s1) ra k clob) ms' ->
MR L A (ms_mem ms') md ->
(forall a, 0 <= a < 2 ^ 64 -> ~ (d <= a < d + pl) -> ms_mem ms' (Z_to_bv 64 a) = ms_mem ms1 (Z_to_bv 64 a)) ->
Forall (chunk_ok zsegs E' (ms_mem ms') (ptr_addr L q)) zc ->
Inv API E' (wpost s1 ra k clob gb nq qsz (zc ++ keep_chunks s1 nq lo hi)) ms' md L A gb k'.
Proof.
intros E s1 ms1 md L A gb k k' ra clob nq qsz q lo hi zc E' ms' d pl
  (HS & HSA & HMR & HW & HB & HH) Hbq Hq Hqa Hlo Hhi Hd1 Hd2 Hwc HA Hk HS' HMR' Hout Hzc.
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
assert (HK : mem_ok zsegs E' (ms_mem ms') (wb_mem s1 gb nq)).
{ apply (mem_ok_agree zsegs k E E'); [exact HA | apply mem_atoms_lt_filter; exact Hma|].
  pose proof (mem_ok_filter zsegs E (ms_mem ms1) (wb_keep G gb nq) (ss_mem s1) HM1) as HMf.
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
    destruct (blk_size gb kb) as [sz'|] eqn:Hbk; [|discriminate].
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
  apply (mem_ok_add_wblock B MR LAWS AX E' (ms_mem ms') _ G L A md q qsz nq (drop_gb nq gb) _ HK F9 HSA' HMR' Hq Eq' Hqsz
    ltac:(discriminate) Hsep).
  + intros a s Hin. unfold drop_gb in Hin. apply filter_In in Hin as [Hin Hne]. cbn [fst] in Hne.
    apply negb_true_iff in Hne. apply Nat.eqb_neq in Hne.
    destruct (HH1 a s Hin) as (Ha & _ & p & Hp & Hpa). exists p. split; [exact Hp|].
    split; [rewrite (proj1 HA a Ha); exact Hpa|].
    intros ->. apply (HH3 a s nq qsz Hin (blk_size_In _ _ _ Hbq) Hne). rewrite <- Hpa, <- Hqa. reflexivity.
  + exact HC.
  + exact Hci.
- split; [exact HSA'|]. split; [exact HMR'|]. split; [exact HW|]. split; [exact HB|].
  exact (HeapInv_agree E E' L A gb k k' (conj HH1 (conj HH2 HH3)) HA Hk).
Qed.
End m.

Print Assumptions run_stopsP_sound.
Print Assumptions addr_blk_sound.
Print Assumptions WB_post.

End NativeWorldImage.

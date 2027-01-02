From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Lem.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset0.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset1.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmGlue.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
Local Notation Inv := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.Inv native_image_ctx) (only parsing).
Local Notation WB_post := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Lem.WB_post native_image_ctx) (only parsing).
Local Notation abs_src_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.abs_src_ok native_image_ctx) (only parsing).
Local Notation mc_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.mc_check native_image_ctx) (only parsing).
Local Notation memcpy_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.memcpy_check native_image_ctx) (only parsing).
Local Notation ms_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.ms_check native_image_ctx) (only parsing).
Local Notation src0_memcpy_from_abs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.src0_memcpy_from_abs native_image_ctx) (only parsing).
Local Notation src0_memcpy_site := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.src0_memcpy_site native_image_ctx) (only parsing).
Local Notation src0_memset_site := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset1.src0_memset_site native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation wpost := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost native_image_ctx) (only parsing).
Local Notation wpre := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpre native_image_ctx) (only parsing).
Local Notation wpre_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Lem.wpre_ok native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
(* The memset and memcpy cases of drive5: from the invariant at the stop and the computed check, the site lemma
   (Mset1.src0_memset_site, YL0o.src0_memcpy_site / src0_memcpy_from_abs, stated with legacy st_ok at
   fx := fp_of ms) runs the call, and WB_post gives the invariant at wpost under the havocked env. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YN3v YL0c YL0a.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import PmGlue PmPre AlPre PmSiteA PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvSound.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Mset0 Mset1 Drv5Defs Drv5Lem.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

Lemma nth_error_seq0 : forall n j, (j < n)%nat -> nth_error (seq 0 n) j = Some j.
Proof. intros n j H. rewrite nth_error_nth' with (d := 0%nat) by (rewrite length_seq; lia). rewrite seq_nth by lia. reflexivity. Qed.

Section m. Context {fx : FPState} {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.

(* a register's value as the unsigned number of its symbolic value *)
Lemma reg_U : forall E s ms (r : reg), st_okF zsegs E s ms -> getr (ms_regs ms) r = Z_to_bv 64 (U E (sr_get (ss_regs s) r)).
Proof. intros E s ms r HS. rewrite (st_okF_regs_ok zsegs E s ms HS r). unfold U. symmetry. apply lit_of_unsigned. Qed.

(* the ghost block of an addr_blk result *)
Lemma blk_of_addr : forall E s1 ms1 md L A gb k v nq qsz lo hi,
Inv API E s1 ms1 md L A gb k -> addr_blk (ss_facts s1) gb v = Some (nq, qsz, lo, hi) ->
exists q o, blk_size gb nq = Some qsz /\ In (q, qsz) (user_blocks A) /\ ptr_addr L q = bv_unsigned (ew E nq) /\
  0 < qsz /\ 4096 <= ptr_addr L q /\ ptr_addr L q + qsz <= alloc_ceiling /\ (nq < k)%nat /\
  lo <= o <= hi /\ U E v = (ptr_addr L q + o) mod M64.
Proof.
intros E s1 ms1 md L A gb k v nq qsz lo hi (HS & HSA & HMR & HW & HB & HH1 & HH2 & HH3) Hab.
pose proof HS as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
destruct (addr_blk_sound E _ gb v nq qsz lo hi HG Hab) as (Hb & o & Ho & HU).
destruct (HH1 nq qsz (blk_size_In _ _ _ Hb)) as (Hk & Hsz & q & Hq & Hqa).
destruct (mr_blocks B MR LAWS L A (ms_mem ms1) md q qsz 0 HMR Hq ltac:(lia)) as (_ & H1 & H2 & _).
exists q, o. rewrite <- Hqa in HU. repeat (split; [assumption|]). exact HU.
Qed.

Theorem MS_site : forall E s1 ms1 md L A gb k mi T,
Inv API E s1 ms1 md L A gb k -> ms_hints s1 gb = Some mi -> ms_check s1 mi k gb = true ->
(forall E' ms', Inv API E' (wpost s1 (mi_ra mi) k memset_clob gb (mi_nq mi) (mi_qsz mi) (ms_chunks s1 mi)) ms' md L A gb
   (k + KSTEP) -> realizes zsegs (mkCfg ms' md) T) ->
realizes zsegs (mkCfg ms1 md) T.
Proof.
intros E s1 ms1 md L A gb k mi T HI Hmi Hck HK.
unfold ms_hints in Hmi.
destruct (lit_of (sr_get (ss_regs s1) 1)) as [ra|] eqn:Hra; [|discriminate].
destruct (addr_blk (ss_facts s1) gb (sr_get (ss_regs s1) 10)) as [[[[nq qsz] olo] ohi]|] eqn:Hab; [|discriminate].
destruct (len_itv (ss_facts s1) (sr_get (ss_regs s1) 12)) as [[plo phi]|] eqn:Hli; [|discriminate].
injection Hmi as <-. cbn [mi_ra mi_nq mi_qsz mi_olo mi_ohi mi_plo mi_phi] in *.
pose proof HI as (HS & HSA & HMR & HW & HB & HH).
pose proof HS as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
destruct (blk_of_addr E s1 ms1 md L A gb k _ nq qsz olo ohi HI Hab)
  as (q & o & Hbq & Hq & Hqa & Hqsz & Hq4 & Hqc & Hnk & Ho & HU10).
pose proof YM05.alloc_ceiling_val as ACV.
pose proof (len_itv_sound E _ _ plo phi HG Hli) as Hpl.
pose proof Hck as Hck'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.ms_check in Hck'. apply andb_prop in Hck' as [Hck' Hwc].
apply andb_prop in Hck' as [Hck' Hoh]. apply andb_prop in Hck' as [Hm0 Hol].
cbn [mi_ra mi_nq mi_qsz mi_olo mi_ohi mi_plo mi_phi] in Hol, Hoh, Hwc, Hm0. apply Z.leb_le in Hol. apply Z.leb_le in Hoh.
set (pl := U E (sr_get (ss_regs s1) 12)) in *.
pose proof (U_range E (sr_get (ss_regs s1) 12)) as Hpr. fold pl in Hpr.
assert (HU10' : U E (sr_get (ss_regs s1) 10) = ptr_addr L q + o) by (rewrite HU10; unfold M64; apply Z.mod_small; lia).
assert (G10 : getr (ms_regs ms1) 10%bv = Z_to_bv 64 (ptr_addr L q + o)) by (rewrite (reg_U E s1 ms1 10%bv HS); f_equal; exact HU10').
assert (G12 : getr (ms_regs ms1) 12%bv = Z_to_bv 64 pl) by exact (reg_U E s1 ms1 12%bv HS).
apply ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset1.src0_memset_site native_image_ctx) (fp_of ms1) rc API AX E (wpre s1) ms1 md L A q qsz (ptr_addr L q + o) pl
  (getr (ms_regs ms1) 11%bv) nq k ra T (wpre_ok E s1 ms1 HS) HSA Hm0 HMR Hq Hqsz (eq_sym Hqa) G10 ltac:(lia) ltac:(lia)
  eq_refl G12 ltac:(lia)).
intros ms' HS' HMR' Hout Hbytes.
apply (HK (havoc E k (map (getr (ms_regs ms')) memset_clob)) ms').
apply (WB_post API AX E s1 ms1 md L A gb k (k + KSTEP) ra memset_clob nq qsz q olo (ohi + phi) (ms_zc s1 (mkMS ra nq qsz olo ohi plo phi))
  _ ms' (ptr_addr L q + o) pl HI Hbq Hq Hqa ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hwc (env_agree_havoc E k _)
  ltac:(lia) HS' HMR' Hout).
unfold ms_zc. cbn [mi_ra mi_nq mi_qsz mi_olo mi_ohi mi_plo mi_phi].
destruct (len_itv (ss_facts s1) (sr_get (ss_regs s1) 11)) as [[clo chi]|] eqn:Hc; [|constructor].
destruct ((clo =? chi) && (clo mod 256 =? 0) && (olo =? ohi) && (plo =? phi) && (0 <? plo)) eqn:Hz; [|constructor].
repeat rewrite andb_true_iff in Hz. destruct Hz as ((((H1 & H2) & H3) & H4) & H5).
apply Z.eqb_eq in H1. apply Z.eqb_eq in H2. apply Z.eqb_eq in H3. apply Z.eqb_eq in H4. apply Z.ltb_lt in H5.
pose proof (len_itv_sound E _ _ clo chi HG Hc) as Hcw.
constructor; [|constructor].
intros i Hi. cbn [c_len cv_len c_val c_off] in Hi. exists (Z_to_bv 8 0). split; [reflexivity|].
cbn [c_off]. replace (ptr_addr L q + olo + i) with (ptr_addr L q + o + i) by lia.
change src0segs with zsegs in Hbytes. rewrite (Hbytes i ltac:(lia)). rewrite (st_okF_regs_ok zsegs E s1 ms1 HS 11%bv).
change (bv_unsigned (sv_denot E (sr_get (ss_regs s1) 11%bv))) with (U E (sr_get (ss_regs s1) 11)).
replace (U E (sr_get (ss_regs s1) 11)) with clo by lia. rewrite H2. reflexivity.
Qed.

Theorem MC_site : forall E s1 ms1 md L A gb k ci T,
Inv API E s1 ms1 md L A gb k -> mc_hints s1 gb = Some ci -> mc_check s1 ci k gb = true ->
(forall E' ms', Inv API E' (wpost s1 (ci_ra ci) k memcpy_clob gb (ci_nq ci) (ci_qsz ci) (mc_chunks s1 ci)) ms' md L A gb
   (k + KSTEP) -> realizes zsegs (mkCfg ms' md) T) ->
realizes zsegs (mkCfg ms1 md) T.
Proof.
intros E s1 ms1 md L A gb k ci T HI Hci Hck HK.
unfold mc_hints in Hci.
destruct (lit_of (sr_get (ss_regs s1) 1)) as [ra|] eqn:Hra; [|discriminate].
destruct (addr_blk (ss_facts s1) gb (sr_get (ss_regs s1) 10)) as [[[[nq qsz] olo] ohi]|] eqn:Hab; [|discriminate].
destruct (len_itv (ss_facts s1) (sr_get (ss_regs s1) 12)) as [[plo phi]|] eqn:Hli; [|discriminate].
destruct (mc_src_of (ss_facts s1) gb (sr_get (ss_regs s1) 11)) as [sc|] eqn:Hsc; [|discriminate].
injection Hci as <-. unfold mc_chunks. cbn [ci_ra ci_nq ci_qsz ci_olo ci_ohi ci_plo ci_phi ci_src] in *.
pose proof HI as (HS & HSA & HMR & HW & HB & HH1 & HH2 & HH3).
pose proof HS as (_ & _ & _ & _ & _ & _ & _ & HM1 & HG).
destruct (blk_of_addr E s1 ms1 md L A gb k _ nq qsz olo ohi HI Hab)
  as (q & o & Hbq & Hq & Hqa & Hqsz & Hq4 & Hqc & Hnk & Ho & HU10).
pose proof YM05.alloc_ceiling_val as ACV.
pose proof (len_itv_sound E _ _ plo phi HG Hli) as Hpl.
pose proof Hck as Hck'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.mc_check in Hck'. cbn [ci_ra ci_nq ci_qsz ci_olo ci_ohi ci_plo ci_phi ci_src] in Hck'.
apply andb_prop in Hck' as [Hck' Hsrc]. apply andb_prop in Hck' as [Hck' Hwc].
apply andb_prop in Hck' as [Hck' Hp0]. apply andb_prop in Hck' as [Hol Hoh].
apply Z.leb_le in Hol. apply Z.leb_le in Hoh. apply Z.ltb_lt in Hp0.
set (pl := U E (sr_get (ss_regs s1) 12)) in *.
assert (G12 : getr (ms_regs ms1) 12%bv = Z_to_bv 64 pl) by exact (reg_U E s1 ms1 12%bv HS).
unfold mc_src_of in Hsc.
destruct (addr_blk (ss_facts s1) gb (sr_get (ss_regs s1) 11)) as [[[[ns ssz] slo] shi]|] eqn:Hab11.
- (* block to block *)
  injection Hsc as <-.
  repeat rewrite andb_true_iff in Hsrc. destruct Hsrc as ((((Hm0 & Hne) & Hsl) & Hsh) & Hpq).
  apply negb_true_iff in Hne. apply Nat.eqb_neq in Hne. apply Z.leb_le in Hsl. apply Z.leb_le in Hsh. apply Z.leb_le in Hpq.
  destruct (blk_of_addr E s1 ms1 md L A gb k _ ns ssz slo shi HI Hab11)
    as (ps & os & Hbs & Hps & Hpsa & Hssz & Hs4 & Hsc & Hnsk & Hos & HU11).
  pose proof Hm0 as Hm0'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.memcpy_check in Hm0'. repeat rewrite andb_true_iff in Hm0'.
  destruct Hm0' as (((_ & H10) & _) & _). apply sv_eqb_eq in H10. cbn [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpre with_mem ss_regs] in H10.
  assert (E10 : U E (sr_get (ss_regs s1) 10) = ptr_addr L q).
  { unfold U. rewrite H10, denot_off0. symmetry. exact Hqa. }
  assert (Ho0 : o = 0).
  { rewrite E10 in HU10. unfold M64 in HU10. rewrite Z.mod_small in HU10 by lia. lia. }
  subst o.
  assert (Hqps : q <> ps).
  { intros ->. apply (HH3 nq qsz ns ssz (blk_size_In _ _ _ Hbq) (blk_size_In _ _ _ Hbs) (fun H => Hne (eq_sym H))).
    rewrite <- Hqa, <- Hpsa. reflexivity. }
  assert (G10 : getr (ms_regs ms1) 10%bv = Z_to_bv 64 (ptr_addr L q)) by (rewrite (reg_U E s1 ms1 10%bv HS), E10; reflexivity).
  assert (G11 : getr (ms_regs ms1) 11%bv = Z_to_bv 64 (ptr_addr L ps + os)).
  { rewrite (reg_U E s1 ms1 11%bv HS), HU11. f_equal. unfold M64. apply Z.mod_small. lia. }
  apply ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.src0_memcpy_site native_image_ctx) (fp_of ms1) rc API AX E (wpre s1) ms1 md L A q qsz pl ps ssz (ptr_addr L ps + os) nq k ra T
    (wpre_ok E s1 ms1 HS) HSA Hm0 HMR Hq Hps Hqps G10 G11 ltac:(lia) ltac:(lia) G12 ltac:(lia) ltac:(lia)).
  intros ms' HS' HMR' Hout _.
  apply (HK (havoc E k (map (getr (ms_regs ms')) memcpy_clob)) ms').
  exact (WB_post API AX E s1 ms1 md L A gb k (k + KSTEP) ra memcpy_clob nq qsz q olo (ohi + phi) []
    _ ms' (ptr_addr L q) pl HI Hbq Hq Hqa ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hwc (env_agree_havoc E k _)
    ltac:(lia) HS' HMR' Hout (Forall_nil _)).
- (* from the image *)
  destruct (lin_nf (sr_get (ss_regs s1) 11)) as [[[|x l] c]|] eqn:Hnf; try discriminate.
  injection Hsc as <-.
  apply andb_prop in Hsrc as [Hm0 Habs].
  unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.abs_src_ok in Habs. apply andb_prop in Habs as [Habs Hseg]. apply andb_prop in Habs as [Hs0 Hreg].
  apply Z.leb_le in Hs0.
  set (src := c mod 2 ^ 64) in *.
  assert (HU11 : U E (sr_get (ss_regs s1) 11) = src) by (rewrite (lin_nf_sound E _ [] c Hnf); reflexivity).
  apply existsb_exists in Hreg as (r & Hr & Hrc).
  destruct (r_base r) eqn:Hrb; [discriminate|].
  apply existsb_exists in Hrc as (ch & Hch & Hcb). apply andb_prop in Hcb as [Hc1 Hc2].
  apply Z.leb_le in Hc1. apply Z.leb_le in Hc2.
  apply existsb_exists in Hseg as (sg & Hsg & Hsb). apply andb_prop in Hsb as [Hg1 Hg2].
  apply Z.leb_le in Hg1. apply Z.leb_le in Hg2.
  pose proof HM1 as (Hwf & HFo & _). rewrite Forall_forall in HFo.
  destruct (HFo r Hr) as (Hr1 & Hr2 & _ & Hcs). rewrite Forall_forall in Hcs. specialize (Hcs ch Hch).
  rewrite Hrb in Hcs, Hr1, Hr2. cbn [base_val] in Hcs, Hr1, Hr2.
  pose proof (regions_wf_In _ _ Hwf Hr) as Hrw. apply region_wf_facts in Hrw as (_ & _ & Hci).
  pose proof (proj1 (forallb_forall _ _) Hci ch Hch) as Hin. unfold chunk_inside in Hin.
  apply andb_prop in Hin as [Hin _]. apply andb_prop in Hin as [_ Hin]. apply Z.leb_le in Hin.
  assert (Hpres : forall i, 0 <= i < pl -> exists b, mbyte zsegs (ms_mem ms1) (src + i) = Some b).
  { intros i Hi. destruct (Hcs (src - c_off ch + i) ltac:(lia)) as (bt & _ & Hm). exists bt.
    replace (src + i) with (0 + c_off ch + (src - c_off ch + i)) by lia. exact Hm. }
  set (bs := map (fun j => match mbyte zsegs (ms_mem ms1) (src + Z.of_nat j) with Some b => b | None => Z_to_bv 8 0 end)
    (seq 0 (Z.to_nat pl))).
  assert (Hbs : forall i, 0 <= i < pl -> mbyte src0segs (ms_mem ms1) (src + i) = nth_error bs (Z.to_nat i)).
  { intros i Hi. unfold bs. rewrite nth_error_map, nth_error_seq0 by lia. cbn [option_map].
    rewrite Z2Nat.id by lia. destruct (Hpres i Hi) as (bt & Hb). change src0segs with zsegs. rewrite Hb. reflexivity. }
  assert (Hlen : Z.of_nat (length bs) = pl) by (unfold bs; rewrite length_map, length_seq; lia).
  assert (G10 : getr (ms_regs ms1) 10%bv = Z_to_bv 64 (ptr_addr L q + o)).
  { rewrite (reg_U E s1 ms1 10%bv HS), HU10. f_equal. unfold M64. apply Z.mod_small. lia. }
  assert (G11 : getr (ms_regs ms1) 11%bv = Z_to_bv 64 src) by (rewrite (reg_U E s1 ms1 11%bv HS), HU11; reflexivity).
  apply ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.src0_memcpy_from_abs native_image_ctx) (fp_of ms1) rc API AX E (wpre s1) ms1 md L A q qsz (ptr_addr L q + o) src pl bs nq k ra T
    (wpre_ok E s1 ms1 HS) HSA Hm0 HMR Hq (eq_sym Hqa) G10 ltac:(lia) ltac:(lia) G11 Hs0 ltac:(lia)).
  + intros i Hi. apply (in_img_of_reserved B sg (src + i) Hsg ltac:(lia)). discriminate.
  + exact Hbs.
  + exact Hlen.
  + exact G12.
  + lia.
  + intros ms' HS' HMR' Hout _.
    apply (HK (havoc E k (map (getr (ms_regs ms')) memcpy_clob)) ms').
    exact (WB_post API AX E s1 ms1 md L A gb k (k + KSTEP) ra memcpy_clob nq qsz q olo (ohi + phi) []
      _ ms' (ptr_addr L q + o) pl HI Hbq Hq Hqa ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hwc (env_agree_havoc E k _)
      ltac:(lia) HS' HMR' Hout (Forall_nil _)).
Qed.
End m.

Print Assumptions MS_site.
Print Assumptions MC_site.

End NativeWorldImage.

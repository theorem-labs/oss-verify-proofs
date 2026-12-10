From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Lem.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Site.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S0.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S1.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S2.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6SDefs.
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
Local Notation G10 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY01.G10 native_image_ctx) (only parsing).
Local Notation G12 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY01.G12 native_image_ctx) (only parsing).
Local Notation HI := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1u.HI native_image_ctx) (only parsing).
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
Local Notation Hbs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hbs native_image_ctx) (only parsing).
Local Notation Hin := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.Hin native_image_ctx) (only parsing).
Local Notation Hlen := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hlen native_image_ctx) (only parsing).
Local Notation Inv := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.Inv native_image_ctx) (only parsing).
Local Notation WB6_post := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S2.WB6_post native_image_ctx) (only parsing).
Local Notation abs_src_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.abs_src_ok native_image_ctx) (only parsing).
Local Notation mc6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.mc6_check native_image_ctx) (only parsing).
Local Notation memcpy_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.memcpy_check native_image_ctx) (only parsing).
Local Notation ms6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.ms6_check native_image_ctx) (only parsing).
Local Notation reg_U := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Site.reg_U native_image_ctx) (only parsing).
Local Notation src0_memcpy0_site := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S2.src0_memcpy0_site native_image_ctx) (only parsing).
Local Notation src0_memcpy_from_abs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.src0_memcpy_from_abs native_image_ctx) (only parsing).
Local Notation src0_memcpy_site := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.src0_memcpy_site native_image_ctx) (only parsing).
Local Notation src0_memset_site := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset1.src0_memset_site native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation wpost := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost native_image_ctx) (only parsing).
Local Notation wpre := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpre native_image_ctx) (only parsing).
Local Notation wpre_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Lem.wpre_ok native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
(* Drv6's memset / memcpy / memcpy(.., 0) cases at the invariant: the ghost heap is gbx E gs (exact sizes), the
   checker's post state uses gbL and the size's lower bound; WB6_post bridges the two. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Mset0 Mset1 Drv5Defs Drv5Lem Drv5Site Drv6Defs Drv6S0 Drv6S1 Drv6S2 Drv6SDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

Section m. Context {fx : FPState} {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.

(* the block named by a ghost entry *)
Lemma blk_of_gs : forall E s1 ms1 md L A gs k n s,
Inv API E s1 ms1 md L A (gbx E gs) k -> gsz gs n = Some s ->
exists q, blk_size (gbx E gs) n = Some (U E s) /\ In (q, U E s) (user_blocks A) /\ ptr_addr L q = bv_unsigned (ew E n) /\
  0 < U E s /\ 4096 <= ptr_addr L q /\ ptr_addr L q + U E s <= alloc_ceiling /\ (n < k)%nat.
Proof.
intros E s1 ms1 md L A gs k n s (HS & HSA & HMR & HW & HB & HH1 & HH2 & HH3) Hg.
pose proof (gsz_gbx E gs n s Hg) as Hb.
destruct (HH1 n (U E s) (blk_size_In _ _ _ Hb)) as (Hk & Hsz & q & Hq & Hqa).
destruct (mr_blocks B MR LAWS L A (ms_mem ms1) md q (U E s) 0 HMR Hq ltac:(lia)) as (_ & H1 & H2 & _).
exists q. repeat (split; [assumption|]). exact Hk.
Qed.

Theorem MS6_site : forall E s1 ms1 md L A gs k m T,
Inv API E s1 ms1 md L A (gbx E gs) k -> ms6_hints s1 gs = Some m -> ms6_check s1 gs m k = true ->
(forall E' ms', env_agree k E E' -> Inv API E' (wpost s1 (m_ra m) k memset_clob (gbL (ss_facts s1) gs) (mi_nq (ms6_mi s1 gs m))
     (mi_qsz (ms6_mi s1 gs m)) (ms_chunks s1 (ms6_mi s1 gs m))) ms' md L A (gbx E gs) (k + KSTEP) ->
   realizes zsegs (mkCfg ms' md) T) ->
realizes zsegs (mkCfg ms1 md) T.
Proof.
intros E s1 ms1 md L A gs k m T HI Hm Hck HK.
pose proof HI as (HS & HSA & HMR & HW & HB & HH).
pose proof HS as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
unfold ms6_hints in Hm.
destruct (lit_of (sr_get (ss_regs s1) 1)) as [ra|] eqn:Hra; [|discriminate].
destruct (addr_blk6 (ss_facts s1) gs (sr_get (ss_regs s1) 10)) as [ba|] eqn:Hab; [|discriminate].
destruct (rng6 (ss_facts s1) (sr_get (ss_regs s1) 12)) as [[plo phi]|] eqn:Hli; [|discriminate].
injection Hm as <-. unfold ms6_mi in *. cbn [m_ra m_ba m_plo m_phi] in *.
set (G := ss_facts s1) in *.
destruct (addr_blk6_sound E G gs _ ba HG Hab) as (Hg & o & Ho & HU10 & Hlin).
destruct (blk_of_gs E s1 ms1 md L A gs k _ _ HI Hg) as (q & Hbq & Hq & Hqa & Hqsz & Hq4 & Hqc & Hnk).
pose proof YM05.alloc_ceiling_val as ACV.
pose proof (rng6_sound E G (sr_get (ss_regs s1) 12) HG) as Hpl. rewrite Hli in Hpl. cbn in Hpl.
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.ms6_check in Hck. cbn [mi_nq mi_qsz mi_olo mi_ohi mi_plo mi_phi m_ra m_ba m_plo m_phi] in Hck.
apply andb_prop in Hck as [Hck Hwc]. apply andb_prop in Hck as [Hm0 Hfit].
destruct (fits_sound E G gs _ ba _ o HG (conj Hg (ex_intro _ o (conj Ho (conj HU10 Hlin)))) Ho Hlin Hfit) as (Ho0 & Hfit').
set (pl := U E (sr_get (ss_regs s1) 12)) in *.
pose proof (U_range E (sr_get (ss_regs s1) 12)) as Hpr. fold pl in Hpr.
pose proof (lo_of_le E G (ba_s ba) HG) as Hlo. pose proof (lo_of_nonneg G (ba_s ba)) as Hlo0.
assert (Hbl : 0 <= ba_lo ba) by (unfold fits in Hfit; apply andb_prop in Hfit as [Hf _]; apply Z.leb_le; exact Hf).
assert (HU10' : U E (sr_get (ss_regs s1) 10) = ptr_addr L q + o) by (rewrite HU10, <- Hqa; unfold M64; apply Z.mod_small; lia).
assert (G10 : getr (ms_regs ms1) 10%bv = Z_to_bv 64 (ptr_addr L q + o)) by (rewrite (reg_U E s1 ms1 10%bv HS); f_equal; exact HU10').
assert (G12 : getr (ms_regs ms1) 12%bv = Z_to_bv 64 pl) by exact (reg_U E s1 ms1 12%bv HS).
apply ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset1.src0_memset_site native_image_ctx) (fp_of ms1) rc API AX E (wpre s1) ms1 md L A q (U E (ba_s ba)) (ptr_addr L q + o) pl
  (getr (ms_regs ms1) 11%bv) (ba_n ba) k ra T (wpre_ok E s1 ms1 HS) HSA Hm0 HMR Hq Hqsz (eq_sym Hqa) G10 ltac:(lia) ltac:(lia)
  eq_refl G12 ltac:(lia)).
intros ms' HS' HMR' Hout Hbytes.
apply (HK (havoc E k (map (getr (ms_regs ms')) memset_clob)) ms' (env_agree_havoc E k _)).
apply (WB6_post API AX E s1 ms1 md L A (gbx E gs) (gbL G gs) k (k + KSTEP) ra memset_clob (ba_n ba) (U E (ba_s ba))
  (lo_of G (ba_s ba)) q (ba_lo ba) (ba_hi ba + phi)
  (ms_zc s1 (mkMS ra (ba_n ba) (lo_of G (ba_s ba)) (ba_lo ba) (ba_hi ba) plo phi))
  _ ms' (ptr_addr L q + o) pl HI (gbL_le E G gs HG) Hbq Hq Hqa ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hwc
  (env_agree_havoc E k _) ltac:(lia) HS' HMR' Hout).
unfold ms_zc. fold G. cbn [mi_ra mi_nq mi_qsz mi_olo mi_ohi mi_plo mi_phi].
destruct (len_itv G (sr_get (ss_regs s1) 11)) as [[clo chi]|] eqn:Hc; [|constructor].
destruct ((clo =? chi) && (clo mod 256 =? 0) && (ba_lo ba =? ba_hi ba) && (plo =? phi) && (0 <? plo)) eqn:Hz; [|constructor].
repeat rewrite andb_true_iff in Hz. destruct Hz as ((((H1 & H2) & H3) & H4) & H5).
apply Z.eqb_eq in H1. apply Z.eqb_eq in H2. apply Z.eqb_eq in H3. apply Z.eqb_eq in H4. apply Z.ltb_lt in H5.
pose proof (len_itv_sound E _ _ clo chi HG Hc) as Hcw.
constructor; [|constructor].
intros i Hi. cbn [c_len cv_len c_val c_off] in Hi. exists (Z_to_bv 8 0). split; [reflexivity|].
cbn [c_off]. replace (ptr_addr L q + ba_lo ba + i) with (ptr_addr L q + o + i) by lia.
change src0segs with zsegs in Hbytes. rewrite (Hbytes i ltac:(lia)). rewrite (st_okF_regs_ok zsegs E s1 ms1 HS 11%bv).
change (bv_unsigned (sv_denot E (sr_get (ss_regs s1) 11%bv))) with (U E (sr_get (ss_regs s1) 11)).
replace (U E (sr_get (ss_regs s1) 11)) with clo by lia. rewrite H2. reflexivity.
Qed.

Theorem MC6_site : forall E s1 ms1 md L A gs k m T,
Inv API E s1 ms1 md L A (gbx E gs) k -> mc6_hints s1 gs = Some m -> mc6_check s1 gs m k = true ->
(forall E' ms', env_agree k E E' -> Inv API E' (wpost s1 (c_ra m) k memcpy_clob (gbL (ss_facts s1) gs) (ci_nq (mc6_ci s1 m))
     (ci_qsz (mc6_ci s1 m)) (mc_chunks s1 (mc6_ci s1 m))) ms' md L A (gbx E gs) (k + KSTEP) ->
   realizes zsegs (mkCfg ms' md) T) ->
realizes zsegs (mkCfg ms1 md) T.
Proof.
intros E s1 ms1 md L A gs k m T HI Hm Hck HK.
pose proof HI as (HS & HSA & HMR & HW & HB & HH1 & HH2 & HH3).
pose proof HS as (_ & _ & _ & _ & _ & _ & _ & HM1 & HG).
unfold mc6_hints in Hm.
destruct (lit_of (sr_get (ss_regs s1) 1)) as [ra|] eqn:Hra; [|discriminate].
destruct (addr_blk6 (ss_facts s1) gs (sr_get (ss_regs s1) 10)) as [ba|] eqn:Hab; [|discriminate].
destruct (rng6 (ss_facts s1) (sr_get (ss_regs s1) 12)) as [[plo phi]|] eqn:Hli; [|discriminate].
destruct (match addr_blk6 (ss_facts s1) gs (sr_get (ss_regs s1) 11) with
   | Some b => Some (M6Blk b)
   | None => match lin_nf (sr_get (ss_regs s1) 11) with Some ([], c) => Some (M6Abs (c mod 2 ^ 64)) | _ => None end end)
  as [sc|] eqn:Hsc; [|discriminate].
injection Hm as <-. unfold mc6_ci, mc_chunks in *. cbn [c_ra c_ba c_plo c_phi c_src ci_nq ci_qsz ci_olo ci_ohi ci_plo ci_phi] in *.
set (G := ss_facts s1) in *.
destruct (addr_blk6_sound E G gs _ ba HG Hab) as (Hg & o & Ho & HU10 & Hlin).
destruct (blk_of_gs E s1 ms1 md L A gs k _ _ HI Hg) as (q & Hbq & Hq & Hqa & Hqsz & Hq4 & Hqc & Hnk).
pose proof YM05.alloc_ceiling_val as ACV.
pose proof (rng6_sound E G (sr_get (ss_regs s1) 12) HG) as Hpl. rewrite Hli in Hpl. cbn in Hpl.
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.mc6_check in Hck. cbn [ci_nq ci_qsz ci_olo ci_ohi ci_plo ci_phi c_ra c_ba c_plo c_phi c_src] in Hck.
apply andb_prop in Hck as [Hck Hsrc]. apply andb_prop in Hck as [Hck Hwc]. apply andb_prop in Hck as [Hfit Hp0].
apply Z.ltb_lt in Hp0.
destruct (fits_sound E G gs _ ba _ o HG (conj Hg (ex_intro _ o (conj Ho (conj HU10 Hlin)))) Ho Hlin Hfit) as (Ho0 & Hfit').
set (pl := U E (sr_get (ss_regs s1) 12)) in *.
pose proof (lo_of_le E G (ba_s ba) HG) as Hlo. pose proof (lo_of_nonneg G (ba_s ba)) as Hlo0.
assert (Hbl : 0 <= ba_lo ba) by (unfold fits in Hfit; apply andb_prop in Hfit as [Hf _]; apply Z.leb_le; exact Hf).
assert (G12 : getr (ms_regs ms1) 12%bv = Z_to_bv 64 pl) by exact (reg_U E s1 ms1 12%bv HS).
destruct (addr_blk6 G gs (sr_get (ss_regs s1) 11)) as [b|] eqn:Hab11.
- (* block to block *)
  injection Hsc as <-.
  repeat rewrite andb_true_iff in Hsrc. destruct Hsrc as ((Hm0 & Hne) & Hfs).
  apply negb_true_iff in Hne. apply Nat.eqb_neq in Hne.
  destruct (addr_blk6_sound E G gs _ b HG Hab11) as (Hgs & os & Hos & HU11 & Hlins).
  destruct (blk_of_gs E s1 ms1 md L A gs k _ _ HI Hgs) as (ps & Hbs & Hps & Hpsa & Hssz & Hs4 & Hsc & Hnsk).
  destruct (fits_sound E G gs _ b _ os HG (conj Hgs (ex_intro _ os (conj Hos (conj HU11 Hlins)))) Hos Hlins Hfs) as (Hos0 & Hfs').
  pose proof Hm0 as Hm0'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.memcpy_check in Hm0'. repeat rewrite andb_true_iff in Hm0'.
  destruct Hm0' as (((_ & H10) & _) & _). apply sv_eqb_eq in H10. cbn [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpre with_mem ss_regs] in H10.
  assert (E10 : U E (sr_get (ss_regs s1) 10) = ptr_addr L q).
  { unfold U. rewrite H10, denot_off0. symmetry. exact Hqa. }
  assert (Ho00 : o = 0).
  { rewrite E10, <- Hqa in HU10. unfold M64 in HU10. rewrite Z.mod_small in HU10 by lia. lia. }
  subst o.
  assert (Hqps : q <> ps).
  { intros ->. apply (HH3 (ba_n ba) _ (ba_n b) _ (blk_size_In _ _ _ Hbq) (blk_size_In _ _ _ Hbs) (fun H => Hne (eq_sym H))).
    rewrite <- Hqa, <- Hpsa. reflexivity. }
  assert (G10 : getr (ms_regs ms1) 10%bv = Z_to_bv 64 (ptr_addr L q)) by (rewrite (reg_U E s1 ms1 10%bv HS), E10; reflexivity).
  assert (G11 : getr (ms_regs ms1) 11%bv = Z_to_bv 64 (ptr_addr L ps + os)).
  { rewrite (reg_U E s1 ms1 11%bv HS), HU11, <- Hpsa. f_equal. unfold M64. apply Z.mod_small. lia. }
  apply ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.src0_memcpy_site native_image_ctx) (fp_of ms1) rc API AX E (wpre s1) ms1 md L A q (U E (ba_s ba)) pl ps (U E (ba_s b))
    (ptr_addr L ps + os) (ba_n ba) k ra T
    (wpre_ok E s1 ms1 HS) HSA Hm0 HMR Hq Hps Hqps G10 G11 ltac:(lia) ltac:(lia) G12 ltac:(lia) ltac:(lia)).
  intros ms' HS' HMR' Hout _.
  apply (HK (havoc E k (map (getr (ms_regs ms')) memcpy_clob)) ms' (env_agree_havoc E k _)).
  exact (WB6_post API AX E s1 ms1 md L A (gbx E gs) (gbL G gs) k (k + KSTEP) ra memcpy_clob (ba_n ba) (U E (ba_s ba))
    (lo_of G (ba_s ba)) q (ba_lo ba) (ba_hi ba + phi) []
    _ ms' (ptr_addr L q) pl HI (gbL_le E G gs HG) Hbq Hq Hqa ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hwc
    (env_agree_havoc E k _) ltac:(lia) HS' HMR' Hout (Forall_nil _)).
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
  { rewrite (reg_U E s1 ms1 10%bv HS), HU10, <- Hqa. f_equal. unfold M64. apply Z.mod_small. lia. }
  assert (G11 : getr (ms_regs ms1) 11%bv = Z_to_bv 64 src) by (rewrite (reg_U E s1 ms1 11%bv HS), HU11; reflexivity).
  apply ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.src0_memcpy_from_abs native_image_ctx) (fp_of ms1) rc API AX E (wpre s1) ms1 md L A q (U E (ba_s ba)) (ptr_addr L q + o) src pl bs
    (ba_n ba) k ra T (wpre_ok E s1 ms1 HS) HSA Hm0 HMR Hq (eq_sym Hqa) G10 ltac:(lia) ltac:(lia) G11 Hs0 ltac:(lia)).
  + intros i Hi. apply (in_img_of_reserved B sg (src + i) Hsg ltac:(lia)). discriminate.
  + exact Hbs.
  + exact Hlen.
  + exact G12.
  + lia.
  + intros ms' HS' HMR' Hout _.
    apply (HK (havoc E k (map (getr (ms_regs ms')) memcpy_clob)) ms' (env_agree_havoc E k _)).
    exact (WB6_post API AX E s1 ms1 md L A (gbx E gs) (gbL G gs) k (k + KSTEP) ra memcpy_clob (ba_n ba) (U E (ba_s ba))
      (lo_of G (ba_s ba)) q (ba_lo ba) (ba_hi ba + phi) []
      _ ms' (ptr_addr L q + o) pl HI (gbL_le E G gs HG) Hbq Hq Hqa ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hwc
      (env_agree_havoc E k _) ltac:(lia) HS' HMR' Hout (Forall_nil _)).
Qed.

(* memcpy with a2 = 0 *)
Theorem MC0_site : forall E s1 ms1 md L A gb k ra T,
Inv API E s1 ms1 md L A gb k -> memcpy0_check s1 ra k = true ->
is_zero_rng (rng6 (ss_facts s1) (sr_get (ss_regs s1) 12)) = true -> regs_atoms_lt k (ss_fregs s1) = true ->
(forall E' ms', env_agree k E E' -> Inv API E' (mc0_state s1 ra k) ms' md L A gb (k + KSTEP) -> realizes zsegs (mkCfg ms' md) T) ->
realizes zsegs (mkCfg ms1 md) T.
Proof.
intros E s1 ms1 md L A gb k ra T (HS & HSA & HMR & HW & HB & HH) Hck Hz Hfr HK.
pose proof HS as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
pose proof (rng6_sound E _ (sr_get (ss_regs s1) 12) HG) as Hr.
unfold is_zero_rng in Hz. destruct (rng6 _ _) as [[l h]|]; [|discriminate]. cbn in Hr.
apply andb_prop in Hz as [H1 H2]. apply Z.eqb_eq in H1. apply Z.eqb_eq in H2. subst l h.
assert (G12 : getr (ms_regs ms1) 12%bv = Z_to_bv 64 0) by (rewrite (reg_U E s1 ms1 12%bv HS); f_equal; lia).
pose proof Hck as Hck'. unfold memcpy0_check in Hck'. apply andb_prop in Hck' as [_ Hat].
apply ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S2.src0_memcpy0_site native_image_ctx) (fp_of ms1) rc API E s1 ms1 md L A k ra T (st_okF_to_legacy zsegs E s1 ms1 HS) Hck HMR G12).
intros ms' HS' Hm'.
set (E' := havoc E k (map (getr (ms_regs ms')) memcpy_clob)) in *.
assert (HA : env_agree k E E') by apply env_agree_havoc.
apply (HK E' ms' HA).
destruct HS' as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
split.
- unfold st_okF, mc0_state; cbn [ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts] in *.
  split; [rewrite F1; cbn [fp_regs fp_of]; exact (fregs_ok_agree k E E' _ _ HA Hfr (st_okF_fregs_ok zsegs E s1 ms1 HS))|].
  split; [exact F2|]. split; [exact F3|]. split; [exact F4|].
  split; [rewrite F5; cbn [fp_csr fp_of]; exact (st_okF_frm zsegs E s1 ms1 HS)|].
  split; [exact F6|]. split; [exact F7|]. split; [exact F8 | exact F9].
- split; [exact (stack_anchored_agree_ss k E E' s1 HA Hat HSA)|]. split; [rewrite Hm'; exact HMR|].
  split; [exact HW|]. split; [exact HB|].
  exact (HeapInv_agree E E' L A gb k (k + KSTEP) HH HA ltac:(lia)).
Qed.
End m.

Print Assumptions MS6_site.
Print Assumptions MC6_site.
Print Assumptions MC0_site.

End NativeWorldImage.

(* SPDX-License-Identifier: MIT *)
(* FgbEinvalFlP: PROVED: ffgb_einval_fl_holds, ffgb_einval_flP (any call flags); einval_fl_zero, ffgb_einval_flP0, ffgb_einval_holds_of_fl (flags 0).
   Content: revision 3 (sets-rev3b): the EINVAL leg for ANY call flags fl.  ffgb_einval_fl_holds: CLJR
   FgbEinval's execution proof over set_a (a3 fl) S_ffgb_einval (ABI list [c; f; fl]).  ffgb_einval_flP:
   S_ff_get_buffer_nr_flP fl ... (GBpre_ev3 ...) from it (FgbFail5's mod-32 consequence retargeted, frame
   clause hframe_nl).
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/FgbEinvalFlP.v (logical
   NativeWorld.Exp.Ffgb3.FgbEinvalFlP); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/Codec/GetBuffer/FgbEinval.v and FgbFail5.v (ffgb_einval5g), inherited CLJR root modules;
   generator chain: runs/sets-rev3/ffgb3/scripts/mk_flags.py (job sets-rev3b; asserted edits).
   Template made by runs/ffgb-template/scripts/mk_templates.py.  Comments below that name format 7 / codec 36 / 411
   are inherited from the CLJR text and describe its format-7 instance.
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 on the R210
   image.  No Admitted / Axiom; end theorems assume only the Rocq primitives and Classical_Prop.classic. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame ZdenBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv FnRet CallSiteK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2Eng Gb2SpecN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import ImgRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Log Require Import AvLog.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReEntry LibEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AvLogEnt.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import ZdenW FgbE FgbCall.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbHarness GbFuzz2 GbFuzz3 GbDflt FgbEinv4 FgbFail5.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FfgbGenP FlagsP.
Import ListNotations.
Open Scope Z_scope.

Lemma ev_ffalign : forall E w, u E 200 = w -> 0 <= w <= 2 ^ 31 - 9 ->
  zdenw E (SAlu ALU_AND (SOff 200 7) (SLit 2147483640)) = ffalign8 w.
Proof.
intros E w H Hw. cbn [zdenw]. rewrite H. unfold zalu64, zalu_raw, zcanon, M64.
rewrite !(Z.mod_small (w + 7) (2 ^ 64)) by lia. change ((2147483640 mod 2 ^ 64) mod 2 ^ 64) with (2 ^ 31 - 8).
unfold ffalign8. apply Z.mod_small. pose proof (Z_land_upper (w + 7) (2 ^ 31 - 8) ltac:(lia)). lia.
Qed.
Lemma ffalign8_range : forall w, 0 <= w -> 0 <= ffalign8 w <= 2 ^ 31 - 8.
Proof. intros w Hw. unfold ffalign8. exact (Z_land_upper (w + 7) (2 ^ 31 - 8) ltac:(lia)). Qed.
Definition lit_chunk (ch : chunk) : bool :=
  match c_val ch with CZero _ => true | CVal _ (SLit _) => true | _ => false end.
Lemma fdef_lit : forall ch, In ch fdef_chunks -> lit_chunk ch = true /\ 0 <= c_off ch /\ c_off ch + c_len ch <= 424.
Proof.
assert (C : forallb (fun ch => lit_chunk ch && (0 <=? c_off ch) && (c_off ch + c_len ch <=? 424)) fdef_chunks = true) by (vm_compute; reflexivity).
intros ch Hin. rewrite forallb_forall in C. specialize (C ch Hin). apply andb_prop in C as [C C3]. apply andb_prop in C as [C1 C2].
apply Z.leb_le in C2. apply Z.leb_le in C3. tauto.
Qed.
Definition SKL : list sk_t :=
  [(Some 2%nat, -80, 0, -80, 0); (Some 10%nat, 12, 800, 12, 12); (Some 11%nat, 0, 424, 0, 0);
   (None, FFGB_DECODER, FFGB_DECODER + 192, FFGB_DECODER, FFGB_DECODER)].

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma chunk4_lit : forall E m base off z, 0 <= z < 2 ^ 32 -> fld4 m (base + off) z ->
  chunk_ok zsegs E m base (mkChunk off (CVal 4 (SLit z))).
Proof.
intros E m base off z Hz Hf i Hi. unfold c_len in Hi. cbn [c_val cv_len c_off] in Hi |- *.
exists (Z_to_bv 8 (le_byte z 4 (Z.to_nat i))). split.
- cbn [cbyte sv_denot]. rewrite byte4 by lia. reflexivity.
- replace (base + off + i) with (base + off + Z.of_nat (Z.to_nat i)) by lia. apply Hf. lia.
Qed.
Lemma chunk8_lit : forall E m base off z, 0 <= z < 2 ^ 64 -> fld8 m (base + off) z ->
  chunk_ok zsegs E m base (mkChunk off (CVal 8 (SLit z))).
Proof.
intros E m base off z Hz Hf i Hi. unfold c_len in Hi. cbn [c_val cv_len c_off] in Hi |- *.
exists (Z_to_bv 8 (le_byte z 8 (Z.to_nat i))). split.
- cbn [cbyte sv_denot]. rewrite byte8 by lia. rewrite Z2Nat.id by lia. reflexivity.
- replace (base + off + i) with (base + off + Z.of_nat (Z.to_nat i)) by lia. apply Hf. lia.
Qed.
(* a literal chunk moves between environments and between memories that agree on its bytes *)
Lemma chunk_ok_move : forall E E' (m m' : word -> option byte) b ch, lit_chunk ch = true ->
  (forall i, 0 <= i < c_len ch -> mbyte zsegs m' (b + c_off ch + i) = mbyte zsegs m (b + c_off ch + i)) ->
  chunk_ok zsegs E m b ch -> chunk_ok zsegs E' m' b ch.
Proof.
intros E E' m m' b [off cv] Hl Hm H i Hi. destruct (H i Hi) as (bb & B1 & B2). exists bb. split; [|rewrite Hm by exact Hi; exact B2].
cbn [c_val c_off] in *. unfold lit_chunk in Hl. cbn [c_val] in Hl. destruct cv as [n v| n | n | d s n]; try discriminate Hl.
- destruct v; try discriminate Hl. exact B1.
- exact B1.
Qed.
Lemma ffgb_ro_low : forall x, ro_cell FFGB_RO x -> 0 <= x < CEIL_MIN /\ ~ (errno_addr B <= x < errno_addr B + 4).
Proof.
intros x Hx. apply ro_cell_in in Hx as (a & n & Hin & Hr).
assert (C : forallb (fun an => (0 <=? fst an) && (fst an + snd an <=? CEIL_MIN) &&
   ((fst an + snd an <=? errno_addr B) || (errno_addr B + 4 <=? fst an))) FFGB_RO = true) by (vm_compute; reflexivity).
rewrite forallb_forall in C. specialize (C (a, n) Hin). cbn [fst snd] in C.
apply andb_prop in C as [C C3]. apply andb_prop in C as [C1 C2]. apply Z.leb_le in C1. apply Z.leb_le in C2.
apply orb_prop in C3 as [C3|C3]; apply Z.leb_le in C3; lia.
Qed.

Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.

(* a callee precondition that only depends on memory below the ceiling, errno apart *)
Definition low_stable (P : hstate -> Z -> Prop) (n : Z) : Prop :=
  forall h h' c, P h c -> (c + n <= errno_addr B \/ errno_addr B + 4 <= c) -> h_L h' = h_L h -> h_A h' = h_A h -> h_md h' = h_md h ->
    (forall a, 0 <= a < alloc_ceiling -> ~ (errno_addr B <= a < errno_addr B + 4) ->
       mbyte zsegs (h_mem h') a = mbyte zsegs (h_mem h) a) -> P h' c.
Lemma RO_stable : forall n, low_stable (fun h (_ : Z) => RO h) n.
Proof.
intros n h h' c H _ _ _ _ Hm. unfold RO in *. apply (img_ro_eq FFGB_RO h h'); [|exact H].
intros x Hx. destruct (ffgb_ro_low x Hx) as [H1 H2]. pose proof YM05.alloc_ceiling_val as ACV. apply Hm; [lia | exact H2].
Qed.

(* av_log's precondition: its cells are the context's first 12 bytes and four image / static cells apart from errno *)
Lemma av_log_pre_low : low_stable av_log_pre 800.
Proof.
intros h h' c (H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8) Dc _ _ _ E. pose proof YM05.alloc_ceiling_val as ACV.
assert (K : (AL_CLS + 32 <= errno_addr B \/ errno_addr B + 4 <= AL_CLS + 24) /\ (AL_CBP + 8 <= errno_addr B \/ errno_addr B + 4 <= AL_CBP) /\
  (AL_LVL + 4 <= errno_addr B \/ errno_addr B + 4 <= AL_LVL) /\ AL_CLS + 32 <= alloc_ceiling /\ AL_CBP + 8 <= alloc_ceiling /\
  AL_LVL + 4 <= alloc_ceiling /\ 0 <= AL_CLS /\ 0 <= AL_CBP /\ 0 <= AL_LVL).
{ assert (C : (((AL_CLS + 32 <=? errno_addr B) || (errno_addr B + 4 <=? AL_CLS + 24)) &&
    ((AL_CBP + 8 <=? errno_addr B) || (errno_addr B + 4 <=? AL_CBP)) && ((AL_LVL + 4 <=? errno_addr B) || (errno_addr B + 4 <=? AL_LVL))) = true)
    by (vm_compute; reflexivity).
  apply andb_prop in C as [C C3]. apply andb_prop in C as [C1 C2].
  apply orb_prop in C1, C2, C3. rewrite !Z.leb_le in C1, C2, C3. unfold AL_CLS, AL_CBP, AL_LVL in *. lia. }
destruct K as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9).
unfold av_log_pre, h8, h4, fld8, fld4, word_mem in *.
repeat (split; [first [assumption | intros k Hk; rewrite E by lia; auto]|]).
intros k Hk; rewrite E by lia; auto.
Qed.

Variables (CSstk LOGstk FUstk EVstk : Z).
Variables (CSpre LOGpre FUpre : hstate -> Z -> Prop).
Variable fl : Z.
Hypothesis CS : s_holds API (S_check_size2_neg CSstk CSpre) FFGB_CHECK_SIZE2.
Hypothesis LOG : s_holds API (@S_av_log native_image_ctx LOGstk LOGpre) AV_LOG.
Hypothesis FU : s_holds API (S_frame_unref_nobuf FUstk FUpre) FFGB_FRAME_UNREF.
Hypothesis CS_st : low_stable CSpre 800.
Hypothesis LOG_st : low_stable LOGpre 800.
Hypothesis FU_st : low_stable FUpre 424.
Hypothesis STK : 0 <= CSstk /\ 0 <= LOGstk /\ 0 <= FUstk /\ 80 + CSstk <= EVstk /\ 80 + LOGstk <= EVstk /\ 80 + FUstk <= EVstk.
Local Notation SE := (set_a (a3 fl) (S_ffgb_einval CSpre FUpre EVstk LOGpre)).

Theorem ffgb_einval_fl_holds : s_holds API SE FG.
Proof.
intros [fx L A regs mem md] [[[c f] w] ht] ((Hfrm & Harg & Hcp) & Hfp & Hpre).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_ffgb_einval set_a a3] in Hfrm, Harg, Hcp, Hfp, Hpre |- *.
destruct Hpre as (Hro & Hc0 & Hc800 & Hf0 & Hf424 & Dcf & Dce & Dfe & Dcd & Dfd & H12 & H16 & Hw4 & Hh4 & H536 & Hw & Hht &
  (maxp & Hmp8 & Hmp & Hns) & Hcs & Hlog & Hfu & Hinit & (pF & nF & HinF & HFb1 & HFb2)).
cbn [h_mem h_L h_A] in Hinit, HinF, HFb1, HFb2. unfold h4, h8 in H12, H16, Hw4, Hh4, H536, Hmp8. cbn [h_mem] in H12, H16, Hw4, Hh4, H536, Hmp8.
destruct Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
destruct STK as (S1 & S2 & S3 & S4 & S5 & S6).
(* the frame lies in a live block: writable and not allocator-owned *)
assert (Hfw : forall i, 0 <= i < 424 -> writable_at zsegs mem (f + i) /\ ~ owned B L A (f + i)).
{ intros i Hi. destruct (mr_blocks B MR LAWS L A mem md pF nF (f - ptr_addr L pF + i) HMR HinF ltac:(lia)) as ([bb Hb] & _ & _ & Hn).
  replace (ptr_addr L pF + (f - ptr_addr L pF + i)) with (f + i) in Hb, Hn by lia.
  split; [unfold writable_at, wview; rewrite Hb; discriminate | exact Hn]. }
pose proof YM05.alloc_ceiling_val as ACV.
set (sp := spZ regs) in *.
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ regs) sp in Rsp.
assert (Ra0 : forall i v, nth_error [c; f; fl] i = Some v -> (i < 8)%nat -> getr regs (Z_to_bv 5 (10 + Z.of_nat i)) = Z_to_bv 64 v)
  by exact Harg.
set (xs3 := fun n : nat => match n with 0%nat => Z_to_bv 64 w | 1%nat => Z_to_bv 64 ht | _ => Z_to_bv 64 maxp end).
set (E0 := h_env regs fp_regs xs3).
assert (B2 : base_val E0 (Some 2%nat) = sp) by (cbn [base_val]; unfold E0; rewrite h_ew_r by lia; reflexivity).
assert (W10 : ew E0 10 = Z_to_bv 64 c) by (unfold E0; rewrite h_ew_r by lia; exact (Ra0 0%nat c eq_refl ltac:(lia))).
assert (W11 : ew E0 11 = Z_to_bv 64 f) by (unfold E0; rewrite h_ew_r by lia; exact (Ra0 1%nat f eq_refl ltac:(lia))).
assert (B10 : base_val E0 (Some 10%nat) = c) by (cbn [base_val]; rewrite W10; apply U64e; lia).
assert (B11 : base_val E0 (Some 11%nat) = f) by (cbn [base_val]; rewrite W11; apply U64e; lia).
assert (X200 : ew E0 200 = Z_to_bv 64 w) by (unfold E0; exact (h_ew_x regs fp_regs xs3 0)).
assert (X201 : ew E0 201 = Z_to_bv 64 ht) by (unfold E0; exact (h_ew_x regs fp_regs xs3 1)).
assert (X202 : ew E0 202 = Z_to_bv 64 maxp) by (unfold E0; exact (h_ew_x regs fp_regs xs3 2)).
assert (NSW : forall x, c + 12 <= x < c + 800 \/ f <= x < f + 424 -> ~ (errno_addr B <= x < errno_addr B + 4)).
{ intros x Hx Hs. lia. }
assert (Img : ro_same (HS L A mem md) FFGB_DECODER 192) by (apply (img_ro_get FFGB_RO _ FFGB_DECODER 192 Hro); right; left; reflexivity).
assert (DLOW : forall i, 0 <= i < 192 -> 0 <= FFGB_DECODER + i < CEIL_MIN /\ ~ (errno_addr B <= FFGB_DECODER + i < errno_addr B + 4)).
{ intros i Hi. apply ffgb_ro_low. apply ro_cell_in. exists FFGB_DECODER, 192. split; [right; left; reflexivity | lia]. }
assert (DL0 : 0 <= FFGB_DECODER /\ FFGB_DECODER + 192 <= CEIL_MIN) by (pose proof (DLOW 0 ltac:(lia)); pose proof (DLOW 191 ltac:(lia)); lia).
set (s0 := FS fx L A regs mem md).
set (W0 := fun _ : Z => False).
set (W1 := fun a : Z => f <= a < f + 424).
assert (Wdec0 : forall a, W0 a \/ ~ W0 a) by (intros a; right; intros []).
assert (Wdec1 : forall a, W1 a \/ ~ W1 a) by (intros a; unfold W1; lia).
assert (Wrange0 : forall a, scratch_k B EVstk (s_regs s0) a \/ W0 a -> 0 <= a < 2 ^ 64)
  by (intros a [Ha|[]]; unfold scratch_k in Ha; change (s_regs s0) with regs in Ha; fold sp in Ha; destruct ERRNO_LOW; lia).
assert (Wrange1 : forall a, scratch_k B EVstk (s_regs s0) a \/ W1 a -> 0 <= a < 2 ^ 64)
  by (intros a [Ha|Ha]; [unfold scratch_k in Ha; change (s_regs s0) with regs in Ha; fold sp in Ha; destruct ERRNO_LOW; lia | unfold W1 in Ha; lia]).
set (Ex := fun (_ : layout) (_ : astate) (_ : Z) => False).
set (ms0 := @mkst fx regs (Z_to_bv 64 FG) mem (seg_rom zsegs)).
assert (HFI0 : FI API s0 E0 210 EVstk W0 Ex L A md E0 e_inv ms0).
{ split; [|split; [apply env_agree_refl|split; [exact HMR|split; [|split; [|split]]]]].
  - split; [split|].
    + unfold st_okF. cbn [e_inv bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot].
      rewrite frs_h. split; [apply h_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Hfrm|]. split; [reflexivity|]. split; [apply h_regs_ok|]. split.
      * split; [reflexivity|]. split.
        -- constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]];
             unfold region_ok; cbn [estk ectx efr edec r_base r_lo r_hi r_wlo r_whi r_chunks].
           ++ rewrite B2. split; [lia|]. split; [lia|]. split; [intros o Ho; apply Hstkw; lia | constructor].
           ++ rewrite B10. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
              constructor; [apply chunk4_lit; [lia | exact H12]|].
              constructor; [apply chunk8_lit; [lia | exact H16]|].
              constructor; [apply (chunk4_ok E0 _ c 112 200 w); [lia | exact X200 | exact Hw4]|].
              constructor; [apply (chunk4_ok E0 _ c 116 201 ht); [lia | exact X201 | exact Hh4]|].
              constructor; [apply chunk8_lit; [lia | exact H536]|].
              constructor; [apply (chunk8_ok E0 _ c 792 202 maxp); [lia | exact X202 | exact Hmp8]|]. constructor.
           ++ rewrite B11. split; [lia|]. split; [lia|]. split; [intros o Ho; lia | constructor].
           ++ cbn [base_val]. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
              constructor; [|constructor].
              intros i Hi. cbn [c_len c_val cv_len c_off] in Hi |- *. cbn [cbyte]. rewrite Z.add_0_l.
              pose proof (Img i Hi) as Q. pose proof (img_some_d2 i Hi) as Sm.
              destruct (img_byte zsegs (FFGB_DECODER + i)) as [b|] eqn:Eb; [|contradiction].
              exists b. split; [reflexivity|]. cbn [hs h_mem] in Q. exact Q.
        -- cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint.
           cbn [estk ectx efr edec r_base r_lo r_hi]. rewrite B2, B10, B11. cbn [base_val].
           repeat split; lia.
      * split; [|split; exact I]. cbn [atoms_ok e_facts f_atoms]. unfold afact_ok. rewrite X200, X201, X202.
        rewrite !Z_to_bv_unsigned, !bv_wrap_small by (unfold bv_modulus; cbn; lia). cbn. repeat split; lia.
    + split; [constructor|]. split; [constructor|]. split; [constructor|]. intros i j x y _ Hi. destruct i; discriminate.
    + split; [constructor|]. split; constructor.
  - intros a _ _ _ _. cbn. split; [reflexivity | tauto].
  - intros x Hx. unfold scratch_k in Hx. change (s_regs s0) with regs in Hx. fold sp in Hx. destruct Hx as [Hx|Hx]; [apply Hstkw; exact Hx | apply Herr; exact Hx].
  - intros x [].
  - split; [exact Hfrm | intros r; reflexivity]. }
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh0 & Hlz & _).
change (SR zsegs (mkCfg ms0 md) (fc_out (to_fc API SE) s0 (c, f, w, ht))).
(* ---- facts that hold at every state of the walk ---- *)
assert (WIN : forall E' S a, (forall n, (n < 210)%nat -> ew E' n = ew E0 n) -> skB S = SKL -> in_win E' S a -> sp - 80 <= a < sp).
{ intros E' S a EA SK (b & lo & hi & wl & wh & Ht & Ha). rewrite SK in Ht.
  destruct Ht as [Hq|[Hq|[Hq|[Hq|[]]]]]; injection Hq as <- <- <- <- <-; cbn [base_val] in Ha; try lia.
  rewrite EA in Ha by lia. change (bv_unsigned (ew E0 2)) with (base_val E0 (Some 2%nat)) in Ha. rewrite B2 in Ha. lia. }
assert (WINS : forall (W : Z -> Prop) a, sp - 80 <= a < sp -> scratch_k B EVstk (s_regs s0) a \/ W a).
{ intros W a Ha. left. unfold scratch_k. change (s_regs s0) with regs. fold sp. left. lia. }
assert (WINO : forall (m' : word -> option byte), MR L A m' md -> forall a, sp - 80 <= a < sp -> in_user L A a \/ ~ owned B L A a).
{ intros m' HMR' a Ha. right. intros Ho. pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR' Ho). lia. }
(* the regions lie outside any callee's scratch area *)
assert (REGOUT : forall E' S, (forall n, (n < 210)%nat -> ew E' n = ew E0 n) -> skB S = SKL ->
  forall r o, In r (ss_mem (bss S)) -> r_lo r <= o < r_hi r -> forall stk', 0 <= stk' -> 80 + stk' <= EVstk ->
  0 <= base_val E' (r_base r) + o < 2 ^ 64 /\
  ~ (sp - 80 - stk' <= base_val E' (r_base r) + o < sp - 80) /\
  ~ (errno_addr B <= base_val E' (r_base r) + o < errno_addr B + 4) /\
  (f <= base_val E' (r_base r) + o < f + 424 -> r_base r = Some 11%nat)).
{ intros E' S EA SK r o Hr Ho stk' Hs' Hs2'. apply (in_map skel) in Hr. change (map skel (ss_mem (bss S))) with (skB S) in Hr. rewrite SK in Hr.
  assert (Bx2 : base_val E' (Some 2%nat) = sp) by (cbn [base_val]; rewrite EA by lia; exact B2).
  assert (Bxc : base_val E' (Some 10%nat) = c) by (cbn [base_val]; rewrite EA by lia; exact B10).
  assert (Bxf : base_val E' (Some 11%nat) = f) by (cbn [base_val]; rewrite EA by lia; exact B11).
  unfold skel in Hr.
  destruct Hr as [Hq|[Hq|[Hq|[Hq|[]]]]]; injection Hq as Hb Hlo Hhi _ _; rewrite <- Hb in *; rewrite <- Hlo, <- Hhi in Ho;
    rewrite ?Bx2, ?Bxc, ?Bxf; cbn [base_val].
  - destruct ERRNO_LOW. repeat split; lia.
  - pose proof (NSW (c + o) ltac:(lia)). repeat split; lia.
  - pose proof (NSW (f + o) ltac:(lia)). repeat split; first [lia | intros _; reflexivity].
  - destruct (DLOW (o - FFGB_DECODER) ltac:(lia)) as [D1 D2]. replace (FFGB_DECODER + (o - FFGB_DECODER)) with o in D1, D2 by lia.
    repeat split; lia. }
(* memory below the ceiling, errno apart, is the entry memory while the write set is empty *)
assert (LOW : forall E S ms, FI API s0 E0 210 EVstk W0 Ex L A md E S ms -> forall a, 0 <= a < alloc_ceiling ->
  ~ (errno_addr B <= a < errno_addr B + 4) ->
  mbyte zsegs (ms_mem ms) a = mbyte zsegs mem a /\ (writable_at zsegs mem a <-> writable_at zsegs (ms_mem ms) a)).
{ intros E S ms (_ & _ & _ & Ho & _) a Ha He.
  apply (Ho a); [lia | unfold scratch_k; change (s_regs s0) with regs; fold sp; lia | exact (fun q => q) | exact (fun q => q)]. }
assert (PRES : forall E S ms (P : hstate -> Z -> Prop) n x, FI API s0 E0 210 EVstk W0 Ex L A md E S ms -> low_stable P n ->
  (x + n <= errno_addr B \/ errno_addr B + 4 <= x) -> P (HS L A mem md) x -> P (HS L A (ms_mem ms) md) x).
{ intros E S ms P n x HFI HP Hd H. apply (HP (HS L A mem md) (HS L A (ms_mem ms) md) x H Hd eq_refl eq_refl eq_refl).
  intros a Ha He. cbn [h_mem]. exact (proj1 (LOW E S ms HFI a Ha He)). }
(* the call state: return address, stack pointer, the callee's ABI precondition *)
assert (CALLST : forall E S ms raz stk', FI API s0 E0 210 EVstk W0 Ex L A md E S ms -> (forall n, (n < 210)%nat -> ew E n = ew E0 n) ->
  sr_get (ss_regs (bss S)) 1%bv = SLit raz -> sr_get (ss_regs (bss S)) 2%bv = SOff 2 (-80) -> sr_get (ss_regs (bss S)) 4%bv = SOff 4 0 ->
  ret_ok (Z_to_bv 64 raz) -> 0 <= stk' -> 80 + stk' <= EVstk ->
  getr (ms_regs ms) 1 = Z_to_bv 64 raz /\ spZ (ms_regs ms) = sp - 80 /\ call_pre_k B MR stk' L A (ms_regs ms) (ms_mem ms) md).
{ intros E S ms raz stk' HFI EA R1 R2 R4 Hrz Hs1 Hs2.
  pose proof HFI as (HS & _ & HMR' & _ & Hscr' & _).
  pose proof HS as ((HF & _) & _). pose proof (st_okF_regs_ok zsegs E _ ms HF) as R.
  change (sx_ss (bx_e S)) with (bss S) in R.
  assert (G1 : getr (ms_regs ms) 1%bv = Z_to_bv 64 raz) by (rewrite (R 1%bv), R1; reflexivity).
  assert (G2 : getr (ms_regs ms) 2%bv = Z_to_bv 64 (sp - 80)).
  { rewrite (R 2%bv), R2. cbn [sv_denot]. rewrite EA by lia.
    change (bv_unsigned (ew E0 2)) with (base_val E0 (Some 2%nat)). rewrite B2. reflexivity. }
  assert (Hspm : spZ (ms_regs ms) = sp - 80) by (unfold spZ; rewrite G2; apply U64e; lia).
  split; [exact G1|]. split; [exact Hspm|]. unfold call_pre_k. rewrite Hspm.
  refine (conj HMR' (conj HWF (conj Hbd (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))));
    [rewrite G1; exact Hrz | rewrite Zminus_mod, Hsp16; reflexivity | lia | lia | | | | ].
  - intros x Hx. apply Hscr'. unfold scratch_k. change (s_regs s0) with regs. fold sp. left. lia.
  - rewrite (R 4%bv), R4. rewrite denot_off0, EA by lia. unfold E0. rewrite h_ew_r by lia. exact Htp.
  - intros x Hx. apply Hscr'. unfold scratch_k. right. exact Hx.
  - intros Hf'. congruence. }
assert (SUB : forall (rg : bvmap 5 word) stk' x, spZ rg = sp - 80 -> 0 <= stk' -> 80 + stk' <= EVstk ->
  scratch_k B stk' rg x -> scratch_k B EVstk (s_regs s0) x).
{ intros rg stk' x Hs Hs1 Hs2 Hx. unfold scratch_k in Hx |- *. rewrite Hs in Hx. change (s_regs s0) with regs. fold sp. lia. }
assert (RSC : forall E' S (rg : bvmap 5 word) stk', (forall n, (n < 210)%nat -> ew E' n = ew E0 n) -> skB S = SKL ->
  spZ rg = sp - 80 -> 0 <= stk' -> 80 + stk' <= EVstk ->
  forall r o, In r (ss_mem (bss S)) -> r_lo r <= o < r_hi r -> ~ scratch_k B stk' rg (base_val E' (r_base r) + o)).
{ intros E' S rg stk' EA SK Hs Hs1 Hs2 r o Hr Ho. destruct (REGOUT E' S EA SK r o Hr Ho stk' Hs1 Hs2) as (_ & Q1 & Q2 & _).
  unfold scratch_k. rewrite Hs. tauto. }
(* ===== the tail: av_frame_unref and the return, with the write set widened to the frame ===== *)
assert (SK3 : skB L3 = SKL) by (vm_compute; reflexivity).
assert (TAIL : forall E7 ms7, FI API s0 E0 210 EVstk W0 Ex L A md E7 L3 ms7 -> (forall n, (n < 210)%nat -> ew E7 n = ew E0 n) ->
  SR zsegs (mkCfg ms7 md) (fc_out (to_fc API SE) s0 (c, f, w, ht))).
{ intros E7 ms7 HFI7 EA7.
  destruct (CALLST E7 L3 ms7 (FG + 800) FUstk HFI7 EA7 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
    ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) S3 S6) as (G7 & Hspm7 & Hcp7).
  pose proof HFI7 as (HS7 & _). pose proof HS7 as ((HF7 & _) & _). pose proof (st_okF_regs_ok zsegs E7 _ ms7 HF7) as R7.
  assert (FW7 : forall x, W1 x -> writable_at zsegs (ms_mem ms7) x).
  { intros x Hx. unfold W1 in Hx. apply (proj2 (LOW E7 L3 ms7 HFI7 x ltac:(lia) (NSW x (or_intror Hx)))).
    replace x with (f + (x - f)) by lia. apply Hfw. lia. }
  pose proof (FI_widen API s0 E0 210 EVstk Ex W0 W1 L A md E7 L3 ms7 HFI7 (fun x (q : W0 x) => False_ind _ q) FW7) as HFI7w.
  assert (FNS : forall x, f <= x < f + 424 -> ~ scratch_k B FUstk (ms_regs ms7) x).
  { intros x Hx. unfold scratch_k. rewrite Hspm7. intros [Hs|Hs]; [lia | exact (NSW x (or_intror Hx) Hs)]. }
  assert (Bx7 : base_val E7 (Some 11%nat) = f) by (cbn [base_val]; rewrite EA7 by lia; exact B11).
  apply (FI_call API s0 E0 210 EVstk W1 Ex Wrange1 (S_frame_unref_nobuf FUstk FUpre) FFGB_FRAME_UNREF f L A md E7 L3 ms7 (FG + 800)
    456%nat cs3 [] [] _ FU); cbn [sc_stk sc_a sc_pre sc_fp sc_ret sc_exit S_frame_unref_nobuf].
  - intros ? ? ? [].
  - exact HFI7w.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - lia.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - exact G7.
  - exact Hcp7.
  - intros i v Hn Hi. destruct i as [|i]; [cbn [nth_error] in Hn; injection Hn as <- | destruct i; discriminate Hn].
    match goal with |- getr _ ?r = _ => rewrite (R7 r) end.
    replace (sr_get _ _) with (SOff 11 0) by (vm_compute; reflexivity). rewrite denot_off0, EA7 by lia. exact W11.
  - split; [exact (PRES E7 L3 ms7 FUpre 424 f HFI7 FU_st Dfe Hfu)|]. split; [lia|]. split; [lia|].
    intros i Hi. cbn [h_mem h_L h_A]. split; [apply FW7; unfold W1; lia | exact (proj2 (Hfw i Hi))].
  - exact FNS.
  - intros x Hx. exact (SUB (ms_regs ms7) FUstk x Hspm7 S3 S6 Hx).
  - intros L2 A2 regs8 mem8 md2 h8' HMR8 OL OA Omd Om Hrt.
    destruct Hrt as ((SL & SA & Smd & Smem) & (Hdf & Hd96) & Wz). cbn [h_L h_A h_md h_mem] in SL, SA, Smd, Smem.
    assert (T : forall x, 0 <= x < 2 ^ 64 -> ~ scratch_k B FUstk (ms_regs ms7) x -> ~ (f <= x < f + 424) ->
      mbyte zsegs mem8 x = mbyte zsegs (ms_mem ms7) x /\ (writable_at zsegs (ms_mem ms7) x <-> writable_at zsegs mem8 x)).
    { intros x Hx Hn Hc. destruct (Om x Hx Hn) as [O1 O2]. destruct (Smem x Hx Hc) as [S3' S4']. split; [congruence|]. rewrite S4'. exact O2. }
    exists (fun _ => Z_to_bv 64 0). split; [|split; [|split]].
    + intros x Hx Hn Hw' Hex. split; [exact Hex|]. apply Smem; [exact Hx | exact Hw'].
    + intros x Hx Hn. assert (Hr : 0 <= x < 2 ^ 64) by (apply Wrange1; exact Hx).
      destruct (zdec_e f x (f + 424)) as [Hi|Hi]; [replace x with (f + (x - f)) by lia; apply Wz; lia|].
      apply (proj1 (proj2 (Smem x Hr Hi))). pose proof HFI7w as (_ & _ & _ & _ & Hscr7 & HW7 & _).
      destruct Hx as [Hx|Hx]; [exact (Hscr7 x Hx) | exact (HW7 x Hx)].
    + set (E8 := env_post E7 456 regs8 (fun _ => Z_to_bv 64 0)).
      assert (CB : combine (map skel (ss_mem (bss L3))) cs3 = [((Some 2%nat, -80, 0, -80, 0), ([], []));
          ((Some 10%nat, 12, 800, 12, 12), ([], [])); ((Some 11%nat, 0, 424, 0, 0), ([(0, 424)], fd_chunks));
          ((None, FFGB_DECODER, FFGB_DECODER + 192, FFGB_DECODER, FFGB_DECODER), ([], []))]) by (vm_compute; reflexivity).
      assert (CS' : forall r dr ad, In (r, (dr, ad)) (combine (ss_mem (bss L3)) cs3) ->
        In ((r_base r, r_lo r, r_hi r, r_wlo r, r_whi r), (dr, ad)) (combine (map skel (ss_mem (bss L3))) cs3))
        by (intros r dr ad H; exact (in_combine_skel _ _ r _ H)).
      unfold reentry_obl. split; [|split; [|split; [|split; [|split; [|split]]]]].
      * intros r dr ad Hin o Ho Hd. pose proof (in_combine_l _ _ _ _ Hin) as Hr.
        destruct (REGOUT E7 L3 EA7 SK3 r o Hr Ho FUstk S3 S6) as (Q0 & Q1 & Q2 & Q3).
        assert (Hns' : ~ scratch_k B FUstk (ms_regs ms7) (base_val E7 (r_base r) + o)) by (unfold scratch_k; rewrite Hspm7; tauto).
        pose proof (CS' r dr ad Hin) as Hq. rewrite CB in Hq.
        destruct Hq as [Hq|[Hq|[Hq|[Hq|[]]]]]; injection Hq as Hb Hlo Hhi _ _ Hdr _;
          try (apply T; [exact Q0 | exact Hns' | intros Hc; specialize (Q3 Hc); rewrite <- Hb in Q3; discriminate Q3]).
        exfalso. rewrite <- Hdr in Hd. rewrite <- Hlo, <- Hhi in Ho. cbn in Hd.
        assert (Hx : (0 <=? o) && (o <? 424) = true) by (apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
        rewrite Hx in Hd. discriminate.
      * intros r dr ad Hin o Ho Hd. pose proof (CS' r dr ad Hin) as Hq. rewrite CB in Hq.
        destruct Hq as [Hq|[Hq|[Hq|[Hq|[]]]]]; injection Hq as _ _ _ Hwl Hwh Hdr _; rewrite <- Hdr in Hd; try discriminate Hd.
        rewrite <- Hwl, <- Hwh in Ho. lia.
      * intros r dr ad Hin. pose proof (CS' r dr ad Hin) as Hq. rewrite CB in Hq.
        destruct Hq as [Hq|[Hq|[Hq|[Hq|[]]]]]; injection Hq as Hb _ _ _ _ _ Had; rewrite <- Had; try exact (Forall_nil _).
        rewrite <- Hb, Bx7. fold E8.
        change fd_chunks with (fdef_chunks ++ [mkChunk 96 (CVal 8 (SOff 11 0))]). apply Forall_app. split.
        -- rewrite Forall_forall. intros ch Hch. destruct (fdef_lit ch Hch) as (Hl & Ho1 & Ho2).
           pose proof (Hdf E8) as Hall. rewrite Forall_forall in Hall.
           apply (chunk_ok_move E8 E8 (h_mem h8') mem8 f ch Hl); [|exact (Hall ch Hch)].
           intros i Hi. symmetry. exact (proj1 (Om (f + c_off ch + i) ltac:(lia) (FNS (f + c_off ch + i) ltac:(lia)))).
        -- constructor; [|constructor]. apply (chunk8_ok E8 mem8 f 96 11 f); [lia | |].
           ++ unfold E8. rewrite (proj1 (env_post_agree E7 456 regs8 (fun _ => Z_to_bv 64 0)) 11%nat ltac:(lia)). rewrite EA7 by lia. exact W11.
           ++ intros k Hk. rewrite <- (proj1 (Om (f + 96 + Z.of_nat k) ltac:(lia) (FNS (f + 96 + Z.of_nat k) ltac:(lia)))). exact (Hd96 k Hk).
      * constructor.
      * exact I.
      * intros r y _ [].
      * exact I.
    + intros ms9 HFI9. subst L2 A2 md2. rewrite SL, SA, Smd in HFI9. rewrite Smd.
      set (E8 := env_post E7 456 regs8 (fun _ => Z_to_bv 64 0)) in *.
      assert (EA8 : forall n, (n < 210)%nat -> ew E8 n = ew E0 n)
        by (intros n Hn; unfold E8; rewrite (proj1 (env_post_agree E7 456 regs8 _) n ltac:(lia)); apply EA7; exact Hn).
      change (post_bx L3 (FG + 800) 456 cs3 [] []) with P4 in HFI9.
      pose proof HFI9 as (_ & _ & HMR9 & _).
      apply (FI_seg API AX gbtbl gbtbl_ok_z s0 E0 210 EVstk W1 Ex Wdec1 Wrange1 L A md E8 P4 ms9 L4 300 [FG + 844] 6 _ HFI9 l4_eq
        ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
      * intros a Ha. apply WINS. exact (WIN E8 P4 a EA8 ltac:(vm_compute; reflexivity) Ha).
      * intros a Ha. apply (WINO (ms_mem ms9) HMR9). exact (WIN E8 P4 a EA8 ltac:(vm_compute; reflexivity) Ha).
      * exact Hh0.
      * exact Hlz.
      * intros E9 ms10 HFI10 HA10.
        assert (EA10 : forall n, (n < 210)%nat -> ew E9 n = ew E0 n)
          by (intros n Hn; rewrite (proj1 HA10 n ltac:(vm_compute; lia)); apply EA8; exact Hn).
        apply (FI_ret API gbtbl gbtbl_ok_z s0 E0 210 EVstk W1 Ex L A md E9 L4 ms10 _ HFI10 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
        -- replace (sr_get (ss_regs (bss L4)) 1%bv) with (SOff 1 0) by (vm_compute; reflexivity).
           rewrite denot_off0, EA10 by lia. unfold E0. rewrite h_ew_r by lia. reflexivity.
        -- exact Hret.
        -- intros r Hr. unfold callee_saved in Hr.
           assert (Hn : exists n : nat, r = Z.of_nat n /\ (n < 32)%nat) by (exists (Z.to_nat r); lia).
           destruct Hn as (n & -> & Hn).
           assert (Hv : sr_get (ss_regs (bss L4)) (Z_to_bv 5 (Z.of_nat n)) = SOff n 0).
           { assert (Hc : n = 2%nat \/ n = 3%nat \/ n = 4%nat \/ n = 8%nat \/ n = 9%nat \/ (18 <= n <= 27)%nat) by lia.
             destruct Hc as [->|[->|[->|[->|[->|Hc]]]]]; try (vm_compute; reflexivity).
             do 18 (destruct n as [|n]; [lia|]). do 10 (destruct n as [|n]; [vm_compute; reflexivity|]). lia. }
           rewrite Hv, denot_off0, EA10 by lia. unfold E0. apply h_ew_r. exact Hn.
        -- exact Hh0.
        -- exact Hlz.
        -- intros s' SL' SA' Smd' Smem' Sregs' Hstd Hscr' HW' Hout'.
           pose proof HFI10 as (HS10 & _). pose proof HS10 as ((HF10 & _) & _).
           pose proof HF10 as (_ & _ & _ & _ & _ & _ & _ & HM10 & _).
           pose proof (st_okF_regs_ok zsegs E9 _ ms10 HF10) as R10.
           set (memF := ms_mem ms10) in *.
           assert (Bf : base_val E9 (Some 11%nat) = f) by (cbn [base_val]; rewrite EA10 by lia; exact B11).
           set (rf := nth 2 (ss_mem (bss L4)) efr).
           assert (Hrf : In rf (ss_mem (bss L4))) by (apply nth_In; vm_compute; lia).
           assert (Prf : r_base rf = Some 11%nat /\ r_chunks rf = fd_chunks) by (vm_compute; split; reflexivity).
           destruct (mem_ok_region zsegs E9 memF _ rf HM10 Hrf) as (_ & _ & _ & Hcf).
           destruct Prf as (Pb & Pc). rewrite Pb, Pc, Bf in Hcf.
           change fd_chunks with (fdef_chunks ++ [mkChunk 96 (CVal 8 (SOff 11 0))]) in Hcf.
           apply Forall_app in Hcf as [Hc1 Hc2]. pose proof (Forall_inv Hc2) as C96.
           set (eA := errno_addr B).
           set (hF := HS L A (mmerge (sp - EVstk) sp mem (mmerge eA (eA + 4) mem memF)) md).
           assert (HPS : forall y, W1 y -> mmerge (sp - EVstk) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 y) = memF (Z_to_bv 64 y)).
           { intros y Hy. unfold W1 in Hy. assert (Hy' : 0 <= y < 2 ^ 64) by lia.
             rewrite mmerge_out by (rewrite U64e by exact Hy'; lia).
             apply mmerge_out. rewrite U64e by exact Hy'. exact (NSW y (or_intror Hy)). }
           assert (HPB : forall y, W1 y -> mbyte zsegs (h_mem hF) y = mbyte zsegs memF y)
             by (intros y Hy; unfold mbyte; cbn [h_mem hF]; rewrite HPS by exact Hy; reflexivity).
           exists s'. left. split; [reflexivity|].
           split; [exact Hstd|]. split; [exact Hscr'|].
           exists hF. split.
           ++ split; [rewrite SL'; reflexivity|]. split; [rewrite SA'; reflexivity|]. split; [rewrite Smd'; reflexivity|].
              intros a Ha Hn. unfold scratch_k in Hn. cbn [s_regs s0 sc_stk S_ffgb_einval set_a] in Hn. fold sp in Hn.
              assert (Q : mmerge (sp - EVstk) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 a) = memF (Z_to_bv 64 a)).
              { rewrite mmerge_out by (rewrite U64e by exact Ha; lia). apply mmerge_out. rewrite U64e by exact Ha. unfold eA. lia. }
              rewrite Smem'. destruct (mb_eq' memF _ a Q) as [Q1 Q2]. cbn [h_mem hF]. split; [exact Q1 | tauto].
           ++ cbn [sc_ret S_ffgb_einval set_a]. split; [|split; [|split]].
              ** rewrite Sregs'. rewrite (R10 10%bv).
                 replace (sr_get (ss_regs (sx_ss (bx_e L4))) 10%bv) with (SLit 18446744073709551594) by (vm_compute; reflexivity).
                 vm_compute. reflexivity.
              ** split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. cbn [h_mem hF hs s0 s_mem].
                 intros a Ha Hn. destruct (zdec_e (sp - EVstk) a sp) as [Wq|Wq].
                 { apply mb_eq'. apply mmerge_in. rewrite U64e by exact Ha. exact Wq. }
                 destruct (zdec_e eA a (eA + 4)) as [Er|Er].
                 { apply mb_eq'. rewrite mmerge_out by (rewrite U64e by exact Ha; exact Wq). apply mmerge_in. rewrite U64e by exact Ha. exact Er. }
                 assert (Q : mmerge (sp - EVstk) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 a) = memF (Z_to_bv 64 a)).
                 { rewrite mmerge_out by (rewrite U64e by exact Ha; exact Wq). apply mmerge_out. rewrite U64e by exact Ha. exact Er. }
                 destruct (mb_eq' memF _ _ Q) as [Q1 Q2].
                 destruct (Hout' a Ha ltac:(unfold scratch_k; change (s_regs s0) with regs; fold sp; unfold eA in Er; lia) Hn ltac:(unfold Ex; tauto)) as [Q3 Q4].
                 rewrite Smem' in Q3, Q4. cbn [s_mem s0] in Q3, Q4. split; [congruence|]. rewrite Q4. exact Q2.
              ** split.
                 --- intros E. rewrite Forall_forall. intros ch Hch. destruct (fdef_lit ch Hch) as (Hl & O1 & O2).
                     rewrite Forall_forall in Hc1.
                     apply (chunk_ok_move E9 E memF (h_mem hF) f ch Hl); [|exact (Hc1 ch Hch)].
                     intros i Hi. apply HPB. unfold W1. lia.
                 --- pose proof (chunk_fld8 E9 memF f 96 (SOff 11 0) f ltac:(lia) ltac:(rewrite denot_off0, EA10 by lia; exact W11) C96) as F.
                     unfold h8, fld8, word_mem. intros k Hk. rewrite HPB by (unfold W1; lia). exact (F k Hk).
              ** intros i Hi. unfold writable_at, wview. cbn [h_mem hF]. rewrite HPS by (unfold W1; lia).
                 pose proof (HW' (f + i) ltac:(unfold W1; lia)) as Hw'. rewrite Smem' in Hw'. exact Hw'. }
(* ===== segment 1: entry to the av_image_check_size2 call ===== *)
apply (FI_seg API AX gbtbl gbtbl_ok_z s0 E0 210 EVstk W0 Ex Wdec0 Wrange0 L A md E0 e_inv ms0 L0 300 [FFGB_CHECK_SIZE2] 6 _ HFI0 l0_eq
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
- intros a Ha. apply WINS. exact (WIN E0 e_inv a ltac:(reflexivity) ltac:(vm_compute; reflexivity) Ha).
- intros a Ha. apply (WINO mem HMR). exact (WIN E0 e_inv a ltac:(reflexivity) ltac:(vm_compute; reflexivity) Ha).
- exact Hh0.
- exact Hlz.
- intros E1 ms1 HFI1 HA1.
  assert (EA1 : forall n, (n < 210)%nat -> ew E1 n = ew E0 n) by exact (proj1 HA1).
  destruct (CALLST E1 L0 ms1 (FG + 140) CSstk HFI1 EA1 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
    ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) S1 S4) as (G1 & Hspm1 & Hcp1).
  pose proof HFI1 as (HS1 & _). pose proof HS1 as ((HF1 & _) & _). pose proof (st_okF_regs_ok zsegs E1 _ ms1 HF1) as R1.
  assert (U200 : u E1 200 = w) by (unfold u; rewrite EA1 by lia; rewrite X200; apply U64e; lia).
  apply (FI_call_same API s0 E0 210 EVstk W0 Ex Wrange0 (S_check_size2_neg CSstk CSpre) FFGB_CHECK_SIZE2 (ffalign8 w, ht, maxp, c)
    L A md E1 L0 ms1 (FG + 140) 264%nat cs0 _ CS); cbn [sc_stk sc_a sc_pre sc_fp sc_ret sc_exit S_check_size2_neg].
  + intros ? ? ? [].
  + intros h h' r (_ & H). exact H.
  + exact HFI1.
  + vm_compute. reflexivity.
  + vm_compute. reflexivity.
  + vm_compute. reflexivity.
  + lia.
  + vm_compute. reflexivity.
  + vm_compute. reflexivity.
  + exact G1.
  + exact Hcp1.
  + intros i v Hn Hi. destruct i as [|[|[|[|[|[|i]]]]]]; cbn [nth_error] in Hn; [| | | | | | destruct i; discriminate Hn];
      injection Hn as <-; match goal with |- getr _ ?r = _ => rewrite (R1 r) end.
    * replace (sr_get _ _) with (SAlu ALU_AND (SOff 200 7) (SLit 2147483640)) by (vm_compute; reflexivity).
      rewrite zdenw_ok. f_equal. exact (ev_ffalign E1 w U200 Hw).
    * replace (sr_get _ _) with (SOff 201 0) by (vm_compute; reflexivity). rewrite denot_off0, EA1 by lia. exact X201.
    * replace (sr_get _ _) with (SOff 202 0) by (vm_compute; reflexivity). rewrite denot_off0, EA1 by lia. exact X202.
    * replace (sr_get _ _) with (SLit 18446744073709551615) by (vm_compute; reflexivity). reflexivity.
    * replace (sr_get _ _) with (SLit 0) by (vm_compute; reflexivity). reflexivity.
    * replace (sr_get _ _) with (SOff 10 0) by (vm_compute; reflexivity). rewrite denot_off0, EA1 by lia. exact W10.
  + pose proof (ffalign8_range w ltac:(lia)). split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Hns|]. split.
    * exact (PRES E1 L0 ms1 (fun h (_ : Z) => RO h) 800 c HFI1 (RO_stable 800) Dce Hro).
    * exact (PRES E1 L0 ms1 CSpre 800 c HFI1 CS_st Dce Hcs).
  + intros x [].
  + intros x Hx. exact (SUB (ms_regs ms1) CSstk x Hspm1 S1 S4 Hx).
  + exact (RSC E1 L0 (ms_regs ms1) CSstk EA1 ltac:(vm_compute; reflexivity) Hspm1 S1 S4).
  + intros regs2 h2 ms2 (Hneg & _) HFI2.
    set (E2 := env_post E1 264 regs2 (fun _ => Z_to_bv 64 0)) in *.
    assert (EA2 : forall n, (n < 210)%nat -> ew E2 n = ew E0 n)
      by (intros n Hn; unfold E2; rewrite (proj1 (env_post_agree E1 264 regs2 _) n ltac:(lia)); apply EA1; exact Hn).
    change (post_bx L0 (FG + 140) 264 cs0 [] []) with P1 in HFI2.
    apply (FI_add_cond API s0 E0 210 EVstk W0 Ex L A md E2 P1 ms2 BC_LT (SOff 274 0) (SLit 0)) in HFI2.
    2:{ rewrite denot_off0. change 274%nat with (264 + 10)%nat. unfold E2. rewrite env_post_reg by lia.
        cbn [branch_taken]. unfold bv_lts. apply Z.ltb_lt. exact Hneg. }
    change (add_condB P1 (mkAC BC_LT (SOff 274 0) (SLit 0))) with P1c in HFI2.
    pose proof HFI2 as (_ & _ & HMR2 & _).
    (* ===== segment 2: to the first av_log call ===== *)
    apply (FI_seg API AX gbtbl gbtbl_ok_z s0 E0 210 EVstk W0 Ex Wdec0 Wrange0 L A md E2 P1c ms2 L1 300 [AV_LOG] 6 _ HFI2 l1_eq
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
    * intros a Ha. apply WINS. exact (WIN E2 P1c a EA2 ltac:(vm_compute; reflexivity) Ha).
    * intros a Ha. apply (WINO (ms_mem ms2) HMR2). exact (WIN E2 P1c a EA2 ltac:(vm_compute; reflexivity) Ha).
    * exact Hh0.
    * exact Hlz.
    * intros E3 ms3 HFI3 HA3.
      assert (EA3 : forall n, (n < 210)%nat -> ew E3 n = ew E0 n)
        by (intros n Hn; rewrite (proj1 HA3 n ltac:(vm_compute; lia)); apply EA2; exact Hn).
      destruct (CALLST E3 L1 ms3 (FG + 244) LOGstk HFI3 EA3 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
        ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) S2 S5) as (G3 & Hspm3 & Hcp3).
      pose proof HFI3 as (HS3 & _). pose proof HS3 as ((HF3 & _) & _). pose proof (st_okF_regs_ok zsegs E3 _ ms3 HF3) as R3.
      apply (FI_call_same API s0 E0 210 EVstk W0 Ex Wrange0 (@S_av_log native_image_ctx LOGstk LOGpre) AV_LOG (c, 16, FFGB_FMT_INVALID)
        L A md E3 L1 ms3 (FG + 244) 328%nat cs0 _ LOG); cbn [sc_stk sc_a sc_pre sc_fp sc_ret sc_exit S_av_log].
      -- intros ? ? ? [].
      -- intros h h' r H. exact H.
      -- exact HFI3.
      -- vm_compute. reflexivity.
      -- vm_compute. reflexivity.
      -- vm_compute. reflexivity.
      -- lia.
      -- vm_compute. reflexivity.
      -- vm_compute. reflexivity.
      -- exact G3.
      -- exact Hcp3.
      -- intros i v Hn Hi. destruct i as [|[|[|i]]]; cbn [nth_error] in Hn; [| | | destruct i; discriminate Hn];
         injection Hn as <-; match goal with |- getr _ ?r = _ => rewrite (R3 r) end.
         ++ replace (sr_get _ _) with (SOff 10 0) by (vm_compute; reflexivity). rewrite denot_off0, EA3 by lia. exact W10.
         ++ replace (sr_get _ _) with (SLit 16) by (vm_compute; reflexivity). reflexivity.
         ++ replace (sr_get _ _) with (SLit FFGB_FMT_INVALID) by (vm_compute; reflexivity). reflexivity.
      -- split; [|reflexivity]. exact (PRES E3 L1 ms3 LOGpre 800 c HFI3 LOG_st Dce Hlog).
      -- intros x [].
      -- intros x Hx. exact (SUB (ms_regs ms3) LOGstk x Hspm3 S2 S5 Hx).
      -- exact (RSC E3 L1 (ms_regs ms3) LOGstk EA3 ltac:(vm_compute; reflexivity) Hspm3 S2 S5).
      -- intros regs4 h4' ms4 _ HFI4.
         set (E4 := env_post E3 328 regs4 (fun _ => Z_to_bv 64 0)) in *.
         assert (EA4 : forall n, (n < 210)%nat -> ew E4 n = ew E0 n)
           by (intros n Hn; unfold E4; rewrite (proj1 (env_post_agree E3 328 regs4 _) n ltac:(lia)); apply EA3; exact Hn).
         change (post_bx L1 (FG + 244) 328 cs0 [] []) with P2 in HFI4.
         pose proof HFI4 as (_ & _ & HMR4 & _).
         (* ===== segment 3: to the second av_log call ===== *)
         apply (FI_seg API AX gbtbl gbtbl_ok_z s0 E0 210 EVstk W0 Ex Wdec0 Wrange0 L A md E4 P2 ms4 L2 300 [AV_LOG] 6 _ HFI4 l2_eq
           ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
         ++ intros a Ha. apply WINS. exact (WIN E4 P2 a EA4 ltac:(vm_compute; reflexivity) Ha).
         ++ intros a Ha. apply (WINO (ms_mem ms4) HMR4). exact (WIN E4 P2 a EA4 ltac:(vm_compute; reflexivity) Ha).
         ++ exact Hh0.
         ++ exact Hlz.
         ++ intros E5 ms5 HFI5 HA5.
            assert (EA5 : forall n, (n < 210)%nat -> ew E5 n = ew E0 n)
              by (intros n Hn; rewrite (proj1 HA5 n ltac:(vm_compute; lia)); apply EA4; exact Hn).
            destruct (CALLST E5 L2 ms5 (FG + 792) LOGstk HFI5 EA5 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
              ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) S2 S5) as (G5 & Hspm5 & Hcp5).
            pose proof HFI5 as (HS5 & _). pose proof HS5 as ((HF5 & _) & _). pose proof (st_okF_regs_ok zsegs E5 _ ms5 HF5) as R5.
            apply (FI_call_same API s0 E0 210 EVstk W0 Ex Wrange0 (@S_av_log native_image_ctx LOGstk LOGpre) AV_LOG (c, 16, FFGB_FMT_FAILED)
              L A md E5 L2 ms5 (FG + 792) 392%nat cs0 _ LOG); cbn [sc_stk sc_a sc_pre sc_fp sc_ret sc_exit S_av_log].
            ** intros ? ? ? [].
            ** intros h h' r H. exact H.
            ** exact HFI5.
            ** vm_compute. reflexivity.
            ** vm_compute. reflexivity.
            ** vm_compute. reflexivity.
            ** lia.
            ** vm_compute. reflexivity.
            ** vm_compute. reflexivity.
            ** exact G5.
            ** exact Hcp5.
            ** intros i v Hn Hi. destruct i as [|[|[|i]]]; cbn [nth_error] in Hn; [| | | destruct i; discriminate Hn];
              injection Hn as <-; match goal with |- getr _ ?r = _ => rewrite (R5 r) end.
               --- replace (sr_get _ _) with (SOff 10 0) by (vm_compute; reflexivity). rewrite denot_off0, EA5 by lia. exact W10.
               --- replace (sr_get _ _) with (SLit 16) by (vm_compute; reflexivity). reflexivity.
               --- replace (sr_get _ _) with (SLit FFGB_FMT_FAILED) by (vm_compute; reflexivity). reflexivity.
            ** split; [|reflexivity]. exact (PRES E5 L2 ms5 LOGpre 800 c HFI5 LOG_st Dce Hlog).
            ** intros x [].
            ** intros x Hx. exact (SUB (ms_regs ms5) LOGstk x Hspm5 S2 S5 Hx).
            ** exact (RSC E5 L2 (ms_regs ms5) LOGstk EA5 ltac:(vm_compute; reflexivity) Hspm5 S2 S5).
            ** intros regs6 h6' ms6 _ HFI6.
               set (E6 := env_post E5 392 regs6 (fun _ => Z_to_bv 64 0)) in *.
               assert (EA6 : forall n, (n < 210)%nat -> ew E6 n = ew E0 n)
                 by (intros n Hn; unfold E6; rewrite (proj1 (env_post_agree E5 392 regs6 _) n ltac:(lia)); apply EA5; exact Hn).
               change (post_bx L2 (FG + 792) 392 cs0 [] []) with P3 in HFI6.
               pose proof HFI6 as (_ & _ & HMR6 & _).
               (* ===== segment 4: to the av_frame_unref call ===== *)
               apply (FI_seg API AX gbtbl gbtbl_ok_z s0 E0 210 EVstk W0 Ex Wdec0 Wrange0 L A md E6 P3 ms6 L3 300 [FFGB_FRAME_UNREF] 6 _ HFI6 l3_eq
                 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
               --- intros a Ha. apply WINS. exact (WIN E6 P3 a EA6 ltac:(vm_compute; reflexivity) Ha).
               --- intros a Ha. apply (WINO (ms_mem ms6) HMR6). exact (WIN E6 P3 a EA6 ltac:(vm_compute; reflexivity) Ha).
               --- exact Hh0.
               --- exact Hlz.
               --- intros E7 ms7 HFI7 HA7.
                   assert (EA7 : forall n, (n < 210)%nat -> ew E7 n = ew E0 n)
                     by (intros n Hn; rewrite (proj1 HA7 n ltac:(vm_compute; lia)); apply EA6; exact Hn).
                   exact (TAIL E7 ms7 HFI7 EA7).
Qed.

(* at fl = 0 the generalised contract is the inherited one, and the old theorem is recovered *)
Lemma einval_fl_zero : set_a (a3 0) (S_ffgb_einval CSpre FUpre EVstk LOGpre) = S_ffgb_einval CSpre FUpre EVstk LOGpre.
Proof. reflexivity. Qed.
End c.

(* ---------- the EINVAL leg at the set's public contract form, for any call flags ---------- *)
Section evfl. Context {rc : RunCeil}.
Variables (CSpre LOGpre FUpre : hstate -> Z -> Prop) (EVstk : Z).
Variables (rowY rowC : Z -> Z) (GBok' : hstate -> Z * Z -> hstate -> gbx -> Prop).
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.
Variables (CSstk LOGstk FUstk : Z).
Hypothesis CS : s_holds API (S_check_size2_neg CSstk CSpre) FFGB_CHECK_SIZE2.
Hypothesis LOG : s_holds API (@S_av_log native_image_ctx LOGstk LOGpre) AV_LOG.
Hypothesis FU : s_holds API (S_frame_unref_nobuf FUstk FUpre) FFGB_FRAME_UNREF.
Hypothesis CS_st : low_stable CSpre 800.
Hypothesis LOG_st : low_stable LOGpre 800.
Hypothesis FU_st : low_stable FUpre 424.
Hypothesis STK : 0 <= CSstk /\ 0 <= LOGstk /\ 0 <= FUstk /\ 80 + CSstk <= EVstk /\ 80 + LOGstk <= EVstk /\ 80 + FUstk <= EVstk.

Theorem ffgb_einval_flP : forall fl,
  s_holds API (S_ff_get_buffer_nr_flP fl rowY rowC EVstk (GBpre_ev3 CSpre LOGpre FUpre EVstk) GBok') FF_GET_BUFFER.
Proof.
intros fl.
pose proof (ffgb_einval_fl_holds API AX ERRNO_LOW CSstk LOGstk FUstk EVstk CSpre LOGpre FUpre fl CS LOG FU CS_st LOG_st FU_st STK) as H0.
pose proof (s_holds_map API gmod (set_a (a3 fl) (S_ffgb_einval CSpre FUpre EVstk LOGpre)) FF_GET_BUFFER H0) as H.
pose proof YM05.alloc_ceiling_val as ACV.
apply (s_holds_conseq_wf API ERRNO_LOW _ _ FF_GET_BUFFER H).
- intros [[[c f] w] ht]. reflexivity.
- cbn [sc_stk S_map set_a S_ffgb_einval S_ff_get_buffer_nr_flP S_ff_get_buffer_flP]. lia.
- intros h a x [].
- intros h [[[c f] w] ht] ((_ & _ & _ & Hg) & Hw & Hh & _). exact (proj1 (Hg _ _ (mod32 w) (mod32 ht) (h4_mod _ _ _ Hw) (h4_mod _ _ _ Hh))).
- intros h [[[c f] w] ht] h' r ((Hc0 & Hc1 & _ & Hg) & Hw & Hh & _) HWF Hbd HMR Hr.
  destruct (Hg _ _ (mod32 w) (mod32 ht) (h4_mod _ _ _ Hw) (h4_mod _ _ _ Hh)) as (Hp & Hd).
  cbn [sc_ret S_map gmod set_a S_ffgb_einval S_ff_get_buffer_nr_flP S_ff_get_buffer_flP] in Hr |- *. destruct Hr as (Hr & (SL & SA & Smd & Sm) & Hd' & Hwr).
  cbn [sc_pre S_ffgb_einval] in Hp.
  destruct Hp as (_ & _ & _ & Hf0 & Hf1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (pF & nF & HinF & HF1 & HF2)).
  destruct (mr_model B MR LAWS _ _ _ _ HMR) as (_ & Hlz & Hmt).
  assert (HS0 : hsame (GBfp_e2 (c, f)) h h').
  { split; [exact SL|]. split; [exact SA|]. split; [exact Smd|]. intros a Ha Hfp.
    destruct (zdec_e f a (f + 424)) as [Hi|Hi]; [|exact (Sm a Ha Hi)].
    assert (Hnf : ~ (120 <= a - f < 124) /\ ~ (276 <= a - f < 280)).
    { split; intros Q; apply Hfp; left; [exists 120, 4 | exists 276, 4]; (split; [unfold FRAME_W2, FRAME_W; cbn; tauto | lia]). }
    replace a with (f + (a - f)) by lia. split; [exact (dflt_same_x (mkEnv (fun _ => Z_to_bv 64 0) (fun _ => [])) h h' f Hd Hd' (a - f) ltac:(lia) (proj1 Hnf) (proj2 Hnf))|].
    split; intros _; [replace a with (f + (a - f)) by lia; apply Hwr; lia|].
    destruct (mr_blocks B MR LAWS _ _ _ _ pF nF (f + (a - f) - ptr_addr (h_L h) pF) HMR HinF ltac:(lia)) as ([bb Hb] & _).
    replace (ptr_addr (h_L h) pF + (f + (a - f) - ptr_addr (h_L h) pF)) with (f + (a - f)) in Hb by lia.
    unfold writable_at, wview. rewrite Hb. discriminate. }
  destruct HS0 as (SL0 & SA0 & Smd0 & Sm0).
  split.
  { split; [rewrite SA0; exact HWF|]. split; [rewrite SA0; exact Hbd|]. split; [intros p n _ _; rewrite SL0; reflexivity|]. split; [|split].
    - exists (m_vmmaps (h_md h)). rewrite Smd0. destruct (h_md h) as [fd [maps lazy mat] io fs proc lim tm].
      cbn in Hlz, Hmt |- *. subst. reflexivity.
    - intros a Ha _ _ _ Hfp. apply Sm0; [destruct Ha as [Ha|Ha]; [lia | pose proof (CallKit.img_rng a Ha); lia] | exact Hfp].
    - intros p n i Hin _ Hi Hfp. destruct (mr_blocks_range B MR LAWS _ _ _ _ p n HMR Hin) as [P1 P2].
      exact (proj1 (Sm0 (ptr_addr (h_L h) p + i) ltac:(lia) Hfp)). }
  split; [intros b Hb; rewrite SA0; exact Hb|].
  left. split; [lia|]. split.
  + split; [split; [left; exact Hr | intros b Hb; rewrite SA0 in Hb; exact Hb]|].
    exact (dflt_fields (mkEnv (fun _ => Z_to_bv 64 0) (fun _ => [])) h' f Hd' Hf0 Hf1).
  + split.
    * split; [exact SL0|]. split; [exact SA0|]. split; [exact Smd0|]. intros a Ha Hfp. exact (Sm0 a Ha Hfp).
    * intros a Ha Hw'. destruct (zdec_e f a (f + 424)) as [Hi|Hi]; [replace a with (f + (a - f)) by lia; apply Hwr; lia|].
      exact (proj1 (proj2 (Sm a Ha Hi)) Hw').
- intros h a h' x [].
- intros h [[[c f] w] ht] h' r x ((_ & _ & _ & Hg) & Hw4 & Hh4 & _) Hr _ _ Hx _ Hw. cbn [sc_ret S_map gmod set_a S_ffgb_einval] in Hr.
  destruct (Hg _ _ (mod32 w) (mod32 ht) (h4_mod _ _ _ Hw4) (h4_mod _ _ _ Hh4)) as (Hp & _). cbn [sc_pre S_ffgb_einval] in Hp.
  destruct Hp as (_ & _ & _ & _ & Hf1 & _).
  destruct Hr as (_ & (_ & _ & _ & Sm) & _). apply (proj1 (proj2 (Sm x ltac:(lia) ltac:(lia)))). exact Hw.
Qed.
Theorem ffgb_einval_flP0 :
  s_holds API (S_ff_get_buffer_nrP rowY rowC EVstk (GBpre_ev3 CSpre LOGpre FUpre EVstk) GBok') FF_GET_BUFFER.
Proof. exact (ffgb_einval_flP 0). Qed.
(* the inherited EINVAL execution theorem's statement, recovered from the generalised one at fl = 0 *)
Theorem ffgb_einval_holds_of_fl : s_holds API (S_ffgb_einval CSpre FUpre EVstk LOGpre) FG.
Proof. exact (ffgb_einval_fl_holds API AX ERRNO_LOW CSstk LOGstk FUstk EVstk CSpre LOGpre FUpre 0 CS LOG FU CS_st LOG_st FU_st STK). Qed.
End evfl.
End NativeWorldImage.

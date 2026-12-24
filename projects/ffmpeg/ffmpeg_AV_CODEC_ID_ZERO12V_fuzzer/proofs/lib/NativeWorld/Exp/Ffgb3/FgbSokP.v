(* SPDX-License-Identifier: MIT *)
(* FgbSokP: PROVED: sok_m1.
   Content: success chain, first segment (to check_size2).
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/FgbSokP.v (logical
   NativeWorld.Exp.Ffgb3.FgbSokP); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/Codec/Gb411/FgbSok411.v;
   generator chain: runs/ffgb-generic2/scripts/gen.py (HAND rewrites + SUBS, asserted).
   Template made by runs/ffgb-template/scripts/mk_templates.py.  Comments below that name format 7 / codec 36 / 411
   are inherited from the CLJR text and describe its format-7 instance.
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 on the R210
   image.  No Admitted / Axiom; end theorems assume only the Rocq primitives and Classical_Prop.classic. *)
(* Revision 3 (runs/sets-rev3, B068): call flags gfl in Harg.  Source runs/sets-rev3/ffgb3/src/ from the recorded edits
   runs/sets-rev3/ffgb3/scripts/edit_src.py over revision 2's source. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigS Require FgbProps2GS.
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame Y216Nest Y216NestArith.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv FnRet CallSiteK CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2Eng Gb2SpecN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo FfgbSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import ImgRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec ZdenW.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbE FgbCall FgbEinval FgbCsNeg FgbUnref FgbProps FgbS FgbEinv4.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FgbSP.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigG.Fg2ArG OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigG.SokDims.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require GbFmt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Params.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Fg2SpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2CbSpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import FfgbP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FfgbGenP.
Import ListNotations.
Open Scope Z_scope.

(* ---------- the FFMAX expression: AV_CEIL_RSHIFT(x, 0) = x for every x in [1, 2^31) (Fg2ArG.nsx_val; the root
   enumerated [1, 16384]) ---------- *)
Definition negsh (n : nat) : sv := SAlu ALU_SUB (SLit 0) (SAluw ALU_SRA (SAlu ALU_SUB (SLit 0) (SOff n 0)) (SLit 0)).
Lemma negsh_val : forall E n z, u E n = z -> 1 <= z < 2 ^ 21 -> zdenw E (negsh n) = z.
Proof.
intros E n z Hu Hz. unfold negsh.
rewrite (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigG.Fg2ArG.nsx_val E (SOff n 0) z 0); [| | lia | lia].
- change (2 ^ 0) with 1. rewrite Z.div_1_r. lia.
- rewrite OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigG.Fg2ArG.zw_off, Z.add_0_r, Hu. apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigG.Fg2ArG.zc_sm. lia.
Qed.
Lemma negsh_denot : forall E n z, u E n = z -> 1 <= z < 2 ^ 21 -> sv_denot E (negsh n) = Z_to_bv 64 z.
Proof. intros E n z Hu Hz. rewrite zdenw_ok. f_equal. exact (negsh_val E n z Hu Hz). Qed.
(* a dead FFMAX leaf: x < x is false *)
Lemma dead_lt : forall E n z, u E n = z -> 1 <= z < 2 ^ 21 -> ~ acond_ok E (mkAC BC_LT (negsh n) (SOff n 0)).
Proof.
intros E n z Hu Hz H. unfold acond_ok in H. cbn [ac_c ac_a ac_b branch_taken] in H.
rewrite (negsh_denot E n z Hu Hz), denot_off0 in H. unfold bv_lts in H. apply Z.ltb_lt in H.
assert (Hw : ew E n = Z_to_bv 64 z) by (unfold u in Hu; rewrite <- Hu; symmetry; apply Z_to_bv_bv_unsigned).
rewrite Hw in H. lia.
Qed.

(* the size check av_image_check_size2(FFALIGN(w, 8), ht, maxp) with maxp <= 2^24 bounds both dimensions *)
Lemma sok_dims : forall w ht maxp, 1 <= w < 2 ^ 31 -> 1 <= ht -> 0 <= maxp <= 2 ^ 24 -> size2_ok (ffalign8 w) ht maxp ->
  1 <= w < 2 ^ 21 /\ 1 <= ht < 2 ^ 21 /\ w * ht <= 2 ^ 24 /\ ffalign8 w = GbArith.ffalign w 8.
Proof. intros w ht maxp Hw Hh Hm Hs. exact (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigG.SokDims.dims w ht maxp Hw Hh Hm Hs). Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma img_some_desc : forall i, 0 <= i < 112 -> img_byte zsegs (FFGB_DESCP + i) <> None.
Proof.
assert (C : forallb (fun k => match img_byte zsegs (FFGB_DESCP + Z.of_nat k) with Some _ => true | None => false end) (seq 0 112) = true)
  by (vm_compute; reflexivity).
intros i Hi. rewrite forallb_forall in C. specialize (C (Z.to_nat i) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in C by lia.
destruct (img_byte zsegs (FFGB_DESCP + i)); [discriminate | discriminate C].
Qed.
Lemma cimg_chunk : forall E h a n, ro_same h a n -> (forall i, 0 <= i < n -> img_byte zsegs (a + i) <> None) ->
  chunk_ok zsegs E (h_mem h) 0 (mkChunk a (CImg n)).
Proof.
intros E h a n Hs Hn i Hi. cbn [c_len c_val cv_len c_off] in Hi |- *. cbn [cbyte]. rewrite Z.add_0_l.
pose proof (Hn i Hi) as Sm. destruct (img_byte zsegs (a + i)) as [bb|] eqn:Eb; [|contradiction].
exists bb. split; [reflexivity|]. rewrite (Hs i Hi). exact Eb.
Qed.

Lemma conds_nth : forall E l i x, conds_ok E l -> nth_error l i = Some x -> acond_ok E x.
Proof.
intros E l. induction l as [|y l IH]; intros i x H Hn; [destruct i; discriminate|].
destruct H as [H1 H2]. destruct i as [|i]; [injection Hn as <-; exact H1 | exact (IH i x H2 Hn)].
Qed.
Lemma ffgb_ro_page : forall x, ro_cell FFGB_ROP x -> AX_page_ro <= x < AX_page_end.
Proof.
intros x Hx. apply ro_cell_in in Hx as (a & n & Hin & Hr).
assert (C : forallb (fun an => (AX_page_ro <=? fst an) && (fst an + snd an <=? AX_page_end)) FFGB_ROP = true) by (vm_compute; reflexivity).
rewrite forallb_forall in C. specialize (C (a, n) Hin). apply andb_prop in C as [C0 C]. apply Z.leb_le in C0. apply Z.leb_le in C. cbn [fst snd] in C0, C. lia.
Qed.
Definition SKS : list sk_t :=
  [(Some 2%nat, -96, 0, -96, 0); (Some 10%nat, 12, 880, 140, 144); (Some 11%nat, 0, 424, 0, 424);
   (None, FFGB_DECODER, FFGB_DECODER + 192, FFGB_DECODER, FFGB_DECODER);
   (None, FFGB_DESCP, FFGB_DESCP + 112, FFGB_DESCP, FFGB_DESCP)].

Section c. Context {rc : RunCeil}.
(* [sok_preP] is NativeWorld.Exp.Canon.FfgbP's (the renamed CLJR definition was checked equal to it by gen.py) *)

Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.

Section p.
Context {fx : FPState}.
Variables (L : layout) (A : astate) (regs : bvmap 5 word) (mem : word -> option byte) (md : Model).
Variables (c f w ht maxp avci lpp : Z) (CSstk GBstk : Z) (pt fl gfl : Z).
Hypothesis CS : s_holds API (S_check_size2_pos CSstk) FFGB_CHECK_SIZE2.
Hypothesis STK : 16 <= CSstk /\ 80 + CSstk <= GBstk /\ 96 <= GBstk.
Hypothesis Hfrm : frm_zero (@fp_csr fx).
(* revision 3: the call flags gfl are arbitrary (was 0); the proof reads only a0, a1 *)
Hypothesis Harg : arg_regs regs [c; f; gfl].
Hypothesis Hcp : call_pre_k B MR GBstk L A regs mem md.
Hypothesis Hpre : sok_preP (HS L A mem md) c f w ht maxp avci lpp pt fl.

Definition sp0 : Z := spZ regs.
Definition xs0 (n : nat) : word :=
  match n with 0%nat => Z_to_bv 64 w | 1%nat => Z_to_bv 64 ht | 2%nat => Z_to_bv 64 maxp | 3%nat => Z_to_bv 64 (w + 2 ^ 32 * ht)
  | 4%nat => Z_to_bv 64 pt | 5%nat => Z_to_bv 64 fl
  | _ => Z_to_bv 64 0 end.
Definition E0s : env := h_env regs (@fp_regs fx) xs0.
Definition s0s : fstate := FS fx L A regs mem md.
Definition W1 (a : Z) : Prop := f <= a < f + 424 \/ c + 140 <= a < c + 144.
Definition Ex0 (_ : layout) (_ : astate) (_ : Z) : Prop := False.
Definition ms0s : machine_state := @mkst fx regs (Z_to_bv 64 FG) mem (seg_rom zsegs).

Theorem sok_m1 : forall Q,
  (forall E1 ms1, FI API s0s E0s 210 GBstk W1 Ex0 L A md E1 M1 ms1 -> (forall n, (n < 210)%nat -> ew E1 n = ew E0s n) ->
     SR zsegs (mkCfg ms1 md) Q) ->
  SR zsegs (mkCfg ms0s md) Q.
Proof.
intros Q K.
destruct Hpre as (Hro & Hfro & Hc0 & Hc1 & Hf0 & Hf1 & Ha0 & Ha1 & Hl0 & Hl1 & D1 & D2 & D3 & D4 & D5 & D6 &
  H12 & H16 & Hw4 & Hh4 & Hwh8 & Hcw4 & Hch4 & H136 & H408 & H536 & H720 & H792 & Rw & Rh & Rm & Hsz &
  H40 & H64 & H128 & H784 & H856 & Hsdp & Hi56 & Hp56 & Hvals & ((Hdf & Hd96) & H120 & H276 & Rpt & Rfl) & (pF & nF & HinF & HFb1 & HFb2) &
  (pC & nC & HinC & HCb1 & HCb2)).
destruct (sok_dims w ht maxp Rw Rh Rm Hsz) as (Rw' & Rh' & Rwh & Rfa); clear Rw Rh; rename Rw' into Rw; rename Rh' into Rh.
cbn [h_mem h_L h_A] in HinF, HFb1, HFb2, HinC, HCb1, HCb2.
unfold h4, h8 in H12, H16, Hw4, Hh4, Hwh8, Hcw4, Hch4, H136, H408, H536, H720, H792, Hd96, H120, H276. cbn [h_mem] in H120, H276, H12, H16, Hw4, Hh4, Hwh8, Hcw4, Hch4, H136, H408, H536, H720, H792, Hd96.
pose proof Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & Hlast).
destruct STK as (S1 & S2 & S3).
pose proof YM05.alloc_ceiling_val as ACV.
assert (EIMG : AX_page_ro <= errno_addr B /\ errno_addr B + 4 <= AX_page_end).
{ pose proof (img_rng (errno_addr B) (errno_img (errno_addr B) ltac:(lia))). pose proof (img_rng (errno_addr B + 3) (errno_img (errno_addr B + 3) ltac:(lia))). lia. }
assert (Hfw : forall i, 0 <= i < 424 -> writable_at zsegs mem (f + i) /\ ~ owned B L A (f + i)).
{ intros i Hi. destruct (mr_blocks B MR LAWS L A mem md pF nF (f - ptr_addr L pF + i) HMR HinF ltac:(lia)) as ([bb Hb] & _ & _ & Hn).
  replace (ptr_addr L pF + (f - ptr_addr L pF + i)) with (f + i) in Hb, Hn by lia.
  split; [unfold writable_at, wview; rewrite Hb; discriminate | exact Hn]. }
assert (Hcw : forall i, 12 <= i < 144 -> writable_at zsegs mem (c + i) /\ ~ owned B L A (c + i)).
{ intros i Hi. destruct (mr_blocks B MR LAWS L A mem md pC nC (c - ptr_addr L pC + i) HMR HinC ltac:(lia)) as ([bb Hb] & _ & _ & Hn).
  replace (ptr_addr L pC + (c - ptr_addr L pC + i)) with (c + i) in Hb, Hn by lia.
  split; [unfold writable_at, wview; rewrite Hb; discriminate | exact Hn]. }
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp.
change (spZ regs) with sp0 in *. fold (spZ regs) in Rsp. change (spZ regs) with sp0 in Rsp.
assert (Ra0 : forall i v, nth_error [c; f; gfl] i = Some v -> (i < 8)%nat -> getr regs (Z_to_bv 5 (10 + Z.of_nat i)) = Z_to_bv 64 v)
  by exact Harg.
assert (B2 : base_val E0s (Some 2%nat) = sp0) by (cbn [base_val]; unfold E0s; rewrite h_ew_r by lia; reflexivity).
assert (W10 : ew E0s 10 = Z_to_bv 64 c) by (unfold E0s; rewrite h_ew_r by lia; exact (Ra0 0%nat c eq_refl ltac:(lia))).
assert (W11 : ew E0s 11 = Z_to_bv 64 f) by (unfold E0s; rewrite h_ew_r by lia; exact (Ra0 1%nat f eq_refl ltac:(lia))).
assert (B10 : base_val E0s (Some 10%nat) = c) by (cbn [base_val]; rewrite W10; apply U64e; lia).
assert (B11 : base_val E0s (Some 11%nat) = f) by (cbn [base_val]; rewrite W11; apply U64e; lia).
assert (X200 : ew E0s 200 = Z_to_bv 64 w) by (unfold E0s; exact (h_ew_x regs _ xs0 0)).
assert (X201 : ew E0s 201 = Z_to_bv 64 ht) by (unfold E0s; exact (h_ew_x regs _ xs0 1)).
assert (X202 : ew E0s 202 = Z_to_bv 64 maxp) by (unfold E0s; exact (h_ew_x regs _ xs0 2)).
assert (X203 : ew E0s 203 = Z_to_bv 64 (w + 2 ^ 32 * ht)) by (unfold E0s; exact (h_ew_x regs _ xs0 3)).
assert (X204 : ew E0s 204 = Z_to_bv 64 pt) by (unfold E0s; exact (h_ew_x regs _ xs0 4)).
assert (X205 : ew E0s 205 = Z_to_bv 64 fl) by (unfold E0s; exact (h_ew_x regs _ xs0 5)).
assert (Img : ro_same (HS L A mem md) FFGB_DECODER 192) by (apply (img_ro_get FFGB_ROP _ FFGB_DECODER 192 Hro); right; left; reflexivity).
assert (Imd : ro_same (HS L A mem md) FFGB_DESCP 112) by (apply (img_ro_get FFGB_ROP _ FFGB_DESCP 112 Hro); left; reflexivity).
assert (DLOW : FFGB_DECODER + 192 <= AX_page_end /\ FFGB_DESCP + 112 <= AX_page_end /\ AX_page_ro <= FFGB_DESCP /\ AX_page_ro <= FFGB_DECODER /\
  FFGB_DESCP + 112 <= FFGB_DECODER) by (unfold FFGB_DECODER, FFGB_DESCP, FFGB_DESC47; lia).
assert (SPB : alloc_ceiling + GBstk <= sp0) by (unfold sp0 in *; lia).
assert (Wdec1 : forall a, W1 a \/ ~ W1 a) by (intros a; unfold W1; lia).
assert (Wrange1 : forall a, scratch_k B GBstk (s_regs s0s) a \/ W1 a -> 0 <= a < 2 ^ 64)
  by (intros a [Ha|Ha]; [unfold scratch_k in Ha; change (s_regs s0s) with regs in Ha; change (spZ regs) with sp0 in Ha; lia | unfold W1 in Ha; lia]).
assert (HFI0 : FI API s0s E0s 210 GBstk W1 Ex0 L A md E0s s_inv ms0s).
{ split; [|split; [apply env_agree_refl|split; [exact HMR|split; [|split; [|split]]]]].
  - split; [split|].
    + unfold st_okF. cbn [s_inv bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot].
      rewrite frs_h. split; [apply h_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Hfrm|]. split; [reflexivity|]. split; [apply h_regs_ok|]. split.
      * split; [reflexivity|]. split.
        -- constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]]];
             unfold region_ok; cbn [sstk sctx sfr edec edesc r_base r_lo r_hi r_wlo r_whi r_chunks].
           ++ rewrite B2. split; [lia|]. split; [lia|]. split; [intros o Ho; apply Hstkw; unfold sp0 in *; lia | constructor].
           ++ rewrite B10. split; [lia|]. split; [lia|].
              split; [intros o Ho; replace (c + o) with (c + o) by lia; exact (proj1 (Hcw o ltac:(lia)))|].
              unfold sctx_chunks.
              constructor; [apply chunk4_lit; [lia | exact H12]|].
              constructor; [apply chunk8_lit; [unfold FFGB_DECODER; lia | exact H16]|].
              constructor; [apply (chunk4_ok E0s _ c 112 200 w); [lia | exact X200 | exact Hw4]|].
              constructor; [apply (chunk4_ok E0s _ c 116 201 ht); [lia | exact X201 | exact Hh4]|].
              constructor; [apply (chunk4_ok E0s _ c 120 200 w); [lia | exact X200 | exact Hcw4]|].
              constructor; [apply (chunk4_ok E0s _ c 124 201 ht); [lia | exact X201 | exact Hch4]|].
              constructor; [apply (chunk8_ok E0s _ c 112 203 (w + 2 ^ 32 * ht)); [lia | exact X203 | exact Hwh8]|].
              constructor; [apply chunk4_lit; [lia | exact H136]|].
              constructor; [apply chunk8_lit; [unfold FGB2; lia | exact H408]|].
              constructor; [apply chunk8_lit; [lia | exact H536]|].
              constructor; [apply chunk4_lit; [lia | exact H720]|].
              constructor; [apply (chunk8_ok E0s _ c 792 202 maxp); [lia | exact X202 | exact H792]|]. constructor.
           ++ rewrite B11. split; [lia|]. split; [lia|]. split; [intros o Ho; exact (proj1 (Hfw o ltac:(lia)))|].
              unfold sfd_chunks. apply Forall_app. split; [exact (Hdf E0s)|].
              constructor; [apply (chunk4_ok E0s mem f 120 204 pt); [lia | exact X204 | exact H120]|].
              constructor; [apply (chunk4_ok E0s mem f 276 205 fl); [lia | exact X205 | exact H276]|].
              constructor; [|constructor]. apply (chunk8_ok E0s mem f 96 11 f); [lia | exact W11 | exact Hd96].
           ++ cbn [base_val]. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
              constructor; [|constructor]. exact (cimg_chunk E0s (HS L A mem md) FFGB_DECODER 192 Img img_some_d2).
           ++ cbn [base_val]. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
              constructor; [|constructor]. exact (cimg_chunk E0s (HS L A mem md) FFGB_DESCP 112 Imd img_some_desc).
        -- cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint.
           cbn [sstk sctx sfr edec edesc r_base r_lo r_hi]. rewrite B2, B10, B11. cbn [base_val].
           repeat split; lia.
      * split; [|split; exact I]. cbn [atoms_ok s_facts f_atoms]. unfold afact_ok. rewrite X200, X201, X202, X203, X204, X205.
        rewrite !Z_to_bv_unsigned, !bv_wrap_small by (unfold bv_modulus; cbn; lia). cbn. repeat split; lia.
    + split; [constructor|]. split; [constructor|]. split; [constructor|]. intros i j x y _ Hi. destruct i; discriminate.
    + split; [constructor|]. split; constructor.
  - intros a _ _ _ _. cbn. split; [reflexivity | tauto].
  - intros x Hx. unfold scratch_k in Hx. change (s_regs s0s) with regs in Hx. destruct Hx as [Hx|Hx]; [apply Hstkw; exact Hx | apply Herr; exact Hx].
  - intros x Hx; unfold W1 in Hx; destruct Hx as [Hx|Hx]; [replace x with (f + (x - f)) by lia; exact (proj1 (Hfw (x - f) ltac:(lia))) | replace x with (c + (x - c)) by lia; exact (proj1 (Hcw (x - c) ltac:(lia)))].
  - split; [exact Hfrm | intros r; reflexivity]. }
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh0 & Hlz & _).
assert (NSW : forall x, c + 12 <= x < c + 880 \/ f <= x < f + 424 -> ~ (errno_addr B <= x < errno_addr B + 4)) by (intros x Hx Hs; lia).
(* ---- facts that hold at every state of the walk ---- *)
assert (WIN : forall E' S a, (forall n, (n < 210)%nat -> ew E' n = ew E0s n) -> skB S = SKS -> in_win E' S a -> sp0 - 96 <= a < sp0 \/ W1 a).
{ intros E' S a EA SK (b & lo & hi & wl & wh & Ht & Ha). rewrite SK in Ht.
  destruct Ht as [Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]; injection Hq as <- <- <- <- <-; cbn [base_val] in Ha; try lia.
  - rewrite EA in Ha by lia. change (bv_unsigned (ew E0s 2)) with (base_val E0s (Some 2%nat)) in Ha. rewrite B2 in Ha. lia.
  - rewrite EA in Ha by lia. change (bv_unsigned (ew E0s 10)) with (base_val E0s (Some 10%nat)) in Ha. rewrite B10 in Ha. right. unfold W1. lia.
  - rewrite EA in Ha by lia. change (bv_unsigned (ew E0s 11)) with (base_val E0s (Some 11%nat)) in Ha. rewrite B11 in Ha. right. unfold W1. lia. }
assert (WINS : forall a, sp0 - 96 <= a < sp0 \/ W1 a -> scratch_k B GBstk (s_regs s0s) a \/ W1 a).
{ intros a [Ha|Ha]; [left; unfold scratch_k; change (s_regs s0s) with regs; change (spZ regs) with sp0; left; lia | right; exact Ha]. }
assert (WINO : forall a, sp0 - 96 <= a < sp0 \/ W1 a -> in_user L A a \/ ~ owned B L A a).
{ intros a [Ha|Ha]; right; [intros Ho; pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho); lia|].
  unfold W1 in Ha. destruct Ha as [Ha|Ha]; [replace a with (f + (a - f)) by lia; exact (proj2 (Hfw (a - f) ltac:(lia)))
    | replace a with (c + (a - c)) by lia; exact (proj2 (Hcw (a - c) ltac:(lia)))]. }
assert (LOW : forall E S ms, FI API s0s E0s 210 GBstk W1 Ex0 L A md E S ms -> forall a, 0 <= a < alloc_ceiling ->
  ~ (errno_addr B <= a < errno_addr B + 4) -> ~ W1 a ->
  mbyte zsegs (ms_mem ms) a = mbyte zsegs mem a /\ (writable_at zsegs mem a <-> writable_at zsegs (ms_mem ms) a)).
{ intros E S ms (_ & _ & _ & Ho & _) a Ha He Hw.
  apply (Ho a); [lia | unfold scratch_k; change (s_regs s0s) with regs; change (spZ regs) with sp0; lia | exact Hw | exact (fun q => q)]. }
assert (ROK : forall E S ms, FI API s0s E0s 210 GBstk W1 Ex0 L A md E S ms -> ROP (HS L A (ms_mem ms) md)).
{ intros E S ms HFI. unfold ROP in *. apply (img_ro_eq FFGB_ROP (HS L A mem md) _); [|exact Hro].
  intros x Hx. destruct (ffgb_ro_lowP x Hx) as [H1 H2]. pose proof (ffgb_ro_page x Hx).
  cbn [h_mem]. apply (LOW E S ms HFI x); [lia | exact H2 | unfold W1; lia]. }
(* the call state: return address, stack pointer, the callee's ABI precondition *)
assert (CALLST : forall E S ms raz stk', FI API s0s E0s 210 GBstk W1 Ex0 L A md E S ms -> (forall n, (n < 210)%nat -> ew E n = ew E0s n) ->
  sr_get (ss_regs (bss S)) 1%bv = SLit raz -> sr_get (ss_regs (bss S)) 2%bv = SOff 2 (-80) -> sr_get (ss_regs (bss S)) 4%bv = SOff 4 0 ->
  ret_ok (Z_to_bv 64 raz) -> 0 <= stk' -> 80 + stk' <= GBstk ->
  getr (ms_regs ms) 1 = Z_to_bv 64 raz /\ spZ (ms_regs ms) = sp0 - 80 /\ call_pre_k B MR stk' L A (ms_regs ms) (ms_mem ms) md).
{ intros E S ms raz stk' HFI EA R1 R2 R4 Hrz Hs1 Hs2.
  pose proof HFI as (HS & _ & HMR' & _ & Hscr' & _).
  pose proof HS as ((HF & _) & _). pose proof (st_okF_regs_ok zsegs E _ ms HF) as R.
  change (sx_ss (bx_e S)) with (bss S) in R.
  assert (G1 : getr (ms_regs ms) 1%bv = Z_to_bv 64 raz) by (rewrite (R 1%bv), R1; reflexivity).
  assert (G2 : getr (ms_regs ms) 2%bv = Z_to_bv 64 (sp0 - 80)).
  { rewrite (R 2%bv), R2. cbn [sv_denot]. rewrite EA by lia.
    change (bv_unsigned (ew E0s 2)) with (base_val E0s (Some 2%nat)). rewrite B2. reflexivity. }
  assert (Hspm : spZ (ms_regs ms) = sp0 - 80) by (unfold spZ; rewrite G2; apply U64e; lia).
  split; [exact G1|]. split; [exact Hspm|]. unfold call_pre_k. rewrite Hspm.
  refine (conj HMR' (conj HWF (conj Hbd (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))));
    [rewrite G1; exact Hrz | rewrite Zminus_mod, Hsp16; reflexivity | lia | lia | | | | ].
  - intros x Hx. apply Hscr'. unfold scratch_k. change (s_regs s0s) with regs. change (spZ regs) with sp0. left. lia.
  - rewrite (R 4%bv), R4. rewrite denot_off0, EA by lia. unfold E0s. rewrite h_ew_r by lia. exact Htp.
  - intros x Hx. apply Hscr'. unfold scratch_k. right. exact Hx.
  - intros Hf'. rewrite (init_done_of_block A (pF, nF) HWF HinF) in Hf'. discriminate. }
assert (SUB : forall (rg : bvmap 5 word) stk' x, spZ rg = sp0 - 80 -> 0 <= stk' -> 80 + stk' <= GBstk ->
  scratch_k B stk' rg x -> scratch_k B GBstk (s_regs s0s) x).
{ intros rg stk' x Hs Hs1 Hs2 Hx. unfold scratch_k in Hx |- *. rewrite Hs in Hx. change (s_regs s0s) with regs. change (spZ regs) with sp0. lia. }
(* region bytes vs a callee's scratch area (sp0 - 80 - stk', sp0 - 80) and errno *)
assert (REGOUT : forall E' S, (forall n, (n < 210)%nat -> ew E' n = ew E0s n) -> skB S = SKS ->
  forall r o, In r (ss_mem (bss S)) -> r_lo r <= o < r_hi r ->
  0 <= base_val E' (r_base r) + o < 2 ^ 64 /\ ~ (errno_addr B <= base_val E' (r_base r) + o < errno_addr B + 4) /\
  (r_base r = Some 2%nat /\ base_val E' (r_base r) = sp0 /\ -96 <= o < 0 \/ base_val E' (r_base r) + o < alloc_ceiling)).
{ intros E' S EA SK r o Hr Ho. apply (in_map skel) in Hr. change (map skel (ss_mem (bss S))) with (skB S) in Hr. rewrite SK in Hr.
  assert (Bx2 : base_val E' (Some 2%nat) = sp0) by (cbn [base_val]; rewrite EA by lia; exact B2).
  assert (Bxc : base_val E' (Some 10%nat) = c) by (cbn [base_val]; rewrite EA by lia; exact B10).
  assert (Bxf : base_val E' (Some 11%nat) = f) by (cbn [base_val]; rewrite EA by lia; exact B11).
  unfold skel in Hr.
  destruct Hr as [Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]; injection Hq as Hb Hlo Hhi _ _; rewrite <- Hlo, <- Hhi in Ho; rewrite <- Hb;
    rewrite ?Bx2, ?Bxc, ?Bxf; cbn [base_val].
  - destruct ERRNO_LOW. split; [lia|]. split; [lia|]. left. tauto.
  - pose proof (NSW (c + o) ltac:(lia)). split; [lia|]. split; [exact H|]. right. lia.
  - pose proof (NSW (f + o) ltac:(lia)). split; [lia|]. split; [exact H|]. right. lia.
  - destruct (ffgb_ro_lowP o ltac:(apply ro_cell_in; exists FFGB_DECODER, 192; split; [right; left; reflexivity | lia])) as [Q1 Q2].
    split; [lia|]. split; [rewrite Z.add_0_l; exact Q2|]. right. lia.
  - destruct (ffgb_ro_lowP o ltac:(apply ro_cell_in; exists FFGB_DESCP, 112; split; [left; reflexivity | lia])) as [Q1 Q2].
    split; [lia|]. split; [rewrite Z.add_0_l; exact Q2|]. right. lia. }
(* ===== segment 0: entry to the av_image_check_size2 call ===== *)
apply (FI_seg API AX sgtbl sgtbl_ok_z s0s E0s 210 GBstk W1 Ex0 Wdec1 Wrange1 L A md E0s s_inv ms0s M0 300 [FFGB_CHECK_SIZE2] 6 _ HFI0 m0_eq
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
- intros a Ha. apply WINS. exact (WIN E0s s_inv a ltac:(reflexivity) ltac:(vm_compute; reflexivity) Ha).
- intros a Ha. apply WINO. exact (WIN E0s s_inv a ltac:(reflexivity) ltac:(vm_compute; reflexivity) Ha).
- exact Hh0.
- exact Hlz.
- intros E1 ms1 HFI1 HA1.
  assert (EA1 : forall n, (n < 210)%nat -> ew E1 n = ew E0s n) by exact (proj1 HA1).
  destruct (CALLST E1 M0 ms1 (FG + 140) CSstk HFI1 EA1 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
    ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(lia) S2) as (G1 & Hspm1 & Hcp1).
  pose proof HFI1 as (HS1 & _ & _ & _ & Hscr1 & HW1 & _). pose proof HS1 as ((HF1 & _) & _). pose proof (st_okF_regs_ok zsegs E1 _ ms1 HF1) as R1.
  assert (U200 : u E1 200 = w) by (unfold u; rewrite EA1 by lia; rewrite X200; apply U64e; lia).
  apply (FI_call_scr API s0s E0s 210 GBstk W1 Ex0 Wrange1 (S_check_size2_pos CSstk) FFGB_CHECK_SIZE2 (ffalign8 w, ht, maxp, c)
    L A md E1 M0 ms1 (FG + 140) 264%nat scs0 [] [] _ CS); cbn [sc_stk sc_a sc_pre sc_fp sc_ret sc_exit S_check_size2_pos].
  + intros ? ? ? [].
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
      rewrite zdenw_ok. f_equal. exact (ev_ffalign E1 w U200 ltac:(lia)).
    * replace (sr_get _ _) with (SOff 201 0) by (vm_compute; reflexivity). rewrite denot_off0, EA1 by lia. exact X201.
    * replace (sr_get _ _) with (SOff 202 0) by (vm_compute; reflexivity). rewrite denot_off0, EA1 by lia. exact X202.
    * replace (sr_get _ _) with (SLit 18446744073709551615) by (vm_compute; reflexivity). reflexivity.
    * replace (sr_get _ _) with (SLit 0) by (vm_compute; reflexivity). reflexivity.
    * replace (sr_get _ _) with (SOff 10 0) by (vm_compute; reflexivity). rewrite denot_off0, EA1 by lia. exact W10.
  + split; [exact Hsz | exact (ro_of_P _ (ROK E1 M0 ms1 HFI1))].
  + intros x [].
  + intros x Hx. exact (SUB (ms_regs ms1) CSstk x Hspm1 ltac:(lia) S2 Hx).
  + intros L2 A2 regs2 mem2 md2 h2 HMR2 OL OA Omd Om (Hr0 & SL & SA & Smd & Smem) Hscr2.
    cbn [h_L h_A h_md h_mem] in SL, SA, Smd, Smem.
    exists (fun _ => Z_to_bv 64 0). split; [|split; [|split]].
    * intros x Hx _ _ _. split; [intros []|]. exact (Smem x Hx (fun q => q)).
    * intros x Hx _. pose proof (Wrange1 x Hx) as Hr. apply (proj1 (proj2 (Smem x Hr (fun q => q)))).
      destruct Hx as [Hx|Hx]; [exact (Hscr1 x Hx) | exact (HW1 x Hx)].
    * assert (CB : combine (map skel (ss_mem (bss M0))) scs0 = combine SKS scs0) by (vm_compute; reflexivity).
      assert (CS' : forall r dr ad, In (r, (dr, ad)) (combine (ss_mem (bss M0)) scs0) ->
        In ((r_base r, r_lo r, r_hi r, r_wlo r, r_whi r), (dr, ad)) (combine SKS scs0))
        by (intros r dr ad H; rewrite <- CB; exact (in_combine_skel _ _ r _ H)).
      unfold reentry_obl. split; [|split; [|split; [|split; [|split; [|split]]]]].
      -- intros r dr ad Hin o Ho Hd. pose proof (in_combine_l _ _ _ _ Hin) as Hr.
         destruct (REGOUT E1 M0 EA1 ltac:(vm_compute; reflexivity) r o Hr Ho) as (Q0 & Q1 & Q2).
         assert (Hns : ~ scratch_k B CSstk (ms_regs ms1) (base_val E1 (r_base r) + o)).
         { unfold scratch_k. rewrite Hspm1. intros [Hs|Hs]; [|exact (Q1 Hs)].
           destruct Q2 as [(Qb & Qv & Qo)|Q2]; [|lia]. rewrite Qv in Hs.
           pose proof (CS' r dr ad Hin) as Hq. rewrite Qb in Hq.
           destruct Hq as [Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]; injection Hq; intros; try discriminate; subst dr.
           cbn in Hd. destruct ((-96 <=? o) && (o <? -80)) eqn:Eo; [discriminate Hd|].
           apply andb_false_iff in Eo as [Eo|Eo]; [apply Z.leb_gt in Eo | apply Z.ltb_ge in Eo]; lia. }
         destruct (Om _ Q0 Hns) as [O1 O2]. destruct (Smem _ Q0 (fun q => q)) as [S3' S4'].
         split; [congruence|]. rewrite S4'. exact O2.
      -- intros r dr ad Hin o Ho Hd. pose proof (in_combine_l _ _ _ _ Hin) as Hr. pose proof (CS' r dr ad Hin) as Hq.
         destruct Hq as [Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]; injection Hq; intros; subst dr; try discriminate Hd.
         repeat match goal with H : _ = r_base r |- _ => rewrite <- H in *; clear H | H : _ = r_wlo r |- _ => rewrite <- H in *; clear H
           | H : _ = r_whi r |- _ => rewrite <- H in *; clear H end.
         apply Hscr2. unfold scratch_k. rewrite Hspm1. left. cbn [base_val]. rewrite EA1 by lia.
         change (bv_unsigned (ew E0s 2)) with (base_val E0s (Some 2%nat)). rewrite B2.
         cbn in Hd. destruct ((-96 <=? o) && (o <? -80)) eqn:Eo; [|discriminate Hd].
         apply andb_true_iff in Eo as [Eo1 Eo2]. apply Z.leb_le in Eo1. apply Z.ltb_lt in Eo2. lia.
      -- intros r dr ad Hin. pose proof (CS' r dr ad Hin) as Hq.
         destruct Hq as [Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]; injection Hq; intros; subst ad; exact (Forall_nil _).
      -- constructor.
      -- exact I.
      -- intros r y _ [].
      -- exact I.
    * intros ms2 HFI2. subst L2 A2 md2. rewrite SL, SA, Smd in HFI2. rewrite Smd.
      set (E2 := env_post E1 264 regs2 (fun _ => Z_to_bv 64 0)) in *.
      assert (EA2 : forall n, (n < 210)%nat -> ew E2 n = ew E0s n)
        by (intros n Hn; unfold E2; rewrite (proj1 (env_post_agree E1 264 regs2 _) n ltac:(lia)); apply EA1; exact Hn).
      change (post_bx M0 (FG + 140) 264 scs0 [] []) with Q1 in HFI2.
      apply (FI_add_cond API s0s E0s 210 GBstk W1 Ex0 L A md E2 Q1 ms2 BC_GE (SOff 274 0) (SLit 0)) in HFI2.
      2:{ rewrite denot_off0. change 274%nat with (264 + 10)%nat. unfold E2. rewrite env_post_reg by lia.
          cbn [branch_taken]. unfold bv_lts.
          assert (G0 : getr regs2 (Z_to_bv 5 (Z.of_nat 10)) = Z_to_bv 64 0) by (apply bv_eq; transitivity 0; [exact Hr0 | reflexivity]).
          rewrite G0. vm_compute. reflexivity. }
      change (add_condB Q1 (mkAC BC_GE (SOff 274 0) (SLit 0))) with Q1c in HFI2.
      (* ===== segment 1: the FFMAX leaves, to the ff_decode_frame_props call ===== *)
      apply (FI_segN API AX sgtbl sgtbl_ok_z s0s E0s 210 GBstk W1 Ex0 Wrange1 L A md E2 Q1c ms2 [M1a; M1b; M1c; M1] 300 [FFGB_FRAME_PROPS] 6 _ HFI2 m1_eq
        ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia)).
      -- repeat constructor; vm_compute; reflexivity.
      -- vm_compute. reflexivity.
      -- intros a Ha. apply WINS. exact (WIN E2 Q1c a EA2 ltac:(vm_compute; reflexivity) Ha).
      -- intros a Ha. apply WINO. exact (WIN E2 Q1c a EA2 ltac:(vm_compute; reflexivity) Ha).
      -- exact Hh0.
      -- exact Hlz.
      -- intros S' E3 ms3 Hin HFI3 HA3.
         assert (EA3 : forall n, (n < 210)%nat -> ew E3 n = ew E0s n)
           by (intros n Hn; rewrite (proj1 HA3 n ltac:(vm_compute; lia)); apply EA2; exact Hn).
         assert (U3w : u E3 200 = w) by (unfold u; rewrite EA3 by lia; rewrite X200; apply U64e; lia).
         assert (U3h : u E3 201 = ht) by (unfold u; rewrite EA3 by lia; rewrite X201; apply U64e; lia).
         pose proof HFI3 as (HS3 & _). pose proof HS3 as ((HF3 & _) & _).
         pose proof HF3 as (_ & _ & _ & _ & _ & _ & _ & _ & (_ & Hcd & _)).
         destruct Hin as [<-|[<-|[<-|[<-|[]]]]].
         ++ exfalso. apply (dead_lt E3 201 ht U3h Rh). apply (conds_nth E3 _ 0 _ Hcd). vm_compute. reflexivity.
         ++ exfalso. apply (dead_lt E3 200 w U3w Rw). apply (conds_nth E3 _ 1 _ Hcd). vm_compute. reflexivity.
         ++ exfalso. apply (dead_lt E3 201 ht U3h Rh). apply (conds_nth E3 _ 0 _ Hcd). vm_compute. reflexivity.
         ++ exact (K E3 ms3 HFI3 EA3).
Qed.
End p.
End c.
End NativeWorldImage.

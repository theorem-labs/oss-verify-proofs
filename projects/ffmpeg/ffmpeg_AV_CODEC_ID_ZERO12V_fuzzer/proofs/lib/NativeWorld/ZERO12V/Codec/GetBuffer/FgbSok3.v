(* SPDX-License-Identifier: MIT *)
(** ff_get_buffer's SUCCESS path, third part (in progress): the fuzz_get_buffer2 call.

    Checked here: [fgb2_pre_M2], the call state at [FgbS.M2] (from [FgbSok2.sok_m2]'s continuation): return address,
    stack, the callee's ABI precondition for stack [FGstk], the arguments (avctx, frame), and fuzz_get_buffer2's
    success precondition [Gb2Chainr2.fgb2_pre_full (AL_PRE PIXDESC47 AL_JT47) b0 av_buffer_default_free] at
    (avctx, frame, the decoder, 200, w, h, alloc_pixels, max_alloc_pixels), under the class conditions [fgb2_cls].

    Defined for the next step (not used yet): [S_fgb2_okb], the callback contract the success proof takes:
    [Gb2Chainr2.S_fgb2_ok] with two more post clauses that hold of the code but are missing from the generated
    contract (allocation line, not editable here): buf[3] (frame +208..+216) keeps its value (fuzz_video_get_buffer
    writes buf[i] only for i < 3), and the model changes only in its vm maps (the success contract's [hframe_nl]
    needs it; the generated post says nothing about h_md).  Until the generated contract is strengthened, a success
    proof over [S_fgb2_okb] is conditional on it.  [W2] / [Exg]: the write set and the exempt set from the call on
    (frame, avctx+140, alloc_pixels; allocator memory below the ceiling outside the entry blocks, allocator statics
    and context: what fuzz_get_buffer2's post exempts).  [FgbSegUn.FI_call_mem] / [FI_seg_un] carry the callee's
    post views across the re-entry and the next segment (the new blocks lie in [Exg], so [FI] does not track them). *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv FnRet CallSiteK CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2Eng Gb2SpecN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo FfgbSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import ImgRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec ZdenW.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbE FgbCall FgbEinval FgbCsNeg FgbUnref FgbProps FgbS FgbOkLem.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbSok.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Chainr2 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Ba2 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec Require Import ZERO12VCodecFacts.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbSok2 FgbSegUn FgbProps2 FgbEinv4.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
Import ListNotations.
Open Scope Z_scope.


Module K := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbSok.
Module G := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Chainr2.

Definition frM2 : list chunk := Eval vm_compute in r_chunks (nth 2 (ss_mem (bss M2)) sfr).
Lemma frM2_eq : r_chunks (nth 2 (ss_mem (bss M2)) sfr) = frM2. Proof. vm_compute. reflexivity. Qed.
Lemma frM2_has : In (mkChunk 104 (CVal 4 (K.negsh 200))) frM2 /\ In (mkChunk 108 (CVal 4 (K.negsh 201))) frM2.
Proof. vm_compute. tauto. Qed.
(* the frame bytes fuzz_get_buffer2 does not write but whose chunks the re-entry drops; buf[3] separately *)
Definition g_keep0 : list chunk := [mkChunk 160 (CZero 24); mkChunk 216 (CZero 60)].
Lemma frM2_keep : cover_ok frM2 g_keep0 = true. Proof. vm_compute. reflexivity. Qed.
Lemma frM2_b3 : cover_ok frM2 [mkChunk 208 (CZero 8)] = true. Proof. vm_compute. reflexivity. Qed.
Lemma g_keep0_lit : forallb lit_chunk (g_keep0 ++ [mkChunk 208 (CZero 8)]) = true. Proof. vm_compute. reflexivity. Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma static_page : forall x, static_owned B x -> AX_page_ro <= x < AX_page_end.
Proof.
intros x H. unfold static_owned in H. cbn in H.
unfold src0_D_malloc_lock, src0_D_libc, src0_D_got_stack_chk_guard, src0_D_stack_chk_guard, src0_D_debruijn32, src0_D_size_classes,
  src0_D_small_cnt_tab, src0_D_med_cnt_tab, src0_D_vmlock in H. lia.
Qed.
Lemma ctx_page : AX_page_ro <= ms_ctx B /\ ms_ctx B + CTX_SIZE <= AX_page_end.
Proof. unfold CTX_SIZE. cbn. unfold YH03.src0_D_malloc_context. lia. Qed.
Lemma dec24 : img_byte zsegs (FFGB_DECODER + 24) = Some (Z_to_bv 8 2).
Proof. vm_compute. reflexivity. Qed.
Lemma ap_page : ALLOC_PIXELS_G + 16 <= AX_page_end /\ AX_page_ro <= ALLOC_PIXELS_G.
Proof. pose proof (img_rng _ (codec_ALLOC_img 15 ltac:(lia))). pose proof (img_rng _ (codec_ALLOC_img 0 ltac:(lia))). lia. Qed.
Lemma ap_far : (ALLOC_PIXELS_G + 16 <= FFGB_DECODER \/ FFGB_DECODER + 192 <= ALLOC_PIXELS_G) /\
  (ALLOC_PIXELS_G + 16 <= FFGB_DESC47 \/ FFGB_DESC47 + 112 <= ALLOC_PIXELS_G) /\
  (ALLOC_PIXELS_G + 16 <= AL_JT47 \/ AL_JT47 + 4 <= ALLOC_PIXELS_G) /\ AL_JT47 + 4 <= AX_page_end /\ AX_page_ro <= AL_JT47 /\
  PIXDESC47 = FFGB_DESC47.
Proof. unfold ALLOC_PIXELS_G, FFGB_DECODER, FFGB_DESC47, AL_JT47, PIXDESC47. cbn. repeat split; lia. Qed.
(* alloc_pixels lies in .bss: writable in every memory *)
Lemma ap_w : forall (m : word -> option byte) x, ALLOC_PIXELS_G <= x < ALLOC_PIXELS_G + 8 -> writable_at zsegs m x.
Proof.
intros m x Hx. unfold writable_at, wview. destruct (m _); [discriminate|].
assert (C : forallb (fun k => match find_segment zsegs (bv_unsigned (Z_to_bv 64 (ALLOC_PIXELS_G + Z.of_nat k))) 1 with
  | Some seg => if seg_writable seg then match segment_byte_at (seg_bytes seg) (Z.to_N (bv_unsigned (Z_to_bv 64 (ALLOC_PIXELS_G + Z.of_nat k)) - Z.of_N (seg_base seg))) with Some _ => true | None => false end else false
  | None => false end) (seq 0 8) = true) by (vm_compute; reflexivity).
rewrite forallb_forall in C. specialize (C (Z.to_nat (x - ALLOC_PIXELS_G)) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in C by lia.
replace (ALLOC_PIXELS_G + (x - ALLOC_PIXELS_G)) with x in C by lia.
destruct (find_segment _ _ _) as [seg|]; [|discriminate]. destruct (seg_writable seg); [|discriminate].
destruct (segment_byte_at _ _); [discriminate | discriminate].
Qed.
(* the read-only ranges are plain image data (Link/ImgRoLink.ffgb_ro_plain, restated: that module is not ours) *)
Lemma ro_plain : forall x, ro_cell FFGB_RO x -> in_img B x /\ ~ static_owned B x /\ ~ (ms_ctx B <= x < ms_ctx B + CTX_SIZE).
Proof.
intros x Hx. apply ro_cell_in in Hx as (a & n & Hin & Hr).
assert (Hc : forallb (fun an => (fst an + snd an <=? ms_ctx B) || (ms_ctx B + CTX_SIZE <=? fst an)) FFGB_RO = true)
  by (vm_compute; reflexivity).
rewrite forallb_forall in Hc. specialize (Hc (a, n) Hin). cbn [fst snd] in Hc.
assert (Hc' : ~ (ms_ctx B <= x < ms_ctx B + CTX_SIZE)) by (apply orb_prop in Hc as [Hc|Hc]; apply Z.leb_le in Hc; lia).
unfold FFGB_RO, FFGB_DESC47, FFGB_ALJT47, FFGB_DECODER in Hin. cbn in Hin.
split; [|split; [|exact Hc']].
- apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1_img. hnf.
  repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; lia|]). destruct Hin.
- unfold static_owned. cbn.
  unfold src0_D_malloc_lock, src0_D_libc, src0_D_got_stack_chk_guard, src0_D_stack_chk_guard, src0_D_debruijn32, src0_D_size_classes,
    src0_D_small_cnt_tab, src0_D_med_cnt_tab, src0_D_vmlock.
  repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; lia|]). destruct Hin.
Qed.
Lemma czero_of_fld8s : forall E m b off (n : nat), (forall j, 0 <= j < Z.of_nat n -> fld8 m (b + off + 8 * j) 0) ->
  chunk_ok zsegs E m b (mkChunk off (CZero (8 * Z.of_nat n))).
Proof.
intros E m b off n H i Hi. cbn [c_len c_val cv_len c_off] in Hi |- *. exists (Z_to_bv 8 0). split; [reflexivity|].
pose proof (H (i / 8) ltac:(split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia)) as Hj.
replace (b + off + i) with (b + off + 8 * (i / 8) + Z.of_nat (Z.to_nat (i mod 8))).
- rewrite (Hj (Z.to_nat (i mod 8)) ltac:(pose proof (Z.mod_pos_bound i 8 ltac:(lia)); lia)).
  unfold le_byte. rewrite Zmod_0_l, Z.shiftr_0_l, Zmod_0_l. reflexivity.
- pose proof (Z.mod_pos_bound i 8 ltac:(lia)). rewrite Z2Nat.id by lia. pose proof (Z.div_mod i 8 ltac:(lia)). lia.
Qed.
Lemma czero_of_fld4s : forall E m b off (n : nat), (forall j, 0 <= j < Z.of_nat n -> fld4 m (b + off + 4 * j) 0) ->
  chunk_ok zsegs E m b (mkChunk off (CZero (4 * Z.of_nat n))).
Proof.
intros E m b off n H i Hi. cbn [c_len c_val cv_len c_off] in Hi |- *. exists (Z_to_bv 8 0). split; [reflexivity|].
pose proof (H (i / 4) ltac:(split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia)) as Hj.
replace (b + off + i) with (b + off + 4 * (i / 4) + Z.of_nat (Z.to_nat (i mod 4))).
- rewrite (Hj (Z.to_nat (i mod 4)) ltac:(pose proof (Z.mod_pos_bound i 4 ltac:(lia)); lia)).
  unfold le_byte. rewrite Zmod_0_l, Z.shiftr_0_l, Zmod_0_l. reflexivity.
- pose proof (Z.mod_pos_bound i 4 ltac:(lia)). rewrite Z2Nat.id by lia. pose proof (Z.div_mod i 4 ltac:(lia)). lia.
Qed.

Section c. Context {rc : RunCeil}.
(* ---------- the callback contract used here (see the header) ---------- *)
Definition fgb2_post_b (b0 : rbound) (h : hstate) (a : Z * Z * Z * Z * Z * Z * Z * Z) (h' : hstate) (r : Z) : Prop :=
  G.fgb2_post_r b0 h a h' r /\ (exists vm', h_md h' = with_vmmaps vm' (h_md h)) /\
  let '(_, frame, _, _, _, _, _, _) := a in
  forall i, 0 <= i < 8 -> mbyte zsegs (h_mem h') (frame + 208 + i) = mbyte zsegs (h_mem h) (frame + 208 + i).
Definition S_fgb2_okb (ALpre : hstate -> Z -> Prop) (b0 : rbound) (fv stk : Z) : scontract (Z * Z * Z * Z * Z * Z * Z * Z) :=
  SC stk (fun a => let '(ctx, frame, _, _, _, _, _, _) := a in [ctx; frame])
     (fun _ a x => let '(ctx, frame, cod, _, _, _, _, _) := a in g_cells2 ctx frame cod x)
     (G.fgb2_pre_full ALpre b0 fv) (fgb2_post_b b0) s_noexit.
(* the class conditions this step adds (fuzz_get_buffer2's budget and room, the codec id, the switch-table entry, the
   allocator constants, avctx's 880 bytes in one live block) *)
Definition fgb2_cls (h : hstate) (c w ht alloc maxa : Z) (b0 : rbound) : Prop :=
  h4 h (c + 24) 200 /\ h8 h ALLOC_PIXELS_G alloc /\ h8 h MAX_ALLOC_PIXELS_G maxa /\ 0 <= alloc < 2 ^ 64 /\ 0 <= maxa < 2 ^ 64 /\
  (alloc + pixels w ht) mod 2 ^ 64 <= maxa /\ w * ht <= 2 ^ 24 /\ img_same h AL_JT47 4 /\
  res_ok (h_A h) b0 /\ G.room3 b0 (sz0 w ht) /\ G.room3 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts.rb3 b0 (sz0 w ht)) (sz12 w ht) /\
  G.room3 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts.rb3 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts.rb3 b0 (sz0 w ht)) (sz12 w ht)) (sz12 w ht) /\
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Ba2.consts (h_mem h) CA_av_buffer_default_free /\
  (exists p n, In (p, n) (user_blocks (h_A h)) /\ ptr_addr (h_L h) p <= c + 12 /\ c + 880 <= ptr_addr (h_L h) p + n).

Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.

Section p.
Context {fx : FPState}.
Variables (L : layout) (A : astate) (regs : bvmap 5 word) (mem : word -> option byte) (md : Model).
Variables (c f w ht maxp avci lpp : Z) (CSstk GBstk : Z) (pt fl : Z).
Hypothesis CS : s_holds API (S_check_size2_pos CSstk) FFGB_CHECK_SIZE2.
Hypothesis STK : 16 <= CSstk /\ 80 + CSstk <= GBstk /\ 96 <= GBstk.
Hypothesis Hfrm : frm_zero (@fp_csr fx).
Hypothesis Harg : arg_regs regs [c; f; 0].
Hypothesis Hcp : call_pre_k B MR GBstk L A regs mem md.
Hypothesis Hpre : K.sok_pre (HS L A mem md) c f w ht maxp avci lpp pt fl.
Hypothesis FP : s_holds API S_frame_props_c2 FFGB_FRAME_PROPS.
Hypothesis STKP : 80 + FP_STK <= GBstk.
Variables (b0 : rbound) (FGstk alloc maxa : Z).
Hypothesis STKG : 0 <= FGstk /\ 80 + FGstk <= GBstk.
Hypothesis Hcls : fgb2_cls (HS L A mem md) c w ht alloc maxa b0.

Local Notation s0s := (@K.s0s fx L A regs mem md).
Local Notation E0s := (@K.E0s fx regs w ht maxp pt fl).
Local Notation W1 := (K.W1 c f).
Local Notation Ex0 := K.Ex0.
Local Notation sp0 := (spZ regs).
Definition W2 (a : Z) : Prop := K.W1 c f a \/ ALLOC_PIXELS_G <= a < ALLOC_PIXELS_G + 8.
Definition Exg (_ : layout) (_ : astate) (a : Z) : Prop :=
  (0 <= a < alloc_ceiling /\ ~ in_img B a /\ ~ in_blk (HS L A mem md) a) \/ static_owned B a \/ (ms_ctx B <= a < ms_ctx B + CTX_SIZE).
Definition fgb2_args : Z * Z * Z * Z * Z * Z * Z * Z := (c, f, FFGB_DECODER, 200, w, ht, alloc, maxa).

(* fuzz_get_buffer2's call state: return address, stack, ABI precondition, arguments, and its precondition
   [G.fgb2_pre_full] (the success contract's, [S_fgb2_okb] / [Gb2Chainr2.S_fgb2_ok]), from sok_m2's state at M2 *)
Theorem fgb2_pre_M2 : forall E2 ms2,
  FI API s0s E0s 210 GBstk W1 Ex0 L A md E2 M2 ms2 -> (forall n, (n < 210)%nat -> ew E2 n = ew E0s n) ->
  getr (ms_regs ms2) 1 = Z_to_bv 64 (FG + 464) /\ spZ (ms_regs ms2) = sp0 - 80 /\
  call_pre_k B MR FGstk L A (ms_regs ms2) (ms_mem ms2) md /\ arg_regs (ms_regs ms2) [c; f] /\
  G.fgb2_pre_full (AL_PRE PIXDESC47 AL_JT47) b0 CA_av_buffer_default_free (HS L A (ms_mem ms2) md) fgb2_args.
Proof.
intros E2 ms2 HFI2 EA2.
pose proof Hpre as (Hro & Hfro & Hc0 & Hc1 & Hf0 & Hf1 & Ha0 & Ha1 & Hl0 & Hl1 & D1 & D2 & D3 & D4 & D5 & D6 &
  H12 & H16 & Hw4 & Hh4 & Hwh8 & Hcw4 & Hch4 & H136 & H408 & H536 & H720 & H792 & Rw & Rh & Rm & Hsz &
  H40 & H64 & H128 & H784 & H856 & Hsdp & Hi56 & Hp56 & Hvals & ((Hdf & Hd96) & _) & (pF & nF & HinF & HFb1 & HFb2) &
  (pC & nC & HinC & HCb1 & HCb2)).
cbn [h_mem h_L h_A] in HinF, HFb1, HFb2, HinC, HCb1, HCb2.
pose proof Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & Hlast).
destruct STK as (S1 & S2 & S3).
pose proof YM05.alloc_ceiling_val as ACV. pose proof eimg as EIMG.
unfold FP_STK in STKP.
assert (Hfw : forall i, 0 <= i < 424 -> writable_at zsegs mem (f + i) /\ ~ owned B L A (f + i)).
{ intros i Hi. destruct (mr_blocks B MR LAWS L A mem md pF nF (f - ptr_addr L pF + i) HMR HinF ltac:(lia)) as ([bb Hb] & _ & _ & Hn).
  replace (ptr_addr L pF + (f - ptr_addr L pF + i)) with (f + i) in Hb, Hn by lia.
  split; [unfold writable_at, wview; rewrite Hb; discriminate | exact Hn]. }
assert (FWM : forall m md', MR L A m md' -> forall x, f <= x < f + 424 -> writable_at zsegs m x).
{ intros m md' HM x Hx. destruct (mr_blocks B MR LAWS L A m md' pF nF (x - ptr_addr L pF) HM HinF ltac:(lia)) as ([bb Hb] & _).
  replace (ptr_addr L pF + (x - ptr_addr L pF)) with x in Hb by lia. unfold writable_at, wview. rewrite Hb. discriminate. }
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ regs) in Rsp.
assert (Ra0 : forall i v, nth_error [c; f; 0] i = Some v -> (i < 8)%nat -> getr regs (Z_to_bv 5 (10 + Z.of_nat i)) = Z_to_bv 64 v)
  by exact Harg.
assert (B2 : base_val E0s (Some 2%nat) = sp0) by (cbn [base_val]; unfold K.E0s; rewrite h_ew_r by lia; reflexivity).
assert (W10 : ew E0s 10 = Z_to_bv 64 c) by (unfold K.E0s; rewrite h_ew_r by lia; exact (Ra0 0%nat c eq_refl ltac:(lia))).
assert (W11 : ew E0s 11 = Z_to_bv 64 f) by (unfold K.E0s; rewrite h_ew_r by lia; exact (Ra0 1%nat f eq_refl ltac:(lia))).
assert (B10 : base_val E0s (Some 10%nat) = c) by (cbn [base_val]; rewrite W10; apply U64e; lia).
assert (B11 : base_val E0s (Some 11%nat) = f) by (cbn [base_val]; rewrite W11; apply U64e; lia).
assert (X200 : ew E0s 200 = Z_to_bv 64 w) by (unfold K.E0s; exact (h_ew_x regs _ (K.xs0 w ht maxp pt fl) 0)).
assert (X201 : ew E0s 201 = Z_to_bv 64 ht) by (unfold K.E0s; exact (h_ew_x regs _ (K.xs0 w ht maxp pt fl) 1)).
assert (DLOW : FFGB_DECODER + 192 <= AX_page_end /\ FFGB_DESC47 + 112 <= AX_page_end /\ AX_page_ro <= FFGB_DESC47 /\ AX_page_ro <= FFGB_DECODER)
  by (unfold FFGB_DECODER, FFGB_DESC47; lia).
assert (Wrange1 : forall a, scratch_k B GBstk (s_regs s0s) a \/ W1 a -> 0 <= a < 2 ^ 64)
  by (intros a [Ha|Ha]; [unfold scratch_k in Ha; change (s_regs s0s) with regs in Ha; lia | unfold K.W1 in Ha; lia]).
assert (NSW : forall x, c + 12 <= x < c + 880 \/ f <= x < f + 424 -> ~ (errno_addr B <= x < errno_addr B + 4)) by (intros x Hx Hs; lia).
assert (WIN : forall E' S a, (forall n, (n < 210)%nat -> ew E' n = ew E0s n) -> skB S = K.SKS -> in_win E' S a -> sp0 - 96 <= a < sp0 \/ W1 a).
{ intros E' S a EA SK (b & lo & hi & wl & wh & Ht & Ha). rewrite SK in Ht.
  destruct Ht as [Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]; injection Hq as <- <- <- <- <-; cbn [base_val] in Ha; try lia.
  - rewrite EA in Ha by lia. change (bv_unsigned (ew E0s 2)) with (base_val E0s (Some 2%nat)) in Ha. rewrite B2 in Ha. lia.
  - rewrite EA in Ha by lia. change (bv_unsigned (ew E0s 10)) with (base_val E0s (Some 10%nat)) in Ha. rewrite B10 in Ha. right. unfold K.W1. lia.
  - rewrite EA in Ha by lia. change (bv_unsigned (ew E0s 11)) with (base_val E0s (Some 11%nat)) in Ha. rewrite B11 in Ha. right. unfold K.W1. lia. }
assert (WINS : forall a, sp0 - 96 <= a < sp0 \/ W1 a -> scratch_k B GBstk (s_regs s0s) a \/ W1 a).
{ intros a [Ha|Ha]; [left; unfold scratch_k; change (s_regs s0s) with regs; left; lia | right; exact Ha]. }
assert (Hcw : forall i, 12 <= i < 144 -> ~ owned B L A (c + i)).
{ intros i Hi. destruct (mr_blocks B MR LAWS L A mem md pC nC (c - ptr_addr L pC + i) HMR HinC ltac:(lia)) as (_ & _ & _ & Hn).
  replace (ptr_addr L pC + (c - ptr_addr L pC + i)) with (c + i) in Hn by lia. exact Hn. }
assert (WINO : forall a, sp0 - 96 <= a < sp0 \/ W1 a -> in_user L A a \/ ~ owned B L A a).
{ intros a [Ha|Ha]; right; [intros Ho; pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho); lia|].
  unfold K.W1 in Ha. destruct Ha as [Ha|Ha]; [replace a with (f + (a - f)) by lia; exact (proj2 (Hfw (a - f) ltac:(lia)))
    | replace a with (c + (a - c)) by lia; exact (Hcw (a - c) ltac:(lia))]. }
assert (LOW : forall E S ms, FI API s0s E0s 210 GBstk W1 Ex0 L A md E S ms -> forall a, 0 <= a < alloc_ceiling ->
  ~ (errno_addr B <= a < errno_addr B + 4) -> ~ W1 a ->
  mbyte zsegs (ms_mem ms) a = mbyte zsegs mem a /\ (writable_at zsegs mem a <-> writable_at zsegs (ms_mem ms) a)).
{ intros E S ms (_ & _ & _ & Ho & _) a Ha He Hw.
  apply (Ho a); [lia | unfold scratch_k; change (s_regs s0s) with regs; lia | exact Hw | exact (fun q => q)]. }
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
  assert (Hspm : spZ (ms_regs ms) = sp0 - 80) by (unfold spZ at 1; rewrite G2; apply U64e; lia).
  split; [exact G1|]. split; [exact Hspm|]. unfold call_pre_k. rewrite Hspm.
  refine (conj HMR' (conj HWF (conj Hbd (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))));
    [rewrite G1; exact Hrz | rewrite Zminus_mod, Hsp16; reflexivity | lia | lia | | | | ].
  - intros x Hx. apply Hscr'. unfold scratch_k. change (s_regs s0s) with regs. left. lia.
  - rewrite (R 4%bv), R4. rewrite denot_off0, EA by lia. unfold K.E0s. rewrite h_ew_r by lia. exact Htp.
  - intros x Hx. apply Hscr'. unfold scratch_k. right. exact Hx.
  - intros Hf'. rewrite (init_done_of_block A (pF, nF) HWF HinF) in Hf'. discriminate. }
assert (SUB : forall (rg : bvmap 5 word) stk' x, spZ rg = sp0 - 80 -> 0 <= stk' -> 80 + stk' <= GBstk ->
  scratch_k B stk' rg x -> scratch_k B GBstk (s_regs s0s) x).
{ intros rg stk' x Hs Hs1 Hs2 Hx. unfold scratch_k in Hx |- *. rewrite Hs in Hx. change (s_regs s0s) with regs. lia. }
assert (REGOUT : forall E' S, (forall n, (n < 210)%nat -> ew E' n = ew E0s n) -> skB S = K.SKS ->
  forall r o, In r (ss_mem (bss S)) -> r_lo r <= o < r_hi r ->
  0 <= base_val E' (r_base r) + o < 2 ^ 64 /\ ~ (errno_addr B <= base_val E' (r_base r) + o < errno_addr B + 4) /\
  (r_base r = Some 2%nat /\ base_val E' (r_base r) = sp0 /\ -96 <= o < 0 \/ base_val E' (r_base r) + o < alloc_ceiling) /\
  (r_base r = Some 11%nat /\ base_val E' (r_base r) = f \/ ~ (f <= base_val E' (r_base r) + o < f + 424))).
{ intros E' S EA SK r o Hr Ho. apply (in_map skel) in Hr. change (map skel (ss_mem (bss S))) with (skB S) in Hr. rewrite SK in Hr.
  assert (Bx2 : base_val E' (Some 2%nat) = sp0) by (cbn [base_val]; rewrite EA by lia; exact B2).
  assert (Bxc : base_val E' (Some 10%nat) = c) by (cbn [base_val]; rewrite EA by lia; exact B10).
  assert (Bxf : base_val E' (Some 11%nat) = f) by (cbn [base_val]; rewrite EA by lia; exact B11).
  unfold skel in Hr.
  destruct Hr as [Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]; injection Hq as Hb Hlo Hhi _ _; rewrite <- Hlo, <- Hhi in Ho; rewrite <- Hb;
    rewrite ?Bx2, ?Bxc, ?Bxf; cbn [base_val].
  - destruct ERRNO_LOW. split; [lia|]. split; [lia|]. split; [left; tauto | right; lia].
  - pose proof (NSW (c + o) ltac:(lia)). split; [lia|]. split; [exact H|]. split; [right; lia | right; lia].
  - pose proof (NSW (f + o) ltac:(lia)). split; [lia|]. split; [exact H|]. split; [right; lia | left; tauto].
  - destruct (ffgb_ro_low o ltac:(apply ro_cell_in; exists FFGB_DECODER, 192; split; [right; left; reflexivity | lia])) as [Q1 Q2].
    split; [lia|]. split; [rewrite Z.add_0_l; exact Q2|]. split; [right; lia | right; lia].
  - destruct (ffgb_ro_low o ltac:(apply ro_cell_in; exists FFGB_DESC47, 112; split; [left; reflexivity | lia])) as [Q1 Q2].
    split; [lia|]. split; [rewrite Z.add_0_l; exact Q2|]. split; [right; lia | right; lia]. }
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh0 & Hlz & _).
destruct Hcls as (H24 & Hap & Hmap & Ral & Rma & Hbud & Hpix & Hjt & Hres & Hr1 & Hr2 & Hr3 & Hcst & (pC9 & nC9 & HinC9 & HC9a & HC9b)).
cbn [h_mem h_L h_A] in HinC9, HC9a, HC9b.
pose proof ap_page as (APg & AP0). pose proof ap_far as (AF1 & AF2 & AF3 & AF4 & AF5 & AF6).
pose proof ctx_page as CTXP.
destruct (CALLST E2 M2 ms2 (FG + 464) FGstk HFI2 EA2 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(lia) ltac:(lia)) as (G2 & Hspm2 & Hcp2).
pose proof HFI2 as (HS2 & _ & HMRc & _ & Hscr2 & HW2 & _). pose proof HS2 as ((HF2 & _) & _).
pose proof (st_okF_regs_ok zsegs E2 _ ms2 HF2) as R2. pose proof HF2 as (_ & _ & _ & _ & _ & _ & _ & HM2 & _).
assert (U200 : u E2 200 = w) by (unfold u; rewrite EA2 by lia; rewrite X200; apply U64e; lia).
assert (U201 : u E2 201 = ht) by (unfold u; rewrite EA2 by lia; rewrite X201; apply U64e; lia).
assert (Bf2 : base_val E2 (Some 11%nat) = f) by (cbn [base_val]; rewrite EA2 by lia; exact B11).
assert (CF2 : Forall (chunk_ok zsegs E2 (ms_mem ms2) f) frM2).
{ assert (Hn : nth_error (ss_mem (bss M2)) 2 = Some (nth 2 (ss_mem (bss M2)) sfr)) by (vm_compute; reflexivity).
  destruct (mem_ok_region zsegs E2 (ms_mem ms2) _ _ HM2 (nth_error_In _ _ Hn)) as (_ & _ & _ & Hc).
  replace (r_base (nth 2 (ss_mem (bss M2)) sfr)) with (Some 11%nat) in Hc by (vm_compute; reflexivity).
  rewrite Bf2, frM2_eq in Hc. exact Hc. }
assert (CF2' : forall ch, In ch frM2 -> chunk_ok zsegs E2 (ms_mem ms2) f ch) by (rewrite Forall_forall in CF2; exact CF2).
destruct frM2_has as (I104 & I108).
assert (F104 : fld4 (ms_mem ms2) (f + 104) w).
{ apply (chunk_fld4 E2 (ms_mem ms2) f 104 (K.negsh 200) w); [lia | exact (K.negsh_denot E2 200 w U200 Rw) | exact (CF2' _ I104)]. }
assert (F108 : fld4 (ms_mem ms2) (f + 108) ht).
{ apply (chunk_fld4 E2 (ms_mem ms2) f 108 (K.negsh 201) ht); [lia | exact (K.negsh_denot E2 201 ht U201 Rh) | exact (CF2' _ I108)]. }
set (hc := HS L A (ms_mem ms2) md).
assert (LOWc : forall a, 0 <= a < alloc_ceiling -> ~ (errno_addr B <= a < errno_addr B + 4) -> ~ W1 a ->
  mbyte zsegs (h_mem hc) a = mbyte zsegs (h_mem (HS L A mem md)) a)
  by (intros a Ha He Hw; exact (proj1 (LOW E2 M2 ms2 HFI2 a Ha He Hw))).
assert (K4 : forall a v, AX_page_end <= a \/ a + 4 <= AX_page_end -> 0 <= a -> a + 4 <= alloc_ceiling -> (a + 4 <= errno_addr B \/ errno_addr B + 4 <= a) ->
  (a + 4 <= f \/ f + 424 <= a) -> (a + 4 <= c + 140 \/ c + 144 <= a) -> h4 (HS L A mem md) a v -> h4 hc a v).
{ intros a v _ H0 H1 He Hf Hc' Hh. apply (h4_keep W1 (HS L A mem md) hc a v H0 H1); [|exact LOWc|exact Hh].
  intros i Hi. unfold K.W1. split; lia. }
assert (K8 : forall a v, 0 <= a -> a + 8 <= alloc_ceiling -> (a + 8 <= errno_addr B \/ errno_addr B + 4 <= a) ->
  (a + 8 <= f \/ f + 424 <= a) -> (a + 8 <= c + 140 \/ c + 144 <= a) -> h8 (HS L A mem md) a v -> h8 hc a v).
{ intros a v H0 H1 He Hf Hc' Hh. apply (h8_keep W1 (HS L A mem md) hc a v H0 H1); [|exact LOWc|exact Hh].
  intros i Hi. unfold K.W1. split; lia. }
assert (ROc : RO hc).
{ unfold RO. apply (img_ro_eq FFGB_RO (HS L A mem md) hc); [|exact Hro].
  intros x Hx. destruct (ffgb_ro_low x Hx) as [Q1 Q2]. pose proof (K.ffgb_ro_page x Hx).
  apply LOWc; [lia | exact Q2 | unfold K.W1; lia]. }
assert (EAP : ALLOC_PIXELS_G + 16 <= errno_addr B \/ errno_addr B + 4 <= ALLOC_PIXELS_G).
{ assert (C : (ALLOC_PIXELS_G + 16 <=? errno_addr B) || (errno_addr B + 4 <=? ALLOC_PIXELS_G) = true) by (vm_compute; reflexivity).
  apply orb_prop in C as [C|C]; apply Z.leb_le in C; lia. }
assert (MAP : MAX_ALLOC_PIXELS_G = ALLOC_PIXELS_G + 8) by (vm_compute; reflexivity).
assert (EJT : AL_JT47 + 4 <= errno_addr B \/ errno_addr B + 4 <= AL_JT47).
{ assert (C : (AL_JT47 + 4 <=? errno_addr B) || (errno_addr B + 4 <=? AL_JT47) = true) by (vm_compute; reflexivity).
  apply orb_prop in C as [C|C]; apply Z.leb_le in C; lia. }
assert (D24 : ro_cell FFGB_RO (FFGB_DECODER + 24)).
{ unfold ro_cell, FFGB_RO. apply Exists_cons_tl. apply Exists_cons_hd. cbn [fst snd]. unfold FFGB_DECODER. lia. }
destruct (ro_plain _ D24) as (D24a & D24b & D24c).
assert (Hinit : st_init_done A = true) by exact (init_done_of_block A (pF, nF) HWF HinF).
assert (Hfo : forall i, 0 <= i < 424 -> ~ owned B L A (f + i)) by (intros i Hi; exact (proj2 (Hfw i Hi))).
(* fuzz_get_buffer2's precondition at the call *)
assert (GPRE : G.fgb2_pre_full (AL_PRE PIXDESC47 AL_JT47) b0 CA_av_buffer_default_free hc fgb2_args).
{ unfold G.fgb2_pre_full, fgb2_args, fgb2_pre_ok, fgb2_pre_common.
  split; [split; [|]|].
  - refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj F104 (conj F108 (conj _ (conj _ _))))))))).
    + exact (K4 (c + 12) 0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) H12).
    + exact (K8 (c + 16) FFGB_DECODER ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) H16).
    + exact (K4 (c + 24) 200 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) H24).
    + exact (K4 (c + 136) 47 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) H136).
    + unfold h1. pose proof (img_ro_get FFGB_RO hc FFGB_DECODER 192 ROc ltac:(right; left; reflexivity) 24 ltac:(lia)) as Qd.
      cbn [h_mem hc] in Qd |- *. rewrite Qd. exact dec24.
    + exact (K8 ALLOC_PIXELS_G alloc ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hap).
    + rewrite MAP in Hmap |- *. exact (K8 (ALLOC_PIXELS_G + 8) maxa ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hmap).
    + split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [unfold FFGB_DECODER; lia|].
      split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
      split; [intros i Hi; exact (ap_w _ (ALLOC_PIXELS_G + i) ltac:(lia))|].
      split; [intros i Hi; exact (plain_not_owned API AX L A (ms_mem ms2) md _ HMRc (codec_ALLOC_img i ltac:(lia)) (codec_ALLOC_ctx i ltac:(lia)) (codec_ALLOC_static i ltac:(lia)))|].
      split; [exact Hinit|].
      split; [lia|]. split; [unfold FFGB_DECODER; lia|]. split; [unfold FFGB_DECODER; lia|].
      split; [lia|]. split; [lia|]. split; [unfold FFGB_DECODER in *; lia|].
      unfold AL_PRE. split; [lia|]. split; [lia|]. split; [exact (K4 (c + 24) 200 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) H24)|].
      split; [exact (K4 (c + 136) 47 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) H136)|].
      split; [exact (K4 (c + 720) 0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) H720)|].
      split; [rewrite AF6; exact (img_ro_get FFGB_RO hc FFGB_DESC47 112 ROc ltac:(left; reflexivity))|].
      split; [intros i Hi; unfold img_same in Hjt; rewrite <- (Hjt i Hi); apply LOWc; [lia | lia | unfold K.W1; lia]|].
      split; rewrite ?AF6; unfold FFGB_DESC47 in *; lia.
  - split; [exact Hbud|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [intros i Hi; exact (HW2 (f + i) ltac:(unfold K.W1; lia))|].
    split; [intros i Hi; exact (HW2 (f + 184 + i) ltac:(unfold K.W1; lia))|].
    split; [intros i Hi; exact (Hfo i ltac:(lia))|].
    split; [lia|]. split; [unfold FFGB_DECODER in *; lia|]. lia.
  - split; [exact Hpix|]. split; [exists pC9, nC9; unfold hc; cbn [h_L h_A]; split; [exact HinC9 | lia]|].
    split; [exists pF, nF; unfold hc; cbn [h_L h_A]; split; [exact HinF | lia]|]. split; [exact D24a|]. split; [exact D24b|].
    split; [intros x Hx; unfold g_cells2 in Hx; destruct Hx as [Hx|[Hx|[Hx|Hx]]];
             [lia | intros Hc'; apply D24c; replace (FFGB_DECODER + 24) with x by lia; exact Hc' | lia
              | replace x with (ALLOC_PIXELS_G + (x - ALLOC_PIXELS_G)) by lia; exact (codec_ALLOC_ctx (x - ALLOC_PIXELS_G) ltac:(lia))]|].
    split; [split; [exact Hres|]; split; [exact Hr1|]; split; [exact Hr2 | exact Hr3]|].
    split; [split; [lia|]|reflexivity].
    apply (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Ba2.consts_keep mem); [|exact Hcst].
    intros x (Px1 & Px2 & Px3 & Px4). pose proof (img_rng x Px1).
    destruct (LOW E2 M2 ms2 HFI2 x ltac:(lia) Px4 ltac:(unfold K.W1; lia)) as [Q1 Q2]. split; [exact Q1 | exact Q2]. }
split; [exact G2|]. split; [exact Hspm2|]. split; [exact Hcp2|]. split; [|exact GPRE].
intros i v Hn Hi. destruct i as [|[|i]]; cbn [nth_error] in Hn; [| | destruct i; discriminate Hn];
  injection Hn as <-; match goal with |- getr _ ?r = _ => rewrite (R2 r) end.
- replace (sr_get _ _) with (SOff 10 0) by (vm_compute; reflexivity). rewrite denot_off0, EA2 by lia. exact W10.
- replace (sr_get _ _) with (SOff 11 0) by (vm_compute; reflexivity). rewrite denot_off0, EA2 by lia. exact W11.
Qed.
End p.
End c.
End NativeWorldImage.
Print Assumptions fgb2_pre_M2.

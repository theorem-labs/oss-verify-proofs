(* SPDX-License-Identifier: MIT *)
(* FgbEnomemFlP: PROVED: ffgb_enomem2_fl_holds, ffgb_enomem_flP (any call flags); ffgb_enomem2_holds_of_fl (flags 0).
   Content: revision 3 (sets-rev3b): the budget-ENOMEM leg for ANY call flags efl: FgbEnomem2P's
   execution proof over set_a (a3 efl) S_ffgb_enomem2_P and FgbFail5P's mod-32 consequence retargeted at
   S_ff_get_buffer_nr_flP efl (frame clause hframe_nl).
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/FgbEnomemFlP.v (logical
   NativeWorld.Exp.Ffgb3.FgbEnomemFlP); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/the set's FgbEnomem2P and FgbFail5P (ffgb_enomem5_P) sources;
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame Y216Nest Y216NestArith.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv FnRet CallSiteK CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2Eng Gb2SpecN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import ImgRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbHarness.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Log Require Import AvLog.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LibEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import ZdenW FgbE FgbCall FgbEinval FgbEinv3 FgbUnref FgbProps FgbCsNeg FgbUnrefN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FgbEnomemE2P.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigS Require Import FgbProps2GS.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbProps2 FgbEinv4.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigE Require Import GbArithG.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import AlNP FgbRefuseP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require GbFmt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Params.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Fg2SpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2CbSpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import FfgbP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FfgbGenP FlagsP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require FgbEnomem2P FgbFail5P.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbDflt FgbFail5.
Import ListNotations.
Open Scope Z_scope.

Definition AP : Z := ALLOC_PIXELS_G.
Definition W0f (c f a : Z) : Prop := f <= a < f + 424 \/ c + 140 <= a < c + 144.
Definition W1f (c f a : Z) : Prop := W0f c f a \/ AP <= a < AP + 8.
(* the frame chunks at the av_frame_unref call give the NULL references *)
Lemma fd2_cover : cover_ok fdx_chunks fd2lit = true. Proof. vm_compute. reflexivity. Qed.
Lemma m4_refs : cover_ok (r_chunks (nth 2 (ss_mem (bss M4)) mfr)) fref0 = true. Proof. vm_compute. reflexivity. Qed.
(* the frame chunks at the props call give get_frame_defaults outside width / height *)
Definition fwh_ok (S : bx) : bool := cover_ok (r_chunks (nth 2 (ss_mem (bss S)) mfr)) fdef_wh2.


(* ---------- facts of the four leaves at the ff_decode_frame_props call (computation) ---------- *)
Definition Nl : list bx := [N0; N1; N2; N3].
Definition CBP : list (sk_t * (list (Z * Z) * list chunk)) := Eval vm_compute in combine (map skel (ss_mem (bss N0))) cs_fp.
Ltac leaf_go := intros S HS; destruct HS as [<-|[<-|[<-|[<-|[]]]]]; vm_compute; reflexivity.
Lemma lf_pc : forall S, In S Nl -> ss_pc (bss S) = FFGB_FRAME_PROPS. Proof. leaf_go. Qed.
Lemma lf_resv : forall S, In S Nl -> ss_resv (bss S) = None. Proof. leaf_go. Qed.
Lemma lf_at : forall S, In S Nl -> ss_atoms_ltF 328 (bss S) = true. Proof. leaf_go. Qed.
Lemma lf_len : forall S, In S Nl -> length cs_fp = length (ss_mem (bss S)). Proof. leaf_go. Qed.
Lemma lf_wf : forall S, In S Nl -> regions_wf (post_mem (ss_mem (bss S)) cs_fp ++ []) = true. Proof. leaf_go. Qed.
Lemma lf_r1 : forall S, In S Nl -> sr_get (ss_regs (bss S)) 1%bv = SLit (FG + 404). Proof. leaf_go. Qed.
Lemma lf_r2 : forall S, In S Nl -> sr_get (ss_regs (bss S)) 2%bv = SOff 2 (-80). Proof. leaf_go. Qed.
Lemma lf_r4 : forall S, In S Nl -> sr_get (ss_regs (bss S)) 4%bv = SOff 4 0. Proof. leaf_go. Qed.
Lemma lf_r10 : forall S, In S Nl -> sr_get (ss_regs (bss S)) 10%bv = SOff 10 0. Proof. leaf_go. Qed.
Lemma lf_r11 : forall S, In S Nl -> sr_get (ss_regs (bss S)) 11%bv = SOff 11 0. Proof. leaf_go. Qed.
Lemma lf_sk : forall S, In S Nl -> skB S = SKM. Proof. leaf_go. Qed.
Lemma lf_cb : forall S, In S Nl -> combine (map skel (ss_mem (bss S))) cs_fp = CBP. Proof. leaf_go. Qed.
Lemma lf_fwh : forall S, In S Nl -> fwh_ok S = true. Proof. leaf_go. Qed.
Lemma lf_base : forall S, In S Nl -> r_base (nth 2 (ss_mem (bss S)) mfr) = Some 11%nat /\ In (nth 2 (ss_mem (bss S)) mfr) (ss_mem (bss S)).
Proof. intros S HS; destruct HS as [<-|[<-|[<-|[<-|[]]]]]; (split; [vm_compute; reflexivity | apply nth_In; vm_compute; lia]). Qed.
Lemma lf_276 : forall S, In S Nl -> In (mkChunk 276 (CVal 4 (SOff 203 0))) (r_chunks (nth 2 (ss_mem (bss S)) mfr)).
Proof. intros S HS; destruct HS as [<-|[<-|[<-|[<-|[]]]]]; vm_compute; tauto. Qed.
Lemma lf_96 : forall S, In S Nl -> In (mkChunk 96 (CVal 8 (SOff 11 0))) (r_chunks (nth 2 (ss_mem (bss S)) mfr)).
Proof. intros S HS; destruct HS as [<-|[<-|[<-|[<-|[]]]]]; vm_compute; tauto. Qed.
Lemma lf_wh : forall S, In S Nl -> leaf_wh S.
Proof. intros S HS. pose proof leaves_wh as (Q0 & Q1 & Q2 & Q3). destruct HS as [<-|[<-|[<-|[<-|[]]]]]; assumption. Qed.
Lemma lf_pp : forall S, In S Nl -> PP S = P2.
Proof. intros S HS. pose proof pp_eq as (Q1 & Q2 & Q3). destruct HS as [<-|[<-|[<-|[<-|[]]]]]; [reflexivity | assumption ..]. Qed.
Lemma lf_fr : Forall (fun S' => ss_fregs (bss S') = ss_fregs (bss Q1c)) Nl. Proof. vm_compute. repeat constructor. Qed.
Lemma m2_wh : In (mkChunk 104 (CVal 4 (SOff 200 0))) (r_chunks (nth 2 (ss_mem (bss M2)) mfr)) /\
  In (mkChunk 108 (CVal 4 (SOff 201 0))) (r_chunks (nth 2 (ss_mem (bss M2)) mfr)).
Proof. vm_compute. split; tauto. Qed.
Lemma m4_96 : In (mkChunk 96 (CVal 8 (SOff 11 0))) (r_chunks (nth 2 (ss_mem (bss M4)) mfr)). Proof. vm_compute. tauto. Qed.

(* av_image_check_size2's acceptance of FFALIGN(w, 8) (the compiled mask) bounds an int width and the height *)
Lemma ffalign8_ge : forall w, 1 <= w < 2 ^ 31 -> ffalign8 w = 0 \/ w <= ffalign8 w.
Proof.
intros w Hw. unfold ffalign8.
assert (E : 2 ^ 31 - 8 = Z.land (- 2 ^ 3) (Z.ones 31)) by (vm_compute; reflexivity).
rewrite E, Z.land_assoc, land_pow2 by lia. rewrite Z.land_ones by lia. change (2 ^ 3) with 8.
set (q := (w + 7) / 8).
assert (Q1 : 8 * q <= w + 7) by (apply Z.mul_div_le; lia).
assert (Q2 : w + 7 < 8 * q + 8) by (pose proof (Z.mod_pos_bound (w + 7) 8 ltac:(lia)); pose proof (Z.div_mod (w + 7) 8 ltac:(lia)); unfold q; lia).
replace (q * 8) with (8 * q) by ring.
destruct (Z_lt_le_dec (8 * q) (2 ^ 31)) as [L|L].
- right. rewrite Z.mod_small by lia. lia.
- left. assert (q = 2 ^ 28) by lia. subst q. rewrite H. reflexivity.
Qed.
Lemma size2_dims_g : forall w ht maxp, 1 <= w < 2 ^ 31 -> size2_ok (ffalign8 w) ht maxp -> 1 <= w <= 2 ^ 21 /\ 1 <= ht <= 2 ^ 21.
Proof.
intros w ht maxp Hw (H1 & H2 & H3 & H4). destruct (ffalign8_ge w Hw) as [Z0|G]; [lia|]. split; nia.
Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

(* alloc_pixels lies in .bss: writable in every memory *)
Lemma ap_w : forall (m : word -> option byte) x, AP <= x < AP + 8 -> writable_at zsegs m x.
Proof.
intros m x Hx. unfold writable_at, wview. destruct (m _); [discriminate|].
assert (C : forallb (fun k => match find_segment zsegs (bv_unsigned (Z_to_bv 64 (AP + Z.of_nat k))) 1 with
  | Some seg => if seg_writable seg then match segment_byte_at (seg_bytes seg) (Z.to_N (bv_unsigned (Z_to_bv 64 (AP + Z.of_nat k)) - Z.of_N (seg_base seg))) with Some _ => true | None => false end else false
  | None => false end) (seq 0 8) = true) by (vm_compute; reflexivity).
rewrite forallb_forall in C. specialize (C (Z.to_nat (x - AP)) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in C by lia.
replace (AP + (x - AP)) with x in C by lia.
destruct (find_segment _ _ _) as [seg|]; [|discriminate]. destruct (seg_writable seg); [|discriminate].
destruct (segment_byte_at _ _); [discriminate | discriminate].
Qed.

Section c. Context {rc : RunCeil}.
(* a predicate that reads only memory below the ceiling, apart from errno and from the set X *)
Definition wst (P : hstate -> Prop) (X : Z -> Prop) : Prop :=
  forall h h', P h -> h_L h' = h_L h -> h_A h' = h_A h -> h_md h' = h_md h ->
    (forall a, 0 <= a < alloc_ceiling -> ~ (errno_addr B <= a < errno_addr B + 4) -> ~ X a ->
       mbyte zsegs (h_mem h') a = mbyte zsegs (h_mem h) a) -> P h'.

(* ff_decode_frame_props' precondition without its frame clauses (those come from the engine state) *)
Definition fp_ctx (h : hstate) (a : Z * Z * Z * Z) : Prop :=
  let '(c, f, avci, lpp) := a in
  IMG_RO FP_RO h /\
  (AX_page_end <= c \/ 4096 <= c /\ c + 880 <= AX_page_ro) /\ c + 880 <= alloc_ceiling /\
  (AX_page_end <= f \/ 4096 <= f /\ f + 424 <= AX_page_ro) /\ f + 424 <= alloc_ceiling /\
  (AX_page_end <= avci \/ 4096 <= avci /\ avci + 64 <= AX_page_ro) /\ avci + 64 <= alloc_ceiling /\
  (AX_page_end <= lpp \/ 4096 <= lpp /\ lpp + 104 <= AX_page_ro) /\ lpp + 104 <= alloc_ceiling /\
  (c + 880 <= f \/ f + 424 <= c) /\ (c + 880 <= avci + 56 \/ avci + 64 <= c) /\ (c + 880 <= lpp \/ lpp + 104 <= c) /\
  (f + 424 <= avci + 56 \/ avci + 64 <= f) /\ (f + 424 <= lpp \/ lpp + 104 <= f) /\ (avci + 64 <= lpp \/ lpp + 104 <= avci + 56) /\
  h4 h (c + 12) 0 /\ h8 h (c + 16) FFGB_DECODER /\ h8 h (c + 40) avci /\ h4 h (c + 64) 0 /\ h8 h (c + 128) (2 ^ 32) /\
  h4 h (c + 784) 0 /\ h4 h (c + 856) 0 /\ (exists sdp, 0 <= sdp < 2 ^ 64 /\ h8 h (c + 776) sdp) /\
  h8 h (avci + 56) lpp /\ h4 h (lpp + 56) 0 /\
  (exists pf v1 v2 v3 v4 v5 v6 pts dur pfl, fp_vals h c lpp pf v1 v2 v3 v4 v5 v6 pts dur pfl).
(* (the old fp_pre_of, into FgbProps.fp_pre, is gone: fp_pre's placement clauses are the strong ones) *)
Lemma fp_pre2g_of : forall h c f avci lpp, fp_ctx h (c, f, avci, lpp) ->
  (exists w ht, h4 h (f + 104) w /\ h4 h (f + 108) ht /\ 1 <= w < 2 ^ 31 /\ 1 <= ht < 2 ^ 31) ->
  (forall E, Forall (chunk_ok zsegs E (h_mem h) f) fdef_wh2) -> h8 h (f + 96) f ->
  (exists p n, In (p, n) (user_blocks (h_A h)) /\ ptr_addr (h_L h) p <= f /\ f + 424 <= ptr_addr (h_L h) p + n) ->
  (exists fl, 0 <= fl < 2 ^ 31 /\ h4 h (f + 276) fl) ->
  fp_pre2g h (c, f, avci, lpp).
Proof.
intros h c f avci lpp (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14 & X15 & X16 & X17 & X18 & X19 &
  X20 & X21 & X22 & X23 & X24 & X25 & X26) Y1 Y2 Y3 Y4 Y5.
unfold fp_pre2g. tauto.
Qed.

(* the transport of fixed-size fields *)
Lemma h4_keep : forall (X : Z -> Prop) h h' a v, 0 <= a -> a + 4 <= alloc_ceiling ->
  (forall i, 0 <= i < 4 -> ~ (errno_addr B <= a + i < errno_addr B + 4) /\ ~ X (a + i)) ->
  (forall a, 0 <= a < alloc_ceiling -> ~ (errno_addr B <= a < errno_addr B + 4) -> ~ X a -> mbyte zsegs (h_mem h') a = mbyte zsegs (h_mem h) a) ->
  h4 h a v -> h4 h' a v.
Proof.
intros X h h' a v H0 H1 HX E H. unfold h4, fld4 in *. intros k Hk. destruct (HX (Z.of_nat k) ltac:(lia)) as [N1 N2].
rewrite E by (try lia; exact N1 || exact N2). exact (H k Hk).
Qed.
Lemma h8_keep : forall (X : Z -> Prop) h h' a v, 0 <= a -> a + 8 <= alloc_ceiling ->
  (forall i, 0 <= i < 8 -> ~ (errno_addr B <= a + i < errno_addr B + 4) /\ ~ X (a + i)) ->
  (forall a, 0 <= a < alloc_ceiling -> ~ (errno_addr B <= a < errno_addr B + 4) -> ~ X a -> mbyte zsegs (h_mem h') a = mbyte zsegs (h_mem h) a) ->
  h8 h a v -> h8 h' a v.
Proof.
intros X h h' a v H0 H1 HX E H. unfold h8, fld8, word_mem in *. intros k Hk. destruct (HX (Z.of_nat k) ltac:(lia)) as [N1 N2].
rewrite E by (try lia; exact N1 || exact N2). exact (H k Hk).
Qed.
Lemma eimg : AX_page_ro <= errno_addr B /\ errno_addr B + 4 <= AX_page_end.
Proof.
assert (H : in_img B (errno_addr B + 3)) by (apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.CallKit.errno_img; lia).
assert (H0 : in_img B (errno_addr B)) by (apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.CallKit.errno_img; lia).
pose proof (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.CallKit.img_rng _ H). pose proof (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.CallKit.img_rng _ H0). lia.
Qed.
Lemma fp_ro_low : forall x, ro_cell FP_RO x -> AX_page_ro <= x /\ x + 1 <= AX_page_end /\ ~ (errno_addr B <= x < errno_addr B + 4) /\ ~ (AP <= x < AP + 8).
Proof.
intros x Hx. apply ro_cell_in in Hx as (a & n & Hin & Hr).
assert (C : forallb (fun an => (AX_page_ro <=? fst an) && (fst an + snd an <=? AX_page_end) &&
   ((fst an + snd an <=? errno_addr B) || (errno_addr B + 4 <=? fst an)) &&
   ((fst an + snd an <=? AP) || (AP + 8 <=? fst an))) FP_RO = true) by (vm_compute; reflexivity).
rewrite forallb_forall in C. specialize (C (a, n) Hin). cbn [fst snd] in C.
apply andb_prop in C as [C C4]. apply andb_prop in C as [C C3]. apply andb_prop in C as [C1 C2]. apply Z.leb_le in C1. apply Z.leb_le in C2.
apply orb_prop in C3 as [C3|C3]; apply orb_prop in C4 as [C4|C4]; apply Z.leb_le in C3; apply Z.leb_le in C4; lia.
Qed.

Lemma fp_ctx_st : forall c f avci lpp, wst (fun h => fp_ctx h (c, f, avci, lpp)) (W1f c f).
Proof.
intros c f avci lpp h h' (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14 & X15 & H12 & H16 & H40 & H64 & H128 &
  H784 & H856 & (sdp & Hsdp & H776) & Hi56 & Hp56 & (pf & v1 & v2 & v3 & v4 & v5 & v6 & pts & dur & pfl & Hv)) _ _ _ E.
pose proof YM05.alloc_ceiling_val as ACV. pose proof eimg as EI.
assert (APv : AX_page_ro <= AP /\ AP + 8 <= AX_page_end) by (unfold AP, ALLOC_PIXELS_G; lia).
destruct Hv as (V0 & V1 & V2 & V3 & V4 & V5 & V6 & V7 & V8 & V9 & R).
unfold W1f, W0f in E.
assert (K4 : forall a v, 0 <= a /\ (AX_page_end <= a \/ a + 4 <= AX_page_ro) -> a + 4 <= alloc_ceiling -> ~ (c + 140 < a + 4 /\ a < c + 144) -> (a + 4 <= f \/ f + 424 <= a) -> h4 h a v -> h4 h' a v).
{ intros a v Ha1 Ha2 Hc Hf Hh. apply (h4_keep (W1f c f) h h' a v ltac:(lia) Ha2); [|exact E|exact Hh].
  intros i Hi. unfold W1f, W0f. split; lia. }
assert (K8 : forall a v, 0 <= a /\ (AX_page_end <= a \/ a + 8 <= AX_page_ro) -> a + 8 <= alloc_ceiling -> ~ (c + 140 < a + 8 /\ a < c + 144) -> (a + 8 <= f \/ f + 424 <= a) -> h8 h a v -> h8 h' a v).
{ intros a v Ha1 Ha2 Hc Hf Hh. apply (h8_keep (W1f c f) h h' a v ltac:(lia) Ha2); [|exact E|exact Hh].
  intros i Hi. unfold W1f, W0f. split; lia. }
refine (conj _ (conj X2 (conj X3 (conj X4 (conj X5 (conj X6 (conj X7 (conj X8 (conj X9 (conj X10 (conj X11 (conj X12 (conj X13 (conj X14 (conj X15 _)))))))))))))));
  [apply (img_ro_eq FP_RO h h'); [|exact X1]; intros x Hx; destruct (fp_ro_low x Hx) as (R1 & R2 & R3 & R4); apply E; lia|].
split; [apply K4; [lia|lia|lia|lia|exact H12]|]. split; [apply K8; [lia|lia|lia|lia|exact H16]|].
split; [apply K8; [lia|lia|lia|lia|exact H40]|]. split; [apply K4; [lia|lia|lia|lia|exact H64]|].
split; [apply K8; [lia|lia|lia|lia|exact H128]|]. split; [apply K4; [lia|lia|lia|lia|exact H784]|].
split; [apply K4; [lia|lia|lia|lia|exact H856]|]. split; [exists sdp; split; [exact Hsdp | apply K8; [lia|lia|lia|lia|exact H776]]|].
split; [apply K8; [lia|lia|lia|lia|exact Hi56]|]. split; [apply K4; [lia|lia|lia|lia|exact Hp56]|].
exists pf, v1, v2, v3, v4, v5, v6, pts, dur, pfl.
split; [apply K4; [lia|lia|lia|lia|exact V0]|]. split; [apply K4; [lia|lia|lia|lia|exact V1]|].
split; [apply K4; [lia|lia|lia|lia|exact V2]|]. split; [apply K4; [lia|lia|lia|lia|exact V3]|].
split; [apply K4; [lia|lia|lia|lia|exact V4]|]. split; [apply K4; [lia|lia|lia|lia|exact V5]|].
split; [apply K4; [lia|lia|lia|lia|exact V6]|]. split; [apply K8; [lia|lia|lia|lia|exact V7]|].
split; [apply K8; [lia|lia|lia|lia|exact V8]|]. split; [apply K4; [lia|lia|lia|lia|exact V9]|]. exact R.
Qed.

(* ---------- the contract ---------- *)
Variables (LOGpre : hstate -> Z -> Prop) (ALstk : Z) (ALpre : hstate -> Z -> Prop) (EMstk : Z).
Variable efl : Z.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.
Variables (CSstk LOGstk FUstk : Z).
Hypothesis CS : s_holds API (S_check_size2_pos CSstk) FFGB_CHECK_SIZE2.
Hypothesis FP : s_holds API S_frame_props_c2g FFGB_FRAME_PROPS.
Hypothesis GB2 : s_holds API (S_fgb2_refuse_P ALstk ALpre) FGB2.
Hypothesis LOG : s_holds API (@S_av_log native_image_ctx LOGstk LOGpre) AV_LOG.
Hypothesis FU : s_holds API (S_frame_unref_nobuf FUstk fu_pre_n) FFGB_FRAME_UNREF.
Hypothesis AL_st : forall c f, (AX_page_end <= c \/ 4096 <= c /\ c + 880 <= AX_page_ro) -> c + 880 <= alloc_ceiling ->
  (AX_page_end <= f \/ 4096 <= f /\ f + 424 <= AX_page_ro) -> (c + 880 <= f \/ f + 424 <= c) ->
  wst (fun h => ALpre h c) (W1f c f).
Hypothesis LOG_st : forall c f, (AX_page_end <= c \/ 4096 <= c /\ c + 880 <= AX_page_ro) -> c + 880 <= alloc_ceiling ->
  (AX_page_end <= f \/ 4096 <= f /\ f + 424 <= AX_page_ro) -> (c + 880 <= f \/ f + 424 <= c) ->
  wst (fun h => LOGpre h c) (W1f c f).
Hypothesis STK : 0 <= CSstk /\ 0 <= ALstk /\ 0 <= LOGstk /\ 0 <= FUstk /\ 80 + CSstk <= EMstk /\ 80 + FP_STK <= EMstk /\
  80 + (176 + ALstk) <= EMstk /\ 80 + LOGstk <= EMstk /\ 80 + FUstk <= EMstk.
Local Notation SM := (set_a (a3 efl) (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FgbEnomem2P.S_ffgb_enomem2_P LOGpre ALpre EMstk)).

Lemma ap_errno : AP + 16 <= errno_addr B \/ errno_addr B + 4 <= AP.
Proof.
assert (C : (AP + 16 <=? errno_addr B) || (errno_addr B + 4 <=? AP) = true) by (vm_compute; reflexivity).
apply orb_prop in C as [C|C]; apply Z.leb_le in C; lia.
Qed.

Theorem ffgb_enomem2_fl_holds : s_holds API SM FG.
Proof.
intros [fx L A regs mem md] [[[c f] w] ht] ((Hfrm & Harg & Hcp) & Hfp & Hpre).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FgbEnomem2P.S_ffgb_enomem2_P set_a a3] in Hfrm, Harg, Hcp, Hfp, Hpre |- *.
destruct Hpre as (Hro & Hc0 & Hc1 & Hf0 & Hf1 & Dcf & H12 & H16 & Hw4 & Hh4 & Hcw4 & Hch4 & H136 & H408 & H536 & H720 & Rw0 & Rh0 &
  (maxp & Hmp8 & Hsz2) & (avci & lpp & Hfpc) & (cid & alloc & maxa & H24 & Rcid & Hd24 & Hap & Hmap & Ralloc & Rmaxa & Hbud) &
  Hapo & Hal & Hlog & (Hdf & (fl & Rfl & H276)) & Hinit & (pF & nF & HinF & HFb1 & HFb2) & (pC & nC & HinC & HCb1 & HCb2)).
cbn [h_mem h_L h_A] in Hinit, HinF, HFb1, HFb2, HinC, HCb1, HCb2, Hapo.
destruct Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
destruct STK as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9).
pose proof YM05.alloc_ceiling_val as ACV. pose proof eimg as EI. pose proof ap_errno as APe.
assert (APv : AX_page_ro <= AP /\ AP + 16 <= AX_page_end) by (unfold AP, ALLOC_PIXELS_G; lia).
assert (DEC : AX_page_ro <= FFGB_DECODER /\ FFGB_DECODER + 192 <= AX_page_end) by (unfold FFGB_DECODER; lia).
assert (Hsz2' := Hsz2). destruct Hsz2' as (Q1w & Q1h & _ & Q1p).
pose proof (size2_dims_g w ht maxp Rw0 Hsz2) as (Rw & Rh).
(* the frame and avctx->sw_pix_fmt lie in live blocks: writable, not allocator-owned *)
assert (Hfw : forall i, 0 <= i < 424 -> writable_at zsegs mem (f + i) /\ ~ owned B L A (f + i)).
{ intros i Hi. destruct (mr_blocks B MR LAWS L A mem md pF nF (f - ptr_addr L pF + i) HMR HinF ltac:(lia)) as ([bb Hb] & _ & _ & Hn).
  replace (ptr_addr L pF + (f - ptr_addr L pF + i)) with (f + i) in Hb, Hn by lia.
  split; [unfold writable_at, wview; rewrite Hb; discriminate | exact Hn]. }
assert (Hcw : forall i, 0 <= i < 4 -> writable_at zsegs mem (c + 140 + i) /\ ~ owned B L A (c + 140 + i)).
{ intros i Hi. destruct (mr_blocks B MR LAWS L A mem md pC nC (c + 140 - ptr_addr L pC + i) HMR HinC ltac:(lia)) as ([bb Hb] & _ & _ & Hn).
  replace (ptr_addr L pC + (c + 140 - ptr_addr L pC + i)) with (c + 140 + i) in Hb, Hn by lia.
  split; [unfold writable_at, wview; rewrite Hb; discriminate | exact Hn]. }
(* every byte of the frame stays writable while the frame's block is live (the layout / allocator state are fixed) *)
assert (FWM : forall m md', MR L A m md' -> forall x, f <= x < f + 424 -> writable_at zsegs m x).
{ intros m md' HM x Hx. destruct (mr_blocks B MR LAWS L A m md' pF nF (x - ptr_addr L pF) HM HinF ltac:(lia)) as ([bb Hb] & _).
  replace (ptr_addr L pF + (x - ptr_addr L pF)) with x in Hb by lia. unfold writable_at, wview. rewrite Hb. discriminate. }
set (sp := spZ regs) in *.
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ regs) sp in Rsp.
assert (Ra0 : forall i v, nth_error [c; f; efl] i = Some v -> (i < 8)%nat -> getr regs (Z_to_bv 5 (10 + Z.of_nat i)) = Z_to_bv 64 v)
  by exact Harg.
set (xs3 := fun n : nat => match n with 0%nat => Z_to_bv 64 w | 1%nat => Z_to_bv 64 ht | 3%nat => Z_to_bv 64 fl | _ => Z_to_bv 64 maxp end).
set (E0 := h_env regs fp_regs xs3).
assert (B2 : base_val E0 (Some 2%nat) = sp) by (cbn [base_val]; unfold E0; rewrite h_ew_r by lia; reflexivity).
assert (W10 : ew E0 10 = Z_to_bv 64 c) by (unfold E0; rewrite h_ew_r by lia; exact (Ra0 0%nat c eq_refl ltac:(lia))).
assert (W11 : ew E0 11 = Z_to_bv 64 f) by (unfold E0; rewrite h_ew_r by lia; exact (Ra0 1%nat f eq_refl ltac:(lia))).
assert (B10 : base_val E0 (Some 10%nat) = c) by (cbn [base_val]; rewrite W10; apply U64e; lia).
assert (B11 : base_val E0 (Some 11%nat) = f) by (cbn [base_val]; rewrite W11; apply U64e; lia).
assert (X200 : ew E0 200 = Z_to_bv 64 w) by (unfold E0; exact (h_ew_x regs fp_regs xs3 0)).
assert (X201 : ew E0 201 = Z_to_bv 64 ht) by (unfold E0; exact (h_ew_x regs fp_regs xs3 1)).
assert (X202 : ew E0 202 = Z_to_bv 64 maxp) by (unfold E0; exact (h_ew_x regs fp_regs xs3 2)).
assert (X203 : ew E0 203 = Z_to_bv 64 fl) by (unfold E0; exact (h_ew_x regs fp_regs xs3 3)).
assert (Img : ro_same (HS L A mem md) FFGB_DECODER 192) by (apply (img_ro_get FFGB_RO _ FFGB_DECODER 192 Hro); right; left; reflexivity).
set (s0 := FS fx L A regs mem md).
set (W0 := W0f c f).
set (W1 := W1f c f).
assert (Wdec0 : forall a, W0 a \/ ~ W0 a) by (intros a; unfold W0, W0f; lia).
assert (Wdec1 : forall a, W1 a \/ ~ W1 a) by (intros a; unfold W1, W1f, W0f; lia).
assert (W01 : forall a, W0 a -> W1 a) by (intros a Ha; left; exact Ha).
assert (WLO : forall a, W1 a -> 0 <= a < alloc_ceiling /\ ~ (errno_addr B <= a < errno_addr B + 4))
  by (intros a Ha; unfold W1, W1f, W0f in Ha; lia).
assert (Wrange0 : forall a, scratch_k B EMstk (s_regs s0) a \/ W0 a -> 0 <= a < 2 ^ 64)
  by (intros a [Ha|Ha]; [unfold scratch_k in Ha; change (s_regs s0) with regs in Ha; fold sp in Ha; destruct ERRNO_LOW; lia | unfold W0, W0f in Ha; lia]).
assert (Wrange1 : forall a, scratch_k B EMstk (s_regs s0) a \/ W1 a -> 0 <= a < 2 ^ 64)
  by (intros a [Ha|Ha]; [unfold scratch_k in Ha; change (s_regs s0) with regs in Ha; fold sp in Ha; destruct ERRNO_LOW; lia | unfold W1, W1f, W0f in Ha; lia]).
set (Ex := fun (_ : layout) (_ : astate) (_ : Z) => False).
set (ms0 := @mkst fx regs (Z_to_bv 64 FG) mem (seg_rom zsegs)).
destruct Hdf as (Hdc & Hd96).
assert (HFI0 : FI API s0 E0 210 EMstk W0 Ex L A md E0 m_inv ms0).
{ split; [|split; [apply env_agree_refl|split; [exact HMR|split; [|split; [|split]]]]].
  - split; [split|].
    + unfold st_okF. cbn [m_inv bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot].
      rewrite frs_h. split; [apply h_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Hfrm|]. split; [reflexivity|]. split; [apply h_regs_ok|]. split.
      * split; [reflexivity|]. split.
        -- constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]];
             unfold region_ok; cbn [mstk mctx mfr edec r_base r_lo r_hi r_wlo r_whi r_chunks].
           ++ rewrite B2. split; [lia|]. split; [lia|]. split; [intros o Ho; apply Hstkw; lia | constructor].
           ++ rewrite B10. split; [lia|]. split; [lia|].
              split; [intros o Ho; replace (c + o) with (c + 140 + (o - 140)) by lia; exact (proj1 (Hcw (o - 140) ltac:(lia)))|].
              unfold mctx_chunks.
              constructor; [apply chunk4_lit; [lia | exact H12]|].
              constructor; [apply chunk8_lit; [lia | exact H16]|].
              constructor; [apply (chunk4_ok E0 _ c 112 200 w); [lia | exact X200 | exact Hw4]|].
              constructor; [apply (chunk4_ok E0 _ c 116 201 ht); [lia | exact X201 | exact Hh4]|].
              constructor; [apply (chunk4_ok E0 _ c 120 200 w); [lia | exact X200 | exact Hcw4]|].
              constructor; [apply (chunk4_ok E0 _ c 124 201 ht); [lia | exact X201 | exact Hch4]|].
              constructor; [apply chunk4_lit; [lia | exact H136]|].
              constructor; [apply chunk8_lit; [unfold FGB2; lia | exact H408]|].
              constructor; [apply chunk8_lit; [lia | exact H536]|].
              constructor; [apply chunk4_lit; [lia | exact H720]|].
              constructor; [apply (chunk8_ok E0 _ c 792 202 maxp); [lia | exact X202 | exact Hmp8]|]. constructor.
           ++ rewrite B11. split; [lia|]. split; [lia|]. split; [intros o Ho; exact (proj1 (Hfw o Ho))|].
              change fd2_chunks with (fd2lit ++ [mkChunk 276 (CVal 4 (SOff 203 0)); mkChunk 96 (CVal 8 (SOff 11 0))]). apply Forall_app.
              split; [exact (cover_chunks E0 E0 mem f fdx_chunks fd2lit fd2_cover (Hdc E0))|].
              constructor; [apply (chunk4_ok E0 mem f 276 203 fl); [lia | exact X203 | exact H276]|].
              constructor; [|constructor]. apply (chunk8_ok E0 mem f 96 11 f); [lia | exact W11 | exact Hd96].
           ++ cbn [base_val]. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
              constructor; [|constructor].
              intros i Hi. cbn [c_len c_val cv_len c_off] in Hi |- *. cbn [cbyte]. rewrite Z.add_0_l.
              pose proof (Img i Hi) as Q. pose proof (img_some_d2 i Hi) as Sm.
              destruct (img_byte zsegs (FFGB_DECODER + i)) as [b|] eqn:Eb; [|contradiction].
              exists b. split; [reflexivity|]. cbn [hs h_mem] in Q. exact Q.
        -- cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint.
           cbn [mstk mctx mfr edec r_base r_lo r_hi]. rewrite B2, B10, B11. cbn [base_val].
           repeat split; lia.
      * split; [|split; exact I]. cbn [atoms_ok m_facts f_atoms]. unfold afact_ok. rewrite X200, X201, X202, X203.
        rewrite !Z_to_bv_unsigned, !bv_wrap_small by (unfold bv_modulus; cbn; lia). cbn. repeat split; lia.
    + split; [constructor|]. split; [constructor|]. split; [constructor|]. intros i j x y _ Hi. destruct i; discriminate.
    + split; [constructor|]. split; constructor.
  - intros a _ _ _ _. cbn. split; [reflexivity | tauto].
  - intros x Hx. unfold scratch_k in Hx. change (s_regs s0) with regs in Hx. fold sp in Hx. destruct Hx as [Hx|Hx]; [apply Hstkw; exact Hx | apply Herr; exact Hx].
  - intros x Hx. unfold W0, W0f in Hx. destruct Hx as [Hx|Hx].
    + replace x with (f + (x - f)) by lia. exact (proj1 (Hfw (x - f) ltac:(lia))).
    + replace x with (c + 140 + (x - c - 140)) by lia. exact (proj1 (Hcw (x - c - 140) ltac:(lia))).
  - split; [exact Hfrm | intros r; reflexivity]. }
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh0 & Hlz & _).
change (SR zsegs (mkCfg ms0 md) (fc_out (to_fc API SM) s0 (c, f, w, ht))).
(* ---- facts that hold at every state of the walk ---- *)
assert (WIN : forall E' S a, (forall n, (n < 210)%nat -> ew E' n = ew E0 n) -> skB S = SKM -> in_win E' S a -> sp - 80 <= a < sp \/ W0 a).
{ intros E' S a EA SK (b & lo & hi & wl & wh & Ht & Ha). rewrite SK in Ht.
  destruct Ht as [Hq|[Hq|[Hq|[Hq|[]]]]]; injection Hq as <- <- <- <- <-; cbn [base_val] in Ha; try lia;
    rewrite EA in Ha by lia.
  - change (bv_unsigned (ew E0 2)) with (base_val E0 (Some 2%nat)) in Ha. rewrite B2 in Ha. left. lia.
  - change (bv_unsigned (ew E0 10)) with (base_val E0 (Some 10%nat)) in Ha. rewrite B10 in Ha. right. unfold W0, W0f. lia.
  - change (bv_unsigned (ew E0 11)) with (base_val E0 (Some 11%nat)) in Ha. rewrite B11 in Ha. right. unfold W0, W0f. lia. }
assert (WINS : forall (W : Z -> Prop) a, (forall x, W0 x -> W x) -> sp - 80 <= a < sp \/ W0 a -> scratch_k B EMstk (s_regs s0) a \/ W a).
{ intros W a HW [Ha|Ha]; [left; unfold scratch_k; change (s_regs s0) with regs; fold sp; left; lia | right; exact (HW a Ha)]. }
assert (WINO : forall a, sp - 80 <= a < sp \/ W0 a -> in_user L A a \/ ~ owned B L A a).
{ intros a [Ha|Ha]; right; [intros Ho; pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho); lia|].
  unfold W0, W0f in Ha. destruct Ha as [Ha|Ha].
  - replace a with (f + (a - f)) by lia. exact (proj2 (Hfw (a - f) ltac:(lia))).
  - replace a with (c + 140 + (a - c - 140)) by lia. exact (proj2 (Hcw (a - c - 140) ltac:(lia))). }
assert (DLOW : forall i, 0 <= i < 192 -> 0 <= FFGB_DECODER + i < CEIL_MIN /\ ~ (errno_addr B <= FFGB_DECODER + i < errno_addr B + 4)).
{ intros i Hi. apply ffgb_ro_low. apply ro_cell_in. exists FFGB_DECODER, 192. split; [right; left; reflexivity | lia]. }
(* the regions lie outside any callee's scratch area, errno and alloc_pixels *)
assert (REGOUT : forall E' S, (forall n, (n < 210)%nat -> ew E' n = ew E0 n) -> skB S = SKM ->
  forall r o, In r (ss_mem (bss S)) -> r_lo r <= o < r_hi r -> forall stk', 0 <= stk' -> 80 + stk' <= EMstk ->
  0 <= base_val E' (r_base r) + o < 2 ^ 64 /\
  ~ (sp - 80 - stk' <= base_val E' (r_base r) + o < sp - 80) /\
  ~ (errno_addr B <= base_val E' (r_base r) + o < errno_addr B + 4) /\
  ~ (AP <= base_val E' (r_base r) + o < AP + 8) /\
  (f <= base_val E' (r_base r) + o < f + 424 -> r_base r = Some 11%nat)).
{ intros E' S EA SK r o Hr Ho stk' Hs' Hs2'. apply (in_map skel) in Hr. change (map skel (ss_mem (bss S))) with (skB S) in Hr. rewrite SK in Hr.
  assert (Bx2 : base_val E' (Some 2%nat) = sp) by (cbn [base_val]; rewrite EA by lia; exact B2).
  assert (Bxc : base_val E' (Some 10%nat) = c) by (cbn [base_val]; rewrite EA by lia; exact B10).
  assert (Bxf : base_val E' (Some 11%nat) = f) by (cbn [base_val]; rewrite EA by lia; exact B11).
  unfold skel in Hr.
  destruct Hr as [Hq|[Hq|[Hq|[Hq|[]]]]]; injection Hq as Hb Hlo Hhi _ _; rewrite <- Hb in *; rewrite <- Hlo, <- Hhi in Ho;
    rewrite ?Bx2, ?Bxc, ?Bxf; cbn [base_val].
  - destruct ERRNO_LOW. repeat split; first [lia | intros ?; exfalso; lia].
  - repeat split; first [lia | intros ?; exfalso; lia].
  - repeat split; first [lia | intros _; reflexivity].
  - destruct (DLOW (o - FFGB_DECODER) ltac:(lia)) as [D1 D2]. replace (FFGB_DECODER + (o - FFGB_DECODER)) with o in D2 by lia.
    unfold FFGB_DECODER, AP, ALLOC_PIXELS_G in *. repeat split; first [lia | intros ?; exfalso; lia]. }
(* memory below the ceiling, errno and the write set apart, is the entry memory *)
assert (KEEP : forall (W : Z -> Prop) E S ms, FnInv.FI API s0 E0 210 EMstk W Ex L A md E S ms -> forall a, 0 <= a < alloc_ceiling ->
  ~ (errno_addr B <= a < errno_addr B + 4) -> ~ W a -> mbyte zsegs (ms_mem ms) a = mbyte zsegs mem a).
{ intros W E S ms (_ & _ & _ & Ho & _) a Ha He Hw.
  apply (Ho a); [lia | unfold scratch_k; change (s_regs s0) with regs; fold sp; lia | exact Hw | exact (fun q => q)]. }
assert (PRESW : forall (W : Z -> Prop) E S ms (P : hstate -> Prop), FnInv.FI API s0 E0 210 EMstk W Ex L A md E S ms ->
  (forall a, W a -> W1 a) -> wst P W1 -> P (HS L A mem md) -> P (HS L A (ms_mem ms) md)).
{ intros W E S ms P HFI HW HP H. apply (HP (HS L A mem md) (HS L A (ms_mem ms) md) H eq_refl eq_refl eq_refl).
  intros a Ha He Hn. cbn [h_mem]. apply (KEEP W E S ms HFI a Ha He). intros Hw. exact (Hn (HW a Hw)). }
assert (K4 : forall (W : Z -> Prop) E S ms a v, FnInv.FI API s0 E0 210 EMstk W Ex L A md E S ms ->
  0 <= a -> a + 4 <= alloc_ceiling -> (forall i, 0 <= i < 4 -> ~ (errno_addr B <= a + i < errno_addr B + 4) /\ ~ W (a + i)) ->
  h4 (HS L A mem md) a v -> h4 (HS L A (ms_mem ms) md) a v).
{ intros W E S ms a v HFI H0 H1 HX H. apply (h4_keep W (HS L A mem md) _ a v H0 H1 HX); [|exact H].
  intros x Hx He Hn. exact (KEEP W E S ms HFI x Hx He Hn). }
assert (K8 : forall (W : Z -> Prop) E S ms a v, FnInv.FI API s0 E0 210 EMstk W Ex L A md E S ms ->
  0 <= a -> a + 8 <= alloc_ceiling -> (forall i, 0 <= i < 8 -> ~ (errno_addr B <= a + i < errno_addr B + 4) /\ ~ W (a + i)) ->
  h8 (HS L A mem md) a v -> h8 (HS L A (ms_mem ms) md) a v).
{ intros W E S ms a v HFI H0 H1 HX H. apply (h8_keep W (HS L A mem md) _ a v H0 H1 HX); [|exact H].
  intros x Hx He Hn. exact (KEEP W E S ms HFI x Hx He Hn). }
(* the call state: return address, stack pointer, the callee's ABI precondition *)
assert (CALLST : forall (W : Z -> Prop) E S ms raz stk', FnInv.FI API s0 E0 210 EMstk W Ex L A md E S ms -> (forall n, (n < 210)%nat -> ew E n = ew E0 n) ->
  sr_get (ss_regs (bss S)) 1%bv = SLit raz -> sr_get (ss_regs (bss S)) 2%bv = SOff 2 (-80) -> sr_get (ss_regs (bss S)) 4%bv = SOff 4 0 ->
  ret_ok (Z_to_bv 64 raz) -> 0 <= stk' -> 80 + stk' <= EMstk ->
  getr (ms_regs ms) 1 = Z_to_bv 64 raz /\ spZ (ms_regs ms) = sp - 80 /\ call_pre_k B MR stk' L A (ms_regs ms) (ms_mem ms) md).
{ intros W E S ms raz stk' HFI EA R1 R2 R4 Hrz Hs1 Hs2.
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
assert (SUB : forall (rg : bvmap 5 word) stk' x, spZ rg = sp - 80 -> 0 <= stk' -> 80 + stk' <= EMstk ->
  scratch_k B stk' rg x -> scratch_k B EMstk (s_regs s0) x).
{ intros rg stk' x Hs Hs1 Hs2 Hx. unfold scratch_k in Hx |- *. rewrite Hs in Hx. change (s_regs s0) with regs. fold sp. lia. }
assert (RSC : forall E' S (rg : bvmap 5 word) stk', (forall n, (n < 210)%nat -> ew E' n = ew E0 n) -> skB S = SKM ->
  spZ rg = sp - 80 -> 0 <= stk' -> 80 + stk' <= EMstk ->
  forall r o, In r (ss_mem (bss S)) -> r_lo r <= o < r_hi r -> ~ scratch_k B stk' rg (base_val E' (r_base r) + o)).
{ intros E' S rg stk' EA SK Hs Hs1 Hs2 r o Hr Ho. destruct (REGOUT E' S EA SK r o Hr Ho stk' Hs1 Hs2) as (_ & Q1 & Q2 & _).
  unfold scratch_k. rewrite Hs. tauto. }
(* cells of the read-only image list and of the decoder are neither errno nor in the write set *)
assert (ROW : forall x, ro_cell FFGB_RO x -> 0 <= x < alloc_ceiling /\ ~ (errno_addr B <= x < errno_addr B + 4) /\ ~ W1 x).
{ intros x Hx. destruct (ffgb_ro_low x Hx) as [_ R2].
  apply ro_cell_in in Hx as (a & n & Hin & Hr).
  assert (C : forallb (fun an => (AX_page_ro <=? fst an) && (fst an + snd an <=? AX_page_end) && ((fst an + snd an <=? AP) || (AP + 8 <=? fst an))) FFGB_RO = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in C. specialize (C (a, n) Hin). cbn [fst snd] in C.
  apply andb_prop in C as [C C3]. apply andb_prop in C as [C1 C2]. apply Z.leb_le in C1. apply Z.leb_le in C2.
  split; [lia|]. split; [exact R2|].
  unfold W1, W1f, W0f. apply orb_prop in C3 as [C3|C3]; apply Z.leb_le in C3; lia. }
assert (Hwr0 : 0 <= w <= 2 ^ 31 - 9) by lia.
assert (ESK : forall E S, (forall n, (n < 210)%nat -> ew E n = ew E0 n) -> skB S = SKM -> forall a, in_win E S a -> in_user L A a \/ ~ owned B L A a)
  by (intros E S EA SK a Ha; exact (WINO a (WIN E S a EA SK Ha))).
(* ===== the tail: av_log, av_frame_unref and the return, write set W1 ===== *)
assert (TAIL : forall E6 ms6, FI API s0 E0 210 EMstk W1 Ex L A md E6 P3c ms6 -> (forall n, (n < 210)%nat -> ew E6 n = ew E0 n) ->
  bv_swrap 64 (bv_unsigned (ew E6 402)) = -12 ->
  SR zsegs (mkCfg ms6 md) (fc_out (to_fc API SM) s0 (c, f, w, ht))).
{ intros E6 ms6 HFI6 EA6 Hr402. pose proof HFI6 as (_ & _ & HMR6 & _).
  apply (FI_seg API AX gbtbl gbtbl_ok_z s0 E0 210 EMstk W1 Ex Wdec1 Wrange1 L A md E6 P3c ms6 M3 300 [AV_LOG] 6 _ HFI6 m3_eq
    ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
  - intros a Ha. exact (WINS W1 a W01 (WIN E6 P3c a EA6 ltac:(vm_compute; reflexivity) Ha)).
  - exact (ESK E6 P3c EA6 ltac:(vm_compute; reflexivity)).
  - exact Hh0.
  - exact Hlz.
  - intros E7 ms7 HFI7 HA7.
    assert (EA7 : forall n, (n < 210)%nat -> ew E7 n = ew E0 n)
      by (intros n Hn; rewrite (proj1 HA7 n ltac:(vm_compute; lia)); apply EA6; exact Hn).
    assert (E7_402 : ew E7 402 = ew E6 402) by exact (proj1 HA7 402%nat ltac:(vm_compute; lia)).
    destruct (CALLST W1 E7 M3 ms7 (FG + 792) LOGstk HFI7 EA7 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) S3 S8) as (G7 & Hspm7 & Hcp7).
    pose proof HFI7 as (HS7 & _). pose proof HS7 as ((HF7 & _) & _). pose proof (st_okF_regs_ok zsegs E7 _ ms7 HF7) as R7.
    apply (FI_call_same API s0 E0 210 EMstk W1 Ex Wrange1 (@S_av_log native_image_ctx LOGstk LOGpre) AV_LOG (c, 16, FFGB_FMT_FAILED)
      L A md E7 M3 ms7 (FG + 792) 456%nat cs0 _ LOG); cbn [sc_stk sc_a sc_pre sc_fp sc_ret sc_exit S_av_log].
    + intros ? ? ? [].
    + intros h h' r H. exact H.
    + exact HFI7.
    + vm_compute. reflexivity.
    + vm_compute. reflexivity.
    + vm_compute. reflexivity.
    + lia.
    + vm_compute. reflexivity.
    + vm_compute. reflexivity.
    + exact G7.
    + exact Hcp7.
    + intros i v Hn Hi. destruct i as [|[|[|i]]]; cbn [nth_error] in Hn; [| | | destruct i; discriminate Hn];
        injection Hn as <-; match goal with |- getr _ ?r = _ => rewrite (R7 r) end.
      * replace (sr_get _ _) with (SOff 10 0) by (vm_compute; reflexivity). rewrite denot_off0, EA7 by lia. exact W10.
      * replace (sr_get _ _) with (SLit 16) by (vm_compute; reflexivity). reflexivity.
      * replace (sr_get _ _) with (SLit FFGB_FMT_FAILED) by (vm_compute; reflexivity). reflexivity.
    + split; [|reflexivity]. exact (PRESW W1 E7 M3 ms7 (fun h => LOGpre h c) HFI7 (fun a q => q) (LOG_st c f Hc0 Hc1 Hf0 Dcf) Hlog).
    + intros x [].
    + intros x Hx. exact (SUB (ms_regs ms7) LOGstk x Hspm7 S3 S8 Hx).
    + exact (RSC E7 M3 (ms_regs ms7) LOGstk EA7 ltac:(vm_compute; reflexivity) Hspm7 S3 S8).
    + intros regs8 h8' ms8 _ HFI8.
      set (E8 := env_post E7 456 regs8 (fun _ => Z_to_bv 64 0)) in *.
      assert (EA8 : forall n, (n < 210)%nat -> ew E8 n = ew E0 n)
        by (intros n Hn; unfold E8; rewrite (proj1 (env_post_agree E7 456 regs8 _) n ltac:(lia)); apply EA7; exact Hn).
      assert (E8_402 : ew E8 402 = ew E6 402)
        by (unfold E8; rewrite (proj1 (env_post_agree E7 456 regs8 _) 402%nat ltac:(lia)); exact E7_402).
      change (post_bx M3 (FG + 792) 456 cs0 [] []) with P4 in HFI8.
      pose proof HFI8 as (_ & _ & HMR8 & _).
      apply (FI_seg API AX gbtbl gbtbl_ok_z s0 E0 210 EMstk W1 Ex Wdec1 Wrange1 L A md E8 P4 ms8 M4 300 [FFGB_FRAME_UNREF] 6 _ HFI8 m4_eq
        ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
      * intros a Ha. exact (WINS W1 a W01 (WIN E8 P4 a EA8 ltac:(vm_compute; reflexivity) Ha)).
      * exact (ESK E8 P4 EA8 ltac:(vm_compute; reflexivity)).
      * exact Hh0.
      * exact Hlz.
      * intros E9 ms9 HFI9 HA9.
        assert (EA9 : forall n, (n < 210)%nat -> ew E9 n = ew E0 n)
          by (intros n Hn; rewrite (proj1 HA9 n ltac:(vm_compute; lia)); apply EA8; exact Hn).
        assert (E9_402 : ew E9 402 = ew E6 402) by (rewrite (proj1 HA9 402%nat ltac:(vm_compute; lia)); exact E8_402).
        destruct (CALLST W1 E9 M4 ms9 (FG + 800) FUstk HFI9 EA9 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
          ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) S4 S9) as (G9 & Hspm9 & Hcp9).
        pose proof HFI9 as (HS9 & _ & _ & _ & Hscr9 & HW9 & _). pose proof HS9 as ((HF9 & _) & _).
        pose proof (st_okF_regs_ok zsegs E9 _ ms9 HF9) as R9.
        pose proof HF9 as (_ & _ & _ & _ & _ & _ & _ & HM9 & _).
        assert (FNS : forall x, f <= x < f + 424 -> ~ scratch_k B FUstk (ms_regs ms9) x).
        { intros x Hx. unfold scratch_k. rewrite Hspm9. intros [Hs|Hs]; lia. }
        assert (Bx9 : base_val E9 (Some 11%nat) = f) by (cbn [base_val]; rewrite EA9 by lia; exact B11).
        (* the frame's chunks at the call: NULL references, extended_data = the frame *)
        assert (Hrf9 : In (nth 2 (ss_mem (bss M4)) mfr) (ss_mem (bss M4))) by (apply nth_In; vm_compute; lia).
        destruct (mem_ok_region zsegs E9 (ms_mem ms9) _ _ HM9 Hrf9) as (_ & _ & _ & Hcf9).
        replace (r_base (nth 2 (ss_mem (bss M4)) mfr)) with (Some 11%nat) in Hcf9 by (vm_compute; reflexivity). rewrite Bx9 in Hcf9.
        assert (FUP : fu_pre_n (HS L A (ms_mem ms9) md) f).
        { split; [split|].
          - intros E. exact (cover_chunks E9 E (ms_mem ms9) f _ fref0 m4_refs Hcf9).
          - rewrite Forall_forall in Hcf9. exact (chunk_fld8 E9 (ms_mem ms9) f 96 (SOff 11 0) f ltac:(lia)
              ltac:(rewrite denot_off0, EA9 by lia; exact W11) (Hcf9 _ m4_96)).
          - split; [lia|]. split; [lia|]. split; [lia|]. exact Hinit. }
        apply (FI_call API s0 E0 210 EMstk W1 Ex Wrange1 (S_frame_unref_nobuf FUstk fu_pre_n) FFGB_FRAME_UNREF f L A md E9 M4 ms9 (FG + 800)
          520%nat cs3 [] [] _ FU); cbn [sc_stk sc_a sc_pre sc_fp sc_ret sc_exit S_frame_unref_nobuf].
        -- intros ? ? ? [].
        -- exact HFI9.
        -- vm_compute. reflexivity.
        -- vm_compute. reflexivity.
        -- vm_compute. reflexivity.
        -- lia.
        -- vm_compute. reflexivity.
        -- vm_compute. reflexivity.
        -- exact G9.
        -- exact Hcp9.
        -- intros i v Hn Hi. destruct i as [|i]; [cbn [nth_error] in Hn; injection Hn as <- | destruct i; discriminate Hn].
           match goal with |- getr _ ?r = _ => rewrite (R9 r) end.
           replace (sr_get _ _) with (SOff 11 0) by (vm_compute; reflexivity). rewrite denot_off0, EA9 by lia. exact W11.
        -- split; [exact FUP|]. split; [lia|]. split; [lia|].
           intros i Hi. cbn [h_mem h_L h_A]. split; [apply HW9; left; left; lia | exact (proj2 (Hfw i Hi))].
        -- exact FNS.
        -- intros x Hx. exact (SUB (ms_regs ms9) FUstk x Hspm9 S4 S9 Hx).
        -- intros L2 A2 regs10 mem10 md2 h10' HMR10 OL OA Omd Om Hrt.
           destruct Hrt as ((SL & SA & Smd & Smem) & (Hdf' & Hd96') & Wz). cbn [h_L h_A h_md h_mem] in SL, SA, Smd, Smem.
           assert (EL : L2 = L) by congruence. assert (EA2 : A2 = A) by congruence. assert (Emd : md2 = md) by congruence.
           rewrite EL, EA2, Emd in HMR10. subst L2 A2 md2.
           assert (T : forall x, 0 <= x < 2 ^ 64 -> ~ scratch_k B FUstk (ms_regs ms9) x -> ~ (f <= x < f + 424) ->
             mbyte zsegs mem10 x = mbyte zsegs (ms_mem ms9) x /\ (writable_at zsegs (ms_mem ms9) x <-> writable_at zsegs mem10 x)).
           { intros x Hx Hn Hc. destruct (Om x Hx Hn) as [O1 O2]. destruct (Smem x Hx Hc) as [S3' S4']. split; [congruence|]. rewrite S4'. exact O2. }
           exists (fun _ => Z_to_bv 64 0). split; [|split; [|split]].
           ++ intros x Hx Hn Hw' Hex. split; [exact Hex|]. apply Smem; [exact Hx|]. intros Hc. apply Hw'. left. left. exact Hc.
           ++ intros x Hx Hn. assert (Hr : 0 <= x < 2 ^ 64) by (apply Wrange1; exact Hx).
              destruct (zdec_e f x (f + 424)) as [Hi|Hi]; [replace x with (f + (x - f)) by lia; apply Wz; lia|].
              apply (proj1 (proj2 (Smem x Hr Hi))).
              destruct Hx as [Hx|Hx]; [exact (Hscr9 x Hx) | exact (HW9 x Hx)].
           ++ set (E10 := env_post E9 520 regs10 (fun _ => Z_to_bv 64 0)).
              assert (CB : combine (map skel (ss_mem (bss M4))) cs3 = [((Some 2%nat, -80, 0, -80, 0), ([], []));
                  ((Some 10%nat, 12, 880, 140, 144), ([], [])); ((Some 11%nat, 0, 424, 0, 424), ([(0, 424)], fd_chunks));
                  ((None, FFGB_DECODER, FFGB_DECODER + 192, FFGB_DECODER, FFGB_DECODER), ([], []))]) by (vm_compute; reflexivity).
              assert (CS' : forall r dr ad, In (r, (dr, ad)) (combine (ss_mem (bss M4)) cs3) ->
                In ((r_base r, r_lo r, r_hi r, r_wlo r, r_whi r), (dr, ad)) (combine (map skel (ss_mem (bss M4))) cs3))
                by (intros r dr ad H; exact (in_combine_skel _ _ r _ H)).
              unfold reentry_obl. split; [|split; [|split; [|split; [|split; [|split]]]]].
              ** intros r dr ad Hin o Ho Hd. pose proof (in_combine_l _ _ _ _ Hin) as Hr.
                 destruct (REGOUT E9 M4 EA9 ltac:(vm_compute; reflexivity) r o Hr Ho FUstk S4 S9) as (Q0 & Q1 & Q2 & _ & Q3).
                 assert (Hns' : ~ scratch_k B FUstk (ms_regs ms9) (base_val E9 (r_base r) + o)) by (unfold scratch_k; rewrite Hspm9; tauto).
                 pose proof (CS' r dr ad Hin) as Hq. rewrite CB in Hq.
                 destruct Hq as [Hq|[Hq|[Hq|[Hq|[]]]]]; injection Hq as Hb Hlo Hhi _ _ Hdr _;
                   try (apply T; [exact Q0 | exact Hns' | intros Hc; specialize (Q3 Hc); rewrite <- Hb in Q3; discriminate Q3]).
                 exfalso. rewrite <- Hdr in Hd. rewrite <- Hlo, <- Hhi in Ho. cbn in Hd.
                 assert (Hx : (0 <=? o) && (o <? 424) = true) by (apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
                 rewrite Hx in Hd. discriminate.
              ** intros r dr ad Hin o Ho Hd. pose proof (CS' r dr ad Hin) as Hq. rewrite CB in Hq.
                 destruct Hq as [Hq|[Hq|[Hq|[Hq|[]]]]]; injection Hq as Hb _ _ Hwl Hwh Hdr _; rewrite <- Hdr in Hd; try discriminate Hd.
                 rewrite <- Hwl, <- Hwh in Ho. rewrite <- Hb, Bx9. exact (FWM mem10 md HMR10 (f + o) ltac:(lia)).
              ** intros r dr ad Hin. pose proof (CS' r dr ad Hin) as Hq. rewrite CB in Hq.
                 destruct Hq as [Hq|[Hq|[Hq|[Hq|[]]]]]; injection Hq as Hb _ _ _ _ _ Had; rewrite <- Had; try exact (Forall_nil _).
                 rewrite <- Hb, Bx9. fold E10.
                 change fd_chunks with (fdef_chunks ++ [mkChunk 96 (CVal 8 (SOff 11 0))]). apply Forall_app. split.
                 --- rewrite Forall_forall. intros ch Hch. destruct (fdef_lit ch Hch) as (Hl & Ho1 & Ho2).
                     pose proof (Hdf' E10) as Hall. rewrite Forall_forall in Hall.
                     apply (chunk_ok_move E10 E10 (h_mem h10') mem10 f ch Hl); [|exact (Hall ch Hch)].
                     intros i Hi. symmetry. exact (proj1 (Om (f + c_off ch + i) ltac:(lia) (FNS (f + c_off ch + i) ltac:(lia)))).
                 --- constructor; [|constructor]. apply (chunk8_ok E10 mem10 f 96 11 f); [lia | |].
                     +++ unfold E10. rewrite (proj1 (env_post_agree E9 520 regs10 (fun _ => Z_to_bv 64 0)) 11%nat ltac:(lia)). rewrite EA9 by lia. exact W11.
                     +++ intros k Hk. rewrite <- (proj1 (Om (f + 96 + Z.of_nat k) ltac:(lia) (FNS (f + 96 + Z.of_nat k) ltac:(lia)))). exact (Hd96' k Hk).
              ** constructor.
              ** exact I.
              ** intros r y _ [].
              ** exact I.
           ++ intros ms10 HFI10. rewrite SL, SA, Smd in HFI10. rewrite Smd.
              set (E10 := env_post E9 520 regs10 (fun _ => Z_to_bv 64 0)) in *.
              assert (EA10 : forall n, (n < 210)%nat -> ew E10 n = ew E0 n)
                by (intros n Hn; unfold E10; rewrite (proj1 (env_post_agree E9 520 regs10 _) n ltac:(lia)); apply EA9; exact Hn).
              assert (E10_402 : ew E10 402 = ew E6 402)
                by (unfold E10; rewrite (proj1 (env_post_agree E9 520 regs10 _) 402%nat ltac:(lia)); exact E9_402).
              change (post_bx M4 (FG + 800) 520 cs3 [] []) with P5 in HFI10.
              pose proof HFI10 as (_ & _ & HMR10' & _).
              apply (FI_seg API AX gbtbl gbtbl_ok_z s0 E0 210 EMstk W1 Ex Wdec1 Wrange1 L A md E10 P5 ms10 M5 300 [FG + 844] 6 _ HFI10 m5_eq
                ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
              ** intros a Ha. exact (WINS W1 a W01 (WIN E10 P5 a EA10 ltac:(vm_compute; reflexivity) Ha)).
              ** exact (ESK E10 P5 EA10 ltac:(vm_compute; reflexivity)).
              ** exact Hh0.
              ** exact Hlz.
              ** intros E11 ms11 HFI11 HA11.
                 assert (EA11 : forall n, (n < 210)%nat -> ew E11 n = ew E0 n)
                   by (intros n Hn; rewrite (proj1 HA11 n ltac:(vm_compute; lia)); apply EA10; exact Hn).
                 assert (E11_402 : ew E11 402 = ew E6 402) by (rewrite (proj1 HA11 402%nat ltac:(vm_compute; lia)); exact E10_402).
                 apply (FI_ret API gbtbl gbtbl_ok_z s0 E0 210 EMstk W1 Ex L A md E11 M5 ms11 _ HFI11 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
                 --- replace (sr_get (ss_regs (bss M5)) 1%bv) with (SOff 1 0) by (vm_compute; reflexivity).
                     rewrite denot_off0, EA11 by lia. unfold E0. rewrite h_ew_r by lia. reflexivity.
                 --- exact Hret.
                 --- intros r Hr. unfold callee_saved in Hr.
                     assert (Hn : exists n : nat, r = Z.of_nat n /\ (n < 32)%nat) by (exists (Z.to_nat r); lia).
                     destruct Hn as (n & -> & Hn).
                     assert (Hv : sr_get (ss_regs (bss M5)) (Z_to_bv 5 (Z.of_nat n)) = SOff n 0).
                     { assert (Hc : n = 2%nat \/ n = 3%nat \/ n = 4%nat \/ n = 8%nat \/ n = 9%nat \/ (18 <= n <= 27)%nat) by lia.
                       destruct Hc as [->|[->|[->|[->|[->|Hc]]]]]; try (vm_compute; reflexivity).
                       do 18 (destruct n as [|n]; [lia|]). do 10 (destruct n as [|n]; [vm_compute; reflexivity|]). lia. }
                     rewrite Hv, denot_off0, EA11 by lia. unfold E0. apply h_ew_r. exact Hn.
                 --- exact Hh0.
                 --- exact Hlz.
                 --- intros s' SL' SA' Smd' Smem' Sregs' Hstd Hscr' HW' Hout'.
                     pose proof HFI11 as (HS11 & _). pose proof HS11 as ((HF11 & _) & _).
                     pose proof HF11 as (_ & _ & _ & _ & _ & _ & _ & HM11 & _).
                     pose proof (st_okF_regs_ok zsegs E11 _ ms11 HF11) as R11.
                     set (memF := ms_mem ms11) in *.
                     assert (Bf : base_val E11 (Some 11%nat) = f) by (cbn [base_val]; rewrite EA11 by lia; exact B11).
                     set (rf := nth 2 (ss_mem (bss M5)) mfr).
                     assert (Hrf : In rf (ss_mem (bss M5))) by (apply nth_In; vm_compute; lia).
                     assert (Prf : r_base rf = Some 11%nat /\ r_chunks rf = fd_chunks) by (vm_compute; split; reflexivity).
                     destruct (mem_ok_region zsegs E11 memF _ rf HM11 Hrf) as (_ & _ & _ & Hcf).
                     destruct Prf as (Pb & Pc). rewrite Pb, Pc, Bf in Hcf.
                     change fd_chunks with (fdef_chunks ++ [mkChunk 96 (CVal 8 (SOff 11 0))]) in Hcf.
                     apply Forall_app in Hcf as [Hc1' Hc2']. pose proof (Forall_inv Hc2') as C96.
                     set (eA := errno_addr B).
                     set (hF := HS L A (mmerge (sp - EMstk) sp mem (mmerge eA (eA + 4) mem memF)) md).
                     assert (HPS : forall y, f <= y < f + 424 -> mmerge (sp - EMstk) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 y) = memF (Z_to_bv 64 y)).
                     { intros y Hy. assert (Hy' : 0 <= y < 2 ^ 64) by lia.
                       rewrite mmerge_out by (rewrite U64e by exact Hy'; lia).
                       apply mmerge_out. rewrite U64e by exact Hy'. unfold eA. lia. }
                     assert (HPB : forall y, f <= y < f + 424 -> mbyte zsegs (h_mem hF) y = mbyte zsegs memF y)
                       by (intros y Hy; unfold mbyte; cbn [h_mem hF]; rewrite HPS by exact Hy; reflexivity).
                     exists s'. left. split; [reflexivity|].
                     split; [exact Hstd|]. split; [exact Hscr'|].
                     exists hF. split.
                     +++ split; [rewrite SL'; reflexivity|]. split; [rewrite SA'; reflexivity|]. split; [rewrite Smd'; reflexivity|].
                         intros a Ha Hn. unfold scratch_k in Hn. cbn [s_regs s0 sc_stk OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FgbEnomem2P.S_ffgb_enomem2_P set_a] in Hn. fold sp in Hn.
                         assert (Q : mmerge (sp - EMstk) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 a) = memF (Z_to_bv 64 a)).
                         { rewrite mmerge_out by (rewrite U64e by exact Ha; lia). apply mmerge_out. rewrite U64e by exact Ha. unfold eA. lia. }
                         rewrite Smem'. destruct (mb_eq' memF _ a Q) as [Q1 Q2]. cbn [h_mem hF]. split; [exact Q1 | tauto].
                     +++ cbn [sc_ret OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FgbEnomem2P.S_ffgb_enomem2_P set_a]. split; [|split; [|split]].
                         *** rewrite Sregs'. rewrite (R11 10%bv).
                             replace (sr_get (ss_regs (sx_ss (bx_e M5))) 10%bv) with (SOff 402 0) by (vm_compute; reflexivity).
                             rewrite denot_off0, E11_402. exact Hr402.
                         *** split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. cbn [h_mem hF hs s0 s_mem].
                             intros a Ha Hn. destruct (zdec_e (sp - EMstk) a sp) as [Wq|Wq].
                             { apply mb_eq'. apply mmerge_in. rewrite U64e by exact Ha. exact Wq. }
                             destruct (zdec_e eA a (eA + 4)) as [Er|Er].
                             { apply mb_eq'. rewrite mmerge_out by (rewrite U64e by exact Ha; exact Wq). apply mmerge_in. rewrite U64e by exact Ha. exact Er. }
                             assert (Q : mmerge (sp - EMstk) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 a) = memF (Z_to_bv 64 a)).
                             { rewrite mmerge_out by (rewrite U64e by exact Ha; exact Wq). apply mmerge_out. rewrite U64e by exact Ha. exact Er. }
                             destruct (mb_eq' memF _ _ Q) as [Q1 Q2].
                             destruct (Hout' a Ha ltac:(unfold scratch_k; change (s_regs s0) with regs; fold sp; unfold eA in Er; lia) Hn ltac:(unfold Ex; tauto)) as [Q3 Q4].
                             rewrite Smem' in Q3, Q4. cbn [s_mem s0] in Q3, Q4. split; [congruence|]. rewrite Q4. exact Q2.
                         *** split.
                             ---- intros E. rewrite Forall_forall. intros ch Hch. destruct (fdef_lit ch Hch) as (Hl & O1 & O2).
                                  rewrite Forall_forall in Hc1'.
                                  apply (chunk_ok_move E11 E memF (h_mem hF) f ch Hl); [|exact (Hc1' ch Hch)].
                                  intros i Hi. apply HPB. lia.
                             ---- pose proof (chunk_fld8 E11 memF f 96 (SOff 11 0) f ltac:(lia) ltac:(rewrite denot_off0, EA11 by lia; exact W11) C96) as F.
                                  unfold h8, fld8, word_mem. intros k Hk. rewrite HPB by lia. exact (F k Hk).
                         *** split.
                             ---- intros i Hi. unfold writable_at, wview. cbn [h_mem hF]. rewrite HPS by lia.
                                  pose proof (HW' (f + i) ltac:(left; left; lia)) as Hw'. rewrite Smem' in Hw'. exact Hw'.
                             ---- intros a Ha. destruct (WLO a Ha) as [Ha1 Ha2]. unfold writable_at, wview. cbn [h_mem hF].
                                  rewrite mmerge_out by (rewrite U64e by lia; lia).
                                  rewrite mmerge_out by (rewrite U64e by lia; unfold eA; lia).
                                  pose proof (HW' a Ha) as Hw'. rewrite Smem' in Hw'. exact Hw'. }
(* ===== get_buffer2 = fuzz_get_buffer2 refuses; the write set widens to alloc_pixels ===== *)
assert (REST2 : forall E4 ms4, FI API s0 E0 210 EMstk W0 Ex L A md E4 P2c ms4 -> (forall n, (n < 210)%nat -> ew E4 n = ew E0 n) ->
  SR zsegs (mkCfg ms4 md) (fc_out (to_fc API SM) s0 (c, f, w, ht))).
{ intros E4 ms4 HFI4 EA4. pose proof HFI4 as (_ & _ & HMR4 & _).
  apply (FI_seg API AX gbtbl gbtbl_ok_z s0 E0 210 EMstk W0 Ex Wdec0 Wrange0 L A md E4 P2c ms4 M2 300 [FGB2] 6 _ HFI4 m2_eq
    ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
  - intros a Ha. exact (WINS W0 a (fun x q => q) (WIN E4 P2c a EA4 ltac:(vm_compute; reflexivity) Ha)).
  - exact (ESK E4 P2c EA4 ltac:(vm_compute; reflexivity)).
  - exact Hh0.
  - exact Hlz.
  - intros E5 ms5 HFI5 HA5.
    assert (EA5 : forall n, (n < 210)%nat -> ew E5 n = ew E0 n)
      by (intros n Hn; rewrite (proj1 HA5 n ltac:(vm_compute; lia)); apply EA4; exact Hn).
    destruct (CALLST W0 E5 M2 ms5 (FG + 464) (176 + ALstk) HFI5 EA5 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(lia) S7) as (G5 & Hspm5 & Hcp5).
    pose proof HFI5 as (HS5 & _ & _ & _ & Hscr5 & HW5 & _). pose proof HS5 as ((HF5 & _) & _).
    pose proof (st_okF_regs_ok zsegs E5 _ ms5 HF5) as R5.
    pose proof HF5 as (_ & _ & _ & _ & _ & _ & _ & HM5 & _).
    assert (Bx5 : base_val E5 (Some 11%nat) = f) by (cbn [base_val]; rewrite EA5 by lia; exact B11).
    assert (Hrf5 : In (nth 2 (ss_mem (bss M2)) mfr) (ss_mem (bss M2))) by (apply nth_In; vm_compute; lia).
    destruct (mem_ok_region zsegs E5 (ms_mem ms5) _ _ HM5 Hrf5) as (_ & _ & _ & Hcf5).
    replace (r_base (nth 2 (ss_mem (bss M2)) mfr)) with (Some 11%nat) in Hcf5 by (vm_compute; reflexivity). rewrite Bx5 in Hcf5.
    rewrite Forall_forall in Hcf5. destruct m2_wh as [I104 I108].
    assert (F104 : h4 (HS L A (ms_mem ms5) md) (f + 104) w).
    { exact (chunk_fld4 E5 (ms_mem ms5) f 104 (SOff 200 0) w ltac:(lia) ltac:(rewrite denot_off0, EA5 by lia; exact X200) (Hcf5 _ I104)). }
    assert (F108 : h4 (HS L A (ms_mem ms5) md) (f + 108) ht).
    { exact (chunk_fld4 E5 (ms_mem ms5) f 108 (SOff 201 0) ht ltac:(lia) ltac:(rewrite denot_off0, EA5 by lia; exact X201) (Hcf5 _ I108)). }
    assert (NW0 : forall a n, 0 <= a /\ (AX_page_end <= a \/ a + n <= AX_page_ro) -> a + n <= alloc_ceiling -> (a + n <= f \/ f + 424 <= a) -> (a + n <= c + 140 \/ c + 144 <= a) ->
      forall i, 0 <= i < n -> ~ (errno_addr B <= a + i < errno_addr B + 4) /\ ~ W0 (a + i)).
    { intros a n H1 H2 H3 H4 i Hi. split; [lia|]. unfold W0, W0f. lia. }
    assert (NWS : forall a n, AX_page_ro <= a -> a + n <= AX_page_end -> (a + n <= errno_addr B \/ errno_addr B + 4 <= a) ->
      forall i, 0 <= i < n -> ~ (errno_addr B <= a + i < errno_addr B + 4) /\ ~ W0 (a + i)).
    { intros a n H1 H2 H4 i Hi. split; [lia|]. unfold W0, W0f. lia. }
    assert (D24 : ro_cell FFGB_RO (FFGB_DECODER + 24)).
    { unfold ro_cell, FFGB_RO. apply Exists_cons_tl. apply Exists_cons_hd. cbn [fst snd]. unfold FFGB_DECODER. lia. }
    destruct (ROW _ D24) as (D24a & D24b & D24c).
    assert (GPRE : sc_pre (S_fgb2_refuse_P ALstk ALpre) (HS L A (ms_mem ms5) md) (c, f, FFGB_DECODER, cid, w, ht, alloc, maxa)).
    { cbn [sc_pre S_fgb2_refuse_P]. split; [|exact Hbud]. unfold fgb2_pre_common_P.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj F104 (conj F108 (conj _ (conj _ _))))))))).
      - exact (K4 W0 E5 M2 ms5 (c + 12) 0 HFI5 ltac:(lia) ltac:(lia) (NW0 (c + 12) 4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) H12).
      - exact (K8 W0 E5 M2 ms5 (c + 16) _ HFI5 ltac:(lia) ltac:(lia) (NW0 (c + 16) 8 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) H16).
      - exact (K4 W0 E5 M2 ms5 (c + 24) cid HFI5 ltac:(lia) ltac:(lia) (NW0 (c + 24) 4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) H24).
      - exact (K4 W0 E5 M2 ms5 (c + 136) Params.FMT HFI5 ltac:(lia) ltac:(lia) (NW0 (c + 136) 4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) H136).
      - unfold h1 in *. cbn [h_mem] in *. rewrite (KEEP W0 E5 M2 ms5 HFI5 _ D24a D24b ltac:(intros q; exact (D24c (W01 _ q)))). exact Hd24.
      - exact (K8 W0 E5 M2 ms5 AP alloc HFI5 ltac:(lia) ltac:(lia) (NWS AP 8 ltac:(lia) ltac:(lia) ltac:(unfold AP in *; lia)) Hap).
      - exact (K8 W0 E5 M2 ms5 MAX_ALLOC_PIXELS_G maxa HFI5 ltac:(unfold MAX_ALLOC_PIXELS_G; lia) ltac:(unfold MAX_ALLOC_PIXELS_G; lia)
            (NWS MAX_ALLOC_PIXELS_G 8 ltac:(unfold MAX_ALLOC_PIXELS_G; lia) ltac:(unfold MAX_ALLOC_PIXELS_G, AP, ALLOC_PIXELS_G in *; lia)
               ltac:(unfold MAX_ALLOC_PIXELS_G, AP, ALLOC_PIXELS_G in *; lia)) Hmap).
      - split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [unfold FFGB_DECODER; lia|].
        split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
        split; [intros i Hi; exact (ap_w _ (ALLOC_PIXELS_G + i) ltac:(unfold AP; lia))|].
        split; [exact Hapo|]. split; [exact Hinit|].
        split; [lia|]. split; [unfold FFGB_DECODER; lia|]. split; [unfold FFGB_DECODER; lia|].
        split; [unfold AP in APv; lia|]. split; [unfold AP in APv; lia|]. split; [unfold FFGB_DECODER, AP, ALLOC_PIXELS_G; lia|].
        exact (PRESW W0 E5 M2 ms5 (fun h => ALpre h c) HFI5 W01 (AL_st c f Hc0 Hc1 Hf0 Dcf) Hal). }
    assert (FW1 : forall x, W1 x -> writable_at zsegs (ms_mem ms5) x).
    { intros x [Hx|Hx]; [exact (HW5 x Hx) | exact (ap_w _ x Hx)]. }
    pose proof (FI_widen API s0 E0 210 EMstk Ex W0 W1 L A md E5 M2 ms5 HFI5 W01 FW1) as HFI5w.
    apply (FI_call_hs API s0 E0 210 EMstk W1 Ex Wrange1 (S_fgb2_refuse_P ALstk ALpre) FGB2 (c, f, FFGB_DECODER, cid, w, ht, alloc, maxa)
      (fun x => AP <= x < AP + 8) ltac:(intros x; lia) L A md E5 M2 ms5 (FG + 464) 392%nat cs0 _ GB2);
      cbn [sc_stk sc_a sc_pre sc_fp sc_ret sc_exit S_fgb2_refuse_P].
    + intros ? ? ? [].
    + intros h h' r (_ & _ & Hs). exact Hs.
    + intros x Hx. right. exact Hx.
    + intros m x Hx. exact (ap_w m x Hx).
    + exact HFI5w.
    + vm_compute. reflexivity.
    + vm_compute. reflexivity.
    + vm_compute. reflexivity.
    + lia.
    + vm_compute. reflexivity.
    + vm_compute. reflexivity.
    + exact G5.
    + exact Hcp5.
    + intros i v Hn Hi. destruct i as [|[|i]]; cbn [nth_error] in Hn; [| | destruct i; discriminate Hn];
        injection Hn as <-; match goal with |- getr _ ?r = _ => rewrite (R5 r) end.
      * replace (sr_get _ _) with (SOff 10 0) by (vm_compute; reflexivity). rewrite denot_off0, EA5 by lia. exact W10.
      * replace (sr_get _ _) with (SOff 11 0) by (vm_compute; reflexivity). rewrite denot_off0, EA5 by lia. exact W11.
    + exact GPRE.
    + intros x Hx. unfold g_cells in Hx. unfold scratch_k. rewrite Hspm5. intros [Hs|Hs].
      * unfold AP, ALLOC_PIXELS_G, FFGB_DECODER in *. lia.
      * destruct Hx as [Hx|[Hx|[Hx|Hx]]]; [lia | apply D24b; lia | lia | unfold AP in APe; lia].
    + intros x Hx. exact (SUB (ms_regs ms5) (176 + ALstk) x Hspm5 ltac:(lia) S7 Hx).
    + intros r o Hr Ho. destruct (REGOUT E5 M2 EA5 ltac:(vm_compute; reflexivity) r o Hr Ho (176 + ALstk) ltac:(lia) S7) as (_ & Q1 & Q2 & Q3 & _).
      split; [unfold scratch_k; rewrite Hspm5; tauto | exact Q3].
    + intros regs6 h6 ms6 (Hneg & _ & _) HFI6.
      set (E6 := env_post E5 392 regs6 (fun _ => Z_to_bv 64 0)) in *.
      assert (EA6 : forall n, (n < 210)%nat -> ew E6 n = ew E0 n)
        by (intros n Hn; unfold E6; rewrite (proj1 (env_post_agree E5 392 regs6 _) n ltac:(lia)); apply EA5; exact Hn).
      assert (E402 : ew E6 402 = getr regs6 10) by (change 402%nat with (392 + 10)%nat; unfold E6; rewrite env_post_reg by lia; reflexivity).
      change (post_bx M2 (FG + 464) 392 cs0 [] []) with P3 in HFI6.
      apply (FI_add_cond API s0 E0 210 EMstk W1 Ex L A md E6 P3 ms6 BC_LT (SOff 402 0) (SLit 0)) in HFI6.
      2:{ rewrite denot_off0, E402. cbn [branch_taken]. unfold bv_lts. apply Z.ltb_lt.
          assert (Hn' : bv_swrap 64 (bv_unsigned (getr regs6 10)) < 0) by lia. exact Hn'. }
      change (add_condB P3 (mkAC BC_LT (SOff 402 0) (SLit 0))) with P3c in HFI6.
      apply (TAIL E6 ms6 HFI6 EA6). rewrite E402. exact Hneg. }
(* ===== segment 1: entry to the av_image_check_size2 call ===== *)
apply (FI_seg API AX gbtbl gbtbl_ok_z s0 E0 210 EMstk W0 Ex Wdec0 Wrange0 L A md E0 m_inv ms0 M0 300 [FFGB_CHECK_SIZE2] 6 _ HFI0 m0_eq
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
- intros a Ha. exact (WINS W0 a (fun x q => q) (WIN E0 m_inv a ltac:(reflexivity) ltac:(vm_compute; reflexivity) Ha)).
- exact (ESK E0 m_inv ltac:(reflexivity) ltac:(vm_compute; reflexivity)).
- exact Hh0.
- exact Hlz.
- intros E1 ms1 HFI1 HA1.
  assert (EA1 : forall n, (n < 210)%nat -> ew E1 n = ew E0 n) by exact (proj1 HA1).
  destruct (CALLST W0 E1 M0 ms1 (FG + 140) CSstk HFI1 EA1 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
    ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) S1 S5) as (G1 & Hspm1 & Hcp1).
  pose proof HFI1 as (HS1 & _). pose proof HS1 as ((HF1 & _) & _). pose proof (st_okF_regs_ok zsegs E1 _ ms1 HF1) as R1.
  assert (U200 : u E1 200 = w) by (unfold u; rewrite EA1 by lia; rewrite X200; apply U64e; lia).
  apply (FI_call_same API s0 E0 210 EMstk W0 Ex Wrange0 (S_check_size2_pos CSstk) FFGB_CHECK_SIZE2 (ffalign8 w, ht, maxp, c)
    L A md E1 M0 ms1 (FG + 140) 264%nat cs0 _ CS); cbn [sc_stk sc_a sc_pre sc_fp sc_ret sc_exit S_check_size2_pos].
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
      rewrite zdenw_ok. f_equal. exact (ev_ffalign E1 w U200 Hwr0).
    * replace (sr_get _ _) with (SOff 201 0) by (vm_compute; reflexivity). rewrite denot_off0, EA1 by lia. exact X201.
    * replace (sr_get _ _) with (SOff 202 0) by (vm_compute; reflexivity). rewrite denot_off0, EA1 by lia. exact X202.
    * replace (sr_get _ _) with (SLit 18446744073709551615) by (vm_compute; reflexivity). reflexivity.
    * replace (sr_get _ _) with (SLit 0) by (vm_compute; reflexivity). reflexivity.
    * replace (sr_get _ _) with (SOff 10 0) by (vm_compute; reflexivity). rewrite denot_off0, EA1 by lia. exact W10.
  + split; [exact Hsz2|]. unfold RO in *. apply (img_ro_eq FFGB_RO (HS L A mem md)); [|exact Hro].
    intros x Hx. destruct (ROW x Hx) as (R1' & R2' & R3'). cbn [h_mem].
    exact (KEEP W0 E1 M0 ms1 HFI1 x R1' R2' (fun q => R3' (W01 x q))).
  + intros x [].
  + intros x Hx. exact (SUB (ms_regs ms1) CSstk x Hspm1 S1 S5 Hx).
  + intros r o Hr Ho. exact (RSC E1 M0 (ms_regs ms1) CSstk EA1 ltac:(vm_compute; reflexivity) Hspm1 S1 S5 r o Hr Ho).
  + intros regs2 h2 ms2 (Hr0 & _) HFI2.
    set (E2 := env_post E1 264 regs2 (fun _ => Z_to_bv 64 0)) in *.
    assert (EA2 : forall n, (n < 210)%nat -> ew E2 n = ew E0 n)
      by (intros n Hn; unfold E2; rewrite (proj1 (env_post_agree E1 264 regs2 _) n ltac:(lia)); apply EA1; exact Hn).
    change (post_bx M0 (FG + 140) 264 cs0 [] []) with Q1 in HFI2.
    apply (FI_add_cond API s0 E0 210 EMstk W0 Ex L A md E2 Q1 ms2 BC_GE (SOff 274 0) (SLit 0)) in HFI2.
    2:{ rewrite denot_off0. change 274%nat with (264 + 10)%nat. unfold E2. rewrite env_post_reg by lia.
        change (getr regs2 (Z_to_bv 5 (Z.of_nat 10))) with (getr regs2 10).
        rewrite <- (Z_to_bv_bv_unsigned _ (getr regs2 10)), Hr0. vm_compute. reflexivity. }
    change (add_condB Q1 (mkAC BC_GE (SOff 274 0) (SLit 0))) with Q1c in HFI2.
    pose proof HFI2 as (_ & _ & HMR2 & _).
    (* ===== segment 2: to the ff_decode_frame_props call: four leaves ===== *)
    apply (FI_segN API AX gbtbl gbtbl_ok_z s0 E0 210 EMstk W0 Ex Wrange0 L A md E2 Q1c ms2 Nl 300 [FFGB_FRAME_PROPS] 6 _ HFI2 n_eq
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) lf_fr ltac:(vm_compute; reflexivity)).
    * intros a Ha. exact (WINS W0 a (fun x q => q) (WIN E2 Q1c a EA2 ltac:(vm_compute; reflexivity) Ha)).
    * exact (ESK E2 Q1c EA2 ltac:(vm_compute; reflexivity)).
    * exact Hh0.
    * exact Hlz.
    * intros S' E3 ms3 HinS HFI3 HA3.
      assert (EA3 : forall n, (n < 210)%nat -> ew E3 n = ew E0 n)
        by (intros n Hn; rewrite (proj1 HA3 n ltac:(vm_compute; lia)); apply EA2; exact Hn).
      pose proof (lf_sk S' HinS) as SK3.
      destruct (CALLST W0 E3 S' ms3 (FG + 404) FP_STK HFI3 EA3 (lf_r1 S' HinS) (lf_r2 S' HinS) (lf_r4 S' HinS)
        ltac:(vm_compute; reflexivity) ltac:(unfold FP_STK; lia) S6) as (G3 & Hspm3 & Hcp3).
      pose proof HFI3 as (HS3 & _ & _ & _ & Hscr3 & HW3 & _). pose proof HS3 as ((HF3 & _) & _).
      pose proof (st_okF_regs_ok zsegs E3 _ ms3 HF3) as R3.
      pose proof HF3 as (_ & _ & _ & _ & _ & _ & _ & HM3 & _).
      assert (Bx3 : base_val E3 (Some 11%nat) = f) by (cbn [base_val]; rewrite EA3 by lia; exact B11).
      destruct (lf_base S' HinS) as (Pb3 & Hrf3).
      destruct (mem_ok_region zsegs E3 (ms_mem ms3) _ _ HM3 Hrf3) as (_ & _ & _ & Hcf3).
      rewrite Pb3, Bx3 in Hcf3.
      assert (Hcf3' := Hcf3). rewrite Forall_forall in Hcf3'.
      assert (U200' : u E3 200 = w) by (unfold u; rewrite EA3 by lia; rewrite X200; apply U64e; lia).
      assert (U201' : u E3 201 = ht) by (unfold u; rewrite EA3 by lia; rewrite X201; apply U64e; lia).
      assert (F104 : h4 (HS L A (ms_mem ms3) md) (f + 104) w).
      { destruct (proj1 (lf_wh S' HinS)) as [I|I].
        - exact (chunk_fld4 E3 (ms_mem ms3) f 104 (SOff 200 0) w ltac:(lia) ltac:(rewrite denot_off0, EA3 by lia; exact X200) (Hcf3' _ I)).
        - exact (chunk_fld4 E3 (ms_mem ms3) f 104 (eneg 200) w ltac:(lia) (ev_eneg E3 200 w U200' ltac:(lia)) (Hcf3' _ I)). }
      assert (F108 : h4 (HS L A (ms_mem ms3) md) (f + 108) ht).
      { destruct (proj2 (lf_wh S' HinS)) as [I|I].
        - exact (chunk_fld4 E3 (ms_mem ms3) f 108 (SOff 201 0) ht ltac:(lia) ltac:(rewrite denot_off0, EA3 by lia; exact X201) (Hcf3' _ I)).
        - exact (chunk_fld4 E3 (ms_mem ms3) f 108 (eneg 201) ht ltac:(lia) (ev_eneg E3 201 ht U201' ltac:(lia)) (Hcf3' _ I)). }
      assert (FPPRE : fp_pre2g (HS L A (ms_mem ms3) md) (c, f, avci, lpp)).
      { apply fp_pre2g_of.
        - exact (PRESW W0 E3 S' ms3 (fun h => fp_ctx h (c, f, avci, lpp)) HFI3 W01 (fp_ctx_st c f avci lpp) Hfpc).
        - exists w, ht. split; [exact F104|]. split; [exact F108|]. split; lia.
        - intros E. exact (cover_chunks E3 E (ms_mem ms3) f _ fdef_wh2 (lf_fwh S' HinS) Hcf3).
        - exact (chunk_fld8 E3 (ms_mem ms3) f 96 (SOff 11 0) f ltac:(lia) ltac:(rewrite denot_off0, EA3 by lia; exact W11) (Hcf3' _ (lf_96 S' HinS))).
        - exists pF, nF. split; [exact HinF|]. split; [exact HFb1 | exact HFb2].
        - exists fl. split; [exact Rfl|].
          exact (chunk_fld4 E3 (ms_mem ms3) f 276 (SOff 203 0) fl ltac:(lia) ltac:(rewrite denot_off0, EA3 by lia; exact X203) (Hcf3' _ (lf_276 S' HinS))). }
      assert (FNS : forall x, f <= x < f + 424 -> ~ scratch_k B FP_STK (ms_regs ms3) x).
      { intros x Hx. unfold scratch_k. rewrite Hspm3. intros [Hs|Hs]; lia. }
      apply (FI_call API s0 E0 210 EMstk W0 Ex Wrange0 S_frame_props_c2g FFGB_FRAME_PROPS (c, f, avci, lpp) L A md E3 S' ms3 (FG + 404)
        328%nat cs_fp [] [] _ FP); cbn [sc_stk sc_a sc_pre sc_fp sc_ret sc_exit S_frame_props_c2g].
      -- intros ? ? ? [].
      -- exact HFI3.
      -- exact (lf_pc S' HinS).
      -- exact (lf_resv S' HinS).
      -- exact (lf_at S' HinS).
      -- lia.
      -- exact (lf_len S' HinS).
      -- exact (lf_wf S' HinS).
      -- exact G3.
      -- exact Hcp3.
      -- intros i v Hn Hi. destruct i as [|[|i]]; cbn [nth_error] in Hn; [| | destruct i; discriminate Hn];
           injection Hn as <-; match goal with |- getr _ ?r = _ => rewrite (R3 r) end.
         ++ replace (sr_get _ _) with (SOff 10 0) by (symmetry; exact (lf_r10 S' HinS)). rewrite denot_off0, EA3 by lia. exact W10.
         ++ replace (sr_get _ _) with (SOff 11 0) by (symmetry; exact (lf_r11 S' HinS)). rewrite denot_off0, EA3 by lia. exact W11.
      -- exact FPPRE.
      -- intros x [].
      -- intros x Hx. exact (SUB (ms_regs ms3) FP_STK x Hspm3 ltac:(unfold FP_STK; lia) S6 Hx).
      -- intros L2 A2 regs4 mem4 md2 h4' HMR4 OL OA Omd Om Hrt.
         destruct Hrt as (Hr4 & (SL & SA & Smd & Smem) & _). cbn [h_L h_A h_md h_mem] in SL, SA, Smd, Smem.
         assert (EL : L2 = L) by congruence. assert (EA2' : A2 = A) by congruence. assert (Emd : md2 = md) by congruence.
         rewrite EL, EA2', Emd in HMR4. subst L2 A2 md2.
         assert (T : forall x, 0 <= x < 2 ^ 64 -> ~ scratch_k B FP_STK (ms_regs ms3) x -> ~ fp_cells f x ->
           mbyte zsegs mem4 x = mbyte zsegs (ms_mem ms3) x /\ (writable_at zsegs (ms_mem ms3) x <-> writable_at zsegs mem4 x)).
         { intros x Hx Hn Hc. destruct (Om x Hx Hn) as [O1 O2]. destruct (Smem x Hx Hc) as [S3' S4']. split; [congruence|]. rewrite S4'. exact O2. }
         exists (fun _ => Z_to_bv 64 0). split; [|split; [|split]].
         ++ intros x Hx Hn Hw' Hex. split; [exact Hex|]. apply Smem; [exact Hx|]. intros Hc. apply Hw'. unfold W0, W0f, fp_cells in *. lia.
         ++ intros x Hx Hn. assert (Hr : 0 <= x < 2 ^ 64) by (apply Wrange0; exact Hx).
            destruct (zdec_e f x (f + 424)) as [Hi|Hi].
            ** apply (proj2 (proj2 (Om x Hr Hn))). exact (FWM mem4 md HMR4 x Hi).
            ** assert (Hc : ~ fp_cells f x) by (unfold fp_cells; lia).
               apply (proj1 (proj2 (Smem x Hr Hc))).
               destruct Hx as [Hx|Hx]; [exact (Hscr3 x Hx) | exact (HW3 x Hx)].
         ++ set (E4 := env_post E3 328 regs4 (fun _ => Z_to_bv 64 0)).
            assert (CS' : forall r dr ad, In (r, (dr, ad)) (combine (ss_mem (bss S')) cs_fp) ->
              In ((r_base r, r_lo r, r_hi r, r_wlo r, r_whi r), (dr, ad)) (combine (map skel (ss_mem (bss S'))) cs_fp))
              by (intros r dr ad H; exact (in_combine_skel _ _ r _ H)).
            assert (CB : CBP = [((Some 2%nat, -80, 0, -80, 0), ([], [])); ((Some 10%nat, 12, 880, 140, 144), ([], []));
                ((Some 11%nat, 0, 424, 0, 424), ([(104, 112); (116, 120); (124, 144); (276, 300); (408, 420)],
                   [mkChunk 104 (CVal 4 (SOff 200 0)); mkChunk 108 (CVal 4 (SOff 201 0))]));
                ((None, FFGB_DECODER, FFGB_DECODER + 192, FFGB_DECODER, FFGB_DECODER), ([], []))]) by (vm_compute; reflexivity).
            unfold reentry_obl. split; [|split; [|split; [|split; [|split; [|split]]]]].
            ** intros r dr ad Hin o Ho Hd. pose proof (in_combine_l _ _ _ _ Hin) as Hr.
               destruct (REGOUT E3 S' EA3 SK3 r o Hr Ho FP_STK ltac:(unfold FP_STK; lia) S6) as (Q0 & Q1 & Q2 & _ & Q3).
               assert (Hns' : ~ scratch_k B FP_STK (ms_regs ms3) (base_val E3 (r_base r) + o)) by (unfold scratch_k; rewrite Hspm3; tauto).
               pose proof (CS' r dr ad Hin) as Hq. rewrite (lf_cb S' HinS), CB in Hq.
               destruct Hq as [Hq|[Hq|[Hq|[Hq|[]]]]]; injection Hq as Hb Hlo Hhi _ _ Hdr _;
                 try (apply T; [exact Q0 | exact Hns' | intros Hc; unfold fp_cells in Hc; specialize (Q3 ltac:(lia)); rewrite <- Hb in Q3; discriminate Q3]).
               apply T; [exact Q0 | exact Hns'|]. rewrite <- Hb, Bx3. rewrite <- Hdr in Hd.
               intros Hc. unfold fp_cells in Hc.
               assert (Hx : indrop [(104, 112); (116, 120); (124, 144); (276, 300); (408, 420)] o = true).
               { unfold indrop. apply existsb_exists.
                 destruct Hc as [Hc|[Hc|[Hc|Hc]]];
                   [exists (116, 120) | exists (124, 144) | exists (276, 300) | exists (408, 420)];
                   (split; [cbn; tauto | cbn [fst snd]; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia]). }
               congruence.
            ** intros r dr ad Hin o Ho Hd. pose proof (CS' r dr ad Hin) as Hq. rewrite (lf_cb S' HinS), CB in Hq.
               destruct Hq as [Hq|[Hq|[Hq|[Hq|[]]]]]; injection Hq as Hb _ _ Hwl Hwh Hdr _; rewrite <- Hdr in Hd; try discriminate Hd.
               rewrite <- Hwl, <- Hwh in Ho. rewrite <- Hb, Bx3. exact (FWM mem4 md HMR4 (f + o) ltac:(lia)).
            ** intros r dr ad Hin. pose proof (CS' r dr ad Hin) as Hq. rewrite (lf_cb S' HinS), CB in Hq.
               destruct Hq as [Hq|[Hq|[Hq|[Hq|[]]]]]; injection Hq as Hb _ _ _ _ _ Had; rewrite <- Had; try exact (Forall_nil _).
               rewrite <- Hb, Bx3.
               assert (EW : forall n, (n < 210)%nat -> ew E4 n = ew E0 n)
                 by (intros n Hn; unfold E4; rewrite (proj1 (env_post_agree E3 328 regs4 _) n ltac:(lia)); apply EA3; exact Hn).
               assert (KM : forall i, 0 <= i < 8 -> mbyte zsegs mem4 (f + 104 + i) = mbyte zsegs (ms_mem ms3) (f + 104 + i)).
               { intros i Hi. assert (Hc : ~ fp_cells f (f + 104 + i)) by (unfold fp_cells; lia).
                 exact (proj1 (T (f + 104 + i) ltac:(lia) (FNS (f + 104 + i) ltac:(lia)) Hc)). }
               constructor; [|constructor; [|constructor]].
               --- apply (chunk4_ok E4 mem4 f 104 200 w); [lia | rewrite EW by lia; exact X200|].
                   intros k Hk. rewrite KM by lia. exact (F104 k Hk).
               --- apply (chunk4_ok E4 mem4 f 108 201 ht); [lia | rewrite EW by lia; exact X201|].
                   intros k Hk. replace (f + 108 + Z.of_nat k) with (f + 104 + (4 + Z.of_nat k)) by lia. rewrite KM by lia.
                   replace (f + 104 + (4 + Z.of_nat k)) with (f + 108 + Z.of_nat k) by lia. exact (F108 k Hk).
            ** constructor.
            ** exact I.
            ** intros r y _ [].
            ** exact I.
         ++ intros ms4 HFI4. rewrite SL, SA, Smd in HFI4. rewrite Smd.
            set (E4 := env_post E3 328 regs4 (fun _ => Z_to_bv 64 0)) in *.
            assert (EA4 : forall n, (n < 210)%nat -> ew E4 n = ew E0 n)
              by (intros n Hn; unfold E4; rewrite (proj1 (env_post_agree E3 328 regs4 _) n ltac:(lia)); apply EA3; exact Hn).
            apply (FI_drop_conds API s0 E0 210 EMstk W0 Ex) in HFI4.
            change (drop_condsB (post_bx S' (FG + 404) 328 cs_fp [] [])) with (PP S') in HFI4. rewrite (lf_pp S' HinS) in HFI4.
            apply (FI_add_cond API s0 E0 210 EMstk W0 Ex L A md E4 P2 ms4 BC_GE (SOff 338 0) (SLit 0)) in HFI4.
            2:{ rewrite denot_off0. change 338%nat with (328 + 10)%nat. unfold E4. rewrite env_post_reg by lia.
                change (getr regs4 (Z_to_bv 5 (Z.of_nat 10))) with (getr regs4 10).
                rewrite <- (Z_to_bv_bv_unsigned _ (getr regs4 10)), Hr4. vm_compute. reflexivity. }
            change (add_condB P2 (mkAC BC_GE (SOff 338 0) (SLit 0))) with P2c in HFI4.
            exact (REST2 E4 ms4 HFI4 EA4).
Qed.

End c.

(* ---------- the budget-ENOMEM leg at the set's public contract form, for any call flags ---------- *)
Section emfl. Context {rc : RunCeil}.
Variables (LOGpre : hstate -> Z -> Prop) (ALstk : Z) (ALpre : hstate -> Z -> Prop) (EMstk : Z).
Variables (rowY rowC : Z -> Z) (GBok' : hstate -> Z * Z -> hstate -> gbx -> Prop).
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.
Variables (CSstk LOGstk FUstk : Z).
Hypothesis CS : s_holds API (S_check_size2_pos CSstk) FFGB_CHECK_SIZE2.
Hypothesis FP : s_holds API S_frame_props_c2g FFGB_FRAME_PROPS.
Hypothesis GB2 : s_holds API (S_fgb2_refuse_P ALstk ALpre) FGB2.
Hypothesis LOG : s_holds API (@S_av_log native_image_ctx LOGstk LOGpre) AV_LOG.
Hypothesis FU : s_holds API (S_frame_unref_nobuf FUstk fu_pre_n) FFGB_FRAME_UNREF.
Hypothesis AL_st : forall c f, (AX_page_end <= c \/ 4096 <= c /\ c + 880 <= AX_page_ro) -> c + 880 <= alloc_ceiling ->
  (AX_page_end <= f \/ 4096 <= f /\ f + 424 <= AX_page_ro) -> (c + 880 <= f \/ f + 424 <= c) ->
  wst (fun h => ALpre h c) (W1f c f).
Hypothesis LOG_st : forall c f, (AX_page_end <= c \/ 4096 <= c /\ c + 880 <= AX_page_ro) -> c + 880 <= alloc_ceiling ->
  (AX_page_end <= f \/ 4096 <= f /\ f + 424 <= AX_page_ro) -> (c + 880 <= f \/ f + 424 <= c) ->
  wst (fun h => LOGpre h c) (W1f c f).
Hypothesis STK : 0 <= CSstk /\ 0 <= ALstk /\ 0 <= LOGstk /\ 0 <= FUstk /\ 80 + CSstk <= EMstk /\ 80 + FP_STK <= EMstk /\
  80 + (176 + ALstk) <= EMstk /\ 80 + LOGstk <= EMstk /\ 80 + FUstk <= EMstk.


Theorem ffgb_enomem_flP : forall efl,
  s_holds API (S_ff_get_buffer_nr_flP efl rowY rowC EMstk (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FgbFail5P.GBpre_em3_P LOGpre ALpre EMstk) GBok') FF_GET_BUFFER.
Proof.
intros efl.
pose proof (ffgb_enomem2_fl_holds LOGpre ALstk ALpre EMstk efl API AX ERRNO_LOW CSstk LOGstk FUstk CS FP GB2 LOG FU AL_st LOG_st STK) as H0.
pose proof (s_holds_map API gmod (set_a (a3 efl) (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FgbEnomem2P.S_ffgb_enomem2_P LOGpre ALpre EMstk)) FF_GET_BUFFER H0) as H.
pose proof YM05.alloc_ceiling_val as ACV.
apply (s_holds_conseq_wf API ERRNO_LOW _ _ FF_GET_BUFFER H).
- intros [[[c f] w] ht]. reflexivity.
- cbn [sc_stk S_map set_a OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FgbEnomem2P.S_ffgb_enomem2_P S_ff_get_buffer_nr_flP S_ff_get_buffer_flP]. destruct STK as (S1 & S2 & S3 & S4 & S5 & _). lia.
- intros h a x [].
- intros h [[[c f] w] ht] ((_ & _ & Hg) & Hw & Hh & _). exact (Hg _ _ (mod32 w) (mod32 ht) (h4_mod _ _ _ Hw) (h4_mod _ _ _ Hh)).
- intros h [[[c f] w] ht] h' r ((Hc0 & Hc1 & Hg) & Hw & Hh & _) HWF Hbd HMR Hr.
  pose proof (Hg _ _ (mod32 w) (mod32 ht) (h4_mod _ _ _ Hw) (h4_mod _ _ _ Hh)) as Hp.
  cbn [sc_ret S_map gmod set_a OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FgbEnomem2P.S_ffgb_enomem2_P S_ff_get_buffer_nr_flP S_ff_get_buffer_flP] in Hr |- *. destruct Hr as (Hr & (SL & SA & Smd & Sm) & Hd' & Hwr & HwW).
  cbn [sc_pre OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FgbEnomem2P.S_ffgb_enomem2_P] in Hp.
  destruct Hp as (_ & _ & _ & Hf0 & Hf1 & Dcf & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (Hd & _) & _ &
    (pF & nF & HinF & HF1 & HF2) & _).
  destruct (mr_model B MR LAWS _ _ _ _ HMR) as (_ & Hlz & Hmt).
  assert (FWB : forall a, f <= a < f + 424 -> writable_at zsegs (h_mem h) a).
  { intros a Ha. destruct (mr_blocks B MR LAWS _ _ _ _ pF nF (a - ptr_addr (h_L h) pF) HMR HinF ltac:(lia)) as ([bb Hb] & _).
    replace (ptr_addr (h_L h) pF + (a - ptr_addr (h_L h) pF)) with a in Hb by lia.
    unfold writable_at, wview. rewrite Hb. discriminate. }
  (* nothing outside GBfp_e2 changes: the frame is back at its entry bytes *)
  assert (HS0 : hsame (GBfp_e2 (c, f)) h h').
  { split; [exact SL|]. split; [exact SA|]. split; [exact Smd|]. intros a Ha Hn.
    destruct (zdec_e f a (f + 424)) as [Hi|Hi].
    - assert (Hnf : ~ (120 <= a - f < 124) /\ ~ (276 <= a - f < 280)).
      { split; intros Q; apply Hn; left; [exists 120, 4 | exists 276, 4]; (split; [unfold FRAME_W2, FRAME_W; cbn; tauto | lia]). }
      replace a with (f + (a - f)) by lia.
      split; [exact (dflt_same_x (mkEnv (fun _ => Z_to_bv 64 0) (fun _ => [])) h h' f Hd Hd' (a - f) ltac:(lia) (proj1 Hnf) (proj2 Hnf))|].
      split; intros _; [apply Hwr; lia | apply FWB; lia].
    - apply Sm; [exact Ha|]. intros [Hx|Hx]; [unfold W0f in Hx; destruct Hx as [Hx|Hx]; [lia | apply Hn; cbn [GBfp_e2]; right; left; exact Hx]|].
      apply Hn. cbn [GBfp_e2]. right. right. exact Hx. }
  assert (HS0' : hsame (W1f c f) h h') by (split; [exact SL|]; split; [exact SA|]; split; [exact Smd | exact Sm]).
  destruct HS0 as (SL0 & SA0 & Smd0 & Sm0).
  split.
  { split; [rewrite SA0; exact HWF|]. split; [rewrite SA0; exact Hbd|]. split; [intros p n _ _; rewrite SL0; reflexivity|]. split; [|split].
    - exists (m_vmmaps (h_md h)). rewrite Smd0. destruct (h_md h) as [fd [maps lazy mat] io fs proc lim tm].
      cbn in Hlz, Hmt |- *. subst. reflexivity.
    - intros a Ha _ _ _ Hn. apply Sm0; [destruct Ha as [Ha|Ha]; [lia | pose proof (img_rng a Ha); lia] | exact Hn].
    - intros p n i Hin _ Hi Hn. destruct (mr_blocks_range B MR LAWS _ _ _ _ p n HMR Hin) as [P1 P2].
      exact (proj1 (Sm0 (ptr_addr (h_L h) p + i) ltac:(lia) Hn)). }
  split; [intros b Hb; rewrite SA0; exact Hb|].
  left. split; [lia|]. split.
  + split; [split; [right; exact Hr | intros b Hb; rewrite SA0 in Hb; exact Hb]|].
    exact (dflt_fields (mkEnv (fun _ => Z_to_bv 64 0) (fun _ => [])) h' f Hd' ltac:(lia) Hf1).
  + split.
    * split; [exact SL0|]. split; [exact SA0|]. split; [exact Smd0|]. exact Sm0.
    * intros a Ha Hw'. assert (D : W1f c f a \/ ~ W1f c f a) by (unfold W1f, W0f; lia).
      destruct D as [D|D]; [exact (HwW a D) | exact (proj1 (proj2 (Sm a Ha D)) Hw')].
- intros h a h' x [].
- intros h [[[c f] w] ht] h' r x ((_ & _ & Hg) & Hw4 & Hh4 & _) Hr _ _ Hx _ Hw. cbn [sc_ret S_map gmod set_a OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FgbEnomem2P.S_ffgb_enomem2_P] in Hr.
  pose proof (Hg _ _ (mod32 w) (mod32 ht) (h4_mod _ _ _ Hw4) (h4_mod _ _ _ Hh4)) as Hp. cbn [sc_pre OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FgbEnomem2P.S_ffgb_enomem2_P] in Hp. destruct Hp as (_ & _ & Hc1' & _ & Hf1 & _).
  destruct Hr as (_ & (_ & _ & _ & Sm) & _). apply (proj1 (proj2 (Sm x ltac:(lia) ltac:(intros Q; destruct Q as [[Q|Q]|Q]; [clear - Q Hx Hc1' Hf1 ACV; lia | clear - Q Hx Hc1' Hf1 ACV; lia | unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FgbEnomem2P.AP, ALLOC_PIXELS_G in *; lia])))). exact Hw.
Qed.
(* the old internal statement recovered at 0 *)
Theorem ffgb_enomem2_holds_of_fl : s_holds API (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FgbEnomem2P.S_ffgb_enomem2_P LOGpre ALpre EMstk) FG.
Proof. exact (ffgb_enomem2_fl_holds LOGpre ALstk ALpre EMstk 0 API AX ERRNO_LOW CSstk LOGstk FUstk CS FP GB2 LOG FU AL_st LOG_st STK). Qed.
End emfl.
End NativeWorldImage.

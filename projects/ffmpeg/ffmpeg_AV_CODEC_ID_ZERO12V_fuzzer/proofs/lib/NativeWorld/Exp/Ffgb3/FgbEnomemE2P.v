(* SPDX-License-Identifier: MIT *)
(* FgbEnomemE2P: DATA + PROVED (engine equations).
   Content: the ENOMEM leg's engine segments.
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/FgbEnomemE2P.v (logical
   NativeWorld.Exp.Ffgb3.FgbEnomemE2P); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/Codec/Gb411/FgbEnomemE2_411.v;
   generator chain: runs/ffgb-generic2/scripts/gen_e.py (HAND rewrites + SUBS, asserted).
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame Y216Nest Y216NestArith.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv FnRet CallSiteK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2Eng Gb2SpecN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import ImgRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbHarness.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Log Require Import AvLog.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec ZdenW FgbE FgbCall.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LibEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require GbFmt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Params.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Fg2SpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2CbSpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import FfgbP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FfgbGenP.
Import ListNotations.
Open Scope Z_scope.

(* ---------- the entry state ---------- *)
Definition mstk : YP09.region := YP09.mkRegion (Some 2%nat) (-80) 0 (-80) 0 [].
Definition mctx_chunks : list chunk :=
  [mkChunk 12 (CVal 4 (SLit 0)); mkChunk 16 (CVal 8 (SLit FFGB_DECODER)); mkChunk 112 (CVal 4 (SOff 200 0));
   mkChunk 116 (CVal 4 (SOff 201 0)); mkChunk 120 (CVal 4 (SOff 200 0)); mkChunk 124 (CVal 4 (SOff 201 0));
   mkChunk 136 (CVal 4 (SLit Params.FMT)); mkChunk 408 (CVal 8 (SLit FGB2));
   mkChunk 536 (CVal 8 (SLit 0)); mkChunk 720 (CVal 4 (SLit 0)); mkChunk 792 (CVal 8 (SOff 202 0))].
(* avctx: read from +12 to +800, written at +140 (sw_pix_fmt) only *)
Definition mctx : YP09.region := YP09.mkRegion (Some 10%nat) 12 880 140 144 mctx_chunks.
(* the frame: get_frame_defaults' bytes, all writable.  The zero runs at +160 and +312 are cut at +276 and +408 so
   that ff_decode_frame_props' re-entry (which drops +276..+300 and +408..+420) keeps the reference fields *)
Definition fd2lit : list chunk :=
  [mkChunk 0 (CZero 96); mkChunk 104 (CZero 12); mkChunk 116 (CVal 4 (SLit (2 ^ 32 - 1)));
   mkChunk 124 (CVal 8 (SLit (2 ^ 32))); mkChunk 132 (CZero 4); mkChunk 136 (CVal 8 (SLit (2 ^ 63)));
   mkChunk 144 (CVal 8 (SLit (2 ^ 63))); mkChunk 152 (CVal 8 (SLit (2 ^ 32))); mkChunk 160 (CZero 116); mkChunk 280 (CZero 4);
   mkChunk 284 (CVal 4 (SLit 2)); mkChunk 288 (CVal 4 (SLit 2)); mkChunk 292 (CVal 4 (SLit 2)); mkChunk 296 (CZero 8);
   mkChunk 304 (CVal 8 (SLit (2 ^ 63))); mkChunk 312 (CZero 96); mkChunk 408 (CZero 16)].
Definition fd2_chunks : list chunk := Eval cbv in (fd2lit ++ [mkChunk 276 (CVal 4 (SOff 203 0)); mkChunk 96 (CVal 8 (SOff 11 0))]).
Definition mfr : YP09.region := YP09.mkRegion (Some 11%nat) 0 424 0 424 fd2_chunks.
Definition m_facts : facts := mkFacts [(200%nat, mkAF 1 (2^31-32) 0); (201%nat, mkAF 1 (2^31-32) 0); (202%nat, mkAF 0 (2^63-1) 0); (203%nat, mkAF 0 (2^31-1) 0)] [] [].
Definition m_inv : bx := BX (SX (mkSST FG h_regs frs [mstk; mctx; mfr; edec] None m_facts) (XS [] [])) [] [] [] 210.

(* ---------- the segments ---------- *)
Definition m0s : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments gbtbl 300 [FFGB_CHECK_SIZE2] 6 m_inv with Some l => l | None => [] end.
Definition M0 : bx := nth 0 m0s m_inv.
Definition Q1 : bx := post_bx M0 (FG + 140) 264 cs0 [] [].
Definition Q1c : bx := add_condB Q1 (mkAC BC_GE (SOff 274 0) (SLit 0)).
Definition nls : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments gbtbl 300 [FFGB_FRAME_PROPS] 6 Q1c with Some l => l | None => [] end.
Definition N0 : bx := nth 0 nls m_inv.
Definition N1 : bx := nth 1 nls m_inv.
Definition N2 : bx := nth 2 nls m_inv.
Definition N3 : bx := nth 3 nls m_inv.
(* ff_decode_frame_props' re-entry: its cells dropped, width / height dropped and re-added as the atoms *)
Definition cs_fp : list (list (Z * Z) * list chunk) :=
  [([], []); ([], []);
   ([(104, 112); (116, 120); (124, 144); (276, 300); (408, 420)], [mkChunk 104 (CVal 4 (SOff 200 0)); mkChunk 108 (CVal 4 (SOff 201 0))]);
   ([], [])].
Definition drop_condsB (s : bx) : bx :=
  let ss := bss s in let G := ss_facts ss in
  BX (SX (mkSST (ss_pc ss) (ss_regs ss) (ss_fregs ss) (ss_mem ss) (ss_resv ss) (mkFacts (f_atoms G) [] (f_alias G))) (bxx s))
     (bx_d s) (bx_w s) (bx_n s) (bx_fl s).
Definition PP (S : bx) : bx := drop_condsB (post_bx S (FG + 404) 328 cs_fp [] []).
Definition P2 : bx := PP N0.
Definition P2c : bx := add_condB P2 (mkAC BC_GE (SOff 338 0) (SLit 0)).
Definition m2s : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments gbtbl 300 [FGB2] 6 P2c with Some l => l | None => [] end.
Definition M2 : bx := nth 0 m2s m_inv.
Definition P3 : bx := post_bx M2 (FG + 464) 392 cs0 [] [].
Definition P3c : bx := add_condB P3 (mkAC BC_LT (SOff 402 0) (SLit 0)).
Definition m3s : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments gbtbl 300 [AV_LOG] 6 P3c with Some l => l | None => [] end.
Definition M3 : bx := nth 0 m3s m_inv.
Definition P4 : bx := post_bx M3 (FG + 792) 456 cs0 [] [].
Definition m4s : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments gbtbl 300 [FFGB_FRAME_UNREF] 6 P4 with Some l => l | None => [] end.
Definition M4 : bx := nth 0 m4s m_inv.
Definition P5 : bx := post_bx M4 (FG + 800) 520 cs3 [] [].
Definition m5s : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments gbtbl 300 [FG + 844] 6 P5 with Some l => l | None => [] end.
Definition M5 : bx := nth 0 m5s m_inv.

Definition SKM : list sk_t :=
  [(Some 2%nat, -80, 0, -80, 0); (Some 10%nat, 12, 880, 140, 144); (Some 11%nat, 0, 424, 0, 424);
   (None, FFGB_DECODER, FFGB_DECODER + 192, FFGB_DECODER, FFGB_DECODER)].

(* the FFMAX term of a leaf: -((-x) >> 0), 32-bit shift *)
Definition eneg (n : nat) : sv := SAlu ALU_SUB (SLit 0) (SAluw ALU_SRA (SAlu ALU_SUB (SLit 0) (SOff n 0)) (SLit 0)).
Definition leaf_wh (S : bx) : Prop :=
  (In (mkChunk 104 (CVal 4 (SOff 200 0))) (r_chunks (nth 2 (ss_mem (bss S)) mfr)) \/
   In (mkChunk 104 (CVal 4 (eneg 200))) (r_chunks (nth 2 (ss_mem (bss S)) mfr))) /\
  (In (mkChunk 108 (CVal 4 (SOff 201 0))) (r_chunks (nth 2 (ss_mem (bss S)) mfr)) \/
   In (mkChunk 108 (CVal 4 (eneg 201))) (r_chunks (nth 2 (ss_mem (bss S)) mfr))).

Lemma eneg_only : forall n, only_atom n (eneg n) = true.
Proof. intros n. cbn. rewrite Nat.eqb_refl. reflexivity. Qed.
(* the FFMAX term's value for every w in [1, 2^31) (replaces the Cljr root's enumeration [eneg_range] over 1 .. 16384) *)
Lemma eneg_val : forall w, 1 <= w < 2 ^ 31 -> zalu64 ALU_SUB 0 (zalu32 ALU_SRA (zalu64 ALU_SUB 0 w) 0) = w.
Proof.
intros w Hw.
assert (S1 : forall z, - 2 ^ 31 <= z < 2 ^ 31 -> bv_swrap 32 z = z)
  by (intros z Hz; apply bv_swrap_small; change (bv_half_modulus 32) with (2 ^ 31); lia).
assert (A1 : zalu64 ALU_SUB 0 w = 2 ^ 64 - w).
{ unfold zalu64, zalu_raw, zcanon, M64. rewrite (Z.mod_small w) by lia. change (0 mod 2 ^ 64) with 0.
  rewrite <- (Z.mod_unique (0 - w) (2 ^ 64) (-1) (2 ^ 64 - w)) by lia. reflexivity. }
rewrite A1.
assert (A2 : zalu32 ALU_SRA (2 ^ 64 - w) 0 = 2 ^ 64 - w).
{ unfold zalu32, zalu_raw, zu32, zcanon, M32, M64.
  rewrite <- (Z.mod_unique (2 ^ 64 - w) (2 ^ 32) (2 ^ 32 - 1) (2 ^ 32 - w)) by lia.
  change (0 mod 2 ^ 32) with 0. change (Z.land 0 31) with 0. rewrite Z.shiftr_0_r.
  assert (E2 : bv_swrap 32 (2 ^ 32 - w) = - w).
  { unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
    rewrite <- (Z.mod_unique (2 ^ 32 - w + 2 ^ 31) (2 ^ 32) 1 (2 ^ 31 - w)) by lia. lia. }
  rewrite E2, (S1 (- w)) by lia. rewrite <- (Z.mod_unique (- w) (2 ^ 64) (-1) (2 ^ 64 - w)) by lia. reflexivity. }
rewrite A2.
unfold zalu64, zalu_raw, zcanon, M64. change (0 mod 2 ^ 64) with 0. rewrite (Z.mod_small (2 ^ 64 - w)) by lia.
rewrite <- (Z.mod_unique (0 - (2 ^ 64 - w)) (2 ^ 64) (-1) w) by lia. reflexivity.
Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma m0_eq : exploreB zsegs gbtbl 300 [FFGB_CHECK_SIZE2] 6 m_inv = Some [M0]. Proof. vm_compute. reflexivity. Qed.
Lemma n_eq : exploreB zsegs gbtbl 300 [FFGB_FRAME_PROPS] 6 Q1c = Some [N0; N1; N2; N3]. Proof. vm_compute. reflexivity. Qed.
Lemma m2_eq : exploreB zsegs gbtbl 300 [FGB2] 6 P2c = Some [M2]. Proof. vm_compute. reflexivity. Qed.
Lemma m3_eq : exploreB zsegs gbtbl 300 [AV_LOG] 6 P3c = Some [M3]. Proof. vm_compute. reflexivity. Qed.
Lemma m4_eq : exploreB zsegs gbtbl 300 [FFGB_FRAME_UNREF] 6 P4 = Some [M4]. Proof. vm_compute. reflexivity. Qed.
Lemma m5_eq : exploreB zsegs gbtbl 300 [FG + 844] 6 P5 = Some [M5]. Proof. vm_compute. reflexivity. Qed.
Lemma pp_eq : PP N1 = P2 /\ PP N2 = P2 /\ PP N3 = P2. Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma leaves_wh : leaf_wh N0 /\ leaf_wh N1 /\ leaf_wh N2 /\ leaf_wh N3.
Proof. unfold leaf_wh. vm_compute. repeat split; tauto. Qed.

(* the FFMAX term denotes the atom's value on [1, 2^31) *)
Lemma ev_eneg : forall E n z, u E n = z -> 1 <= z < 2 ^ 31 -> sv_denot E (eneg n) = Z_to_bv 64 z.
Proof.
intros E n z Hu Hz. rewrite zdenw_ok. f_equal. unfold eneg. cbn [zdenw].
rewrite Z.add_0_r, Hu. replace (zcanon z) with z by (unfold zcanon, M64; rewrite Z.mod_small by lia; reflexivity).
change (zcanon 0) with 0. apply eneg_val. exact Hz.
Qed.

Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Variables (s0 : fstate) (E0 : env) (k0 : nat) (stk : Z) (W : Z -> Prop).
Variable Ex : layout -> astate -> Z -> Prop.
Hypothesis Wrange : forall a, scratch_k B stk (s_regs s0) a \/ W a -> 0 <= a < 2 ^ 64.
Local Notation FI := (FI API s0 E0 k0 stk W Ex).

(* the branch conditions may be forgotten *)
Lemma FI_drop_conds : forall L A md E S ms, FI L A md E S ms -> FI L A md E (drop_condsB S) ms.
Proof.
intros L A md E S ms (HS & R). split; [|exact R].
destruct HS as ((HF & HX) & HD & HW & HN). split; [split|].
- destruct HF as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & (Fa & _ & Fl)).
  unfold st_okF. cbn [drop_condsB bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts f_atoms f_conds f_alias].
  refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7 (conj F8 (conj Fa (conj I Fl)))))))))).
- exact HX.
- split; [exact HD | split; [exact HW | exact HN]].
Qed.

(* [FgbCall.FI_call_same] for a callee that changes a set [Wc] of addresses inside the write set, apart from every
   engine region, and writable in every memory (a static cell) *)
Theorem FI_call_hs {Args} (Sc : scontract Args) (pc : Z) (a : Args) (Wc : Z -> Prop) :
  (forall x, Wc x \/ ~ Wc x) ->
  forall L A md E S ms ra k cs Q,
  s_holds API Sc pc -> (forall h h' x, ~ sc_exit Sc h a h' x) ->
  (forall h h' r, sc_ret Sc h a h' r -> hsame Wc h h') ->
  (forall x, Wc x -> W x) -> (forall (m : word -> option byte) x, Wc x -> writable_at zsegs m x) ->
  FnInv.FI API s0 E0 k0 stk W Ex L A md E S ms ->
  ss_pc (bss S) = pc -> ss_resv (bss S) = None ->
  ss_atoms_ltF k (bss S) = true -> (k0 <= k)%nat -> cs = repeat ([], []) (length (ss_mem (bss S))) ->
  regions_wf (post_mem (ss_mem (bss S)) cs ++ []) = true ->
  getr (ms_regs ms) 1 = Z_to_bv 64 ra ->
  call_pre_k B MR (sc_stk Sc) L A (ms_regs ms) (ms_mem ms) md ->
  arg_regs (ms_regs ms) (sc_a Sc a) ->
  sc_pre Sc (HS L A (ms_mem ms) md) a ->
  (forall x, sc_fp Sc (HS L A (ms_mem ms) md) a x -> ~ scratch_k B (sc_stk Sc) (ms_regs ms) x) ->
  (forall x, scratch_k B (sc_stk Sc) (ms_regs ms) x -> scratch_k B stk (s_regs s0) x) ->
  (forall r o, In r (ss_mem (bss S)) -> r_lo r <= o < r_hi r ->
     ~ scratch_k B (sc_stk Sc) (ms_regs ms) (base_val E (r_base r) + o) /\ ~ Wc (base_val E (r_base r) + o)) ->
  (forall regs2 h' ms',
     sc_ret Sc (HS L A (ms_mem ms) md) a h' (bv_unsigned (getr regs2 10)) ->
     FnInv.FI API s0 E0 k0 stk W Ex L A md (env_post E k regs2 (fun _ => Z_to_bv 64 0)) (post_bx S ra k cs [] []) ms' ->
     SR zsegs (mkCfg ms' md) Q) ->
  SR zsegs (mkCfg ms md) Q.
Proof.
intros Wcdec L A md E S ms ra k cs Q GS Hnx Hsame HWc HWw HFI Hpc Hrv Hat Hk0 Hcs Hwf Hra Hcp Harg Hpre Hfp Hsub Hreg K.
pose proof HFI as (HS & _ & _ & _ & Hscr & HW & _).
pose proof HS as ((HF & _) & _). pose proof HF as (_ & _ & _ & _ & _ & _ & _ & HM & _).
apply (FI_call API s0 E0 k0 stk W Ex Wrange Sc pc a L A md E S ms ra k cs [] [] Q GS Hnx HFI Hpc Hrv Hat Hk0
  ltac:(rewrite Hcs; apply repeat_length) Hwf Hra Hcp Harg Hpre Hfp Hsub).
intros L2 A2 regs2 mem2 md2 h' HMR2 OL OA Omd Om Hrt.
destruct (Hsame _ _ _ Hrt) as (SL & SA & Smd & Smem). cbn [h_L h_A h_md h_mem] in SL, SA, Smd, Smem.
assert (EL : L2 = L) by congruence. assert (EA : A2 = A) by congruence. assert (Emd : md2 = md) by congruence.
clear OL OA Omd. subst L2 A2 md2.
exists (fun _ => Z_to_bv 64 0). split; [|split; [|split]].
- intros x Hx _ Hw Hex. split; [exact Hex|]. apply (Smem x Hx). intros Hc. exact (Hw (HWc x Hc)).
- intros x Hx _. destruct (Wcdec x) as [Hc|Hc]; [exact (HWw _ x Hc)|].
  apply (proj1 (proj2 (Smem x (Wrange x Hx) Hc))).
  destruct Hx as [Hx|Hx]; [exact (Hscr x Hx) | exact (HW x Hx)].
- unfold reentry_obl. split; [|split; [|split; [|split; [|split; [|split]]]]].
  + intros r dr ad Hin o Ho _. pose proof (in_combine_l _ _ _ _ Hin) as Hr.
    destruct (mem_ok_region zsegs E (ms_mem ms) _ r HM Hr) as (B1 & B2 & _).
    assert (Hx : 0 <= base_val E (r_base r) + o < 2 ^ 64) by lia.
    destruct (Hreg r o Hr Ho) as [Hn1 Hn2].
    destruct (Om _ Hx Hn1) as [O1 O2]. destruct (Smem _ Hx Hn2) as [S1 S2].
    split; [congruence|]. rewrite S2. exact O2.
  + intros r dr ad Hin o Ho Hd. rewrite Hcs in Hin. apply in_combine_repeat in Hin. injection Hin as -> ->. discriminate Hd.
  + intros r dr ad Hin. rewrite Hcs in Hin. apply in_combine_repeat in Hin. injection Hin as -> ->. constructor.
  + constructor.
  + exact I.
  + intros r y _ [].
  + exact I.
- intros ms' HFI'. exact (K regs2 h' ms' Hrt HFI').
Qed.
End c.
End NativeWorldImage.

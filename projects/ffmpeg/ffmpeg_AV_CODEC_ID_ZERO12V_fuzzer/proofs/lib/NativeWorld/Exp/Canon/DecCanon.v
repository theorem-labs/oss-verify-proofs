(* DecCanon: RULE DATA (no proofs).
   Content: the parameter record canon_p and the canonical decode-wrapper table DEC_CANON p (six arms: E-clean,
   E-buffer -22 / -12, E-held, OK-frame for both discard bits).  Its soundness theorem is CanonWG.canon_sound.
   Lean import set (PLAYBOOK rule 8): no driver soundness module is required directly.  The unproved library rules
   (rsu, mvref, crop) are in DecCanonLibU, which no proved module imports.
   Template of the canonical decode-rule set (ProofKit, FFmpeg/Composition/Canon), rendered into a decoder root by
   stage_canon.py as theories/Harness/NativeExecution/Canon/DecCanon.v (logical NativeWorld.Exp.Canon.DecCanon); the only
   substitutions are ZERO12V_fuzzer (binary tag) and ZERO12V (codec library tag).  The decoder-local inputs it imports
   (NativeWorld.Exp.Canon.Params: FMT, CODEC, WAK, STEP, CS, VS, PIXDESC, AL_JT, pf) are written per decoder.
   Generated from runs/canon-template3/src/gen/DecCanon.v by runs/canon-template3/scripts/mk_templates.py
   (history: runs/canon-adapters{,2,3}, runs/canon-template{,2,3}, runs/canon-widen).
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 against the
   R210 image with CLJR's get_buffer chain renamed onto it.  No Admitted / Axiom; assumptions of the end theorems:
   Rocq primitives, Classical_Prop.classic, FunctionalExtensionality.functional_extensionality_dep. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP0m YP0e YP09 YP0l YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LinFM.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs Drv6Defs DrvJCDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link Require Import SiteZero SiteAlloc PatFacts LinkLib.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ZERO12VRulesBase ZERO12VRules AvLogEnt.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.FfgbRo OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvLogImg OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RsRun OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.BaRun2.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Spec OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbProps OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FfgbSpec.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.GbFuzz2.
Import ListNotations.
Open Scope Z_scope.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.

(* =====================================================================================================================
   DEC_CANON p: the canonical decode-wrapper rule for the C1 video tier (first written in runs/x1-canonical-rule), a
   parametric copy of CLJR's second table CDECK (Codec/Link/CRulesCK.v = CDecRules.v + CljrFail2.v + K1 pre-cut + K2
   keep-got), with every decoder- or binary-specific datum moved into the record p.  Its table-level soundness is
   CanonWG.canon_sound (the guarded variant: DecCanonGp / CanonGp.canon_sound_Gp).  Everything else here that names a
   binary address is an image-layer name that each root binds itself (FfgbRo.FFGB_DECODER, Gb2Spec.FGB2,
   AvLogEnt.AL_*, ALLOC_PIXELS, FgbProps.FP_RO, ...).  This module is rule DATA only (PLAYBOOK rule 8): it imports no
   driver soundness module directly; the library rules rsu / mvref / crop (unproved) live in DecCanonLibU.
   Outcome vocabulary (each outcome is taken whenever its check passes; the rule does not decide between them):
     E-clean   CR_clean:      negative (AVERROR_INVALIDDATA), got_frame 0, same heap, nothing written       (CLJR O1/O2, R210 P1)
     E-buffer  CR_buf c:      c in {-22,-12}, same heap, avctx->sw_pix_fmt and the pixel counter forgotten,
                              frame reset to get_frame_defaults (fail_cells), got_frame untouched          (CLJR O3, R210 P2)
     E-held    CR_held:       INVALIDDATA, 3n+1 new blocks, frame filled as on success, no got_frame store (CLJR O4; R210: unused)
     OK-frame  CR_ok disc:    packet size, got_frame 1, 3n+1 new blocks, frame planes/strides/refs/dims/format,
                              flags per discard bit (two outcomes, disc false/true), ctx sw_pix_fmt := fmt  (CLJR O5, R210 P3)
     OK-none:  not instantiated (no decoder of the two consumes without output).
   ===================================================================================================================== *)

(* ---------------- the parameter record ---------------- *)
Record canon_p := CanonP {
  cp_pc : Z;                          (* decode callback entry (rule PC) *)
  cp_stk : Z;                         (* stack bound of the decode contract instance *)
  cp_fmt : Z;                         (* AVPixelFormat: avctx->pix_fmt literal, frame->format, sw_pix_fmt store *)
  cp_codec_id : Z;                    (* avctx->codec_id literal *)
  cp_pad : Z;                         (* packet data bytes the decoder may read past pkt->size *)
  cp_nbuf : nat;                      (* number of planes / buffers n (3n+1 new blocks on success) *)
  cp_img : list (Z * Z);              (* format-specific constant image ranges ff_get_buffer reads: pixel descriptor
                                         entry (112 bytes) and avcodec_align_dimensions2's switch-table entry (4) *)
  cp_desc : Z;                        (* pixel descriptor entry av_frame_apply_cropping reads (crop rule) *)
  cp_dims : facts -> sv -> sv -> bool (* dimension predicate on avctx->width/height at the call *)
}.

Section Canon.
Variable p : canon_p.

Definition Q_INVALIDDATA : Z := -1094995529.
Definition is_some {X : Type} (o : option X) : bool := match o with Some _ => true | None => false end.

(* ---- computations copied verbatim from CDecRules (Targa's Dec4Chk / Dec6Chk / TargaShortClosed) ---- *)
Definition lit_at (rs : smem) (b : option nat) (o n v : Z) : bool :=
  existsb (fun r => obase_eqb (r_base r) b &&
    existsb (fun c => match c_val c with
                      | CVal w (SLit z) => (c_off c =? o) && (Z.of_N w =? n) && (z =? v)
                      | CZero l => (v =? 0) && (c_off c <=? o) && (o + n <=? c_off c + l)
                      | _ => false end) (r_chunks r)) rs.
Definition chunk_byte (c : chunk) (j : Z) : option Z :=
  if (c_off c <=? j) && (j <? c_off c + c_len c) then
    match c_val c with
    | CZero _ => Some 0
    | CVal w (SLit z) => if (Z.of_N w <=? 8) && (0 <=? z) && (z <? 2 ^ 64) then Some ((z / 2 ^ (8 * (j - c_off c))) mod 256) else None
    | _ => None end
  else None.
Definition byte_lit (rs : smem) (b : option nat) (j v : Z) : bool :=
  existsb (fun r => obase_eqb (r_base r) b &&
    existsb (fun c => match chunk_byte c j with Some x => x =? v | None => false end) (r_chunks r)) rs.
Definition chunk_lit (rs : smem) (b : option nat) (base : Z) (ch : chunk) : bool :=
  forallb (fun i => match chunk_byte ch (c_off ch + Z.of_nat i) with
                    | Some v => byte_lit rs b (base + c_off ch + Z.of_nat i) v
                    | None => false end) (seq 0 (Z.to_nat (c_len ch))).
Definition ltu (G : facts) (v : sv) (n : Z) : bool := dec_true (decide_cond2 G BC_LTU v (SLit n)).
Definition leu (G : facts) (v : sv) (n : Z) : bool := dec_true (decide_cond2 G BC_GEU (SLit n) v).
Definition lin_dec (G : facts) (c : branch_cond) (a b : sv) : bool := match decideL G c a b with Some true => true | _ => false end.
Definition eqv4 (G : facts) (a b : sv) : bool := sv_eqb a b || dec_true (decide_cond2 G BC_EQ a b).
Definition ltuL (G : facts) (v : sv) (n : Z) : bool := ltu G v n || lin_dec G BC_LTU v (SLit n).
Definition geuL (G : facts) (a b : sv) : bool := dec_true (decide_cond2 G BC_GEU a b) || lin_dec G BC_GEU a b.
Definition exact4 (ss : sstate) (b : option nat) (o n : Z) : bool :=
  match cval_at (ss_mem ss) b o 4 with Some v => ltu (ss_facts ss) v n | None => lit_at (ss_mem ss) b o 4 0 end.
Definition ptr_at (ss : sstate) (gs : list (nat * sv)) (b : option nat) (o : Z) (lo hi : Z) (others : list nat) : option (nat * Z) :=
  match cval_at (ss_mem ss) b o 8 with
  | Some (SOff b' o') =>
    if in_blk_chk (ss_facts ss) gs b' (o' + lo) (o' + hi) && forallb (fun x => negb (Nat.eqb x b')) others then Some (b', o') else None
  | _ => None
  end.
Definition img_chk (rs : smem) (a n : Z) : bool :=
  existsb (fun r => obase_eqb (r_base r) None &&
    existsb (fun c => match c_val c with CImg l => (c_off c <=? a) && (a + n <=? c_off c + l) | _ => false end) (r_chunks r)) rs.
Definition log_chk (ss : sstate) (gs : list (nat * sv)) (k : nat) : bool :=
  match sr_get (ss_regs ss) 10 with
  | SOff bc oc =>
    in_blk_chk (ss_facts ss) gs bc oc (oc + 12) &&
    match cval_at (ss_mem ss) (Some bc) oc 8 with Some (SLit z) => z =? AL_CLS | _ => false end &&
    val_at4z (ss_mem ss) (Some bc) (oc + 8) && val_at4z (ss_mem ss) None AL_LVL &&
    img_chk (ss_mem ss) (AL_CLS + 24) 8 && img_chk (ss_mem ss) AL_CBP 8
  | _ => false
  end.
(* the library's dimension check (av_image_check_size2 with the harness's max_pixels), the default cp_dims *)
Definition dimg_prod (w h : sv) : sv := SMd M_MUL (SAlu ALU_ADD w (SLit 128)) (SAlu ALU_ADD h (SLit 128)).
Definition dimg_ok (G : facts) (w h : sv) : bool :=
  ltu G w (2 ^ 31) && ltu G h (2 ^ 31) && ltu G (dimg_prod w h) (2 ^ 28).
Definition dimg_chk (ss : sstate) : bool :=
  match sr_get (ss_regs ss) 10 with
  | SOff bc oc =>
    match cval_at (ss_mem ss) (Some bc) (oc + 112) 4, cval_at (ss_mem ss) (Some bc) (oc + 116) 4 with
    | Some w, Some h => cp_dims p (ss_facts ss) w h
    | _, _ => false end
  | _ => false
  end.

(* ---- the context literals: codec id and pixel format are parameters; the rest is the harness's ---- *)
Definition C_LITS : list (Z * Z * Z) :=
  [(12, 4, 0); (16, 8, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.FfgbRo.FFGB_DECODER); (24, 4, cp_codec_id p); (64, 4, 0); (128, 8, 2 ^ 32); (136, 4, cp_fmt p);
   (408, 8, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Spec.FGB2); (536, 8, 0); (720, 4, 0); (784, 4, 0); (856, 4, 0)].
Definition C_V31 : list Z := [144; 148; 152; 156; 160; 860].
(* FFmpeg struct layout of the pinned version (TEMPLATE_RULES rule 5: one place; to be generated per FFmpeg version) *)
Definition AVCTX_SIZE : Z := 880.        (* sizeof(AVCodecContext) *)
Definition AVFRAME_SIZE : Z := 424.      (* sizeof(AVFrame) *)
Definition PIXDESC_SIZE : Z := 112.      (* sizeof(AVPixFmtDescriptor) *)
Definition MAXP_BOUND : Z := 2 ^ 24.
Definition p4_ctx (ss : sstate) (gs : list (nat * sv)) : bool :=
  match sr_get (ss_regs ss) 10, sr_get (ss_regs ss) 11 with
  | SOff bc oc, SOff bF _ =>
    let m := ss_mem ss in let G := ss_facts ss in
    in_blk_chk G gs bc oc (oc + AVCTX_SIZE) &&
    forallb (fun t => let '(o, n, v) := t in lit_at m (Some bc) (oc + o) n v) C_LITS &&
    match cval_at m (Some bc) (oc + 112) 4, cval_at m (Some bc) (oc + 116) 4,
          cval_at m (Some bc) (oc + 120) 4, cval_at m (Some bc) (oc + 124) 4 with
    | Some w, Some h, Some cw, Some ch => eqv4 G w cw && eqv4 G h ch
    | _, _, _, _ => false end &&
    match cval_at m (Some bc) (oc + 792) 8 with Some v => leu G v MAXP_BOUND | None => false end &&
    forallb (fun o => exact4 ss (Some bc) (oc + o) (2 ^ 31)) C_V31 &&
    match ptr_at ss gs (Some bc) (oc + 40) 0 64 [bc; bF] with
    | Some (bi, oi) =>
      match ptr_at ss gs (Some bi) (oi + 56) 0 104 [bc; bF; bi] with
      | Some (bl, ol) => lit_at m (Some bl) (ol + 56) 4 0
      | None => false end
    | None => false end
  | _, _ => false
  end.
Definition fdx_chunks : list chunk :=
  filter (fun ch => negb (Z.eqb (c_off ch) 120 || Z.eqb (c_off ch) 160)) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FfgbSpec.fdef_chunks ++
  [mkChunk 160 (CZero 116); mkChunk 280 (CZero 4)].
Definition p4_frame (ss : sstate) (gs : list (nat * sv)) : bool :=
  match sr_get (ss_regs ss) 10, sr_get (ss_regs ss) 11 with
  | SOff bc _, SOff bF oF =>
    let m := ss_mem ss in
    negb (Nat.eqb bc bF) && in_blk_chk (ss_facts ss) gs bF oF (oF + AVFRAME_SIZE) &&
    forallb (chunk_lit m (Some bF) oF) fdx_chunks &&
    match cval_at m (Some bF) (oF + 96) 8 with Some v => sv_eqb v (SOff bF oF) | None => false end &&
    exact4 ss (Some bF) (oF + 120) (2 ^ 32) && exact4 ss (Some bF) (oF + 276) (2 ^ 31)
  | _, _ => false
  end.
(* the packet's data block covers size + cp_pad bytes *)
Definition p4_pkt (ss : sstate) (gs : list (nat * sv)) : bool :=
  match sr_get (ss_regs ss) 10, sr_get (ss_regs ss) 11, sr_get (ss_regs ss) 13 with
  | SOff bc _, SOff bF _, SOff bp op =>
    let m := ss_mem ss in let G := ss_facts ss in
    in_blk_chk G gs bp op (op + 36) && negb (Nat.eqb bp bc) && negb (Nat.eqb bp bF) &&
    match cval_at m (Some bp) (op + 32) 4, cval_at m (Some bp) (op + 24) 8 with
    | Some vs, Some (SOff bd od) =>
      forallb (fun x => negb (Nat.eqb x bd)) [bc; bF; bp] &&
      ltuL G vs (2 ^ 31) && (od =? 0) &&
      match gs_size gs bd with
      | Some sz => geuL G sz (SAlu ALU_ADD vs (SLit (cp_pad p)))
      | None => false end
    | _, _ => false end
  | _, _, _ => false
  end.
Definition wr_at (rs : smem) (b : option nat) (o n : Z) : bool :=
  existsb (fun r => obase_eqb (r_base r) b && (r_wlo r <=? o) && (o + n <=? r_whi r)) rs.
Definition p4_got (ss : sstate) : bool :=
  match sr_get (ss_regs ss) 12 with
  | SOff 0 og =>
    (zsp ss <=? og) && wr_at (ss_mem ss) (Some 0%nat) og 4 &&
    match fact_of (f_atoms (ss_facts ss)) 0 with Some f => af_hi f + og + 4 <=? 2 ^ 47 | None => false end
  | _ => false
  end.
Definition IMGC : list (Z * Z) :=
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbProps.FP_RO ++
  [(OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvLogImg.IMG_CLS + 24, 8); (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXA, 8);
   (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RsRun.RSGOT, 8); (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.BaRun2.FREEP, 8)] ++ cp_img p.
Definition p4_img (ss : sstate) : bool :=
  let m := ss_mem ss in
  forallb (fun t => img_chk m (fst t) (snd t)) IMGC &&
  (lit_at m None OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.REPL 4 0 || img_chk m OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.REPL 4).
Definition prec_chk (ss : sstate) (gs : list (nat * sv)) (k : nat) : bool :=
  p4_ctx ss gs && p4_frame ss gs && p4_pkt ss gs && p4_got ss && p4_img ss && log_chk ss gs k.
Definition cdec_chk (ss : sstate) (gs : list (nat * sv)) (k : nat) : bool := dimg_chk ss && prec_chk ss gs k.

(* ---- the new blocks of a success: n planes, n AVBuffer (48), n AVBufferRef (24), one refstruct (72) ----
   (ZERO12VRules / R210Rules aD..aX, buf_regions, new_gs, new_atoms, FRAME_POST with [0;1;2] replaced by seq 0 n) *)
Definition aDn (k i : nat) : nat := (k + KSTEP + i)%nat.
Definition aSn (k i : nat) : nat := (k + KSTEP + cp_nbuf p + i)%nat.
Definition aLn (k i : nat) : nat := (k + KSTEP + 2 * cp_nbuf p + i)%nat.
Definition aBn (k i : nat) : nat := (k + KSTEP + 3 * cp_nbuf p + i)%nat.
Definition aRn (k i : nat) : nat := (k + KSTEP + 4 * cp_nbuf p + i)%nat.
Definition aFn (k : nat) : nat := (k + KSTEP + 5 * cp_nbuf p)%nat.
Definition aXn (k i : nat) : nat := (k + KSTEP + (5 * cp_nbuf p + 1) + i)%nat.
Definition pl (i : nat) (v : sv) : sv := if (i <? cp_nbuf p)%nat then v else SLit 0.
Definition FRAME_POSTn (k : nat) (frame : sv) (w h : sv) (cprops : list (Z * msize * sv)) : list (Z * msize * sv) :=
  map (fun i => (8 * Z.of_nat i, SZ8, pl i (P (aDn k i)))) (seq 0 8) ++
  map (fun i => (64 + 4 * Z.of_nat i, SZ4, pl i (P (aLn k i)))) (seq 0 8) ++
  [(96, SZ8, frame); (104, SZ4, P (aXn k 3)); (108, SZ4, P (aXn k 4)); (116, SZ4, SLit (cp_fmt p)); (168, SZ8, P (aXn k 2))] ++
  map (fun i => (184 + 8 * Z.of_nat i, SZ8, pl i (P (aRn k i)))) (seq 0 8) ++
  [(376, SZ8, SOff (aFn k) 32)] ++ cprops.
Definition buf_regionsn (k : nat) : smem :=
  flat_map (fun i =>
    [YP09.mkRegion (Some (aBn k i)) 0 48 0 48
       [mkChunk 0 (CVal 8 (P (aDn k i))); mkChunk 8 (CVal 8 (P (aSn k i))); mkChunk 16 (CVal 4 (SLit 1));
        mkChunk 20 (CVal 4 (SLit 0)); mkChunk 24 (CVal 8 (SLit AV_BUFFER_DEFAULT_FREE)); mkChunk 32 (CVal 8 (SLit 0));
        mkChunk 40 (CVal 4 (SLit 0)); mkChunk 44 (CVal 4 (SLit 0))];
     YP09.mkRegion (Some (aRn k i)) 0 24 0 24
       [mkChunk 0 (CVal 8 (P (aBn k i))); mkChunk 8 (CVal 8 (P (aDn k i))); mkChunk 16 (CVal 8 (P (aSn k i)))]])
    (seq 0 (cp_nbuf p)) ++
  [YP09.mkRegion (Some (aFn k)) 0 72 0 72
     [mkChunk 0 (CVal 8 (SLit 1)); mkChunk 8 (CVal 8 (SLit 0)); mkChunk 16 (CVal 8 (SLit DECODE_DATA_FREE));
      mkChunk 24 (CVal 8 (SLit AV_FREE)); mkChunk 32 (CZero 40)]].
Definition new_gsn (k : nat) : list (nat * sv) :=
  [(aFn k, SLit 72)] ++
  flat_map (fun i => [(aRn k i, SLit 24); (aBn k i, SLit 48); (aDn k i, P (aSn k i))]) (seq 0 (cp_nbuf p)).
Definition new_atomsn (k : nat) : list (nat * afact) :=
  flat_map (fun i => [(aDn k i, blkF); (aBn k i, blkF); (aRn k i, blkF);
                      (aSn k i, mkAF 1 (2 ^ 31) 0); (aLn k i, mkAF 1 (2 ^ 31) 0)]) (seq 0 (cp_nbuf p)) ++ [(aFn k, blkF)] ++
  [(aXn k 3, mkAF 1 (2 ^ 31 - 1) 0); (aXn k 4, mkAF 1 (2 ^ 31 - 1) 0)] ++
  map (fun i => (aXn k i, mkAF 0 (2 ^ 64 - 1) 0)) [0; 1; 2; 5; 6; 7; 8; 9; 10]%nat.
Definition CANON_GROW : nat := (3 * cp_nbuf p + 1)%nat.

(* ---- OK-frame / E-held: CDecRules.NC_tok0 / NC_huge0 with the format and n as parameters ---- *)
Definition ok_cells (ss : sstate) : list pcell :=
  match sr_get (ss_regs ss) 10, sr_get (ss_regs ss) 11, sr_get (ss_regs ss) 12 with
  | SOff bc oc, SOff bF oF, SOff bg og =>
    (None, ALLOC_PIXELS, 8, []) :: (Some bc, oc + 140, 4, []) :: (Some bg, og, 4, []) ::
    map (fun t : Z * Z => let '(o, n) := t in (Some bF, oF + o, n, [])) (FRAME_W ++ [(276, 4)])
  | _, _, _ => []
  end.
Definition OK_REQ : Z := 2 ^ 28.
Definition SAR_01 : Z := 2 ^ 32.
Definition sar_chk (ss : sstate) : bool :=
  match sv_ptr (sr_get (ss_regs ss) 10) with
  | Some (bc, oc) => match val_atn (ss_mem ss) bc (oc + 128) 8 with Some (SLit z) => z =? SAR_01 | _ => false end
  | None => false
  end.
Definition FRAME_POSTF (k : nat) (frame : sv) (w h : sv) (cprops : list (Z * msize * sv)) : list (Z * msize * sv) :=
  map (fun t => let '(o, z, v) := t in if o =? 116 then (o, z, SLit (cp_fmt p)) else (o, z, v)) (FRAME_POSTn k frame w h cprops).
Definition flags_term (disc : option bool) (fl pf : sv) : sv :=
  match disc with
  | Some false => fl
  | Some true => match fl with SLit z => SLit (Z.lor z 4) | _ => SAlu ALU_OR fl (SLit 4) end
  | None => SAlu ALU_OR fl (SAlu ALU_AND pf (SLit 4))
  end.
Definition cok_fin (got : bool) (disc : option bool) (ss : sstate) (k : nat) (P1 : smem) : smem :=
  match sv_ptr (sr_get (ss_regs ss) 10), sv_ptr (sr_get (ss_regs ss) 11), sv_ptr (sr_get (ss_regs ss) 12),
        sv_ptr (sr_get (ss_regs ss) 13) with
  | Some (bc, oc), Some (bF, oF), Some (bg, og), Some (bp, op) =>
    match val_at (ss_mem ss) bc (oc + 112), val_at (ss_mem ss) bc (oc + 116), val_at (ss_mem ss) bc (oc + 40),
          val_at (ss_mem ss) bF (oF + 276) with
    | Some w, Some h, Some avci, Some fl =>
      match sv_ptr avci with
      | Some (bi, oi) =>
        match val_at (ss_mem ss) bi (oi + 56) with
        | Some lpp =>
          match sv_ptr lpp with
          | Some (bl, ol) =>
            match lookups (ss_mem ss)
                    [(bc, oc + 156, 280, SZ4); (bc, oc + 144, 284, SZ4); (bc, oc + 148, 288, SZ4); (bc, oc + 152, 292, SZ4);
                     (bc, oc + 160, 296, SZ4); (bc, oc + 860, 416, SZ4); (bc, oc + 128, 124, SZ8);
                     (bl, ol + 8, 136, SZ8); (bl, ol + 64, 408, SZ8)], val_atn (ss_mem ss) bl (ol + 40) 4 with
            | Some cprops, Some pf =>
              let flv := flags_term disc fl pf in
              match (if got then sstore P1 bg og SZ4 (SLit 1) else Some P1) with
              | Some m2 =>
                match stores m2 bF (map (fun x => let '(o, z, v) := x in (oF + o, z, v))
                                   (FRAME_POSTF k (sr_get (ss_regs ss) 11) w h ((276, SZ4, flv) :: cprops))) with
                | Some m3 =>
                  match sstore m3 bc (oc + 140) SZ4 (SLit (cp_fmt p)) with
                  | Some m4 => m4 ++ buf_regionsn k
                  | None => P1 end
                | None => P1 end
              | None => P1 end
            | _, _ => P1 end
          | None => P1 end
        | None => P1 end
      | None => P1 end
    | _, _, _, _ => P1 end
  | _, _, _, _ => P1
  end.
Definition cok_reads (ss : sstate) : bool :=
  match sv_ptr (sr_get (ss_regs ss) 10), sv_ptr (sr_get (ss_regs ss) 11), sv_ptr (sr_get (ss_regs ss) 12),
        sv_ptr (sr_get (ss_regs ss) 13) with
  | Some (bc, oc), Some (bF, oF), Some _, Some _ =>
    match val_at (ss_mem ss) bc (oc + 112), val_at (ss_mem ss) bc (oc + 116), val_at (ss_mem ss) bc (oc + 40),
          val_at (ss_mem ss) bF (oF + 276) with
    | Some _, Some _, Some avci, Some _ =>
      match sv_ptr avci with
      | Some (bi, oi) =>
        match val_at (ss_mem ss) bi (oi + 56) with
        | Some lpp =>
          match sv_ptr lpp with
          | Some (bl, ol) =>
            is_some (lookups (ss_mem ss)
                    [(bc, oc + 156, 280, SZ4); (bc, oc + 144, 284, SZ4); (bc, oc + 148, 288, SZ4); (bc, oc + 152, 292, SZ4);
                     (bc, oc + 160, 296, SZ4); (bc, oc + 860, 416, SZ4); (bc, oc + 128, 124, SZ8);
                     (bl, ol + 8, 136, SZ8); (bl, ol + 64, 408, SZ8)]) && is_some (val_atn (ss_mem ss) bl (ol + 40) 4)
          | None => false end
        | None => false end
      | None => false end
    | _, _, _, _ => false end
  | _, _, _, _ => false
  end.
Definition ok_res (ss : sstate) : option sv :=
  match sv_ptr (sr_get (ss_regs ss) 13) with
  | Some (bp, op) => match val_at (ss_mem ss) bp (op + 32) with
                     | Some sz => Some (s_ext2 (ss_facts ss) true 32 sz) | None => None end
  | None => None
  end.
Definition cok_new_facts (ss : sstate) (k : nat) : facts :=
  mkFacts (new_atomsn k ++ f_atoms (ss_facts ss)) (f_conds (ss_facts ss)) (f_alias (ss_facts ss)).
(* K1: cut chunks at the cell bounds before the pattern (CRulesCK.precut / patsK) *)
Fixpoint precut (rs : smem) (cells : list pcell) : smem :=
  match cells with
  | [] => rs
  | (b, o, n, _) :: t => precut (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRulesBase.havoc rs b o n) t
  end.
Definition patsK (rs : smem) (cells : list pcell) : option smem := pats (precut rs cells) cells.
(* K2: E-held keeps the got_frame bytes *)
Definition got_cell (ss : sstate) (c : pcell) : bool :=
  match sr_get (ss_regs ss) 12, c with
  | SOff bg og, (Some b, o, _, _) => Nat.eqb b bg && (o =? og)
  | _, _ => false
  end.
Definition ok_cellsH (ss : sstate) : list pcell := List.filter (fun c => negb (got_cell ss c)) (ok_cells ss).
Definition ok_patK (ss : sstate) : option smem := patsK (ss_mem ss) (ok_cells ss).
Definition ok_patH (ss : sstate) : option smem := patsK (ss_mem ss) (ok_cellsH ss).
Definition cok_chkK (pat : sstate -> option smem) (ss : sstate) (gs : list (nat * sv)) (k : nat) : bool :=
  y216_adapter_ok ss gs && sar_chk ss && forallb pcell_wf (ok_cells ss) && is_some (pat ss) && cok_reads ss &&
  is_some (ok_res ss).
Definition NC_tok0K (disc : bool) : asite :=
  AS (ZS (cok_chkK ok_patK) (fun ss => match ok_patK ss with Some p => p | None => ss_mem ss end) ok_res)
     (fun _ k => new_gsn k) (cok_fin true (Some disc)) cok_new_facts KSTEP (fun _ => Some OK_REQ).
Definition NC_huge0K : asite :=
  AS (ZS (cok_chkK ok_patH) (fun ss => match ok_patH ss with Some p => p | None => ss_mem ss end)
         (fun _ => Some (SLit Q_INVALIDDATA)))
     (fun _ k => new_gsn k) (cok_fin false None) cok_new_facts KSTEP (fun _ => Some OK_REQ).
Definition osv_eqb (a b : option sv) : bool := match a, b with Some x, Some y => sv_eqb x y | _, _ => false end.
Definition cok_P1K (N : asite) (ss : sstate) : smem := map snd (z_l1 (cp_stk p) (a_z N) ss (zsp ss)).
Definition cok_ptr (ss : sstate) : bool :=
  match sv_ptr (sr_get (ss_regs ss) 10) with
  | Some (bc, oc) =>
    match val_at (ss_mem ss) bc (oc + 40) with
    | Some avci => osv_eqb (val_atn (ss_mem ss) bc (oc + 40) 8) (Some avci) &&
                   match sv_ptr avci with
                   | Some (bi, oi) => osv_eqb (val_atn (ss_mem ss) bi (oi + 56) 8) (val_at (ss_mem ss) bi (oi + 56))
                   | None => false end
    | None => false end
  | None => false end.
Definition cok_extraK (N : asite) (ss : sstate) (gs : list (nat * sv)) (k : nat) : bool :=
  ss_atoms_lt k ss && mem_atoms_lt k (cok_P1K N ss) && cok_ptr ss &&
  block_sep_check (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (ss_facts ss) (gbL (ss_facts ss) gs) (cok_P1K N ss).
Definition wrap_extraK (N : asite) : asite :=
  AS (ZS (fun ss gs k => zs_chk (a_z N) ss gs k && cok_extraK N ss gs k) (zs_mem (a_z N)) (zs_res (a_z N)))
     (a_new N) (a_fin N) (a_facts N) (a_step N) (a_req N).
Definition NC_tokK (disc : bool) : asite := wrap_extraK (NC_tok0K disc).
Definition NC_hugeK : asite := wrap_extraK NC_huge0K.

(* ---- E-clean: CDecRules.N_cinval ---- *)
Definition N_cinval : zsite := ZS (fun ss gs k => log_chk ss gs k) ss_mem (fun _ => Some (SLit Q_INVALIDDATA)).
(* ---- E-buffer: CljrFail2.N_tfail2 with K1 (frame reset to get_frame_defaults, counter and sw_pix_fmt forgotten) ---- *)
Definition dchunk (o n v : Z) : chunk := mkChunk o (if v =? 0 then CZero n else CVal (Z.to_N n) (SLit v)).
Definition frame_cells (bF : nat) (oF : Z) : list pcell :=
  map (fun t => let '(o, n, v) := t in
         (Some bF, oF + o, n, [if o =? 96 then mkChunk (oF + o) (CVal 8 (SOff bF oF)) else dchunk (oF + o) n v]))
      (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.GbFuzz2.frame_defaults 0).
Definition fail_cells (ss : sstate) : list pcell :=
  match sr_get (ss_regs ss) 10, sr_get (ss_regs ss) 11 with
  | SOff bc oc, SOff bF oF => (None, ALLOC_PIXELS, 8, []) :: (Some bc, oc + 140, 4, []) :: frame_cells bF oF
  | _, _ => []
  end.
Definition fail_patK (ss : sstate) : option smem := patsK (ss_mem ss) (fail_cells ss).
Definition fail_chkK (ss : sstate) (gs : list (nat * sv)) (k : nat) : bool :=
  match sr_get (ss_regs ss) 10, sr_get (ss_regs ss) 11 with
  | SOff bc oc, SOff bF oF =>
    in_blk_chk (ss_facts ss) gs bc oc (oc + 144) && in_blk_chk (ss_facts ss) gs bF oF (oF + AVFRAME_SIZE) &&
    forallb pcell_wf (fail_cells ss) && match fail_patK ss with Some _ => true | None => false end
  | _, _ => false
  end.
Definition N_tfail2K (code : Z) : zsite :=
  ZS fail_chkK (fun ss => match fail_patK ss with Some p => p | None => ss_mem ss end) (fun _ => Some (SLit code)).

(* ---- the canonical outcomes and the rule ---- *)
Definition wchk2 (P : sstate -> list (nat * sv) -> nat -> bool) (R : srule2) : srule2 :=
  MkRule2 (r2_pc R) (fun ss gs ra k => r2_check R ss gs ra k && P ss gs k) (r2_state R) (r2_gs R) (r2_k R) (r2_req R).
Definition CR_clean : srule2 := zrule (cp_stk p) (cp_pc p) KSTEP N_cinval.
Definition CR_buf (code : Z) : srule2 := zrule (cp_stk p) (cp_pc p) KSTEP (N_tfail2K code).
Definition CR_held : srule2 := arule (cp_stk p) (cp_pc p) NC_hugeK.
Definition CR_ok (disc : bool) : srule2 := arule (cp_stk p) (cp_pc p) (NC_tokK disc).
Definition DEC_CANON_BASE : list srule2 := [CR_clean; CR_buf (-22); CR_buf (-12); CR_held; CR_ok false; CR_ok true].
Definition DEC_CANON : list srule2 := map (wchk2 cdec_chk) DEC_CANON_BASE.

End Canon.
End NativeWorldImage.

(* DecCanonLibU: UNPROVED RULE DATA.
   Content: the library rules R4_rsu (av_refstruct_unref), R3_mvref (av_frame_move_ref), R3_crop (zero crop at the
   record's format and descriptor) and the full rule lists RULES_CANON / RULES_CANON_Gp / GROW_CANON.  NO SOUNDNESS THEOREM
   EXISTS for these rules in the template.  No proved module imports this one.  A walk that applies them needs a rule 16
   receipt and a soundness proof at the decoder's format before its result is more than executable evidence.
   Template of the canonical decode-rule set (ProofKit, FFmpeg/Composition/Canon), rendered into a decoder root by
   stage_canon.py as theories/Harness/NativeExecution/Canon/DecCanonLibU.v (logical NativeWorld.Exp.Canon.DecCanonLibU); the only
   substitutions are ZERO12V_fuzzer (binary tag) and ZERO12V (codec library tag).  The decoder-local inputs it imports
   (NativeWorld.Exp.Canon.Params: FMT, CODEC, WAK, STEP, CS, VS, PIXDESC, AL_JT, pf) are written per decoder.
   Generated from runs/canon-template3/src/gen/DecCanonLibU.v by runs/canon-template3/scripts/mk_templates.py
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link Require Import SiteFree.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import DecCanon DecCanonGp.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.

Section Canon.
Variable p : canon_p.

(* ---- the three library rules (shared rule text; CLJR CRsuRule4 / CRsuNullRule / CMvRule, R210 drafts
        runs/r210-statements/rocq/R210RuleStmts.v) and the zero-crop rule at format cp_fmt (per n: three planes) ---- *)
Definition N3_rsu_null : zsite :=
  ZS (fun ss gs k => match sr_get (ss_regs ss) 10 with
                     | SOff bo oo => in_blk_chk (ss_facts ss) gs bo oo (oo + 8) && zero8 (ss_mem ss) (Some bo) oo
                     | _ => false end) ss_mem (fun _ => None).
Definition R3_rsu_null : srule2 := zrule RSU_STK RSU_PC 0 N3_rsu_null.
Definition RSU1_STK : Z := 8192.
Definition rsu_parts (ss : sstate) : option (nat * Z * nat) :=
  match sr_get (ss_regs ss) 10 with
  | SOff bo oo => match val_at (ss_mem ss) (Some bo) oo with Some (SOff f 32) => Some (bo, oo, f) | _ => None end
  | _ => None end.
Definition rsu_fb (ss : sstate) : nat := match rsu_parts ss with Some (_, _, f) => f | None => 0%nat end.
Definition rsu_m0 (ss : sstate) (f : nat) : smem := List.filter (fun r => negb (obase_eqb (r_base r) (Some f))) (ss_mem ss).
Definition rsu_mem5 (ss : sstate) : smem :=
  match rsu_parts ss with
  | Some (bo, oo, f) => match sstore (rsu_m0 ss f) (Some bo) oo SZ8 (SLit 0) with Some m1 => m1 | None => ss_mem ss end
  | None => ss_mem ss end.
Definition rsu_chk5 (ss : sstate) (gs : list (nat * sv)) (k : nat) : bool :=
  match rsu_parts ss with
  | Some (bo, oo, f) =>
    match cval_at (ss_mem ss) (Some bo) oo 8 with Some (SOff f' o') => Nat.eqb f' f && (o' =? 32) | _ => false end &&
    in_blk_chk (ss_facts ss) gs bo oo (oo + 8) && negb (Nat.eqb bo f) &&
    match gs_size gs f with Some (SLit z) => z =? 72 | _ => false end &&
    lit_at (ss_mem ss) (Some f) 0 8 1 && lit_at (ss_mem ss) (Some f) 16 8 DECODE_DATA_FREE &&
    lit_at (ss_mem ss) (Some f) 24 8 AV_FREE && lit_at (ss_mem ss) (Some f) 64 8 0 &&
    match sstore (rsu_m0 ss f) (Some bo) oo SZ8 (SLit 0) with Some _ => true | None => false end
  | None => false end.
Definition N5_rsu : zsite := ZS rsu_chk5 rsu_mem5 (fun _ => None).
Definition R5_rsu : srule2 := frule RSU1_STK RSU_PC N5_rsu rsu_fb.
Definition rsu_isnull (ss : sstate) : bool :=
  match sr_get (ss_regs ss) 10 with SOff bo oo => zero8 (ss_mem ss) (Some bo) oo | _ => false end.
Definition R4_rsu : srule2 :=
  MkRule2 RSU_PC
    (fun ss gs ra k => rsu_check2 ss gs ra k &&
       (if rsu_isnull ss then r2_check R3_rsu_null ss gs ra k else r2_check R5_rsu ss gs ra k))
    (fun ss ra k => if rsu_isnull ss then r2_state R3_rsu_null ss ra k else r2_state R5_rsu ss ra k)
    (fun ss k gs => if rsu_isnull ss then gs else drop_gs (rsu_fb ss) gs)
    (fun k => (k + KSTEP)%nat) (fun _ => None).
Definition mv_mem (ss : sstate) (m0 : smem) : option smem :=
  match sv_ptr (sr_get (ss_regs ss) 10), sv_ptr (sr_get (ss_regs ss) 11) with
  | Some (Some bd, od), Some (Some bs, os) =>
    if Nat.eqb bd bs then None else
    match List.find (covers (Some bs) os) m0, List.find (covers (Some bd) od) m0 with
    | Some rsrc, Some _ =>
      let moved := map (fun c => mkChunk (c_off c - os + od) (c_val c)) (List.filter (in_struct os) (r_chunks rsrc)) in
      let selfext := match val_at (ss_mem ss) (Some bs) (os + 96) with Some (SOff b o) => Nat.eqb b bs && (o =? os) | _ => false end in
      let m1 := map (fun r => if covers (Some bd) od r then
                                YP09.mkRegion (r_base r) (r_lo r) (r_hi r) (r_wlo r) (r_whi r) (moved ++ YP09.cut_chunks (r_chunks r) od 424)
                              else if covers (Some bs) os r then
                                YP09.mkRegion (r_base r) (r_lo r) (r_hi r) (r_wlo r) (r_whi r) (mkChunk os (CZero 424) :: YP09.cut_chunks (r_chunks r) os 424)
                              else r) m0 in
      let m2 := if selfext then sstore m1 (Some bd) (od + 96) SZ8 (SOff bd od) else Some m1 in
      match m2 with
      | Some m2' => stores m2' (Some bs) (map (fun x => let '(o, z, v) := x in (os + o, z, v)) (FRAME_DEFAULTS (SOff bs os)))
      | None => None end
    | _, _ => None end
  | _, _ => None
  end.
Definition is_img (c : chunk) : bool := match c_val c with CImg _ => true | _ => false end.
Definition selfp (v : option sv) (bs : nat) (os : Z) : bool :=
  match v with Some (SOff b o) => Nat.eqb b bs && (o =? os) | _ => false end.
Definition noimg_chk (m : smem) (bs : nat) (os : Z) : bool :=
  match List.find (covers (Some bs) os) m with
  | Some r => forallb (fun c => negb (in_struct os c && is_img c)) (r_chunks r)
  | None => false end.
Definition mv3_chk (ss : sstate) (gs : list (nat * sv)) (k : nat) : bool :=
  is_some (mv_mem ss (ss_mem ss)) &&
  match sr_get (ss_regs ss) 10, sr_get (ss_regs ss) 11 with
  | SOff bd od, SOff bs os =>
    negb (Nat.eqb bd bs) && in_blk_chk (ss_facts ss) gs bd od (od + AVFRAME_SIZE) && in_blk_chk (ss_facts ss) gs bs os (os + AVFRAME_SIZE) &&
    selfp (cval_at (ss_mem ss) (Some bs) (os + 96) 8) bs os && selfp (val_at (ss_mem ss) (Some bs) (os + 96)) bs os &&
    noimg_chk (ss_mem ss) bs os
  | _, _ => false
  end.
Definition N3_mvref : zsite :=
  ZS mv3_chk (fun ss => match mv_mem ss (ss_mem ss) with Some m => m | None => ss_mem ss end) (fun _ => None).
Definition R3_mvref : srule2 := zrule 512 MVREF_PC 0 N3_mvref.
Definition pos31 (G : facts) (v : sv) : bool :=
  match v with
  | SLit z => (1 <=? z) && (z <? 2 ^ 31)
  | SOff a 0 => match fact_of (f_atoms G) a with Some fa => (1 <=? af_lo fa) && (af_hi fa <? 2 ^ 31) | None => false end
  | _ => false
  end || (ltu31 G v && dec_true (decide_cond2 G BC_GEU v (SLit 1))).
Definition plane_chk (G : facts) (gs : list (nat * sv)) (rs : smem) (bF : nat) (o : Z) : bool :=
  match cval_at rs (Some bF) o 8 with Some (SOff bd od) => in_blk_chk G gs bd od od | _ => false end.
Definition crop_chk3 (ss : sstate) (gs : list (nat * sv)) (k : nat) : bool :=
  is_some (crop_post ss 0 k) &&
  match sr_get (ss_regs ss) 10 with
  | SOff bF oF =>
    let G := ss_facts ss in let m := ss_mem ss in
    in_blk_chk G gs bF oF (oF + 376) &&
    plane_chk G gs m bF oF && plane_chk G gs m bF (oF + 8) && plane_chk G gs m bF (oF + 16) && zero8 m (Some bF) (oF + 24) &&
    match cval_at m (Some bF) (oF + 104) 4, cval_at m (Some bF) (oF + 108) 4, cval_at m (Some bF) (oF + 116) 4 with
    | Some w, Some h, Some (SLit z) => (z =? cp_fmt p) && pos31 G w && pos31 G h
    | _, _, _ => false end &&
    zero8 m (Some bF) (oF + 344) && zero8 m (Some bF) (oF + 352) && zero8 m (Some bF) (oF + 360) && zero8 m (Some bF) (oF + 368) &&
    img_chk m (cp_desc p) PIXDESC_SIZE
  | _ => false
  end.
Definition N3_crop : zsite := ZS crop_chk3 ss_mem (fun _ => Some (SLit 0)).
Definition R3_crop : srule2 := zrule 512 CROP_PC 0 N3_crop.

(* the full harness rule list a walk would use: the canonical table plus the three library rules (UNPROVED) *)
Definition RULES_CANON : list (list srule2) := [DEC_CANON p; [R4_rsu]; [R3_mvref]; [R3_crop]].
Definition GROW_CANON : list nat := [CANON_GROW p; 0; 0; 0]%nat.
(* the same with the guarded canonical table *)
Definition RULES_CANON_Gp : list (list srule2) := [DEC_CANON_Gp p; [R4_rsu]; [R3_mvref]; [R3_crop]].
End Canon.
End NativeWorldImage.

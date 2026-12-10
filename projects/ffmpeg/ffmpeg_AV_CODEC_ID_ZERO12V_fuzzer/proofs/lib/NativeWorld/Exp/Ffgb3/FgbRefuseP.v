(* SPDX-License-Identifier: MIT *)
(* FgbRefuseP: PROVED: fgb2_refuse_holds_P.
   Content: fuzz_get_buffer2's budget refusal (the ENOMEM leg's callback).
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/FgbRefuseP.v (logical
   NativeWorld.Exp.Ffgb3.FgbRefuseP); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/Codec/Gb411/FgbRefuse411.v;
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame Y216Nest Y216NestArith.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import CallSite.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2Eng.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2SpecN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigE Require Import GbArithG AlNG.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import AlNP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require GbFmt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Params.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Fg2SpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2CbSpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import FfgbP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FfgbGenP.
Import ListNotations.
Open Scope Z_scope.

(* ---------- the statement ---------- *)
Section SpecG.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.
Variables (ALstk : Z) (ALpre : hstate -> Z -> Prop).
Definition fgb2_pre_common_P (h : hstate) (a : Z * Z * Z * Z * Z * Z * Z * Z) : Prop :=
  let '(ctx, frame, cod, cid, w, ht, alloc, maxp) := a in
  h4 h (ctx + 12) 0 /\ h8 h (ctx + 16) cod /\ h4 h (ctx + 24) cid /\ h4 h (ctx + 136) Params.FMT /\ h1 h (cod + 24) 2 /\
  h4 h (frame + 104) w /\ h4 h (frame + 108) ht /\ h8 h ALLOC_PIXELS_G alloc /\ h8 h MAX_ALLOC_PIXELS_G maxp /\
  1 <= w <= 2 ^ 31 - 2 ^ Params.WAK /\ 1 <= ht <= 2 ^ 31 - 32 /\ 0 <= alloc < 2 ^ 64 /\ 0 <= maxp < 2 ^ 64 /\ 0 <= cid < 2 ^ 32 /\
  4096 <= cod <= 2 ^ 47 /\ 0 <= ctx /\ ctx + 140 <= 2 ^ 64 /\ 0 <= frame /\ frame + 112 <= 2 ^ 64 /\
  wcells h ALLOC_PIXELS_G 8 /\ (forall i, 0 <= i < 8 -> ~ owned B (h_L h) (h_A h) (ALLOC_PIXELS_G + i)) /\
  st_init_done (h_A h) = true /\
  (ctx + 140 <= frame + 104 \/ frame + 112 <= ctx + 12) /\ (ctx + 140 <= cod + 24 \/ cod + 25 <= ctx + 12) /\
  (frame + 112 <= cod + 24 \/ cod + 25 <= frame + 104) /\
  (ctx + 140 <= ALLOC_PIXELS_G \/ ALLOC_PIXELS_G + 16 <= ctx + 12) /\
  (frame + 112 <= ALLOC_PIXELS_G \/ ALLOC_PIXELS_G + 16 <= frame + 104) /\
  (cod + 25 <= ALLOC_PIXELS_G \/ ALLOC_PIXELS_G + 16 <= cod + 24) /\
  ALpre h ctx.
Definition S_fgb2_refuse_P : scontract (Z * Z * Z * Z * Z * Z * Z * Z) :=
  SC (176 + ALstk) (fun a => let '(ctx, frame, _, _, _, _, _, _) := a in [ctx; frame])
     (fun _ a x => let '(ctx, frame, cod, _, _, _, _, _) := a in g_cells ctx frame cod x)
     (fun h a => fgb2_pre_common_P h a /\
        let '(_, _, _, _, w, ht, alloc, maxp) := a in maxp < (alloc + GbFmt.pixelsf Params.pf w ht) mod 2 ^ 64)
     (fun h a h' r => let '(_, _, _, _, w, ht, alloc, _) := a in
        bv_swrap 64 r = -12 /\ h8 h' ALLOC_PIXELS_G ((alloc + GbFmt.pixelsf Params.pf w ht) mod 2 ^ 64) /\
        hsame (fun x => ALLOC_PIXELS_G <= x < ALLOC_PIXELS_G + 8) h h')
     s_noexit.
End c.
End SpecG.

(* ---------- the engine states (Gb2Eng's, with the widened atom facts) ---------- *)
Definition gctxP : YP09.region := YP09.mkRegion (Some 10%nat) 12 140 12 12
  [mkChunk 12 (CVal 4 (SLit 0)); mkChunk 16 (CVal 8 (SOff 200 0)); mkChunk 24 (CVal 4 (SOff 201 0)); mkChunk 136 (CVal 4 (SLit Params.FMT))].
Definition gctx2P : YP09.region := YP09.mkRegion (Some 29%nat) 136 140 136 136 [mkChunk 136 (CVal 4 (SLit Params.FMT))].
Definition g_facts_P : facts := mkFacts [(200%nat, mkAF 4096 (2^47) 0); (202%nat, mkAF 1 (2^31-2^Params.WAK) 0); (203%nat, mkAF 1 (2^31-32) 0)] [] [].
Definition g_inv_P : bx := BX (SX (mkSST FG_ENTRY h_regs frs [gstk; gctxP; gcod; gfr; gglob] None g_facts_P) (XS [] [])) [] [] [] 210.
Definition ga_facts_P : facts :=
  mkFacts [(22%nat, mkAF 4096 (2^63) 0); (29%nat, mkAF 0 (2^64 - 1) 0); (70%nat, mkAF 32 (2^31-1) 0); (71%nat, mkAF (2^Params.WAK) (2^31-1) 0)] [] [].
Definition ga_inv_P : bx := BX (SX (mkSST FG_AL_RET ga_regs frs [gstk2; gctx2P; gglob2] None ga_facts_P) (XS [] [])) [] [] [] 200.
Section run. Context {fx : FPState}.
Definition gLeaves_P (segs : list Segment) : list bx :=
  Eval vm_compute in match exploreB nsegs ftbl 200 [CA_avcodec_align_dimensions2; CA_avcodec_default_get_buffer2] 4 g_inv_P with Some l => l | None => [] end.
Definition gaLeaves_P (segs : list Segment) : list bx :=
  Eval vm_compute in match exploreB nsegs ftbl 200 [CA_av_image_fill_linesizes; FG_RET] 4 ga_inv_P with Some l => l | None => [] end.
End run.
Definition Lal_P : bx := nth 0 (gLeaves_P []) g_inv_P.
Definition Lref_P : bx := nth 0 (gaLeaves_P []) ga_inv_P.
Definition Lcont_P : bx := nth 1 (gaLeaves_P []) ga_inv_P.
Section eqs. Context {fx : FPState}. Variable segs : list Segment.
Lemma gE_eq_P : exploreB segs ftbl 200 [CA_avcodec_align_dimensions2; CA_avcodec_default_get_buffer2] 4 g_inv_P = Some [Lal_P]. Proof. vm_compute. reflexivity. Qed.
Lemma gaE_eq_P : exploreB segs ftbl 200 [CA_av_image_fill_linesizes; FG_RET] 4 ga_inv_P = Some [Lref_P; Lcont_P]. Proof. vm_compute. reflexivity. Qed.
End eqs.
(* the engine's leaves have Gb2Eng's shape (the facts differ, the code paths do not) *)

Definition env_ga (regs fr : bvmap 5 word) (sv : nat -> word) (xv : nat -> Z) : env :=
  mkEnv (fun n => if Nat.leb 20 n && Nat.ltb n 52 then getr regs (Z_to_bv 5 (Z.of_nat (n - 20)))
                  else if Nat.leb 61 n && Nat.ltb n 69 then sv (n - 61)%nat
                  else if Nat.leb 70 n && Nat.ltb n 74 then Z_to_bv 64 (xv (n - 70)%nat)
                  else if Nat.leb 100 n && Nat.ltb n 132 then reg_get fr (Z_to_bv 5 (Z.of_nat (n - 100)))
                  else Z_to_bv 64 0)
        (fun _ => []).
Lemma ga_regs_ok : forall regs fr sv xv, regs_ok (env_ga regs fr sv xv) ga_regs regs.
Proof.
intros regs fr sv xv r. destruct (reg_cases r) as (m & Hlt & ->).
do 32 (destruct m as [|m]; [
  lazymatch goal with |- getr ?rr ?r = _ =>
    let v := eval vm_compute in (sr_get ga_regs r) in change (getr rr r = sv_denot (env_ga regs fr sv xv) v) end;
  first [reflexivity | rewrite denot_off0; reflexivity] |]).
lia.
Qed.
Lemma ga_fregs_ok : forall regs fr sv xv, fregs_ok (env_ga regs fr sv xv) frs fr.
Proof.
intros regs fr sv xv r. destruct (reg_cases r) as (m & Hlt & ->).
do 32 (destruct m as [|m]; [
  lazymatch goal with |- reg_get ?rr ?r = _ =>
    let v := eval vm_compute in (sfr_get frs r) in change (reg_get rr r = sv_denot (env_ga regs fr sv xv) v) end;
  rewrite denot_off0; reflexivity |]).
lia.
Qed.
Definition xs6 (cod cid w ht alloc maxp : Z) : nat -> word :=
  fun i => Z_to_bv 64 (match i with 0%nat => cod | 1%nat => cid | 2%nat => w | 3%nat => ht | 4%nat => alloc | 5%nat => maxp | _ => 0 end).
(* the saved words, by stack offset 112 + 8 j: s6, s5, s4, s3, s2, s1, s0, ra *)
Definition sv_g (regs : bvmap 5 word) : nat -> word :=
  fun j => match j with 0 => getr regs 22%bv | 1 => getr regs 21%bv | 2 => getr regs 20%bv | 3 => getr regs 19%bv
  | 4 => getr regs 18%bv | 5 => getr regs 9%bv | 6 => getr regs 8%bv | _ => getr regs 1%bv end%nat.

Lemma sum_eval : forall E a b c, u E 70 = a -> u E 71 = b -> u E 72 = c -> 0 <= a * b < 2 ^ 64 ->
  bv_unsigned (sv_denot E (SAlu ALU_ADD (SMd M_MUL (SOff 70 0) (SOff 71 0)) (SOff 72 0))) = (a * b + c) mod 2 ^ 64.
Proof.
intros E a b c Ha Hb Hc Hab. pose proof (u_range E 70) as R0. pose proof (u_range E 71) as R1. pose proof (u_range E 72) as R2.
rewrite Ha in R0. rewrite Hb in R1. rewrite Hc in R2.
rewrite u_den. cbn [zden]. rewrite Ha, Hb, Hc, !Z.add_0_r.
unfold zalu64, zmd64, zalu_raw, zmd_raw.
rewrite (zc_small a), (zc_small b), (zc_small c) by lia. rewrite (zc_small a), (zc_small b) by lia.
rewrite (zc_small (a * b)) by lia. rewrite (zc_small (a * b)) by lia. rewrite (zc_small c) by lia.
unfold zcanon, M64. apply Z.mod_mod. lia.
Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma U64g : forall a, 0 <= a < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 a) = a.
Proof. intros a Ha. rewrite unsigned_lit, zcanon_small by exact Ha. reflexivity. Qed.
Lemma mb_eq : forall (m m' : word -> option byte) a, m' (Z_to_bv 64 a) = m (Z_to_bv 64 a) ->
  mbyte zsegs m' a = mbyte zsegs m a /\ (writable_at zsegs m a <-> writable_at zsegs m' a).
Proof. intros m m' a H. split; [unfold mbyte; rewrite H; reflexivity|]. unfold writable_at, wview. rewrite H. tauto. Qed.

Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.
Variables (ALstk : Z) (ALpre : hstate -> Z -> Prop).
Hypothesis ALstk0 : 0 <= ALstk.
Hypothesis AL : s_holds API (S_align_dims2_P Params.PIXDESC ALstk Params.AL_JT ALpre) ALIGN_DIMS.
Hypothesis AL_ctx : forall h c, ALpre h c -> c + 724 <= alloc_ceiling.
Hypothesis AL_local : forall h h' c, ALpre h c -> h_L h' = h_L h -> h_A h' = h_A h -> h_md h' = h_md h ->
  (forall a, 0 <= a < alloc_ceiling -> mbyte zsegs (h_mem h') a = mbyte zsegs (h_mem h) a) -> ALpre h' c.

Theorem fgb2_refuse_holds_P : s_holds API (S_fgb2_refuse_P ALstk ALpre) FGB2.
Proof.
intros [fx L A regs mem md] [[[[[[[ctx frame] cod] cid] w] ht] alloc] maxp] ((Hfrm & Harg & Hcp) & Hfp & (Hpc & Href)).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp S_fgb2_refuse_P] in Hfrm, Harg, Hcp, Hfp, Hpc, Href |- *.
unfold fgb2_pre_common_P in Hpc. cbn [h_mem h_A h_L] in Hpc.
destruct Hpc as (Ht12 & Hcod & Hcid & Hpf & Hcap & Hw4 & Hh4 & Hal & Hmx & Hw & Hh & Ra & Rm & Rc & Rcod & Rx0 & Rx1 & Rf0 & Rf1
  & Wal & Nal & Hinit & D1 & D2 & D3 & D4 & D5 & D6 & Hapre).
set (stk := 176 + ALstk) in *. assert (Hstk : stk = 176 + ALstk) by reflexivity. clearbody stk.
pose proof Hcp as Hcp0.
destruct Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
pose proof YM05.alloc_ceiling_val as ACV.
set (sp := spZ regs) in *.
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ regs) sp in Rsp.
assert (Ra0 : forall i v, nth_error [ctx; frame] i = Some v -> (i < 8)%nat -> getr regs (Z_to_bv 5 (10 + Z.of_nat i)) = Z_to_bv 64 v)
  by exact Harg.
set (E0 := h_env regs fp_regs (xs6 cod cid w ht alloc maxp)).
assert (X0 : ew E0 200 = Z_to_bv 64 cod) by exact (h_ew_x regs fp_regs _ 0).
assert (X1 : ew E0 201 = Z_to_bv 64 cid) by exact (h_ew_x regs fp_regs _ 1).
assert (X2 : ew E0 202 = Z_to_bv 64 w) by exact (h_ew_x regs fp_regs _ 2).
assert (X3 : ew E0 203 = Z_to_bv 64 ht) by exact (h_ew_x regs fp_regs _ 3).
assert (X4 : ew E0 204 = Z_to_bv 64 alloc) by exact (h_ew_x regs fp_regs _ 4).
assert (X5 : ew E0 205 = Z_to_bv 64 maxp) by exact (h_ew_x regs fp_regs _ 5).
assert (B2 : base_val E0 (Some 2%nat) = sp) by (cbn [base_val]; unfold E0; rewrite h_ew_r by lia; reflexivity).
assert (B10 : base_val E0 (Some 10%nat) = ctx).
{ cbn [base_val]. unfold E0. rewrite h_ew_r by lia. change (Z_to_bv 5 (Z.of_nat 10)) with (Z_to_bv 5 (10 + Z.of_nat 0)).
  rewrite (Ra0 0%nat ctx eq_refl ltac:(lia)). apply U64g. lia. }
assert (B11 : base_val E0 (Some 11%nat) = frame).
{ cbn [base_val]. unfold E0. rewrite h_ew_r by lia. change (Z_to_bv 5 (Z.of_nat 11)) with (Z_to_bv 5 (10 + Z.of_nat 1)).
  rewrite (Ra0 1%nat frame eq_refl ltac:(lia)). apply U64g. lia. }
assert (B200 : base_val E0 (Some 200%nat) = cod) by (cbn [base_val]; rewrite X0; apply U64g; lia).
assert (NS : forall x, g_cells ctx frame cod x -> ~ (sp - stk <= x < sp)).
{ intros x Hx Hs. apply (Hfp x Hx). unfold scratch_k. left. exact Hs. }
(* ---------- the entry state ---------- *)
set (ms0 := @mkst fx regs (Z_to_bv 64 FG_ENTRY) mem (seg_rom zsegs)).
assert (HS0 : st_okB zsegs E0 g_inv_P ms0).
{ split; [split|].
  - unfold st_okF. cbn [g_inv_P bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot].
    rewrite frs_h. split; [apply h_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Hfrm|]. split; [reflexivity|]. split; [apply h_regs_ok|]. split.
    + split; [reflexivity|]. split.
      * constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]]];
          unfold region_ok; cbn [gstk gctxP gcod gfr gglob r_base r_lo r_hi r_wlo r_whi r_chunks].
        -- rewrite B2. split; [lia|]. split; [lia|]. split; [intros o Ho; apply Hstkw; lia | constructor].
        -- rewrite B10. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
           constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]].
           ++ apply (chunkv4_ok E0 _ ctx 12 (SLit 0) 0); [lia | reflexivity | exact Ht12].
           ++ apply (chunkv8_ok E0 _ ctx 16 (SOff 200 0) cod); [lia | rewrite denot_off0; exact X0 | exact Hcod].
           ++ apply (chunkv4_ok E0 _ ctx 24 (SOff 201 0) cid); [lia | rewrite denot_off0; exact X1 | exact Hcid].
           ++ apply (chunkv4_ok E0 _ ctx 136 (SLit Params.FMT) Params.FMT); [lia | reflexivity | exact Hpf].
        -- rewrite B200. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
           constructor; [|constructor]. intros i Hi. cbn [c_len c_val cv_len] in Hi. exists (Z_to_bv 8 2).
           replace i with 0 by (cbn in Hi; lia). split; [reflexivity|]. rewrite Z.add_0_r. exact Hcap.
        -- rewrite B11. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
           constructor; [|constructor; [|constructor]].
           ++ apply (chunkv4_ok E0 _ frame 104 (SOff 202 0) w); [lia | rewrite denot_off0; exact X2 | exact Hw4].
           ++ apply (chunkv4_ok E0 _ frame 108 (SOff 203 0) ht); [lia | rewrite denot_off0; exact X3 | exact Hh4].
        -- cbn [base_val]. split; [lia|]. split; [unfold ALLOC_PIXELS_G in *; lia|]. split; [intros o Ho; lia|].
           constructor; [|constructor; [|constructor]].
           ++ apply (chunkv8_ok E0 _ 0 CA_alloc_pixels (SOff 204 0) alloc); [lia | rewrite denot_off0; exact X4 | exact Hal].
           ++ apply (chunkv8_ok E0 _ 0 CA_max_alloc_pixels (SOff 205 0) maxp); [lia | rewrite denot_off0; exact X5 | exact Hmx].
      * cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint.
        cbn [gstk gctxP gcod gfr gglob r_base r_lo r_hi]. rewrite B2, B10, B200, B11. cbn [base_val].
        unfold g_cells, ALLOC_PIXELS_G in *.
        assert (S1 : ctx + 140 <= sp - 176 \/ sp <= ctx + 12).
        { destruct (Z_le_gt_dec (ctx + 140) (sp - 176)) as [|G]; [left; lia|]. right.
          destruct (Z_le_gt_dec sp (ctx + 12)) as [|G2]; [lia|]. exfalso.
          apply (NS (Z.max (ctx + 12) (sp - 176))); [left; lia | lia]. }
        assert (S2 : cod + 25 <= sp - 176 \/ sp <= cod + 24).
        { destruct (Z_le_gt_dec (cod + 25) (sp - 176)) as [|G]; [left; lia|]. right.
          destruct (Z_le_gt_dec sp (cod + 24)) as [|G2]; [lia|]. exfalso. apply (NS (cod + 24)); [right; left; lia | lia]. }
        assert (S3 : frame + 112 <= sp - 176 \/ sp <= frame + 104).
        { destruct (Z_le_gt_dec (frame + 112) (sp - 176)) as [|G]; [left; lia|]. right.
          destruct (Z_le_gt_dec sp (frame + 104)) as [|G2]; [lia|]. exfalso.
          apply (NS (Z.max (frame + 104) (sp - 176))); [right; right; left; lia | lia]. }
        assert (S4 : CA_av_cpu_count_printed <= sp - 176) by lia.
        repeat split; lia.
    + split; [|split; exact I]. cbn [atoms_ok g_facts_P f_atoms]. unfold afact_ok.
      rewrite X0, X2, X3. rewrite !U64g by lia. cbn. repeat split; lia.
  - split; [constructor|]. split; [constructor|]. split; [constructor|]. intros i j x y _ Hi. destruct i; discriminate.
  - split; [constructor|]. split; constructor. }
destruct (exploreB_frame zsegs ftbl ftbl_ok_z _ _ _ g_inv_P _ E0 ms0 (gE_eq_P zsegs) HS0 ltac:(vm_compute; reflexivity))
  as (Lf & ms1 & E1 & HL & Hm1 & HS1 & HA1 & _ & _ & _ & Hf1).
destruct HL as [<-|[]].
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh0 & Hlz & _).
apply (SR_msteps zsegs ms0 ms1 md _ Hh0 Hlz Hm1).
assert (F1 : forall a, 0 <= a < 2 ^ 64 -> ~ (sp - 176 <= a < sp) -> ms_mem ms1 (Z_to_bv 64 a) = mem (Z_to_bv 64 a)).
{ intros a Ha Hn. apply (Hf1 a Ha). split.
  - intros t Ht. unfold skB in Ht. cbn [g_inv_P bss bx_e sx_ss ss_mem skeleton map] in Ht.
    destruct Ht as [<-|[<-|[<-|[<-|[<-|[]]]]]]; cbn [skel gstk gctxP gcod gfr gglob r_base r_lo r_hi r_wlo r_whi]; first [lia | rewrite B2; lia].
  - intros q []. }
pose proof HS1 as ((HF1 & _) & _).
pose proof (st_okF_regs_ok zsegs E1 _ ms1 HF1) as R1.
pose proof HF1 as (Hfr1 & _ & _ & _ & Hfrm1 & _ & _ & HM1 & _).
assert (EA : forall n, (n < 210)%nat -> ew E1 n = ew E0 n) by exact (proj1 HA1).
assert (Ereg : forall n, (n < 32)%nat -> ew E1 n = getr regs (Z_to_bv 5 (Z.of_nat n))).
{ intros n Hn. rewrite EA by lia. unfold E0. apply h_ew_r. lia. }
set (regs1 := ms_regs ms1) in *. set (mem1 := ms_mem ms1) in *.
assert (RL : forall (r : reg) v, sr_get (ss_regs (bss Lal_P)) r = v -> getr regs1 r = sv_denot E1 v).
{ intros r v Hv. rewrite (R1 r). f_equal. exact Hv. }
assert (B2' : base_val E1 (Some 2%nat) = sp) by (cbn [base_val]; rewrite EA by lia; exact B2).
assert (Gsp : forall o, -176 <= o <= 0 -> sv_denot E1 (SOff 2 o) = Z_to_bv 64 (sp + o)).
{ intros o Ho. cbn [sv_denot]. f_equal. f_equal. exact B2'. }
assert (G1 : getr regs1 1%bv = Z_to_bv 64 FG_AL_RET) by (rewrite (RL 1%bv (SLit FG_AL_RET)) by (vm_compute; reflexivity); reflexivity).
assert (G2 : getr regs1 2%bv = Z_to_bv 64 (sp - 176)) by (rewrite (RL 2%bv (SOff 2 (-176))) by (vm_compute; reflexivity); apply Gsp; lia).
assert (G10 : getr regs1 10%bv = Z_to_bv 64 ctx).
{ rewrite (RL 10%bv (SOff 10 0)) by (vm_compute; reflexivity). rewrite denot_off0, (Ereg 10%nat) by lia.
  exact (Ra0 0%nat ctx eq_refl ltac:(lia)). }
assert (G11 : getr regs1 11%bv = Z_to_bv 64 (sp - 164)) by (rewrite (RL 11%bv (SOff 2 (-164))) by (vm_compute; reflexivity); apply Gsp; lia).
assert (G12 : getr regs1 12%bv = Z_to_bv 64 (sp - 168)) by (rewrite (RL 12%bv (SOff 2 (-168))) by (vm_compute; reflexivity); apply Gsp; lia).
assert (G13 : getr regs1 13%bv = Z_to_bv 64 (sp - 160)) by (rewrite (RL 13%bv (SOff 2 (-160))) by (vm_compute; reflexivity); apply Gsp; lia).
assert (Gk : forall (n : nat), (n < 32)%nat -> sr_get (ss_regs (bss Lal_P)) (Z_to_bv 5 (Z.of_nat n)) = SOff n 0 ->
  getr regs1 (Z_to_bv 5 (Z.of_nat n)) = getr regs (Z_to_bv 5 (Z.of_nat n))).
{ intros n Hn Hv. rewrite (RL _ _ Hv), denot_off0. apply Ereg. exact Hn. }
assert (G4 : getr regs1 4%bv = getr regs 4%bv) by exact (Gk 4%nat ltac:(lia) ltac:(vm_compute; reflexivity)).
assert (Hsp1 : spZ regs1 = sp - 176) by (unfold spZ; rewrite G2; apply U64g; lia).
(* the frame after the entry run: saved words, w and h, writable *)
set (r0 := nth 0 (ss_mem (bss Lal_P)) gstk).
assert (Hr0in : In r0 (ss_mem (bss Lal_P))) by (apply nth_In; vm_compute; lia).
assert (Hr0 : r_base r0 = Some 2%nat /\ r_wlo r0 = -176 /\ r_whi r0 = 0) by (vm_compute; repeat split).
destruct (mem_ok_region zsegs E1 mem1 _ r0 HM1 Hr0in) as (_ & _ & Hwr0 & Hch0).
destruct Hr0 as (Hb0 & Hl0 & Hh0'). rewrite Hb0, B2' in Hwr0, Hch0. rewrite Hl0, Hh0' in Hwr0.
rewrite Forall_forall in Hch0.
assert (W2stk : forall a, sp - 176 <= a < sp -> writable_at zsegs mem1 a).
{ intros a Ha. replace a with (sp + (a - sp)) by lia. apply Hwr0. lia. }
assert (CH : forall k ch, nth_error (r_chunks r0) k = Some ch -> chunk_ok zsegs E1 mem1 sp ch).
{ intros k ch Hk. apply Hch0. exact (nth_error_In _ _ Hk). }
assert (FW : fld4 mem1 (sp - 164) w).
{ replace (sp - 164) with (sp + (-164)) by lia.
  apply (chunk_fld4 E1 mem1 sp (-164) (SOff 202 0) w); [lia | rewrite denot_off0, EA by lia; exact X2 | apply (CH 1%nat); vm_compute; reflexivity]. }
assert (FH : fld4 mem1 (sp - 168) ht).
{ replace (sp - 168) with (sp + (-168)) by lia.
  apply (chunk_fld4 E1 mem1 sp (-168) (SOff 203 0) ht); [lia | rewrite denot_off0, EA by lia; exact X3 | apply (CH 0%nat); vm_compute; reflexivity]. }
assert (SW1 : forall j, (j < 8)%nat -> fld8 mem1 (sp - 176 + 112 + 8 * Z.of_nat j) (bv_unsigned (sv_g regs j))).
{ intros j Hj.
  destruct j as [|[|[|[|[|[|[|[|j]]]]]]]]; try lia;
  [ pose proof (CH 2%nat (mkChunk (-64) (CVal 8 (SOff 22 0))) ltac:(vm_compute; reflexivity)) as C
  | pose proof (CH 3%nat (mkChunk (-56) (CVal 8 (SOff 21 0))) ltac:(vm_compute; reflexivity)) as C
  | pose proof (CH 4%nat (mkChunk (-48) (CVal 8 (SOff 20 0))) ltac:(vm_compute; reflexivity)) as C
  | pose proof (CH 5%nat (mkChunk (-40) (CVal 8 (SOff 19 0))) ltac:(vm_compute; reflexivity)) as C
  | pose proof (CH 6%nat (mkChunk (-32) (CVal 8 (SOff 18 0))) ltac:(vm_compute; reflexivity)) as C
  | pose proof (CH 7%nat (mkChunk (-24) (CVal 8 (SOff 9 0))) ltac:(vm_compute; reflexivity)) as C
  | pose proof (CH 8%nat (mkChunk (-16) (CVal 8 (SOff 8 0))) ltac:(vm_compute; reflexivity)) as C
  | pose proof (CH 9%nat (mkChunk (-8) (CVal 8 (SOff 1 0))) ltac:(vm_compute; reflexivity)) as C ];
  match goal with |- fld8 _ ?x ?z => match type of C with chunk_ok _ _ _ _ (mkChunk ?o (CVal 8 ?v)) =>
    replace x with (sp + o) by lia; apply (chunk_fld8 E1 mem1 sp o v z);
    [ apply bv_unsigned_in_range
    | rewrite denot_off0, Ereg by lia; rewrite Z_to_bv_bv_unsigned; cbn [sv_g];
      first [reflexivity | f_equal; apply bv_eq; reflexivity]
    | exact C ] end end. }
assert (F1w : forall x : word, ~ (spZ regs - 176 <= bv_unsigned x < spZ regs) -> mem1 x = mem x).
{ intros x Hx. rewrite <- (Z_to_bv_bv_unsigned 64 x). apply F1; [apply bv_unsigned_in_range | exact Hx]. }
assert (FC : forall a, g_cells ctx frame cod a -> mbyte zsegs mem1 a = mbyte zsegs mem a /\
   (writable_at zsegs mem a <-> writable_at zsegs mem1 a)).
{ intros a Ha. apply mb_eq. apply F1; [unfold g_cells, ALLOC_PIXELS_G in *; lia | intros Hs; apply (NS a Ha); lia]. }
(* ---------- the call of avcodec_align_dimensions2, by its contract ---------- *)
rewrite (st_okF_mkst zsegs E1 _ ms1 HF1 ltac:(vm_compute; reflexivity)).
apply (call_site API AX ERRNO_LOW (S_align_dims2_P Params.PIXDESC ALstk Params.AL_JT ALpre) ALIGN_DIMS (ctx, sp - 164, sp - 168, sp - 160, w, ht) _
  (fp_of ms1) L A md regs regs1 mem mem1 stk 176 AL Hcp0);
  cbn [sc_stk sc_a sc_pre sc_fp sc_ret sc_exit S_align_dims2_P];
  [lia | reflexivity | lia | lia | exact Hsp1 | exact F1w | exact W2stk | rewrite G1; vm_compute; reflexivity
  | exact G4 | exact Hfrm1 | | exact Hinit | intros ? ? ? [] | | |].
{ intros i v Hn Hi. destruct i as [|[|[|[|i]]]]; cbn [nth_error] in Hn; try (destruct i; discriminate); injection Hn as <-.
  + replace (Z_to_bv 5 (10 + Z.of_nat 0)) with (10%bv : reg) by (apply bv_eq; reflexivity). exact G10.
  + replace (Z_to_bv 5 (10 + Z.of_nat 1)) with (11%bv : reg) by (apply bv_eq; reflexivity). exact G11.
  + replace (Z_to_bv 5 (10 + Z.of_nat 2)) with (12%bv : reg) by (apply bv_eq; reflexivity). exact G12.
  + replace (Z_to_bv 5 (10 + Z.of_nat 3)) with (13%bv : reg) by (apply bv_eq; reflexivity). exact G13. }
{ pose proof YM05.alloc_ceiling_val as ACV0. pose proof (AL_ctx _ _ Hapre) as Hctx.
  split; [|split; [exact FW|split; [exact FH|split; [lia|split; [lia|]]]]].
  - apply (AL_local (HS L A mem md) (HS L A mem1 md) ctx Hapre eq_refl eq_refl eq_refl).
    intros a Ha. cbn [h_mem]. apply mb_eq. apply F1; lia.
  - split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [intros i Hi; apply W2stk; lia|]. split; [intros i Hi; apply W2stk; lia|]. split; [intros i Hi; apply W2stk; lia|].
    split; [intros i Hi Ho; cbn [h_L h_A] in Ho; pose proof (mr_owned_low B MR LAWS _ _ _ _ _ HMR Ho); lia|].
    split; [intros i Hi Ho; cbn [h_L h_A] in Ho; pose proof (mr_owned_low B MR LAWS _ _ _ _ _ HMR Ho); lia|].
    split; [intros i Hi Ho; cbn [h_L h_A] in Ho; pose proof (mr_owned_low B MR LAWS _ _ _ _ _ HMR Ho); lia|].
    split; [lia|]. split; [lia|]. split; [lia|].
    intros x Hx. unfold al_cells in Hx. split; [lia|]. split; lia. }
{ intros x Hx. unfold al_cells in Hx. unfold scratch_k. rewrite Hsp1. lia. }
intros MR1 fx2 L2 A2 regs2 mem2 md2 h' Hfrm2 Hfx2 Hpres2 HMR2 Hscr2 OL OA Omd Omem Hret2.
destruct Hret2 as ((SL & SA & Smd & Smem) & Hw' & Hh' & Hla & Ww & Wh & Wa). cbn [h_L h_A h_md h_mem] in SL, SA, Smd, Smem.
assert (EL : L2 = L) by congruence. assert (EA2 : A2 = A) by congruence. assert (Emd : md2 = md) by congruence.
rewrite EL, EA2, Emd in *. clear EL EA2 Emd L2 A2 md2.
(* ---------- after the call: memory transports ---------- *)
assert (P2 : forall r, callee_saved r -> getr regs2 (Z_to_bv 5 r) = getr regs1 (Z_to_bv 5 r)) by exact Hpres2.
assert (Hsp2 : spZ regs2 = sp - 176).
{ unfold spZ. pose proof (P2 2 ltac:(unfold callee_saved; lia)) as H. replace (Z_to_bv 5 2) with (2%bv : reg) in H by (apply bv_eq; reflexivity).
  rewrite H. exact Hsp1. }
assert (T21 : forall a, 0 <= a < 2 ^ 64 -> ~ scratch_k B ALstk regs1 a -> ~ al_cells (sp - 164) (sp - 168) (sp - 160) a ->
  mbyte zsegs mem2 a = mbyte zsegs mem1 a /\ (writable_at zsegs mem1 a <-> writable_at zsegs mem2 a)).
{ intros a Ha Hn Hc. destruct (Omem a Ha Hn) as [O1 O2]. destruct (Smem a Ha Hc) as [S1 S2].
  split; [congruence|]. rewrite S2. exact O2. }
assert (NSC : forall a, sp - 176 <= a < sp -> ~ scratch_k B ALstk regs1 a).
{ intros a Ha. unfold scratch_k. rewrite Hsp1. lia. }
assert (NSG : forall a, g_cells ctx frame cod a -> ~ scratch_k B ALstk regs1 a /\ ~ al_cells (sp - 164) (sp - 168) (sp - 160) a /\
   ~ (sp - 176 <= a < sp)).
{ intros a Ha. pose proof (Hfp a Ha) as Hn. unfold scratch_k in Hn |- *. rewrite Hsp1. unfold al_cells.
  change (spZ regs) with sp in Hn. lia. }
assert (TG : forall a, g_cells ctx frame cod a ->
  mbyte zsegs mem2 a = mbyte zsegs mem a /\ (writable_at zsegs mem a <-> writable_at zsegs mem2 a)).
{ intros a Ha. destruct (NSG a Ha) as (N1 & N2 & N3).
  assert (Hr : 0 <= a < 2 ^ 64) by (unfold g_cells, ALLOC_PIXELS_G in Ha; lia).
  destruct (T21 a Hr N1 N2) as [Q1 Q2]. destruct (FC a Ha) as [Q3 Q4]. split; [congruence|]. rewrite Q4. exact Q2. }
assert (T4 : forall a z, (forall k, 0 <= k < 4 -> mbyte zsegs mem2 (a + k) = mbyte zsegs mem (a + k)) -> fld4 mem a z -> fld4 mem2 a z)
  by (intros a z H F k Hk; rewrite H by lia; exact (F k Hk)).
assert (T8 : forall a z, (forall k, 0 <= k < 8 -> mbyte zsegs mem2 (a + k) = mbyte zsegs mem (a + k)) -> fld8 mem a z -> fld8 mem2 a z)
  by (intros a z H F k Hk; rewrite H by lia; exact (F k Hk)).
assert (H2c : forall a z, 0 <= a -> a + 4 <= 2 ^ 64 -> (forall k, 0 <= k < 4 -> ~ scratch_k B ALstk regs1 (a + k)) ->
   h4 h' a z -> fld4 mem2 a z).
{ intros a z H0 H1 Hn H k Hk. rewrite <- (proj1 (Omem (a + Z.of_nat k) ltac:(lia) (Hn (Z.of_nat k) ltac:(lia)))). exact (H k Hk). }
assert (G9 : getr regs2 9%bv = Z_to_bv 64 ctx).
{ replace (9%bv : reg) with (Z_to_bv 5 9) by (apply bv_eq; reflexivity). rewrite (P2 9) by (unfold callee_saved; lia).
  replace (Z_to_bv 5 9) with (9%bv : reg) by (apply bv_eq; reflexivity).
  rewrite (RL 9%bv (SOff 10 0)) by (vm_compute; reflexivity). rewrite denot_off0, (Ereg 10%nat) by lia.
  exact (Ra0 0%nat ctx eq_refl ltac:(lia)). }
set (xv := fun i : nat => match i with 0%nat => ah ht | 1%nat => GbFmt.awf Params.pf w | 2%nat => alloc | _ => maxp end).
set (E2 := env_ga regs2 (@fp_regs fx2) (sv_g regs) xv).
pose proof (awP_facts w ltac:(lia)) as AW. pose proof (ah_facts_n ht ltac:(lia)) as AH. pose proof (proj2 (awP_facts w ltac:(lia))) as AW16.
pose proof (ah_ge32 ht ltac:(lia)) as AH32.
assert (V70 : ew E2 70 = Z_to_bv 64 (ah ht)) by reflexivity.
assert (V71 : ew E2 71 = Z_to_bv 64 (GbFmt.awf Params.pf w)) by reflexivity.
assert (V72 : ew E2 72 = Z_to_bv 64 alloc) by reflexivity.
assert (V73 : ew E2 73 = Z_to_bv 64 maxp) by reflexivity.
assert (BS : base_val E2 (Some 22%nat) = sp - 176) by exact Hsp2.
assert (BC : base_val E2 (Some 29%nat) = ctx).
{ change (bv_unsigned (getr regs2 (Z_to_bv 5 (Z.of_nat 9))) = ctx).
  replace (Z_to_bv 5 (Z.of_nat 9)) with (9%bv : reg) by (apply bv_eq; reflexivity). rewrite G9. apply U64g. lia. }
assert (HS2 : st_okB zsegs E2 ga_inv_P (@mkst fx2 regs2 (Z_to_bv 64 FG_AL_RET) mem2 (seg_rom zsegs))).
{ split; [split|].
  - unfold st_okF. cbn [ga_inv_P bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot].
    split; [apply ga_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Hfrm2|]. split; [reflexivity|]. split; [apply ga_regs_ok|]. split.
    + split; [reflexivity|]. split.
      * constructor; [|constructor; [|constructor; [|constructor]]];
          unfold region_ok; cbn [gstk2 gctx2P gglob2 r_base r_lo r_hi r_wlo r_whi r_chunks].
        -- rewrite BS. split; [lia|]. split; [lia|]. split.
           { intros o Ho. destruct (Z_lt_le_dec (sp - 176 + o) (sp - 144)) as [Lo|Hi].
             - assert (Hc : al_cells (sp - 164) (sp - 168) (sp - 160) (sp - 176 + o) \/ sp - 176 + o < sp - 168) by (unfold al_cells; lia).
               destruct Hc as [[Hc|[Hc|Hc]]|Hc].
               + apply (proj2 (Omem (sp - 176 + o) ltac:(lia) (NSC (sp - 176 + o) ltac:(lia)))). replace (sp - 176 + o) with (sp - 164 + (o - 12)) by lia. apply Ww. lia.
               + apply (proj2 (Omem (sp - 176 + o) ltac:(lia) (NSC (sp - 176 + o) ltac:(lia)))). replace (sp - 176 + o) with (sp - 168 + (o - 8)) by lia. apply Wh. lia.
               + apply (proj2 (Omem (sp - 176 + o) ltac:(lia) (NSC (sp - 176 + o) ltac:(lia)))). replace (sp - 176 + o) with (sp - 160 + (o - 16)) by lia. apply Wa. lia.
               + lia.
             - apply (proj2 (T21 (sp - 176 + o) ltac:(lia) (NSC (sp - 176 + o) ltac:(lia)) ltac:(unfold al_cells; lia))). apply W2stk. lia. }
           apply Forall_app. split.
           { constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]]]].
             - apply (chunkv4_ok E2 _ _ 8 (SOff 70 0) (ah ht)); [lia | rewrite denot_off0; exact V70|].
               apply H2c; [lia | lia | intros k Hk; apply NSC; lia |]. replace (sp - 176 + 8) with (sp - 168) by lia. exact Hh'.
             - apply (chunkv4_ok E2 _ _ 12 (SOff 71 0) (GbFmt.awf Params.pf w)); [lia | rewrite denot_off0; exact V71|].
               apply H2c; [lia | lia | intros k Hk; apply NSC; lia |]. replace (sp - 176 + 12) with (sp - 164) by lia. exact Hw'.
             - apply (chunkv4_ok E2 _ _ 16 (SLit 8) 8); [lia | reflexivity|].
               apply H2c; [lia | lia | intros k Hk; apply NSC; lia |]. replace (sp - 176 + 16) with (sp - 160 + 4 * 0) by lia. apply Hla. lia.
             - apply (chunkv4_ok E2 _ _ 20 (SLit 8) 8); [lia | reflexivity|].
               apply H2c; [lia | lia | intros k Hk; apply NSC; lia |]. replace (sp - 176 + 20) with (sp - 160 + 4 * 1) by lia. apply Hla. lia.
             - apply (chunkv4_ok E2 _ _ 24 (SLit 8) 8); [lia | reflexivity|].
               apply H2c; [lia | lia | intros k Hk; apply NSC; lia |]. replace (sp - 176 + 24) with (sp - 160 + 4 * 2) by lia. apply Hla. lia.
             - apply (chunkv4_ok E2 _ _ 28 (SLit 8) 8); [lia | reflexivity|].
               apply H2c; [lia | lia | intros k Hk; apply NSC; lia |]. replace (sp - 176 + 28) with (sp - 160 + 4 * 3) by lia. apply Hla. lia. }
           apply Forall_forall. intros ch Hin. apply in_map_iff in Hin as (j & <- & Hj). apply in_seq in Hj.
           apply (chunkv8_ok E2 _ _ _ (SOff (61 + j) 0) (bv_unsigned (sv_g regs j))); [apply bv_unsigned_in_range| |].
           { rewrite denot_off0, Z_to_bv_bv_unsigned. unfold E2, env_ga. cbn [ew].
             destruct j as [|[|[|[|[|[|[|[|j]]]]]]]]; try lia; reflexivity. }
           intros k Hk. replace (sp - 176 + (112 + 8 * Z.of_nat j) + Z.of_nat k) with (sp - 176 + 112 + 8 * Z.of_nat j + Z.of_nat k) by lia.
           change (ms_mem (mkst regs2 (Z_to_bv 64 FG_AL_RET) mem2 (seg_rom zsegs))) with mem2. rewrite (proj1 (T21 (sp - 176 + 112 + 8 * Z.of_nat j + Z.of_nat k) ltac:(lia) (NSC (sp - 176 + 112 + 8 * Z.of_nat j + Z.of_nat k) ltac:(lia)) ltac:(unfold al_cells; lia))). exact (SW1 j ltac:(lia) k Hk).
        -- rewrite BC. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|]. constructor; [|constructor].
           apply (chunkv4_ok E2 _ ctx 136 (SLit Params.FMT) Params.FMT); [lia | reflexivity|].
           apply T4; [|exact Hpf]. intros k Hk. apply TG. unfold g_cells. lia.
        -- cbn [base_val]. split; [lia|]. split; [unfold ALLOC_PIXELS_G in *; lia|].
           split; [intros o Ho; replace (0 + o) with o by lia; apply (proj2 (TG o ltac:(unfold g_cells, ALLOC_PIXELS_G; lia))); replace o with (ALLOC_PIXELS_G + (o - CA_alloc_pixels)) by (unfold ALLOC_PIXELS_G; lia); apply Wal; unfold ALLOC_PIXELS_G; lia|].
           constructor; [|constructor; [|constructor]].
           ++ apply (chunkv8_ok E2 _ 0 CA_alloc_pixels (SOff 72 0) alloc); [lia | rewrite denot_off0; exact V72|].
              apply T8; [|exact Hal]. intros k Hk. apply TG. unfold g_cells, ALLOC_PIXELS_G. lia.
           ++ apply (chunkv8_ok E2 _ 0 CA_max_alloc_pixels (SOff 73 0) maxp); [lia | rewrite denot_off0; exact V73|].
              apply T8; [|exact Hmx]. intros k Hk. apply TG. unfold g_cells, ALLOC_PIXELS_G. lia.
      * cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint.
        cbn [gstk2 gctx2P gglob2 r_base r_lo r_hi]. rewrite BS, BC. cbn [base_val].
        assert (S1 : ctx + 140 <= sp - 176 \/ sp <= ctx + 136).
        { destruct (Z_le_gt_dec (ctx + 140) (sp - 176)) as [|Gq]; [left; lia|]. right.
          destruct (Z_le_gt_dec sp (ctx + 136)) as [|Gq2]; [lia|]. exfalso.
          apply (NS (Z.max (ctx + 136) (sp - 176))); [left; lia | lia]. }
        unfold ALLOC_PIXELS_G in *. repeat split; lia.
    + split; [|split; exact I]. cbn [atoms_ok ga_facts_P f_atoms]. unfold afact_ok. cbn [af_lo af_hi af_al2].
      change (bv_unsigned (ew E2 22)) with (spZ regs2). rewrite Hsp2, V70, V71, !U64g by lia.
      pose proof (bv_unsigned_in_range 64 (ew E2 29)) as R29. change (bv_modulus 64) with (2 ^ 64) in R29.
      rewrite !Z.mod_1_r. repeat split; lia.
  - split; [constructor|]. split; [constructor|]. split; [constructor|]. intros i j x y _ Hi. destruct i; discriminate.
  - split; [constructor|]. split; constructor. }
destruct (mr_model B MR LAWS _ _ _ _ HMR2) as (Hh2 & Hlz2 & _).
destruct (exploreB_frame zsegs ftbl ftbl_ok_z _ _ _ ga_inv_P _ E2 _ (gaE_eq_P zsegs) HS2 ltac:(vm_compute; reflexivity))
  as (Lf & ms3 & E3 & HL3 & Hm3 & HS3 & HA3 & _ & _ & _ & Hf3).
rewrite G1. apply (SR_msteps zsegs _ ms3 md _ Hh2 Hlz2 Hm3).
assert (EA3 : forall n, (n < 200)%nat -> ew E3 n = ew E2 n) by exact (proj1 HA3).
assert (SUM : bv_unsigned (sv_denot E3 (SAlu ALU_ADD (SMd M_MUL (SOff 70 0) (SOff 71 0)) (SOff 72 0))) = (alloc + GbFmt.pixelsf Params.pf w ht) mod 2 ^ 64).
{ rewrite (sum_eval E3 (ah ht) (GbFmt.awf Params.pf w) alloc).
  - change (GbFmt.pixelsf Params.pf w ht) with (GbFmt.awf Params.pf w * ah ht). f_equal. ring.
  - unfold u. rewrite EA3, V70 by lia. apply U64g. lia.
  - unfold u. rewrite EA3, V71 by lia. apply U64g. lia.
  - unfold u. rewrite EA3, V72 by lia. apply U64g. lia.
  - nia. }
destruct HL3 as [<-|[<-|[]]].
2:{ (* the budget is not exceeded: contradicts the refusal precondition *)
  exfalso. assert (Hin : In (mkAC BC_GEU (SOff 73 0) (SAlu ALU_ADD (SMd M_MUL (SOff 70 0) (SOff 71 0)) (SOff 72 0)))
                        (f_conds (ss_facts (bss Lcont_P)))) by (vm_compute; tauto).
  pose proof HS3 as [[(_ & _ & _ & _ & _ & _ & _ & _ & (_ & HC & _)) _] _].
  pose proof (conds_ok_In E3 _ _ HC Hin) as Hc. unfold acond_ok in Hc. cbn [ac_c ac_a ac_b branch_taken] in Hc.
  unfold bv_ltu in Hc. apply negb_true_iff, Z.ltb_ge in Hc. rewrite SUM, denot_off0, EA3, V73, U64g in Hc by lia. lia. }
(* ---------- the refusal leaf: the epilogue and the ret ---------- *)
pose proof HS3 as ((HF3 & _) & _).
pose proof (st_okF_regs_ok zsegs E3 _ ms3 HF3) as R3.
pose proof HF3 as (Hfr3 & _ & _ & _ & Hfrm3 & _ & _ & HM3 & _).
set (regs3 := ms_regs ms3) in *. set (mem3 := ms_mem ms3) in *.
assert (RL3 : forall (r : reg) v, sr_get (ss_regs (bss Lref_P)) r = v -> getr regs3 r = sv_denot E3 v).
{ intros r v Hv. rewrite (R3 r). f_equal. exact Hv. }
assert (V3 : forall (r : Z) (k : nat), (k < 200)%nat -> sr_get (ss_regs (bss Lref_P)) (Z_to_bv 5 r) = SOff k 0 ->
  getr regs3 (Z_to_bv 5 r) = ew E2 k).
{ intros r k Hk Hv. rewrite (RL3 _ _ Hv), denot_off0. apply EA3. exact Hk. }
assert (G31 : getr regs3 1%bv = getr regs 1%bv).
{ replace (1%bv : reg) with (Z_to_bv 5 1) by (apply bv_eq; reflexivity).
  rewrite (V3 1 68%nat) by (lia || (vm_compute; reflexivity)). unfold E2, env_ga. cbn [ew]. cbv [andb Nat.leb Nat.ltb Nat.sub].
  unfold sv_g. f_equal; apply bv_eq; reflexivity. }
assert (Hret3 : ret_ok (getr regs3 1%bv)) by (rewrite G31; exact Hret).
pose proof (ret_step_g E3 (bss Lref_P) ms3 HF3 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Hret3) as Hm4.
apply (SR_msteps zsegs _ _ md _ Hh2 Hlz2 Hm4). apply SR_ret.
exists (FS (fp_of ms3) L A regs3 mem3 md). left.
split; [unfold f_at; cbn [s_fx s_regs s_mem s_md]; change (getr (ms_regs ms3) 1%bv) with (getr regs3 1%bv); rewrite G31; reflexivity|].
(* the frame of the post-call run: only the stack window and alloc_pixels change *)
assert (OUT3 : forall a, 0 <= a < 2 ^ 64 -> ~ (sp - 168 <= a < sp - 64) -> ~ (ALLOC_PIXELS_G <= a < ALLOC_PIXELS_G + 8) ->
  mem3 (Z_to_bv 64 a) = mem2 (Z_to_bv 64 a)).
{ intros a Ha Hn1 Hn2. apply Hf3; [exact Ha|]. split.
  - intros t Ht. unfold skB in Ht. cbn [ga_inv_P bss bx_e sx_ss ss_mem skeleton map] in Ht.
    destruct Ht as [<-|[<-|[<-|[]]]]; cbn [skel gstk2 gctx2P gglob2 r_base r_lo r_hi r_wlo r_whi];
      first [rewrite BS; lia | lia | cbn [base_val]; unfold ALLOC_PIXELS_G in Hn2; lia].
  - intros q []. }
set (rs3 := nth 0 (ss_mem (bss Lref_P)) gstk2). set (rg3 := nth 2 (ss_mem (bss Lref_P)) gstk2).
assert (Hrs3 : In rs3 (ss_mem (bss Lref_P))) by (apply nth_In; vm_compute; lia).
assert (Hrg3 : In rg3 (ss_mem (bss Lref_P))) by (apply nth_In; vm_compute; lia).
assert (Prs3 : r_base rs3 = Some 22%nat /\ r_wlo rs3 = 8 /\ r_whi rs3 = 112) by (vm_compute; repeat split).
assert (Prg3 : r_base rg3 = None /\ r_wlo rg3 = CA_alloc_pixels /\ r_whi rg3 = CA_max_alloc_pixels /\
  nth_error (r_chunks rg3) 0 = Some (mkChunk CA_alloc_pixels (CVal 8 (SAlu ALU_ADD (SMd M_MUL (SOff 70 0) (SOff 71 0)) (SOff 72 0)))))
  by (vm_compute; repeat split).
assert (B22 : base_val E3 (Some 22%nat) = sp - 176) by (cbn [base_val]; rewrite EA3 by lia; exact BS).
destruct (mem_ok_region zsegs E3 mem3 _ rs3 HM3 Hrs3) as (_ & _ & Ws3 & _).
destruct Prs3 as (Bs3 & Ls3 & Hs3). rewrite Bs3, B22, Ls3, Hs3 in Ws3.
destruct (mem_ok_region zsegs E3 mem3 _ rg3 HM3 Hrg3) as (_ & _ & Wg3 & Cg3).
destruct Prg3 as (Bg3 & Lg3 & Hg3 & Cg). rewrite Bg3, Lg3, Hg3 in Wg3. rewrite Bg3 in Cg3. cbn [base_val] in Wg3, Cg3.
rewrite Forall_forall in Cg3. pose proof (Cg3 _ (nth_error_In _ _ Cg)) as Cgl.
assert (FA : fld8 mem3 ALLOC_PIXELS_G ((alloc + GbFmt.pixelsf Params.pf w ht) mod 2 ^ 64)).
{ replace ALLOC_PIXELS_G with (0 + CA_alloc_pixels) by reflexivity.
  apply (chunk_fld8 E3 mem3 0 CA_alloc_pixels (SAlu ALU_ADD (SMd M_MUL (SOff 70 0) (SOff 71 0)) (SOff 72 0)) _ ltac:(apply Z.mod_pos_bound; lia)); [|exact Cgl].
  rewrite <- SUM. symmetry. apply Z_to_bv_bv_unsigned. }
(* memory outside our scratch area and outside alloc_pixels: unchanged from the entry *)
assert (OUTA : forall a, 0 <= a < 2 ^ 64 -> ~ scratch_k B stk regs a -> ~ (ALLOC_PIXELS_G <= a < ALLOC_PIXELS_G + 8) ->
  mbyte zsegs mem3 a = mbyte zsegs mem a /\ (writable_at zsegs mem a <-> writable_at zsegs mem3 a)).
{ intros a Ha Hn Hn2. unfold scratch_k in Hn. change (spZ regs) with sp in Hn.
  destruct (mb_eq mem2 mem3 a (OUT3 a Ha ltac:(lia) Hn2)) as [Q1 Q2].
  destruct (T21 a Ha ltac:(unfold scratch_k; rewrite Hsp1; lia) ltac:(unfold al_cells; lia)) as [Q3 Q4].
  destruct (mb_eq mem mem1 a (F1 a Ha ltac:(lia))) as [Q5 Q6].
  split; [congruence|]. rewrite Q6, Q4. exact Q2. }
split; [|split].
- (* ret_std *)
  split; [split|split].
  + exact Hfrm3.
  + intros r. change (reg_get (ms_fregs ms3) r = reg_get (@fp_regs fx) r). pose proof (ridx_lt32 r) as Hr.
    rewrite (Hfr3 r). change (ss_fregs (sx_ss (bx_e Lref_P))) with (ss_fregs (bss Lref_P)).
    replace (ss_fregs (bss Lref_P)) with frs by (vm_compute; reflexivity).
    rewrite frs_get, denot_off0, EA3 by lia. unfold E2, env_ga. cbn [ew].
    destruct (Nat.leb 20 (100 + ridx r) && Nat.ltb (100 + ridx r) 52) eqn:Y1; [apply andb_prop in Y1 as [_ Y1]; apply Nat.ltb_lt in Y1; lia|].
    destruct (Nat.leb 61 (100 + ridx r) && Nat.ltb (100 + ridx r) 69) eqn:Y2; [apply andb_prop in Y2 as [_ Y2]; apply Nat.ltb_lt in Y2; lia|].
    destruct (Nat.leb 70 (100 + ridx r) && Nat.ltb (100 + ridx r) 74) eqn:Y3; [apply andb_prop in Y3 as [_ Y3]; apply Nat.ltb_lt in Y3; lia|].
    replace (Nat.leb 100 (100 + ridx r) && Nat.ltb (100 + ridx r) 132) with true
      by (symmetry; apply andb_true_intro; split; [apply Nat.leb_le | apply Nat.ltb_lt]; lia).
    replace (100 + ridx r - 100)%nat with (ridx r) by lia. rewrite ridx_bv, (Hfx2 r).
    change (reg_get (ms_fregs ms1) r = reg_get (@fp_regs fx) r).
    rewrite (Hfr1 r). change (ss_fregs (sx_ss (bx_e Lal_P))) with (ss_fregs (bss Lal_P)).
    replace (ss_fregs (bss Lal_P)) with frs by (vm_compute; reflexivity).
    rewrite frs_get, denot_off0, EA by lia. unfold E0. rewrite (h_ew_fp regs fp_regs _ (ridx r) Hr), ridx_bv. reflexivity.
  + intros r Hr. unfold callee_saved in Hr. cbn [s_regs].
    assert (KG : forall (q : Z) (k : nat), (k < 32)%nat -> Z.of_nat k = q -> callee_saved q ->
       sr_get (ss_regs (bss Lal_P)) (Z_to_bv 5 (Z.of_nat k)) = SOff k 0 ->
       ew E2 (20 + k) = getr regs (Z_to_bv 5 q)).
    { intros q k Hk Hq Hc Hv. unfold E2, env_ga. cbn [ew].
      replace (Nat.leb 20 (20 + k) && Nat.ltb (20 + k) 52) with true
        by (symmetry; apply andb_true_intro; split; [apply Nat.leb_le | apply Nat.ltb_lt]; lia).
      replace (20 + k - 20)%nat with k by lia. subst q. rewrite (P2 (Z.of_nat k) Hc). exact (Gk k Hk Hv). }
    assert (Hc : r = 2 \/ r = 3 \/ r = 4 \/ r = 8 \/ r = 9 \/ r = 18 \/ r = 19 \/ r = 20 \/ r = 21 \/ r = 22 \/ r = 23 \/
                 r = 24 \/ r = 25 \/ r = 26 \/ r = 27) by lia.
    destruct Hc as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]]]]].
    * rewrite (RL3 _ (SOff 22 176)) by (vm_compute; reflexivity). cbn [sv_denot]. rewrite EA3 by lia.
      etransitivity; [|apply Z_to_bv_bv_unsigned]. f_equal. change (bv_unsigned (ew E2 22)) with (spZ regs2). rewrite Hsp2.
      change (bv_unsigned (getr regs (Z_to_bv 5 2))) with sp. lia.
    * rewrite (V3 3 23%nat) by (lia || (vm_compute; reflexivity)). apply (KG 3 3%nat); [lia | reflexivity | unfold callee_saved; lia | vm_compute; reflexivity].
    * rewrite (V3 4 24%nat) by (lia || (vm_compute; reflexivity)). apply (KG 4 4%nat); [lia | reflexivity | unfold callee_saved; lia | vm_compute; reflexivity].
    * rewrite (V3 8 67%nat) by (lia || (vm_compute; reflexivity)). unfold E2, env_ga. cbn [ew]. cbv [andb Nat.leb Nat.ltb Nat.sub]. unfold sv_g. f_equal; apply bv_eq; reflexivity.
    * rewrite (V3 9 66%nat) by (lia || (vm_compute; reflexivity)). unfold E2, env_ga. cbn [ew]. cbv [andb Nat.leb Nat.ltb Nat.sub]. unfold sv_g. f_equal; apply bv_eq; reflexivity.
    * rewrite (V3 18 65%nat) by (lia || (vm_compute; reflexivity)). unfold E2, env_ga. cbn [ew]. cbv [andb Nat.leb Nat.ltb Nat.sub]. unfold sv_g. f_equal; apply bv_eq; reflexivity.
    * rewrite (V3 19 64%nat) by (lia || (vm_compute; reflexivity)). unfold E2, env_ga. cbn [ew]. cbv [andb Nat.leb Nat.ltb Nat.sub]. unfold sv_g. f_equal; apply bv_eq; reflexivity.
    * rewrite (V3 20 63%nat) by (lia || (vm_compute; reflexivity)). unfold E2, env_ga. cbn [ew]. cbv [andb Nat.leb Nat.ltb Nat.sub]. unfold sv_g. f_equal; apply bv_eq; reflexivity.
    * rewrite (V3 21 62%nat) by (lia || (vm_compute; reflexivity)). unfold E2, env_ga. cbn [ew]. cbv [andb Nat.leb Nat.ltb Nat.sub]. unfold sv_g. f_equal; apply bv_eq; reflexivity.
    * rewrite (V3 22 61%nat) by (lia || (vm_compute; reflexivity)). unfold E2, env_ga. cbn [ew]. cbv [andb Nat.leb Nat.ltb Nat.sub]. unfold sv_g. f_equal; apply bv_eq; reflexivity.
    * rewrite (V3 23 43%nat) by (lia || (vm_compute; reflexivity)). apply (KG 23 23%nat); [lia | reflexivity | unfold callee_saved; lia | vm_compute; reflexivity].
    * rewrite (V3 24 44%nat) by (lia || (vm_compute; reflexivity)). apply (KG 24 24%nat); [lia | reflexivity | unfold callee_saved; lia | vm_compute; reflexivity].
    * rewrite (V3 25 45%nat) by (lia || (vm_compute; reflexivity)). apply (KG 25 25%nat); [lia | reflexivity | unfold callee_saved; lia | vm_compute; reflexivity].
    * rewrite (V3 26 46%nat) by (lia || (vm_compute; reflexivity)). apply (KG 26 26%nat); [lia | reflexivity | unfold callee_saved; lia | vm_compute; reflexivity].
    * rewrite (V3 27 47%nat) by (lia || (vm_compute; reflexivity)). apply (KG 27 27%nat); [lia | reflexivity | unfold callee_saved; lia | vm_compute; reflexivity].
  + apply (MR_after API AX L A mem2 mem3 md (fun a => (sp - 168 <= a < sp - 64) \/ (ALLOC_PIXELS_G <= a < ALLOC_PIXELS_G + 8)) HMR2).
    * intros a. lia.
    * intros y Hy. rewrite <- (Z_to_bv_bv_unsigned 64 y). pose proof (bv_unsigned_in_range 64 y) as Ry. change (bv_modulus 64) with (2 ^ 64) in Ry.
      apply OUT3; [exact Ry | intros Q; apply Hy; left; exact Q | intros Q; apply Hy; right; exact Q].
    * intros a [Ha|Ha] Ho; [pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR2 Ho); lia|].
      apply (Nal (a - ALLOC_PIXELS_G)); [lia|]. replace (ALLOC_PIXELS_G + (a - ALLOC_PIXELS_G)) with a by lia. exact Ho.
    * intros a [Ha|Ha] Hl; [lia|]. replace a with (0 + a) by lia. apply Wg3. unfold ALLOC_PIXELS_G in Ha. lia.
- (* the scratch area is writable *)
  intros x Hx. cbn [s_regs s_mem sc_stk S_fgb2_refuse_P] in Hx |- *. rewrite <- Hstk in Hx.
  unfold scratch_k in Hx. change (spZ regs) with sp in Hx.
  assert (NE : forall y, ALLOC_PIXELS_G <= y < ALLOC_PIXELS_G + 8 -> ~ (errno_addr B <= y < errno_addr B + 4)).
  { intros y Hy He. apply (Hfp y ltac:(unfold g_cells; lia)). unfold scratch_k. right. exact He. }
  destruct (Z_le_gt_dec (ALLOC_PIXELS_G) x) as [A1|A1]; [destruct (Z_lt_ge_dec x (ALLOC_PIXELS_G + 8)) as [A2|A2]|].
  { replace x with (0 + x) by lia. apply Wg3. unfold ALLOC_PIXELS_G in *. lia. }
  all: destruct (Z_le_gt_dec (sp - 168) x) as [L1|L1]; [destruct (Z_lt_ge_dec x (sp - 64)) as [L2|L2]|].
  all: try (replace x with (sp - 176 + (x - (sp - 176))) by lia; apply Ws3; lia).
  all: assert (Hx2 : 0 <= x < 2 ^ 64) by lia.
  all: assert (E32 : mem3 (Z_to_bv 64 x) = mem2 (Z_to_bv 64 x)) by (apply OUT3; [exact Hx2 | lia | lia]).
  all: apply (proj2 (mb_eq mem2 mem3 x E32)).
  all: assert (Hd : scratch_k B ALstk regs1 x \/ ~ scratch_k B ALstk regs1 x) by (unfold scratch_k; lia).
  all: destruct Hd as [Hd|Hd]; [exact (Hscr2 x Hd)|].
  all: unfold scratch_k in Hd; rewrite Hsp1 in Hd.
  all: assert (Hfr : sp - 176 <= x < sp) by lia.
  all: destruct (Z_le_gt_dec (sp - 168) x) as [M1|M1]; [destruct (Z_lt_ge_dec x (sp - 144)) as [M2|M2]|].
  all: first
    [ (assert (Hc : al_cells (sp - 164) (sp - 168) (sp - 160) x) by (unfold al_cells; lia);
       apply (proj2 (Omem x Hx2 ltac:(unfold scratch_k; rewrite Hsp1; lia)));
       unfold al_cells in Hc; destruct Hc as [Hc|[Hc|Hc]];
       [ replace x with (sp - 164 + (x - (sp - 164))) by lia; apply Ww; lia
       | replace x with (sp - 168 + (x - (sp - 168))) by lia; apply Wh; lia
       | replace x with (sp - 160 + (x - (sp - 160))) by lia; apply Wa; lia ])
    | (apply (proj2 (T21 x Hx2 ltac:(unfold scratch_k; rewrite Hsp1; lia) ltac:(unfold al_cells; lia))); apply W2stk; lia) ].
- set (eA := errno_addr B).
  set (h'' := HS L A (mmerge (sp - stk) sp mem (mmerge eA (eA + 4) mem mem3)) md).
  assert (NE : forall y, ALLOC_PIXELS_G <= y < ALLOC_PIXELS_G + 8 -> ~ (eA <= y < eA + 4)).
  { intros y Hy He. apply (Hfp y ltac:(unfold g_cells; lia)). unfold scratch_k. right. exact He. }
  exists h''. split.
  + split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. cbn [h_mem h'' s_mem s_regs].
    intros a Ha Hn. unfold scratch_k in Hn. cbn [s_regs sc_stk S_fgb2_refuse_P] in Hn. rewrite <- Hstk in Hn.
    change (spZ regs) with sp in Hn.
    assert (Q : mmerge (sp - stk) sp mem (mmerge eA (eA + 4) mem mem3) (Z_to_bv 64 a) = mem3 (Z_to_bv 64 a)).
    { rewrite mmerge_out by (rewrite U64g by exact Ha; lia). apply mmerge_out. rewrite U64g by exact Ha. unfold eA. lia. }
    destruct (mb_eq mem3 _ a Q) as [Q1 Q2]. split; [exact Q1 | tauto].
  + cbn [sc_ret S_fgb2_refuse_P]. split; [|split].
    * cbn [s_regs]. change (ms_regs ms3) with regs3.
      rewrite (RL3 10%bv (SLit 18446744073709551604)) by (vm_compute; reflexivity). vm_compute. reflexivity.
    * intros k Hk. cbn [h_mem h''].
      assert (Hr : 0 <= ALLOC_PIXELS_G + Z.of_nat k < 2 ^ 64) by (unfold ALLOC_PIXELS_G; lia).
      assert (Q : mmerge (sp - stk) sp mem (mmerge eA (eA + 4) mem mem3) (Z_to_bv 64 (ALLOC_PIXELS_G + Z.of_nat k)) =
                  mem3 (Z_to_bv 64 (ALLOC_PIXELS_G + Z.of_nat k))).
      { rewrite mmerge_out by (rewrite U64g by exact Hr; unfold ALLOC_PIXELS_G; lia). apply mmerge_out.
        rewrite U64g by exact Hr. apply NE. lia. }
      rewrite (proj1 (mb_eq mem3 _ _ Q)). exact (FA k Hk).
    * split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. cbn [h_mem h''].
      intros a Ha Hn. destruct (zdec (sp - stk) a sp) as [W|W].
      { apply mb_eq. apply mmerge_in. rewrite U64g by exact Ha. exact W. }
      destruct (zdec eA a (eA + 4)) as [Er|Er].
      { apply mb_eq. rewrite mmerge_out by (rewrite U64g by exact Ha; exact W). apply mmerge_in. rewrite U64g by exact Ha. exact Er. }
      assert (Q : mmerge (sp - stk) sp mem (mmerge eA (eA + 4) mem mem3) (Z_to_bv 64 a) = mem3 (Z_to_bv 64 a)).
      { rewrite mmerge_out by (rewrite U64g by exact Ha; exact W). apply mmerge_out. rewrite U64g by exact Ha. exact Er. }
      destruct (mb_eq mem3 _ _ Q) as [Q1 Q2].
      destruct (OUTA a Ha ltac:(unfold scratch_k; change (spZ regs) with sp; unfold eA in Er; lia) Hn) as [Q3 Q4].
      cbn [hs h_mem s_mem]. split; [congruence|]. rewrite Q4. exact Q2.
Qed.
End c.
End NativeWorldImage.

(* SPDX-License-Identifier: MIT *)
(** OBLIGATION4 with its resource clause restated ([GBok_e5], [S_ff_get_buffer_fuzz5], [FF_GET_BUFFER_OBLIGATION5]).

    [FfgbSpec.GBok_e4] asks "forall b, res_ok (h_A h) b -> res_ok (h_A h') (fold_left rb_malloc (ffgb_sizes w ht) b)" for
    EVERY bound b.  That is not derivable from the allocation steps: a malloc step re-establishes [res_ok] only for a
    bound with room for the request ([malloc_leaf04_res] needs [room b n]).  [GBok_e5] adds that premise,
    [FgbRes.rooms b (ffgb_sizes w ht)] (each of the ten requests has room in the bound reached so far), which
    [FgbRes.mchain_res] proves from any allocation chain.  Nothing else changes.  No consumer uses the clause:
    [Link/SiteAlloc.as_ok]'s resource clause is derived from the chain through [RoomChain.RK_mchain], which needs only
    the chain and its sizes (both unchanged here).  The old statement is kept in [FfgbSpec] and is superseded.

    The contract form is [S_ff_get_buffer_nr] = [GbFuzzNl.S_ff_get_buffer_gnl] at the harness's footprint, exempt set
    and failure post: [FfgbSpec.S_ff_get_buffer_nl] plus "0 <= w, ht < 2^32" for the width / height arguments (the
    success outcome is unprovable without it: [h4] pins them only modulo 2^32).  [gnl_of_nl]: a contract in the old
    form implies the new one (a stronger precondition, the same post). *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP09 YM05 YO0i YO0f.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang ImgRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import Conseq.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM06 YM02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzzNl.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbHarness.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz3.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec FgbRes.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.
Open Scope Z_scope.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.
Variable sar_ok : Z -> Z -> Z -> Prop.
Variable Achain : astate -> list (sptr * Z) -> astate -> Prop.
Definition GBok_e5 (h : hstate) (cf : Z * Z) (h' : hstate) (x : gbx) : Prop :=
  GBok_e2 sar_ok h cf h' x /\ RO h' /\
  exists w ht, h4 h (fst cf + 112) w /\ h4 h (fst cf + 116) ht /\
  exists l, Achain (h_A h) l (h_A h') /\ map snd l = ffgb_sizes w ht /\
    forall b, res_ok (h_A h) b -> rooms b (ffgb_sizes w ht) -> res_ok (h_A h') (fold_left rb_malloc (ffgb_sizes w ht) b).
Variables (GBstk : Z) (GBpre : hstate -> Z * Z -> Prop).
Definition S_ff_get_buffer_fuzz5 : scontract (Z * Z * Z * Z) :=
  S_ff_get_buffer_gnl GBstk (fun h cf => GBpre h cf /\ RO h /\ dims_small h (fst cf)) GBfp_e2 GBX_e GBfail_fuzz3 GBok_e5.
Definition FF_GET_BUFFER_OBLIGATION5 (API : AllocAPI B) : Prop :=
  s_holds API S_ff_get_buffer_fuzz5 FF_GET_BUFFER_PC.
End c.
Section n. Context {rc : RunCeil}.
(* ff_get_buffer's contract form used from here on *)
Definition S_ff_get_buffer_nr (GBstk : Z) (GBpre' : hstate -> Z * Z -> Prop) (GBok' : hstate -> Z * Z -> hstate -> gbx -> Prop) :
  scontract (Z * Z * Z * Z) := S_ff_get_buffer_gnl GBstk GBpre' GBfp_e2 GBX_e GBfail_fuzz3 GBok'.
Variable API : AllocAPI B.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.
Lemma gnl_of_nl : forall GBstk GBpre' GBok' pc, 0 <= GBstk ->
  s_holds API (S_ff_get_buffer_nl GBstk GBpre' GBok') pc -> s_holds API (S_ff_get_buffer_nr GBstk GBpre' GBok') pc.
Proof.
intros GBstk GBpre' GBok' pc Hs H. pose proof YM05.alloc_ceiling_val as ACV.
apply (s_holds_conseq API ERRNO_LOW _ _ pc H).
- intros [[[c f] w] ht]. reflexivity.
- cbn [sc_stk S_ff_get_buffer_nl S_ff_get_buffer_nr S_ff_get_buffer_gnl]. lia.
- intros h [[[c f] w] ht] x Hx. exact Hx.
- intros h [[[c f] w] ht] Hq. cbn [sc_pre S_ff_get_buffer_nl S_ff_get_buffer_nr S_ff_get_buffer_gnl] in Hq |- *.
  destruct Hq as (Hp & H1 & H2 & _). exact (conj Hp (conj H1 H2)).
- intros h [[[c f] w] ht] h' r _ Hr. exact Hr.
- intros h a h' x _ [].
- intros h [[[c f] w] ht] h' r x _ Hr HMRh (m & HMRh') Hx Hn Hw. cbn [sc_ret S_ff_get_buffer_nl] in Hr. destruct Hr as (Hfr & _).
  destruct Hfr as (_ & _ & _ & _ & C5 & _).
  assert (No : ~ owned B (h_L h) (h_A h) x)
    by (intros Ho; pose proof (mr_owned_low B (aa_MR API) (aa_laws API) _ _ _ _ x HMRh Ho); lia).
  assert (No' : ~ owned B (h_L h') (h_A h') x)
    by (intros Ho; pose proof (mr_owned_low B (aa_MR API) (aa_laws API) _ _ _ _ x HMRh' Ho); lia).
  exact (proj1 (proj2 (C5 x (or_introl Hx) No No' (fun q => q) Hn)) Hw).
Qed.
End n.
End NativeWorldImage.
Print Assumptions gnl_of_nl.

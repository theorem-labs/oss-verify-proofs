(* SPDX-License-Identifier: MIT *)
(** FfgbSpec6: ff_get_buffer's success post [GBok_e6] = [FfgbSpec5.GBok_e5] plus "no plane byte lies in the loaded
    image" and the allocation chain stated with in-range dimensions of at most 2^24 pixels (2026-11-19, agent adapter).

    Why: the decode rule's success outcome (Link/Dec4, [SiteAlloc.as_ok] for [ZERO12VRules2.N_tok]) keeps every chunk of
    the call state's pattern outside the forgotten cells, image regions included, and its memory clause is
    [CallKit.hframe_nl (fun _ => False) (fun _ => False)] over the image bytes.  The decoder writes the planes after
    ff_get_buffer returns, so a plane byte inside the image would break both.  [GBok_e5] (through [gb_ok] and
    [fresh_low]) bounds the planes only by "below the ceiling, not errno, in no block live at the call", which does not
    exclude writable image bytes (.data / .bss).  The success proof (GetBuffer/FgbSok6) knows that each plane lies in
    one of the three new data blocks, and [AllocExtra.ax_blocks_img] keeps user blocks out of the image, so the extra
    clause costs nothing there.
    The chain: the success adapter's resource clause ([RoomChain.RK_mchain]) needs every request of the allocation
    chain ([ffgb_sizes w ht]) below the rule's request bound 2^28, i.e. w * ht <= 2^24 for the chain's w, ht.
    [GBok_e5] states the chain at SOME w, ht with [h4] at avctx +112 / +116, which pins them only modulo 2^32, and the
    success class's pixel bound ([FgbSok3.fgb2_cls]) is not visible through the joined contract's disjunctive class
    precondition.  [pix_chain] restates the chain at w, ht < 2^32 with w * ht <= 2^24 (the success proof's own).

    [nr_post]: an [S_ff_get_buffer_nr] contract with a stronger success post implies the one with the weaker post. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP09 YM05 YO0i YO0f YM06 YM02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YO0o YL07 YL01.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang Conseq.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzzNl.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec FfgbSpec5.
Open Scope Z_scope.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.
Variable sar_ok : Z -> Z -> Z -> Prop.
Variable Achain : astate -> list (sptr * Z) -> astate -> Prop.
(* the plane bytes are not image bytes *)
Definition planes_off_img (x : gbx) : Prop := forall y, planes x y -> ~ in_img B y.
(* the allocation chain at the context's dimensions, which are below 2^32 and give at most 2^24 pixels *)
Definition pix_chain (h : hstate) (cf : Z * Z) (h' : hstate) : Prop :=
  exists w ht l, h4 h (fst cf + 112) w /\ h4 h (fst cf + 116) ht /\ 0 <= w < 2 ^ 32 /\ 0 <= ht < 2 ^ 32 /\
    w * ht <= 2 ^ 24 /\ Achain (h_A h) l (h_A h') /\ map snd l = ffgb_sizes w ht.
(* the three linesizes are positive (the decode rule's new atoms for them carry the range [1, 2^31]) *)
Definition lines_pos (x : gbx) : Prop := 1 <= gl0 x /\ 1 <= gl1 x /\ 1 <= gl2 x.
Definition GBok_e6 (h : hstate) (cf : Z * Z) (h' : hstate) (x : gbx) : Prop :=
  GBok_e5 sar_ok Achain h cf h' x /\ planes_off_img x /\ pix_chain h cf h' /\ lines_pos x.
Lemma GBok_e6_e5 : forall h cf h' x, GBok_e6 h cf h' x -> GBok_e5 sar_ok Achain h cf h' x.
Proof. intros h cf h' x [H _]. exact H. Qed.
End c.

Section n. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.
Lemma nr_post : forall stk P (G1 G2 : hstate -> Z * Z -> hstate -> gbx -> Prop) pc, 0 <= stk ->
  (forall h cf h' x, G1 h cf h' x -> G2 h cf h' x) ->
  s_holds API (S_ff_get_buffer_nr stk P G1) pc -> s_holds API (S_ff_get_buffer_nr stk P G2) pc.
Proof.
intros stk P G1 G2 pc Hs HG H. pose proof YM05.alloc_ceiling_val as ACV.
apply (s_holds_conseq API ERRNO_LOW _ _ pc H).
- intros [[[c f] w] ht]. reflexivity.
- cbn [sc_stk S_ff_get_buffer_nr S_ff_get_buffer_gnl]. lia.
- intros h [[[c f] w] ht] x Hx. exact Hx.
- intros h a Hp. exact Hp.
- intros h [[[c f] w] ht] h' r _ Hr. cbn [sc_ret S_ff_get_buffer_nr S_ff_get_buffer_gnl] in Hr |- *.
  destruct Hr as (Hfr & Hk & [Hfail | (Hr0 & x & Hgb & Hfresh & Hg)]).
  + exact (conj Hfr (conj Hk (or_introl Hfail))).
  + exact (conj Hfr (conj Hk (or_intror (conj Hr0 (ex_intro _ x (conj Hgb (conj Hfresh (HG _ _ _ _ Hg)))))))).
- intros h a h' x _ [].
- intros h [[[c f] w] ht] h' r x _ Hr HMRh (m & HMRh') Hx Hn Hw.
  cbn [sc_ret S_ff_get_buffer_nr S_ff_get_buffer_gnl] in Hr. destruct Hr as (Hfr & _).
  destruct Hfr as (_ & _ & _ & _ & C5 & _).
  assert (No : ~ owned B (h_L h) (h_A h) x)
    by (intros Ho; pose proof (mr_owned_low B (aa_MR API) (aa_laws API) _ _ _ _ x HMRh Ho); lia).
  assert (No' : ~ owned B (h_L h') (h_A h') x)
    by (intros Ho; pose proof (mr_owned_low B (aa_MR API) (aa_laws API) _ _ _ _ x HMRh' Ho); lia).
  exact (proj1 (proj2 (C5 x (or_introl Hx) No No' (fun q => q) Hn)) Hw).
Qed.
End n.
End NativeWorldImage.
Print Assumptions nr_post.

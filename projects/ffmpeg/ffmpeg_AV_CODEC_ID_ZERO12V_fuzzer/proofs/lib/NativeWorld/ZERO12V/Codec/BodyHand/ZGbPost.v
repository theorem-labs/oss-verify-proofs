(* SCRATCH, runtime receipt pending. Revision-3 buffer success consequence, including odd-width chroma rows. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZSpec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbOkLem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Params Fg2SpecP FfgbP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require GbFmt OkHelpP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FfgbStrP.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM05.
Import ListNotations.
Open Scope Z_scope.

Lemma rows_z : forall w, 1 <= w < 2 ^ 21 ->
 rowY_z w <= GbFmt.ls0f pf w /\ rowC_z w <= GbFmt.ls12f pf w.
Proof.
apply rows_of_bytes_P. intros w Hw.
cbv [rowY_z rowC_z GbFmt.pf_bpp0 GbFmt.pf_cbpp GbFmt.pf_cshift pf GbFmt.ceil_rshift].
change (2 ^ 1) with 2. Z.div_mod_to_equations. lia.
Qed.
Lemma vshift0_z : GbFmt.pf_vshift pf = 0.
Proof. reflexivity. Qed.
Lemma ceil0_z : forall h, GbFmt.ceil_rshift 0 h = h.
Proof. intros h. unfold GbFmt.ceil_rshift. change (2 ^ 0) with 1. rewrite Z.div_1_r. lia. Qed.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Section s. Context {rc : RunCeil}.
Lemma e7_z : forall h cf h' x,
 GBok_e7P OkHelpP.SARC OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.mchain h cf h' x ->
 GBok_z h cf h' x.
Proof.
intros h [c f] h' x HG. split; [exact HG|].
intros w ht Hw Hht Rw Rht Hht1. cbn [fst] in Hw, Hht.
destruct (GBok_e7_rows_at rowY_z rowC_z OkHelpP.SARC OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.mchain
 h c f h' x w rows_z Hw Rw HG) as (W & L0 & L1 & L2).
split; [exact L0|]. split; [exact L1|]. split; [exact L2|].
destruct HG as [_ G]. unfold gb_geoP in G. cbn beta iota in G.
destruct G as (w1 & ht1 & Hw1 & Hht1' & W1 & H1 & WH & E0 & E1 & E2 & _).
assert (EW : w = w1) by (apply (h4_inj _ _ _ _ Hw Hw1); lia).
assert (EH : ht = ht1) by (apply (h4_inj _ _ _ _ Hht Hht1'); lia).
subst w1 ht1.
pose proof (geo_rows_P w ht W H1) as ((_ & P0) & Q0 & (_ & P1) & Q1 & S0 & S1).
rewrite vshift0_z, ceil0_z in S1.
pose proof (sizes_reqP w ht W H1 WH) as Sz.
change (Forall (fun n => 0 <= n <= 2 ^ 28)
 [sz0_P w ht; 48; 24; sz12_P w ht; 48; 24; sz12_P w ht; 48; 24; 72]) in Sz.
inversion Sz as [|? ? Z0 Zr]; subst. do 3 (inversion Zr as [|? ? ? Zr']; subst; clear Zr; rename Zr' into Zr).
assert (B0 : 0 <= sz0_P w ht <= 2 ^ 28) by exact Z0.
assert (B1 : 0 <= sz12_P w ht <= 2 ^ 28).
{ inversion Sz as [|? ? ? T1]; subst. inversion T1 as [|? ? ? T2]; subst.
  inversion T2 as [|? ? ? T3]; subst. inversion T3; assumption. }
assert (L0p : 0 < GbFmt.ls0f pf w) by (unfold rowY_z in L0; rewrite E0 in L0; lia).
assert (L1p : 0 < GbFmt.ls12f pf w).
{ assert (0 < rowC_z w) by (unfold rowC_z; clear - W; Z.div_mod_to_equations; lia).
  rewrite E1 in L1. lia. }
rewrite E0, E1, E2.
repeat split; nia.
Qed.
End s.
End NativeWorldImage.

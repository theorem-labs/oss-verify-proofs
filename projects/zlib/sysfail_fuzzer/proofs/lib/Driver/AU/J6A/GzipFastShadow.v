(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate GzipFastShadow to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6U/If6_1.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipFastWrites GzipOutputMemory.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateFast.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InflMem InffastModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipFastCtx. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipFastPost. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipFastImage. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflRod6a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Lemma nshz_of : forall a n, 0 <= a -> 0 < n -> Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz a n) = (a + n - 1) / 8 - a / 8 + 1.
Proof.
  intros a n Ha Hn. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  pose proof (Z.div_le_mono a (a + n - 1) 8 ltac:(lia) ltac:(lia)). rewrite Z2Nat.id by lia. reflexivity.
Qed.

 
Lemma shadow_rng_out : forall a n b m y, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng a n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng b m -> 0 < n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a <= y < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz a n) -> ~ (b <= y < b + m).
Proof.
  intros a n b m y Ha Hb Hn Hy Hin.
  assert (Ha0 : 0 <= a) by (unfold amem_rng, SHB, HIGHMEM_LO in Ha; lia).
  rewrite nshz_of in Hy by lia. unfold shadow_of in Hy. rewrite Z.shiftr_div_pow2 in Hy by lia. change (2 ^ 3) with 8 in Hy.
  unfold amem_rng, SHB, HIGHMEM_LO in *. change (2 ^ 47) with 140737488355328 in *.
  destruct Ha as [Ha|Ha]; destruct Hb as [Hb|Hb]; Z.div_mod_to_equations; lia.
Qed.

Lemma shadow_disj_FF1 : forall a n sp P0 ON, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng a n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng sp 272 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng P0 ON -> 0 < n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipFastCtx.FF1 sp P0 ON) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz a n)).
Proof.
  intros a n sp P0 ON Ha Hs Hp Hn y Hy. unfold FF1. cbn [in_franges].
  pose proof (shadow_rng_out a n sp 272 y Ha Hs Hn Hy). pose proof (shadow_rng_out a n P0 ON y Ha Hp Hn Hy). tauto.
Qed.

Section Memi.
Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {segs : list Segment} {mem : word -> option byte} {sp ON ZP S P0 : Z}.
Hypothesis Hrf : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng sp 272.
Hypothesis Hrp : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng P0 ON.

Lemma memi_shz0 : forall SV m ob a n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipFastCtx.MEMINV segs mem sp ON ZP S P0 SV m ob ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng a n -> 0 < n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 segs mem a n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 segs m a n.
Proof.
  intros SV m ob a n (HF & _) Ha Hn H. destruct HF as (HA & _).
  exact (shz0_agree segs _ mem m a n HA (shadow_disj_FF1 a n sp P0 ON Ha Hrf Hrp Hn) H).
Qed.

Lemma memi_shz : forall SV m ob a n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipFastCtx.MEMINV segs mem sp ON ZP S P0 SV m ob ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng a n -> 0 < n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz segs mem a n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz segs m a n.
Proof.
  intros SV m ob a n (HF & _) Ha Hn H. destruct HF as (HA & _).
  assert (0 <= a) by (unfold amem_rng, SHB, HIGHMEM_LO in Ha; lia).
  exact (shz_agree segs _ mem m a n ltac:(lia) Hn HA (shadow_disj_FF1 a n sp P0 ON Ha Hrf Hrp Hn) H).
Qed.
End Memi.

 
Lemma ctab_sh0_rd : forall segs m LFX DFX S cp i k x,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 segs m S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 segs m LFX 2048 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 segs m DFX 128 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng LFX 2048 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng DFX 128 ->
  match cp with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.CDyn ofs => 0 <= ofs <= 1444 | _ => True end ->
  0 <= i < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipFastCtx.ctab_len cp -> 0 <= k < 4 -> x = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.codeptr_addr LFX DFX S cp + 4 * i + k ->
  exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn segs m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0.
Proof.
  intros segs m LFX DFX S cp i k x HS HL HD RS RL RD Hcp Hi Hk ->.
  unfold amem_rng, SHB, HIGHMEM_LO in RS, RL, RD. change (2 ^ 47) with 140737488355328 in *.
  destruct cp as [ofs| |]; cbn [codeptr_addr ctab_len] in *.
  - apply (sh0_rd segs m S 7176); [exact HS | lia | lia | lia | lia].
  - apply (sh0_rd segs m LFX 2048); [exact HL | lia | lia | lia | lia].
  - apply (sh0_rd segs m DFX 128); [exact HD | lia | lia | lia | lia].
Qed.



Lemma ctab_sh_sep : forall LFX DFX S cp i k x b n b' c',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng LFX 2048 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng DFX 128 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng b n ->
  match cp with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.CDyn ofs => 0 <= ofs <= 1444 | _ => True end ->
  0 <= i < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipFastCtx.ctab_len cp -> 0 <= k < 4 -> x = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.codeptr_addr LFX DFX S cp + 4 * i + k -> b <= b' -> c' <= b + n ->
  x / 2 ^ 3 + 2147450881 <= b' \/ c' <= x / 2 ^ 3 + 2147450880.
Proof.
  intros LFX DFX S cp i k x b n b' c' RS RL RD RB Hcp Hi Hk -> H1 H2.
  destruct cp as [ofs| |]; cbn [codeptr_addr ctab_len] in *.
  - apply (sh_apart_sub S 7176 b n); [exact RS | exact RB | lia | lia | lia].
  - apply (sh_apart_sub LFX 2048 b n); [exact RL | exact RB | lia | lia | lia].
  - apply (sh_apart_sub DFX 128 b n); [exact RD | exact RB | lia | lia | lia].
Qed.

Section Tables.
Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state} {c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.icall} {r : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iregs}
        {ZP S I0 P0 WB : Z}.
Variable C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipFastCtx.iff_pre OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipFastImage.LFIX6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipFastImage.DFIX6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipFastImage.ROD6a_LO OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipFastImage.ROD6a_HI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipFastImage.IMG6a_TOP mem sp ra s c r ZP S I0 P0 WB.
Local Notation LC := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipFastImage.LFIX6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipFastImage.DFIX6a S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lencode s)).
Local Notation DC := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipFastImage.LFIX6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipFastImage.DFIX6a S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distcode s)).
Local Notation LCN := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipFastCtx.ctab_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lencode s)).
Local Notation DCN := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipFastCtx.ctab_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distcode s)).
Local Notation LF1 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipFastCtx.FF1 sp P0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_outbuf c))).
Local Notation FI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipFastCtx.FINV mem sp P0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_outbuf c)) ZP S).

Lemma rod6a_of_FINV1 : forall m, FI LF1 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflRod6a.rod6a_clear m.
Proof. intros m HM x Hx. exact (FINV1_rod C m HM x Hx). Qed.

Lemma lencode_cellsA : forall m, FI LF1 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m LC 4 4 LCN (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_at s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lencode s)).
Proof.
  intros m HM. pose proof (ifp_r_lencode C) as Hr.
  destruct (is_lencode s) as [ofs| |] eqn:E.
  - apply (FINV1_ctab_dyn C m ofs HM). exact Hr.
  - cbn [codeptr_addr ctab_len code_at]. exact (lenfix6a_cells m (rod6a_of_FINV1 m HM)).
  - cbn [codeptr_addr ctab_len code_at]. exact (distfix6a_cells m (rod6a_of_FINV1 m HM)).
Qed.

Lemma distcode_cellsA : forall m, FI LF1 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m DC 4 4 DCN (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_at s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distcode s)).
Proof.
  intros m HM. pose proof (ifp_r_distcode C) as Hr.
  destruct (is_distcode s) as [ofs| |] eqn:E.
  - apply (FINV1_ctab_dyn C m ofs HM). exact Hr.
  - cbn [codeptr_addr ctab_len code_at]. exact (lenfix6a_cells m (rod6a_of_FINV1 m HM)).
  - cbn [codeptr_addr ctab_len code_at]. exact (distfix6a_cells m (rod6a_of_FINV1 m HM)).
Qed.
End Tables.



Record ffshA (segs : list Segment) (mem : word -> option byte) (sp ZP S I0 P0 WB IN ON WN LFX DFX : Z) : Prop := FFSH {
  fs_Z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 segs mem ZP 112; fs_S : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 segs mem S 7176;
  fs_I : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz segs mem I0 IN; fs_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz segs mem P0 ON; fs_W : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz segs mem WB WN;
  fs_L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 segs mem LFX 2048; fs_D : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 segs mem DFX 128;
  fr_f : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng sp 272; fr_Z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng ZP 112; fr_S : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 7176;
  fr_I : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng I0 IN; fr_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng P0 ON; fr_W : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng WB WN;
  fr_L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng LFX 2048; fr_D : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng DFX 128 }.

Lemma memi_shf : forall segs mem sp ZP S I0 P0 WB IN ON WN LFX DFX SV m ob,
  ffshA segs mem sp ZP S I0 P0 WB IN ON WN LFX DFX ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipFastCtx.MEMINV segs mem sp ON ZP S P0 SV m ob ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 segs m ZP 112 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 segs m S 7176 /\ (0 < IN -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz segs m I0 IN) /\ (0 < ON -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz segs m P0 ON)
  /\ (0 < WN -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz segs m WB WN) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 segs m LFX 2048 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 segs m DFX 128.
Proof.
  intros segs mem sp ZP S I0 P0 WB IN ON WN LFX DFX SV m ob A HM.
  destruct A as [Z1 Z2 Z3 Z4 Z5 Z6 Z7 R1 R2 R3 R4 R5 R6 R7 R8].
  split; [exact (memi_shz0 R1 R5 SV m ob ZP 112 HM R2 ltac:(lia) Z1)|].
  split; [exact (memi_shz0 R1 R5 SV m ob S 7176 HM R3 ltac:(lia) Z2)|].
  split; [intros Hn; exact (memi_shz R1 R5 SV m ob I0 IN HM R4 Hn Z3)|].
  split; [intros Hn; exact (memi_shz R1 R5 SV m ob P0 ON HM R5 Hn Z4)|].
  split; [intros Hn; exact (memi_shz R1 R5 SV m ob WB WN HM R6 Hn Z5)|].
  split; [exact (memi_shz0 R1 R5 SV m ob LFX 2048 HM R7 ltac:(lia) Z6)|].
  exact (memi_shz0 R1 R5 SV m ob DFX 128 HM R8 ltac:(lia) Z7).
Qed.

From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZScalar.
(* SCRATCH, runtime receipt pending; PLAYBOOK rule 9. V210X VSite helper port over the ZERO12V world; byte/view/frame transport, failure-code and generic gb_okP transport helpers. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Classical_Prop.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ExtLin ExtMem ExtBDef ExtBSnd ExtBLoop ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase ZdenBase FnBaseH LibEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase CallSite.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AvLogEnt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Log Require Import AvLog.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.ZERO12VCodecFacts OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnWire OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.PreP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.OkHelpP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonWG OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonV.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonWX OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.OkAdP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.GbFmt OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.Params.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require CallKit.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN3h OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import GbSpec3.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbHarness GbFuzz2 GbFuzz3.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FfgbGenP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FfgbJoinP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.FfgbEP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.FfgbP.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbCsNeg OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbUnrefN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZBr ZEng ZFrame ZInv ZTbl ZImpl1 ZSpec.
Import ListNotations.
Open Scope Z_scope.

Lemma U64 : forall a, 0 <= a < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 a) = a.
Proof. intros a Ha. rewrite unsigned_lit, zcanon_small by exact Ha. reflexivity. Qed.
Lemma cond_eq_ok : forall E a b, acond_ok E (mkAC BC_EQ a b) -> sv_denot E a = sv_denot E b.
Proof. intros E a b H. unfold acond_ok in H. cbn [ac_c ac_a ac_b branch_taken] in H. unfold bv_eqb in H. apply Z.eqb_eq in H. apply bv_eq. exact H. Qed.
Lemma disj_pts : forall a n b m, 0 < n -> 0 < m -> (forall x, a <= x < a + n -> ~ (b <= x < b + m)) -> disj a n b m.
Proof.
intros a n b m Hn Hm H. unfold disj.
destruct (Z_le_gt_dec (a + n) b) as [|G1]; [left; scalar_lia|]. destruct (Z_le_gt_dec (b + m) a) as [|G2]; [right; scalar_lia|].
exfalso. apply (H (Z.max a b)); scalar_lia.
Qed.
Lemma pw_of : forall segs (m : word -> option byte) a, m (Z_to_bv 64 a) <> None -> writable_at segs m a.
Proof.
intros segs m a H. destruct (m (Z_to_bv 64 a)) as [b|] eqn:E; [|contradiction].
unfold writable_at, wview. rewrite E. discriminate.
Qed.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Lemma mbyte_of_eq : forall (m m' : word -> option byte) a, m' (Z_to_bv 64 a) = m (Z_to_bv 64 a) ->
  mbyte zsegs m' a = mbyte zsegs m a /\ (writable_at zsegs m a <-> writable_at zsegs m' a).
Proof. intros m m' a H. split; [unfold mbyte; rewrite H; reflexivity|]. unfold writable_at, wview. rewrite H. tauto. Qed.
Lemma sk_dec : forall stk regs a, scratch_k B stk regs a \/ ~ scratch_k B stk regs a.
Proof. intros. unfold scratch_k. scalar_lia. Qed.
Lemma raw_eq : forall (m m' : word -> option byte) a, 0 <= a < 2 ^ 64 -> (forall x : word, bv_unsigned x = a -> m' x = m x) ->
  mbyte zsegs m' a = mbyte zsegs m a /\ (writable_at zsegs m a <-> writable_at zsegs m' a).
Proof. intros m m' a Ha H. apply mbyte_of_eq. apply H. apply U64. exact Ha. Qed.
Lemma present_msteps : forall ms ms' a, ms_mem ms (Z_to_bv 64 a) <> None -> msteps zsegs ms ms' -> ms_mem ms' (Z_to_bv 64 a) <> None.
Proof. intros ms ms' a H M. exact (YI04.msteps_mem_grows zsegs ms ms' M _ H). Qed.

Section c0. Context {rc : RunCeil}.
Lemma GBfail_fuzz3_move : forall h h1 h' h'' cf r lo hi,
  h_L h1 = h_L h -> h_A h1 = h_A h -> h_md h1 = h_md h ->
  (forall x : word, ~ (lo <= bv_unsigned x < hi) -> h_mem h1 x = h_mem h x) ->
  h_L h'' = h_L h' -> h_A h'' = h_A h' -> h_md h'' = h_md h' ->
  (forall x : word, lo <= bv_unsigned x < hi -> h_mem h'' x = h_mem h x) ->
  (forall x : word, ~ (lo <= bv_unsigned x < hi) -> h_mem h'' x = h_mem h' x) ->
  alloc_ceiling <= lo -> lo <= hi -> hi <= 2 ^ 64 ->
  GBfail_fuzz3 h1 cf h' r -> GBfail_fuzz3 h cf h'' r.
Proof.
intros h h1 h' h'' cf r lo hi L1 A1 M1 F L2 A2 M2 Fin Fout Hlo Hlh Hhi (H2 & ((HsL & HsA & Hsmd & HsM) & Hwm)).
pose proof YM05.alloc_ceiling_val as ACV.
assert (Rin : forall a, 0 <= a < 2 ^ 64 -> lo <= a < hi ->
  mbyte zsegs (h_mem h'') a = mbyte zsegs (h_mem h) a /\ (writable_at zsegs (h_mem h) a <-> writable_at zsegs (h_mem h'') a)).
{ intros a Ha Hw. apply (raw_eq (h_mem h) (h_mem h'') a Ha). intros x <-. apply Fin. exact Hw. }
assert (Rout1 : forall a, 0 <= a < 2 ^ 64 -> ~ (lo <= a < hi) ->
  mbyte zsegs (h_mem h'') a = mbyte zsegs (h_mem h') a /\ (writable_at zsegs (h_mem h') a <-> writable_at zsegs (h_mem h'') a)).
{ intros a Ha Hw. apply (raw_eq (h_mem h') (h_mem h'') a Ha). intros x <-. apply Fout. exact Hw. }
assert (Rout2 : forall a, 0 <= a < 2 ^ 64 -> ~ (lo <= a < hi) ->
  mbyte zsegs (h_mem h1) a = mbyte zsegs (h_mem h) a /\ (writable_at zsegs (h_mem h) a <-> writable_at zsegs (h_mem h1) a)).
{ intros a Ha Hw. apply (raw_eq (h_mem h) (h_mem h1) a Ha). intros x <-. apply F. exact Hw. }
split.
- apply (GBfail_fuzz2_local h1 h h' h'' cf r); [| |exact H2].
  + split; [exact L1|]. split; [exact A1|]. split; [exact M1|]. intros a Ha. exact (proj1 (Rout2 a ltac:(scalar_lia) ltac:(scalar_lia))).
  + split; [symmetry; exact L2|]. split; [symmetry; exact A2|]. split; [symmetry; exact M2|].
    intros a Ha. symmetry. exact (proj1 (Rout1 a ltac:(scalar_lia) ltac:(scalar_lia))).
- split.
  + split; [congruence|]. split; [congruence|]. split; [congruence|].
    intros a Ha Hn. destruct (Z_le_gt_dec lo a) as [G1|G1]; [destruct (Z_lt_ge_dec a hi) as [G2|G2]|].
    * exact (Rin a Ha (conj G1 G2)).
    * destruct (Rout1 a Ha ltac:(scalar_lia)) as [P1 P2]. destruct (Rout2 a Ha ltac:(scalar_lia)) as [Q1 Q2]. destruct (HsM a Ha Hn) as [S1 S2].
      split; [congruence|]. rewrite Q2, S2. exact P2.
    * destruct (Rout1 a Ha ltac:(scalar_lia)) as [P1 P2]. destruct (Rout2 a Ha ltac:(scalar_lia)) as [Q1 Q2]. destruct (HsM a Ha Hn) as [S1 S2].
      split; [congruence|]. rewrite Q2, S2. exact P2.
  + intros a Ha Hw. destruct (Z_le_gt_dec lo a) as [G1|G1]; [destruct (Z_lt_ge_dec a hi) as [G2|G2]|].
    * exact (proj1 (proj2 (Rin a Ha (conj G1 G2))) Hw).
    * apply (proj2 (Rout1 a Ha ltac:(scalar_lia))). apply (Hwm a Ha). apply (proj2 (Rout2 a Ha ltac:(scalar_lia))). exact Hw.
    * apply (proj2 (Rout1 a Ha ltac:(scalar_lia))). apply (Hwm a Ha). apply (proj2 (Rout2 a Ha ltac:(scalar_lia))). exact Hw.
Qed.

Lemma tfail3_of_fuzz3 : forall h c f h' r, GBfail_fuzz3 h (c, f) h' r ->
  tfail3 (-22) (c, f) h h' r \/ tfail3 (-12) (c, f) h h' r.
Proof.
intros h c f h' r (((Hc & _) & Hd) & Hs).
assert (Cv : forall z, -2 ^ 63 <= z < 2 ^ 63 -> bv_swrap 64 r = z -> Z_to_bv 64 r = Z_to_bv 64 z).
{ intros z Hz Hr. apply bv_eq. rewrite !Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus in Hr |- *. change (Z.of_N 64) with 64 in Hr |- *.
  change (2 ^ 64) with 18446744073709551616 in Hr |- *. change (18446744073709551616 / 2) with 9223372036854775808 in Hr.
  change (2 ^ 63) with 9223372036854775808 in Hz. Z.div_mod_to_equations. clear - Hz Hr H H0 H4 H5 H9 H10. lia. }
destruct Hc as [Hc|Hc]; [left | right]; (split; [apply Cv; [scalar_lia | exact Hc]|]; split; [exact Hs | exact Hd]).
Qed.

Lemma hframe_entry' : forall fp X h h1 h' h'' lo hi,
  CallKit.hframe_nl fp X h1 h' -> h_L h1 = h_L h -> h_A h1 = h_A h -> h_md h1 = h_md h ->
  (forall x : word, ~ (lo <= bv_unsigned x < hi) -> h_mem h1 x = h_mem h x) ->
  h_L h'' = h_L h' -> h_A h'' = h_A h' -> h_md h'' = h_md h' ->
  (forall x : word, lo <= bv_unsigned x < hi -> h_mem h'' x = h_mem h x) ->
  (forall x : word, ~ (lo <= bv_unsigned x < hi) -> h_mem h'' x = h_mem h' x) ->
  alloc_ceiling <= lo -> (forall a, in_img B a -> 0 <= a < alloc_ceiling) ->
  (forall p n, In (p, n) (user_blocks (h_A h)) -> 4096 <= ptr_addr (h_L h) p /\ ptr_addr (h_L h) p + n <= alloc_ceiling) ->
  CallKit.hframe_nl fp X h h''.
Proof.
intros fp X h h1 h' h'' lo hi (HWF & Hbd & Hpa & Hvm & C5 & C6) L1 A1 M1 Hm1 L2 A2 M2 Hin Hout Hlo Himg Hblk.
unfold CallKit.hframe_nl. rewrite L2, A2, M2. rewrite <- L1, <- A1, <- M1.
split; [exact HWF|]. split; [exact Hbd|]. split; [exact Hpa|]. split; [exact Hvm|]. split.
- intros a Ha No No' NX Nf. pose proof YM05.alloc_ceiling_val as ACV0. assert (Ha' : 0 <= a < 2 ^ 64) by (destruct Ha as [Ha|Ha]; [scalar_lia | apply Himg in Ha; scalar_lia]). destruct (zdec lo a hi) as [W|W].
  + assert (Q : forall x : word, bv_unsigned x = a -> h_mem h'' x = h_mem h x) by (intros x <-; apply Hin; exact W).
    pose proof (raw_eq (h_mem h) (h_mem h'') a Ha' Q) as [R1 R2]. rewrite R1. split; [reflexivity|]. exact R2.
  + assert (Q : forall x : word, bv_unsigned x = a -> h_mem h'' x = h_mem h' x) by (intros x <-; apply Hout; exact W).
    pose proof (raw_eq (h_mem h') (h_mem h'') a Ha' Q) as [R1 R2].
    assert (Q1 : forall x : word, bv_unsigned x = a -> h_mem h1 x = h_mem h x) by (intros x <-; apply Hm1; exact W).
    pose proof (raw_eq (h_mem h) (h_mem h1) a Ha' Q1) as [R3 R4].
    destruct (C5 a Ha No No' NX Nf) as [S1 S2]. rewrite R1, S1, R3. split; [reflexivity|]. rewrite R4, S2. exact R2.
- intros p n i Hp Hp' Hi Nf. rewrite <- A1, <- L1 in Hblk. pose proof (Hblk p n Hp) as Hb.
  pose proof YM05.alloc_ceiling_val as ACV.
  assert (Ha' : 0 <= ptr_addr (h_L h1) p + i < 2 ^ 64) by scalar_lia.
  assert (Q : forall x : word, bv_unsigned x = ptr_addr (h_L h1) p + i -> h_mem h'' x = h_mem h' x) by (intros x Hx; apply Hout; scalar_lia).
  assert (Q1 : forall x : word, bv_unsigned x = ptr_addr (h_L h1) p + i -> h_mem h1 x = h_mem h x) by (intros x Hx; apply Hm1; scalar_lia).
  pose proof (raw_eq (h_mem h') (h_mem h'') _ Ha' Q) as [R1 _]. pose proof (raw_eq (h_mem h) (h_mem h1) _ Ha' Q1) as [R2 _].
  rewrite R1, <- R2. exact (C6 p n i Hp Hp' Hi Nf).
Qed.

(* gb_okP is kept by a view change that leaves the frame fields, avctx's width / height and the planes alone *)
Lemma gbP_move : forall rY rC c f w ht x h1 h2 lo hi, h_L h2 = h_L h1 -> h_A h2 = h_A h1 ->
  (forall y : word, ~ (lo <= bv_unsigned y < hi) -> h_mem h2 y = h_mem h1 y) ->
  (forall a, (f <= a < f + 24 \/ f + 64 <= a < f + 76 \/ c + 112 <= a < c + 120 \/ Y216Spec.planes x a) -> 0 <= a < 2 ^ 64 /\ ~ (lo <= a < hi)) ->
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FfgbGenP.gb_okP rY rC c f w ht x h1 -> OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FfgbGenP.gb_okP rY rC c f w ht x h2.
Proof.
intros rY rC c f w ht x h1 h2 lo hi HL HA Hm Ha Hg.
assert (MB : forall a, (f <= a < f + 24 \/ f + 64 <= a < f + 76 \/ c + 112 <= a < c + 120 \/ Y216Spec.planes x a) ->
  mbyte zsegs (h_mem h2) a = mbyte zsegs (h_mem h1) a /\ (writable_at zsegs (h_mem h1) a <-> writable_at zsegs (h_mem h2) a)).
{ intros a Hx. destruct (Ha a Hx) as [Hr Hn]. apply raw_eq; [exact Hr|]. intros y <-. apply Hm. exact Hn. }
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FfgbGenP.gb_okP, h8, h4, hrange, fld8, word_mem, fld4 in *. rewrite HL, HA.
destruct Hg as (Gd0 & Gd1 & Gd2 & Gl0 & Gl1 & Gl2 & Rl0 & Rl1 & Rl2 & Rm0 & Ra0 & Ra1 & Ra2 & Ce0 & Ce1 & Ce2 & Gbnd
    & (P0 & P0' & Pw0) & (P1 & P1' & Pw1) & (P2 & P2' & Pw2) & Dj01 & Dj02 & Dj12 & Hw1 & Hh1 & Gw4 & Gh4).
split; [intros k Hk; match goal with |- mbyte _ _ ?a = _ => rewrite (proj1 (MB a ltac:(scalar_lia))) end; exact (Gd0 k Hk)|].
split; [intros k Hk; match goal with |- mbyte _ _ ?a = _ => rewrite (proj1 (MB a ltac:(scalar_lia))) end; exact (Gd1 k Hk)|].
split; [intros k Hk; match goal with |- mbyte _ _ ?a = _ => rewrite (proj1 (MB a ltac:(scalar_lia))) end; exact (Gd2 k Hk)|].
split; [intros k Hk; match goal with |- mbyte _ _ ?a = _ => rewrite (proj1 (MB a ltac:(scalar_lia))) end; exact (Gl0 k Hk)|].
split; [intros k Hk; match goal with |- mbyte _ _ ?a = _ => rewrite (proj1 (MB a ltac:(scalar_lia))) end; exact (Gl1 k Hk)|].
split; [intros k Hk; match goal with |- mbyte _ _ ?a = _ => rewrite (proj1 (MB a ltac:(scalar_lia))) end; exact (Gl2 k Hk)|].
do 11 (split; [assumption|]).
split; [split; [exact P0|]; split; [exact P0'|]; intros i Hi; destruct (Pw0 i Hi) as [W N];
  split; [match goal with |- writable_at _ _ ?a => apply (proj2 (MB a ltac:(unfold Y216Spec.planes; scalar_lia))) end; exact W | exact N]|].
split; [split; [exact P1|]; split; [exact P1'|]; intros i Hi; destruct (Pw1 i Hi) as [W N];
  split; [match goal with |- writable_at _ _ ?a => apply (proj2 (MB a ltac:(unfold Y216Spec.planes; scalar_lia))) end; exact W | exact N]|].
split; [split; [exact P2|]; split; [exact P2'|]; intros i Hi; destruct (Pw2 i Hi) as [W N];
  split; [match goal with |- writable_at _ _ ?a => apply (proj2 (MB a ltac:(unfold Y216Spec.planes; scalar_lia))) end; exact W | exact N]|].
do 5 (split; [assumption|]).
split; intros k Hk; match goal with |- mbyte _ _ ?a = _ => rewrite (proj1 (MB a ltac:(scalar_lia))) end; [exact (Gw4 k Hk) | exact (Gh4 k Hk)].
Qed.

(* ZERO12V's plane geometry GEO_v from ff_get_buffer's gb_okP (rowY = 2w, rowC = w) and the linesize facts of GBok_v *)
End c0.
End NativeWorldImage.

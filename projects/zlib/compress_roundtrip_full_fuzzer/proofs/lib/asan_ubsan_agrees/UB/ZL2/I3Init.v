(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I3Init — the fresh inflate handle at windowBits iwb (pc-inflate,           ;        I3a's start state, and
      I1's state facts)

    - [initW j iwb]: inflateInit2(strm, iwb) on a state block whose bytes are [j] (spec/zmodel's inflateInit2_m with
      the state's malloc answered): the fresh state with no window and mode HEAD ([iinit_pre]), inflateReset2's wrap
      and wbits ([iwrap] / [iwbits], its decoding of windowBits word for word), then inflateReset. gz_look's handle
      ([R2.ZRun.i0]) is the same with iwb 31 and one more inflateReset.
    - [iW j p iwb]: that handle in gzio's [istate] form (state block [p], no window yet).
    - [UIW_ok]: Z1's entry invariant UI holds at it for every junk [j] (R2/UB.R2.ZD0.UI0_ok's proof at one reset).
    - [hstart_iW]: at a gzip windowBits (16 or 24..31) the handle meets I4a's start premise [UB.R2W.ZS2n.HStart]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvApi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZD0.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2n.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2m.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2iH.
Import ListNotations.
Local Open Scope Z_scope.

(** inflateReset2's decoding of windowBits (zmodel's Inflate.inflateReset2, inflate.c:150-157). *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition iwrap (iwb : Z) : Z := if iwb <? 0 then 0 else Z.shiftr iwb 4 + 5.
Definition iwbits (iwb : Z) : Z := if iwb <? 0 then - iwb else if iwb <? 48 then Z.land iwb 15 else iwb.

Definition initW_pre (j : list Z) (iwb : Z) : inflate_state :=
  iset_wbits (iset_wrap (iinit_pre ivar_ref (jorc j) IB_STATE) (iwrap iwb)) (iwbits iwb).
Definition initW (j : list Z) (iwb : Z) : inflate_state * zstrm := fst (inflateReset ivar_ref (initW_pre j iwb) iz0).

Definition iW {ptr : Type} (j : list Z) (p : ptr) (iwb : Z) : istate ptr :=
  mkIState (fst (initW j iwb)) (snd (initW j iwb)) p None.

(** The harness's windowBits whose wrap is zlib (5) or gzip (6) and whose window is at most 15 (stage 1 of I3a). *)
Definition iwb_zg (iwb : Z) : Prop := iwb = 0 \/ (8 <= iwb <= 15) \/ iwb = 16 \/ (24 <= iwb <= 31).

Lemma iwb_zg_cases : forall iwb, iwb_zg iwb ->
  iwb = 0 \/ iwb = 8 \/ iwb = 9 \/ iwb = 10 \/ iwb = 11 \/ iwb = 12 \/ iwb = 13 \/ iwb = 14 \/ iwb = 15
  \/ iwb = 16 \/ iwb = 24 \/ iwb = 25 \/ iwb = 26 \/ iwb = 27 \/ iwb = 28 \/ iwb = 29 \/ iwb = 30 \/ iwb = 31.
Proof. intros iwb H. unfold iwb_zg in H. lia. Qed.

Lemma iwb_zg_wrap : forall iwb, iwb_zg iwb -> iwrap iwb = 5 \/ iwrap iwb = 6.
Proof.
  intros iwb H. apply iwb_zg_cases in H.
  repeat (destruct H as [H|H]; [subst iwb; vm_compute; first [left; reflexivity | right; reflexivity]|]).
  subst iwb. vm_compute. right. reflexivity.
Qed.

Lemma iwb_zg_wbits : forall iwb, iwb_zg iwb -> iwbits iwb = 0 \/ 8 <= iwbits iwb <= 15.
Proof.
  intros iwb H. apply iwb_zg_cases in H.
  repeat (destruct H as [H|H]; [subst iwb; vm_compute; first [left; reflexivity | right; split; discriminate]|]).
  subst iwb. vm_compute. right. split; discriminate.
Qed.

Lemma iwb_zg_gz : forall iwb, iwb_zg iwb -> 16 <= iwb -> iwrap iwb = 6.
Proof.
  intros iwb H H16. apply iwb_zg_cases in H.
  repeat (destruct H as [H|H]; [subst iwb; first [lia | reflexivity]|]).
  subst iwb. reflexivity.
Qed.

Lemma iwb_zg_zl : forall iwb, iwb_zg iwb -> iwb < 16 -> iwrap iwb = 5.
Proof.
  intros iwb H H16. apply iwb_zg_cases in H.
  repeat (destruct H as [H|H]; [subst iwb; first [lia | reflexivity]|]).
  subst iwb. lia.
Qed.

(** The harness's raw windowBits (I3a stage 2): wrap 0, the window -iwb. *)
Definition iwb_raw (iwb : Z) : Prop := -15 <= iwb <= -8.

(** The harness's auto-detect windowBits (I3a stage 3): wrap 7, the window 0 (taken from the header) or 8..15. *)
Definition iwb_auto (iwb : Z) : Prop := iwb = 32 \/ (40 <= iwb <= 47).

(** Every harness windowBits. *)
Definition iwb_ok (iwb : Z) : Prop := iwb_zg iwb \/ iwb_raw iwb \/ iwb_auto iwb.

Lemma iwb_ok_cases : forall iwb, iwb_ok iwb ->
  iwb = 0 \/ iwb = 8 \/ iwb = 9 \/ iwb = 10 \/ iwb = 11 \/ iwb = 12 \/ iwb = 13 \/ iwb = 14 \/ iwb = 15
  \/ iwb = 16 \/ iwb = 24 \/ iwb = 25 \/ iwb = 26 \/ iwb = 27 \/ iwb = 28 \/ iwb = 29 \/ iwb = 30 \/ iwb = 31
  \/ iwb = -15 \/ iwb = -14 \/ iwb = -13 \/ iwb = -12 \/ iwb = -11 \/ iwb = -10 \/ iwb = -9 \/ iwb = -8
  \/ iwb = 32 \/ iwb = 40 \/ iwb = 41 \/ iwb = 42 \/ iwb = 43 \/ iwb = 44 \/ iwb = 45 \/ iwb = 46 \/ iwb = 47.
Proof. intros iwb H. unfold iwb_ok, iwb_zg, iwb_raw, iwb_auto in H. lia. Qed.

Lemma iwb_raw_wrap : forall iwb, iwb_raw iwb -> iwrap iwb = 0.
Proof. intros iwb H. unfold iwrap, iwb_raw in *. destruct (Z.ltb_spec iwb 0); [reflexivity | lia]. Qed.

Lemma iwb_raw_wbits : forall iwb, iwb_raw iwb -> iwbits iwb = - iwb /\ 8 <= iwbits iwb <= 15.
Proof. intros iwb H. unfold iwbits, iwb_raw in *. destruct (Z.ltb_spec iwb 0); lia. Qed.

Lemma iwb_auto_cases : forall iwb, iwb_auto iwb ->
  iwb = 32 \/ iwb = 40 \/ iwb = 41 \/ iwb = 42 \/ iwb = 43 \/ iwb = 44 \/ iwb = 45 \/ iwb = 46 \/ iwb = 47.
Proof. intros iwb H. unfold iwb_auto in H. lia. Qed.

Lemma iwb_auto_wrap : forall iwb, iwb_auto iwb -> iwrap iwb = 7.
Proof.
  intros iwb H. apply iwb_auto_cases in H.
  repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end; subst iwb; reflexivity.
Qed.

Lemma iwb_auto_wbits : forall iwb, iwb_auto iwb -> iwbits iwb = 0 \/ 8 <= iwbits iwb <= 15.
Proof.
  intros iwb H. apply iwb_auto_cases in H.
  repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end; subst iwb; vm_compute;
    first [left; reflexivity | right; split; discriminate].
Qed.

Lemma iwb_ok_wrap : forall iwb, iwb_ok iwb ->
  iwrap iwb = 0 \/ iwrap iwb = 5 \/ iwrap iwb = 6 \/ iwrap iwb = 7.
Proof.
  intros iwb [H|[H|H]].
  - destruct (iwb_zg_wrap iwb H) as [E|E]; [right; left | right; right; left]; exact E.
  - left; exact (iwb_raw_wrap iwb H).
  - right; right; right; exact (iwb_auto_wrap iwb H).
Qed.

Lemma iwb_ok_wbits : forall iwb, iwb_ok iwb -> iwbits iwb = 0 \/ 8 <= iwbits iwb <= 15.
Proof.
  intros iwb [H|[H|H]];
    [exact (iwb_zg_wbits iwb H) | right; exact (proj2 (iwb_raw_wbits iwb H)) | exact (iwb_auto_wbits iwb H)].
Qed.

(** zlib, gzip and auto-detect: the windowBits whose call starts at HEAD inside the lockstep. *)
Definition iwb_zga (iwb : Z) : Prop := iwb_zg iwb \/ iwb_auto iwb.

Lemma iwb_zga_wrap : forall iwb, iwb_zga iwb -> iwrap iwb = 5 \/ iwrap iwb = 6 \/ iwrap iwb = 7.
Proof.
  intros iwb [H|H]; [destruct (iwb_zg_wrap iwb H) as [E|E]; [left | right; left]; exact E |].
  right; right; exact (iwb_auto_wrap iwb H).
Qed.

Lemma iwb_zga_wbits : forall iwb, iwb_zga iwb -> iwbits iwb = 0 \/ 8 <= iwbits iwb <= 15.
Proof. intros iwb [H|H]; [exact (iwb_zg_wbits iwb H) | exact (iwb_auto_wbits iwb H)]. Qed.

Lemma iwb_zga_ok : forall iwb, iwb_zga iwb -> iwb_ok iwb.
Proof. intros iwb [H|H]; [left; exact H | right; right; exact H]. Qed.

(** ** The handle's computed fields *)

Section Fields.
Context {ptr : Type}.
Variables (j : list Z) (p : ptr) (iwb : Z).

Lemma iW_wrap : is_wrap (ii_x (iW j p iwb)) = iwrap iwb. Proof. reflexivity. Qed.
Lemma iW_wbits : is_wbits (ii_x (iW j p iwb)) = iwbits iwb. Proof. reflexivity. Qed.
Lemma iW_mode : is_mode (ii_x (iW j p iwb)) = HEAD. Proof. reflexivity. Qed.
Lemma iW_whave : is_whave (ii_x (iW j p iwb)) = 0. Proof. reflexivity. Qed.
Lemma iW_wsize : is_wsize (ii_x (iW j p iwb)) = 0. Proof. reflexivity. Qed.
Lemma iW_w : ii_w (iW j p iwb) = None. Proof. reflexivity. Qed.
Lemma iW_s : ii_s (iW j p iwb) = p. Proof. reflexivity. Qed.

Lemma iW_z : ii_z (iW j p iwb) = zs_set_adler (if iwrap iwb =? 0 then 0 else Z.land (iwrap iwb) 1) iz0.
Proof. unfold iW, initW, inflateReset, inflateResetKeep. cbn -[iwrap]. destruct (iwrap iwb =? 0); reflexivity. Qed.

End Fields.

(** ** UI at the fresh handle, every junk *)

(** One conjunct of UR at the computed state (UB.R2.ZD0.ur_close, plus the window decoding's two ranges). *)
End RtBudS.
Ltac ur_closeW :=
  first
    [ match goal with |- context [init_u64 ?g ?b ?i] => pose proof (UB.R2.ZD0.init_u64_rng g b i); lia end
    | match goal with |- context [init_u32 ?g ?b ?i] => pose proof (UB.R2.ZD0.init_u32_rng g b i); lia end
    | (intros i Hi; unfold iarr_u16_of, iarr_u32_of; rewrite arr_get_init;
       first [apply UB.R2.ZD0.init_u16_rng | apply UB.R2.ZD0.init_u32_rng])
    | (unfold iarr_u16_of, iarr_u32_of; rewrite arr_get_init;
       first [ match goal with |- context [init_u16 ?g ?b ?k] => pose proof (UB.R2.ZD0.init_u16_rng g b k); lia end
             | match goal with |- context [init_u32 ?g ?b ?k] => pose proof (UB.R2.ZD0.init_u32_rng g b k); lia end ])
    | (intros i Hi; rewrite arr_len_make in Hi; lia)
    | (match goal with H : context [arr_len (arr_make _ _)] |- _ => rewrite arr_len_make in H; lia end)
    | (intros H; exfalso; apply H; reflexivity)
    | (right; unfold HEAD, SYNC; lia)
    | (rewrite arr_len_make; reflexivity)
    | reflexivity
    | lia
    | (unfold HEAD, SYNC; lia)
    | (vm_compute; first [reflexivity | (intros H; discriminate H)])
    | (match goal with |- ?G => idtac "URGOAL" G end; fail) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Theorem UIW_ok : forall j iwb, 0 <= iwrap iwb < 16 -> (iwbits iwb = 0 \/ 8 <= iwbits iwb <= 23) ->
  UI (fst (initW j iwb)).
Proof.
  intros j iwb Hwr Hwb. unfold initW.
  destruct (inflateReset ivar_ref (initW_pre j iwb) iz0) as [[s' z'] rc] eqn:E. cbn [fst].
  assert (Hm : is_mode (initW_pre j iwb) = HEAD) by reflexivity.
  pose proof (ireset_head_ok ivar_ref (initW_pre j iwb) iz0 Hm) as R. rewrite E in R. cbn [snd] in R.
  assert (A1 : arr_len (is_lens (initW_pre j iwb)) = 320) by reflexivity.
  assert (A2 : arr_len (is_work (initW_pre j iwb)) = 288) by reflexivity.
  assert (A3 : arr_len (is_codes (initW_pre j iwb)) = 1444) by reflexivity.
  destruct (reset_ok ivar_ref _ _ s' z' rc E R A1 A2 A3) as (SI & BS & CK).
  assert (Es : s' = fst (fst (inflateReset ivar_ref (initW_pre j iwb) iz0))) by (rewrite E; reflexivity).
  split; [| exact (conj SI (conj BS CK))].
  rewrite Es. clear - rtbud_ge__ Hwr Hwb.
  unfold UR, SRNGq, initW_pre, iinit_pre, inflateReset, inflateResetKeep, auxp.
  cbn -[init_u16 init_u32 init_u64 arr_init arr_make arr_len arr_get Z.pow iarr_u16_of iarr_u32_of iwrap iwbits].
  repeat split; ur_closeW.
Qed.

Corollary UIW_zg : forall j iwb, iwb_zg iwb -> UI (fst (initW j iwb)).
Proof.
  intros j iwb H. apply UIW_ok.
  - destruct (iwb_zg_wrap iwb H) as [E|E]; rewrite E; lia.
  - destruct (iwb_zg_wbits iwb H) as [E|E]; [left; exact E | right; lia].
Qed.

Corollary UIW_okb : forall j iwb, iwb_ok iwb -> UI (fst (initW j iwb)).
Proof.
  intros j iwb H. apply UIW_ok.
  - destruct (iwb_ok_wrap iwb H) as [E|[E|[E|E]]]; rewrite E; lia.
  - destruct (iwb_ok_wbits iwb H) as [E|E]; [left; exact E | right; lia].
Qed.

(** ** I4a's start premise at a gzip windowBits *)

Lemma hstart_iW : forall (ptr : Type) j (p : ptr) iwb, iwb_zg iwb -> 16 <= iwb ->
  UB.R2W.ZS2n.HStart (iwbits iwb) (iW j p iwb).
Proof.
  intros ptr j p iwb H H16. pose proof (iwb_zg_gz iwb H H16) as Ew.
  split; [exact (UIW_zg j iwb H)|].
  split.
  { unfold UB.R2W.ZS2m.GZs. rewrite iW_wrap, iW_mode, Ew. split; [reflexivity|]. split; [discriminate|].
    split; [discriminate|]. split; [discriminate|]. intros X. exfalso. apply X. reflexivity. }
  split; [exact (iW_wbits j p iwb)|].
  split.
  { rewrite iW_z, Ew. unfold UB.R2W.ZS2iH.zsok. change (if 6 =? 0 then 0 else Z.land 6 1) with 0.
    cbn [zs_set_adler iz0 zs_total_in zs_total_out zs_adler zs_data_type]. lia. }
  split; [exact (iW_whave j p iwb)|]. split; [exact (iW_wsize j p iwb)|].
  split; [exact (iW_mode j p iwb) | exact (iW_w j p iwb)].
Qed.

End RtBudS.

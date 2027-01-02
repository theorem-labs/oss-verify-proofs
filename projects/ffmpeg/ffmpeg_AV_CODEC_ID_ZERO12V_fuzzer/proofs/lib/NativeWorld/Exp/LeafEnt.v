(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YN06.v, with its module paths, addresses and numbers changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YN06.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed, and its addresses and numbers named by Reusable/YAddr.v, which holds this fuzz target's plain binary's values; musl's vmlock, which this binary's __vm_wait reads and zlib's binary does not link, added to the static memory the proofs track, and the proofs extended to it. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YN06.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/NativeWorld/Lib/Reusable/YN06.v: its le_byte4, renamed l_le_byte4, and its errno_bytes_any, restated as l_bytes4; its abs_pw follows img_pairwise_sound of Reusable/YP08.v, and its l_chunk_cval follows chunk_ok_cval of Reusable/YN0g.v; the proof of entry_inv3 is new. *)
(* Ported by script from LeafEnt.v of the contributor's AURA2 proof (not in this repository): the tag Aura2
   became ZERO12V, some literals changed,
   and the AURA2 rule-table modules became Codec.Rule.Z12Check / Z12Inst, a2_ became z12_.
   AURA2 certificate names in the comments below
   describe AURA2's data, not ZERO12V's. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2PmSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Sound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafWr.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YI5c.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0g.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0i.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0s.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation E0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPost.E0 native_image_ctx) (only parsing).
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
Local Notation Inv3 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafSound.Inv3 native_image_ctx) (only parsing).
Local Notation M := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.M native_image_ctx) (only parsing).
Local Notation blk_range := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.blk_range native_image_ctx) (only parsing).
Local Notation errno_r := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.errno_r native_image_ctx) (only parsing).
Local Notation errno_v := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.errno_v native_image_ctx) (only parsing).
Local Notation src0_sink_in_img := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YI5c.src0_sink_in_img native_image_ctx) (only parsing).
Local Notation src0_syms_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_syms_ok native_image_ctx) (only parsing).
Local Notation zimg_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zimg_ok native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.LoaderIdentity.
(* The entry: from lib_pre_x (plus the image bytes the run reads in writable segments, l_hr, which the contract
   must list in HX_hr; and the bytes of c / av_log_level as the call's case gives them), drive3's invariant Inv3
   holds at LeafDefs.l_entry with the relation trivial, for the env l_env (atoms 0..31 the registers, atom 0 = sp,
   100..131 the FP registers, 40/41/43 the bytes of default_cpu_flags / cpu_flags / av_log_level). *)
From Stdlib Require Import ZArith NArith List Lia Bool Classical_Prop.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YM05 YO10 YI16 YK02 YK0o YK0s.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP08.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0i YL0s.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YI14 YI5b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YI5c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO05 YH03 YL00 YI06 YO09 YO0j YO0m YO0o YO0l YO0k.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require YN2e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import PmSiteA DrvDefs DrvGen DrvSound Drv2PmSite Drv2Defs Drv2Sound LeafWr LeafRel LeafDefs LeafSound.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LeafIv.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

(* the image bytes of writable segments that the run reads: the contract must give them (HX_hr) *)
Definition l_hr_list : list (Z * Z) :=
  l_relro_rd ++ [(CA_export_av_log_callback, (CA_export_av_log_callback + 8)); (CA_max_alloc_size, (CA_max_alloc_size + 8)); (REPL_A, REPL_A + 4)].
Definition l_hr (a : Z) : Prop := exists q, In q l_hr_list /\ fst q <= a < snd q.

Definition l_env (regs fregs : bvmap 5 word) (v40 v41 v43 : Z) : env :=
  mkEnv (fun n => if Nat.ltb n 32 then (if Nat.eqb n 0 then getr regs (Z_to_bv 5 2) else getr regs (Z_to_bv 5 (Z.of_nat n)))
                  else if Nat.eqb n 40 then Z_to_bv 64 v40 else if Nat.eqb n 41 then Z_to_bv 64 v41
                  else if Nat.eqb n 43 then Z_to_bv 64 v43
                  else if Nat.ltb n 100 then Z_to_bv 64 0
                  else if Nat.ltb n 132 then reg_get fregs (Z_to_bv 5 (Z.of_nat (n - 100))) else Z_to_bv 64 0)
       (fun _ => []).

Lemma ms_vals : ms_lock B = AX___malloc_lock /\ ms_libc B = AX___libc /\ ms_got_guard B = AX_got___stack_chk_guard /\ ms_guard B = AX___stack_chk_guard /\
  ms_debruijn B = AX_debruijn32 /\ ms_size_classes B = AX___malloc_size_classes /\ ms_small_cnt B = AX_small_cnt_tab /\ ms_med_cnt B = AX_med_cnt_tab /\
  ms_vmlock B = AX_vmlock /\ ms_ctx B = AX___malloc_context /\ ms_tp B = AX_builtin_tls_c8.
Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma not_static_ro : forall a, (0x10000 <= a < L_TDEB_LO) \/ (TDEB + TLEN <= a < AX_page_relro) -> ~ static_owned B a.
Proof.
intros a Ha Hs. destruct ms_vals as (V1 & V2 & V3 & V4 & V5 & V6 & V7 & V8 & V9 & _).
unfold static_owned in Hs. rewrite V1, V2, V3, V4, V5, V6, V7, V8, V9 in Hs. unfold L_TDEB_LO, TDEB, TLEN in Ha. lia.
Qed.

Lemma img_defined : forall a, 0x10000 <= a < AX_page_end -> seg_rom zsegs (Z_to_bv 64 a) <> None.
Proof.
intros a Ha. pose proof zimg_ok as H. unfold img_check in H. apply andb_prop in H as [H _].
unfold zimg in H. cbn [forallb] in H.
apply andb_prop in H as [H1 H]. apply andb_prop in H as [H2 H]. apply andb_prop in H as [H3 H]. apply andb_prop in H as [H4 _].
assert (G : forall lo hi wlo whi len, img_region_ok zsegs (YP09.mkRegion None lo hi wlo whi [mkChunk lo (CImg len)]) = true ->
  lo <= a < lo + len -> seg_rom zsegs (Z_to_bv 64 a) <> None).
{ intros lo hi wlo whi len Hr Hal. unfold img_region_ok in Hr. cbn [r_base r_chunks] in Hr.
  apply andb_prop in Hr as [_ Hr]. cbn [forallb] in Hr. rewrite andb_true_r in Hr. unfold img_chunk_ok in Hr. cbn [c_val c_off] in Hr.
  pose proof (zallb_sound _ _ _ a Hr ltac:(rewrite Z2Nat.id by lia; lia)) as Hb. unfold img_byte_ok, img_byte in Hb.
  destruct (seg_rom zsegs (Z_to_bv 64 a)); [discriminate | discriminate Hb]. }
destruct (Z.lt_ge_cases a AX_page_text); [exact (G _ _ _ _ _ H1 ltac:(lia))|].
destruct (Z.lt_ge_cases a AX_page_relro); [exact (G _ _ _ _ _ H2 ltac:(lia))|].
destruct (Z.lt_ge_cases a AX_page_data); [exact (G _ _ _ _ _ H3 ltac:(lia))|].
exact (G _ _ _ _ _ H4 ltac:(lia)).
Qed.

Lemma seg_ro : forall i base size, (i = 0%nat /\ base = AX_page_ro /\ size = LX_ro) \/ (i = 1%nat /\ base = AX_page_text /\ size = LX_text) ->
  exists s, In s (loader_image_segments zsegs) /\ seg_writable s = false /\ Z.of_N (seg_base s) = base /\ Z.of_N (seg_size s) = size.
Proof.
change (forall i base size, (i = 0%nat /\ base = AX_page_ro /\ size = LX_ro) \/ (i = 1%nat /\ base = AX_page_text /\ size = LX_text) ->
  exists s, In s (loader_image_segments (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx)) /\ seg_writable s = false /\ Z.of_N (seg_base s) = base /\ Z.of_N (seg_size s) = size).
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs. rewrite OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.LoaderIdentity.loader_segments_native_run. change (loader_image_segments OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.loader_segments) with (loader_image_segments Plain.M.loaded_segments). rewrite (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.LoaderIdentity.loader_segments_kernel_free _ OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.LoaderIdentity.vnull_loader_kernel_free).

intros i base size Hi. destruct (nth_error Plain.M.loaded_segments i) as [s|] eqn:Es.
- exists s. split; [exact (nth_error_In _ _ Es)|].
  destruct Hi as [(-> & -> & ->)|(-> & -> & ->)];
  [ assert (Hv : option_map (fun s => (seg_writable s, Z.of_N (seg_base s), Z.of_N (seg_size s))) (nth_error Plain.M.loaded_segments 0) = Some (false, AX_page_ro, LX_ro)) by (vm_compute; reflexivity)
  | assert (Hv : option_map (fun s => (seg_writable s, Z.of_N (seg_base s), Z.of_N (seg_size s))) (nth_error Plain.M.loaded_segments 1) = Some (false, AX_page_text, LX_text)) by (vm_compute; reflexivity) ];
  rewrite Es in Hv; cbn [option_map] in Hv; injection Hv as F1 F2 F3; rewrite F1, F2, F3; repeat split; reflexivity.
- exfalso. destruct Hi as [(-> & _)|(-> & _)]; vm_compute in Es; discriminate Es.
Qed.
Lemma ro_bytes {fx : FPState} : forall mem, rodata_ok B mem ->
  forall a, (0x10000 <= a < L_TDEB_LO) \/ (TDEB + TLEN <= a < AX_page_relro) -> mbyte zsegs mem a = seg_rom zsegs (Z_to_bv 64 a).
Proof.
intros mem H a Ha. apply H. left. split; [| exact (not_static_ro a Ha)].
unfold L_TDEB_LO, TDEB, TLEN in Ha.
destruct (Z.lt_ge_cases a AX_page_text).
- destruct (seg_ro 0 AX_page_ro LX_ro ltac:(left; lia)) as (s & Hs & Hw & Hb & Hz). exists s. split; [exact Hs|]. split; [exact Hw|]. lia.
- destruct (seg_ro 1 AX_page_text LX_text ltac:(right; lia)) as (s & Hs & Hw & Hb & Hz). exists s. split; [exact Hs|]. split; [exact Hw|]. lia.
Qed.

Section c. Context {fx : FPState}.
Lemma img_chunk : forall E m lo hi, 0x10000 <= lo -> hi <= AX_page_end ->
  (forall a, lo <= a < hi -> mbyte zsegs m a = seg_rom zsegs (Z_to_bv 64 a)) -> chunk_ok zsegs E m 0 (l_img lo hi).
Proof.
intros E m lo hi Hlo Hhi H i Hi. unfold l_img in *. cbn [c_off c_val c_len cv_len cbyte] in *. rewrite !Z.add_0_l.
destruct (seg_rom zsegs (Z_to_bv 64 (lo + i))) as [b|] eqn:Eb; [| exfalso; exact (img_defined (lo + i) ltac:(lia) Eb)].
exists b. split; [unfold img_byte; exact Eb|]. rewrite H by lia. exact Eb.
Qed.
Lemma l_le_byte4 (v0 v1 v2 v3 : Z) k :
  0 <= v0 < 256 -> 0 <= v1 < 256 -> 0 <= v2 < 256 -> 0 <= v3 < 256 -> (k < 4)%nat ->
  le_byte (v0 + 256 * v1 + 65536 * v2 + 16777216 * v3) 4 k = nth k [v0; v1; v2; v3] 0.
Proof.
  intros H0 H1 H2 H3 Hk. unfold le_byte. change (2 ^ (8 * Z.of_nat 4)) with 4294967296.
  rewrite (Z.mod_small _ 4294967296) by lia. rewrite Z.shiftr_div_pow2 by lia.
  destruct k as [|[|[|[|k]]]]; [| | | | lia]; cbn [nth Z.of_nat Z.mul Pos.of_succ_nat Pos.mul Pos.succ].
  - change (2 ^ 0) with 1. rewrite Z.div_1_r.
    replace (v0 + 256 * v1 + 65536 * v2 + 16777216 * v3) with (v0 + (v1 + 256 * v2 + 65536 * v3) * 256) by lia.
    rewrite Z_mod_plus_full. apply Z.mod_small. lia.
  - change (2 ^ 8) with 256.
    replace (v0 + 256 * v1 + 65536 * v2 + 16777216 * v3) with (v0 + (v1 + (v2 + 256 * v3) * 256) * 256) by lia.
    rewrite Z.div_add, Z.div_small, Z.add_0_l, Z_mod_plus_full by lia. apply Z.mod_small. lia.
  - change (2 ^ 16) with 65536.
    replace (v0 + 256 * v1 + 65536 * v2 + 16777216 * v3) with ((v0 + 256 * v1) + (v2 + v3 * 256) * 65536) by lia.
    rewrite Z.div_add, Z.div_small, Z.add_0_l, Z_mod_plus_full by lia. apply Z.mod_small. lia.
  - change (2 ^ 24) with 16777216.
    replace (v0 + 256 * v1 + 65536 * v2 + 16777216 * v3) with ((v0 + 256 * v1 + 65536 * v2) + v3 * 16777216) by lia.
    rewrite Z.div_add, Z.div_small, Z.add_0_l by lia. apply Z.mod_small. lia.
Qed.
Lemma l_bytes4 : forall m a,
  (forall k, (k < 4)%nat -> exists b, mbyte zsegs m (a + Z.of_nat k) = Some b) ->
  exists v, 0 <= v < 2 ^ 32 /\ forall k, (k < 4)%nat -> mbyte zsegs m (a + Z.of_nat k) = Some (Z_to_bv 8 (le_byte v 4 k)).
Proof.
  intros m a B.
  destruct (B 0%nat ltac:(lia)) as [b0 H0]. destruct (B 1%nat ltac:(lia)) as [b1 H1].
  destruct (B 2%nat ltac:(lia)) as [b2 H2]. destruct (B 3%nat ltac:(lia)) as [b3 H3].
  pose proof (u8_range b0). pose proof (u8_range b1). pose proof (u8_range b2). pose proof (u8_range b3).
  exists (bv_unsigned b0 + 256 * bv_unsigned b1 + 65536 * bv_unsigned b2 + 16777216 * bv_unsigned b3).
  split; [lia|]. intros k Hk. rewrite l_le_byte4 by assumption.
  destruct k as [|[|[|[|k]]]]; [rewrite H0 | rewrite H1 | rewrite H2 | rewrite H3 | lia]; cbn [nth];
    rewrite Z_to_bv_bv_unsigned; reflexivity.
Qed.
Lemma l_chunk_cval : forall E m off (w : nat) v (val : Z),
  sv_denot E v = Z_to_bv 64 val -> 0 <= val < 2 ^ 64 ->
  (forall k, (k < w)%nat -> mbyte zsegs m (off + Z.of_nat k) = Some (Z_to_bv 8 (le_byte val w k))) ->
  chunk_ok zsegs E m 0 (mkChunk off (CVal (N.of_nat w) v)).
Proof.
  intros E m off w v val Hv Hval H i Hi. cbn [c_off c_val c_len cv_len cbyte] in Hi |- *.
  rewrite nat_N_Z in Hi. rewrite !Z.add_0_l.
  exists (byte_of_word (sv_denot E v) i). split; [reflexivity|].
  replace i with (Z.of_nat (Z.to_nat i)) by lia. rewrite H by lia.
  f_equal. rewrite YN2e.le_byte_bv by lia. unfold byte_of_word. rewrite Hv, u64_id by lia.
  rewrite Z2Nat.id by lia. reflexivity.
Qed.
Lemma l_denot_off0 : forall E n, sv_denot E (SOff n 0) = ew E n.
Proof. intros. cbn [sv_denot]. rewrite Z.add_0_r, Z_to_bv_bv_unsigned. reflexivity. Qed.

Lemma abs_pw : forall E rs, forallb (fun r => match r_base r with None => true | Some _ => false end) rs = true ->
  img_pairwise rs = true -> pairwise_disjoint E rs.
Proof.
intros E. induction rs as [|r rs IH]; cbn; intros Hok H; [exact I|].
apply andb_prop in Hok as [Hr Hok]. apply andb_prop in H as [Hd H].
split; [|apply IH; assumption].
assert (Hb : r_base r = None) by (destruct (r_base r); [discriminate|reflexivity]).
clear IH H Hr. induction rs as [|r' rs IH']; cbn; [exact I|].
cbn in Hd. apply andb_prop in Hd as [Hrr' Hd]. cbn in Hok. apply andb_prop in Hok as [Hr' Hok].
split; [|apply IH'; assumption].
assert (Hb' : r_base r' = None) by (destruct (r_base r'); [discriminate|reflexivity]).
unfold extent_disjoint. rewrite Hb, Hb'. cbn [base_val].
unfold img_disjoint in Hrr'. apply orb_prop in Hrr' as [Hx|Hx]; apply Z.leb_le in Hx; lia.
Qed.
Lemma stack_disj : forall E rs, forallb (fun r => match r_base r with None => r_hi r <=? AX_page_end | Some _ => false end) rs = true ->
  AX_page_end <= bv_unsigned (ew E 0) - LIB_STACK -> all_disjoint E l_stack rs.
Proof.
intros E rs H Hs. induction rs as [|r rs IH]; cbn; [exact I|]. cbn in H. apply andb_prop in H as [Hr H].
split; [| exact (IH H)]. destruct (r_base r) eqn:Hb; [discriminate|]. apply Z.leb_le in Hr.
unfold extent_disjoint. rewrite Hb. cbn [base_val l_stack r_base r_lo r_hi]. lia.
Qed.
Lemma imem_wr : forall E c lvl a, in_wrange E (l_imem c lvl) a -> hw4 a \/ errno_r a.
Proof.
intros E c lvl a (r & Hin & Ha). unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.errno_r, hw4. rewrite errno_v.
repeat (destruct Hin as [<-|Hin]; [cbn [r_base r_wlo r_whi base_val l_ro l_rw] in Ha; unfold L_ERRNO in Ha; lia|]).
destruct Hin.
Qed.
End c.

Section e. Context {fx : FPState} {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis TABS : forall L A m md E, MR L A m md -> chunk_ok zsegs E m 0 (mkChunk TDEB (CImg TLEN)).

Theorem entry_inv3 : forall L0 A0 regs0 mem0 md0 p n pl b c lvl v40 v41 v43,
lib_pre_x (SH:=src0_sink_head) (SK:=src0_sink) B API LIB_STACK EMPTY L0 A0 regs0 mem0 md0 RA_LIB p n pl b ->
frm_zero fp_csr -> n <= 1024 ->
(forall a, l_hr a -> mbyte zsegs mem0 a = seg_rom zsegs (Z_to_bv 64 a)) ->
0 <= v40 < 2 ^ 32 -> 0 <= v41 < 2 ^ 32 ->
(forall k, (k < 4)%nat -> mbyte zsegs mem0 (AX_reset_cpu_flags_default_cpu_flags + Z.of_nat k) = Some (Z_to_bv 8 (le_byte v40 4 k))) ->
(forall k, (k < 4)%nat -> mbyte zsegs mem0 (AX_cpu_flags + Z.of_nat k) = Some (Z_to_bv 8 (le_byte v41 4 k))) ->
(forall E, chunk_ok zsegs E mem0 0 (mkChunk AX_c (CVal 8 c))) ->
chunk_ok zsegs (l_env regs0 fp_regs v40 v41 v43) mem0 0 (mkChunk AX_av_log_level (CVal 4 lvl)) ->
let E0 := l_env regs0 fp_regs v40 v41 v43 in
Inv3 API E0 mem0 md0 L0 A0 E0 (l_entry c lvl) (mkst regs0 (Z_to_bv 64 LIBPC) mem0 (seg_rom zsegs)) md0 L0 A0 [] K0 /\
bv_unsigned (ew E0 0) = spZ regs0 /\
(forall r, In r L_SAVED -> sv_denot E0 (nth (Z.to_nat r) l_regs0 (SLit 0)) = getr regs0 (Z_to_bv 5 r)).
Proof.
intros L0 A0 regs0 mem0 md0 p n pl b c lvl v40 v41 v43 HP Hfrm Hn HR R40 R41 B40 B41 Hc Hl E0.
pose proof HP as HP'. destruct HP' as [HP0 [Hlen [HD [Hres0 [Hroom [HSink [Hfd [Hsorted Hsp47]]]]]]]].
destruct HP0 as [HM [HW [HB [Hid [Hra [Hal [Hsp [HspHi [HWstack [Htp [HWerrno [Hptr [Hsize [Hlive Hro]]]]]]]]]]]]]].
pose proof alloc_ceiling_val as ACV. pose proof ceil_v as CV. pose proof errno_v as EV.
assert (E00 : ew E0 0 = getr regs0 (Z_to_bv 5 2)) by reflexivity.
assert (Hsp0 : bv_unsigned (ew E0 0) = spZ regs0) by (rewrite E00; reflexivity).
assert (Hspr : 0 <= spZ regs0 < 2 ^ 64) by (unfold spZ; apply bvu64).
(* registers *)
assert (HRG : regs_ok E0 l_regs0 regs0).
{ intros r. pose proof (u5_range r) as Hr.
  remember (Z.to_nat (bv_unsigned r)) as m eqn:Hidx.
  assert (Hlt : (m < 32)%nat) by lia.
  assert (Rr : r = Z_to_bv 5 (Z.of_nat m)).
  { apply bv_eq. rewrite Z_to_bv_unsigned. change (bv_wrap 5 (Z.of_nat m)) with (Z.of_nat m mod 32).
    rewrite Z.mod_small by lia. lia. }
  subst r.
  do 32 (destruct m as [|m]; [
    lazymatch goal with |- getr ?rr ?r = _ =>
      let v := eval vm_compute in (sr_get l_regs0 r) in
      change (getr rr r = sv_denot E0 v)
    end;
    first [reflexivity | rewrite l_denot_off0; reflexivity | exact Hra | exact Htp
          | cbn [sv_denot]; rewrite <- Hra; reflexivity | cbn [sv_denot]; rewrite Htp; reflexivity] |]).
  lia. }
assert (HFR : fregs_ok E0 (map (fun r => SOff (100 + r) 0) (seq 0 32)) fp_regs).
{ intros r. pose proof (u5_range r) as Hr.
  remember (Z.to_nat (bv_unsigned r)) as m eqn:Hidx.
  assert (Hlt : (m < 32)%nat) by lia.
  assert (Rr : r = Z_to_bv 5 (Z.of_nat m)).
  { apply bv_eq. rewrite Z_to_bv_unsigned. change (bv_wrap 5 (Z.of_nat m)) with (Z.of_nat m mod 32).
    rewrite Z.mod_small by lia. lia. }
  subst r.
  do 32 (destruct m as [|m]; [
    lazymatch goal with |- reg_get ?rr ?r = _ =>
      let v := eval vm_compute in (sfr_get (map (fun j => SOff (100 + j) 0) (seq 0 32)) r) in
      change (reg_get rr r = sv_denot E0 v)
    end; rewrite l_denot_off0; reflexivity |]).
  lia. }
(* the sp, n and p facts *)
assert (HF : facts_ok E0 l_facts0).
{ split; [|split; exact I]. cbn [l_facts0 f_atoms atoms_ok]. unfold afact_ok. cbn [af_lo af_hi af_al2].
  split; [rewrite Hsp0; change (2 ^ 4) with 16; unfold LIB_STACK in *; lia|].
  split.
  { change (ew E0 11) with (getr regs0 (Z_to_bv 5 (Z.of_nat 11))).
    change (getr regs0 (Z_to_bv 5 (Z.of_nat 11))) with (getr regs0 11). rewrite Hsize.
    assert (0 <= n) by (rewrite Hlen; lia). rewrite u64_id by lia. change (2 ^ 0) with 1. rewrite Z.mod_1_r. lia. }
  split; [|exact I].
  change (ew E0 10) with (getr regs0 (Z_to_bv 5 (Z.of_nat 10))).
  change (getr regs0 (Z_to_bv 5 (Z.of_nat 10))) with (getr regs0 10). rewrite Hptr.
  assert (Hp : 4096 <= p <= 2 ^ 47).
  { destruct Hlive as [(_ & ->)|(Hn0 & q & Hq & <-)]; [unfold EMPTY; lia|].
    destruct (mr_blocks B MR LAWS L0 A0 mem0 md0 q n 0 HM Hq ltac:(lia)) as (_ & H1 & H2 & _). lia. }
  rewrite u64_id by lia. change (2 ^ 0) with 1. rewrite Z.mod_1_r. lia. }
assert (HSA : stack_anchored E0 (ss_facts (l_entry c lvl))).
{ unfold stack_anchored. replace (anchored_atoms (ss_facts (l_entry c lvl))) with [(0%nat, LIB_STACK)] by (vm_compute; reflexivity).
  constructor; [|constructor]. cbn [fst snd]. rewrite Hsp0. unfold LIB_STACK in *. lia. }
(* memory *)
assert (HRGN : forall r, In r (l_imem c lvl) -> r_base r = None) by (intros r Hin; repeat (destruct Hin as [<-|Hin]; [reflexivity|]); destruct Hin).
assert (HROK : Forall (region_ok zsegs E0 mem0) (l_stack :: l_imem c lvl)).
{ assert (RO : forall lo hi cs, 0 <= lo -> hi <= 2 ^ 64 -> Forall (chunk_ok zsegs E0 mem0 0) cs -> region_ok zsegs E0 mem0 (l_ro lo hi cs)).
  { intros lo hi cs H1 H2 H3. unfold region_ok, l_ro. cbn [r_base r_lo r_hi r_wlo r_whi r_chunks base_val].
    split; [lia|]. split; [lia|]. split; [intros o Ho; lia | exact H3]. }
  assert (RW : forall lo hi cs, rw_check B lo (Z.to_nat (hi - lo)) = true -> 0 <= lo <= hi -> hi <= 2 ^ 64 ->
    Forall (chunk_ok zsegs E0 mem0 0) cs -> region_ok zsegs E0 mem0 (l_rw lo hi cs)).
  { intros lo hi cs Hck H1 H2 H3. unfold region_ok, l_rw. cbn [r_base r_lo r_hi r_wlo r_whi r_chunks base_val].
    split; [lia|]. split; [lia|]. split; [| exact H3].
    intros o Ho. exact (proj1 (rw_check_sound B _ lo Hck ltac:(lia) ltac:(rewrite Z2Nat.id; lia) mem0 (0 + o) ltac:(rewrite Z2Nat.id; lia))). }
  assert (HRI : forall lo hi, (forall a, lo <= a < hi -> l_hr a) -> 0x10000 <= lo -> hi <= AX_page_end -> chunk_ok zsegs E0 mem0 0 (l_img lo hi))
    by (intros lo hi H1 H2 H3; apply img_chunk; [exact H2 | exact H3 | intros a Ha; apply HR, H1, Ha]).
  assert (HIN : forall q, In q l_hr_list -> forall a, fst q <= a < snd q -> l_hr a) by (intros q Hq a Ha; exists q; auto).
  constructor.
  { unfold region_ok, l_stack. cbn [r_base r_lo r_hi r_wlo r_whi r_chunks base_val]. rewrite Hsp0. unfold LIB_STACK in *.
    split; [lia|]. split; [lia|]. split; [| constructor]. intros o Ho. apply HWstack. unfold LIB_STACK. lia. }
  unfold l_imem. repeat apply Forall_cons.
  - apply RO; [lia | lia|]. constructor; [| constructor; [| constructor]].
    + apply img_chunk; [unfold L_TDEB_LO, TDEB; lia | unfold L_TDEB_LO, TDEB; lia |]. intros a Ha. apply (ro_bytes mem0 Hro). left. exact Ha.
    + intros i Hi. unfold l_img in Hi |- *. cbn [c_off c_val c_len cv_len cbyte] in Hi |- *. rewrite !Z.add_0_l.
      destruct (Z.lt_ge_cases i TLEN) as [Hlt|Hge].
      * destruct (TABS L0 A0 mem0 md0 E0 HM i ltac:(cbn; unfold TLEN in *; lia)) as (b0 & Hb0 & Hm0).
        exists b0. cbn [c_off c_val cbyte] in Hb0, Hm0. rewrite Z.add_0_l in Hb0, Hm0. split; assumption.
      * destruct (seg_rom zsegs (Z_to_bv 64 (TDEB + i))) as [b0|] eqn:Eb;
          [| exfalso; exact (img_defined (TDEB + i) ltac:(unfold TDEB in *; lia) Eb)].
        exists b0. split; [unfold img_byte; exact Eb|]. rewrite (ro_bytes mem0 Hro) by (right; unfold TDEB, TLEN in *; lia). exact Eb.
  - apply RO; [lia | lia|]. constructor; [| constructor].
    apply img_chunk; [lia | lia|]. intros a Ha. apply (ro_bytes mem0 Hro). right. unfold TDEB, TLEN. lia.
  - apply RO; [lia | lia|]. apply Forall_forall. intros ch Hch. apply in_map_iff in Hch as (q & <- & Hq).
    assert (Hb : forallb (fun q : Z * Z => (AX_page_relro <=? fst q) && (snd q <=? AX_page_data)) l_relro_rd = true) by (vm_compute; reflexivity).
    pose proof (proj1 (forallb_forall _ _) Hb q Hq) as Hq'. apply andb_prop in Hq' as [Q1 Q2]. apply Z.leb_le in Q1. apply Z.leb_le in Q2.
    apply HRI; [| lia | lia]. intros a Ha. apply (HIN q); [apply in_or_app; left; exact Hq | exact Ha].
  - apply RO; [lia | lia | constructor].
  - apply RW; [vm_compute; reflexivity | lia | lia |]. constructor; [| constructor; [| constructor]].
    + apply (l_chunk_cval E0 mem0 _ 4 _ v40); [rewrite l_denot_off0; reflexivity | lia | exact B40].
    + apply (l_chunk_cval E0 mem0 _ 4 _ v41); [rewrite l_denot_off0; reflexivity | lia | exact B41].
  - apply RO; [lia | lia|]. constructor; [| constructor].
    apply HRI; [| lia | lia]. intros a Ha. apply (HIN (CA_export_av_log_callback, (CA_export_av_log_callback + 8))); [apply in_or_app; right; left; reflexivity | exact Ha].
  - apply RW; [vm_compute; reflexivity | lia | lia |]. constructor; [exact Hl | constructor].
  - apply RO; [lia | lia|]. constructor; [| constructor].
    apply HRI; [| lia | lia]. intros a Ha. apply (HIN (CA_max_alloc_size, (CA_max_alloc_size + 8))); [apply in_or_app; right; right; left; reflexivity | exact Ha].
  - apply RW; [vm_compute; reflexivity | lia | lia |]. constructor; [exact (Hc E0) | constructor].
  - apply RO; [lia | lia | constructor].
  - apply RW; [vm_compute; reflexivity | lia | lia | constructor].
  - apply RO; [unfold L_ERRNO; lia | unfold L_ERRNO; lia | constructor].
  - apply RW; [vm_compute; reflexivity | unfold L_ERRNO; lia | unfold L_ERRNO; lia | constructor].
  - apply RO; [unfold L_ERRNO; lia | lia|]. constructor; [| constructor].
    apply HRI; [| unfold REPL_A; lia | unfold REPL_A; lia]. intros a Ha.
    apply (HIN (REPL_A, REPL_A + 4)); [apply in_or_app; right; right; right; left; reflexivity | exact Ha].
  - apply Forall_nil. }
assert (HMO : mem_ok zsegs E0 mem0 (l_stack :: l_imem c lvl)).
{ split; [vm_compute; reflexivity|]. split; [exact HROK|]. split.
  - apply stack_disj; [vm_compute; reflexivity|]. rewrite Hsp0. unfold LIB_STACK in *. lia.
  - apply abs_pw; vm_compute; reflexivity. }
assert (HS : st_okF zsegs E0 (l_entry c lvl) (mkst regs0 (Z_to_bv 64 LIBPC) mem0 (seg_rom zsegs))).
{ unfold st_okF. cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem mkst l_entry ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts].
  split; [exact HFR|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Hfrm|]. split; [reflexivity|]. split; [exact HRG|]. split; [exact HMO | exact HF]. }
split; [split; [split|]|].
- split; [exact HS|]. split; [exact HSA|]. split; [exact HM|]. split; [exact HW|]. split; [exact HB|].
  split; [intros a s []|]. split; [constructor | intros a1 s1 a2 s2 []].
- exact Hid.
- split; [exact HM|]. split; [rewrite Hsp0; exact Hsp|]. split; [unfold K0; lia|].
  split; [reflexivity|]. split; [exists (m_vmmaps md0); apply with_vmmaps_self|].
  split; [intros q sz Hq; split; [exact Hq | reflexivity]|].
  split; [intros a s []|]. split; [intros a _; split; [reflexivity | tauto]|].
  split; [intros a _; reflexivity|].
  split.
  { intros a [Ha|Ha]; cbn [ms_mem mkst]; [apply HWstack; rewrite <- Hsp0; exact Ha | apply HWerrno; exact Ha]. }
  intros a Ha. cbn [l_entry ss_mem] in Ha. apply in_wrange_cons in Ha as [Ha|Ha].
  + cbn [l_stack r_base r_wlo r_whi base_val] in Ha. split.
    * intros [(_ & X)|(X & _)]; [apply X; unfold LIB_STACK in *; lia|].
      pose proof (so_img_hi _ src0_syms_ok a X). rewrite Hsp0 in Ha. unfold LIB_STACK in *. lia.
    * intros X. destruct (blk_range API AX L0 A0 mem0 md0 a HM X) as (X1 & _). rewrite Hsp0 in Ha. unfold LIB_STACK in *. lia.
  + assert (Himg : in_img B a) by (destruct (imem_wr E0 c lvl a Ha) as [X|X]; apply src0_sink_in_img; unfold hw4, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.errno_r in X; rewrite ?EV in X; lia).
    split.
    * intros [(X & _)|(_ & _ & _ & X1 & X2)].
      -- pose proof (so_img_hi _ src0_syms_ok a Himg). lia.
      -- destruct (imem_wr E0 c lvl a Ha) as [X|X]; [exact (X2 X) | exact (X1 X)].
    * intros X. destruct (blk_range API AX L0 A0 mem0 md0 a HM X) as (_ & X2). exact (X2 Himg).
- split; [exact Hsp0|]. intros r Hin. rewrite (HRG (Z_to_bv 5 r)).
  repeat (destruct Hin as [<-|Hin]; [reflexivity|]). destruct Hin.
Qed.
End e.
Print Assumptions entry_inv3.

End NativeWorldImage.

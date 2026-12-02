(*                        TEST-ONLY     relabel of tree T's D17b/AS/AsanAcctImages.v md5              (_both ->           asan_ubsan; Both_top = AddrAU.img_hi). Never published. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State.
(*        (      -     -5-2),             Orig/ OWNER EDITION BY HAND of AS/AsanAcctImages.v (the mover refuses it:
   it names three images). Made from the .glob pass source F/u0/orig/glob-p153-gA1/src/AS/AsanAcctImages.v b2a10b76.
   WHAT DIFFERS: the three image modules are the ORIGINAL images' (SrcO_zlib_checksum_fuzzer_dsl,
   TgtO_checksum_fuzzer_dsl_asan, TgtO_checksum_fuzzer_dsl_both), and ONE number: Both_top          ->          (the
   original Both image's last LOAD segment ends at         ; read from its ELF's program headers). Src_0_top        
   and Asan_top          are the original images' own tops too (ends         and         ). Every lemma name and
   statement shape is the source's; each top is checked by its own `segs_below_b .. = true`. NOT BUILT. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.World Require Import Src_zlib_checksum_fuzzer_dsl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.World Require Import
  Tgt_checksum_fuzzer_dsl_asan Tgt_checksum_fuzzer_dsl_asan_ubsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AsanAcct.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

(* [comment removed for export] *)
Notation Src_0_loaded_segments := Src_zlib_checksum_fuzzer_dsl_loaded_segments.
Definition Src_0_top : Z := 0x6d000%Z.
Lemma Src_0_wx_nowrap : wx_segs_nowrap Src_0_loaded_segments.
Proof. apply wx_segs_nowrap_of_b. vm_compute. reflexivity. Qed.
Lemma Src_0_segs_below : segs_below_b Src_0_loaded_segments Src_0_top = true.
Proof. vm_compute. reflexivity. Qed.
Lemma Src_0_H_off_above : forall H : word -> bool,
  (forall a, H a = true -> (Src_0_top <= bv_unsigned a)%Z) ->
  H_off_segments Src_0_loaded_segments H.
Proof. intros H Ha. exact (H_off_segments_above _ H _ Src_0_segs_below Ha). Qed.
Lemma Src_0_H_off_mkH : forall L A,
  ranges_from_b L Src_0_top = true -> H_off_segments Src_0_loaded_segments (mkH L A).
Proof. intros L A HL. exact (H_off_segments_mkH _ L A _ Src_0_segs_below HL). Qed.

(* [comment removed for export] *)
Definition Asan_top : Z := (addr! (AddrA.img_hi))%Z.
Lemma Asan_wx_nowrap : wx_segs_nowrap Tgt_checksum_fuzzer_dsl_asan_loaded_segments.
Proof. apply wx_segs_nowrap_of_b. vm_compute. reflexivity. Qed.
Lemma Asan_segs_below : segs_below_b Tgt_checksum_fuzzer_dsl_asan_loaded_segments Asan_top = true.
Proof. vm_compute. reflexivity. Qed.
Lemma Asan_H_off_above : forall H : word -> bool,
  (forall a, H a = true -> (Asan_top <= bv_unsigned a)%Z) ->
  H_off_segments Tgt_checksum_fuzzer_dsl_asan_loaded_segments H.
Proof. intros H Ha. exact (H_off_segments_above _ H _ Asan_segs_below Ha). Qed.
Lemma Asan_H_off_mkH : forall L A,
  ranges_from_b L Asan_top = true ->
  H_off_segments Tgt_checksum_fuzzer_dsl_asan_loaded_segments (mkH L A).
Proof. intros L A HL. exact (H_off_segments_mkH _ L A _ Asan_segs_below HL). Qed.

(* [comment removed for export] *)
Definition Both_top : Z := (addr! (AddrAU.img_hi))%Z.
Lemma Both_wx_nowrap : wx_segs_nowrap Tgt_checksum_fuzzer_dsl_asan_ubsan_loaded_segments.
Proof. apply wx_segs_nowrap_of_b. vm_compute. reflexivity. Qed.
Lemma Both_segs_below : segs_below_b Tgt_checksum_fuzzer_dsl_asan_ubsan_loaded_segments Both_top = true.
Proof. vm_compute. reflexivity. Qed.
Lemma Both_H_off_above : forall H : word -> bool,
  (forall a, H a = true -> (Both_top <= bv_unsigned a)%Z) ->
  H_off_segments Tgt_checksum_fuzzer_dsl_asan_ubsan_loaded_segments H.
Proof. intros H Ha. exact (H_off_segments_above _ H _ Both_segs_below Ha). Qed.
Lemma Both_H_off_mkH : forall L A,
  ranges_from_b L Both_top = true ->
  H_off_segments Tgt_checksum_fuzzer_dsl_asan_ubsan_loaded_segments (mkH L A).
Proof. intros L A HL. exact (H_off_segments_mkH _ L A _ Both_segs_below HL). Qed.


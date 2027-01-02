(* w5b-carry (          ): A/R_fs_ok.v, from W5A md5                                  *)
(* w5a-carry (            ): A/R_fs_ok.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 21547abfb266ec22cbe50518be7ae79c *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith Lia.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_m2s.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_fs_defs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Definition FSB_ok2 (FSB : Z) : Prop :=
  (FSB + kFakeStackSize <= 0x7fff7000 \/ kHighShadowEnd < FSB) /\ 0x5ff000 <= FSB /\
  FSB + kFakeStackSize <= 2 ^ 47 /\ (FSB mod 4096 = 0).

Lemma fsb_in_mem : forall FSB p, FSB_ok2 FSB -> FSB <= p < FSB + kFakeStackSize -> addr_in_mem p.
Proof. intros FSB p (H1 & H0 & H2 & H3) Hp. unfold addr_in_mem, kLowMemEnd, kHighShadowEnd, kHighMemEnd, kFakeStackSize in *. lia. Qed.

Definition FSB_okL (FSB : Z) : Prop :=
  FSB + kFakeStackSize <= 0x7fff7000 /\ 0x5ff000 <= FSB /\ (FSB mod 4096 = 0).

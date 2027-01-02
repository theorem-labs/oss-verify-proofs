(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): AS/AsanAcctImages.v, from W5A md5                                  *)
(* w5a-carry (            ): AS/AsanAcctImages.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 7c1c38201c38e0abf23eebf9a3f14f2b *)
(* [comment removed for export] *)

(* L1a (            ,           ,           s2): the two-world form. The original asan image is named only as Tgt_compress_roundtrip_full_fuzzer_both.M, so this file builds at mat-gz1 and at the patched materials alike *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  AsanUbsan.World.Tgt_compress_roundtrip_full_fuzzer_both.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition Asan_top : Z := 0x5ff000%Z.
Lemma Asan_wx_nowrap : wx_segs_nowrap Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments.
Proof. apply wx_segs_nowrap_of_b. vm_compute. reflexivity. Qed.


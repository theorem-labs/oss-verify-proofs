(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 ff13e8fe6c2b31a35892e39ff83d97e9 *)
                                                  
(* gzio c3: musl's __extenddftf2 (double -> binary128, gzio        ) in submission 5's vocabulary.  The proof is
(* reloc_lits: moved to the unpatched link (inv3) *)
   submission 13's (S13/Plain/F_extenddftf2, the IDENTICAL code moved to gzio's image by              ), carried
   over the framework bridge (                          ): msteps are isomorphic, submission 5's mem_inv implies
   submission 13's, and an empty footprint keeps submission 5's. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Exec ubsan_halts.Lib.Frame ubsan_halts.Lib.Image.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Common.PropExec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Common.SoftFloat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.S13.Lib.Exec Core.S13.Lib.Mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.S13.Plain.F_extenddftf2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition extenddftf2_entry := 0x29790%Z.


Lemma msteps_13_5 : forall segs a b,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.S13.Lib.Exec.msteps segs a b -> msteps segs a b.
Proof.
  intros segs a b H. induction H as [ms | ms ms1 ms2 Hs _ IH].
  - apply msteps_refl.
  - eapply msteps_cons; [exact Hs | exact IH].
Qed.

Lemma mem_inv_5_13 : forall segs m, mem_inv segs m ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.S13.Lib.Mem.mem_inv segs m.
Proof. intros segs m H a b E. exact (mem_inv_ro segs m a b H E). Qed.

Lemma mem_inv_munch_nil : forall segs m m', mem_inv segs m -> munch [] m m' -> mem_inv segs m'.
Proof.
  intros segs m m' H MU a. specialize (H a). unfold mem_ok_at in *.
  rewrite (MU a I). exact H.
Qed.


(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 09f2ef0f0a83fa525bd09c6efac9eb1e *)
(** * GzI.GiReset2 — inflateReset(strm) as inflateInit2_(strm, 31) calls it on gzio_fuzzer's 1.4 image

    zlib 1.4's inflateInit2_ no longer calls inflateReset2: it zeroes the fresh state (memset of all but the stream
    back-pointer), stores strm, mode HEAD, wrap = reqwrap = 6 and reqbits = wbits = 15 itself (inflateReset2's
    windowBits arms, inlined: 31 >> 4 = 1 and 31 < 48, so windowBits 15 and wrap 1 + 5), and then calls
    inflateReset (       ).  1.4's inflateReset has a 32-byte frame (ra, s0 - s2); with wbits = reqbits it skips
    the window free, sets wrap := reqwrap, clears wsize / whave / wnext, and runs inflateResetKeep inlined (the
    stream's totals and msg 0, data_type 0, adler = wrap & 1 = 0; the state's total, hold, bits, head 0, mode HEAD,
    last 0, havedict 0, flags -1, dmax 32768, the code pointers at the codes array (state + 1384), sane 1, back -1).
    1.4's struct inflate_state is 7176 bytes: 168 bytes of scalars (reqwrap at 20, reqbits / wbits at 64 / 68,
    the window pointer at 88), lens / work / codes at 168 / 808 / 1384, sane / back / was at 7160.
    - [ireset_pre14 S]: the scalars as inflateInit2_ leaves them at the call;
    - [ireset_post31 S As ..]: the scalars after the reset (the same name and parameters as at 1.3.1; the ten word
      parameters are the fields neither function writes: check, length / offset / extra, lenbits .. have);
    - [ireset14_spec]: the walk. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzI.GiKit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** gzio 1.4's inflateReset, and inflateInit2_'s return from it. *)
Definition GI_IRESET14 : Z := 0x20b80.
Definition PC_GI2_RET3 : Z := 0x20e40.

(** The scalars at the reset call: strm, mode HEAD, last 0, wrap 6, reqwrap 6, reqbits 15, wbits 15, the rest 0. *)
Definition ireset_pre14 (S : Z) : list cell :=
  [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (wz 6); C4 (wz 6); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 15); C4 (wz 15); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C8 (wz 0);
   C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0)].

(** The scalars after inflateReset: mode HEAD / last 0 (one 8-byte cell), wrap 6, reqwrap 6, havedict 0 / flags -1
    (one 8-byte cell), dmax 32768, check [v32], total 0, head NULL, reqbits / wbits 15, wsize / whave / wnext 0,
    window NULL, hold / bits 0, length / offset / extra [v92 v96 v100], lencode / distcode at the codes array,
    lenbits .. have [v120 .. v140], next at the codes array. *)
Definition ireset_post31 (S As : Z) (v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 : word) : list cell :=
  [C8 (wz S); C8 (wz 16180); C4 (wz 6); C4 (wz 6); C8 (wz 18446744069414584320); C4 (wz 32768); C4 (wz 0);
   C8 v32; C8 (wz 0); C8 (wz 0); C4 (wz 15); C4 (wz 15); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 v92; C4 v96; C4 v100; C8 (wz (As + 1384)); C8 (wz (As + 1384));
   C4 v120; C4 v124; C4 v128; C4 v132; C4 v136; C4 v140; C8 (wz (As + 1384))].

Lemma ireset_pre14_size : forall S, Z.of_nat (cells_size (ireset_pre14 S)) = 168.
Proof. intros. reflexivity. Qed.
Lemma ireset_post31_size14 : forall S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140,
  Z.of_nat (cells_size (ireset_post31 S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140)) = 168.
Proof. intros. reflexivity. Qed.

(** The stream's data_type word (and its padding) after the reset clears data_type. *)
Definition gi_dt14 (jdt : list byte) : list byte := le4 (wz 0) ++ firstn 4 (skipn 4 jdt).



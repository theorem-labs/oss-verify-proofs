(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 e72949dba4f11960451670374d64558c *)
                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SFModel
  ubsan_halts.Lib.Arr ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad ubsan_halts.Spec.PrintfModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.P.Printf_lib Core.P.F_memset
  Core.P.F_memcpy Asan.P.F_fwritex Asan.P.F_pop_arg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Notation mem := (word -> option byte).

Definition OUT_DEPTH : Z := 1024.
Definition FMT_FP_DEPTH : Z := 4640.
Definition PC_DEPTH : Z := 5184.
Definition VF_DEPTH : Z := 5552.

Definition SFILE_LO : Z := 0x2d740.      Definition SFILE_HI : Z := 0x3ed98.

Definition SBUF_LO : Z := 0x3eda0.

(** printf_core's format: in the image's static bytes (below [STATIC_SPLIT]), or above the va area [VA] and
    below 2^63 (a format on a caller's stack, as gzio_fuzzer's [gzprintf(file, input)]).  printf_core writes only
    its frame, the va_list cell, the sink and the static data, all in [[STATIC_SPLIT, VA)], so either way the
    format survives its writes. *)
Definition fmt_ok (A n VA : Z) : Prop := A + n <= 0x2d000 \/ (VA <= A /\ A + n <= 2^63).
Lemma fmt_ok_bound : forall A n VA, fmt_ok A n VA -> A + n <= 2^63.
Proof. intros A n VA [H|[_ H]]; lia. Qed.

Section Sink.
  Context {St : Type}.
  Variables (Fp B BS : Z).
  Variable SINK : mem -> St -> Prop.
  Variable TOPOK : Z -> Prop.
  Variable OUT : list Z -> M St unit.
  Variable OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z.

  Definition SR : list (Z * Z) := [(Fp, Fp + 232); (B, B + BS)].



  Definition topok_stmt : Prop := forall a b, a <= b -> TOPOK b -> TOPOK a.







End Sink.



Section SnSink.

  Variables (Fp : Z) (fl0 : byte) (j1 j2 : list byte) (lbfw : word) (frest : list cell) (B TOP : Z).
  Definition SN_CAP : Z := 80.

  Definition TOPOK_sn (sp : Z) : Prop := sp <= TOP.

  Definition OUT_sn (bs : list Z) : M (list Z) unit :=
    o <- mget ;; if zlength o + zlength bs <=? SN_CAP then mput (o ++ bs) else munr.

  Definition OUTFP_sn (y w p fl t : Z) : M (list Z) Z := munr.
End SnSink.

Definition TOPOK_none (sp : Z) : Prop := True.


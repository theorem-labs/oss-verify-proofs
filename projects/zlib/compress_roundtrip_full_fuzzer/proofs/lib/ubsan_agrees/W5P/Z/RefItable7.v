(* w5-carry r2 (unit-d): Z/RefItable7.v, source md5                                  *)
                                               
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ItableModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.ItableModel2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.ItableModel3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.ItableRod.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.ItableCtx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import Inftrees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefItable1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefItable2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefItable3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefItable4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefItable5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefItable6.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Walk.

Local Ltac lia2 := rewrite ?Z.pow_1_r in *; lia.

Local Notation SV0 := RefItable1.SV0.
Local Notation slots_in := RefItable1.slots_in.
Local Notation offs_fun := RefItable6.offs_fun.

Definition ext_addr (t : codetype) (WP : Z) : Z := match t with CODES => WP | LENS => (symaddr (Symbols.Plain.s_read_stage + 0x2f07)%Z) | DISTS => (symaddr (Symbols.Plain.s_read_stage + 0x2e87)%Z) end.
Definition base_addr (t : codetype) (WP : Z) : Z := match t with CODES => WP | LENS => (symaddr (Symbols.Plain.s_read_stage + 0x2f47)%Z) | DISTS => (symaddr (Symbols.Plain.s_read_stage + 0x2ec7)%Z) end.
Definition isLENS (t : codetype) : Z := match t with LENS => 1 | _ => 0 end.
Definition isDISTS (t : codetype) : Z := match t with DISTS => 1 | _ => 0 end.

Definition SV3 (bp tp tbt isl isd s11v : Z) (l : list (Z * nat * Z)) : list (Z * nat * Z) :=
  (40, 8%nat, bp) :: (32, 8%nat, tp) :: (8, 8%nat, tbt) :: (24, 8%nat, isl) :: (16, 8%nat, isd) :: (112, 8%nat, s11v) :: l.
End Walk.

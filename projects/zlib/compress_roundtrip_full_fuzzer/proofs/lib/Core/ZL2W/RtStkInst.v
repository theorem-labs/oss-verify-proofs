(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                    (          s4 (b), the 1.4 glue layer): DRAFT 1.4 text, a REPLACE in rt14 of               's
   RtStkInst (1.3.1 text in live); edits marked [14]. At 1.4 compress2 and uncompress2 are each a wrapper over a _z
   body (compress2 32 + compress2_z 160, uncompress2 48 + uncompress2_z 160), so the two compress rows name unit-d's
   c2fam 1.4 constants (      ): RCCompress2 => ZC_WRAP_STACK, RCUncompress2 => ZC_U2W_STACK (= 48 + ZC_WRAP_STACK).
   LLVMFuzzerTestOneInput's frame is 992 bytes in the v6 image; the harness's other frames are 48 / 144 / 16 / 32 / 64. *)
(** * ZL2W.RtStkInst —                           (          s5: the stack-budget premises). NEW.

    The round-trip instance's callee stacks, chosen as constants: each at least what its callee contract needs (the
    producers state those needs as constants: W5P Zlib_iface Z_*_STACK, W5P MallocP RMALLOC_STACK / RFREE_STACK, c2fam
    Zc_iface ZC_WRAP_STACK = 176 + Z_INFLATE_STACK) plus the harness function own frame, and all within the fuzz
    call budget RT_FUZZ_STACK - 1024 (W5P Fuzz_rt CST / HST / FST).  Every budget premise of           
    RtM3InstZ.m3_inst_z (FCSTK, HRI, HIC, HDS, HRE, HSD, CSTK_MALLOC, CSTK_FREE, and r2 HICF) and of unit-d RtCalleeClosed (CSTK,
    CSTKU) is a lemma here, with the zlib callee stacks written as RtM3InstZ.zstk_inst gives them (memset: any stack up
    to Z_DEFLATEINIT_STACK).  Live files only. *)

From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.MallocP.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Driver_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5P.P.Zc_iface.   (* [14] *)
Local Open Scope Z_scope.

  (* [14] *)

(** ** the constants *)
Definition icstk_inst : Z := 64 + ubsan_halts.W5P.P.Zlib_iface.Z_INFLATE_STACK.

Definition cstk_inst (k : RtM2Defs.rt_callee) : Z :=
  match k with
  | RtM2Defs.RCMalloc => ubsan_halts.W5P.MallocP.RMalloc_iface.RMALLOC_STACK
  | RtM2Defs.RCFree => ubsan_halts.W5P.MallocP.RMalloc_iface.RFREE_STACK
  | RtM2Defs.RCBound => 0
  | RtM2Defs.RCCompress2 => P.Zc_iface.ZC_WRAP_STACK      (* [14] 1.3.1: 176 + Z_INFLATE_STACK *)
  | RtM2Defs.RCUncompress2 => P.Zc_iface.ZC_U2W_STACK     (* [14] 1.3.1: 176 + Z_INFLATE_STACK *)
  | RtM2Defs.RCMemcmp => 0
  end.

Definition hstk_inst (h : RtM2MemDefs.rt_hcallee) : Z :=
  match h with
  | RtM2MemDefs.HRunInit => 48 + ubsan_halts.W5P.P.Zlib_iface.Z_DEFLATEINIT_STACK
  | RtM2MemDefs.HDeflateStep => 144 + icstk_inst
  | RtM2MemDefs.HStreamDone => 16
  | RtM2MemDefs.HRunEnd => 32 + ubsan_halts.W5P.P.Zlib_iface.Z_DEFLATEEND_STACK
  end.

(** the file callees' budget: getcwd's one-page       (4144 bytes below the caller's sp) is the largest *)
Definition fcstk_inst : Z := 4144.

Local Ltac stk := cbv [icstk_inst cstk_inst hstk_inst fcstk_inst ubsan_halts.W5P.P.Zlib_iface.Z_DEFLATE_STACK
  ubsan_halts.W5P.P.Zlib_iface.Z_DEFLATEINIT_STACK
  ubsan_halts.W5P.P.Zlib_iface.Z_DEFLATEEND_STACK ubsan_halts.W5P.P.Zlib_iface.Z_INFLATEINIT_STACK
    ubsan_halts.W5P.P.Zlib_iface.Z_INFLATE_STACK ubsan_halts.W5P.P.Zlib_iface.Z_INFLATEEND_STACK
    ubsan_halts.W5P.MallocP.RMalloc_iface.RMALLOC_STACK
  ubsan_halts.W5P.MallocP.RMalloc_iface.RFREE_STACK ubsan_halts.W5P.P.Driver_iface.RT_FUZZ_STACK
    P.Zc_iface.ZC_WRAP_STACK P.Zc_iface.ZC_U2W_STACK] in *; lia.   (* [14] the two c2fam names *)

(** ** the fit in the fuzz call budget (W5P Fuzz_rt CST / HST / FST) *)
Lemma cstk_inst_fit : forall k, 0 <= cstk_inst k <= ubsan_halts.W5P.P.Driver_iface.RT_FUZZ_STACK - 1024.
Proof. intros []; stk. Qed.

Lemma hstk_inst_fit : forall h, 0 <= hstk_inst h <= ubsan_halts.W5P.P.Driver_iface.RT_FUZZ_STACK - 1024.
Proof. intros []; stk. Qed.

Lemma fcstk_inst_fit : 0 <= fcstk_inst <= ubsan_halts.W5P.P.Driver_iface.RT_FUZZ_STACK - 1024.
Proof. stk. Qed.

Lemma icstk_inst_fit : 0 <= icstk_inst <= ubsan_halts.W5P.P.Driver_iface.RT_FUZZ_STACK - 1024.
Proof. stk. Qed.

(** **            RtM3InstZ budgets, with zstk_inst written out (memset: any ms with 0 <= ms <= Z_DEFLATEINIT_STACK) *)
Lemma fcstk_inst_FCSTK : 4144 <= fcstk_inst.
Proof. stk. Qed.

Lemma inst_HRI : forall ms, 0 <= ms <= ubsan_halts.W5P.P.Zlib_iface.Z_DEFLATEINIT_STACK ->
  0 <= ms /\ 0 <= ubsan_halts.W5P.P.Zlib_iface.Z_DEFLATEINIT_STACK /\ 0 <=
    ubsan_halts.W5P.P.Zlib_iface.Z_INFLATEINIT_STACK /\ 0 <= cstk_inst RtM2Defs.RCMalloc
  /\ 48 + ms <= hstk_inst RtM2MemDefs.HRunInit /\ 48 + ubsan_halts.W5P.P.Zlib_iface.Z_DEFLATEINIT_STACK <= hstk_inst
    RtM2MemDefs.HRunInit
  /\ 48 + ubsan_halts.W5P.P.Zlib_iface.Z_INFLATEINIT_STACK <= hstk_inst RtM2MemDefs.HRunInit
  /\ 48 + cstk_inst RtM2Defs.RCMalloc <= hstk_inst RtM2MemDefs.HRunInit.
Proof. intros ms Hms. stk. Qed.

Lemma inst_HIC :
  0 <= ubsan_halts.W5P.P.Zlib_iface.Z_INFLATE_STACK /\ 0 <= cstk_inst RtM2Defs.RCMemcmp /\ 64 +
    ubsan_halts.W5P.P.Zlib_iface.Z_INFLATE_STACK <= icstk_inst
  /\ 64 + cstk_inst RtM2Defs.RCMemcmp <= icstk_inst.
Proof. stk. Qed.

Lemma inst_HDS :
  0 <= ubsan_halts.W5P.P.Zlib_iface.Z_DEFLATE_STACK /\ 0 <= icstk_inst /\ 144 +
    ubsan_halts.W5P.P.Zlib_iface.Z_DEFLATE_STACK <= hstk_inst RtM2MemDefs.HDeflateStep
  /\ 144 + icstk_inst <= hstk_inst RtM2MemDefs.HDeflateStep.
Proof. stk. Qed.

Lemma inst_HRE :
  0 <= ubsan_halts.W5P.P.Zlib_iface.Z_DEFLATEEND_STACK /\ 0 <= ubsan_halts.W5P.P.Zlib_iface.Z_INFLATEEND_STACK /\ 0 <=
    cstk_inst RtM2Defs.RCFree
  /\ 32 + ubsan_halts.W5P.P.Zlib_iface.Z_DEFLATEEND_STACK <= hstk_inst RtM2MemDefs.HRunEnd
  /\ 32 + ubsan_halts.W5P.P.Zlib_iface.Z_INFLATEEND_STACK <= hstk_inst RtM2MemDefs.HRunEnd
  /\ 32 + cstk_inst RtM2Defs.RCFree <= hstk_inst RtM2MemDefs.HRunEnd.
Proof. stk. Qed.

Lemma inst_HSD : 16 <= hstk_inst RtM2MemDefs.HStreamDone.
Proof. stk. Qed.

Lemma inst_CSTK_MALLOC : ubsan_halts.W5P.MallocP.RMalloc_iface.RMALLOC_STACK <= cstk_inst RtM2Defs.RCMalloc.
Proof. stk. Qed.

Lemma inst_CSTK_FREE : ubsan_halts.W5P.MallocP.RMalloc_iface.RFREE_STACK <= cstk_inst RtM2Defs.RCFree.
Proof. stk. Qed.

(** r2:            HICF (NEW in RtM3InstZ at        with icf_z): the file read sits inside the inflate call stack *)
Lemma inst_HICF : 0 <= fcstk_inst /\ 64 + fcstk_inst <= icstk_inst.
Proof. stk. Qed.

(** ** unit-d RtCalleeClosed CSTK / CSTKU at 1.4: [14] stated by NAME (c2fam's two 1.4 constants) *)
Lemma inst_CSTK : cstk_inst RtM2Defs.RCCompress2 = P.Zc_iface.ZC_WRAP_STACK.
Proof. reflexivity. Qed.

Lemma inst_CSTKU : cstk_inst RtM2Defs.RCUncompress2 = P.Zc_iface.ZC_U2W_STACK.
Proof. reflexivity. Qed.

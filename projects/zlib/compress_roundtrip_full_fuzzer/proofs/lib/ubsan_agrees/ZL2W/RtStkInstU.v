(* zlib 1.4 (                  , DEV draft r0): plain 1.4 RtStkInst's [14] edit (                  ) at U: uncompress2 is
   a 48-byte wrapper over uncompress2_z, so RCUncompress2 => 48 + (176 + Z_INFLATE_STACK) (U Zc_iface's ZC_U2W_STACK,
   by value: this file does not import Zc_iface). RCCompress2 stays 176 + Z_INFLATE_STACK (plain names it
   ZC_WRAP_STACK, the same value). The fits below are re-checked by the same `stk` lia. *)
(** * ZL2W.RtStkInstU — the UBSan round-trip instance's callee stacks (       ,           ; the UBSan twin of
                    's RtStkInst).  NEW.

    Each stack is at least what its callee contract needs (W5U/U/Zlib_iface's Z_*_STACK, W5U/MallocU's RMALLOC_STACK
    / RFREE_STACK, and for compress2 / uncompress2 plain's 176 + Z_INFLATE_STACK, to be checked against        's
    UBSan RtCallee* twins when they state their stack) plus the harness function's own frame; the UBSan deflate_step
    frame is 160 (RtM2UDStep's HDS), plain's 144.  All fit the DRAFT top's bound RT_FUZZ_STACK_U - 960
    (ZL2W/RtTopUStmt, provisional).  Every budget premise of RtM3UInstZ.m3u_inst_z (FCSTK, HRI, HIC, HDS, HRE, HSD,
    CSTK_MALLOC, CSTK_FREE, HICF) is a lemma here, with the zlib callee stacks as RtM3UInstZ.zstk_instU gives them. *)

From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtM2UDefs RtM2UMemDefs RtTopUStmt RtM3UInstZ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMalloc_iface.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module ZLIu := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface expanded *)
(* kitfix4 alias stage: Module RMIu := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMalloc_iface expanded *)

(** ** the constants *)
Definition icstk_instU : Z := 64 + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.Z_INFLATE_STACK.

Definition cstk_instU (k : RtM2UDefs.rt_callee) : Z :=
  match k with
  | RtM2UDefs.RCMalloc => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMalloc_iface.RMALLOC_STACK
  | RtM2UDefs.RCFree => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMalloc_iface.RFREE_STACK
  | RtM2UDefs.RCBound => 0
  | RtM2UDefs.RCCompress2 => 176 + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.Z_INFLATE_STACK
  | RtM2UDefs.RCUncompress2 => 48 + (176 + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.Z_INFLATE_STACK)   (* [14] 1.3.1: 176 + Z_INFLATE_STACK; = U Zc_iface's ZC_U2W_STACK *)
  | RtM2UDefs.RCMemcmp => 0
  end.

Definition hstk_instU (h : RtM2UMemDefs.rt_hcallee) : Z :=
  match h with
  | RtM2UMemDefs.HRunInit => 48 + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.Z_DEFLATEINIT_STACK
  | RtM2UMemDefs.HDeflateStep => 160 + icstk_instU
  | RtM2UMemDefs.HStreamDone => 16
  | RtM2UMemDefs.HRunEnd => 32 + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.Z_DEFLATEEND_STACK
  end.

(** the file callees' budget: getcwd's one-page       (4144 bytes below the caller's sp) is the largest (ZL2L/RtFileCU FSTK_GETCWD, as plain) *)
Definition fcstk_instU : Z := 4144.

Local Ltac stk := cbv [icstk_instU cstk_instU hstk_instU fcstk_instU OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.Z_DEFLATE_STACK OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.Z_DEFLATEINIT_STACK
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.Z_DEFLATEEND_STACK OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.Z_INFLATEINIT_STACK OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.Z_INFLATE_STACK OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.Z_INFLATEEND_STACK OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMalloc_iface.RMALLOC_STACK
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMalloc_iface.RFREE_STACK RtTopUStmt.RT_FUZZ_STACK_U RtM3UInstZ.zstk_instU] in *; lia.

(** ** the fit in the DRAFT top's fuzz call budget *)
Lemma cstk_instU_fit : forall k, 0 <= cstk_instU k <= RtTopUStmt.RT_FUZZ_STACK_U - 1072.
Proof. intros []; stk. Qed.
Lemma hstk_instU_fit : forall h, 0 <= hstk_instU h <= RtTopUStmt.RT_FUZZ_STACK_U - 1072.
Proof. intros []; stk. Qed.
Lemma fcstk_instU_fit : 0 <= fcstk_instU <= RtTopUStmt.RT_FUZZ_STACK_U - 1072.
Proof. stk. Qed.
Lemma icstk_instU_fit : 0 <= icstk_instU <= RtTopUStmt.RT_FUZZ_STACK_U - 1072.
Proof. stk. Qed.

(** ** RtM3UInstZ's budgets *)
Lemma instU_FCSTK : 4144 <= fcstk_instU.
Proof. stk. Qed.

Lemma instU_HRI :
  0 <= RtM3UInstZ.zstk_instU RtM2UZDefs.ZMemset /\ 0 <= RtM3UInstZ.zstk_instU RtM2UZDefs.ZDInit
  /\ 0 <= RtM3UInstZ.zstk_instU RtM2UZDefs.ZIInit /\ 0 <= cstk_instU RtM2UDefs.RCMalloc
  /\ 48 + RtM3UInstZ.zstk_instU RtM2UZDefs.ZMemset <= hstk_instU RtM2UMemDefs.HRunInit
  /\ 48 + RtM3UInstZ.zstk_instU RtM2UZDefs.ZDInit <= hstk_instU RtM2UMemDefs.HRunInit
  /\ 48 + RtM3UInstZ.zstk_instU RtM2UZDefs.ZIInit <= hstk_instU RtM2UMemDefs.HRunInit
  /\ 48 + cstk_instU RtM2UDefs.RCMalloc <= hstk_instU RtM2UMemDefs.HRunInit.
Proof. stk. Qed.

Lemma instU_HIC :
  0 <= RtM3UInstZ.zstk_instU RtM2UZDefs.ZInflate /\ 0 <= cstk_instU RtM2UDefs.RCMemcmp
  /\ 64 + RtM3UInstZ.zstk_instU RtM2UZDefs.ZInflate <= icstk_instU /\ 64 + cstk_instU RtM2UDefs.RCMemcmp <= icstk_instU.
Proof. stk. Qed.

Lemma instU_HDS :
  0 <= RtM3UInstZ.zstk_instU RtM2UZDefs.ZDeflate /\ 0 <= icstk_instU
  /\ 160 + RtM3UInstZ.zstk_instU RtM2UZDefs.ZDeflate <= hstk_instU RtM2UMemDefs.HDeflateStep
  /\ 160 + icstk_instU <= hstk_instU RtM2UMemDefs.HDeflateStep.
Proof. stk. Qed.

Lemma instU_HRE :
  0 <= RtM3UInstZ.zstk_instU RtM2UZDefs.ZDEnd /\ 0 <= RtM3UInstZ.zstk_instU RtM2UZDefs.ZIEnd
  /\ 0 <= cstk_instU RtM2UDefs.RCFree
  /\ 32 + RtM3UInstZ.zstk_instU RtM2UZDefs.ZDEnd <= hstk_instU RtM2UMemDefs.HRunEnd
  /\ 32 + RtM3UInstZ.zstk_instU RtM2UZDefs.ZIEnd <= hstk_instU RtM2UMemDefs.HRunEnd
  /\ 32 + cstk_instU RtM2UDefs.RCFree <= hstk_instU RtM2UMemDefs.HRunEnd.
Proof. stk. Qed.

Lemma instU_HSD : 0 <= hstk_instU RtM2UMemDefs.HStreamDone.
Proof. stk. Qed.

Lemma instU_CSTK_MALLOC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMalloc_iface.RMALLOC_STACK <= cstk_instU RtM2UDefs.RCMalloc.
Proof. stk. Qed.

Lemma instU_CSTK_FREE : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMalloc_iface.RFREE_STACK <= cstk_instU RtM2UDefs.RCFree.
Proof. stk. Qed.

Lemma instU_HICF : 0 <= fcstk_instU /\ 64 + fcstk_instU <= icstk_instU.
Proof. stk. Qed.

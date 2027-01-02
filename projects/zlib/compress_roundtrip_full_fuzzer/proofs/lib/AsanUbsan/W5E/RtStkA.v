(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5E.RtStkA —                    (          s2 /        s2 /        s1: the B export spec, the B stacks).  NEW.

    The B twin of g-residue's             the ASan round trip's stack budgets at B as CONSTANTS, with the SAME
    identifiers (zstkA, cstkA, fcstkA, fsstkA, icstkA, hstkA; "A" = ASan, as in W5E RtbArA), so a B text writes
    [Module STK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtStkA] and [STK.cstkA] where
      its A twin wrote W5D's.

    What differs from A, and only this:
    - the constants are B's (W5B/A RT_iface / Zlib_iface / Zc_iface / Z_defl_iface; equal to A's by value:
      RT_STACK        , ZA_STACK        , ZHC_WRAP_STACK 0x1000 + ZA_STACK, ZA_DEFL_STACK 2048 + RT_STACK);
    - the harness budgets are built from B's own walk frames, inlined (RtM2RunInitJKB 64, RtM2DStepJKB /
      DStepFJKB 272 (A: 288), RtM2IcWJKB / IcFJKB 112, RtM2RunEndJKB 32, RtM2RunJKB 16), not via ZL2W/RtStkInstA;
    - the slot bounds are B's: RtM3DefsJKB states the callee stacks below [sp - 1696] (A: [sp - 1632]), the whole-file
      callees with rt_xmalloc's 16 bytes more ([lo + 16 + cstk k]); here at the window LOFIT_B :=         (A's
      W5D/DrvTRunA1.LOFIT by value; not Required, so this text reads no A runtime file).
    The B premises it closes (each by [exact], at the cutters' names):
      unit-d's WholeBX NW_MSTK / NW_FSTK / NW_C2STK / NW_U2STK / NW_CMSTK  -> MSTK_B / FSTK_B / C2STK_B / U2STK_B / CMSTK_B
            's MemBX NL_HDS / NL_HSD / NL_FSSTK                          -> HDS_B / HSD_A / HFS_B
             's RtPlanChainBX HFS                                         -> HFS_B
             's FileBX NL_MCPSTK                                          -> MCPSTK_B
      the B JK walks' HRI / HIC (IcW) / HIC (IcF, fstk := fun _ => fcstkA) / HRE / HSD -> HRI_A / HIC_A / HICF_A / HRE_A
        / HSD_A (the frames are A's there), HDS -> HDS_B. *)

From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  Core.ZL2W.RtM2ZDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.Zc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Open Scope Z_scope.


(** ** the callee stacks (A's, at B's constants) *)
Definition zstkA (f : rt_zcallee) : Z :=
  match f with
  | ZDInit => W5B.A.Zlib_iface.ZA_STACK
  | ZDeflate => W5B.A.Z_defl_iface.ZA_DEFL_STACK
  | ZDEnd => W5B.A.Zlib_iface.ZA_STACK
  | ZIInit => 256 + AsanUbsan.W5B.A.RT_iface.RT_STACK   (* ASan 1.4 (            ): inflateInit2_ 112 + inflateReset 144
    (1.3.1: 96 + 64 = 160) *)
  | ZInflate => W5B.A.Zlib_iface.ZA_STACK
  | ZIEnd => 64 + AsanUbsan.W5B.A.RT_iface.RT_STACK
  | ZMemset => AsanUbsan.W5B.A.RT_iface.RT_STACK
  end.

Definition cstkA (k : rt_callee) : Z :=
  match k with
  | RCMalloc => AsanUbsan.W5B.A.RT_iface.RT_STACK
  | RCFree => AsanUbsan.W5B.A.RT_iface.RT_STACK
  | RCBound => 0
  | RCCompress2 => W5B.A.Zc_iface.ZHC_WRAP_STACK
  | RCUncompress2 => W5B.A.Zc_iface.ZHC_WRAP_STACK
  | RCMemcmp => AsanUbsan.W5B.A.RT_iface.RT_STACK
  end.

Definition fcstkA : Z := 112 + AsanUbsan.W5B.A.RT_iface.RT_STACK.
Definition fsstkA : Z := AsanUbsan.W5B.A.RT_iface.RT_STACK.

(** ** the harness budgets at B's walk frames *)
Definition icstkA : Z := 112 + Z.max (Z.max (zstkA ZInflate) (cstkA RCMemcmp)) fcstkA.
Definition hstkA (h : rt_hcallee) : Z :=
  match h with
  | HRunInit => 64 + Z.max (Z.max (zstkA ZMemset) (zstkA ZDInit)) (Z.max (zstkA ZIInit) (cstkA RCMalloc))
  | HDeflateStep => 272 + Z.max (zstkA ZDeflate) icstkA
  | HStreamDone => 16
  | HRunEnd => 32 + Z.max (Z.max (zstkA ZDEnd) (zstkA ZIEnd)) (cstkA RCFree)
  end.

(** the stack window the slot bounds are read against (A: W5D/DrvTRunA1.LOFIT, by value) *)
Definition LOFIT_B : Z := (symaddr (Symbols.AsanUbsan.s__ZN11__sanitizerL26internal_alloc_placeholderE + 0x34b80)).

Local Ltac stkc := cbv [hstkA icstkA zstkA cstkA fcstkA fsstkA LOFIT_B W5B.A.Zlib_iface.ZA_STACK
  AsanUbsan.W5B.A.RT_iface.RT_STACK W5B.A.Zc_iface.ZHC_WRAP_STACK
  W5B.A.Z_defl_iface.ZA_DEFL_STACK] in *; lia.

(** ** the B slots: below [sp - 1696], the whole-file callees 16 bytes more (RtM3DefsJKB's m3B_stmtJK) *)
Lemma CSTK_B : forall k, 0 <= cstkA k /\ 16 + cstkA k <= LOFIT_B - 1856.
Proof. intros []; stkc. Qed.

Lemma HSTK_B : forall h, 0 <= hstkA h /\ hstkA h <= LOFIT_B - 1856.
Proof. intros []; stkc. Qed.

Lemma FCSTK_B : 0 <= fcstkA /\ fcstkA <= LOFIT_B - 1856.
Proof. stkc. Qed.

Lemma FSSTK_B : 0 <= fsstkA /\ fsstkA <= LOFIT_B - 1856.
Proof. stkc. Qed.

(** ** the B AX texts' ZSTK premises at zstkA *)
Lemma ZSTK_dinitA : W5B.A.Zlib_iface.ZA_STACK <= zstkA ZDInit.
Proof. stkc. Qed.
Lemma ZSTK_deflA : W5B.A.Z_defl_iface.ZA_DEFL_STACK <= zstkA ZDeflate.
Proof. exact (Z.le_refl _). Qed.
Lemma ZSTK_dendA : W5B.A.Zlib_iface.ZA_STACK <= zstkA ZDEnd.
Proof. stkc. Qed.
Lemma ZSTK_iinitA : 256 + AsanUbsan.W5B.A.RT_iface.RT_STACK <= zstkA ZIInit.
Proof. stkc. Qed.
Lemma ZSTK_inflA : W5B.A.Zlib_iface.ZA_STACK <= zstkA ZInflate.
Proof. stkc. Qed.
Lemma ZSTK_iendA : 64 + AsanUbsan.W5B.A.RT_iface.RT_STACK <= zstkA ZIEnd.
Proof. stkc. Qed.

(** ** the B JK walks' budget premises (frames as at A, except deflate_step: 272) *)
Lemma HRI_A : 0 <= zstkA ZMemset /\ 0 <= zstkA ZDInit /\ 0 <= zstkA ZIInit /\ 0 <= cstkA RCMalloc
  /\ 64 + zstkA ZMemset <= hstkA HRunInit /\ 64 + zstkA ZDInit <= hstkA HRunInit
  /\ 64 + zstkA ZIInit <= hstkA HRunInit /\ 64 + cstkA RCMalloc <= hstkA HRunInit.
Proof. stkc. Qed.

Lemma HIC_A : 0 <= zstkA ZInflate /\ 0 <= cstkA RCMemcmp /\ 112 + zstkA ZInflate <= icstkA
  /\ 112 + cstkA RCMemcmp <= icstkA.
Proof. stkc. Qed.

Lemma HICF_A : 0 <= fcstkA /\ 112 + fcstkA <= icstkA.
Proof. stkc. Qed.

Lemma HDS_B : 0 <= zstkA ZDeflate /\ 0 <= icstkA /\ 272 + zstkA ZDeflate <= hstkA HDeflateStep
  /\ 272 + icstkA <= hstkA HDeflateStep.
Proof. stkc. Qed.

Lemma HRE_A : 0 <= zstkA ZDEnd /\ 0 <= zstkA ZIEnd /\ 0 <= cstkA RCFree
  /\ 32 + zstkA ZDEnd <= hstkA HRunEnd /\ 32 + zstkA ZIEnd <= hstkA HRunEnd /\ 32 + cstkA RCFree <= hstkA HRunEnd.
Proof. stkc. Qed.

Lemma HSD_A : 16 <= hstkA HStreamDone.
Proof. stkc. Qed.

Lemma FCSTK112_A : 112 <= fcstkA.
Proof. stkc. Qed.

(** ** the fake-stack frame room (RtFsmKBX / RtFsfreeKBX;        's HFS,       's NL_FSSTK) *)
Lemma HFS_B : 208 <= fsstkA.
Proof. stkc. Qed.

(** ** unit-d's WholeBX callee depths (NW_MSTK .. NW_CMSTK); compress2's is RtC2JSB.ZC2J_STACK := ZHC_WRAP_STACK *)
Lemma MSTK_B : AsanUbsan.W5B.A.RT_iface.RT_STACK <= cstkA RCMalloc.
Proof. stkc. Qed.
Lemma FSTK_B : AsanUbsan.W5B.A.RT_iface.RT_STACK <= cstkA RCFree.
Proof. stkc. Qed.
Lemma C2STK_B : W5B.A.Zc_iface.ZHC_WRAP_STACK <= cstkA RCCompress2.
Proof. exact (Z.le_refl _). Qed.
Lemma U2STK_B : W5B.A.Zc_iface.ZHC_WRAP_STACK <= cstkA RCUncompress2.
Proof. exact (Z.le_refl _). Qed.
Lemma CMSTK_B : 4640 <= cstkA RCMemcmp.
Proof. stkc. Qed.

(** **        's FileBX: memcpy's depth in the streaming-file stack (NL_MCPSTK) *)
Lemma MCPSTK_B : 2224 <= fcstkA.
Proof. stkc. Qed.

(** the compress2 / uncompress2 budgets are the ASan wrapper stack by value (as at A) *)
Lemma CSTK_C2_A : cstkA RCCompress2 = W5B.A.Zc_iface.ZHC_WRAP_STACK.
Proof. reflexivity. Qed.
Lemma CSTK_U2_A : cstkA RCUncompress2 = W5B.A.Zc_iface.ZHC_WRAP_STACK.
Proof. reflexivity. Qed.

(** * W5D.RtStkA — g-residue            (          s4: row 1's CSTK .. FSSTK).  NEW.

    The ASan round trip's stack budgets as CONSTANTS, and the four A5InstA slots at them:
      CSTK  : forall k, 0 <= cstk k <= LOFIT - 1632     (here CSTK_A, at cstk := cstkA)
      HSTK  : forall h, 0 <= hstk h <= LOFIT - 1632     (HSTK_A, at hstk := hstkA)
      FCSTK : 0 <= fcstk <= LOFIT - 1632                (FCSTK_A, at fcstk := fcstkA)
      FSSTK : 0 <= fsstk <= LOFIT - 1632                (FSSTK_A, at fsstk := fsstkA)
    LOFIT - 1632 =         - 1632 = 1,046,880.

    The harness budgets reuse the shape of g-residue's ZL2W/RtStkInstA (11-08, b0c2e1b5): hstkA := hstk_instA and
    icstkA := icstk_instA at the callee stacks below, so the ASan JK walks' own frames (run_init 64, deflate_step 288,
    inflate_call 112, run_end 32, stream_done 16) are taken as written there.  The callee stacks, each at least the
    need its producer states today:
      - the zlib calls [zstkA]: dinit / dend / inflate ZA_STACK (=        , the AX texts' ZSTK); deflate exactly
                      's RtDeflAXJK ZSTK, ZA_DEFL_STACK = 2048 + RT_STACK (r2,           s2); iinit 256 + RT_STACK
        (ASan 1.4,                          ZL2W/RtIinitJ 1.4's frames, 112 + 144; 1.3.1 had 160) and
        iend 64 + RT_STACK (exactly the AX texts' ZSTK); memset RT_STACK (an ASan runtime call);
      - the libc / allocator calls [cstkA]: malloc / free / memcmp RT_STACK (ASan runtime calls), bound 0 (a leaf, as
        on the plain side), compress2 / uncompress2 ZHC_WRAP_STACK (W5A/A/Zc_iface, = 0x1000 + ZA_STACK, the ASan
        twin of the plain ZC_WRAP_STACK that RtStkInst's CSTK / CSTKU fix by value);
      - the streaming-file calls [fcstkA] 112 + RT_STACK, and the fake-stack runtime calls (fsm / fsfree / shclr)
        [fsstkA] RT_STACK.
    The callee proofs that do not exist yet at ASan (the JK malloc / free / memcmp / compress2 / uncompress2 / fs*
    specs) must take these budgets; each is generous against its plain twin's need.  The ZSTK / HRI / HIC / HDS /
    HRE / HSD lemmas below are the budget premises of the AX texts and of the JK walks (RtM2RunInitJK, RtM2IcWJK /
    IcFJK, RtM2DStepJK / DStepFJK, RtM2RunEndJK, RtM2RunJK), stated at these constants. *)

From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtM2Defs RtM2MemDefs RtM2ZDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtStkInstA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zc_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.Z_defl_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvTRunA1.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface expanded *)
(* kitfix4 alias stage: Module ZI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface expanded *)
(* kitfix4 alias stage: Module ZC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zc_iface expanded *)
(* kitfix4 alias stage: Module ZDI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.Z_defl_iface expanded *)
(* kitfix4 alias stage: Module DT1 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvTRunA1 expanded *)
(* kitfix4 alias stage: Module SIA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInstA expanded *)

(** ** the callee stacks *)
Definition zstkA (f : rt_zcallee) : Z :=
  match f with
  | ZDInit => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.ZA_STACK
  | ZDeflate => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.Z_defl_iface.ZA_DEFL_STACK
  | ZDEnd => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.ZA_STACK
  | ZIInit => 256 + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.RT_STACK   (* ASan 1.4 (            ): inflateInit2_ 112 + inflateReset 144 (1.3.1: 96 + 64 = 160) *)
  | ZInflate => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.ZA_STACK
  | ZIEnd => 64 + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.RT_STACK
  | ZMemset => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.RT_STACK
  end.

Definition cstkA (k : rt_callee) : Z :=
  match k with
  | RCMalloc => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.RT_STACK
  | RCFree => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.RT_STACK
  | RCBound => 0
  | RCCompress2 => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zc_iface.ZHC_WRAP_STACK
  | RCUncompress2 => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zc_iface.ZHC_WRAP_STACK
  | RCMemcmp => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.RT_STACK
  end.

Definition fcstkA : Z := 112 + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.RT_STACK.
Definition fsstkA : Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.RT_STACK.

(** ** the harness budgets: RtStkInstA's shape at these callee stacks *)
Definition icstkA : Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInstA.icstk_instA zstkA cstkA fcstkA.
Definition hstkA (h : rt_hcallee) : Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInstA.hstk_instA zstkA cstkA fcstkA h.

Local Ltac stkc := cbv [hstkA icstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInstA.hstk_instA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInstA.icstk_instA zstkA cstkA fcstkA fsstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.ZA_STACK
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.RT_STACK OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zc_iface.ZHC_WRAP_STACK OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.Z_defl_iface.ZA_DEFL_STACK OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvTRunA1.LOFIT] in *; lia.

(** ** the four A5InstA slots *)
Lemma CSTK_A : forall k, 0 <= cstkA k <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvTRunA1.LOFIT - 1792.
Proof. intros []; stkc. Qed.

Lemma HSTK_A : forall h, 0 <= hstkA h <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvTRunA1.LOFIT - 1792.
Proof. intros []; stkc. Qed.

Lemma FCSTK_A : 0 <= fcstkA <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvTRunA1.LOFIT - 1792.
Proof. stkc. Qed.

Lemma FSSTK_A : 0 <= fsstkA <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvTRunA1.LOFIT - 1792.
Proof. stkc. Qed.

(** ** the AX texts' and               's ZSTK premises at zstkA (the deflate row by reflexivity,           s2) *)
Lemma ZSTK_dinitA : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.ZA_STACK <= zstkA ZDInit.
Proof. stkc. Qed.
Lemma ZSTK_deflA : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.Z_defl_iface.ZA_DEFL_STACK <= zstkA ZDeflate.
Proof. exact (Z.le_refl _). Qed.
Lemma ZSTK_dendA : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.ZA_STACK <= zstkA ZDEnd.
Proof. stkc. Qed.
Lemma ZSTK_iinitA : 256 + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.RT_STACK <= zstkA ZIInit.
Proof. stkc. Qed.
Lemma ZSTK_inflA : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.ZA_STACK <= zstkA ZInflate.
Proof. stkc. Qed.
Lemma ZSTK_iendA : 64 + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.RT_STACK <= zstkA ZIEnd.
Proof. stkc. Qed.

(** ** the JK walks' budget premises at these constants *)
Lemma HRI_A : 0 <= zstkA ZMemset /\ 0 <= zstkA ZDInit /\ 0 <= zstkA ZIInit /\ 0 <= cstkA RCMalloc
  /\ 64 + zstkA ZMemset <= hstkA HRunInit /\ 64 + zstkA ZDInit <= hstkA HRunInit
  /\ 64 + zstkA ZIInit <= hstkA HRunInit /\ 64 + cstkA RCMalloc <= hstkA HRunInit.
Proof. stkc. Qed.

Lemma HIC_A : 0 <= zstkA ZInflate /\ 0 <= cstkA RCMemcmp /\ 112 + zstkA ZInflate <= icstkA
  /\ 112 + cstkA RCMemcmp <= icstkA.
Proof. stkc. Qed.

Lemma HICF_A : 0 <= fcstkA /\ 112 + fcstkA <= icstkA.
Proof. stkc. Qed.

Lemma HDS_A : 0 <= zstkA ZDeflate /\ 0 <= icstkA /\ 288 + zstkA ZDeflate <= hstkA HDeflateStep
  /\ 288 + icstkA <= hstkA HDeflateStep.
Proof. stkc. Qed.

Lemma HRE_A : 0 <= zstkA ZDEnd /\ 0 <= zstkA ZIEnd /\ 0 <= cstkA RCFree
  /\ 32 + zstkA ZDEnd <= hstkA HRunEnd /\ 32 + zstkA ZIEnd <= hstkA HRunEnd /\ 32 + cstkA RCFree <= hstkA HRunEnd.
Proof. stkc. Qed.

Lemma HSD_A : 16 <= hstkA HStreamDone.
Proof. stkc. Qed.

Lemma FCSTK112_A : 112 <= fcstkA.
Proof. stkc. Qed.

(** the compress2 / uncompress2 budgets are the ASan wrapper stack by value (as RtStkInst's inst_CSTK / CSTKU) *)
Lemma CSTK_C2_A : cstkA RCCompress2 = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zc_iface.ZHC_WRAP_STACK.
Proof. reflexivity. Qed.
Lemma CSTK_U2_A : cstkA RCUncompress2 = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zc_iface.ZHC_WRAP_STACK.
Proof. reflexivity. Qed.

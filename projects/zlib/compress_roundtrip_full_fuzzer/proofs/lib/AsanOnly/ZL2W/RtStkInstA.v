(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtStkInstA — g-residue            (          s1: the ASan stack budgets).  NEW.

    The ASan twin of               's RtStkInst (KC row         ): the round trip's ASan harness functions' stack
    budgets, built from the walks' own frames and their callees' stacks, and every budget premise of the ASan
    instance assembly (RtM3InstA: HRI, HICW, HICF, HDS, HRE, HSD) as a lemma.

    The own frames are the ASan walks': run_init 64 (RtM2RunInitA), deflate_step 288 (RtM2DStepA / DStepFA),
    inflate_call 112 (RtM2IcWA / IcFA), run_end 32 (RtM2RunEndA), stream_done 16 (RtM2RunA).  The CALLEE stacks (the
    zlib calls [zstk], the libc / allocator calls [cstk], the streaming-file calls [fcstk]) are parameters here: on
    the plain side they are proved constants (W5P Zlib_iface Z_*_STACK, RMalloc_iface), on the ASan side they come
    with             's carry (live's gzio ASan trees name theirs: ZA_*_STACK over RT_STACK =        ).  When the
    carry fixes them, one substitution closes this file.  [stk_capA] bounds every budget, for the driver's fit. *)

From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  Core.ZL2W.RtM2ZDefs.
Local Open Scope Z_scope.

Section StkA.
Variable zstk : rt_zcallee -> Z.
Variable cstk : rt_callee -> Z.
Variable fcstk : Z.
Hypothesis ZS0 : forall f, 0 <= zstk f.
Hypothesis CS0 : forall k, 0 <= cstk k.
Hypothesis FC0 : 0 <= fcstk.

(** ** the budgets *)
Definition icstk_instA : Z := 112 + Z.max (Z.max (zstk ZInflate) (cstk RCMemcmp)) fcstk.

Definition hstk_instA (h : rt_hcallee) : Z :=
  match h with
  | HRunInit => 64 + Z.max (Z.max (zstk ZMemset) (zstk ZDInit)) (Z.max (zstk ZIInit) (cstk RCMalloc))
  | HDeflateStep => 288 + Z.max (zstk ZDeflate) icstk_instA
  | HStreamDone => 16
  | HRunEnd => 32 + Z.max (Z.max (zstk ZDEnd) (zstk ZIEnd)) (cstk RCFree)
  end.

Local Ltac stkA :=
  cbv [hstk_instA icstk_instA] in *;
  repeat match goal with
         | |- context [zstk ?f] => let H := fresh in pose proof (ZS0 f) as H; generalize dependent (zstk f)
         | |- context [cstk ?k] => let H := fresh in pose proof (CS0 k) as H; generalize dependent (cstk k)
         end;
  intros; lia.

(** ** RtM3InstA's budget premises *)
Lemma instA_HRI : 0 <= zstk ZMemset /\ 0 <= zstk ZDInit /\ 0 <= zstk ZIInit /\ 0 <= cstk RCMalloc
  /\ 64 + zstk ZMemset <= hstk_instA HRunInit /\ 64 + zstk ZDInit <= hstk_instA HRunInit
  /\ 64 + zstk ZIInit <= hstk_instA HRunInit /\ 64 + cstk RCMalloc <= hstk_instA HRunInit.
Proof. stkA. Qed.

Lemma instA_HICW : 0 <= zstk ZInflate /\ 0 <= cstk RCMemcmp /\ 112 + zstk ZInflate <= icstk_instA
  /\ 112 + cstk RCMemcmp <= icstk_instA.
Proof. stkA. Qed.

Lemma instA_HICF : 0 <= zstk ZInflate /\ 0 <= cstk RCMemcmp /\ 0 <= fcstk
  /\ 112 + zstk ZInflate <= icstk_instA /\ 112 + cstk RCMemcmp <= icstk_instA /\ 112 + fcstk <= icstk_instA.
Proof. stkA. Qed.

Lemma instA_HDS : 0 <= zstk ZDeflate /\ 0 <= icstk_instA /\ 288 + zstk ZDeflate <= hstk_instA HDeflateStep
  /\ 288 + icstk_instA <= hstk_instA HDeflateStep.
Proof. stkA. Qed.

Lemma instA_HRE : 0 <= zstk ZDEnd /\ 0 <= zstk ZIEnd /\ 0 <= cstk RCFree
  /\ 32 + zstk ZDEnd <= hstk_instA HRunEnd /\ 32 + zstk ZIEnd <= hstk_instA HRunEnd
  /\ 32 + cstk RCFree <= hstk_instA HRunEnd.
Proof. stkA. Qed.

Lemma instA_HSD : 16 <= hstk_instA HStreamDone.
Proof. cbv [hstk_instA]. lia. Qed.

(** ** the cap: every budget is at most the callee stacks' SUM plus 512, a bound linear in them (a max over all
    fourteen made lia split 2^14 ways: stk1 overflowed after 552 s), for the fit at the driver's call *)
Definition stk_capA : Z :=
  512 + (zstk ZDInit + zstk ZDeflate + zstk ZDEnd + zstk ZIInit + zstk ZInflate + zstk ZIEnd + zstk ZMemset)
  + (cstk RCMalloc + cstk RCFree + cstk RCBound + cstk RCCompress2 + cstk RCUncompress2 + cstk RCMemcmp) + fcstk.

Local Ltac capA :=
  cbv [stk_capA] in *;
  pose proof (ZS0 ZDInit); pose proof (ZS0 ZDeflate); pose proof (ZS0 ZDEnd); pose proof (ZS0 ZIInit);
  pose proof (ZS0 ZInflate); pose proof (ZS0 ZIEnd); pose proof (ZS0 ZMemset);
  pose proof (CS0 RCMalloc); pose proof (CS0 RCFree); pose proof (CS0 RCBound); pose proof (CS0 RCCompress2);
  pose proof (CS0 RCUncompress2); pose proof (CS0 RCMemcmp); lia.

Lemma icstk_instA_cap : 0 <= icstk_instA <= stk_capA - 288.
Proof. cbv [icstk_instA]. capA. Qed.

Lemma hstk_instA_cap : forall h, 0 <= hstk_instA h <= stk_capA.
Proof.
  intros []; cbv [hstk_instA]; [capA| | capA| capA].
  pose proof icstk_instA_cap as I. capA.
Qed.

Lemma cstk_cap : forall k, 0 <= cstk k <= stk_capA.
Proof. intros []; capA. Qed.

Lemma fcstk_cap : 0 <= fcstk <= stk_capA.
Proof. capA. Qed.
End StkA.

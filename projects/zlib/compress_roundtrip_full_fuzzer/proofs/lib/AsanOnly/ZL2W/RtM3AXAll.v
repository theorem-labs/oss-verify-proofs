(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM3AXAll — the M3-at-AX assembly's final wiring, r4: NO Module aliases (       ,           ;           s2,
                s4b (a)).  NEW.
    [m3AX_all]: RtM3AXJK.m3AXJK (text 1) with its four K cuts filled by RtPlanChainAX.plan_chainAX (text 2),
    RtM2WholeAX.m2_wholeAX (text 3), RtM2MemAX.m2_memAX (text 4, g-residue         ) and RtM2FileAX.m2_fileAX (text 5
    r2,                      ). Its type is [@RtM3AXJK.M3_T CE__ AR__ LAY rt_cstatic step nexit silent MR cu u2win] over
    the named premises: by delta, word for word RtFuzzJAX's M3 at the RTBA instance.
    Why r4: a Module alias of a library copies that library into the .vo (measured: [Module X := RtM3AXJK] alone makes
    a 94 MB .vo against 12 KB without it), and r1 - r3 aliased all five texts (about 0.8 - 1.6 GB of copies). Every
    name here is a full path. The binders are inferred (each from its first use; text 5's ipot / nmw / HNW / IP0 are
    ipotF / nmwF / HNWF / IP0F, text 4 has its own).
    pkg-m3ax r3 (       ; the J route,           s1): [m3AX_allJ] below, the one wired M3, with text 3's HU2J and HC2J
    both discharged through the RTCA -> RTBA J bridges (RtU2JAX.HU2J_AXC, RtC2JAX.HC2J_AXC). m3AX_all and m3AX_allU
    are r2's, unchanged. *)

From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM3AXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtPlanChainAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM2WholeAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM2MemAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM2FileAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtU2JAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtC2JAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_infl_defs_tac.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Z_infl_defs_tac.slia_W5N_P_Z_infl_defs. (* slia
  pin (        applier): winner W5N/P/Z_infl_defs.v *)

Definition m3AX_all {CE__ : Ceiling} {AR__ :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}
    rt_cstatic step nexit silent MR MR_mat cu u2win
    (* text 3's *) KCS MALLCH FREECH HC2J HU2J
    (* text 4's *) MR_P MR_PC MALLC FREEC isr isown ISR_INITA ISOWN_A ISR_K ISOWN_LEN ISR_ENDA CHKM_MOVE CHKM_R
      cost_deflate cneed_deflate dpot need_icw ipot nmw DEFLATEK ICK nmx HNW HND IP0 DP0 HNMX HPOT NPOT54
    (* text 5's *) ERRNS OPNJ READJH CLSJ CHKOK need_icf ipotF nmwF ICKF HNWF IP0F IPB NPOT52 FSTATKX GETCWDKX :
    @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM3AXJK.M3_T CE__ AR__ LAY rt_cstatic step
      nexit silent MR cu u2win :=
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM3AXJK.m3AXJK CE__ AR__ LAY rt_cstatic step
    nexit silent MR MR_mat cu u2win
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtPlanChainAX.plan_chainAX CE__ AR__ LAY
      rt_cstatic step nexit silent MR
       MR_mat)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2WholeAX.m2_wholeAX CE__ AR__ LAY
      rt_cstatic step nexit silent MR MR_mat
       cu u2win KCS MALLCH FREECH HC2J HU2J)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2MemAX.m2_memAX CE__ AR__ LAY rt_cstatic
      step nexit silent MR MR_mat
       MR_P MALLC MALLCH FREEC FREECH cu u2win KCS isr isown ISR_INITA ISOWN_A ISR_K ISOWN_LEN ISR_ENDA CHKM_MOVE
       CHKM_R cost_deflate cneed_deflate dpot need_icw ipot nmw DEFLATEK ICK nmx HNW HND IP0 DP0 HNMX HPOT NPOT54)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2FileAX.m2_fileAX CE__ AR__ LAY
      rt_cstatic step nexit silent MR MR_mat
       cu u2win KCS ERRNS MR_P MR_PC MALLC MALLCH FREEC FREECH OPNJ READJH CLSJ CHKOK CHKM_MOVE need_icf ipotF nmwF ICKF
       HNWF IP0F IPB NPOT52 FSTATKX GETCWDKX).

(** r4w (          s1b): the same M3 with text 3's premise HU2J DISCHARGED by RtU2JAX.HU2J_AX, so IINITJ / IENDJ come
    from pc-inflate's ia-jd-r1 (RtU2TwinsP) and are no premise here. HU2J's place is taken by HU2J_AX's own named
    premises: the zlib rep R with RD, SM2V, INFLJW (inflate's J statement at RTBA), HCU / HUW. *)
Definition m3AX_allU {CE__ : Ceiling} {AR__ :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}
    rt_cstatic step nexit silent MR MR_mat cu u2win
    (* text 3's *) KCS MALLCH FREECH HC2J
    (* RtU2JAX's, for HU2J *) R RD SM2V INFLJW HCU HUW
    (* text 4's *) MR_P MR_PC MALLC FREEC isr isown ISR_INITA ISOWN_A ISR_K ISOWN_LEN ISR_ENDA CHKM_MOVE CHKM_R
      cost_deflate cneed_deflate dpot need_icw ipot nmw DEFLATEK ICK nmx HNW HND IP0 DP0 HNMX HPOT NPOT54
    (* text 5's *) ERRNS OPNJ READJH CLSJ CHKOK need_icf ipotF nmwF ICKF HNWF IP0F IPB NPOT52 FSTATKX GETCWDKX :
    @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM3AXJK.M3_T CE__ AR__ LAY rt_cstatic step
      nexit silent MR cu u2win :=
  @m3AX_all CE__ AR__ LAY rt_cstatic step nexit silent MR MR_mat cu u2win KCS MALLCH FREECH HC2J
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2JAX.HU2J_AX CE__ AR__ LAY step nexit
      silent MR MR_mat MR_P MALLCH FREEC
       R RD SM2V INFLJW cu u2win HCU HUW)
    MR_P MR_PC MALLC FREEC isr isown ISR_INITA ISOWN_A ISR_K ISOWN_LEN ISR_ENDA CHKM_MOVE CHKM_R
    cost_deflate cneed_deflate dpot need_icw ipot nmw DEFLATEK ICK nmx HNW HND IP0 DP0 HNMX HPOT NPOT54
    ERRNS OPNJ READJH CLSJ CHKOK need_icf ipotF nmwF ICKF HNWF IP0F IPB NPOT52 FSTATKX GETCWDKX.

(** r3 (the J route,           s1): the one wired M3. Text 3's HU2J := RtU2JAX.HU2J_AXC and HC2J := RtC2JAX.HC2J_AXC,
    each through        's RtBridgeCA (the call runs at RTCA, where the class 0 / 2 stack-malloc records are proved).
    No premise false at RTBA remains on the uncompress2 or compress2 path. Their places are taken by the cores and
    MALLOCV AT RTCA (MALLCH_CA / MALLC_CA:           's RtcaMallocJ; MALLOCV_CA: RtcaMallocV; FREEC_CA:               's),
    the rep R / RD, HCU / HUW, and DPATHG (runtime-free, the deflate path fact compress2_JA takes). *)
Definition m3AX_allJ {CE__ : Ceiling} {AR__ :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}
    rt_cstatic step nexit silent MR MR_mat cu u2win
    (* text 3's *) KCS MALLCH FREECH
    (* RtU2JAX's HU2J_AXC and RtC2JAX's HC2J_AXC *) R RD MALLCH_CA MALLC_CA FREEC_CA MALLOCV_CA DPATHG HCU HUW
    (* text 4's *) MR_P MR_PC MALLC FREEC isr isown ISR_INITA ISOWN_A ISR_K ISOWN_LEN ISR_ENDA CHKM_MOVE CHKM_R
      cost_deflate cneed_deflate dpot need_icw ipot nmw DEFLATEK ICK nmx HNW HND IP0 DP0 HNMX HPOT NPOT54
    (* text 5's *) ERRNS OPNJ READJH CLSJ CHKOK need_icf ipotF nmwF ICKF HNWF IP0F IPB NPOT52 FSTATKX GETCWDKX :
    @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM3AXJK.M3_T CE__ AR__ LAY rt_cstatic step
      nexit silent MR cu u2win :=
  @m3AX_all CE__ AR__ LAY rt_cstatic step nexit silent MR MR_mat cu u2win KCS MALLCH FREECH
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtC2JAX.HC2J_AXC CE__ AR__ LAY step nexit
      silent MR MR_mat MR_PC MALLC_CA
       FREEC_CA DPATHG cu u2win)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2JAX.HU2J_AXC CE__ AR__ LAY step nexit
      silent MR MR_mat MR_PC MALLCH_CA
       FREEC_CA MALLOCV_CA R RD cu u2win HCU HUW)
    MR_P MR_PC MALLC FREEC isr isown ISR_INITA ISOWN_A ISR_K ISOWN_LEN ISR_ENDA CHKM_MOVE CHKM_R
    cost_deflate cneed_deflate dpot need_icw ipot nmw DEFLATEK ICK nmx HNW HND IP0 DP0 HNMX HPOT NPOT54
    ERRNS OPNJ READJH CLSJ CHKOK need_icf ipotF nmwF ICKF HNWF IP0F IPB NPOT52 FSTATKX GETCWDKX.

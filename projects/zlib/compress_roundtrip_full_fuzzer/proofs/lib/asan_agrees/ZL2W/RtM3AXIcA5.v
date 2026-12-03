(** * ZL2W.RtM3AXIcA5 — the wired M3 at the A5 instance with texts 4 / 5's ICK / ICKF filled (       ,           ;
                s1: the ICK / ICKF composition at A).  NEW.
    [m3AX_A5K]: RtM3AXInst.m3AX_A5 (r3: HU2J / HC2J and every RTCA slot filled) with
      isr / isown := RtIRepAX.isrA / isownA (the AX inflate rep, as text 5 fixes it), ISR_K := RtIRepAX.isrA_keep,
      ICK  := RtIcAXInst.ICK_A5  (text 4's: ic_whole_AXJK over rta_inflate_AXJK at RTBA),
      ICKF := RtIcAXInst.ICKF_A5 (text 5's: ic_file_AXJK over the same inflate K top).
    r2 (          /       , the cap cure): ICK_A5 / ICKF_A5 fix ipot := RtIchgWinAX.ipot_win M_win and nmw := M_win (and
    close NMW3 / NMWF), so texts 4 / 5's ipot / nmw and ipotF / nmwF are passed those values here, and ICHG / ICHGF /
    NMW3 / NMWF leave the binder list. New binder: HICM (icost <= M_win; o5-r1's o4_NMW3_cneed at icostM).
    Its binders are m3AX_A5's less ICK / ICKF / isr / isown / ISR_K / ipot / nmw / ipotF / nmwF, plus icost / ICOST_OK /
    HICM (shared) and need_icw / NTIE, need_icf / NTIEF. Each is a named premise of the final top. No Module alias. *)

From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Ceiling.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgWinAX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM3AXInst OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIcAXInst.

Section A5K.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}.

Definition m3AX_A5K := fun rt_cstatic cu u2win KCS ERRNS READJH MALLCH FREECH R RD HCU HUW MALLC FREEC
    ISR_INITA ISOWN_A ISOWN_LEN ISR_ENDA CHKM_MOVE CHKM_R cost_deflate cneed_deflate dpot DEFLATEK
    icost ICOST_OK HICM need_icw NTIE nmx HNW HND IP0 DP0 HNMX HPOT NPOT54 OPNJ CLSJ CHKOK
    need_icf NTIEF HNWF IP0F IPB NPOT52 =>
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM3AXInst.m3AX_A5 CE__ AR__ LAY rt_cstatic cu u2win KCS MALLCH FREECH R RD
    HCU HUW MALLC FREEC
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.isrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.isownA
    ISR_INITA ISOWN_A OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.isrA_keep ISOWN_LEN ISR_ENDA CHKM_MOVE CHKM_R
    cost_deflate cneed_deflate dpot need_icw
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgWinAX.ipot_win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win DEFLATEK
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIcAXInst.ICK_A5 CE__ AR__ LAY rt_cstatic KCS cu u2win icost ICOST_OK HICM
       need_icw NTIE)
    nmx HNW HND IP0 DP0 HNMX HPOT NPOT54 ERRNS OPNJ READJH CLSJ CHKOK need_icf
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgWinAX.ipot_win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIcAXInst.ICKF_A5 CE__ AR__ LAY rt_cstatic ERRNS READJH KCS cu u2win icost
       ICOST_OK HICM need_icf NTIEF)
    HNWF IP0F IPB NPOT52.
End A5K.

(** * ZL2W.RtM3BXAll — the B M3-at-AX assembly's wiring (       ,           ;                    keeps RtM3BXJK and the
      assembly; the B twin of A's RtM3AXAll.m3AX_all). DEV DRAFT, built once bwin8's world exists (              ).
    [m3BX_all]: RtM3BXJK.m3BXJK (       ) with its four K cuts filled by RtPlanChainBX.plan_chainBX (       ),
    RtM2WholeBX.m2_wholeBX (unit-d's wbx), RtM2MemBX.m2_memBX (        ) and RtM2FileBX.m2_fileBX (      ). Its type is
    m3BXJK's M3_T over the named premises of the four texts. One binder per shared name (Coq checks the types agree);
    text 5's own deflate chain is suffixed 5 (cost_deflate5 .. NPOT52), as A's text 5 rows are suffixed F. The
    binders are inferred, each from its first use. No Module alias: every name is a full path. *)

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5R_P_Z_dkitG.
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM3BXJK.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlanChainBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2WholeBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2MemBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileBX.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5R_P_Z_dkitG.slia_W5R_P_Z_dkitG. (* slia pin (        applier): winner W5R/P/Z_dkitG.v *)

Definition m3BX_all {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}
    rt_cstatic step nexit silent MR MR_mat cu u2win ri_bB
    (* PlanChainBX's *) SDF
    (* WholeBX's (       807214df) *) KCS MALLCH FREECH HC2J HU2J NW_HC2
    (* MemBX's *) MR_P MALLC FREEC isr isown ISR_INITA ISOWN_A ISR_K ISOWN_LEN ISR_ENDA NL_HRI CHKM_R CHKM_MOVE
      cost_deflate cneed_deflate dpot need_icw ipot nmw DEFLATEK ICK nmx HNW HND IP0 DP0 HNMX HPOT NPOT54
    (* FileBX's *) CHKOK ERRNS OPNJ READJH CLSJ cost_deflate5 cneed_deflate5 dpot5 need_icf ipot5 nmw5 nmx5 DEFLATEK5 ICKF
      HNW5 HND5 IP05 DP05 HNMX5 HPOT5 NPOT52
    (*          (     s1, G8g): the v6 FileBX's named fstat / getcwd K premises (declared last in RtM2FileBX; its
       errno and bcmp premises are discharged there, ERRNOK_F / MEMCMPK_F), as A's m3AX_all *) FSTATKX GETCWDKX :=
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM3BXJK.m3BXJK CE__ AR__ LAY rt_cstatic step nexit silent MR MR_mat cu u2win
    ri_bB
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlanChainBX.plan_chainBX CE__ AR__ LAY rt_cstatic step nexit silent MR
       MR_mat SDF)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2WholeBX.m2_wholeBX CE__ AR__ LAY rt_cstatic step nexit silent MR MR_mat
       cu u2win KCS MALLCH FREECH HC2J HU2J NW_HC2)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2MemBX.m2_memBX CE__ AR__ LAY rt_cstatic step nexit silent MR MR_mat
       MR_P MALLC MALLCH FREEC FREECH cu u2win KCS isr isown ISR_INITA ISOWN_A ISR_K ISOWN_LEN ISR_ENDA ri_bB NL_HRI
       CHKM_R CHKM_MOVE cost_deflate cneed_deflate dpot need_icw ipot nmw DEFLATEK ICK nmx HNW HND IP0 DP0 HNMX HPOT
       NPOT54)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileBX.m2_fileBX CE__ AR__ LAY rt_cstatic step nexit silent MR MR_mat
       cu u2win KCS MALLCH FREECH MR_P MALLC FREEC isr isown ISR_INITA ISOWN_A ISR_K ISOWN_LEN ISR_ENDA ri_bB NL_HRI
       CHKM_MOVE CHKOK ERRNS OPNJ READJH CLSJ cost_deflate5 cneed_deflate5 dpot5 need_icf ipot5 nmw5 nmx5 DEFLATEK5 ICKF
       HNW5 HND5 IP05 DP05 HNMX5 HPOT5 NPOT52 FSTATKX GETCWDKX).

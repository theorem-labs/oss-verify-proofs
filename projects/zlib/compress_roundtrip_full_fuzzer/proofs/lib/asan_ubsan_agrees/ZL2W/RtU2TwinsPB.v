(* B 1.4 (         ,           , with                 1.4; the B twin of        's ASan 1.4 RtU2TwinsP): RtU2TwinsSB's
   statement 1 (inflateInit_JdMstmt) asks for NO allocation chain at 1.4 (       's RtU2TwinsSB in b7: 9 premises), so
   inflateInit_JdM takes 9 premises and passes them to RtIinitJdB 1.4, whose statement is TW 1.4's premise for premise.
   RtIinitJdB 1.4 takes MALLC : malloc_coreJ (B 1.4's ZALLOC trace         is in ALLOC_RAS) and MSET (B 1.4's
   inflateInit_ calls memset): this text keeps its section hypothesis MALLCH : malloc_coreJch (so its consumers are
   unchanged) and passes MallocCoreJch's malloc_coreJ_of_ch of it, and its MSET.  inflateEnd_JdM is unchanged. *)
(*               (          ): ZL2W/RtU2TwinsPB.v from ZL2W/RtU2TwinsP.v, stage md5                                  *)
(** * ZL2W.RtU2TwinsPB —        's statements 1 and 3 of ZL2W/RtU2TwinsSB (cb096f4b) PROVED, from             's
      ZL2W/RtIinitJdB and ZL2W/RtIendJdB (            ,           ;                           s2).  NEW.
    Each is the twin's theorem at        's binder order and post order, by JM_mono:
    - [inflateInit_JdM]: RtIinitJdB's result Some (bA As, As) gives        's [exists ps, r = Some ps], at ps := (bA As, As)
      (gaddr = snd);
    - [inflateEnd_JdM]: RtIendJdB at As := gaddr ps and w := option_map gaddr pw (both premises by reflexivity), the post
      re-ordered and rt_vsh dropped.
    Statement 2 (inflate_JdMstmt, the window through zcalloc) is not here: it waits on the   's        ask (one inflate J
    text for both allocators). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prelim Canon Stdio Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import RzCPS NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_zriA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtU2TwinsSB RtIinitJdB RtIendJdB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtJMcpsPB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier): winner A/ZG_dkit.v *)

Section U2TwinsP.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.
(** the malloc core at J under an ASan chain (      's W5D/MallocCoreJch), the free core at J (W5D/MallocCoreJ) *)
Hypothesis MALLCH : malloc_coreJch step nexit silent MR RT ps_so RMSA.a_malloc_k.
Hypothesis FREEC : free_coreJ step nexit silent MR RT ps_so RMSA.a_free_k.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtJMcpsPB.mr_pcl vmgrow_stable MR RT.
Hypothesis MSET : memset_icontractV RT e_asan_memset.

Theorem inflateInit_JdM : forall R : zrepsA, Zlib_iface.zr_iA R = Z_zriA.zr_iA ->
  RtU2TwinsSB.inflateInit_JdMstmt step nexit silent MR RT R.
Proof.
  intros R RD. unfold RtU2TwinsSB.inflateInit_JdMstmt.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S ni ai ti no ao to p1 p2
    jmsg jstate jrest lo s H1 H2 H3 H4 H5 H6 H7 H8 H9.
  eapply JM_mono.
  { exact (RtIinitJdB.inflateInit_JdA step nexit silent MR RT AF
             (malloc_coreJ_of_ch step nexit silent MR RT ps_so RMSA.a_malloc_k MALLCH) MR_mat MR_P MSET R RD
             Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S ni ai ti no ao to p1 p2
             jmsg jstate jrest lo s H1 H2 H3 H4 H5 H6 H7 H8 H9). }
  intros r s' Σ' ms' (As & -> & HM & HL & HF & HS & HV & HC & HSO).
  exists (RMSA.bA As, As). split; [reflexivity|]. split; [exact HSO|].
  split; [exact HM|]. split; [exact HL|]. split; [exact HF|]. split; [exact HS|]. split; [exact HV| exact HC].
Qed.

Theorem inflateEnd_JdM : forall R : zrepsA, Zlib_iface.zr_iA R = Z_zriA.zr_iA ->
  RtU2TwinsSB.inflateEnd_JdMstmt step nexit silent MR RT R.
Proof.
  intros R RD. unfold RtU2TwinsSB.inflateEnd_JdMstmt.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S ps pw base is
    ni ai ti no ao to p1 p2 lo s H1 H2 H3 H4 H5 H6 H7 H8.
  eapply JM_mono.
  { exact (RtIendJdB.inflateEnd_JdA step nexit silent MR RT AF AXF FREEC MR_mat R RD
             Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S
             (RMSp.gaddr ps) (option_map RMSp.gaddr pw) base is ni ai ti no ao to p1 p2 lo pw ps s
             eq_refl eq_refl H1 H2 H3 H4 H5 H6 H7 H8). }
  intros u s' Σ' ms' (HM & HL & HF & HS & HV & HC & HSO).
  split; [exact HSO|]. split; [exact HM|]. split; [exact HL|]. split; [exact HF|]. split; [exact HS| exact HC].
Qed.
End U2TwinsP.

(* ASan 1.4 (        carries it with the RtU2 1.4 chain,           s1 /        s2): RtU2TwinsS 1.4's statement 1
   (inflateInit_JdMstmt) asks for NO allocation chain (1.4's inflateInit_ is `j inflateInit2_`, whose ZALLOC runs inside
   the caller's fake frame), so its 8th premise of 1.3.1 (the za_chain) is gone: inflateInit_JdM takes 9 premises and
   passes them to RtIinitJd 1.4 (            's         ,            ), whose statement is TW 1.4's premise for
   premise.  RtIinitJd 1.4 takes MALLC : malloc_coreJ (1.4's ZALLOC trace         is in ALLOC_RAS): this text keeps
   its section hypothesis MALLCH : malloc_coreJch (so its consumers are unchanged) and passes MallocCoreJch's
   malloc_coreJ_of_ch of it.  inflateEnd_JdM is unchanged. *)
(** * ZL2W.RtU2TwinsP —        's statements 1 and 3 of ZL2W/RtU2TwinsS (cb096f4b) PROVED, from             's
      ZL2W/RtIinitJd and ZL2W/RtIendJd (            ,           ;                           s2).  NEW.
    Each is the twin's theorem at        's binder order and post order, by JM_mono:
    - [inflateInit_JdM]: RtIinitJd's result Some (bA As, As) gives        's [exists ps, r = Some ps], at ps := (bA As, As)
      (gaddr = snd);
    - [inflateEnd_JdM]: RtIendJd at As := gaddr ps and w := option_map gaddr pw (both premises by reflexivity), the post
      re-ordered and rt_vsh dropped.
    Statement 2 (inflate_JdMstmt, the window through zcalloc) is not here: it waits on the   's        ask (one inflate J
    text for both allocators). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim Canon Stdio Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Ceiling.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
(* kitfix4 alias stage: Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad expanded *)
(* kitfix4 alias stage: Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import RzCPS NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_zriA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtU2TwinsS RtIinitJd RtIendJd.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJMcpsP.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_dkit.slia_P_Z_dkit. (* slia pin (        applier): winner P/Z_dkit.v *)

Section U2TwinsP.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.
(** the malloc core at J under an ASan chain (      's W5D/MallocCoreJch), the free core at J (W5D/MallocCoreJ) *)
Hypothesis MALLCH : malloc_coreJch step nexit silent MR RT ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k.
Hypothesis FREEC : free_coreJ step nexit silent MR RT ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_free_k.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJMcpsP.mr_pcl vmgrow_stable MR RT.
Hypothesis MSET : memset_icontractV RT e_asan_memset.

Theorem inflateInit_JdM : forall R : zrepsA, Zlib_iface.zr_iA R = Z_zriA.zr_iA ->
  RtU2TwinsS.inflateInit_JdMstmt step nexit silent MR RT R.
Proof.
  intros R RD. unfold RtU2TwinsS.inflateInit_JdMstmt.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S ni ai ti no ao to p1 p2
    jmsg jstate jrest lo s H1 H2 H3 H4 H5 H6 H7 H8 H9.
  eapply JM_mono.
  { exact (RtIinitJd.inflateInit_JdA step nexit silent MR RT AF
             (malloc_coreJ_of_ch step nexit silent MR RT ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k MALLCH) MR_mat MR_P MSET R RD
             Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S ni ai ti no ao to p1 p2
             jmsg jstate jrest lo s H1 H2 H3 H4 H5 H6 H7 H8 H9). }
  intros r s' Σ' ms' (As & -> & HM & HL & HF & HS & HV & HC & HSO).
  exists (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.bA As, As). split; [reflexivity|]. split; [exact HSO|].
  split; [exact HM|]. split; [exact HL|]. split; [exact HF|]. split; [exact HS|]. split; [exact HV| exact HC].
Qed.

Theorem inflateEnd_JdM : forall R : zrepsA, Zlib_iface.zr_iA R = Z_zriA.zr_iA ->
  RtU2TwinsS.inflateEnd_JdMstmt step nexit silent MR RT R.
Proof.
  intros R RD. unfold RtU2TwinsS.inflateEnd_JdMstmt.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S ps pw base is
    ni ai ti no ao to p1 p2 lo s H1 H2 H3 H4 H5 H6 H7 H8.
  eapply JM_mono.
  { exact (RtIendJd.inflateEnd_JdA step nexit silent MR RT AF AXF FREEC MR_mat R RD
             Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr ps) (option_map OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr pw) base is ni ai ti no ao to p1 p2 lo pw ps s
             eq_refl eq_refl H1 H2 H3 H4 H5 H6 H7 H8). }
  intros u s' Σ' ms' (HM & HL & HF & HS & HV & HC & HSO).
  split; [exact HSO|]. split; [exact HM|]. split; [exact HL|]. split; [exact HF|]. split; [exact HS| exact HC].
Qed.
End U2TwinsP.

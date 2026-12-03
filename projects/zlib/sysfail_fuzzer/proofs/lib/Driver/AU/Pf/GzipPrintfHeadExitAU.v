(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzVprintfSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfEntryWalkAU GzVprintfPhasesAU GzipPrintfHeadFactsAU
  GzipPrintfHeadCallsAU GzipPrintfHeadEntryAU GzipPrintfHeadFrameAU.
Local Open Scope Z_scope.
Module E := GzipPrintfHeadFrameAU.
Module H := GzipPrintfHeadCallsAU.
Module M := GzVprintfPhasesAU.
Local Notation wz := (Z_to_bv 64).
Section Exit.
Context {rc:runConstT}.
Theorem run resv FOK rule ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m L R st d LB bs FK
  p g lo B A VA fmt slots args ps r cn T mx sx dx bx gx fx Rx
  rax u0 u1 u2 x0 x1 c0 c1 c2 c3 c4 c5 c6 c7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 u3 u4 u5 u6 F :
  E.pre resv FOK ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r cn ->
  E.state resv rule ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R m d LB bs FK p g lo B A VA fmt slots args r
    T mx sx dx bx gx fx Rx ->
  let physical := fun off => MS (mkR rax (wz (bv_unsigned sp-128)) gp tp u0 u1 u2 x0 x1 c0 c1 c2 c3 c4 c5 c6 c7
    x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 u3 u4 u5 u6) F (wz (AddrAUS.f_gzvprintf+off)) fx None mx (seg_rom psegsAUS) in
  let final := GzipPrintfHeadEntryAU.post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d
    ((gz_err gx,gx),dx) sx Rx in
  (bv_unsigned x8=p+120 -> evtF psegsAUS Rx final (physical 0x2c8)) /\
  (bv_unsigned c0 = gz_err gx mod 2^64 -> evtF psegsAUS Rx final (physical 0x434)).
Proof.
  intros input state physical final. pose proof state as ((j & frame) & short & wh & _ & post & keep & listed & _).
  destruct (H.data input state) as (pos & _ & within & floor & room & ceiling & range & fp & block & inv &
    _ & _ & _ & _ & err_range & err_cell & _).
  assert (result : forall value, bv_unsigned value=gz_err gx mod 2^64 ->
    evtF psegsAUS Rx final (MS (mkR ra sp gp tp u0 u1 u2 s0 s1 value c1 c2 c3 c4 c5 c6 c7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
      F (ret_pc ra) fx None mx (seg_rom psegsAUS))).
  { intros value code. assert (value=wz (gz_err gx)) by (apply bv_eq;rewrite unsigned_lit_wrap;exact code). subst value.
    apply evtF_done. unfold final,GzipPrintfHeadEntryAU.post,GzVprintfSAU.gzv_postA.
    exists u0,u1,u2,c1,c2,c3,c4,c5,c6,c7,u3,u4,u5,u6,F,fx,mx,bx. split; [reflexivity|].
    split;[exact post|]. split;[exact keep|]. split;[exact listed|]. eapply GzipPrintfHeadFactsAU.gzv_tl_ahandleA;exact wh. }
  split.
  - intros link. eapply (GzipPrintfEntryWalkAU.gzv_ret_err_walkA Rx final rax sp gp tp u0 u1 u2 x0 x1 c0 c1 c2 c3 c4 c5 c6 c7
      x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 u3 u4 u5 u6 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j F fx mx lo p (gz_err gx));
      first [eassumption|intros value code _;exact (result value code)].
  - intros code. eapply (GzipPrintfEntryWalkAU.gzv_epilogue_walkA Rx final rax sp gp tp u0 u1 u2 x0 x1 c0 c1 c2 c3 c4 c5 c6 c7
      x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 u3 u4 u5 u6 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j F fx mx lo);
      first [eassumption|intros _;exact (result c0 code)].
Qed.
End Exit.
Arguments run {rc resv FOK rule ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m L R st d LB bs FK
  p g lo B A VA fmt slots args ps r cn T mx sx dx bx gx fx Rx} rax u0 u1 u2 x0 x1 c0 c1 c2 c3 c4 c5 c6 c7
  x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 u3 u4 u5 u6 F.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AQConst. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AKit2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AKitQ. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_afree_iseg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require F_afreeC_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.



Lemma rec_epi : forall RNG (Q : machine_state -> Prop)
    (sp gp tp t0 t1 t2 xs0 xs1 a0 a1 a2 a3 a4 a5 a6 a7 xs2 xs3 xs4 xs5 xs6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (cbc cbs s6 ps5 ps4 ps3 ps2 ps1 ps0 : word) (rav s0v s1v s2v s3v s4v s5v spv : word)
    (F : bvmap 5 word) fc (m : amem) (lo : Z) (junk2 : list byte) (csA csT : list cell),
  stk asegs m lo (bv_unsigned sp - 2128 - 80) -> ATOP <= lo -> lo <= bv_unsigned sp - 2128 - 80 ->
  mem_inv asegs m ->
  rw_cells asegs m (bv_unsigned sp - 2128 - 80)
           (F_afreeC_iface.put_frame cbc cbs s6 ps5 ps4 ps3 ps2 ps1 ps0 (Z_to_bv 64 (AddrAS.f____interceptor_free + 0x1a8))) ->
  rw_cells asegs m (bv_unsigned sp - 2128) csA -> cells_size csA = 16%nat ->
  rw_cells asegs m (bv_unsigned sp - 2128 + 16) csT -> cells_size csT = 2040%nat ->
  rw_cells asegs m (bv_unsigned sp - 72) [C8 spv; CB 8 junk2; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  (forall (u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word),
     stk asegs m lo (bv_unsigned sp) ->
     Q (MS (mkR rav sp gp tp u0 u1 u2 s0v s1v b0 b1 b2 b3 b4 b5 b6 b7 s2v s3v s4v s5v s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
           F (ret_pc rav) fc None m (seg_rom asegs))) ->
  evtF asegs RNG Q
    (MS (mkR (Z_to_bv 64 (AddrAS.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m + 0xdc)) (Z_to_bv 64 (bv_unsigned sp - 2128 - 80)) gp tp t0 t1 t2 xs0 xs1 a0 a1 a2 a3 a4 a5 a6 a7
             xs2 xs3 xs4 xs5 xs6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc (Z_to_bv 64 (AddrAS.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m + 0xdc))) fc None m (seg_rom asegs)).
Proof.
  intros until csT. intros ST CEIL LO MI PFR CSA CSAs CST CSTs FRS RIMG RSTK KONT.
  atop_facts. word_range sp SPR.
  pose proof (munch_refl (@nil (Z * Z)) m) as MU. pose proof (wmono_refl asegs m) as WM.
  replace (ret_pc (Z_to_bv 64 (AddrAS.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m + 0xdc))) with (Z_to_bv 64 (AddrAS.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m + 0xdc)) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
  unfold F_afreeC_iface.put_frame in PFR.
  do 8 step.                                    
  step.                                         
  release_frame PFR ST (bv_unsigned sp - 2128).
  setreg 2 (Z_to_bv 64 (bv_unsigned sp + -2128)) ltac:(rewrite ?unsigned_lit by lia; f_equal; lia).
  step.                                         
  replace (ret_pc (Z_to_bv 64 (AddrAS.f____interceptor_free + 0x1a8))) with (Z_to_bv 64 (AddrAS.f____interceptor_free + 0x1a8)) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
  eapply evtF_mono.
  { eapply (ficptD_spec RNG sp gp tp); [| exact CEIL | lia | exact MI
      | eexists; split; [replace (bv_unsigned sp + -2128) with (bv_unsigned sp - 2128) by lia; exact CSA| exact CSAs]
      | eexists; split; [replace (bv_unsigned sp + -2112) with (bv_unsigned sp - 2128 + 16) by lia; exact CST| exact CSTs]
      | replace (bv_unsigned sp + -72) with (bv_unsigned sp - 72) by lia; exact FRS
      | exact RIMG | exact RSTK ].
    replace (bv_unsigned sp + -2128) with (bv_unsigned sp - 2128) by lia. exact ST. }
  cbv beta. intros ms' [-> ST2]. apply KONT. exact ST2.
Qed.

End CANSEC1.

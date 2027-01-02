(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzWriteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC AddrUS GzFlushSU5K.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC0U GzZrC0bU GzZrC0fU GzF2G8DrainU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Fl Require GzFlC11U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.

Section GzFlDisU.
  Context {rc : runConstT}.

  

  Lemma zcomp_at_of_at5U : forall D T, GzZrC0bU.zcomp_at5 D T -> GzZrC0U.zcomp_at D T.
  Proof.
    intros D T H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL p g flush ext lo B Ha0 Ha1 Hfl HW HG HE HP.
    eapply implM_mono.
    - exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m st d LB LBL p g flush ext lo B Ha0 Ha1 Hfl HW HG HE HP).
    - intros [[[r g'] x] d'] st' ms' HQ.
      unfold GzZrC0bU.ZCPOST5, GzZrC0bU.ZWPOST5 in HQ.
      unfold GzZrC0U.ZCPOST, GzWriteS.gz_c_post, GzWriteS.gz_w_post.
      destruct HQ as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & LBL'
                      & E & CP & BK & LK & HW' & BF & _).
      exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc', m', LBL'.
      exact (conj E (conj CP (conj BK (conj LK (conj HW' BF))))).
  Qed.

   
  Theorem gzflush_atKU_c : forall (Df Dc Tc Di Ti DE : Z),
    GzZrC0fU.ZCOMPU Dc Tc -> GzZrC0fU.ZINITU Di Ti ->
    0 <= Dc -> Dc + 80 <= Df -> 0 <= Tc -> Tc <= 8 -> 0 <= Di -> Di + 80 <= Df -> 0 <= Ti -> Ti <= 16 ->
    0 <= DE -> 48 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RFREE_STACK <= DE -> DE + 32 <= Df ->
    @GzFlushSU5K.gzflush_spec_sU5K_stmt rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU AddrUS.f_gzflush
      GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
      GzCallConcU.gzc_prelro0U OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC Df.
  Proof.
    intros Df Dc Tc Di Ti DE HC HI HDc0 HDc HTc0 HTc HDi0 HDi HTi0 HTi HDE0 HDE HDE2.
    exact (GzFlC11U.gzflush_atKU Df Dc Tc (Df - 32) 16 DE
             (zcomp_at_of_at5U Dc Tc (GzZrC0fU.zcomp_at5U_bridge5 Dc Tc HC))
             (GzF2G8DrainU.gz_zero_at5U_c' (Df - 32) 16 Dc Tc Di Ti HC HI ltac:(lia))
             ltac:(lia) HDc0 ltac:(lia) HTc0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HDE0 HDE HDE2).
  Qed.
End GzFlDisU.

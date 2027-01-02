(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzWriteS GzWriteDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzWriteDSU GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzOpenSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDeflInitCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Gz_initKitSU Gz_initProofSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzInitAt5SU.
  Context {rc : runConstT}.
   
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  #[local] Abbreviation whandle := (GzWriteS.gz_whandle psegsUS bmapS gz_defrep gz_infrep).
  #[local] Abbreviation cpre := (GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).

   
  Definition zinit_at5U (D T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p -> GzHandleSU.gz_ptrU p -> whandle m d LBL p g -> gz_size g = 0 ->
      cpre D T m st d LB LBL ra sp tp fc lo B ->
      implM psegsUS (GzWriteS.gz_init_z g d) st
        (GzWriteS.gz_w_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS whandle
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gz_init) fc None m (seg_rom psegsUS)).
End GzInitAt5SU.

 
Section GzInitAt5SUc.
  Context {rc : runConstT}.
  Variable str_out : Z -> Z -> Prop.
  Hypothesis GZ_STR_OUT_RO : forall a n, 0 <= n ->
    (forall x, a <= x < a + n -> Mem.ro_addr psegsUS (Z_to_bv 64 x) = true) -> str_out a n.
  Hypothesis GZE : @GzOpenSU.gz_error_spec_sU_stmtD rc psegsUS AddrUS.d_fabsent GzCallConcU.gzc_RHEAPU
                     GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                     GzCallConcU.gzc_rauxv_okU str_out GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
                     GzCallConcU.gzc_rclientU AddrUS.f_gz_error GzCallConcU.gzc_bmapU GzRepsC.gz_defrepC
                     GzRepsC.gz_infrepC GzWriteDSU.GZERROR_DEPTH_U.
  Hypothesis DINIT : @GzDeflInitCalleeS.dinit_gz_spec_zS_stmt rc psegsUS AddrUS.d_fabsent GzCallConcU.gzc_RHEAPU
                       GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                       GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU
                       GzRepsC.gz_defrepC AddrUS.f_deflateInit2_ ZdStmtDU.U_ZLIB_VERSION_STR ZdStmtDU.ZD_STACK_U.

  Lemma zinit_at5U_ok : forall D T, GzWriteDSU.GZINIT_DEPTH_U <= D -> GzWriteDS.GZINIT_TICKS_D <= T ->
    @zinit_at5U rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
      GzCallConcU.gzc_prelro0U GzRepsC.gz_defrepC GzRepsC.gz_infrepC D T.
  Proof using DINIT GZE GZ_STR_OUT_RO rc str_out.
    intros D T HD HT. unfold zinit_at5U.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
           p g lo B Ha0 Hptr HWH HSZ PRE.
    pose proof PRE as PRE0.
    destruct PRE0 as ((_ & _ & _ & _ & _ & (_ & HSTK & _ & HMI & _ & _) & _ & _ & _ & _) &
                      (_ & HSP16 & HRA & _ & _ & _ & _ & _ & _ & _ & _ & _)).
    assert (DI0 : 0 <= GzWriteDSU.GZINIT_DEPTH_U) by (apply Z.leb_le; vm_compute; reflexivity).
    pose proof (GzWalkKitP.gzk_cpre_lower psegsUS AddrUS.d_fabsent GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
                  GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
                  GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rheap_frameU GzCallConcU.gzc_rauxv_frameU
                  GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU GzCallConcU.gzc_prelro_frameU
                  Gz_initKitSU.gzi_tls_below
                  D T 0 GzWriteDSU.GZINIT_DEPTH_U GzWriteDS.GZINIT_TICKS_D m m st d LB LBL ra ra sp tp fc lo B
                  ltac:(lia) DI0 ltac:(clear - HD; lia) HT PRE (fun x _ => eq_refl)
                  (DrvAgree.magree_refl psegsUS _ m) (Frame.wmono_refl psegsUS m) HMI
                  ltac:(replace (bv_unsigned sp - 0) with (bv_unsigned sp) by lia; exact HSTK)
                  ltac:(rewrite Z.sub_0_r; exact HSP16) HRA) as PRE1.
    replace (bv_unsigned sp - 0) with (bv_unsigned sp) in PRE1 by lia.
    rewrite Z_to_bv_bv_unsigned in PRE1.
    exact (Gz_initProofSU.gz_init_proofU str_out GZ_STR_OUT_RO GZE DINIT ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g lo B Ha0 Hptr HWH HSZ PRE1).
  Qed.
End GzInitAt5SUc.

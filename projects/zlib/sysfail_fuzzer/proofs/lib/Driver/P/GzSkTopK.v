(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzRepsC GzRewindWalkP GzRewindP GzReadFrameP RF_freeE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS RMalloc_iface RMallocTree RMallocRep SchedRepS ArmStmtS GzRheapLawsP GzCallInstS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres GzTsysLawsP GzRpresLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSkC3 GzSkC14 GzSeekPSK GzSkKNf GzSkKMsg GzSkKBack.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation SCHED := (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj).

 
Section SkAllK.
  Context {rc : runConstT}.

  Lemma gzseek64_casesK :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list MallocBlocks.block) (p : Z)
           (g : gzst) (offset whence lo B : Z),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      (forall pos, GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkBack pos -> 0 <= pos) ->
      @GzSeekPS.gz_seek_pre rc psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
        RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC
        8240 GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      implM psegsS (GzSeekPS.gzseek64_z g offset whence d) st
        (GzSeekPSK.gz_seek_postK psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
           SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok GzRepsC.gz_defrepC GzRepsC.gz_infrepC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzseek64) fc None m (seg_rom psegsS)).
  Proof using rc.
    intros until B. intros Ha1 Ha2 Hw32 HBK Hpre.
    destruct (GzSeekM.gzseek64_plan g offset whence) as [| disp pos | pos | pos] eqn:HP.
    -  
      destruct (GzSkC14.seek_ok_checks_dec g whence) as [CK|NCK].
      + exact (GzSkKNf.gzseek64_refuse_postK ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B Ha1 Ha2 Hw32 HP CK Hpre).
      + exact (GzSkKNf.gzseek64_refuse_preK ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B Ha1 Ha2 Hw32 HP NCK Hpre).
    -  
      destruct (SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) disp
                  SysState.SEEK_CUR) as [[r e'] s'] eqn:HLS.
      destruct (Z.eq_dec r (-1)) as [Er|Er].
      + subst r.
        exact (GzSkKNf.gzseek64_copy_fail_postK ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B disp pos e' s' Ha1 Ha2 Hw32 HP HLS Hpre).
      + destruct (GzRewindWalkP.sys_lseek_ok_any_e _ _ (DslZlibS.zt_errno (DState.d_t d)) _ _ _ _ _ _ HLS Er) as [HLS' Ee].
        subst e'.
        destruct (gz_msg g) as [|b sm] eqn:Em.
        * exact (GzSkKNf.gzseek64_copy_nomsg_postK ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                   s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B disp pos r s' Ha1 Ha2 Hw32 HP HLS' Er
                   Em Hpre).
        * eapply GzSkKMsg.gzseek64_copy_msg_postK.
          all: first [ exact (@RF_freeE.rfree_spec_e rc)
                     | exact GzRheapLawsP.gz_rheap_below_P
                     | exact GzRewindP.rw_heap_apart_xsys
                     | exact GzTsysLawsP.gz_rheap_tsys_P
                     | exact GzTsysLawsP.gz_rauxv_tsys_P
                     | exact GzRpresLawsP.gz_rpres_xP
                     | exact GzCallInstS.gz_sched_belowS
                     | exact GzTsysLawsP.gz_sched_apart_tsys_P
                     | exact GzRewindP.rw_sched_dstate
                     | exact GzRewindP.rw_tsys_below
                     | exact Ha1 | exact Ha2 | exact Hw32 | exact HP | exact HLS' | exact Er | exact Em | exact Hpre ].
    -  
      exact (GzSkKBack.gzseek64_back_postK ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B pos Ha1 Ha2 Hw32 HP (HBK pos eq_refl) Hpre).
    -  
      assert (CK : GzSkC3.seek_ok_checks g whence)
        by (apply (GzSkC3.plan_checks g offset whence); rewrite HP; discriminate).
      destruct CK as ([MR|MW] & _ & _).
      + exact (GzSkKNf.gzseek64_read_tail_postK ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B pos Ha1 Ha2 Hw32 HP MR Hpre).
      + exact (GzSkKNf.gzseek64_write_tail_postK ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B pos Ha1 Ha2 Hw32 HP MW Hpre).
  Qed.
End SkAllK.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzRepsC AddrPS RMalloc_iface RMallocTree RMallocRep SchedRepS ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.

 
Section SkGzseekK.
  Context {rc : runConstT}.

  Lemma gzseek_casesK :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list MallocBlocks.block) (p : Z)
           (g : gzst) (offset whence lo B : Z),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      (forall pos, GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkBack pos -> 0 <= pos) ->
      @GzSeekPS.gz_seek_pre rc psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
        RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC
        8240 GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      implM psegsS (GzSeekPS.gzseek_z g offset whence d) st
        (GzSeekPSK.gz_seek_postK psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
           SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok GzRepsC.gz_defrepC GzRepsC.gz_infrepC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzseek) fc None m (seg_rom psegsS)).
  Proof using rc.
    intros until B. intros Ha1 Ha2 Hw32 HBK Hpre.
    change (GzSeekPS.gzseek_z g offset whence d) with (GzSeekPS.gzseek64_z g offset whence d).
    refine (implM_evt psegsS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    zstep.
    apply evt_done.
    exact (gzseek64_casesK ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B Ha1 Ha2 Hw32 HBK Hpre).
  Qed.
End SkGzseekK.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM LibBlkMap GzSeekPinS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSkC5 GzSkTop.

 
Section SkTopK.
  Context {rc : runConstT}.

  Theorem gzseek64_spec_sK : @GzSeekPSK.gzseek64_spec_sK_stmt rc psegsS AddrPS.d_fabsent AddrPS.f_gzseek64
    RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok
    RMallocRep.RATP ArmStmtS.prelro_cells0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC 8240.
  Proof using.
    unfold GzSeekPSK.gzseek64_spec_sK_stmt. intros until B. intros Ha1 Ha2 Hw32 Hpre.
    assert (Ho : -2^63 <= offset < 2^63) by (rewrite <- Ha1; apply GzSkC5.signed_range).
    apply (gzseek64_casesK ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B Ha1 Ha2 Hw32); [| exact Hpre].
    intros pos HP. destruct Hpre as (_ & _ & Hrep & _).
    exact (GzSkTop.back_pos_nonneg m _ p g offset whence pos Hrep Ho HP).
  Qed.

  Theorem gzseek_spec_sK : @GzSeekPSK.gzseek_spec_sK_stmt rc psegsS AddrPS.d_fabsent AddrPS.f_gzseek
    RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok
    RMallocRep.RATP ArmStmtS.prelro_cells0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC 8240.
  Proof using.
    unfold GzSeekPSK.gzseek_spec_sK_stmt. intros until B. intros Ha1 Ha2 Hw32 Hpre.
    assert (Ho : -2^63 <= offset < 2^63) by (rewrite <- Ha1; apply GzSkC5.signed_range).
    apply (gzseek_casesK ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B Ha1 Ha2 Hw32); [| exact Hpre].
    intros pos HP. destruct Hpre as (_ & _ & Hrep & _).
    exact (GzSkTop.back_pos_nonneg m _ p g offset whence pos Hrep Ho HP).
  Qed.
End SkTopK.

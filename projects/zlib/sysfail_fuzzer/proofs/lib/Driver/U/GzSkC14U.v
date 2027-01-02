(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM GzBoundS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSeekSU GzSeekSUK GzRepsC AddrUS RMalloc_iface RMallocTree RMallocRep
  SchedRepSU ArmStmtSU GzSkStackU GzRewindWalkU GzRewindU GzRheapLawsU GzCallInstSU RF_freeE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres GzTsysLawsU GzRpresLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSkC3U GzSkC5U GzSkC6U GzSkC7U GzSkC8U
  GzSkC9U GzSkC10U GzSkC11U GzSkC13U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation SCHED := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj).

Lemma seek_ok_checks_dec : forall g wh,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC3U.seek_ok_checks g wh \/
  ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC3U.seek_ok_checks g wh.
Proof.
  intros g wh. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC3U.seek_ok_checks.
  destruct (Z.eq_dec (gz_mode g) GZ_READ) as [M1|M1]; [| destruct (Z.eq_dec (gz_mode g) GZ_WRITE) as [M2|M2]];
    [| | right; intros ([?|?] & _); contradiction].
  all: destruct (Z.eq_dec (gz_err g) 0) as [E1|E1]; [| destruct (Z.eq_dec (gz_err g) (-5)) as [E2|E2]];
    try (right; intros (_ & [?|?] & _); contradiction).
  all: destruct (Z.eq_dec wh 0) as [W1|W1]; [| destruct (Z.eq_dec wh 1) as [W2|W2]];
    try (right; intros (_ & _ & [?|?]); contradiction).
  all: left; tauto.
Qed.

Section SkAll.
  Context {rc : runConstT}.

  Lemma gzseek64_cases :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list MallocBlocks.block) (p : Z)
           (g : gzst) (offset whence lo B : Z),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      (forall pos, GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkBack pos -> 0 <= pos) ->
      @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSeekSU.gz_seek_preU rc psegsUS
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP
        LibBlkMap.lbl_rel LibBlkMap.bmap SCHED OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ArmStmtSU.prelro_cells0
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkStackU.GZSEEK64_STACK_SU GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g
        sp tp fc lo B ->
      GzBoundS.gz_bndU g ->
      implM psegsUS (GzSeekPS.gzseek64_z g offset whence d) st
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSeekSUK.gz_seek_postK psegsUS
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.SchedRepSU.sched_fpSU
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzseek64) fc None m (seg_rom psegsUS)).
  Proof using rc.
    intros until B. intros Ha1 Ha2 Hw32 HBK Hpre Hbnd.
    destruct (GzSeekM.gzseek64_plan g offset whence) as [| disp pos | pos | pos] eqn:HP.
    -  
      destruct (seek_ok_checks_dec g whence) as [CK|NCK].
      + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC6U.gzseek64_refuse_post ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4
                 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B
                 Ha1 Ha2 Hw32 HP CK Hpre Hbnd).
      + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC5U.gzseek64_refuse_pre ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4
                 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B
                 Ha1 Ha2 Hw32 HP NCK Hpre).
    -  
      destruct (SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) disp
                  SysState.SEEK_CUR) as [[r e'] s'] eqn:HLS.
      destruct (Z.eq_dec r (-1)) as [Er|Er].
      + subst r.
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC9U.gzseek64_copy_fail_post ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3
                 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B
                 disp pos e' s' Ha1 Ha2 Hw32 HP HLS Hpre Hbnd).
      + destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRewindWalkU.sys_lseek_ok_any_e _ _
                    (DslZlibS.zt_errno (DState.d_t d)) _ _ _ _ _ _ HLS Er) as [HLS' Ee].
        subst e'.
        destruct (gz_msg g) as [|b sm] eqn:Em.
        * exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC10U.gzseek64_copy_nomsg_post ra sp gp tp t0 t1 t2 s0 s1 a0 a1
                   a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B
                   disp pos r s' Ha1 Ha2 Hw32 HP HLS' Er Em Hpre Hbnd).
        *  
          exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC11U.gzseek64_copy_msg_post rc
                   (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_freeE.rfree_spec_e rc)
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRheapLawsU.gz_rheap_below_U
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRewindU.rw_heap_apart_xsys
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.GzTsysLawsU.gz_rheap_tsys_U
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.GzTsysLawsU.gz_rauxv_tsys_U
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRewindU.rw_tsys_below
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.GzRpresLawsU.gz_rpres_xU
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallInstSU.gz_sched_belowSU
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.GzTsysLawsU.gz_sched_apart_tsys_U
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRewindU.rw_sched_dstate
                   ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                   F fc m st d LB LBL p g offset whence lo B disp pos r s' b sm Ha1 Ha2 Hw32 HP HLS' Er Em Hpre Hbnd).
    -  
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC13U.gzseek64_back_post ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5
               a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B pos
               Ha1 Ha2 Hw32 HP (HBK pos eq_refl) Hpre Hbnd).
    -  
      assert (CK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC3U.seek_ok_checks g whence)
        by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC3U.plan_checks g offset whence); rewrite HP; discriminate).
      destruct CK as ([MR|MW] & _ & _).
      + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC8U.gzseek64_read_tail_post ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2
                 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B pos
                 Ha1 Ha2 Hw32 HP MR Hpre Hbnd).
      + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC7U.gzseek64_write_tail_post ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2
                 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B pos
                 Ha1 Ha2 Hw32 HP MW Hpre Hbnd).
  Qed.
End SkAll.

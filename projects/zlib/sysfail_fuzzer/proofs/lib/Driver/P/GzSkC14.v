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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS RMalloc_iface RMallocTree RMallocRep SchedRepS ArmStmtS
  GzRheapLawsP GzCallInstS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres GzTsysLawsP GzRpresLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSkC3 GzSkC5 GzSkC6 GzSkC7 GzSkC8
  GzSkC9 GzSkC10 GzSkC11 GzSkC13.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation SCHED := (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj).

Lemma seek_ok_checks_dec : forall g wh, GzSkC3.seek_ok_checks g wh \/ ~ GzSkC3.seek_ok_checks g wh.
Proof.
  intros g wh. unfold GzSkC3.seek_ok_checks.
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
      @GzSeekPS.gz_seek_pre rc psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
        RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC
        8240 GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      implM psegsS (GzSeekPS.gzseek64_z g offset whence d) st
        (GzSeekPS.gz_seek_post psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
           SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok GzRepsC.gz_defrepC GzRepsC.gz_infrepC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzseek64) fc None m (seg_rom psegsS)).
  Proof using rc.
    intros until B. intros Ha1 Ha2 Hw32 HBK Hpre.
    destruct (GzSeekM.gzseek64_plan g offset whence) as [| disp pos | pos | pos] eqn:HP.
    -  
      destruct (seek_ok_checks_dec g whence) as [CK|NCK].
      + exact (GzSkC6.gzseek64_refuse_post ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B Ha1 Ha2 Hw32 HP CK Hpre).
      + exact (GzSkC5.gzseek64_refuse_pre ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B Ha1 Ha2 Hw32 HP NCK Hpre).
    -  
      destruct (SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) disp
                  SysState.SEEK_CUR) as [[r e'] s'] eqn:HLS.
      destruct (Z.eq_dec r (-1)) as [Er|Er].
      + subst r.
        exact (GzSkC9.gzseek64_copy_fail_post ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B disp pos e' s' Ha1 Ha2 Hw32 HP HLS Hpre).
      + destruct (GzRewindWalkP.sys_lseek_ok_any_e _ _ (DslZlibS.zt_errno (DState.d_t d)) _ _ _ _ _ _ HLS Er) as [HLS' Ee].
        subst e'.
        destruct (gz_msg g) as [|b sm] eqn:Em.
        * exact (GzSkC10.gzseek64_copy_nomsg_post ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                   s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B disp pos r s' Ha1 Ha2 Hw32 HP HLS' Er
                   Em Hpre).
        * eapply GzSkC11.gzseek64_copy_msg_post.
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
      exact (GzSkC13.gzseek64_back_post ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B pos Ha1 Ha2 Hw32 HP (HBK pos eq_refl) Hpre).
    -  
      assert (CK : GzSkC3.seek_ok_checks g whence)
        by (apply (GzSkC3.plan_checks g offset whence); rewrite HP; discriminate).
      destruct CK as ([MR|MW] & _ & _).
      + exact (GzSkC8.gzseek64_read_tail_post ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B pos Ha1 Ha2 Hw32 HP MR Hpre).
      + exact (GzSkC7.gzseek64_write_tail_post ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B pos Ha1 Ha2 Hw32 HP MW Hpre).
  Qed.
End SkAll.

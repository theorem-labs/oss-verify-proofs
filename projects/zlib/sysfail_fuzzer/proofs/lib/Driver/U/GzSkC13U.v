(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzSeekM GzBoundS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSeekSU GzSeekSUK GzRepsC AddrUS RMalloc_iface RMallocTree RMallocRep
  SchedRepSU ArmStmtSU GzSkStackU GzRewindWalkU GzRewindCaseU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSkW4U GzSkC3U GzSkC12U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation SCHED := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj).

Section SkBackAll.
  Context {rc : runConstT}.

  Lemma gzseek64_back_post :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list MallocBlocks.block) (p : Z)
           (g : gzst) (offset whence lo B pos : Z),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkBack pos -> 0 <= pos ->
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
    intros until pos. intros Ha1 Ha2 Hw32 HP Hpos0 Hpre Hbnd.
    assert (CK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC3U.seek_ok_checks g whence)
      by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC3U.plan_checks g offset whence); rewrite HP; discriminate).
    destruct CK as (Hm & Herr & Hwh).
    assert (EM : gz_mode g = GZ_READ).
    { pose proof HP as HP0.
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC3U.plan_after_checks g offset whence (conj Hm (conj Herr Hwh)))
        in HP0.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkW4U.ovf_refuse _ _ _) in HP0; [discriminate|].
      cbv beta iota zeta in HP0.
      destruct ((gz_mode g =? GZ_READ) && (gz_how g =? COPY)); [discriminate|].
      destruct (_ <? gz_pos g); [|discriminate].
      destruct (gz_mode g =? GZ_READ) eqn:E; [apply Z.eqb_eq in E; exact E| discriminate]. }
    assert (HOK : GzSeekM.gzrewind_ok g = true).
    { unfold GzSeekM.gzrewind_ok, GzSeekM.Z_BUF_ERROR. rewrite EM, Z.eqb_refl. cbn [andb].
      destruct Herr as [E|E]; rewrite E; reflexivity. }
    destruct (SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) (gz_start g)
                SysState.SEEK_SET) as [[r e'] s'] eqn:HLS.
    destruct (Z.eq_dec r (-1)) as [Er|Er].
    - subst r.
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC12U.seek_back_seq ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B pos (-1, g)
               (DState.d_alloc_n d) s' e' [] Ha1 Ha2 Hw32 HP Hpos0 Hpre
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRewindCaseU.rewind_lsfail_run ZHooksD.G0 g d e' s' HOK HLS)
               (or_introl eq_refl) Hbnd).
    - destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRewindWalkU.sys_lseek_ok_any_e _ _
                  (DslZlibS.zt_errno (DState.d_t d)) _ _ _ _ _ _ HLS Er) as [HLS' Ee].
      subst e'.
      destruct (gz_msg g) as [|b sm] eqn:Em.
      + assert (HF : gz_msg_freed g = None) by (unfold gz_msg_freed; rewrite Em; reflexivity).
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC12U.seek_back_seq ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6
                 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B pos
                 (0, gz_reset_m g) (DState.d_alloc_n d) s' (DslZlibS.zt_errno (DState.d_t d)) [] Ha1 Ha2 Hw32 HP Hpos0 Hpre
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRewindCaseU.rewind_ok_run ZHooksD.G0 g d r s' HOK HLS' Er HF)
                 (or_intror eq_refl) Hbnd).
      + assert (HF : gz_msg_freed g = Some b)
          by (unfold gz_msg_freed; rewrite Em; destruct Herr as [E|E]; rewrite E; reflexivity).
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzSkC12U.seek_back_seq ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6
                 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g offset whence lo B pos
                 (0, gz_reset_m g) (DState.d_alloc_n d) s' (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b] Ha1 Ha2 Hw32 HP
                 Hpos0 Hpre (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRewindCaseU.rewind_msg_run ZHooksD.G0 g d r s' b HOK HLS'
                 Er HF) (or_intror eq_refl) Hbnd).
  Qed.
End SkBackAll.

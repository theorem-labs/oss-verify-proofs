(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Frame Step MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL GzWrite_m ZHooksS GzErrorS StrError GzipResetModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS ZliftSKitP.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLoopFuel GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA GzDeflCvSA GzCallInstSA GzRepsCA GzWriteSA AsanW.AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipLoopLiftA GzipLoopRunA GzipLoopSourceA GzipOutputWriteA GzipRuntimePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14 ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipLoopCompleteA GzipLoopSetupA GzipLoopRoundA GzipResetStartA GzipCompressedStartA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
Import ListNotations.
Local Open Scope Z_scope.
Module NativeLayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section Complete.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation cpre := (@GzDeflCvSA.cpreA rc (Heap.AHEAP AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA
    ArmStmtSA.atraces_okA (fun L => Heap.aresv_ok L resv)).
  #[local] Abbreviation handle := (GzWriteSA.gz_whandle_cA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).

  #[local] Abbreviation finished := (@GzWriteSA.gz_c_post_cA rc (Heap.AHEAP AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA
    GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).

  #[local] Abbreviation ds := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
  Variables D T lo B p flush : Z.
  Variables (L : NativeLayout.alayout) (R : footprint) (LB LBL : list (AsanCtrl.aptr*Z*Z)) (FK : list NativeLayout.ablock).
  Variables (m0 : word -> option byte) (st : ModelA.PStateA) (d0 : ds) (g0 : gzst).
  Variables caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word.
  Variable fc0 : bv 32.
  Let source := GzipLoopSourceA.baseline L R m0 d0 LB LBL FK sp tp p g0.
  Let result := finished D caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB LBL FK lo B p m0 R g0 d0.
  Hypothesis fits : GzipOutputWriteA.needed <= D.
  Hypothesis flags : 0 <= flush <= 5.
  Hypothesis pre : cpre D T L R m0 st d0 LB LBL FK caller sp tp fc0 lo B.
  Hypothesis pin : GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m0 tp.
  Hypothesis original : handle m0 d0 LBL p g0.

  Hypothesis ticks : GzOpenS.GZERROR_TICKS <= T.

  Lemma input_after_reset g ext :
    gz_size (GzCompModelL.comp_g0 g)=gz_size g /\ gz_direct (GzCompModelL.comp_g0 g)=gz_direct g /\
    gz_reset (GzCompModelL.comp_g0 g)=0 /\ gz_avail_in (GzCompModelL.comp_g0 g)=gz_avail_in g /\
    GzWrite_m.in_src (GzCompModelL.comp_g0 g) ext=GzWrite_m.in_src g ext.
  Proof.
    unfold GzCompModelL.comp_g0,GzWrite_m.reset_strm. destruct (gz_reset g =? 0) eqn:reset.
    - apply Z.eqb_eq in reset. repeat split; auto.
    - destruct (gz_strm g) as [|z ds0|z is]; try (repeat split; reflexivity).
      destruct (Api14.deflateReset14_m ds0 (ZIface.mkZCall [] 0 z)); repeat split; reflexivity.
  Qed.

  Lemma from_ready d g ja jb extra ms :
    let frame := GzipCompressedStartA.setup_frame ja jb extra (wz flush) p caller s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 in
    gz_size g<>0 -> gz_direct g=0 ->
    GzipResetStartA.ready D sp gp tp L R LB LBL FK lo B m0 st d0 g0 p d g flush frame ms ->
    evtF psegsAS R (fun next => exists first last,
      GzipCompressedStartA.layout first last p flush caller s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 /\
      GzipLoopRoundA.loop D L R LB LBL FK lo B m0 st d0 g0 p d (GzCompModelL.comp_g0 g) flush 0 first last sp gp tp next) ms.
  Proof.
    intros frame size direct (m & fc & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
      scratch & kept & r10 & lastreg & t3 & t4 & t5 & t6 & F & point & saved & ->).
    pose proof (input_after_reset g []) as (s & dr & _).
    assert (room : 288<=D) by (pose proof fits; assert (288<=GzipOutputWriteA.needed) by (apply Z.leb_le; reflexivity); lia).
    eapply (GzipLoopSetupA.from_reset resv D T) with (extra:=extra); first [exact room|exact pre|exact pin|exact original|
      now rewrite s|now rewrite dr|exact point|exact saved].
  Qed.

  Theorem initialized ext t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F :
    gz_size g0<>0 -> gz_direct g0=0 -> gz_finish g0=0 -> gz_reset g0<>0 -> source g0 ext ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (GzWriteSA.gz_comp_zA resv g0 ext flush d0) st result
      (MS (mkR caller sp gp tp t0 t1 t2 s0 s1 (wz p) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz AddrAS.f_gz_comp) fc0 None m0 (seg_rom psegsAS)).
  Proof.
    intros size direct finish reset input.
    assert (room : 288+4208<=D) by (pose proof fits; assert (288+4208<=GzipOutputWriteA.needed) by (apply Z.leb_le; reflexivity); lia).
    assert (cases : (gz_avail_in g0=0 /\ flush=0) \/ (gz_avail_in g0<>0 \/ flush<>0)).
    { destruct (Z.eq_dec (gz_avail_in g0) 0), (Z.eq_dec flush 0); tauto. }
    destruct cases as [[empty zero]|work].
    { subst flush; eapply (GzipCompressedStartA.idle resv D T); first [lia|assumption]. }
    set (fresh := GzCompModelL.comp_g0 g0).
    pose proof (input_after_reset g0 ext) as (size' & direct' & reset' & ai' & src').
    fold fresh in size',direct',reset',ai',src'.
    destruct (GzipLoopRunA.input_facts D lo B p flush L R LB LBL FK m0 st d0 g0 caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      flags original ext size input) as (ai & len & bytes).
    unfold GzWriteSA.gz_comp_zA.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftTblA.zliftS_eqrunA with
      (m1:=fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m fresh ext flush).
    { symmetry; apply GzipResetModel.reset_work; assumption. }
    eapply GzipLoopLiftA.from_traversal; [congruence|congruence|unfold fresh; now rewrite GzCompModelL.comp_g0_fin|exact reset'|].
    eapply evtF_cut; [exact (GzipCompressedStartA.start resv D T L R LB LBL FK lo B m0 st d0 g0 p (wz flush)
      caller sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc0
      ltac:(lia) size direct pre original)|].
    intros ms (m1 & ja & jb & extra & u & v & w & post & state & frame & _ & _ & machine).
    unfold GzipCompressedStartA.next_pc in machine; rewrite finish in machine; subst ms.
    assert (point : GzipLoopRoundA.checkpoint D sp tp L R LB LBL FK lo B m0 st d0 g0 p m1 d0 g0 fc0)
      by (split; [exact post|]; split; [exact state|]; repeat split; reflexivity).
    eapply evtF_cut; [eapply (GzipResetStartA.at_test resv D T L R LB LBL FK lo B m0 m1 st d0 d0 g0 g0 p caller sp gp tp fc0 fc0
            ja jb extra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 caller t0 t1 t2 s0 s2 s3 s5 s10 s11 u v w a3 a4 a5 a6 a7 t3 t4 t5 t6 F flush);
          first [exact room|exact size|exact direct|exact ai|exact flags|right; exact work|exact pre|exact pin|exact original|exact point|exact frame]|].
    intros ms ready; eapply evtF_cut; [exact (from_ready _ _ _ _ _ _ size direct ready)|].
    intros ms1 (first & last & layout & loop).
    assert (well : GzWriteRun.gz_wokwc fresh).
    { destruct loop as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & checkpoint & _);
        exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj1 (proj1 (proj2 checkpoint)))))))). }
    assert (ends : GzCompModelL.comp_fl_endsx flush (GzWrite_m.dfuel fresh) fresh ext=true)
      by (eapply GzipLoopFuel.initial; [exact flags|exact well|congruence|congruence|lia|exact reset'|congruence|now rewrite src']).
    eapply evtF_cut.
    - eapply (GzipLoopRunA.traverse resv D T lo B p flush L R LB LBL FK m0 st d0 g0 caller sp gp tp
        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc0 fits flags pre pin original last (GzWrite_m.dfuel fresh) fresh ext 0 d0 first ms1);
        [exact ends|congruence|congruence|lia|symmetry; apply ZliftSKitP.zexit_gs0|apply GzipResetStartA.baseline; exact input|exact layout|exact loop].
    - intros last_ms (co & h & tail & d1 & run & exit & ended); apply evtF_done; exists co,h,tail,(ZHooksS.gs0 d1).
      split; [exact run|]. eapply (GzipLoopCompleteA.terminal resv D T); eassumption.
  Qed.
End Complete.

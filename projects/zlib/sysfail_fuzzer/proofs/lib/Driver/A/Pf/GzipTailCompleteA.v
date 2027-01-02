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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDirectLiftA GzipTailLiftA GzipResetCompleteA GzipLoopFinishA GzipLiveInputA GzipInputCursorA GzipFlagStoreA GzipCompEntryA GzCompPfA GzCompPf4A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import GzHandleSA.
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

  #[local] Abbreviation entry := (GzipCompEntryA.gzcm_entryA (Heap.AHEAP AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => Heap.aresv_ok L resv) GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
    GzCallInstSA.gzc_sys_pre_lawA (GzCallInstSA.gzc_aheap_below_lawA AI) (GzCallInstSA.gzc_aheap_fp_lawA AI)
    GzCallInstSA.gzc_rt_shbase_lawA (GzCallInstSA.gzc_aheap_above_imgA AI)).

  Lemma from_test g d m fc ext ja jb extra link t0 t1 t2 r8 r18 r19 r21 r26 r27 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F :
    let SP:=bv_unsigned sp in
    let frame:=GzipCompressedStartA.setup_frame ja jb extra (wz flush) p caller s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 in
    gz_size g<>0 -> gz_direct g=0 -> d=ZliftSKitP.zexit (ZHooksS.gs0 d) d0 -> source g ext ->
    GzipLoopRoundA.checkpoint D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc ->
    rw_cells psegsAS m (SP-288) frame ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R
      (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
        (fun hk => GzWrite_m.gz_comp_tail hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush) d) st result
      (GzipResetStartA.site GzCompPf2A.GZC_608 link SP gp tp t0 t1 t2 r8 p flush a0 a1 a2 a3 a4 a5 a6 a7 r18 r19 r21 r26 r27 t3 t4 t5 t6 F fc m).
  Proof.
    intros SP frame size direct exit input point slots.
    pose proof point as (post & state & sched & cfg & alloc & blocks & size_eq & self_eq & ids).
    assert (room : 288+4208<=D) by (pose proof fits; assert (288+4208<=GzipOutputWriteA.needed) by (apply Z.leb_le; reflexivity);lia).
    assert (current : GzipLoopSourceA.baseline L R m d LB LBL FK sp tp p g g ext).
    { intros a ptr active. destruct (input a ptr active) as [old apart]. split.
      - eapply GzipLiveInputA.across; [exact pre|lia|exact post|exact old|exact apart|].
        eapply GzipInputCursorA.app_memory; [exact (proj1 (proj1 pre))|exact original].
      - unfold gzfpA. rewrite blocks,ids,self_eq. exact apart. }
    destruct (GzipLoopRunA.input_facts D lo B p flush L R LB LBL FK m st d g caller sp gp tp
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 flags (proj1 state) ext size current) as (ai & len & bytes).
    assert (cases : (gz_reset g<>0 /\ gz_avail_in g=0 /\ flush=0) \/ (gz_reset g=0 \/ gz_avail_in g<>0 \/ flush<>0)).
    { destruct (Z.eq_dec (gz_reset g) 0), (Z.eq_dec (gz_avail_in g) 0), (Z.eq_dec flush 0); tauto. }
    destruct cases as [[pending [empty zero]]|work].
    - subst flush. eapply GzipDirectLiftA.updated with (r:=(0,g,ext)) (g:=ZHooksS.gs0 d).
      + unfold GzWrite_m.gz_comp_tail. rewrite (proj2 (Z.eqb_neq _ _) pending),empty. reflexivity.
      + reflexivity.
      + rewrite ZliftSKitP.zexit_gs0. pose proof original as (_ & rep0 & _ & _ & owned).
        destruct (entry D T 288 L R m0 st d0 LB LBL FK caller sp tp fc0 lo B p g0 ltac:(lia) pre rep0 owned)
          as (_ & _ & (low & _ & high & _ & _) & (img & extent) & _ & _ & fp & (pos & _) & _).
        fold SP in low,high,extent.
        pose proof (proj1 state) as (mode & rep & _ & (((_ & _ & _ & _ & _ & _ & reset & _) & _) & _) & _).
        destruct (GzipCompEntryA.gzcm_fieldsA _ _ _ _ _ _ rep) as (_ & _ & avail_cell & _ & block).
        destruct (GzipFlagStoreA.fields _ _ _ _ _ _ rep mode) as [reset_cell _].
        pose proof (rw_cells_merge psegsAS m (SP-288) [] (firstn 3 frame) (skipn 3 frame) slots) as saved.
        rewrite empty in avail_cell. unfold GzipResetStartA.site.
        eapply (GzCompPf4A.gzc_p608A R _ p (gz_reset g) 0 0 SP m F fc);
          [exact img|exact pos|exact block|exact fp|exact reset_cell|clear -reset;lia|exact avail_cell|lia|lia|contradiction| |intros _ [h|h]; contradiction].
        intros _ _ _ u v. eapply GzCompPfA.gzc_p1708A; [exact img|].
        eapply GzipLoopFinishA.return_code; first [exact img|exact extent|exact low|exact high|exact saved|exact post|exact blocks|exact state].
    - eapply GzipTailLiftA.from_traversal; [exact work|].
      eapply evtF_cut; [eapply (GzipResetStartA.at_test resv D T L R LB LBL FK lo B m0 m st d0 d g0 g p caller sp gp tp fc0 fc
            ja jb extra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 link t0 t1 t2 r8 r18 r19 r21 r26 r27 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F flush);
          first [exact room|exact size|exact direct|exact ai|exact flags|exact work|exact pre|exact pin|exact original|exact point|exact slots]|].
      intros ms ready; eapply evtF_cut; [eapply (GzipResetCompleteA.from_ready resv D T); first [exact fits|exact pre|exact pin|exact original|exact size|exact direct|exact ready]|].
      intros ms1 (first & last & layout & loop).
      set (fresh := GzCompModelL.comp_g0 g) in *. pose proof (GzipResetCompleteA.input_after_reset g ext) as (size' & direct' & reset' & ai' & src').
      fold fresh in size',direct',reset',ai',src'.
      assert (well : GzWriteRun.gz_wokwc fresh).
      { destruct loop as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & checkpoint & _);
        exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj1 (proj1 (proj2 checkpoint)))))))). }
      assert (ends : GzCompModelL.comp_fl_endsx flush (GzWrite_m.dfuel fresh) fresh ext=true)
        by (eapply GzipLoopFuel.initial; [exact flags|exact well|congruence|congruence|lia|exact reset'|congruence|now rewrite src']).
      eapply evtF_cut.
      + eapply (GzipLoopRunA.traverse resv D T lo B p flush L R LB LBL FK m0 st d0 g0 caller sp gp tp
          s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc0 fits flags pre pin original last (GzWrite_m.dfuel fresh) fresh ext 0 d first ms1);
          [exact ends|congruence|congruence|lia|exact exit|apply GzipResetStartA.baseline; exact input|exact layout|exact loop].
      + intros last_ms (co & h & tail & d1 & run & exit1 & ended); apply evtF_done; exists co,h,tail,(ZHooksS.gs0 d1).
        split; [exact run|]. pose proof (GzipLoopCompleteA.terminal resv D T lo B p flush L R LB LBL FK m0 st d0 g0 caller sp gp tp
          s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc0 fits flags pre pin original ticks co h tail d1 last last_ms exit1 ended) as done.
        unfold GzipLoopLiftA.terminal in *. replace (ZliftSKitP.zexit (ZHooksS.gs0 d1) d) with (ZliftSKitP.zexit (ZHooksS.gs0 d1) d0); [exact done|].
        rewrite exit at 1. reflexivity.
  Qed.
End Complete.

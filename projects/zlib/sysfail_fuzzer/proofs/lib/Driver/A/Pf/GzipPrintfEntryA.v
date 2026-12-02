(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List NArith ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA SASpFrame ArmStmtSA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzPrintfSwA GzVprintfSA GzStackDepthsSA LibRepFullA GzRepsCA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AInstanceFSA AMalloc_iface StdioFiles AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameOccA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA ArmFrameEntSA SspCellsA LibRepA DriverRuntimeKitA GzRhinvCA LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A48_proof GzipLocaleA GzArmCallSA
  GzArmCallSAf GzVprintfKitA GzVprintfTopLawsA GzipRuntimePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require SA_s0kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module D := GzStackDepthsSA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module Fk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Module Kit := DriverRuntimeKitA.
Module Stdio := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.StdioFiles.
Module Ssp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SspCellsA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := LibRepA.hpA.
Local Notation wz := (Z_to_bv 64).
Local Ltac layout := first [solve [apply Z.leb_le; vm_compute; reflexivity] | solve [apply Z.ltb_lt; vm_compute; reflexivity] | vm_compute; reflexivity].

Definition depth := GzPrintfSwA.GZPRINTF_DEPTH_A
  D.DEFL_STACK_SA D.TMALLOC_STACK_SA D.FREE_STACK_SA D.TSWRITE_STACK_SA D.GZERROR_STACK_SA
  D.MEMSET_STACK_SA D.STRERR_STACK_SA D.ERRNO_STACK_SA
  D.GZVACATE_STACK_SA D.AMEMMOVE_STACK_SA D.ICVSN_STACK_SA.

Section Entry.
  Context {rc : runConstT}.
  Local Notation call_pre resv :=
    (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi (H.AHEAP AI)
      C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA
      B.ATP C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun layout => H.aresv_ok layout resv)).

  Lemma runtime_pin F FB R d s m c la lib err :
    M.MemInvAo LR HP AI (arm_ctxA F FB) R d s m c la lib err ->
    (exists m0, Kit.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
    GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m (wz RATP_A).
  Proof.
    intros mem (m0 & (kit & _) & kept).
    assert (env : PenvA.penvA R m) by (unfold M.MemInvAo in mem; tauto).
    apply GzipRuntimePinA.make_pin.
    - exact (GzipLocaleA.pin0_after _ _ _ _ kept kit).
    - exact (proj1 (SA_s0kit.pfx_of_penv R m (proj1 env) (proj2 env))).
  Qed.

  Lemma ready resv F FB R d s m c la lib err sv fc k :
    SA_A48_proof.ctx48 resv F FB sv ->
    fpA (arm_ctxA F FB) R ->
    M.MemInvAo LR HP AI (arm_ctxA F FB) R d s m c la lib err ->
    dinv d -> d_alloc_n d + 42 < 2^31 -> frm0 fc -> (k < 9)%N ->
    (exists m0, Kit.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
    let ra := wz (SA_A48_proof.pf_ret48 k) in
    let sp := wz (ac_s1 F) in
    let tp := wz RATP_A in
    let fk := ac_fk (arm_ctxA F FB) in
    let blocks := GzCallA.gz_blocksA (ac_lb F ++ la) lib fk in
    call_pre resv depth GzVprintfSA.GZVPRINTF_TICKS_A (ac_L F) R m s d (ac_lb F ++ la) lib fk
      ra sp tp fc (ac_lo F) (ac_ab F) /\
    GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA m tp /\
    RtCellsA.rt_cellsA m /\ FrameOccA.sm_free (ac_L F) blocks 0 /\
    Fk.afake_rng (ac_L F) R /\ B.ablk (B.al_fake (ac_L F)) (B.al_fake (ac_L F)+Fk.FAKESZ) /\
    (exists canary, Stdio.ssp_cells m canary) /\
    (forall x, bv_unsigned sp-48 <= x < bv_unsigned sp -> ~GzCallA.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA tp x).
  Proof.
    intros (ctx & stack & _ & _ & res) fp mem inv room round kr (m0 & kit & kept) ra sp tp fk blocks.
    pose proof (proj1 kit) as oldpin. destruct kit as [_ oldptr].
    pose proof (GzipLocaleA.pin_after _ _ _ _ kept oldpin) as pin.
    pose proof mem as (_ & _ & _ & _ & _ & heap & _).
    assert (rt : RtCellsA.rt_cellsA m) by (unfold M.MemInvAo in mem; tauto).
    pose proof (Kit.runtime _ _ _ _ _ (Kit.arm_keep _ _ _ _ kept oldptr) heap rt) as runtime.
    assert (positive : 0 < depth) by layout.
    assert (fits : depth <= ARM_STACK_A-SA_DS_FRAME) by layout.
    assert (even : bv_unsigned ra mod 2 = 0).
    { assert (cases : k = 0%N \/ k = 1%N \/ k = 2%N \/ k = 3%N \/ k = 4%N \/ k = 5%N \/
                      k = 6%N \/ k = 7%N \/ k = 8%N) by lia.
      destruct cases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]; reflexivity. }
    pose proof (proj1 ctx) as sp32.
    assert (sp16 : ac_s1 F mod 16 = 0) by (unfold SA_DS_FRAME in stack; clear -sp32 stack; Z.div_mod_to_equations; lia).
    assert (blks : GzArmCallSA.LR_BLKS_lawSA LR).
    { intros mx dx ps ls libs lr. exact (proj2 (LibLawsStateA.LR_BLKS_lawA_ok
        ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA GzRepsCA.gz_defrepCA
        GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA mx dx ps ls libs lr)). }
    assert (pre := GzArmCallSA.minv_gz_call_preA resv LR HP AI RtCellsA.rt_cellsA (fun _ h => h)
      F FB R d s m c la lib err (ac_s1 F) depth GzVprintfSA.GZVPRINTF_TICKS_A ra fc
      ctx stack fp mem blks inv ltac:(rewrite (proj1 GzVprintfKitA.gzv_ticks_valA); exact room)
      res positive ltac:(lia) (Z.le_refl _) sp16 even round (GzCallA.gz_locale_pin_okA _ _ _ _ pin)).
    split.
    { destruct pre as [(hp & ls & ids & aux & ab & sy & ep & sc & lc & mi & rt0 & gs & sz & sw & fx & er) ex].
      split; [|exact ex]. repeat first [assumption|split]. }
    split; [exact pin|]. split; [exact rt|]. split.
    - unfold blocks, fk. rewrite GzArmCallSA.gz_blocks_armA.
      apply (ArmFrameEntSA.sm_free_LBa (arm_ctxA F FB) la lib 0).
      apply (push_sm_free_neqA F FB 0 SA_DS_FKC ltac:(unfold SA_DS_FKC; lia)).
      unfold actx_okA in ctx. tauto.
    - split; [unfold fpA in fp; tauto|]. split; [unfold actx_okA in ctx; tauto|]. split.
      + eapply Ssp.ssp_cellsA. rewrite <- AInstanceFSA.AI_SA_E. exact heap.
      + intros x range.
        pose proof ctx as (_ & lo & space & ab & addr & _).
        pose proof (@ATOP_range rc) as (bottom & _).
        assert (bounds : 0 <= ac_s1 F < 2^64 /\ ATOP_MIN <= ac_s1 F-48).
        { unfold SA_DS_FRAME, ARM_STACK_A in *. clear -lo space ab addr bottom stack. unfold ATOP_MIN in *. lia. }
        unfold sp in range. rewrite unsigned_lit in range by exact (proj1 bounds).
        eapply (GzArmCallSAf.xoffb_ok ATOP_MIN (2^47-ATOP_MIN) x); [layout|].
        destruct bounds as [_ lower]. unfold SA_DS_FRAME in stack. clear -range lower stack ab addr. lia.
  Qed.
End Entry.

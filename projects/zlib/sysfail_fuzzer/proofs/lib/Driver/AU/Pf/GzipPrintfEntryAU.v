(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List NArith ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ArmStmtSAU RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzVprintfSAU LibRepFullA GzRepsCAU ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AInstanceFSAU AMalloc_iface StdioFiles AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ArmFrameEntSA SspCellsA LibRepA DriverRuntimeKitA GzRhinvCAU LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A53_state GzipPrintfDispatchAU GzipPrintfOuterDepthAU GzArmCallSAU
  GzArmCallFsAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SAU_s0kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Fk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Kit := DriverRuntimeKitA.
Module Stdio := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.StdioFiles.
Module Ssp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SspCellsA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := LibRepA.hpA.
Local Notation wz := (Z_to_bv 64).
Local Ltac layout := first [solve [apply Z.leb_le; vm_compute; reflexivity] | solve [apply Z.ltb_lt; vm_compute; reflexivity] | vm_compute; reflexivity].

Definition depth := GzipPrintfOuterDepthAU.depth.

Section Entry.
  Context {rc : runConstT}.
  Local Notation call_pre resv :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi (H.AHEAP AI)
      C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA
      B.ATP C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun layout => H.aresv_ok layout resv)).

  Lemma runtime_pin F FB R d s m c la lib err :
    M.MemInvAo LR HP AI (arm_ctxA F FB) R d s m c la lib err ->
    Kit.kit m ->
    GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m (wz RATP_A).
  Proof.
    intros mem kit.
    assert (env : PenvA.penvA R m) by (unfold M.MemInvAo in mem; tauto).
    apply GzipRuntimePinAU.make_pin.
    - exact (proj2 (proj1 kit)).
    - exact (proj1 (SAU_s0kit.pfx_of_penv R m (proj1 env) (proj2 env))).
    - exact (proj2 kit).
  Qed.

  Lemma ready resv F FB R d s m c la lib err sv fc k :
    SAU_A53_state.ctx53 resv F FB sv ->
    fpA (arm_ctxA F FB) R ->
    M.MemInvAo LR HP AI (arm_ctxA F FB) R d s m c la lib err ->
    dinv d -> d_alloc_n d + 42 < 2^31 -> frm0 fc -> (k < 9)%N ->
    Kit.kit m ->
    let ra := wz (GzipPrintfDispatchAU.return_address k) in
    let sp := wz (ac_s1 F) in
    let tp := wz RATP_A in
    let fk := ac_fk (arm_ctxA F FB) in
    let blocks := GzCallAU.gz_blocksA (ac_lb F ++ la) lib fk in
    call_pre resv depth GzVprintfSAU.GZVPRINTF_TICKS_A (ac_L F) R m s d (ac_lb F ++ la) lib fk
      ra sp tp fc (ac_lo F) (ac_ab F) /\
    GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU m tp /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m /\ FrameOccA.sm_free (ac_L F) blocks 0 /\
    Fk.afake_rng (ac_L F) R /\ B.ablk (B.al_fake (ac_L F)) (B.al_fake (ac_L F)+Fk.FAKESZ) /\
    (exists canary, Stdio.ssp_cells m canary) /\
    (forall x, bv_unsigned sp-48 <= x < bv_unsigned sp -> ~GzCallAU.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA tp x).
  Proof.
    intros (ctx & stack & _ & _ & res) fp mem inv room round kr kit ra sp tp fk blocks.
    pose proof (proj1 (proj2 (proj1 kit))) as pin.
    pose proof mem as (_ & _ & _ & _ & _ & heap & _).
    assert (rt : C.gzc_rt_cellsA m).
    { unfold M.MemInvAo in mem. repeat first [exact (proj1 mem)|apply proj2 in mem]. }
    assert (positive : 0 < depth) by layout.
    assert (fits : depth <= ARM_STACK_A-SAU_DS_FRAME) by layout.
    assert (even : bv_unsigned ra mod 2 = 0).
    { assert (cases : k = 0%N \/ k = 1%N \/ k = 2%N \/ k = 3%N \/ k = 4%N \/ k = 5%N \/
                      k = 6%N \/ k = 7%N \/ k = 8%N) by lia.
      destruct cases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]; reflexivity. }
    pose proof (proj1 ctx) as sp32.
    assert (sp16 : ac_s1 F mod 16 = 0) by (unfold SAU_DS_FRAME in stack; clear -sp32 stack; Z.div_mod_to_equations; lia).
    assert (blks : GzArmCallSAU.LR_BLKS_lawSA LR).
    { intros mx dx ps ls libs lr. exact (proj2 (LibLawsStateA.LR_BLKS_lawA_ok
        ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA GzRepsCAU.gz_defrepCA
        GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA mx dx ps ls libs lr)). }
    assert (pre := GzArmCallSAU.minv_gz_call_preA resv LR HP AI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA (fun _ h => h)
      F FB R d s m c la lib err (ac_s1 F) depth GzVprintfSAU.GZVPRINTF_TICKS_A ra fc
      ctx stack fp mem blks inv ltac:(change (d_alloc_n d+42<2^31);exact room)
      res positive ltac:(lia) (Z.le_refl _) sp16 even round (GzCallAU.gz_locale_pin_okA _ _ _ _ pin)).
    split.
    { destruct pre as [(hp & ls & ids & aux & ab & sy & ep & sc & lc & mi & rt0 & gs & sz & sw & fx & er) ex].
      split; [|exact ex]. repeat first [assumption|split]. }
    split; [exact pin|]. split; [exact rt|]. split.
    - unfold blocks, fk. rewrite GzArmCallSAU.gz_blocks_armA.
      apply (ArmFrameEntSA.sm_free_LBa (arm_ctxA F FB) la lib 0).
      apply (push_sm_free_neqA F FB 0 SAU_DS_FKC ltac:(unfold SAU_DS_FKC; lia)).
      unfold actx_okA in ctx. tauto.
    - split; [unfold fpA in fp; tauto|]. split; [unfold actx_okA in ctx; tauto|]. split.
      + eapply Ssp.ssp_cellsA. rewrite <- AInstanceFSAU.AI_SA_E. exact heap.
      + intros x range.
        pose proof ctx as (_ & lo & space & ab & addr & _).
        pose proof (@ATOP_range rc) as (bottom & _).
        assert (bounds : 0 <= ac_s1 F < 2^64 /\ ATOP_MIN <= ac_s1 F-48).
        { unfold SAU_DS_FRAME, ARM_STACK_A in *. clear -lo space ab addr bottom stack. unfold ATOP_MIN in *. lia. }
        unfold sp in range. rewrite unsigned_lit in range by exact (proj1 bounds).
        eapply (GzArmCallFsAU.xoffb_ok ATOP_MIN (2^47-ATOP_MIN) x); [layout|].
        destruct bounds as [_ lower]. unfold SAU_DS_FRAME in stack. clear -range lower stack ab addr. lia.
  Qed.
End Entry.

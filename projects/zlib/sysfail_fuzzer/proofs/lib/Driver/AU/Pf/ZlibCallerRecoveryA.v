(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ZlibCallerBytesA ZlibCallerLibraryA ZlibCallerScratchA ZlibCallerRegionsA ZlibCallerInvariantA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts DslZlibS.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Cells Bytes Arr InitMem SysStep MState RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA ShadowA LayoutA StackA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFpZone AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KillKitSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcStmtSAE.
Import ListNotations.
Local Open Scope Z_scope.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Alloc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Opened := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcStmtSAE.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation mem := (word -> option byte).
Module Keep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKitSA.
Module Bytes := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ZlibCallerBytesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
Section Restore.
  Context {rc : runConstT}.
  Lemma restore F fb R R' d ticked log s s' m m' c LA LBL er LA0 p1 p2 p3 p4 A1 A2 A3 A4 cap dlc slc out junk :
    let D := ZHooksSFacts.zc_errno_fix log ticked in
    actx_okA F -> ac_sp F = ac_s1 F+SAU_DS_FRAME -> Block.ablk fb (fb+1024) ->
    Opened.MemInvAo LR HP AI (arm_ctxA F fb) R d s m c LA LBL er ->
    LA=LA0++[(p4,A4,32784);(p3,A3,32784);(p2,A2,16400);(p1,A1,8208)] ->
    0<=cap<=16384 -> fb+32<=dlc /\ dlc+8<=fb+864 -> (fb+32<=slc /\ slc+8<=fb+864) \/ slc=0 ->
    (forall a, 0<=a<2^64 -> Alloc.aclient_addr (Alloc.aci AI) (LBa (arm_ctxA F fb) LA LBL) (ac_s1 F) a ->
      ~ C.zcXA (A2+16) cap dlc slc a -> Bytes.kept m m' a) ->
    AFpZone.fpk (ac_L F) R R' -> Alloc.AHEAP AI (ac_L F) R' (psa_m s') (LBa (arm_ctxA F fb) LA LBL) m' ->
    psa_so s'=psa_so s -> aef_cells segs PAEF_BLOCK PAEF_EXT m' ticked -> mem_inv segs m' -> RtCellsA.rt_cellsA m' ->
    rw_cells segs m' RERRNO_A [C4 (if ZHooksS.has_deny log then wz 12 else er)] -> stk segs m' (ac_lo F) (ac_s1 F) ->
    ticked=sd_alloc_n d (d_alloc_n ticked) -> vm_wf D -> zlength out<=cap ->
    rw_cells segs m' (A2+16) [CB (length out) (to_bytes out); CB (Z.to_nat (cap-zlength out)) junk] ->
    Opened.MemInvAo LR HP AI (arm_ctxA F fb) R' D s' m' c LA LBL (wz (DslZlibS.zt_errno (d_t D))).
  Proof.
    intros D ctx top fake before list cap_bound dl_range sl_range raw footprint heap' stdout aef inv runtime errno stack shape wf out_bound output.
    pose proof before as (_ & rel & _ & chain & scratch & heap & library & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & old_errno & _).
    destruct (Bytes.regions F fb R s m m' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 cap dlc slc fake ctx top heap list cap_bound
      dl_range sl_range raw) as (stack_bytes & _).
    destruct (ZlibCallerRegionsA.regions F fb R s m m' d c er LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 cap dlc slc fake ctx top heap
      list cap_bound dl_range sl_range before raw) as (image & shadow & machine & input & headers).
    assert (SCR : scratch_okA m' D LA).
    { apply (ZlibCallerScratchA.model_errno m' d ticked log LA); [|exact shape].
      exact (ZlibCallerScratchA.scratch F fb R s m m' d d LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 cap dlc slc out junk
        fake ctx top heap list cap_bound dl_range sl_range raw scratch eq_refl out_bound output). }
    assert (LIB : LR m' D (pws c) LA LBL).
    { apply (ZlibCallerLibraryA.tick_errno m' d ticked log); [|exact shape].
      eapply (ZlibCallerLibraryA.library F fb R R' s s' m m' d d (pws c) LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 cap dlc slc);
        first [assumption|reflexivity|eapply Opened.arena_chain_blocks_ofA;exact chain]. }
    assert (site : actx_siteA (arm_ctxA F fb)) by (apply actx_site_pushA;assumption).
    pose proof ctx as (sp32 & lower & depth & limit & upper & _). unfold SAU_DS_FRAME,ARM_STACK_A in *.
    assert (new_errno : wz (DslZlibS.zt_errno (d_t D)) = if ZHooksS.has_deny log then wz 12 else er).
    { unfold D,ZHooksSFacts.zc_errno_fix;rewrite shape. destruct (ZHooksS.has_deny log); [reflexivity|symmetry;exact old_errno]. }
    eapply (ZlibCallerInvariantA.opened (arm_ctxA F fb) R R' d D s s' m m' c LA LBL er _ (ac_s1 F));
      first [exact site|exact before|exact footprint|exact stack_bytes|exact image|exact shadow|exact machine|exact input|exact headers|
          exact heap'|exact stdout|exact inv|exact runtime|exact stack|exact wf|exact SCR|exact LIB|rewrite new_errno;exact errno|
          unfold D,ZHooksSFacts.zc_errno_fix;destruct (ZHooksS.has_deny log);first [exact aef|rewrite shape;first [exact rel|reflexivity]]|
          reflexivity|change (ac_lo F<=ac_s1 F);lia|change (ac_s1 F<=ac_sp F);lia].
  Qed.
End Restore.

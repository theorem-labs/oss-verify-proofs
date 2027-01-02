(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSerializationFrameAU ZlibCallerRecoveryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SAU_fr_RK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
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
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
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
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' -> Alloc.AHEAP AI (ac_L F) R' (psa_m s') (LBa (arm_ctxA F fb) LA LBL) m' ->
    psa_so s'=psa_so s -> aef_cells segs PAEF_BLOCK PAEF_EXT m' ticked -> mem_inv segs m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' ->
    rw_cells segs m' RERRNO_A [C4 (if ZHooksS.has_deny log then wz 12 else er)] -> stk segs m' (ac_lo F) (ac_s1 F) ->
    ticked=sd_alloc_n d (d_alloc_n ticked) -> vm_wf D -> zlength out<=cap ->
    rw_cells segs m' (A2+16) [CB (length out) (to_bytes out); CB (Z.to_nat (cap-zlength out)) junk] ->
    Opened.MemInvAo LR HP AI (arm_ctxA F fb) R' D s' m' c LA LBL (wz (DslZlibS.zt_errno (d_t D))).
  Proof.
    intros D ctx top fake before list cap_bound dl_range sl_range raw footprint heap' stdout aef inv runtime errno stack shape wf out_bound output.
    apply DriverAstrSerializationFrameAU.opened in before as [old buffer].
    apply DriverAstrSerializationFrameAU.opened. split.
    - exact (ZlibCallerRecoveryA.restore F fb R R' d ticked log s s' m m' c LA LBL er LA0 p1 p2 p3 p4 A1 A2 A3 A4 cap dlc slc out junk
             ctx top fake old list cap_bound dl_range sl_range raw footprint heap' stdout aef inv runtime errno stack shape wf out_bound output).
    - pose proof old as (_ & _ & _ & _ & _ & heap & _).
      destruct (Bytes.regions F fb R s m m' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 cap dlc slc fake ctx top heap list cap_bound
        dl_range sl_range raw) as (_ & _ & _ & statics & _).
      eapply SAU_fr_RK.astr_ok_keepSAU;[|exact buffer]. intros a inside.
      change (AddrAUS.d_sc_astr<=a<AddrAUS.d_sc_astr+40001) in inside.
      eapply statics;[unfold A_DSLC_LO, A_DSLC_HI;lia|unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA, PAEF_BLOCK;lia].
  Qed.
End Restore.

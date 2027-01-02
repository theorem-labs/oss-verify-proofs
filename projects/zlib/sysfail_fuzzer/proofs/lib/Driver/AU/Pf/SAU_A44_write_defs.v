(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From Stdlib Require Export ZArith NArith List Lia Bool Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Export BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Export Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Export Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame Bytes Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Export Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Export -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS GzErrorS ZHooksS SysState GzWrite_m StrError GzBoundS GzStateBlkA LibBlkMapA.
Export -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzWriteArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface AFpZone AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Export DAUSImg StdioFilesA RTlsA ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU GzCallAU GzCallInstSAU GzLeafStateAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzArmCallSAU SAU_A53_slot SAU_A53_state SAU_A44_pc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Export ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Export VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Export ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Abbreviation ds44 := (dstate AsanCtrl.aptr zt zobj).
Abbreviation blk44 := (AsanCtrl.aptr * Z * Z)%type.
Abbreviation footprint44 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Abbreviation w44 z := (Z_to_bv 64 z).
Abbreviation g44 := GzStateS.gzst.
Abbreviation defrep44 := (mem -> (N -> option blk44) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop).
Abbreviation infrep44 := (mem -> (N -> option blk44) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop).
Abbreviation readrep44 := (mem -> (N -> option blk44) -> Z -> g44 -> Prop).
Abbreviation lr44 := (mem -> ds44 -> list Z -> list blk44 -> list blk44 -> Prop).

Definition write_depth44 := GzWriteSAU.GZWRITEF_DEPTH_AU GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA
  GzStackDepthsSA.FREE_STACK_SA TrampSysStmt2SAU.WRITE_DEPTH_A GzStackDepthsSA.GZERROR_STACK_SA
  GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA StrErrorStmtSAU.STRERROR_DEPTH_AU GzStackDepthsSA.ERRNO_STACK_SA.
Lemma depth_room44 : 0 < write_depth44 /\ write_depth44 <= ARM_STACK_A - SAU_DS_FRAME.
Proof. split; [apply Z.ltb_lt | apply Z.leb_le]; vm_compute; reflexivity. Qed.

Definition write_len44 (sent : bool) (n : Z) := if sent then GzWriteArmS.GZW_SENT_LEN else n.
Definition write_model44 {rc : runConstT} RESV (g : g44) (bs : list Z) sent :=
  GzWriteSAU.gzwrite_zAU RESV g AddrAUS.d_sc_io bs (write_len44 sent (Z.of_nat (length bs))).
Definition write_blocks44 (librep : lr44) := forall m d ps LA LBL, librep m d ps LA LBL ->
  Permutation (map fst (d_blocks d)) (LibInvD.slots_blks (d_h d)) /\ LibRepA.lbl_relA (d_blocks d) LBL.

Section Contract.
  Context {rc : runConstT}.
  Definition write_postkit44 (AI : AMalloc_iface.AMallocIface) :=
    @GzCallAU.gz_call_postA rc psegsAUS (AMalloc_iface.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
      GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA rauxv_okA GzCallInstSAU.gzc_sys_cellsA
      GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA glob_shzSAU.
  Definition write_exit44 (AI : AMalloc_iface.AMallocIface) (gd : defrep44) (gi : infrep44) (gr : readrep44)
      F FB RNG (d : ds44) s m (LA LBL : list blk44) slot g pv n (sent : bool) s9 s10 s11
      (res : (Z*g44)*ds44) (s5 : PStateA) (RNG5 : footprint44) (ms5 : machine_state) :=
    let '((r,g'),d5) := res in
    let X := GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) LBL) pv g in
    exists m5 fc5 LBL5,
      SAU_A53_state.ret53 F FB (w44 (FB+192)) SAU_A44_pc.SA44_RET_GZW (w44 r) (w44 n) (w44 pv) (w44 (Z.b2z sent)) s9 s10 s11 fc5 m5 ms5 /\ frm0 fc5
      /\ write_postkit44 AI write_depth44 (w44 (ac_s1 F)) (w44 RATP_A) (ac_L F) RNG (ac_lb F ++ LA) LBL (ac_fk (arm_ctxA F FB)) X
           (ac_lo F) m s5 d5 m5 LBL5 fc5 (ac_ab F) RNG5
      /\ GzCallAU.gz_bkeepA d d5 LBL X /\ GzCallAU.gz_lkeepA d d5 LBL LBL5 /\ GzWriteSAU.gz_ahandleAU gd gi gr m5 d5 LBL5 pv g'
      /\ ZliftSRefileA.gz_refile_facts d d5 slot g g' 8 /\ GzArmCallSAU.zlift_exitA d d5 /\ psa_so s5 = psa_so s
      /\ d_alloc_n d <= d_alloc_n d5 <= d_alloc_n d + 8 /\ GzStateS.gz_s32 r /\ GzStateS.gz_mode g' = GzStateS.gz_mode g
      /\ GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g' <= GzBoundS.gz_sum g + GzBoundS.GZ_STEP /\ ZtInvU.ZT_ERRNO_RANGE d5.
End Contract.

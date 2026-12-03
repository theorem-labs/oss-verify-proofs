(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface AFpZone AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Export DASImg StdioFilesA RTlsA ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzStackDepthsSA GzWriteSA GzCallA GzCallInstSA GzStateA ZliftSRefileA GzWDepthBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzArmCallSA SA_A53_slot SA_A53_state SA_A44_pc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Export ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Export VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Export ArmStmtSA.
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

Definition write_depth44 := GzWriteSA.GZWRITEF_DEPTH_A GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA
  GzStackDepthsSA.FREE_STACK_SA GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA
  GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA.
Lemma depth_room44 : 0 < write_depth44 /\ write_depth44 <= ARM_STACK_A - SA_DS_FRAME.
Proof. split; [apply Z.ltb_lt | apply Z.leb_le]; vm_compute; reflexivity. Qed.

Definition write_len44 (sent : bool) (n : Z) := if sent then GzWriteArmS.GZW_SENT_LEN else n.
Definition write_model44 {rc : runConstT} RESV (g : g44) (bs : list Z) sent :=
  GzWriteSA.gzwrite_zA RESV g AddrAS.d_sc_io bs (write_len44 sent (Z.of_nat (length bs))).
Definition write_blocks44 (librep : lr44) := forall m d ps LA LBL, librep m d ps LA LBL ->
  Permutation (map fst (d_blocks d)) (LibInvD.slots_blks (d_h d)) /\ LibRepA.lbl_relA (d_blocks d) LBL.

Section Contract.
  Context {rc : runConstT}.
  Definition write_postkit44 (AI : AMalloc_iface.AMallocIface) :=
    @GzCallA.gz_call_postA rc psegsAS (AMalloc_iface.AHEAP AI) (GzCallInstSA.gzc_apresA AI)
      GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA rauxv_okA GzCallInstSA.gzc_sys_cellsA
      GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_rt_cellsA glob_shzSA.
  Definition write_exit44 (AI : AMalloc_iface.AMallocIface) (gd : defrep44) (gi : infrep44) (gr : readrep44)
      F FB RNG (d : ds44) s m (LA LBL : list blk44) slot g pv n (sent : bool) s9 s10 s11
      (res : (Z*g44)*ds44) (s5 : PStateA) (RNG5 : footprint44) (ms5 : machine_state) :=
    let '((r,g'),d5) := res in
    let X := GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) LBL) pv g in
    exists m5 fc5 LBL5,
      SA_A53_state.ret53 F FB (w44 (FB+192)) SA_A44_pc.SA44_RET_GZW (w44 r) (w44 n) (w44 pv) (w44 (Z.b2z sent)) s9 s10 s11 fc5 m5 ms5 /\ frm0 fc5
      /\ write_postkit44 AI write_depth44 (w44 (ac_s1 F)) (w44 RATP_A) (ac_L F) RNG (ac_lb F ++ LA) LBL (ac_fk (arm_ctxA F FB)) X
           (ac_lo F) m s5 d5 m5 LBL5 fc5 (ac_ab F) RNG5
      /\ GzCallA.gz_bkeepA d d5 LBL X /\ GzCallA.gz_lkeepA d d5 LBL LBL5 /\ GzWriteSA.gz_ahandleA gd gi gr m5 d5 LBL5 pv g'
      /\ ZliftSRefileA.gz_refile_facts d d5 slot g g' 8 /\ GzArmCallSA.zlift_exitA d d5 /\ psa_so s5 = psa_so s
      /\ d_alloc_n d <= d_alloc_n d5 <= d_alloc_n d + 8 /\ GzStateS.gz_s32 r /\ GzStateS.gz_mode g' = GzStateS.gz_mode g
      /\ GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g' <= GzBoundS.gz_sum g + GzBoundS.GZ_STEP /\ ZtInvU.ZT_ERRNO_RANGE d5.
End Contract.

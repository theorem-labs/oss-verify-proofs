(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Driver.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require F_syscalls.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StderrW0A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_mnPcA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require RDriverBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RDriver_ifaceSAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require SAUSpInv. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require SAUSpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AstrZeroA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
Local Notation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
Local Notation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
Local Notation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U.
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
Local Notation AMALLOC_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC.
Local Notation AFREE_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC.

 
Definition A_READ_STAGE : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_read_stage.
Definition A_READ_STAGE_LEN : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.dz_read_stage.
 
Definition A_MN_MALLOC_RAS : list Z := [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnPcA.AMAIN + 0x54; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnPcA.AMAIN + 0xa8].
Definition A_MN_FREE_RAS : list Z := [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnPcA.AMAIN + 0xcc; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnPcA.AMAIN + 0x1fc].
 
Definition A_MN_TR_RA : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnPcA.AMAIN + 0x174.
 
Definition A_MN_FRAME : Z := 80.
Definition MN_STACK_A : Z := A_MN_FRAME + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU.
 
Definition A_DZ_MALLOC_RA : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_zalloc + 0x68.

 
Definition PAEF_cellsIA (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) : Prop :=
  rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.PAEF_BLOCK [C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3); C4 (wz 0); C4 (wz 0)]
  /\ rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.PAEF_BLOCK + 16) [C8 (wz 0)]
  /\ rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.PAEF_EXT [CB 4096 (repeat (Z_to_bv 8 0) 4096)].

 
Definition dslc_cellsIA (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) : Prop :=
  rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl_alloc_armed [C1 (Z_to_bv 8 0)]
  /\ rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready [C1 (Z_to_bv 8 0)]
  /\ rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)]
  /\ rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in [C8 (wz 0)] /\ rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_out [C8 (wz 0)]
  /\ rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_dict [C8 (wz 0)] /\ rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_win [C8 (wz 0)].



Definition astr_okA (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (usp p : Z)
    (a : list byte) : Prop :=
  ~ In (Z_to_bv 8 0) a /\ bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m p (a ++ [Z_to_bv 8 0])
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m p (Z.of_nat (length a) + 1) /\ usp + 8 <= p /\ p + Z.of_nat (length a) + 1 <= 2 ^ 47
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG p (Z.of_nat (length a) + 1)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG p (Z.of_nat (length a) + 1)
   
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m p (Z.of_nat (length a) + 1)
   
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StderrW0A.str_slackA RNG m p (p + Z.of_nat (length a) + 1).



Definition amain_argvA (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (usp : Z)
    (argv : list (list byte)) : Prop :=
  (exists p0, rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (usp + 8) [C8 (wz p0)] /\ astr_okA RNG m usp p0 (nth 0 argv []))
  /\ (length argv = 2%nat ->
      exists p1, rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (usp + 16) [C8 (wz p1)] /\ astr_okA RNG m usp p1 (nth 1 argv [])).

 
Definition A_MN_EXIT_DEPTH : Z := 1104.

Section AMainStmt.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable runD : Z -> list Z -> list Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Variable glob_shzA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> Prop.
  Variable exit_kitA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> Prop.

   
  Definition amain_modelA (argv : list (list Z)) : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA Z :=
    main_modelD (Driver.io_S psa_so set_so_psa) (amallocD RESV) afreeD A_READ_STAGE runD argv.

   
  Record amain_preA (L : alayout) (RNG : footprint) (s : PStateA) (LF : list ablock) (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem)
      (usp AB lo : Z) (argv : list (list byte)) : Prop := AMPRE {
     
    amp_argv : amain_argvA RNG m usp argv;
    amp_argc : (length argv < 2 ^ 31)%nat;
    amp_vargv : valid_argv argv;                     
     
    amp_heap : AHEAPa L RNG (psa_m s) LF m;
    amp_fake : forall b, In b LF -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk
                                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b)
                                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                                       + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b);
    amp_fakeall : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L
                     + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ);
    amp_sm5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L LF 5;
    amp_sm4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L LF
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_DS_FKC;
    amp_sm0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L LF 0;
    amp_sm23 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.sm_free2A L LF 3;
     
    amp_nofk4 : forall a n, ~ In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake
                                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_DS_FKC) a n) LF;
    amp_traces : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.atraces_okA L;
    amp_resv : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L RESV;
     
    amp_mtr : forall r, In r A_MN_MALLOC_RAS -> In [AMALLOC_PC; r] (al_U L);
    amp_ftr : forall r, In r A_MN_FREE_RAS -> In [AFREE_PC; r] (al_U L);
    

    amp_trm : forall r, In r OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.SAU_TR_MALLOC_RAS ->
              In (AMALLOC_PC :: r :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.atr_unwSAU L (wz (usp - 128)) (wz A_MN_TR_RA))
                 (al_U L);
    amp_trf : In (AFREE_PC :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.SAU_TR_FREE_RA
                  :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.atr_unwSAU L (wz (usp - 128)) (wz A_MN_TR_RA)) (al_U L);
    amp_zal : In [AMALLOC_PC; A_DZ_MALLOC_RA] (al_U L) /\ In [AMALLOC_PC] (al_U L) /\ In [AFREE_PC] (al_U L);
     
    amp_dslc : dslc_cellsIA m;
    

    amp_stage : (exists sj, length sj = Z.to_nat A_READ_STAGE_LEN
                            /\ rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m A_READ_STAGE [CB (Z.to_nat A_READ_STAGE_LEN) sj])
                /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m A_READ_STAGE A_READ_STAGE_LEN
                /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m A_READ_STAGE A_READ_STAGE_LEN;
    amp_PAEF : PAEF_cellsIA m;
    amp_errno : exists errv, rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RERRNO_A [C4 errv]
                             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.RDriverBaseSA.errno0_ok errv;
     
    amp_astr : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AstrZeroA.ASTRZA m;
    amp_sysz : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.SYSZ_SAU m;
    amp_sbufs : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.sbufs_cellsA m;
    amp_stdout_ptr : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.astdout_ptr_cells m;
    amp_stdout : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StdioFilesA.stdout_file m (psa_so s);
    

    amp_stderr : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StderrW0A.stderr_wfile0A m;    
    amp_cli : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StderrW0A.cli_strs_okA m;    
    amp_egot : rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.a_main_1 [C8 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_stderr)] /\ rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_stderr [C8 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StdioFilesA.RSTDERR)];
    amp_ssp : exists canary, rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp
                               [C8 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard)]
                             /\ rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard [C8 canary];
    amp_rt : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m;
    amp_artc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells m;
    amp_relro : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflPremA.relro_noneA m;
    amp_gsh : glob_shzA m;
    amp_gshS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.glob_stat_shzSAU m;
    amp_dslw : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.shw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_DSLC_LO (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_DSLC_HI - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_DSLC_LO);
    amp_penv : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m m;
    amp_exit : exit_kitA m;
    amp_inv : mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m;
     
    amp_auxv : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.rauxv_okA m AB;
    amp_ab : usp <= AB <= 2 ^ 47;
    

    amp_utop : usp + 192 <= 2 ^ 47;
    amp_stk : stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo (usp - 48);
    amp_lo : ATOP + 4096 <= lo /\ lo <= usp - 48 - MN_STACK_A;
    amp_sp0 : usp - 48 - A_MN_FRAME + 128 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_sp0 L;
    amp_shz : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (usp - 48) MN_STACK_A;
    amp_shw : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.stk_shw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (usp - 48) MN_STACK_A;
    amp_usp : usp mod 16 = 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= lo;
     
    amp_rstk : rng RNG lo (al_top L - lo);
     
    amp_rsp : rng RNG lo (usp + 8 * Z.of_nat (length argv) + 16 - lo);
    amp_rstks : rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of lo) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (al_top L) - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of lo);
    amp_rsps : rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of lo) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (usp - 48) - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of lo);    
    amp_rimg : rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo);
    amp_rimgs : rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo);
    amp_rfake : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L RNG }.

  

  Definition amain_postA (lo code : Z) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    exists (ra sp gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR' : bvmap 5 word) (fc' : bv 32) (m' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem),
      ms' = MS (mkR ra sp gp (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) t0 t1 t2 s0 s1 (wz code) a1 a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_exit) fc' None m' (seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)
      /\ 0 <= code < 256
      /\ exit_kitA m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StdioFilesA.stdout_file m' (psa_so s')
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflPremA.relro_noneA m' /\ mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m'
      /\ stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo (bv_unsigned sp) /\ lo <= bv_unsigned sp - A_MN_EXIT_DEPTH /\ bv_unsigned sp <= 2 ^ 47
      /\ rng RNG' lo (bv_unsigned sp - lo) /\ rng RNG' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo)
      /\ rng RNG' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo).

   
  Definition amain_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (s : PStateA) (LF : list ablock) (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (usp AB lo : Z)
           (argv : list (list byte)) (t0 t1 t2 a3 a4 a5 a6 a7 s1 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      amain_preA L RNG s LF m usp AB lo argv -> frm0 fc ->
      let argc := Z.of_nat (length argv) in
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (amain_modelA (map (map bv_unsigned) argv)) s
        (amain_postA lo)
        (MS (mkR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnPcA.ARA) (wz (usp - 48)) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnPcA.AGP) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) t0 t1 t2
                 (wz (usp + 8)) s1 (wz argc) (wz (usp + 8)) (wz (usp + 8 * argc + 16)) a3 a4 a5 a6 a7
                 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnPcA.AMAIN) (wz (usp + 8 * argc + 16)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnPcA.AMAIN) fc None m (seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
End AMainStmt.

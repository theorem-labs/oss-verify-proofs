(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require F_syscalls.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StderrW0A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_mnPcA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require RDriverBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require RDriver_ifaceSA SASpInv SASpFrame AstrZeroA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
Local Notation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
Local Notation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top.
Local Notation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U.
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
Local Notation AMALLOC_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC.
Local Notation AFREE_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC.

 
Definition A_READ_STAGE : Z := AddrAS.d_read_stage.
Definition A_READ_STAGE_LEN : Z := AddrAS.dz_read_stage.
 
Definition A_MN_MALLOC_RAS : list Z := [A_mnPcA.AMAIN + 0x54; A_mnPcA.AMAIN + 0xa8].
Definition A_MN_FREE_RAS : list Z := [A_mnPcA.AMAIN + 0xcc; A_mnPcA.AMAIN + 0x1fc].
 
Definition A_MN_TR_RA : Z := A_mnPcA.AMAIN + 0x174.
 
Definition A_MN_FRAME : Z := 80.
Definition MN_STACK_A : Z := A_MN_FRAME + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RDriver_ifaceSA.PTARGET_RUN_STACK_SA.
 
Definition A_DZ_MALLOC_RA : Z := AddrAS.f_dsl_zalloc + 0x68.

 
Definition PAEF_cellsIA (m : mem) : Prop :=
  rw_cells psegsAS m PAEF_BLOCK [C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3); C4 (wz 0); C4 (wz 0)]
  /\ rw_cells psegsAS m (PAEF_BLOCK + 16) [C8 (wz 0)]
  /\ rw_cells psegsAS m PAEF_EXT [CB 4096 (repeat (Z_to_bv 8 0) 4096)].

 
Definition dslc_cellsIA (m : mem) : Prop :=
  rw_cells psegsAS m AddrAS.d_dsl_alloc_armed [C1 (Z_to_bv 8 0)]
  /\ rw_cells psegsAS m AddrAS.d_fa_ready [C1 (Z_to_bv 8 0)]
  /\ rw_cells psegsAS m AddrAS.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)]
  /\ rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz 0)] /\ rw_cells psegsAS m AddrAS.d_sc_out [C8 (wz 0)]
  /\ rw_cells psegsAS m AddrAS.d_sc_dict [C8 (wz 0)] /\ rw_cells psegsAS m AddrAS.d_sc_win [C8 (wz 0)].



Definition astr_okA (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (m : mem) (usp p : Z)
    (a : list byte) : Prop :=
  ~ In (Z_to_bv 8 0) a /\ bytes_at psegsAS m p (a ++ [Z_to_bv 8 0])
  /\ shz psegsAS m p (Z.of_nat (length a) + 1) /\ usp + 8 <= p /\ p + Z.of_nat (length a) + 1 <= 2 ^ 47
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG p (Z.of_nat (length a) + 1)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG p (Z.of_nat (length a) + 1)
   
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m p (Z.of_nat (length a) + 1)
   
  /\ str_slackA RNG m p (p + Z.of_nat (length a) + 1).



Definition amain_argvA (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (m : mem) (usp : Z)
    (argv : list (list byte)) : Prop :=
  (exists p0, rw_cells psegsAS m (usp + 8) [C8 (wz p0)] /\ astr_okA RNG m usp p0 (nth 0 argv []))
  /\ (length argv = 2%nat ->
      exists p1, rw_cells psegsAS m (usp + 16) [C8 (wz p1)] /\ astr_okA RNG m usp p1 (nth 1 argv [])).

 
Definition A_MN_EXIT_DEPTH : Z := 1104.

Section AMainStmt.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable runD : Z -> list Z -> list Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.

   
  Definition amain_modelA (argv : list (list Z)) : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA Z :=
    main_modelD (Driver.io_S psa_so set_so_psa) (amallocD RESV) afreeD A_READ_STAGE runD argv.

   
  Record amain_preA (L : alayout) (RNG : footprint) (s : PStateA) (LF : list ablock) (m : mem)
      (usp AB lo : Z) (argv : list (list byte)) : Prop := AMPRE {
     
    amp_argv : amain_argvA RNG m usp argv;
    amp_argc : (length argv < 2 ^ 31)%nat;
    amp_vargv : valid_argv argv;                     
     
    amp_heap : AHEAPa L RNG (psa_m s) LF m;
    amp_fake : forall b, In b LF -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk
                                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b)
                                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
                                       + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b);
    amp_fakeall : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L
                     + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ);
    amp_sm5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free L LF 5;
    amp_sm4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free L LF
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpFrame.SA_DS_FKC;
    amp_sm0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free L LF 0;
    amp_sm23 : sm_free2A L LF 3;
     
    amp_nofk4 : forall a n, ~ In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake
                                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpFrame.SA_DS_FKC) a n) LF;
    amp_traces : ArmStmtSA.atraces_okA L;
    amp_resv : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok L RESV;
     
    amp_mtr : forall r, In r A_MN_MALLOC_RAS -> In [AMALLOC_PC; r] (al_U L);
    amp_ftr : forall r, In r A_MN_FREE_RAS -> In [AFREE_PC; r] (al_U L);
    

    amp_trm : forall r, In r OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpInv.SA_TR_MALLOC_RAS ->
              In (AMALLOC_PC :: r :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpInv.atr_unwSA L (wz (usp - 128)) (wz A_MN_TR_RA))
                 (al_U L);
    amp_trf : In (AFREE_PC :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpInv.SA_TR_FREE_RA
                  :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpInv.atr_unwSA L (wz (usp - 128)) (wz A_MN_TR_RA)) (al_U L);
    amp_zal : In [AMALLOC_PC; A_DZ_MALLOC_RA] (al_U L) /\ In [AMALLOC_PC] (al_U L) /\ In [AFREE_PC] (al_U L);
     
    amp_dslc : dslc_cellsIA m;
    

    amp_stage : (exists sj, length sj = Z.to_nat A_READ_STAGE_LEN
                            /\ rw_cells psegsAS m A_READ_STAGE [CB (Z.to_nat A_READ_STAGE_LEN) sj])
                /\ shz psegsAS m A_READ_STAGE A_READ_STAGE_LEN
                /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m A_READ_STAGE A_READ_STAGE_LEN;
    amp_PAEF : PAEF_cellsIA m;
    amp_errno : exists errv, rw_cells psegsAS m RERRNO_A [C4 errv]
                             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.RDriverBaseSA.errno0_ok errv;
     
    amp_astr : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AstrZeroA.ASTRZA m;
    amp_sysz : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RDriver_ifaceSA.SYSZ_SA m;
    amp_sbufs : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.sbufs_cellsA m;
    amp_stdout_ptr : astdout_ptr_cells m;
    amp_stdout : stdout_file m (psa_so s);
    

    amp_stderr : stderr_wfile0A m;    
    amp_cli : cli_strs_okA m;    
    amp_egot : rw_cells psegsAS m AddrAS.a_main_1 [C8 (wz AddrAS.d_stderr)] /\ rw_cells psegsAS m AddrAS.d_stderr [C8 (wz RSTDERR)];
    amp_ssp : exists canary, rw_cells psegsAS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_syscalls.got_ssp
                               [C8 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_syscalls.ssp_guard)]
                             /\ rw_cells psegsAS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_syscalls.ssp_guard [C8 canary];
    amp_rt : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m;
    amp_artc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.artcells m;
    amp_relro : DeflPremA.relro_noneA m;
    amp_gsh : glob_shzA m;
    amp_gshS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.glob_stat_shzSA m;
    amp_dslw : shw psegsAS m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO);
    amp_penv : PenvA.penvA_m m;
    amp_exit : exit_kitA m;
    amp_inv : mem_inv psegsAS m;
     
    amp_auxv : rauxv_okA m AB;
    amp_ab : usp <= AB <= 2 ^ 47;
    

    amp_utop : usp + 192 <= 2 ^ 47;
    amp_stk : stk psegsAS m lo (usp - 48);
    amp_lo : ATOP + 4096 <= lo /\ lo <= usp - 48 - MN_STACK_A;
    amp_sp0 : usp - 48 - A_MN_FRAME + 128 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_sp0 L;
    amp_shz : stk_shz0 psegsAS m (usp - 48) MN_STACK_A;
    amp_shw : stk_shw psegsAS m (usp - 48) MN_STACK_A;
    amp_usp : usp mod 16 = 0 /\ HIGHMEM_LO <= lo;
     
    amp_rstk : rng RNG lo (al_top L - lo);
     
    amp_rsp : rng RNG lo (usp + 8 * Z.of_nat (length argv) + 16 - lo);
    amp_rstks : rng RNG (shadow_of lo) (shadow_of (al_top L) - shadow_of lo);
    amp_rsps : rng RNG (shadow_of lo) (shadow_of (usp - 48) - shadow_of lo);    
    amp_rimg : rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo);
    amp_rimgs : rng RNG (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo);
    amp_rfake : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.afake_rng L RNG }.

  

  Definition amain_postA (lo code : Z) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    exists (ra sp gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz code) a1 a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz AddrAS.f_exit) fc' None m' (seg_rom psegsAS)
      /\ 0 <= code < 256
      /\ exit_kitA m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.artcells m' /\ stdout_file m' (psa_so s')
      /\ DeflPremA.relro_noneA m' /\ mem_inv psegsAS m'
      /\ stk psegsAS m' lo (bv_unsigned sp) /\ lo <= bv_unsigned sp - A_MN_EXIT_DEPTH /\ bv_unsigned sp <= 2 ^ 47
      /\ rng RNG' lo (bv_unsigned sp - lo) /\ rng RNG' AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)
      /\ rng RNG' (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo).

   
  Definition amain_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (s : PStateA) (LF : list ablock) (m : mem) (usp AB lo : Z)
           (argv : list (list byte)) (t0 t1 t2 a3 a4 a5 a6 a7 s1 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      amain_preA L RNG s LF m usp AB lo argv -> frm0 fc ->
      let argc := Z.of_nat (length argv) in
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG (amain_modelA (map (map bv_unsigned) argv)) s
        (amain_postA lo)
        (MS (mkR (wz A_mnPcA.ARA) (wz (usp - 48)) (wz A_mnPcA.AGP) (wz RATP_A) t0 t1 t2
                 (wz (usp + 8)) s1 (wz argc) (wz (usp + 8)) (wz (usp + 8 * argc + 16)) a3 a4 a5 a6 a7
                 (wz A_mnPcA.AMAIN) (wz (usp + 8 * argc + 16)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_mnPcA.AMAIN) fc None m (seg_rom psegsAS)).
End AMainStmt.

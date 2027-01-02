(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface F_syscalls.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require RtCellsA ImplA FrameOccA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StderrW0A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_mnPcA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ArmStmtA SpineStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.alayout.
Local Notation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablock.
Local Notation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_top.
Local Notation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_U.
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
Local Notation AMALLOC_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC.
Local Notation AFREE_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC.

 
Definition A_READ_STAGE : Z := AddrA.d_read_stage.
Definition A_READ_STAGE_LEN : Z := AddrA.dz_read_stage.
 
Definition A_MN_MALLOC_RAS : list Z := [A_mnPcA.AMAIN + 0x54; A_mnPcA.AMAIN + 0xa8].
Definition A_MN_FREE_RAS : list Z := [A_mnPcA.AMAIN + 0xcc; A_mnPcA.AMAIN + 0x1fc].
 
Definition A_MN_TR_RA : Z := A_mnPcA.AMAIN + 0x174.
 
Definition A_MN_FRAME : Z := 80.
Definition MN_STACK_A : Z := A_MN_FRAME + TR_STACK_A.
 
Definition A_DZ_MALLOC_RA : Z := AddrA.f_dsl_zalloc + 0x68.

 
Definition aef_cellsIA (m : mem) : Prop :=
  rw_cells psegs m PAEF_BLOCK [C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3); C4 (wz 0); C4 (wz 0)]
  /\ rw_cells psegs m (PAEF_BLOCK + 16) [C8 (wz 0)]
  /\ rw_cells psegs m PAEF_EXT [CB 4096 (repeat (Z_to_bv 8 0) 4096)].

 
Definition dslc_cellsIA (m : mem) : Prop :=
  rw_cells psegs m AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 0)]
  /\ rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 0)]
  /\ rw_cells psegs m AddrA.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)]
  /\ rw_cells psegs m AddrA.d_sc_in [C8 (wz 0)] /\ rw_cells psegs m AddrA.d_sc_out [C8 (wz 0)]
  /\ rw_cells psegs m AddrA.d_sc_dict [C8 (wz 0)] /\ rw_cells psegs m AddrA.d_sc_win [C8 (wz 0)].



Definition astr_okA (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (m : mem) (usp p : Z)
    (a : list byte) : Prop :=
  ~ In (Z_to_bv 8 0) a /\ bytes_at psegs m p (a ++ [Z_to_bv 8 0])
  /\ shz psegs m p (Z.of_nat (length a) + 1) /\ usp + 8 <= p /\ p + Z.of_nat (length a) + 1 <= 2 ^ 47
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG p (Z.of_nat (length a) + 1)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG p (Z.of_nat (length a) + 1)
   
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.Callee6a.asan_win m p (Z.of_nat (length a) + 1)
   
  /\ str_slackA RNG m p (p + Z.of_nat (length a) + 1).



Definition amain_argvA (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (m : mem) (usp : Z)
    (argv : list (list byte)) : Prop :=
  (exists p0, rw_cells psegs m (usp + 8) [C8 (wz p0)] /\ astr_okA RNG m usp p0 (nth 0 argv []))
  /\ (length argv = 2%nat ->
      exists p1, rw_cells psegs m (usp + 16) [C8 (wz p1)] /\ astr_okA RNG m usp p1 (nth 1 argv [])).

 
Definition A_MN_EXIT_DEPTH : Z := 1104.

Section AMainStmt.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.

  #[local] Abbreviation RUN := (runD_zlibA RESV zstepD zkill_def zkill_inf zser_def zser_inf).

   
  Definition amain_modelA (argv : list (list Z)) : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA Z :=
    main_modelD (Driver.io_S psa_so set_so_psa) (amallocD RESV) afreeD A_READ_STAGE RUN argv.

   
  Record amain_preA (L : alayout) (RNG : footprint) (s : PStateA) (LF : list ablock) (m : mem)
      (usp AB lo : Z) (argv : list (list byte)) : Prop := AMPRE {
     
    amp_argv : amain_argvA RNG m usp argv;
    amp_argc : (length argv < 2 ^ 31)%nat;
    amp_vargv : valid_argv argv;                     
     
    amp_heap : AHEAPa L RNG (psa_m s) LF m;
    amp_fake : forall b, In b LF -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk
                                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr b)
                                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                                       + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size b);
    amp_fakeall : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_fake L)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_fake L
                     + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ);
    amp_sm5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L LF 5;
    amp_sm3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L LF 3;
    amp_sm0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L LF 0;
     
    amp_sm2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L LF 2;
    amp_sm23 : sm_free2A L LF 3;
    amp_traces : ArmStmtA.atraces_okA L;
    amp_resv : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV;
     
    amp_mtr : forall r, In r A_MN_MALLOC_RAS -> In [AMALLOC_PC; r] (al_U L);
    amp_ftr : forall r, In r A_MN_FREE_RAS -> In [AFREE_PC; r] (al_U L);
    

    amp_trm : forall r, In r A_TR_MALLOC_RAS -> In (AMALLOC_PC :: r :: atr_unw L (wz (usp - 128)) (wz A_MN_TR_RA)) (al_U L);
    amp_trf : In (AFREE_PC :: A_TR_FREE_RA :: atr_unw L (wz (usp - 128)) (wz A_MN_TR_RA)) (al_U L);
    amp_zal : In [AMALLOC_PC; A_DZ_MALLOC_RA] (al_U L) /\ In [AMALLOC_PC] (al_U L) /\ In [AFREE_PC] (al_U L);
     
    amp_dslc : dslc_cellsIA m;
    

    amp_stage : (exists sj, length sj = Z.to_nat A_READ_STAGE_LEN
                            /\ rw_cells psegs m A_READ_STAGE [CB (Z.to_nat A_READ_STAGE_LEN) sj])
                /\ shz psegs m A_READ_STAGE A_READ_STAGE_LEN
                /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.Callee6a.asan_win m A_READ_STAGE A_READ_STAGE_LEN;
    amp_aef : aef_cellsIA m;    
    amp_errno : exists errv, rw_cells psegs m RERRNO_A [C4 errv];
    amp_stdout_ptr : astdout_ptr_cells m;
    amp_stdout : stdout_file m (psa_so s);
    

    amp_stderr : stderr_wfile0A m;    
    amp_cli : cli_strs_okA m;    
    amp_egot : rw_cells psegs m AddrA.a_main_1 [C8 (wz AddrA.d_stderr)] /\ rw_cells psegs m AddrA.d_stderr [C8 (wz RSTDERR)];
    amp_ssp : exists canary, rw_cells psegs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.F_syscalls.got_ssp
                               [C8 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.F_syscalls.ssp_guard)]
                             /\ rw_cells psegs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.F_syscalls.ssp_guard [C8 canary];
    amp_rt : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m;
    amp_artc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.artcells m;
    amp_relro : DeflPremA.relro_noneA m;
    amp_gsh : glob_shzA m;
    amp_gshS : glob_shzS m;
    amp_dslw : shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO);
    amp_penv : PenvA.penvA_m m;
    amp_exit : exit_kitA m;
    amp_inv : mem_inv psegs m;
     
    amp_auxv : rauxv_okA m AB;
    amp_ab : usp <= AB <= 2 ^ 47;
    

    amp_utop : usp + 192 <= 2 ^ 47;
    amp_stk : stk psegs m lo (usp - 48);
    amp_lo : ATOP + 4096 <= lo /\ lo <= usp - 48 - MN_STACK_A;
    amp_sp0 : usp - 48 - A_MN_FRAME + 128 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_sp0 L;
    amp_shz : stk_shz0 psegs m (usp - 48) MN_STACK_A;
    amp_shw : stk_shw psegs m (usp - 48) MN_STACK_A;
    amp_usp : usp mod 16 = 0 /\ HIGHMEM_LO <= lo;
     
    amp_rstk : rng RNG lo (al_top L - lo);
     
    amp_rsp : rng RNG lo (usp + 8 * Z.of_nat (length argv) + 16 - lo);
    amp_rstks : rng RNG (shadow_of lo) (shadow_of (al_top L) - shadow_of lo);
    amp_rsps : rng RNG (shadow_of lo) (shadow_of (usp - 48) - shadow_of lo);    
    amp_rimg : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo);
    amp_rimgs : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo);
    amp_rfake : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.afake_rng L RNG }.

  

  Definition amain_postA (lo code : Z) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    exists (ra sp gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz code) a1 a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz AddrA.f_exit) fc' None m' (seg_rom psegs)
      /\ 0 <= code < 256
      /\ exit_kitA m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.artcells m' /\ stdout_file m' (psa_so s')
      /\ DeflPremA.relro_noneA m' /\ mem_inv psegs m'
      /\ stk psegs m' lo (bv_unsigned sp) /\ lo <= bv_unsigned sp - A_MN_EXIT_DEPTH /\ bv_unsigned sp <= 2 ^ 47
      /\ rng RNG' lo (bv_unsigned sp - lo) /\ rng RNG' AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)
      /\ rng RNG' (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo).    

   
  Definition amain_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (s : PStateA) (LF : list ablock) (m : mem) (usp AB lo : Z)
           (argv : list (list byte)) (t0 t1 t2 a3 a4 a5 a6 a7 s1 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      amain_preA L RNG s LF m usp AB lo argv -> frm0 fc ->
      let argc := Z.of_nat (length argv) in
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (amain_modelA (map (map bv_unsigned) argv)) s
        (amain_postA lo)
        (MS (mkR (wz A_mnPcA.ARA) (wz (usp - 48)) (wz A_mnPcA.AGP) (wz RATP_A) t0 t1 t2
                 (wz (usp + 8)) s1 (wz argc) (wz (usp + 8)) (wz (usp + 8 * argc + 16)) a3 a4 a5 a6 a7
                 (wz A_mnPcA.AMAIN) (wz (usp + 8 * argc + 16)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_mnPcA.AMAIN) fc None m (seg_rom psegs)).
End AMainStmt.

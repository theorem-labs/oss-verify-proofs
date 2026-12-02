(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET r1 (         ,               M2,           ;            retarget_r5 +            , REVIEW lines decided in                    ): the R-segment range [       ,        ) of ACI_R is spelled in the canonical AU form [AddrAU.seg0_lo, AddrAU.seg0_hi + 0x1000) (sites/au/AsanLawsA_r2 ed.2; = A_mnPenvA.pv_bytes' right disjunct; AU seg0 =         ..        , same values; retarget_r5's f___do_fini + 0x70 suggestion is a bound, not code). *)
(*        (J2-W, main() on ASan, after the prologue r0,           ): cli.c's main from the argc test on, at the memory
   after the prologue (m1), against DriverD.main_modelD's two branches:
   - mn_main_usage: argc <> 2 -> the usage diagnostic, exit(2) (A_mnXitA.mn_usage_exit);
   - mn_main_read: argc = 2 -> read_all (A_mnRdAllA.mn_read_all); RdExit -> exit's entry; RdDone -> the header:
     len <= 5 -> the short-header exit; len < 6 + config_len -> the overrun exit; else target_run's path, the section
     hypothesis MN_RUN here (A_mnRunA.mn_run_exit, on set 17's SpineStmtA r10, discharges it at the top). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Namei.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mnPcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StderrW0A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mainStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnCtxA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnDiagA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnW0A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnWUA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnWRA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnWHA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnBrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnBrB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnBrE. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnRdAllA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnXitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Local Notation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.
Local Notation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
Local Notation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
Local Notation astate := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate.
Local Notation aptr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n).
Local Notation IO := (Driver.io_S psa_so set_so_psa).
Local Notation got_ssp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.got_ssp.
Local Notation ssp_guard := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard.

Section MnMain.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  #[local] Abbreviation RUNM := (runD_zlibA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable exit_kitA : mem -> Prop.
  Variables (L : alayout) (usp lo : Z) (m1 : mem) (RNG0 : footprint) (st1 : astate) (LB1 : list ablock) (so0 : stdout_st).
  Hypothesis HUSP : HIGHMEM_LO <= lo /\ ATOP + 4096 <= lo /\ lo <= usp - 48 - MN_STACK_A /\ usp mod 16 = 0
                    /\ usp + 192 <= 2 ^ 47.
  Hypothesis HRSTK : rng RNG0 lo (usp + -48 - lo).
  Hypothesis HRSTKS : rng RNG0 (shadow_of lo) (shadow_of (usp - 128) - shadow_of lo).
  Hypothesis HRTOP : rng RNG0 lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo).
  Hypothesis HRIMG : rng RNG0 AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo).
  Hypothesis HRIMGS : rng RNG0 (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo).
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_STAGE : exists iv, In iv CI /\ fst iv <= A_STG_WLO /\ A_STG_WHI <= snd iv.
  Hypothesis ACI_EFILE : exists iv, In iv CI /\ fst iv <= RSTDERR /\ RSTDERR + 232 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= ssp_guard /\ ssp_guard + 8 <= snd iv.
  Hypothesis ACI_R : forall a, AddrAU.seg0_lo <= a < AddrAU.seg0_hi + 0x1000 -> exists iv, In iv CI /\ fst iv <= a < snd iv.   (*         B7 gap 3 *)
  Hypothesis HRESV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV.
  Hypothesis H1_heap : AHEAPa L RNG0 st1 LB1 m1.
  Hypothesis H1_rt : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m1.
  Hypothesis H1_shz : shz psegs m1 A_READ_STAGE A_READ_STAGE_LEN.
  Hypothesis H1_shw : shw psegs m1 A_STG_WLO (A_STG_WHI - A_STG_WLO).
  Hypothesis H1_stderr : stderr_wfile0A m1.   (*         B7: the diagnostics' stderr form *)
  Hypothesis H1_stdout : stdout_file m1 so0.
  Hypothesis H1_exit : exit_kitA m1.
  Hypothesis H1_got : rw_cells psegs m1 A_GOT_STDERR [C8 (wz A_STDERR_CONST)]
                      /\ rw_cells psegs m1 A_STDERR_CONST [C8 (wz RSTDERR)].
  Variable canary : word.
  Hypothesis H1_ssp : rw_cells psegs m1 got_ssp [C8 (wz ssp_guard)] /\ rw_cells psegs m1 ssp_guard [C8 canary].
  Hypothesis H1_cli : cli_strs_okA m1.   (*         B7 gap 3: main's literals' shadow, for the diagnostics *)
  Hypothesis EK : forall m m', exit_kitA m -> stderr_file m' -> DrvAgree.magree psegs (mn_ekeep AI) m m' -> exit_kitA m'.
  Hypothesis AFPR : afprintf_diag_stmtA.
  Hypothesis AFWR : afwrite_diag_stmtA.
  Hypothesis UM1 : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; A_MN_M1_RA]
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Hypothesis UM2 : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; A_MN_M2_RA]
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Hypothesis UMZ : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Hypothesis UFR : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; A_MN_READ]
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Hypothesis UFE : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; A_MN_EPI]
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Hypothesis UFZ : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Variables (gp s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (LF : list ablock).
  (** main's nine saves at the memory after the prologue *)
  Variables (j8 : list byte) (v0 v1 v2 v3 v4 v5 v6 v7 : word).
  Hypothesis H1_frame : mn_frame usp j8 v0 v1 v2 v3 v4 v5 v6 v7 m1.
  Hypothesis HFRM : frm0 fc.   (*         B7 gap 6: for the fprintf diagnostics *)
  Local Notation MRC := (mrc AI L usp lo m1 RNG0).
  Local Notation SP := (wz (usp + -128)).
  Local Notation POST := (fun r s' RNG' ms' => amain_postA exit_kitA lo r s' RNG' ms').

  (** target_run's path from main + 0xfc (A_mnRunA.mn_run_exit) *)
  Hypothesis MN_RUN : forall RNG (s : PStateA) (m : mem) (p : aptr) (A cap : Z) (content : list Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 t3 t4 t5 t6 : word),
    MRC RNG (psa_m s) (HB p A cap :: LF) m -> psa_so s = so0 -> rd_binv m A cap content -> In cap mn_caps ->
    zlength content < cap -> 6 + Z.land (Driver.le16 content) 0x7fff <= zlength content ->
    implMDA RNG
      ('(status, n) <- RUNM (hdr_bitmap (Z.land (Driver.le16 content) 0x7fff) content)
                            (hdr_config (Z.land (Driver.le16 content) 0x7fff) content)
                            (hdr_payload (Z.land (Driver.le16 content) 0x7fff) content) ;;
       afreeD p ;;; mret (if Z.testbit (Driver.le16 content) 15 then count_status n else status)) s POST
      (MS (mkR ra SP gp (wz RATP_A) t0 t1 t2 (wz 2) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
               s2 (wz (zlength content)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz A_MN_CL_RA) fc None m (seg_rom psegs)).

  (** argc <> 2 *)
  Lemma mn_main_usage : forall (s : PStateA) (argv0 : list Z) (P0 : Z)
      (ra t0 t1 t2 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 t3 t4 t5 t6 : word),
    MRC RNG0 (psa_m s) LF m1 -> psa_so s = so0 ->
    rw_cells psegs m1 (usp + 8) [C8 (wz P0)] -> rng RNG0 (usp + 8) 8 -> afdiag_str RNG0 m1 P0 argv0 lo (usp - 128) ->
    implMDA RNG0 (Driver.io_diag IO (Driver.DUsage argv0) ;;; mret 2) s POST
      (MS (mkR ra SP gp (wz RATP_A) t0 t1 t2 (wz 2) s1 a0 (wz (usp + 8)) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz A_MN_USAGE) fc None m1 (seg_rom psegs)).
  Proof.
    intros s argv0 P0 ra t0 t1 t2 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 t3 t4 t5 t6 MR SO AV RAV AS.
    exact (mn_usage_exit AI exit_kitA L usp lo m1 RNG0 st1 LB1 so0 HUSP HRSTK HRSTKS HRIMG HRIMGS ACI_ERRNO ACI_EFILE
             ACI_FILE ACI_BUF H1_heap H1_rt H1_stderr H1_stdout H1_exit EK AFPR H1_got j8 v0 v1 v2 v3 v4 v5 v6 v7 gp H1_frame
             canary ACI_SSP H1_ssp ACI_R H1_cli s LF argv0 P0 ra t0 t1 t2 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
             MR SO AV RAV AS HFRM).
  Qed.

  (** argc = 2: read_all, then the header *)
  Variables (P1 : Z) (pathb : list byte) (path : list Z).
  Hypothesis HPB : path = map bv_unsigned pathb.
  Hypothesis HP1 : usp + 8 <= P1.
  Hypothesis HPATH : afdiag_str RNG0 m1 P1 path lo (usp - 128).
  Hypothesis HPBY : bytes_at psegs m1 P1 (pathb ++ [Z_to_bv 8 0]).
  Hypothesis HPR : rng RNG0 P1 (Z.of_nat (length pathb) + 1).
  Hypothesis HNUL : ~ In (Z_to_bv 8 0) pathb.
  Hypothesis HNSL : path_has_slash pathb = false.
  Hypothesis HARGV : rw_cells psegs m1 (usp + 16) [C8 (wz P1)].
  Hypothesis HRARGV : rng RNG0 (usp + 16) 8.

  Lemma mn_main_read : forall (s : PStateA) (ra t0 t1 t2 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 t3 t4 t5 t6 : word),
    MRC RNG0 (psa_m s) LF m1 -> psa_so s = so0 ->
    implMDA RNG0
      (ra <- Driver.read_all IO (amallocD RESV) afreeD A_READ_STAGE path ;;
       match ra with
       | Driver.RdExit => mret 2
       | Driver.RdDone buf content =>
           let len := zlength content in
           if len <? Driver.HDR_MIN then Driver.io_diag IO Driver.DShortHdr ;;; afreeD buf ;;; mret 2
           else
             let cfg_word := Driver.le16 content in
             let count_allocs := Z.testbit cfg_word 15 in
             let config_len := Z.land cfg_word 0x7fff in
             if len <? Driver.HDR_MIN + config_len then Driver.io_diag IO Driver.DCfgOverrun ;;; afreeD buf ;;; mret 2
             else
               '(status, n) <- RUNM (hdr_bitmap config_len content) (hdr_config config_len content)
                                    (hdr_payload config_len content) ;;
               afreeD buf ;;;
               mret (if count_allocs then count_status n else status)
       end) s POST
      (MS (mkR ra SP gp (wz RATP_A) t0 t1 t2 (wz 2) s1 a0 (wz (usp + 8)) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz A_MN_ARGV) fc None m1 (seg_rom psegs)).
  Proof.
    intros s ra t0 t1 t2 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 t3 t4 t5 t6 MR SO.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind.
    - exact (mn_read_all RESV AI exit_kitA L usp lo m1 RNG0 st1 LB1 so0 HUSP HRSTK HRSTKS HRTOP HRIMG HRIMGS ACI_ERRNO
               ACI_STAGE ACI_EFILE ACI_FILE ACI_BUF ACI_SSP ACI_R HRESV H1_heap H1_rt H1_shz H1_shw H1_stderr H1_stdout H1_exit
               H1_got canary H1_ssp H1_cli EK AFPR UM1 UM2 UMZ UFR UFZ gp s8 s9 s10 s11 F fc P1 pathb path LF HPB HP1 HPATH HPBY HPR
               HNUL HNSL HARGV HRARGV HFRM s ra t0 t1 t2 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 t3 t4 t5 t6 MR SO).
    - intros [|p content] s' RNG' ms' H; cbv beta iota zeta.
      + apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret. apply evtF_done. exact H.
      + destruct H as (A & cap & ra' & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & c2 & c4 & c5 & c6 & c7
                       & u3 & u4 & u5 & u6 & m & -> & MR' & BV & SO' & CAPS & HLT).
        unfold Driver.HDR_MIN.
        destruct (Z.ltb_spec (zlength content) 6) as [SH|NSH]; cbv iota.
        * exact (mn_short_exit AI exit_kitA L usp lo m1 RNG0 st1 LB1 so0 HUSP HRSTK HRSTKS HRTOP HRIMG HRIMGS ACI_ERRNO
                   ACI_EFILE ACI_FILE ACI_BUF H1_heap H1_rt H1_stderr H1_stdout H1_exit EK AFWR H1_got UFE UFZ
                   j8 v0 v1 v2 v3 v4 v5 v6 v7 gp H1_frame canary ACI_SSP H1_ssp ACI_R H1_cli RNG' s' LF m p A cap content
                   ra' u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 c2 c4 c5 c6 c7 s8 s9 s10 s11 u3 u4 u5 u6 F fc
                   MR' SO' ltac:(lia)).
        * destruct (Z.ltb_spec (zlength content) (6 + Z.land (Driver.le16 content) 0x7fff)) as [OV|NOV]; cbv iota.
          -- exact (mn_over_exit AI exit_kitA L usp lo m1 RNG0 st1 LB1 so0 HUSP HRSTK HRSTKS HRTOP HRIMG HRIMGS ACI_ERRNO
                      ACI_EFILE ACI_FILE ACI_BUF H1_heap H1_rt H1_stderr H1_stdout H1_exit EK AFWR H1_got UFE UFZ
                      j8 v0 v1 v2 v3 v4 v5 v6 v7 gp H1_frame canary ACI_SSP H1_ssp ACI_R H1_cli RNG' s' LF m p A cap content
                      ra' u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 c2 c4 c5 c6 c7 s8 s9 s10 s11 u3 u4 u5 u6 F fc
                      MR' SO' BV NSH OV).
          -- exact (MN_RUN RNG' s' m p A cap content ra' u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 c2 c4 c5 c6 c7 u3 u4 u5 u6
                      MR' SO' BV CAPS HLT NOV).
  Qed.
End MnMain.

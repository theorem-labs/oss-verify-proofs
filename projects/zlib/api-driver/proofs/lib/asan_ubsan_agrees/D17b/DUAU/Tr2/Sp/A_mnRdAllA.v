(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET r1 (         ,               M2,           ;            retarget_r5 +            , REVIEW lines decided in                    ): the R-segment range [       ,        ) of ACI_R is spelled in the canonical AU form [AddrAU.seg0_lo, AddrAU.seg0_hi + 0x1000) (sites/au/AsanLawsA_r2 ed.2; = A_mnPenvA.pv_bytes' right disjunct; AU seg0 =         ..        , same values; retarget_r5's f___do_fini + 0x70 suggestion is a bound, not code). *)
(*        (J2-W, main() on ASan, read_all r0,           ): cli.c's read_all (Spec/Driver.read_all), inlined in main,
   from main + 0x30 (argc = 2) to main + 0xfc (after close) or to exit's entry (code 2):
   open(argv[1]) (mn_open_br); cannot open -> fprintf + exit(2); malloc(65536) (mn_malloc_br); the read loop at READ
   with len = 0 (A_mnLoopA.mn_loop); RdExit -> exit's entry; RdDone -> close(fd) (mn_close_br) -> mn_closed_at. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Namei.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells ITree Nodes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StderrW0A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mainStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnCtxA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnDiagA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnW0A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnWUA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnWRA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnBrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnBrB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnBrC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnBrD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnBrE. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnLoopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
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
Local Notation rd_result := (@Driver.rd_result aptr).
Local Notation IO := (Driver.io_S psa_so set_so_psa).
Local Notation got_ssp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.got_ssp.
Local Notation ssp_guard := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard.

Section MnRdAll.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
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
  (** the unwinder at main's malloc / free calls (main keeps no frame pointer) *)
  Hypothesis UM1 : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; A_MN_M1_RA]
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Hypothesis UM2 : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; A_MN_M2_RA]
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Hypothesis UMZ : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Hypothesis UFR : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; A_MN_READ]
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Hypothesis UFZ : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  (** main's fixed registers, argv[1] (P1, its bytes pathb, the model's path), the start-up's live blocks *)
  Variables (gp s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (P1 : Z) (pathb : list byte) (path : list Z)
            (LF : list ablock).
  Hypothesis HPB : path = map bv_unsigned pathb.
  Hypothesis HP1 : usp + 8 <= P1.
  Hypothesis HPATH : afdiag_str RNG0 m1 P1 path lo (usp - 128).
  Hypothesis HPBY : bytes_at psegs m1 P1 (pathb ++ [Z_to_bv 8 0]).
  Hypothesis HPR : rng RNG0 P1 (Z.of_nat (length pathb) + 1).
  Hypothesis HNUL : ~ In (Z_to_bv 8 0) pathb.
  Hypothesis HNSL : path_has_slash pathb = false.
  Hypothesis HARGV : rw_cells psegs m1 (usp + 16) [C8 (wz P1)].
  Hypothesis HRARGV : rng RNG0 (usp + 16) 8.
  Hypothesis HFRM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc.   (*         B7 gap 6: for the fprintf diagnostics *)
  Local Notation MRC := (mrc AI L usp lo m1 RNG0).
  Local Notation SP := (wz (usp + -128)).

  (** after read_all's close (main + 0xfc): s1 = the buffer, s3 = len *)
  Definition mn_closed_at (p : aptr) (content : list Z) (s : PStateA) (RNG : footprint) (ms : machine_state) : Prop :=
    exists (A cap : Z) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 t3 t4 t5 t6 : word) (m : mem),
      ms = MS (mkR ra SP gp (wz RATP_A) t0 t1 t2 (wz 2) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
                   s2 (wz (zlength content)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz A_MN_CL_RA) fc None m (seg_rom psegs)
      /\ MRC RNG (psa_m s) (HB p A cap :: LF) m /\ rd_binv m A cap content /\ psa_so s = so0
      /\ In cap mn_caps /\ zlength content < cap.

  Definition mn_ra_post (r : rd_result) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    match r with
    | Driver.RdExit => amain_postA exit_kitA lo 2 s' RNG' ms'
    | Driver.RdDone p content => mn_closed_at p content s' RNG' ms'
    end.

  (** read_all from main + 0x30, at the memory after the prologue *)
  Lemma mn_read_all : forall (s : PStateA) (ra t0 t1 t2 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 t3 t4 t5 t6 : word),
    MRC RNG0 (psa_m s) LF m1 -> psa_so s = so0 ->
    implMDA RNG0 (Driver.read_all IO (amallocD RESV) afreeD A_READ_STAGE path) s mn_ra_post
      (MS (mkR ra SP gp (wz RATP_A) t0 t1 t2 (wz 2) s1 a0 (wz (usp + 8)) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz A_MN_ARGV) fc None m1 (seg_rom psegs)).
  Proof.
    intros s ra t0 t1 t2 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 t3 t4 t5 t6 MR SO.
    pose proof (usp_seg usp lo HUSP) as USPh.
    pose proof (aci_stage0 AI usp ACI_STAGE) as ACI_STG0.
    pose proof HUSP as (U0 & U1 & U2 & U3 & U4).
    unfold MN_STACK_A, A_MN_FRAME, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A in U2. unfold HIGHMEM_LO in U0.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof H1_ssp as [G1 G2].
    unfold Driver.read_all.
    replace (map (Z_to_bv 8) path) with pathb by (rewrite HPB; symmetry; apply DrvAgree.zbytes_map_unsigned').
    apply mpre.
    eapply (A_mn_r0 RNG0 _ usp gp (wz RATP_A) F fc USPh P1); [exact HARGV| exact HRARGV|].
    apply evtF_done. cbv beta.
    apply implMDA_bindK.
    eapply (mn_open_br AI L usp lo m1 RNG0 st1 LB1 HUSP HRSTK HRIMG ACI_SSP H1_heap ACI_ERRNO RNG0 s LF m1 P1 pathb canary gp);
      [exact MR| exact HPBY| lia| | exact HPR| exact HNUL| exact HNSL| exact G1| exact G2|].
    { pose proof HPATH as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PH). rewrite HPB in PH. unfold zlength in PH.
      rewrite length_map in PH. lia. }
    intros a m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MR2 HA. cbv beta.
    pose proof MR2 as (_ & _ & _ & _ & _ & _ & _ & _ & FP2).
    destruct a as [e|fd]; cbv iota in HA |- *; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.open_ret].
    - (* cannot open: the diagnostic, exit(2) *)
      destruct (mrc_got AI L usp lo m1 RNG0 st1 LB1 H1_heap H1_got RNG0 (psa_m s) _ m2 MR2) as [GS1 GS2].
      apply mpre.
      eapply (A_mn_r1e RNG0 _ usp gp (wz RATP_A) F fc).
      eapply (A_mn_eopen RNG0 _ usp gp (wz RATP_A) F fc); [exact GS1| exact GS2|
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP2| exact HRIMG| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap]|].
      apply evtF_done. cbv beta.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind.
      + eapply (mn_diag_br AI exit_kitA L usp lo m1 RNG0 st1 LB1 so0 HUSP HRSTK HRSTKS HRIMG HRIMGS ACI_ERRNO ACI_EFILE
                  ACI_FILE ACI_BUF H1_heap H1_rt H1_stderr H1_stdout H1_exit EK AFPR canary ACI_SSP H1_ssp ACI_R H1_cli
                  (Driver.DCannotOpen path) RNG0 s _ m2);
          [exact MR2| exact SO| | exact HFRM].
        unfold afprintf_args. split; [reflexivity|].
        pose proof (mrc_afstr AI L usp lo m1 RNG0 HUSP P1 path HP1 HPATH RNG0 (psa_m s) _ m2 MR2) as AF.
        pose proof AF as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IH & PH).
        rewrite unsigned_lit by (unfold zlength in PH; lia). exact AF.
      + intros u s' RNG' ms' ET. cbv beta. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret.
        eapply evtF_mono; [exact (mn_etail_exit exit_kitA usp lo HUSP s' RNG' ms' ET)|].
        intros ms'' PO. exact PO.
    - (* fd: malloc(65536), the loop, close *)
      apply mpre.
      eapply (A_mn_r1m RNG0 _ usp gp (wz RATP_A) F fc fd); [exact HA|].
      apply evtF_done. cbv beta.
      apply implMDA_bindK.
      eapply (mn_malloc_br RESV AI L usp lo m1 RNG0 HUSP HRSTK HRTOP ACI_ERRNO ACI_STG0 HRESV RNG0 s _ m2 65536 A_MN_M1_RA gp);
        [exact MR2| lia| unfold A_MN_M1_RA; lia| reflexivity
        | unfold A_MN_M1_RA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; lia| exact UM1| exact UMZ|].
      intros p A junk s' RNG' m3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 MR3 SO3 FP3 BR3 JK RA3 PR3. cbv beta iota.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk_lin _ _ (proj1 BR3)) as BL3.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BL3.
      pose proof (cb_len _ _ _ _ JK) as LJ.
      apply mpre.
      eapply (A_mn_r2 RNG' _ usp gp (wz RATP_A) F fc A); [lia|]. intros a0'.
      apply evtF_done. cbv beta.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind.
      + eapply (mn_loop RESV AI exit_kitA L usp lo m1 RNG0 st1 LB1 so0 HUSP HRSTK HRSTKS HRTOP HRIMG HRIMGS ACI_ERRNO ACI_STAGE
                  ACI_EFILE ACI_FILE ACI_BUF HRESV H1_heap H1_rt H1_shz H1_shw H1_stderr H1_stdout H1_exit H1_got EK AFPR
                  UM2 UMZ UFR UFZ gp s8 s9 s10 s11 F fc fd P1 path LF HA HP1 HPATH canary ACI_SSP H1_ssp ACI_R H1_cli HFRM).
        left. unfold mn_rd_at. cbn [Driver.rd_cap Driver.rd_buf Driver.rd_content].
        do 19 eexists. split; [reflexivity|].
        split; [exact MR3|].
        split; [exists [], junk; split; [reflexivity|]; split; [cbn [length]; lia| exact JK]|].
        split; [rewrite SO3; exact SO|].
        split; [left; reflexivity| unfold zlength; cbn [length]; lia].
      + intros [|p' content] s'' RNG'' ms'' H; cbv beta iota.
        * apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret. apply evtF_done. exact H.
        * destruct H as (A2 & cap2 & ra2 & v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m4
                         & -> & MR4 & BV4 & SO4 & CAPS4 & HLT4).
          pose proof (mrc_blk AI L usp lo m1 RNG0 RNG'' (psa_m s'') _ m4 p' A2 cap2 MR4 (or_introl eq_refl)) as BR4.
          apply mpre.
          eapply (A_mn_r10 RNG'' _ usp gp (wz RATP_A) F fc fd).
          apply evtF_done. cbv beta.
          apply implMDA_bindK.
          eapply (mn_close_br AI L usp lo m1 RNG0 HUSP HRSTK HRIMG ACI_ERRNO RNG'' s'' _ m4 fd gp); [exact MR4| exact HA|].
          intros a m5 w0 w1 w2 d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 MR5 HK5. cbv beta.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret. apply evtF_done.
          unfold mn_ra_post, mn_closed_at.
          do 24 eexists. split; [reflexivity|].
          split; [exact MR5|]. split; [eapply binv_keepH; eassumption|].
          split; [exact SO4|]. split; [exact CAPS4| exact HLT4].
  Qed.
End MnRdAll.

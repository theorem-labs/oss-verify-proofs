(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET r1 (         ,               M2,           ;            retarget_r5 +            , REVIEW lines decided in                    ): the R-segment range [       ,        ) of ACI_R is spelled in the canonical AU form [AddrAU.seg0_lo, AddrAU.seg0_hi + 0x1000) (sites/au/AsanLawsA_r2 ed.2; = A_mnPenvA.pv_bytes' right disjunct; AU seg0 =         ..        , same values; retarget_r5's f___do_fini + 0x70 suggestion is a bound, not code). *)
(*        (J2-W, main() on ASan, the exit phase r0,           ): main's ways out after a diagnostic or target_run,
   all ending at exit's entry with amain_postA's facts:
   - XC, the exit-phase context: the heap, the stack below main's sp, main's nine saves (the prologue's frame),
     exit_kitA, stderr's and stdout's FILE at the current memory;
   - mn_epi_exit: main + 0x1fc (a0 = s0 = the code, the restores, ret to ARA, `jal exit`) -> amain_postA;
   - mn_free_exit: free(buf) at main + 0x1f4, then the epilogue (the short / overrun / normal tails);
   - mn_afpost_xc: XC after a diagnostic from the read-phase context;
   - mn_fwrite_free_exit: fwrite(msg) (the short-header and config-overrun messages), free, exit(2);
   - mn_usage_exit: fprintf(stderr, usage, argv[0]) at argc <> 2, the jump to the epilogue, exit(2). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells ITree Nodes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mnPcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StderrW0A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mnBrD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mainStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnCtxA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnDiagA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnW0A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnWUA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnWRA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnWHA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnBrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnBrB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnBrE. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnLoopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Open Scope mspec_scope.

Local Notation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.
Local Notation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le.
Local Notation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
Local Notation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
Local Notation astate := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate.
Local Notation aptr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n).
Local Notation IO := (Driver.io_S psa_so set_so_psa).

(** the usage diagnostic's return: `j` to the epilogue *)
Lemma A_mn_fpr_j : forall (RNG : footprint) (Q : machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evtF psegs RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (wz A_MN_EPI) fc None m (seg_rom psegs)) ->
  evtF psegs RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (wz A_MN_FPR_RA) fc None m (seg_rom psegs)).
Proof. intros until m. intros K. unfold A_MN_FPR_RA, A_MN_EPI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnPcA.AMAIN in *. zstep. exact K. Qed.

Section MnXit.
  Context {rc : runConstT}.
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
  Hypothesis ACI_EFILE : exists iv, In iv CI /\ fst iv <= RSTDERR /\ RSTDERR + 232 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis H1_heap : AHEAPa L RNG0 st1 LB1 m1.
  Hypothesis H1_rt : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m1.
  Hypothesis H1_stderr : stderr_wfile0A m1.   (*         B7: the diagnostics' stderr form *)
  Hypothesis H1_stdout : stdout_file m1 so0.
  Hypothesis H1_exit : exit_kitA m1.
  Hypothesis EK : forall m m', exit_kitA m -> stderr_file m' -> DrvAgree.magree psegs (mn_ekeep AI) m m' -> exit_kitA m'.
  Hypothesis AFWR : afwrite_diag_stmtA.
  Hypothesis AFPR : afprintf_diag_stmtA.
  Hypothesis H1_got : rw_cells psegs m1 A_GOT_STDERR [C8 (wz A_STDERR_CONST)]
                      /\ rw_cells psegs m1 A_STDERR_CONST [C8 (wz RSTDERR)].
  Hypothesis UFE : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; A_MN_EPI]
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Hypothesis UFZ : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  (** main's nine saves, as the prologue left them at the memory after the prologue *)
  Variables (j8 : list byte) (v0 v1 v2 v3 v4 v5 v6 v7 : word) (gp : word).
  Local Notation MRC := (mrc AI L usp lo m1 RNG0).
  Local Notation SP := (wz (usp + -128)).

  Definition mn_frame (m : mem) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (usp + -128) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v7; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v6; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v5; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v3; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v1; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnPcA.ARA)].

  Hypothesis H1_frame : mn_frame m1.
  (**         B7: the stack-protector cells at m1, for the diagnostics' afdiag_pre (A_mnBrD.mrc_ssp moves them) *)
  Variable canary : word.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= ssp_guard /\ ssp_guard + 8 <= snd iv.
  Hypothesis H1_ssp : rw_cells psegs m1 got_ssp [C8 (wz ssp_guard)] /\ rw_cells psegs m1 ssp_guard [C8 canary].
  (**         B7 gap 3: main's literals' shadow at m1, for afdiag_pre (the R segment is a client image range) *)
  Hypothesis ACI_R : forall a, AddrAU.seg0_lo <= a < AddrAU.seg0_hi + 0x1000 -> exists iv, In iv CI /\ fst iv <= a < snd iv.
  Hypothesis H1_cli : cli_strs_okA m1.

  (** the exit phase's context *)
  Definition XC (RNG : footprint) (s : PStateA) (LB : list ablock) (m : mem) : Prop :=
    AHEAPa L RNG (psa_m s) LB m /\ mem_inv psegs m /\ stk psegs m lo (usp + -128) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG0 RNG
    /\ mn_frame m /\ exit_kitA m /\ stderr_file m /\ stdout_file m (psa_so s).

  Lemma pres_magree : forall LBp sp (m m' : mem),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI LBp sp m m' ->
    DrvAgree.magree psegs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LBp sp) m m'.
  Proof. intros LBp sp m m' PR a Ha Hc. exact (PR a Ha Hc). Qed.

  Lemma ci_addr : forall a, (exists iv, In iv CI /\ fst iv <= a /\ a < snd iv) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a.
  Proof. intros a (iv & IN & H1 & H2). exists iv. split; [exact IN| lia]. Qed.

  (** main + 0x1fc to exit's entry *)
  Lemma mn_epi_exit : forall (code : Z) RNG s LB (m : mem)
      (ra t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F' : bvmap 5 word) (fc' : bv 32),
    0 <= code < 256 -> XC RNG s LB m ->
    evtF psegs RNG (amain_postA exit_kitA lo code s RNG)
      (MS (mkR ra SP gp (wz RATP_A) t0 t1 t2 (wz code) s1 a0 a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F' (wz A_MN_EPI) fc' None m (seg_rom psegs)).
  Proof.
    intros until fc'. intros HC (HP & MI & ST & FP & FR & EX & SE & SO).
    pose proof HUSP as (U0 & U1 & U2 & U3 & U4).
    unfold MN_STACK_A, A_MN_FRAME, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A in U2. unfold HIGHMEM_LO in U0.
    pose proof (@ATOP_lo rc) as AL.
    eapply (A_mn_epi RNG _ usp lo j8 v0 v1 v2 v3 v4 v5 v6 v7); [exact FR| exact ST| lia| lia| lia
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| exact HRSTK| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| exact HRIMG| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap]|].
    intros ST48. apply evtF_done.
    unfold amain_postA. do 32 eexists. split; [reflexivity|].
    rewrite (unsigned_lit (usp + -48)) by lia.
    split; [exact HC|]. split; [exact EX|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ HP)|].
    split; [exact SO|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP)|].
    split; [exact MI|]. split; [exact ST48|]. split; [unfold A_MN_EXIT_DEPTH; lia|]. split; [lia|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| exact HRSTK| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap]| lia| lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| exact HRIMG| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap]|].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| exact HRIMGS| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap].
  Qed.

  (** free(buf) at main + 0x1f4 (s0 = the code), then the epilogue *)
  Lemma mn_free_exit : forall (code : Z) RNG s LB (m : mem) (p : aptr) (A n : Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F' : bvmap 5 word) (fc' : bv 32),
    0 <= code < 256 -> XC RNG s LB m -> In (HB p A n) LB ->
    implMDA RNG (afreeD p ;;; mret code) s (fun r s' RNG' ms' => amain_postA exit_kitA lo r s' RNG' ms')
      (MS (mkR ra SP gp (wz RATP_A) t0 t1 t2 (wz code) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F' (wz A_MN_FREE) fc' None m (seg_rom psegs)).
  Proof.
    intros until fc'. intros HC XCm IN. pose proof XCm as (HP & MI & ST & FP & FR & EX & SE & SO).
    apply mpre. eapply (A_mn_hfree RNG _ usp gp (wz RATP_A) F' fc' A). apply evtF_done. cbv beta.
    apply implMDA_bindK.
    eapply (mn_free_br AI L usp lo RNG0 HUSP HRSTK HRTOP RNG s LB m p A n A_MN_EPI code gp);
      [exact HP| exact MI| exact ST| exact FP| exact IN| unfold A_MN_EPI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnPcA.AMAIN; lia
      | unfold A_MN_EPI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnPcA.AMAIN; reflexivity
      | unfold A_MN_EPI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnPcA.AMAIN, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; lia| lia| exact UFE| exact UFZ|].
    intros st' RNG' m' w0 w1 w2 d0 d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 HP' MI' ST' FP' PR'. cbv beta.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret.
    pose proof (pres_magree _ _ _ _ PR') as AG.
    cbv beta.
    apply (mn_epi_exit code RNG' (set_ma st' s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.lb_remove p LB) m');
      [exact HC|].
    split; [exact HP'|]. split; [exact MI'|]. split; [exact ST'|]. split; [first [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FP FP')| exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_le_r _ _ _ _ FP FP')]|].
    split.
    { eapply (DrvAgree.rw_cells_magree psegs _ _ _ _ _ AG FR). intros a Ha. left. cbn [cells_size csize Nat.add] in Ha.
      pose proof HUSP as (_ & _ & _ & _ & U4). lia. }
    assert (SE' : stderr_file m').
    { eapply stderr_file_magree; [exact AG| | exact SE]. intros a Ha. right. left. apply ci_addr.
      destruct ACI_EFILE as (iv & I1 & I2 & I3). exists iv. split; [exact I1| lia]. }
    split.
    { apply (EK m m' EX SE'). eapply magree_weakenM; [exact AG|]. intros a [(H1 & H2)|(a' & H1 & ->)].
      - right. left. exact H1.
      - right. right. right. exists a'. split; [right; left; exact H1|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
          shadow_of, SHB. lia. }
    split; [exact SE'|].
    change (psa_so (set_ma st' s)) with (psa_so s).
    eapply stdout_file_magree; [exact AG| | exact SO]. intros a [Ha|Ha]; right; left; apply ci_addr.
    - destruct ACI_FILE as (iv & I1 & I2 & I3). exists iv. split; [exact I1| lia].
    - destruct ACI_BUF as (iv & I1 & I2 & I3). exists iv. split; [exact I1| lia].
  Qed.

  (** XC after a stderr diagnostic from the read-phase context (or the memory after the prologue) *)
  Lemma mn_afpost_xc : forall RNG RNG' s LB (m m' : mem),
    MRC RNG (psa_m s) LB m -> psa_so s = so0 -> mn_frame m -> exit_kitA m -> fp_le RNG RNG' ->
    munch [(lo, usp + -128); (RSTDERR, RSTDERR + 232); (RERRNO_A, RERRNO_A + 4)] m m' -> wmono psegs m m' ->
    mem_inv psegs m' -> stk psegs m' lo (usp + -128) -> stderr_file m' ->
    XC RNG' s LB m'.
  Proof.
    intros RNG RNG' s LB m m' MR SO FR EX FP' MU WM MI' ST' SE'.
    pose proof (mrc_stdio AI L usp lo m1 RNG0 so0 ACI_EFILE ACI_FILE ACI_BUF H1_stderr H1_stdout RNG (psa_m s) LB m MR)
      as [SE SOF].
    pose proof MR as (HP & MI & ST & SZ & SW & KP & ERR & STG & FP).
    pose proof HUSP as (U0 & U1 & U2 & U3 & U4).
    unfold MN_STACK_A, A_MN_FRAME, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A in U2. unfold HIGHMEM_LO in U0.
    pose proof (@ATOP_lo rc) as AL.
    assert (AGm : DrvAgree.magree psegs (fun a => outside [(lo, usp + -128); (RSTDERR, RSTDERR + 232); (RERRNO_A, RERRNO_A + 4)] a) m m')
      by exact (DrvAgree.magree_of_munch psegs _ _ _ MU WM).
    split.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_rng_mono AI); [exact FP'|].
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP| exact MU| exact WM|].
      destruct ACI_EFILE as ([f1 f2] & INF & IF1 & IF2). destruct ACI_ERRNO as ([e1 e2] & INE & IE1 & IE2).
      cbn [fst snd] in IF1, IF2, IE1, IE2.
      apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range; unfold fst, snd; cbv beta iota.
      - left. left. lia.
      - left. right. left. exists (f1, f2). split; [exact INF|]. unfold fst, snd; cbv beta iota. lia.
      - left. right. left. exists (e1, e2). split; [exact INE|]. unfold fst, snd; cbv beta iota. lia. }
    split; [exact MI'|]. split; [exact ST'|]. split; [first [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FP FP')| exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_le_r _ _ _ _ FP FP')]|].
    split.
    { eapply (DrvAgree.rw_cells_magree psegs _ _ _ _ _ AGm FR). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      cbn [outside]. unfold RERRNO_A, RATP_A. repeat split; intros X; lia. }
    split.
    { apply (EK m m' EX SE'). eapply magree_weakenM; [exact AGm|]. intros a [(H1 & H2)|(a' & H1 & ->)].
      - destruct H1 as (iv & IN & I1 & I2).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as I3.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in I3. unfold mn_iw in H2.
        cbn [outside]. repeat split; intros X; [lia| apply H2; right; right; left; exact X| apply H2; right; left; exact X].
      - destruct H1 as (iv & IN & I1 & I2).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as I3.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as I0.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in I3.
        rewrite shadow_of_div8 by lia. unfold SHB, RERRNO_A. cbn [outside]. repeat split; Z.div_mod_to_equations; lia. }
    split; [exact SE'|].
    rewrite SO. eapply stdout_file_magree; [exact AGm| | exact SOF].
    intros a Ha. cbn [outside]. unfold RERRNO_A. repeat split; intros X; lia.
  Qed.

  (** what the stderr diagnostics take, from the read-phase context *)
  Lemma mrc_afdiag_pre : forall RNG st LB (m : mem), MRC RNG st LB m ->
    afdiag_pre RNG SP (wz RATP_A) lo m.
  Proof.
    intros RNG st LB m MR.
    pose proof (mrc_stdio AI L usp lo m1 RNG0 so0 ACI_EFILE ACI_FILE ACI_BUF H1_stderr H1_stdout RNG st LB m MR) as [SE SOF].
    pose proof MR as (HP & MI & ST & SZ & SW & KP & ERR & STG & FP).
    pose proof HUSP as (U0 & U1 & U2 & U3 & U4).
    unfold MN_STACK_A, A_MN_FRAME, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A in U2. unfold HIGHMEM_LO in U0.
    unfold afdiag_pre. rewrite (unsigned_lit (usp + -128)) by lia.
    split; [exact SE|]. split; [exact ERR|].
    split.
    { exists canary. pose proof H1_ssp as [G1 G2].
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrD.mrc_ssp AI L usp lo m1 RNG0 st1 LB1);
        try eassumption; exact MR. }
    split.
    { eapply cli_strs_okA_magree; [exact KP| | exact H1_cli]. intros a Ha.
      right. right. exists a. split; [right; exact (ACI_R a Ha)| reflexivity]. }
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ HP)|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ H1_heap HP H1_rt)|].
    split; [exact MI|]. split; [exact ST|]. split; [unfold AFDIAG_STK; lia|]. split; [unfold HIGHMEM_LO; lia|].
    split; [lia|].
    split; [unfold stk_shz0, AFDIAG_STK in *; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub;
            [| | | | | exact SZ]; unfold TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A; lia|].
    split; [unfold stk_shw, AFDIAG_STK in *; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub;
            [| | | | | exact SW]; unfold TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A; lia|].
    split; [reflexivity|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| exact HRSTK| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap]| lia| lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap];
            replace (usp + -128) with (usp - 128) by lia; exact HRSTKS|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| exact HRIMG| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap]|].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| exact HRIMGS| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap].
  Qed.

  (** fwrite(msg, len, 1, stderr) (ra main + 0x1f4), then free(buf) and exit(2) *)
  Lemma mn_fwrite_free_exit : forall (d : Driver.diag_msg) RNG s LB (m : mem) (p : aptr) (A n : Z)
      (t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    MRC RNG (psa_m s) LB m -> psa_so s = so0 -> mn_frame m -> exit_kitA m -> In (HB p A n) LB ->
    afwrite_args d a0 a1 a2 ->
    implMDA RNG (Driver.io_diag IO d ;;; afreeD p ;;; mret 2) s (fun r s' RNG' ms' => amain_postA exit_kitA lo r s' RNG' ms')
      (MS (mkR (wz A_MN_FREE) SP gp (wz RATP_A) t0 t1 t2 (wz 2) (wz A) a0 a1 a2 (wz RSTDERR) a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz A_MN_FWRITE_TR) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros MR SO FR EX IN ARGS.
    pose proof HUSP as (U0 & U1 & U2 & U3 & U4).
    unfold MN_STACK_A, A_MN_FRAME, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A in U2. unfold HIGHMEM_LO in U0.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind.
    - apply (AFWR d RNG s (wz A_MN_FREE) SP gp (wz RATP_A) t0 t1 t2 (wz 2) (wz A) a0 a1 a2 (wz RSTDERR) a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo); [exact (mrc_afdiag_pre _ _ _ _ MR)| reflexivity| exact ARGS].
    - intros u s' RNG' ms' (-> & FP' & t0' & t1' & t2' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6'
                           & F' & fc' & m' & EMS & MU & WM & MI' & ST' & SE' & ER' & SZ'). subst ms'. cbv beta.
      rewrite (unsigned_lit (usp + -128)) in MU, ST', SZ' by lia.
      replace (ret_pc (wz A_MN_FREE)) with (wz A_MN_FREE)
        by (symmetry; apply ret_pc_even; unfold A_MN_FREE; [lia| reflexivity]).
      apply (mn_free_exit 2 RNG' s LB m' p A n); [lia| | exact IN].
      exact (mn_afpost_xc RNG RNG' s LB m m' MR SO FR EX FP' MU WM MI' ST' (stderr_wfile0A_file _ SE')).
  Qed.

  (** main's saves and exit's cells at any read-phase memory, from the memory after the prologue *)
  Lemma mrc_frame : forall RNG st LB (m : mem), MRC RNG st LB m -> mn_frame m.
  Proof.
    intros RNG st LB m (_ & _ & _ & _ & _ & KP & _).
    eapply (DrvAgree.rw_cells_magree psegs _ _ _ _ _ KP H1_frame). intros a Ha. left.
    cbn [cells_size csize Nat.add] in Ha. pose proof HUSP as (_ & _ & _ & _ & U4). lia.
  Qed.

  Lemma mrc_exit : forall RNG st LB (m : mem), MRC RNG st LB m -> exit_kitA m.
  Proof.
    intros RNG st LB m MR.
    pose proof (mrc_stdio AI L usp lo m1 RNG0 so0 ACI_EFILE ACI_FILE ACI_BUF H1_stderr H1_stdout RNG st LB m MR) as [SE _].
    pose proof MR as (_ & _ & _ & _ & _ & KP & _).
    apply (EK m1 m H1_exit (stderr_wfile0A_file _ SE)). eapply magree_weakenM; [exact KP|]. intros a Ha. exact (mn_ekeep_keep AI usp a Ha).
  Qed.

  (** argc <> 2: fprintf(stderr, "usage: %s INPUT\n", argv[0]) (ra main + 0x1b4), `j` the epilogue, exit(2) *)
  Lemma mn_usage_exit : forall (s : PStateA) LB (argv0 : list Z) (P0 : Z)
      (ra t0 t1 t2 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    MRC RNG0 (psa_m s) LB m1 -> psa_so s = so0 ->
    rw_cells psegs m1 (usp + 8) [C8 (wz P0)] -> rng RNG0 (usp + 8) 8 -> afdiag_str RNG0 m1 P0 argv0 lo (usp - 128) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->   (*         B7 gap 6 *)
    implMDA RNG0 (Driver.io_diag IO (Driver.DUsage argv0) ;;; mret 2) s
      (fun r s' RNG' ms' => amain_postA exit_kitA lo r s' RNG' ms')
      (MS (mkR ra SP gp (wz RATP_A) t0 t1 t2 (wz 2) s1 a0 (wz (usp + 8)) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz A_MN_USAGE) fc None m1 (seg_rom psegs)).
  Proof.
    intros until fc. intros MR SO AV RAV AS HFR.
    pose proof HUSP as (U0 & U1 & U2 & U3 & U4).
    unfold MN_STACK_A, A_MN_FRAME, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A in U2. unfold HIGHMEM_LO in U0.
    destruct (mrc_got AI L usp lo m1 RNG0 st1 LB1 H1_heap H1_got RNG0 (psa_m s) LB m1 MR) as [G1 G2].
    pose proof AS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IH & PH).
    apply mpre.
    eapply (A_mn_usage_call RNG0 _ usp P0); [exact G1| exact G2| exact AV| lia| lia| exact HRIMG| exact RAV|].
    apply evtF_done. cbv beta.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind.
    - apply (AFPR (Driver.DUsage argv0) RNG0 s (wz A_MN_FPR_RA) SP gp (wz RATP_A) t0 t1 t2 (wz 2) s1 (wz RSTDERR)
               (wz A_FMT_USAGE) (wz P0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 lo);
        [exact (mrc_afdiag_pre _ _ _ _ MR)| reflexivity| | exact HFR].
      unfold afprintf_args. split; [reflexivity|].
      rewrite !unsigned_lit by (unfold zlength in PH; lia). replace (usp + -128) with (usp - 128) by lia. exact AS.
    - intros u s' RNG' ms' (-> & FP' & t0' & t1' & t2' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6'
                           & F' & fc' & m' & EMS & MU & WM & MI' & ST' & SE' & ER' & SZ'). subst ms'. cbv beta.
      rewrite (unsigned_lit (usp + -128)) in MU, ST', SZ' by lia.
      replace (ret_pc (wz A_MN_FPR_RA)) with (wz A_MN_FPR_RA)
        by (symmetry; apply ret_pc_even; unfold A_MN_FPR_RA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnPcA.AMAIN; [lia| reflexivity]).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret.
      apply A_mn_fpr_j. cbv beta.
      apply (mn_epi_exit 2 RNG' s LB m'); [lia|].
      exact (mn_afpost_xc RNG0 RNG' s LB m1 m' MR SO H1_frame H1_exit FP' MU WM MI' ST' (stderr_wfile0A_file _ SE')).
  Qed.

  (** after read_all, len <= 5: fwrite the short-header message, free(buf), exit(2) *)
  Lemma mn_short_exit : forall RNG (s : PStateA) LB (m : mem) (p : aptr) (A cap : Z) (content : list Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    MRC RNG (psa_m s) (HB p A cap :: LB) m -> psa_so s = so0 -> zlength content <= 5 ->
    implMDA RNG (Driver.io_diag IO Driver.DShortHdr ;;; afreeD p ;;; mret 2) s
      (fun r s' RNG' ms' => amain_postA exit_kitA lo r s' RNG' ms')
      (MS (mkR ra SP gp (wz RATP_A) t0 t1 t2 (wz 2) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
               s2 (wz (zlength content)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz A_MN_CL_RA) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros MR SO HL.
    assert (ZL0 : 0 <= zlength content) by (unfold zlength; lia).
    pose proof MR as (_ & _ & _ & _ & _ & _ & _ & _ & FP).
    destruct (mrc_got AI L usp lo m1 RNG0 st1 LB1 H1_heap H1_got RNG (psa_m s) _ m MR) as [G1 G2].
    apply mpre.
    eapply (A_mn_hshort RNG _ usp gp (wz RATP_A) F fc (zlength content)); [lia| exact G1| exact G2
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| exact HRIMG| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap]|].
    apply evtF_done. cbv beta.
    apply (mn_fwrite_free_exit Driver.DShortHdr RNG s (HB p A cap :: LB) m p A cap);
      [exact MR| exact SO| exact (mrc_frame _ _ _ _ MR)| exact (mrc_exit _ _ _ _ MR)| left; reflexivity|].
    split; [reflexivity|]. split; reflexivity.
  Qed.

  (** after read_all, 6 <= len < 6 + config_len: fwrite the overrun message, free(buf), exit(2) *)
  Lemma mn_over_exit : forall RNG (s : PStateA) LB (m : mem) (p : aptr) (A cap : Z) (content : list Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    MRC RNG (psa_m s) (HB p A cap :: LB) m -> psa_so s = so0 -> rd_binv m A cap content ->
    6 <= zlength content -> zlength content < 6 + Z.land (Driver.le16 content) 0x7fff ->
    implMDA RNG (Driver.io_diag IO Driver.DCfgOverrun ;;; afreeD p ;;; mret 2) s
      (fun r s' RNG' ms' => amain_postA exit_kitA lo r s' RNG' ms')
      (MS (mkR ra SP gp (wz RATP_A) t0 t1 t2 (wz 2) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
               s2 (wz (zlength content)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz A_MN_CL_RA) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros MR SO (cb & rest & EC & LN & RW) H6 HO.
    pose proof MR as (HP & _ & _ & _ & _ & _ & _ & _ & FP).
    destruct (mrc_got AI L usp lo m1 RNG0 st1 LB1 H1_heap H1_got RNG (psa_m s) _ m MR) as [G1 G2].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HP (or_introl eq_refl))
      as (_ & BR & RA & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk_lin _ _ (proj1 BR)) as BL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BL.
    pose proof (@ATOP_hi rc) as AH.
    assert (LC : zlength content = Z.of_nat (length cb)) by (rewrite EC; unfold zlength; rewrite length_map; reflexivity).
    destruct cb as [|d0 [|d1 cb']]; [cbn in LC; lia| cbn in LC; lia|].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.rw_cells_bytes_at' _ _ _ _ RW) as BA.
    cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA. cbn [app] in BA.
    assert (E16 : Driver.le16 content = bv_unsigned d0 + bv_unsigned d1 * 256) by (rewrite EC; reflexivity).
    rewrite E16 in HO.
    apply mpre.
    eapply (A_mn_hcfg RNG _ usp gp (wz RATP_A) F fc A (zlength content)
              (Z.land (bv_unsigned d0 + bv_unsigned d1 * 256) 32767) d0 d1 (cb' ++ rest));
      [lia| lia| lia| reflexivity| exact BA
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RA| lia| lia]| |].
    - intros _ a0' a1'.
      eapply (A_mn_hover RNG _ usp gp (wz RATP_A) F fc); [exact G1| exact G2
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| exact HRIMG| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap]|].
      apply evtF_done. cbv beta.
      apply (mn_fwrite_free_exit Driver.DCfgOverrun RNG s (HB p A cap :: LB) m p A cap);
        [exact MR| exact SO| exact (mrc_frame _ _ _ _ MR)| exact (mrc_exit _ _ _ _ MR)| left; reflexivity|].
      split; [reflexivity|]. split; reflexivity.
    - intros HR. exfalso. lia.
  Qed.
End MnXit.

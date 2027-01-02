(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET r1 (         ,               M2,           ;            retarget_r5 +            , REVIEW lines decided in                    ): the R-segment range [       ,        ) of ACI_R is spelled in the canonical AU form [AddrAU.seg0_lo, AddrAU.seg0_hi + 0x1000) (sites/au/AsanLawsA_r2 ed.2; = A_mnPenvA.pv_bytes' right disjunct; AU seg0 =         ..        , same values; retarget_r5's f___do_fini + 0x70 suggestion is a bound, not code). RE-FIT r1: the r2 RTlsA.rauxv_okA (exists av vs r rnd), as tree T's apiport ASan A_mnTopA l.206-208;      speed: `clear` before the CELLS closers' constant bound goals. *)
(*        (J2-W, main() on ASan, THE TOP r0,           ; set 17): A_mainStmt.amain_stmtA (r3) from the walk: main's
   prologue (A_mnW0A), the memory after it as m1 with every fact the walk's sections take (from amain_preA through the
   prologue's one write, its frame), then the argc test: A_mnMainA.mn_main_usage / mn_main_read, with target_run's path
   A_mnRunA.mn_run_exit. The section hypotheses are what J1 discharges at the instance: the allocator's client ranges
   (the ACI hypotheses), exit_kitA's and glob_shzA's frames (EK, GSF), the two stderr calls (AFPR, AFWR) and target_run (TR). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Cells Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_syscalls. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mnPcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StderrW0A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mainStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnCtxA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnDiagA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnW0A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnWUA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnWRA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnWHA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnBrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnBrB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnBrE. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnXitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnPenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnRdAllA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnMainA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnRunA.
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
Local Notation in_ranges := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges.
Local Notation got_ssp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.got_ssp.
Local Notation ssp_guard := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard.

(* ShadowKitA.shw_sub without bounds on the outer window (asan_win's RLO / RHI carry none) *)
Lemma shw_subW : forall segs m P len P' len',
  0 < len -> P <= P' -> 0 < len' -> P' + len' <= P + len -> shw segs m P len -> shw segs m P' len'.
Proof.
  intros segs m P len P' len' HL HPP HL' HE H.
  unfold shw, Mem.wr_at, shadow_of, nshz in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  destruct H as (H0 & H1 & H).
  rewrite Z2Nat.id in H1, H by (Z.div_mod_to_equations; lia).
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  intros i Hi. specialize (H (P' / 8 - P / 8 + i) ltac:(Z.div_mod_to_equations; lia)).
  replace (P' / 8 + SHB + i) with (P / 8 + SHB + (P' / 8 - P / 8 + i)) by lia. exact H.
Qed.

Section MnTop.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  (** the allocator's client image ranges the walk reads through *)
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_ERRNO8 : exists iv, In iv CI /\ fst iv <= 8 * (RERRNO_A / 8) /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_STAGE : exists iv, In iv CI /\ fst iv <= A_STG_WLO /\ A_STG_WHI <= snd iv.
  Hypothesis ACI_EFILE : exists iv, In iv CI /\ fst iv <= RSTDERR /\ RSTDERR + 232 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= ssp_guard /\ ssp_guard + 8 <= snd iv.
  Hypothesis ACI_AEF : exists iv, In iv CI /\ fst iv <= PAEF_BLOCK /\ PAEF_BLOCK + 24 <= snd iv.
  Hypothesis ACI_AEFX : exists iv, In iv CI /\ fst iv <= PAEF_EXT /\ PAEF_EXT + 4096 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_PVB : forall a, pv_bytes a -> exists iv, In iv CI /\ fst iv <= a < snd iv.
  Hypothesis ACI_PVS : forall a, pv_shad a -> exists iv, In iv CI /\ fst iv <= a < snd iv.
  (** exit_kitA's and glob_shzA's frames, the two stderr calls, target_run *)
  Hypothesis EK : forall m m', exit_kitA m -> stderr_file m' -> DrvAgree.magree psegs (mn_ekeep AI) m m' -> exit_kitA m'.
  Hypothesis GSF : forall m m', glob_shzA m ->
    DrvAgree.magree psegs (fun a => exists a', in_ranges CI a' /\ a = shadow_of a') m m' -> glob_shzA m'.
  Hypothesis AFPR : afprintf_diag_stmtA.
  Hypothesis AFWR : afwrite_diag_stmtA.
  Hypothesis TR : dtarget_run_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.

  Theorem amain_okA : amain_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Proof.
    unfold amain_stmtA.
    intros L RNG s LF m usp AB lo argv t0 t1 t2 a3 a4 a5 a6 a7 s1 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc PRE FRM.
    destruct PRE as [ARGV ARGC VARGV HEAP FAKE FAKEALL SM5 SM3 SM0 SM2 SM1 SM23 TRC RESVOK MTR FTR TRM TRF ZAL DSLC STAGE AEF ERRNO
                     SPTR SOUT SERR CLI EGOT SSP RT ARTC RELRO GSH GSHS DSLW PENV EXIT INV AUXV ABR UTOP STK LOB SP0 SHZ SHW USPH
                     RSTK RSP RSTKS RSPS RIMG RIMGS RFAKE].
    cbv zeta.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof LOB as [LO1 LO2]. pose proof USPH as [U16 HLO].
    unfold MN_STACK_A, A_MN_FRAME, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A in LO2. unfold HIGHMEM_LO in HLO.
    assert (HUSP : HIGHMEM_LO <= lo /\ ATOP + 4096 <= lo /\ lo <= usp - 48 - MN_STACK_A /\ usp mod 16 = 0
                   /\ usp + 192 <= 2 ^ 47)
      by (unfold HIGHMEM_LO, MN_STACK_A, A_MN_FRAME, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A; lia).
    pose proof VARGV as ((VA1 & VA1b) & VA2 & VA4 & VA5 & VA6).
    apply mpre.
    eapply (A_mn_prologue RNG _ usp lo (Z.of_nat (length argv)));
      [exact STK| lia| lia| lia| exact INV| lia
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSP| lia| lia]|].
    intros j8 m1 FR1 ST1 MU WM MI1.
    (* the memory after the prologue: one write, main's frame [usp - 128, usp - 48) *)
    assert (AGP : DrvAgree.magree psegs (fun a => outside [(usp - 128, usp - 48)] a) m m1)
      by exact (DrvAgree.magree_of_munch psegs _ _ _ MU WM).
    assert (OUT : forall a, a < usp - 128 \/ usp - 48 <= a -> outside [(usp - 128, usp - 48)] a)
      by (intros a Ha; cbn [outside]; split; [intros X; lia| exact I]).
    assert (OUTI : forall a, 0 <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI ->
                     outside [(usp - 128, usp - 48)] a)
      by (intros a Ha; apply OUT; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in Ha; lia).
    assert (OUTS : forall a', 0 <= a' < 2 ^ 47 -> outside [(usp - 128, usp - 48)] (shadow_of a')).
    { intros a' Ha. apply OUT. left. rewrite shadow_of_div8 by lia. unfold SHB. Z.div_mod_to_equations. lia. }
    assert (CELLS : forall a cs, rw_cells psegs m a cs -> 0 <= a -> a + Z.of_nat (cells_size cs) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI ->
                      rw_cells psegs m1 a cs).
    { intros a cs RW0 H0 H1. eapply (DrvAgree.rw_cells_magree psegs _ _ _ _ _ AGP RW0). intros x Hx. apply OUTI. lia. }
    assert (SHZ0T : forall P len, shz0 psegs m P len -> 0 <= P -> 0 < len -> P + len <= 2 ^ 47 -> shz0 psegs m1 P len).
    { intros P len S H0 HL H1. unfold shz0, u8ro in *.
      eapply DrvAgree.bytes_at_magree; [exact AGP| exact S|]. intros x Hx. rewrite repeat_length in Hx.
      rewrite shadow_of_div8 in Hx by lia. unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia.
      change (2 ^ 3) with 8 in Hx. rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia).
      apply OUT. left. unfold SHB in *. Z.div_mod_to_equations. lia. }
    assert (SHZT : forall P len, shz psegs m P len -> 0 <= P -> 0 < len -> P + len <= 2 ^ 47 -> shz psegs m1 P len).
    { intros P len S H0 HL H1. apply (shz_magreeK usp _ m m1 P len AGP H0 HL S). intros x Hx.
      rewrite shadow_of_div8 in Hx by lia. unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia.
      change (2 ^ 3) with 8 in Hx. rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia).
      apply OUT. left. unfold SHB in *. Z.div_mod_to_equations. lia. }
    assert (H1_heap : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG (psa_m s) LF m1).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HEAP| exact MU| exact WM|].
      apply Forall_cons; [| apply Forall_nil].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range; unfold fst, snd; cbv beta iota.
      left. left. lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HEAP H1_heap RT) as H1_rt.
    destruct STAGE as ((sj & SJL & SJ) & SZST & (AMR & NSZ & RLO & RHI & RL0 & RH0 & RL1 & RH1 & SWST)).
    assert (H1_stg : exists sj, length sj = Z.to_nat A_READ_STAGE_LEN /\ rw_cells psegs m1 A_READ_STAGE [CB (Z.to_nat A_READ_STAGE_LEN) sj]).
    { exists sj. split; [exact SJL|]. apply CELLS; [exact SJ| unfold A_READ_STAGE; lia|].
      cbn [cells_size csize Nat.add]. unfold A_READ_STAGE, A_READ_STAGE_LEN, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI. lia. }
    assert (H1_shz : shz psegs m1 A_READ_STAGE A_READ_STAGE_LEN)
      by (apply SHZT; [exact SZST| unfold A_READ_STAGE; lia| unfold A_READ_STAGE_LEN; lia| unfold A_READ_STAGE, A_READ_STAGE_LEN; lia]).
    assert (H1_shw : shw psegs m1 A_STG_WLO (A_STG_WHI - A_STG_WLO)).
    { change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in SWST.
      unfold shw in *. apply (wr_at_transport psegs m m1 _ _); [| exact WM].
      fold (shw psegs m A_STG_WLO (A_STG_WHI - A_STG_WLO)).
      eapply shw_subW; [| | | | exact SWST];
        unfold A_STG_WLO, A_STG_WHI, A_READ_STAGE, A_READ_STAGE_LEN in *; Z.div_mod_to_equations; lia. }
    assert (H1_stderr : stderr_wfile0A m1)
      by (eapply stderr_wfile0A_magree; [exact AGP| | exact SERR]; intros a Ha; apply OUTI;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia).
    assert (H1_stdout : stdout_file m1 (psa_so s))
      by (eapply stdout_file_magree; [exact AGP| | exact SOUT]; intros a Ha; apply OUTI;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia).
    assert (H1_exit : exit_kitA m1).
    { apply (EK m m1 EXIT (stderr_wfile0A_file _ H1_stderr)). eapply magree_weakenM; [exact AGP|]. intros a [(H1 & _)|(a' & H1 & ->)].
      - apply OUTI. destruct H1 as (iv & IN & I1 & I2).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN). lia.
      - apply OUTS. destruct H1 as (iv & IN & I1 & I2).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in *. lia. }
    assert (H1_got : rw_cells psegs m1 A_GOT_STDERR [C8 (wz A_STDERR_CONST)] /\ rw_cells psegs m1 A_STDERR_CONST [C8 (wz RSTDERR)]).
    { destruct EGOT as [G1 G2]. unfold A_GOT_STDERR, A_STDERR_CONST.
      split; (apply CELLS; [eassumption| clear; lia| cbn [cells_size csize Nat.add]; clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia]). }
    destruct SSP as (canary & SS1 & SS2).
    assert (H1_ssp : rw_cells psegs m1 got_ssp [C8 (wz ssp_guard)] /\ rw_cells psegs m1 ssp_guard [C8 canary]).
    { unfold got_ssp, ssp_guard, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.got_ssp,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard in *.
      split; (apply CELLS; [eassumption| clear; lia| cbn [cells_size csize Nat.add]; clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia]). }
    (*         B7 gap 3: the R segment is a client image range (penvA's), and main's literals' shadow at m1 *)
    assert (ACI_R : forall a, AddrAU.seg0_lo <= a < AddrAU.seg0_hi + 0x1000 -> exists iv, In iv CI /\ fst iv <= a < snd iv)
      by (intros a Ha; apply ACI_PVB; right; exact Ha).
    assert (H1_cli : cli_strs_okA m1)
      by (eapply cli_strs_okA_magree; [exact AGP| | exact CLI]; intros a Ha; cbv beta; apply OUTS; lia).
    assert (H1_frame : mn_frame usp j8 (wz (usp + 8)) s1 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnPcA.AMAIN) (wz (usp + 8 * Z.of_nat (length argv) + 16))
                         s4 s5 s6 s7 m1) by exact FR1.
    assert (H1_aef : aef_cellsIA m1).
    { destruct AEF as (E1 & E2 & E3). unfold aef_cellsIA, PAEF_BLOCK, PAEF_EXT in *.
      split; [| split].   (*           speed (    ): one sentence per cell fact *)
      1: (apply CELLS; [exact E1| clear; lia| cbn [cells_size csize Nat.add]; clear;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia]).
      1: (apply CELLS; [exact E2| clear; lia| cbn [cells_size csize Nat.add]; clear;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia]).
      1: (apply CELLS; [exact E3| clear; lia| cbn [cells_size csize Nat.add]; clear;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia]). }
    assert (H1_dslc : dslc_cellsIA m1).
    { destruct DSLC as (E1 & E2 & E3 & E4 & E5 & E6 & E7). unfold dslc_cellsIA.
      repeat match goal with |- _ /\ _ => split end.   (*           speed (    ): one sentence per cell fact *)
      1: (apply CELLS; [exact E1| clear; lia| cbn [cells_size csize Nat.add]; clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia]).
      1: (apply CELLS; [exact E2| clear; lia| cbn [cells_size csize Nat.add]; clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia]).
      1: (apply CELLS; [exact E3| clear; lia| cbn [cells_size csize Nat.add]; clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia]).
      1: (apply CELLS; [exact E4| clear; lia| cbn [cells_size csize Nat.add]; clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia]).
      1: (apply CELLS; [exact E5| clear; lia| cbn [cells_size csize Nat.add]; clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia]).
      1: (apply CELLS; [exact E6| clear; lia| cbn [cells_size csize Nat.add]; clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia]).
      1: (apply CELLS; [exact E7| clear; lia| cbn [cells_size csize Nat.add]; clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia]). }
    assert (H1_sptr : astdout_ptr_cells m1).
    { destruct SPTR as (E1 & E2). unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *.
      split; (apply CELLS; [eassumption| clear; lia| cbn [cells_size csize Nat.add]; clear;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia]). }
    assert (H1_auxv : rauxv_okA m1 AB).
    { (*           RE-FIT r1: the r2 RTlsA.rauxv_okA (exists av vs r rnd), as tree T's apiport ASan A_mnTopA l.206-208 *)
      destruct AUXV as (av & axvs & axr & rnd & C1 & B1 & B2 & XS).
      pose proof XS as (X1 & X2 & X3 & X4 & X5 & _).
      exists av, axvs, axr, rnd. split; [| split; [| split]].
      - apply CELLS; [exact C1| unfold RAUXV_CELL; lia| cbn [cells_size csize Nat.add];
          unfold RAUXV_CELL, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia].
      - eapply DrvAgree.bytes_at_magree; [exact AGP| exact B1|]. intros x Hx. apply OUT. right. lia.
      - eapply DrvAgree.bytes_at_magree; [exact AGP| exact B2|]. intros x Hx. apply OUT. right. lia.
      - exact XS. }
    assert (H1_gsh : glob_shzA m1).
    { apply (GSF m m1 GSH). eapply magree_weakenM; [exact AGP|]. intros a (a' & (iv & IN & I1 & I2) & ->).
      apply OUTS. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in *. lia. }
    assert (H1_gshS : glob_shzS m1).
    { destruct GSHS as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12).
      unfold glob_shzS, PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX, RERRNO_A, RATP_A in *.
      split; [apply SHZT; [exact G1| lia| lia| lia]|].
      split; [apply SHZT; [exact G2| lia| lia| lia]|].
      repeat match goal with |- _ /\ _ => split end; (apply SHZ0T; [eassumption| lia| lia| lia]). }
    assert (H1_dslw : shw psegs m1 A_DSLC_LO (A_DSLC_HI - A_DSLC_LO))
      by (unfold shw in *; exact (wr_at_transport psegs m m1 _ _ DSLW WM)).
    assert (H1_penv : penvA_m m1).
    { apply (penvA_m_keepR AI m m1 L RNG (psa_m s) LF L RNG (psa_m s) LF); [| | exact HEAP| exact H1_heap| exact PENV].
      - intros a Ha. apply AGP; [| apply OUTI]; unfold pv_bytes in Ha; destruct Ha as [Ha|Ha];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in *;
          lia.
      - intros a' Ha. pose proof (ACI_PVS a' Ha) as (iv & IN & I1 & I2).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in *.
        apply AGP; [rewrite shadow_of_div8 by lia; unfold SHB; Z.div_mod_to_equations; lia| apply OUTS; lia]. }
    assert (MRC0 : mrc AI L usp lo m1 RNG RNG (psa_m s) LF m1).
    { split; [exact H1_heap|]. split; [exact MI1|]. split; [exact ST1|].
      split.
      { unfold stk_shz0 in *. apply SHZ0T; [| unfold TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A; lia
                                             | unfold TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A; lia
                                             | unfold TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A; lia].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact SHZ];
          unfold MN_STACK_A, A_MN_FRAME, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A; lia. }
      split.
      { unfold stk_shw, shw in *. apply (wr_at_transport psegs m m1 _ _); [| exact WM].
        fold (shw psegs m (usp + -128 - TR_STACK_A) TR_STACK_A).
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub; [| | | | | exact SHW];
          unfold MN_STACK_A, A_MN_FRAME, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A; lia. }
      split; [exact (DrvAgree.magree_refl psegs _ m1)|].
      split; [destruct ERRNO as (errv & ER0); exists errv; apply CELLS; [exact ER0| unfold RERRNO_A, RATP_A; lia
               | cbn [cells_size csize Nat.add]; unfold RERRNO_A, RATP_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia]|].
      split; [exact H1_stg|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl. }
    assert (HRSTK : rng RNG lo (usp + -48 - lo))
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSP| lia| lia]).
    assert (HRSTKS : rng RNG (shadow_of lo) (shadow_of (usp - 128) - shadow_of lo)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSPS| lia|].
      rewrite !shadow_of_div8 by lia. Z.div_mod_to_equations. lia. }
    (* the unwinder rows *)
    assert (UM1 : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; A_MN_M1_RA]
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L)) by (apply MTR; left; reflexivity).
    assert (UM2 : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; A_MN_M2_RA]
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L)) by (apply MTR; right; left; reflexivity).
    assert (UFR : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; A_MN_READ]
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L)) by (apply FTR; left; reflexivity).
    assert (UFE : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; A_MN_EPI]
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L)) by (apply FTR; right; left; reflexivity).
    destruct ZAL as (HZAL & UMZ & UFZ).
    (* argv[0], argv[1] as %s arguments at m1 *)
    assert (ASTR : forall p a, astr_okA RNG m usp p a -> Z.of_nat (length a) <= 131071 ->
                     afdiag_str RNG m1 p (map bv_unsigned a) lo (usp - 128)).
    { intros p a (NUL & BY & SZA & GE & LE & R & W & AW & SL) LEN. unfold afdiag_str, zlength. rewrite length_map.
      rewrite DrvAgree.zbytes_map_unsigned'.
      split; [eapply DrvAgree.bytes_at_magree; [exact AGP| exact BY|]; intros x Hx; rewrite length_app in Hx;
              cbn [length] in Hx; apply OUT; right; lia|].
      split; [exact (DrvAgree.map_unsigned_pos a NUL)|].
      split; [lia|].
      split; [apply SHZT; [exact SZA| lia| lia| lia]|].
      split; [exact R|]. split; [exact W|]. split; [exact (asan_win_wmonoA _ _ _ _ AW WM)|].
      split.
      { eapply str_slackA_keep; [exact AGP| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl| | exact SL].
        intros x Hx. cbv beta. apply OUT. right. lia. }
      split; [lia|]. split; [lia| lia]. }
    split; intros HA.
    - (* argc = 2: read_all and the rest *)
      apply evtF_done. cbv beta.
      destruct argv as [|arg0 [|arg1 [|arg2 argv']]]; cbn [length] in HA; try lia.
      destruct ARGV as [_ A1]. destruct (A1 eq_refl) as (P1 & HARGV0 & AS1).
      pose proof AS1 as (HNUL & HPBY0 & _ & HP1 & HPE & HPR & _).
      cbn [nth] in AS1, HNUL, HPBY0, HP1, HPE, HPR.
      pose proof VA4 as VA4'. inversion VA4' as [|x l L0 VA4a]; subst. inversion VA4a as [|x l L1 _]; subst.
      pose proof VA6 as VA6'. cbn [tl] in VA6'. inversion VA6' as [|x l (HNSL & _) _]; subst.
      cbn [length] in RSP.
      assert (HARGV : rw_cells psegs m1 (usp + 16) [C8 (wz P1)]).
      { eapply (DrvAgree.rw_cells_magree psegs _ _ _ _ _ AGP HARGV0). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
        apply OUT. right. lia. }
      assert (HPBY : bytes_at psegs m1 P1 (arg1 ++ [Z_to_bv 8 0])).
      { eapply DrvAgree.bytes_at_magree; [exact AGP| exact HPBY0|]. intros x Hx. rewrite length_app in Hx.
        cbn [length] in Hx. apply OUT. right. lia. }
      assert (HRARGV : rng RNG (usp + 16) 8)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSP| lia| lia]).
      pose proof (mn_run_exit RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA L usp lo m1 RNG (psa_m s) LF
                    (psa_so s) HUSP HRSTK RSTK RSTKS RIMG RIMGS RFAKE ACI_ERRNO8 ACI_EFILE ACI_FILE ACI_BUF ACI_AEF ACI_AEFX
                    ACI_DSLC ACI_AUXV ACI_PVB ACI_PVS RESVOK H1_heap H1_rt H1_stderr H1_stdout H1_exit EK GSF TR UFE UMZ UFZ HZAL
                    TRM TRF (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnPcA.AGP) s8 s9 s10 s11 FR fc LF j8 (wz (usp + 8)) s1 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnPcA.AMAIN)
                    (wz (usp + 8 * Z.of_nat (length [arg0; arg1]) + 16)) s4 s5 s6 s7 H1_frame AB ABR H1_auxv H1_aef H1_dslc
                    H1_sptr H1_gsh H1_gshS H1_dslw H1_penv FAKE FAKEALL SM5 SM3 SM0 SM2 SM1 SM23 TRC SP0 FRM) as MN_RUN.
      unfold amain_modelA, main_modelD.
      replace (negb (Z.of_nat (length (map (map bv_unsigned) [arg0; arg1])) =? 2)) with false by reflexivity.
      cbv iota.
      eapply (mn_main_read RESV zstepD zkill_def zkill_inf zser_def zser_inf AI exit_kitA L usp lo m1 RNG (psa_m s) LF (psa_so s)
                HUSP HRSTK HRSTKS RSTK RIMG RIMGS ACI_ERRNO ACI_STAGE ACI_EFILE ACI_FILE ACI_BUF ACI_SSP ACI_R RESVOK
                H1_heap H1_rt H1_shz H1_shw H1_stderr H1_stdout H1_exit H1_got canary H1_ssp H1_cli EK AFPR AFWR UM1 UM2 UMZ UFR UFE UFZ
                (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnPcA.AGP) s8 s9 s10 s11 FR fc LF j8 (wz (usp + 8)) s1 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnPcA.AMAIN)
                (wz (usp + 8 * Z.of_nat (length [arg0; arg1]) + 16)) s4 s5 s6 s7 H1_frame FRM
                MN_RUN P1 arg1 (map bv_unsigned arg1) eq_refl HP1 (ASTR P1 arg1 AS1 L1) HPBY HPR HNUL HNSL HARGV HRARGV s);
        [exact MRC0| reflexivity].
    - (* argc <> 2: the usage message *)
      apply evtF_done. cbv beta.
      destruct ARGV as [(P0 & AV0 & AS0) _].
      destruct argv as [|arg0 argv']; [cbn [length] in VA1; lia|].
      pose proof VA4 as VA4'. inversion VA4' as [|x l L0 _]; subst.
      unfold amain_modelA, main_modelD.
      replace (negb (Z.of_nat (length (map (map bv_unsigned) (arg0 :: argv'))) =? 2)) with true
        by (rewrite length_map; symmetry; apply negb_true_iff, Z.eqb_neq; exact HA).
      cbv iota.
      assert (AV1 : rw_cells psegs m1 (usp + 8) [C8 (wz P0)]).
      { eapply (DrvAgree.rw_cells_magree psegs _ _ _ _ _ AGP AV0). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
        apply OUT. right. lia. }
      eapply (mn_main_usage AI exit_kitA L usp lo m1 RNG (psa_m s) LF (psa_so s) HUSP HRSTK HRSTKS RIMG RIMGS
                ACI_ERRNO ACI_EFILE ACI_FILE ACI_BUF ACI_SSP ACI_R H1_heap H1_rt H1_stderr H1_stdout H1_exit H1_got canary
                H1_ssp H1_cli EK AFPR
                (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnPcA.AGP) s8 s9 s10 s11 FR fc LF j8 (wz (usp + 8)) s1 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnPcA.AMAIN)
                (wz (usp + 8 * Z.of_nat (length (arg0 :: argv')) + 16)) s4 s5 s6 s7 H1_frame FRM s (map bv_unsigned arg0) P0);
        [exact MRC0| reflexivity| exact AV1
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSP| lia| lia]
        | exact (ASTR P0 arg0 AS0 L0)].
  Qed.
End MnTop.

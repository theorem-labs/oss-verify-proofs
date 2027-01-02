(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET r1 (         ,               M2,           ;            retarget_r5 +            , REVIEW lines decided in                    ): the R-segment range [       ,        ) of ACI_R is spelled in the canonical AU form [AddrAU.seg0_lo, AddrAU.seg0_hi + 0x1000) (sites/au/AsanLawsA_r2 ed.2; = A_mnPenvA.pv_bytes' right disjunct; AU seg0 =         ..        , same values; retarget_r5's f___do_fini + 0x70 suggestion is a bound, not code). *)
(*        (J2-W, main() on ASan, bridges r0,           ): main's exits. Every path ends at exit's entry with
   amain_postA's facts; they all come from one record, mn_exit_facts, at the end's memory:
   - exit_kitA: from the memory after the prologue through EK (the section hypothesis J1 discharges with
     ExitA.exit_kitA_frame): the client image ranges outside main's own image writes, and their shadow, agree;
   - artcells / relro_noneA from the heap (AI_rtcells / AI_relro), stdout's FILE from m1 through the agreements.
   This file: the transports of stdout / stderr FILE facts, mn_ekeep, mn_exit_facts, and the fprintf exit
   (mn_diag_br: the diagnostic through AFPR, at A_MN_ETAIL with mn_exit_facts; mn_etail_exit: exit(2)). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StderrW0A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mainStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnCtxA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnDiagA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnWRA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnBrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mnBrD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.
Local Notation in_ranges := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges.
Local Notation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
Local Notation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
Local Notation astate := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate.

(** stdout's / stderr's FILE facts across an agreement on their bytes *)
Lemma stdout_file_magree : forall (P : Z -> Prop) (m m' : mem) so,
  DrvAgree.magree psegs P m m' -> (forall a, (RSTDOUT <= a < RSTDOUT + 232) \/ (RSTDOUT_BUF <= a < RSTDOUT_BUF + 1024) -> P a) ->
  stdout_file m so -> stdout_file m' so.
Proof.
  intros P m m' so AG HP (flags & mode & tail & bufb & S1 & S2 & S3 & S4 & S5 & S6).
  exists flags, mode, tail, bufb. split.
  - eapply (DrvAgree.rw_cells_magree psegs _ _ _ _ _ AG S1). intros a Ha. apply HP. left.
    cbn [cells_size csize file_cells Nat.add] in Ha. lia.
  - split; [exact S2|]. split; [| exact (conj S4 (conj S5 S6))].
    eapply (DrvAgree.rw_cells_magree psegs _ _ _ _ _ AG S3). intros a Ha. apply HP. right.
    cbn [cells_size csize Nat.add] in Ha. lia.
Qed.

Lemma stderr_file_magree : forall (P : Z -> Prop) (m m' : mem),
  DrvAgree.magree psegs P m m' -> (forall a, RSTDERR <= a < RSTDERR + 232 -> P a) -> stderr_file m -> stderr_file m'.
Proof.
  intros P m m' AG HP (flags & mode & e & wend & tail & S1). exists flags, mode, e, wend, tail.
  eapply (DrvAgree.rw_cells_magree psegs _ _ _ _ _ AG S1). intros a Ha. apply HP.
  cbn [cells_size csize file_cells Nat.add] in Ha. lia.
Qed.

Section MnBrE.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).

  (** main's own image writes, the whole run before target_run: read_stage, errno, stderr's FILE, dsl_alloc_armed,
               's block (12 bytes) *)
  Definition mn_iw (a : Z) : Prop :=
    (A_READ_STAGE <= a < A_READ_STAGE + A_READ_STAGE_LEN) \/ (RERRNO_A <= a < RERRNO_A + 4)
    \/ (RSTDERR <= a < RSTDERR + 232) \/ (AddrAU.d_dsl_alloc_armed <= a < AddrAU.d_dsl_alloc_armed + 1)
    \/ (PAEF_BLOCK <= a < PAEF_BLOCK + 12).

  (** what exit_kitA may read, as far as main is concerned: the client image ranges outside main's own writes, and
      the client ranges' shadow *)
  Definition mn_ekeep (a : Z) : Prop :=
    (in_ranges CI a /\ ~ mn_iw a) \/ (exists a', in_ranges CI a' /\ a = shadow_of a').

  Lemma mn_ekeep_keep : forall usp a, mn_ekeep a -> mn_keep AI usp a.
  Proof.
    intros usp a [(H1 & H2)|(a' & H1 & ->)].
    - right. left. split; [exact H1|]. unfold mn_iw in H2. split; intros X; apply H2; [left| right; left]; exact X.
    - right. right. exists a'. split; [right; exact H1| reflexivity].
  Qed.

  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Variable exit_kitA : mem -> Prop.
  Variables (L : alayout) (usp lo : Z) (m1 : mem) (RNG0 : footprint) (st1 : astate) (LB1 : list ablock) (so0 : stdout_st).
  Hypothesis HUSP : HIGHMEM_LO <= lo /\ ATOP + 4096 <= lo /\ lo <= usp - 48 - MN_STACK_A /\ usp mod 16 = 0
                    /\ usp + 192 <= 2 ^ 47.
  Hypothesis HRSTK : rng RNG0 lo (usp + -48 - lo).
  Hypothesis HRSTKS : rng RNG0 (shadow_of lo) (shadow_of (usp - 128) - shadow_of lo).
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
  (** EK: exit_kitA crosses any change that keeps mn_ekeep, given stderr's FILE at the new memory (J1 discharges it
      at the instance with ExitA.exit_kitA_frame) *)
  Hypothesis EK : forall m m', exit_kitA m -> stderr_file m' -> DrvAgree.magree psegs mn_ekeep m m' -> exit_kitA m'.
  Hypothesis AFPR : afprintf_diag_stmtA.
  (**         B7: the stack-protector cells at m1, for the diagnostics' afdiag_pre (A_mnBrD.mrc_ssp moves them) *)
  Variable canary : word.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= ssp_guard /\ ssp_guard + 8 <= snd iv.
  Hypothesis H1_ssp : rw_cells psegs m1 got_ssp [C8 (wz ssp_guard)] /\ rw_cells psegs m1 ssp_guard [C8 canary].
  (**         B7 gap 3: main's literals' shadow at m1, for afdiag_pre; the R segment is a client image range, so
      its shadow rides KP *)
  Hypothesis ACI_R : forall a, AddrAU.seg0_lo <= a < AddrAU.seg0_hi + 0x1000 -> exists iv, In iv CI /\ fst iv <= a < snd iv.
  Hypothesis H1_cli : cli_strs_okA m1.
  Local Notation MRC := (mrc AI L usp lo m1 RNG0).

  (** cli_strs_okA at a read-phase memory *)
  Lemma mrc_cli : forall RNG st LB m, MRC RNG st LB m -> cli_strs_okA m.
  Proof.
    intros RNG st LB m (_ & _ & _ & _ & _ & KP & _).
    eapply cli_strs_okA_magree; [exact KP| | exact H1_cli]. intros a Ha.
    right. right. exists a. split; [right; exact (ACI_R a Ha)| reflexivity].
  Qed.
  Local Notation SP := (wz (usp + -128)).

  (** what exit(code) takes at exit's entry, at the end's memory, stack top sp and footprint *)
  Definition mn_exit_facts (s' : PStateA) (RNG' : footprint) (m' : mem) (sp : Z) : Prop :=
    exit_kitA m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m' /\ stdout_file m' (psa_so s')
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.relro_noneA m' /\ mem_inv psegs m'
    /\ stk psegs m' lo sp /\ lo <= sp - A_MN_EXIT_DEPTH /\ sp <= 2 ^ 47
    /\ rng RNG' lo (sp - lo) /\ rng RNG' AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)
    /\ rng RNG' (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo).

  Lemma magree_weakenM : forall (P Q : Z -> Prop) (m m' : mem),
    DrvAgree.magree psegs Q m m' -> (forall a, P a -> Q a) -> DrvAgree.magree psegs P m m'.
  Proof. intros P Q m m' H HPQ a Ha Pa. apply H; [exact Ha| apply HPQ; exact Pa]. Qed.

  (** a stdio fact of m1 at a read-phase memory *)
  Lemma mrc_stdio : forall RNG st LB m, MRC RNG st LB m -> stderr_wfile0A m /\ stdout_file m so0.
  Proof.
    intros RNG st LB m (_ & _ & _ & _ & _ & KP & _).
    assert (KC : forall a, (exists iv, In iv CI /\ fst iv <= a < snd iv) -> ~ (A_READ_STAGE <= a < A_READ_STAGE + A_READ_STAGE_LEN) ->
                 ~ (RERRNO_A <= a < RERRNO_A + 4) -> mn_keep AI usp a).
    { intros a H1 H2 H3. right. left. split; [exact H1|]. split; assumption. }
    split.
    - eapply stderr_wfile0A_magree; [exact KP| | exact H1_stderr]. intros a Ha. destruct ACI_EFILE as (iv & IN & I1 & I2).
      apply KC; [exists iv; split; [exact IN| lia]| unfold A_READ_STAGE, A_READ_STAGE_LEN| unfold RERRNO_A];
        lia.
    - eapply stdout_file_magree; [exact KP| | exact H1_stdout]. intros a Ha.
      destruct ACI_FILE as (iv & IN & I1 & I2). destruct ACI_BUF as (iv' & IN' & I1' & I2').
      destruct Ha as [Ha|Ha].
      + apply KC; [exists iv; split; [exact IN| lia]| unfold A_READ_STAGE, A_READ_STAGE_LEN| unfold RERRNO_A];
          lia.
      + apply KC; [exists iv'; split; [exact IN'| lia]| unfold A_READ_STAGE, A_READ_STAGE_LEN| unfold RERRNO_A];
          lia.
  Qed.

  (** the state the three fprintf diagnostics leave, back at main + 0x264 (then exit(2)) *)
  Definition mn_etail_state (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    exists (gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR (wz A_MN_ETAIL) SP gp (wz RATP_A) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F' (wz A_MN_ETAIL) fc' None m' (seg_rom psegs)
      /\ mn_exit_facts s' RNG' m' (usp - 128).

  (** fprintf(stderr, ..) from main's read phase (ra = main + 0x264): the io's diagnostic, then mn_etail_state *)
  Lemma mn_diag_br : forall (d : Driver.diag_msg) RNG (s : PStateA) LB (m : mem) (gp : word)
      (t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    MRC RNG (psa_m s) LB m -> psa_so s = so0 -> afprintf_args RNG d m a1 a2 lo (usp - 128) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->   (*         B7 gap 6 *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (Driver.io_diag (Driver.io_S psa_so set_so_psa) d) s
      (fun _ s' RNG' ms' => mn_etail_state s' RNG' ms')
      (MS (mkR (wz A_MN_ETAIL) SP gp (wz RATP_A) t0 t1 t2 s0 s1 (wz RSTDERR) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz AddrAU.f___interceptor_trampoline_fprintf) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros MR SO ARGS HFR.
    pose proof (mrc_stdio RNG (psa_m s) LB m MR) as [SE SOF].
    pose proof MR as (HP & MI & ST & SZ & SW & KP & ERR & STG & FP).
    destruct HUSP as (U0 & U1 & U2 & U3 & U4).
    unfold MN_STACK_A, A_MN_FRAME, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A in U2. unfold HIGHMEM_LO in U0.
    pose proof (@ATOP_lo rc) as AL.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    - apply (AFPR d RNG s (wz A_MN_ETAIL) SP gp (wz RATP_A) t0 t1 t2 s0 s1 (wz RSTDERR) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo); [| reflexivity| | exact HFR].
      + unfold afdiag_pre. rewrite (unsigned_lit (usp + -128)) by lia.
        split; [exact SE|]. split; [exact ERR|].
        split.
        { exists canary. pose proof H1_ssp as [G1 G2].
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrD.mrc_ssp AI L usp lo m1 RNG0 st1 LB1);
            try eassumption; exact MR. }
        split; [exact (mrc_cli _ _ _ _ MR)|].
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
      + rewrite (unsigned_lit (usp + -128)) by lia. replace (usp + -128) with (usp - 128) by lia. exact ARGS.
    - intros u s' RNG' ms' (-> & FP' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6'
                           & F' & fc' & m' & EMS & MU & WM & MI' & ST' & SE' & ER' & SZ'). subst ms'.
      rewrite (unsigned_lit (usp + -128)) in MU, ST', SZ' by lia.
      replace (ret_pc (wz A_MN_ETAIL)) with (wz A_MN_ETAIL)
        by (symmetry; apply ret_pc_even; unfold A_MN_ETAIL; [lia| reflexivity]).
      assert (HP' : AHEAPa L RNG' (psa_m s) LB m').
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
      assert (OUTE : forall a, mn_ekeep a -> outside [(lo, usp - 128); (RSTDERR, RSTDERR + 232); (RERRNO_A, RERRNO_A + 4)] a).
      { intros a [(H1 & H2)|(a' & H1 & ->)].
        - destruct H1 as (iv & IN & I1 & I2).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as I3.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in I3. unfold mn_iw in H2.
          cbn [outside]. repeat split; intros X; [lia| apply H2; right; right; left; exact X| apply H2; right; left; exact X].
        - destruct H1 as (iv & IN & I1 & I2).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as I3.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as I0.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in I3.
          rewrite shadow_of_div8 by lia. unfold SHB, RERRNO_A. cbn [outside]. repeat split; Z.div_mod_to_equations; lia. }
      assert (AG : DrvAgree.magree psegs mn_ekeep m m').
      { eapply magree_weakenM; [exact (DrvAgree.magree_of_munch psegs _ _ _ MU WM)|]. exact OUTE. }
      exists gp, t0', t1', t2', s0, s1, a0', a1', a2', a3', a4', a5', a6', a7', s2, s3, s4, s5, s6, s7, s8, s9, s10, s11,
        t3', t4', t5', t6', F', fc', m'.
      split; [reflexivity|].
      split.
      { apply (EK m1 m' H1_exit (stderr_wfile0A_file _ SE')). eapply DrvAgree.magree_trans; [| exact AG].
        eapply magree_weakenM; [exact KP|]. intros a Ha. exact (mn_ekeep_keep usp a Ha). }
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ HP')|].
      split.
      { rewrite SO. eapply stdout_file_magree; [exact (DrvAgree.magree_of_munch psegs _ _ _ MU WM)| | exact SOF].
        intros a Ha. cbn [outside]. unfold RERRNO_A. repeat split; intros X; lia. }
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP')|].
      split; [exact MI'|].
      split; [exact ST'|].
      split; [unfold A_MN_EXIT_DEPTH; lia|].
      split; [lia|].
      assert (FP2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG0 RNG') by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_le_r _ _ _ _ FP FP').
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP2| exact HRSTK| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap]| lia| lia]|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP2| exact HRIMG| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap]|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP2| exact HRIMGS| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap].
  Qed.

  (** exit's entry with mn_exit_facts is amain_postA *)
  Lemma mn_post_of_facts : forall (code : Z) s' RNG' (sp : Z)
      (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F' : bvmap 5 word) (fc' : bv 32) (m' : mem),
    0 <= code < 256 -> 0 <= sp < 2 ^ 64 -> mn_exit_facts s' RNG' m' sp ->
    amain_postA exit_kitA lo code s' RNG'
      (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz code) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F' (wz AddrAU.f_exit) fc' None m' (seg_rom psegs)).
  Proof.
    intros until m'. intros HC HSP (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
    unfold amain_postA. exists ra, (wz sp), gp, t0, t1, t2, s0, s1, a1, a2, a3, a4, a5, a6, a7,
      s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, F', fc', m'.
    rewrite (unsigned_lit sp) by lia.
    split; [reflexivity|]. split; [exact HC|]. repeat (split; [assumption|]). assumption.
  Qed.

  (** exit(2) after a diagnostic *)
  Lemma mn_etail_exit : forall s' RNG' ms', mn_etail_state s' RNG' ms' ->
    evtF psegs RNG' (amain_postA exit_kitA lo 2 s' RNG') ms'.
  Proof.
    intros s' RNG' ms' (gp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5 & s6 & s7
                        & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F' & fc' & m' & -> & EF).
    destruct HUSP as (U0 & U1 & U2 & U3 & U4).
    unfold MN_STACK_A, A_MN_FRAME, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A in U2. unfold HIGHMEM_LO in U0.
    eapply A_mn_etail; [try (unfold HIGHMEM_LO; lia)..|].
    all: try (apply evtF_done; replace (usp + -128) with (usp - 128) by lia;
              apply mn_post_of_facts; [lia| lia| exact EF]).
  Qed.
End MnBrE.

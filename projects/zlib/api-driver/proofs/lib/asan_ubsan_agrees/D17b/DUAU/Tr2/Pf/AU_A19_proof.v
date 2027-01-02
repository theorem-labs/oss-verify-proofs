(*                      (row AU_A19,               owner2, successor of            ;         R3,    ,    ,     ,    ,    ,
       ,     ): the PROOF of the AU row AU_A19 = ARM 19 (inf_prime) on the r2 ASAN+UBSAN pin (api r2         ,            
   asan-ubsan 82286177, lps         ), module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A19_proof.
   Theorem prime_A : ArmStmtA.arm_stmtA .. 19 at the free librep / hp (         's AU_A25 end_A shape,            's AU_A15
   reset_AU15 call pattern), prime_A_xB : arm_stmtAxB .. 19 (ArmBudA.arm_stmtAxB_of0,    ), then AU_A19_proof :
   Seg.AU_A19.AU_A19_stmt at the AU instance (RA-1 edition 2: librep := LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA
   ZtRepA.trepA ZtRepA.tfpA, hp := LibRepA.hpA; the librep laws from RL by LibRepAP.LIB_LAWS_A_ok, as AU_A25_proof).
   Model: ZArmsGen.op_inf_prime (Z19): want_inf ; dsl_choice 19 ; dsl_u16 ; no stream -> DSL_SKIP ; else inflatePrime_m,
   hstore, the note "inf_prime bits=%d val=%d rc=%d\n", rc_okZ rc; then the accounting.
   Machine: Pf/AU_A19_walkF (           's walk in the footprint form). Callees: want_inf by the AU site
   Sites.want_inf_siteA_r2 (its plain statement: the arm passes hn = NULL, target_run+0x20f0 `li a1,0`); the three dsl_u8
   reads by the PLACED Sites.dsl_u8_specA_r2_proof, each re-closing MemInvAc by Pf.AU_A15_exit.u8_closeA (placed);
   inflatePrime by the AU site Sites.inflatePrime_siteA_r2 (         's      carry of          's DU site;                 OK
         ; its model step is the op's hstore); the note by Sites.note_siteA_r2 (the line by DU/Sp/U_zlines.zline_inf_prime,
   the format Printf_zfmts.ZF_inf_prime_bits at AddrAU.d___str__61 by PenvA's row); the accounting tail +0x35f0 by the
   PLACED Sites.acct_tailK_r2_proof.tail_generic, the join by the PLACED                         (and entry_sitesA /
   pslotsA_presF / v_below_spA).
   Section hypotheses of Arm19A (free librep / hp): Z19, LR_FRAMEc, LR_VM (A_minvA's texts), LAWS (AsanLawsA_r2), WISITE,
   IPSITE, NSITE, and for the lift BK19 / BKK19 (ArmBudA's budget keeps at 19,    ). Section Arm19Inst: the same at the
   instance with RL in place of LR_FRAMEc / LR_VM.
       local helpers (each with its source): prstep_h19, dsl_u8_runA19 (ArmKitM1A.dsl_u8_runAg's equation), the note's line
   prime_lineA and its facts (AU_A15_lib's reset_line pattern), args_prime_staticA (AU_A15_proof.args_reset_staticA's),
   rc_okZ_snez19. Symbol + offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem SysStep MState Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen ZHooksD DslRunD DslZlibD DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA A_hsiteS A_hsiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA ArmReadA ShadowKitA AFpZoneA A_ksiteS ArmKit25A ASpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmTopKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2 dsl_u8_specA_r2_proof want_inf_siteA_r2 note_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require inflatePrime_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require acct_tailK_r2 acct_tailK_r2_proof AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure ASpPureL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A19_walkF AU_A15_lib AU_A15_exit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require U_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A19.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST of the vocabulary *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Module W19 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A19_walkF.
Module L15 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A15_lib.
Module E15 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A15_exit.
Module WI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.
Module IP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflatePrime_siteA_r2.
Module NS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.
Module TK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.
Module U8P := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.

Lemma AU19_ENTRY_arm : W19.AU19_ENTRY = A_ARM_ENTRY 19. Proof. vm_compute. reflexivity. Qed.

(** dsl_u8's run on the AU D-state (ArmKitM1A.dsl_u8_runAg's equation, at this monad) *)
Lemma dsl_u8_runA19 : forall (d : DS) (s : PStateA),
  (DslPrimD.dsl_u8 : MD PStateA aptrA zt zobj Z) d s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.mret (A_hsiteS.u8DA d) s.
Proof. intros. reflexivity. Qed.

(** a byte-read step keeps the handle table (ArmKit25A.prstep moves only pc and rng) *)
Lemma prstep_h19 : forall (d d' : DS), ArmKit25A.prstep d d' -> d_h d' = d_h d.
Proof. intros d d' (pc & rng & -> & _). destruct d; reflexivity. Qed.

(** the model's note line (ZArmsGen.op_inf_prime; dsl.c fa6ddf48 "inf_prime bits=%d val=%d rc=%d\n") *)
Definition prime_lineA (bits value r : Z) : list Z :=
  DslBytes.s "inf_prime bits="%string ++ sdecZ bits ++ DslBytes.s " val="%string ++ sdecZ value
    ++ DslBytes.s " rc="%string ++ sdecZ r ++ DslZlib.nl.

Lemma prime_line_len : forall bits value r, 1 <= zlength (prime_lineA bits value r) <= 239.
Proof.
  intros bits value r. unfold prime_lineA, zlength, DslZlib.nl. cbv delta [DslBytes.byte].
  pose proof (L15.sdecZ_lengthR bits) as L1. pose proof (L15.sdecZ_lengthR value) as L2.
  pose proof (L15.sdecZ_lengthR r) as L3. cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (sdecZ bits). generalize dependent (sdecZ value). generalize dependent (sdecZ r). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add String.length]. lia.
Qed.

Lemma prime_line_bytes : forall bits value r, Forall (fun ch => 0 <= ch < 256) (prime_lineA bits value r).
Proof.
  intros bits value r. unfold prime_lineA, DslZlib.nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

Lemma prime_line_renders : forall bits value r, -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 -> -2^31 <= r < 2^31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines.renders
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_prime_bits
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i bits;
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i value;
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i r]
    (prime_lineA bits value r).
Proof. intros bits value r B V R. unfold prime_lineA, DslZlib.nl. apply U_zlines.zline_inf_prime; lia. Qed.

(** the format is PenvA's row at AddrAU.d___str__61 (the walk's AU19_FMT) *)
Lemma fmt_static_inf_primeA : NS.fmt_staticA AddrAU.d___str__61 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_prime_bits = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fp_calls_inf_primeA : forall bits value r,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.fp_calls
    (List.length OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_prime_bits)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_prime_bits
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i bits;
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i value;
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i r] = [].
Proof. intros bits value r. vm_compute. reflexivity. Qed.

(** the note's three register arguments (bits, value, rc: three %d) as the site's args_staticA wants them *)
Lemma args_prime_staticA : forall bits value r (x5 x6 x7 : word),
  -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 -> -2^31 <= r < 2^31 ->
  NS.args_staticA ([wz bits; wz value; wz r; x5; x6; x7] ++ [])
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i bits;
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i value;
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i r].
Proof.
  intros bits value r x5 x6 x7 B V R.
  cbn [app NS.args_staticA NS.arg_staticA].
  rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  split; [split; [lia| clear - B; Z.div_mod_to_equations; lia]|].
  split; [split; [lia| clear - V; Z.div_mod_to_equations; lia]|].
  split; [split; [lia| clear - R; Z.div_mod_to_equations; lia]| exact I].
Qed.

(** the accounting rc of the op (rc_okZ) is the walk's snez *)
Lemma rc_okZ_snez19 : forall r, rc_okZ r = (if r =? 0 then 0 else 1).
Proof. intros r. unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR. destruct (Z.eqb_spec r 0); reflexivity. Qed.

Section Arm19A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  Hypothesis Z19 : zstepD 19%N = ZArmsGen.op_inf_prime (amallocD RESV) afreeD psa_so set_so_psa.
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis WISITE : WI.want_inf_siteA_r2_stmt RESV librep hp AI glob_shzA.
  Hypothesis IPSITE : IP.inflatePrime_siteA_r2_stmt librep hp AI glob_shzA.
  Hypothesis NSITE : NS.note_siteA_r2_stmt librep hp AI glob_shzA.

  Theorem prime_A : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA 19%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK S1SP SLT FP [c MC] PSL PSC DI ROOM RV NOK NLE NSK NB0 -> -> -> -> FRM.
    pose proof (actx_okA_site F AOK) as AS.
    destruct (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV0 & VIM & VAB
                       & SMF0 & SMF2 & ATR).
    pose proof (@ATOP_lo rc) as AL.
    assert (TOP47 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) <= 2^47)
      by (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & X & _); exact X).
    assert (SLT47 : ac_s1 F + 536 <= 2^47) by lia.
    unfold ARM_STACK_A in ALS.
    destruct ROOM as [RM PLP].
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    (* ---- the accounting after the op; the op = op_inf_prime; want_inf first ---- *)
    apply A_hsiteA.implMDA_bindD_cps.
    change (DslRunD.dtD_step (DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 19%N d) with (zstepD 19%N d).
    rewrite Z19. unfold ZArmsGen.op_inf_prime.
    apply A_hsiteA.implMDA_bindD_cps.
    (* ==== the machine: +0x20e8 mv a0,s10 ; li a1,0 ; jal want_inf ==== *)
    apply A_zallocA.implMDA_prefix.
    unfold arm_regsA. rewrite <- AU19_ENTRY_arm.
    eapply (W19.au19_head _ RNG m FR fc).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    (* ==== want_inf(V, NULL) ==== *)
    eapply ImplAKit.implMDA_mono.
    { eapply (WISITE F RNG d s m c LA LBL errv 0).
      - exact AS.
      - exact FP.
      - exact MO.
      - exact DI.
      - exact SMF0.
      - exact SMF3.
      - apply atraces_inA; [exact ATR| left; reflexivity].
      - exact PLP.
      - exact RM.
      - exact RV.
      - exact S1SP.
      - unfold StackA.stk_shz0 in *.
        eapply (ShadowKitA.shz0_sub _ _ (ac_sp F - 131072) 131072); [| | | | | exact SZ0];
          unfold WI.WI_STACK_A, KILL_STACK_A in *; lia.
      - unfold ShadowWrA.stk_shw in *.
        eapply (ShadowKitA.shw_sub _ _ (ac_sp F - 131072) 131072); [| | | | | exact SW];
          unfold WI.WI_STACK_A, KILL_STACK_A in *; lia.
      - left. reflexivity.
      - unfold W19.AU19_RET_WI. vm_compute. reflexivity.
      - exact FRM. }
    cbv beta. intros [w d1] st1 RNG1 ms1 [FPK1 PO1].
    unfold WI.wiA_postA in PO1. cbv beta iota in PO1.
    destruct PO1 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR1 & fc1 & m2 & c1 & pv
                     & -> & FRM1 & MC2 & PR12 & DI1 & MF1 & BW1 & HNC2 & WRES).
    cbn [fst snd]. cbv beta.
    assert (PVR : 0 <= pv < 2^64) by (destruct w as [[[[? ?] ?] ?]|]; [destruct WRES as (X & _); lia| lia]).
    assert (PR02 : presFA AI F (winVA F) m m2).
    { eapply (ASpPres.presFA_weaken AI F _ (winVA F) m m2 PR12). intros x [X|[X _]]; [exact X| exfalso; apply X; reflexivity]. }
    (* ==== b <- dsl_choice 19: the bits byte by dsl_u8 (+0x20f4 mv s2,a0 ; mv a0,s10 ; jal dsl_u8) ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG1 (DslPrimD.dsl_choice 19) (A_hsiteA.choiceDA 19)); [intros st0; apply A_hsiteA.dsl_choice_runA|].
    apply A_zallocA.implMDA_prefix.
    pose proof (AFpZoneA.fpA_fpk_minvc AI librep hp glob_shzA F RNG RNG1 RNG1 d1 st1 m2 c1 AS MC2 FPK1 FP) as FP1.
    pose proof FP1 as (FSTK1 & _).
    assert (PLP1 : 0 < Z.of_nat (length (d_prog d1))) by (rewrite (A_ksiteS.mfa_prog _ _ _ MF1); unfold zlength in PLP; exact PLP).
    pose proof (TK.entry_sitesA librep hp AI glob_shzA F RNG1 d1 st1 m2 c1 AOK FP1 MC2 PLP1) as ES2. cbv zeta in ES2.
    destruct ES2 as (V2 & PB2 & MI2 & PRE2 & FOK2 & ST2 & LS2 & AT2 & VL2 & PL2 & PL2' & SHB2 & SZV2 & SZP2 & RV2 & RP2 & VIM2
                     & FS2 & FI2 & FV2 & FVS2 & FP2 & FPS2).
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz W19.AU19_RET_WI)) with (wz W19.AU19_RET_WI)
      by (apply bv_eq; vm_compute; reflexivity).
    eapply (W19.au19_u8a _ RNG1 (wz pv) m2 FR1 fc1).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (U8P.dsl_u8_specA_r2_proof RNG1 (ac_sp F) (V_A F) c1 (to_bytes (d_prog d1)) (ac_lo F) m2 FR1 fc1);
        [ exact V2 | exact PB2 | exact MI2 | exact PRE2 | exact ST2 | lia | exact AT2 | right; lia | exact PL2
        | exact PL2' | exact SHB2 | exact SZV2 | exact SZP2 | exact RV2 | exact RP2 | exact VIM2 | exact FS2 | exact FI2 | exact FV2
        | exact FVS2 | exact FP2 | exact FPS2 ]. }
    intros ms2 PO2.
    destruct PO2 as (w1 & w11 & w12 & w13 & w14 & w15 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3 & ST3 & SHB3 & SZV3 & SZP3).
    pose proof (E15.u8_closeA librep hp AI glob_shzA LR_FRAMEc LR_VM LAWS F RNG1 d1 st1 m2 m3 c1 MC2 AOK V3 MI3 ST3 MU3 WM3)
      as (UB3 & MC3 & PR23).
    pose proof (U_u8.u8_val_range c1 (to_bytes (d_prog d1))) as BR3. rewrite <- UB3 in BR3.
    pose proof (ArmKit25A.u8D_prstep d1) as PS3.
    assert (PC1 : d_pc d1 <= d_fe d1) by (pose proof (A_ksiteS.mfa_pc _ _ _ MF1); pose proof (A_ksiteS.mfa_fe _ _ _ MF1); lia).
    pose proof (ArmKit25A.prstep_dinv _ _ PS3 PC1 DI1) as DI3.
    set (c3 := set_pc c1 (U_u8.u8_pc c1)) in *.
    unfold A_hsiteA.choiceDA. destruct (A_hsiteS.u8DA d1) as [b0 d3] eqn:EU3.
    cbn [fst snd] in UB3, MC3, BR3, DI3, PS3 |- *.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    (* ==== value <- dsl_u16: two dsl_u8 calls ==== *)
    unfold DslPrimD.dsl_u16.
    apply A_hsiteA.implMDA_bindD_cps.
    apply (A_hsiteA.implMDA_run_bind RNG1 DslPrimD.dsl_u8 A_hsiteS.u8DA); [intros st0; apply dsl_u8_runA19|].
    apply A_zallocA.implMDA_prefix.
    rewrite <- UB3.
    assert (MF13 : A_ksiteS.mfA 0 d1 d3) by (destruct (ArmKit25A.prstep_mf _ _ PS3 PC1); constructor; assumption).
    assert (PLP3 : 0 < Z.of_nat (length (d_prog d3))) by (rewrite (A_ksiteS.mfa_prog _ _ _ MF13); exact PLP1).
    (* ---- the value's low byte: +0x2100 mv s3,a0 ; mv a0,s10 ; jal dsl_u8 ---- *)
    pose proof (TK.entry_sitesA librep hp AI glob_shzA F RNG1 d3 st1 m3 c3 AOK FP1 MC3 PLP3) as ES3. cbv zeta in ES3.
    destruct ES3 as (V3' & PB3' & MI3' & PRE3 & FOK3 & ST3' & LS3 & AT3 & VL3 & PL3 & PL3' & SHB3' & SZV3' & SZP3' & RV3 & RP3 & VIM3
                     & FS3 & FI3 & FV3 & FVS3 & FP3 & FPS3).
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz W19.AU19_RET_U8A)) with (wz W19.AU19_RET_U8A)
      by (apply bv_eq; vm_compute; reflexivity).
    eapply (W19.au19_u8b _ RNG1 (wz b0) m3 FR1 fc1).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (U8P.dsl_u8_specA_r2_proof RNG1 (ac_sp F) (V_A F) c3 (to_bytes (d_prog d3)) (ac_lo F) m3 FR1 fc1);
        [ exact V3' | exact PB3' | exact MI3' | exact PRE3 | exact ST3' | lia | exact AT3 | right; lia | exact PL3
        | exact PL3' | exact SHB3' | exact SZV3' | exact SZP3' | exact RV3 | exact RP3 | exact VIM3 | exact FS3 | exact FI3 | exact FV3
        | exact FVS3 | exact FP3 | exact FPS3 ]. }
    intros ms4 PO4.
    destruct PO4 as (v1 & v11 & v12 & v13 & v14 & v15 & m4 & -> & MU4 & WM4 & MI4 & V4 & PB4 & ST4 & SHB4 & SZV4 & SZP4).
    pose proof (E15.u8_closeA librep hp AI glob_shzA LR_FRAMEc LR_VM LAWS F RNG1 d3 st1 m3 m4 c3 MC3 AOK V4 MI4 ST4 MU4 WM4)
      as (UB4 & MC4 & PR34).
    pose proof (U_u8.u8_val_range c3 (to_bytes (d_prog d3))) as BR4. rewrite <- UB4 in BR4.
    pose proof (ArmKit25A.u8D_prstep d3) as PS4.
    assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (A_ksiteS.mfa_pc _ _ _ MF13); pose proof (A_ksiteS.mfa_fe _ _ _ MF13); lia).
    pose proof (ArmKit25A.prstep_dinv _ _ PS4 PC3 DI3) as DI4.
    set (c4 := set_pc c3 (U_u8.u8_pc c3)) in *.
    destruct (A_hsiteS.u8DA d3) as [b1 d4] eqn:EU4.
    cbn [fst snd] in UB4, MC4, BR4, DI4, PS4 |- *.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    apply (A_hsiteA.implMDA_run_bind RNG1 DslPrimD.dsl_u8 A_hsiteS.u8DA); [intros st0; apply dsl_u8_runA19|].
    apply A_zallocA.implMDA_prefix.
    rewrite <- UB4.
    assert (MF34 : A_ksiteS.mfA 0 d3 d4) by (destruct (ArmKit25A.prstep_mf _ _ PS4 PC3); constructor; assumption).
    assert (PLP4 : 0 < Z.of_nat (length (d_prog d4))) by (rewrite (A_ksiteS.mfa_prog _ _ _ MF34); exact PLP3).
    (* ---- the value's high byte: +0x210c mv s4,a0 ; mv a0,s10 ; jal dsl_u8 ---- *)
    pose proof (TK.entry_sitesA librep hp AI glob_shzA F RNG1 d4 st1 m4 c4 AOK FP1 MC4 PLP4) as ES4. cbv zeta in ES4.
    destruct ES4 as (V4' & PB4' & MI4' & PRE4 & FOK4 & ST4' & LS4 & AT4 & VL4 & PL4 & PL4' & SHB4' & SZV4' & SZP4' & RV4 & RP4 & VIM4
                     & FS4 & FI4 & FV4 & FVS4 & FP4 & FPS4).
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz W19.AU19_RET_U8B)) with (wz W19.AU19_RET_U8B)
      by (apply bv_eq; vm_compute; reflexivity).
    eapply (W19.au19_u8c _ RNG1 (wz b1) m4 FR1 fc1).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (U8P.dsl_u8_specA_r2_proof RNG1 (ac_sp F) (V_A F) c4 (to_bytes (d_prog d4)) (ac_lo F) m4 FR1 fc1);
        [ exact V4' | exact PB4' | exact MI4' | exact PRE4 | exact ST4' | lia | exact AT4 | right; lia | exact PL4
        | exact PL4' | exact SHB4' | exact SZV4' | exact SZP4' | exact RV4 | exact RP4 | exact VIM4 | exact FS4 | exact FI4 | exact FV4
        | exact FVS4 | exact FP4 | exact FPS4 ]. }
    intros ms5 PO5.
    destruct PO5 as (u1 & u11 & u12 & u13 & u14 & u15 & m5 & -> & MU5 & WM5 & MI5 & V5 & PB5 & ST5 & SHB5 & SZV5 & SZP5).
    pose proof (E15.u8_closeA librep hp AI glob_shzA LR_FRAMEc LR_VM LAWS F RNG1 d4 st1 m4 m5 c4 MC4 AOK V5 MI5 ST5 MU5 WM5)
      as (UB5 & MC5 & PR45).
    pose proof (U_u8.u8_val_range c4 (to_bytes (d_prog d4))) as BR5. rewrite <- UB5 in BR5.
    pose proof (ArmKit25A.u8D_prstep d4) as PS5.
    assert (PC4 : d_pc d4 <= d_fe d4) by (pose proof (A_ksiteS.mfa_pc _ _ _ MF34); pose proof (A_ksiteS.mfa_fe _ _ _ MF34); lia).
    pose proof (ArmKit25A.prstep_dinv _ _ PS5 PC4 DI4) as DI5.
    set (c5 := set_pc c4 (U_u8.u8_pc c4)) in *.
    destruct (A_hsiteS.u8DA d4) as [b2 d5] eqn:EU5.
    cbn [fst snd] in UB5, MC5, BR5, DI5, PS5 |- *.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    apply A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
    rewrite <- UB5.
    assert (MF45 : A_ksiteS.mfA 0 d4 d5) by (destruct (ArmKit25A.prstep_mf _ _ PS5 PC4); constructor; assumption).
    assert (MF05 : A_ksiteS.mfA (1 + 0 + 0 + 0) d d5)
      by (eapply L15.mfA_trans15; [lia| lia| eapply L15.mfA_trans15; [lia| lia| eapply L15.mfA_trans15; [lia| lia| exact MF1| exact MF13]| exact MF34]| exact MF45]).
    assert (PR05 : presFA AI F (winVA F) m m5).
    { eapply (ASpPres.presFA_trans AI); [exact PR02|]. eapply (ASpPres.presFA_trans AI); [exact PR23|].
      eapply (ASpPres.presFA_trans AI); [exact PR34| exact PR45]. }
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz W19.AU19_RET_U8C)) with (wz W19.AU19_RET_U8C)
      by (apply bv_eq; vm_compute; reflexivity).
    rewrite (L15.choice_zR b0 19 ltac:(lia) ltac:(lia)).
    pose proof (actx_okA_site F AOK) as AS5.
    assert (FPK05 : AFpZone.fpk (ac_L F) RNG RNG1) by exact FPK1.
    pose proof (ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG1 d5 st1 m5 c5 AS MC5
                  ltac:(rewrite (A_ksiteS.mfa_prog _ _ _ MF45); exact PLP4)) as (WFC5 & _).
    destruct w as [[[[slot hnv] z] ist]|].
    2: { (* ===== want_inf gave NULL: ret DSL_SKIP; +0x2118 bnez s2 falls to `j +0x35ec ; li s4,2` and the tail ===== *)
      cbv beta iota in WRES. subst pv.
      eapply (W19.au19_prime _ RNG1 0 b0 b1 b2 m5 FR1 fc1); [lia| exact BR3| exact BR4| exact BR5| | intros X; exfalso; apply X; reflexivity].
      intros _.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. apply A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
      change DSL_SKIP with 2.
      replace (wz W19.AU19_TAIL) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_GENERIC)
        by (apply bv_eq; vm_compute; reflexivity).
      pose proof (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG1 d5 st1 m5 c5) MC5) as (LA5 & LBL5 & errv5 & MO5).
      pose proof MO5 as (V5' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI5' & _).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_generic _ F RNG1 c5 FR1 fc1 WFC5 m5 (Z.of_N 19) 2);
        [ lia | lia | | exact V5' | exact MI5' | ].
      + split; [exact AOK|]. split; [exact S1SP|]. split; [exact SLT|]. split; [exact FP1|].
        eapply (TK.pslotsA_presF AI F m m5); [lia| lia| exact SLT47| exact (proj1 (TK.v_below_spA F AOK))| exact PR05| exact PSL].
      + eapply (TK.exit_genA librep hp AI glob_shzA LR_FRAMEc LR_VM LAWS 19%N F RNG RNG1 d d5 st1 m m5 c5 2);
          [ exact AOK | exact S1SP | exact SLT47 | exact FRM1 | lia | exact NOK | exact NLE | exact NSK | exact FPK05 | exact MC5
          | exact PSL | exact PSC | exact PR05 | exact DI5 | exact (L15.mfA_arm_frame15 (1 + 0 + 0 + 0) d d5 ltac:(lia) MF05) ]. }
    (* ===== the stream at pv: inflatePrime, the slot re-filed, the note, ret (rc_okZ rc) ===== *)
    destruct WRES as (PVP & SLTN & HNR & NTH1 & PWS1).
    assert (NTH5 : nthN slot (d_h d5) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
      by (rewrite (prstep_h19 _ _ PS5), (prstep_h19 _ _ PS4), (prstep_h19 _ _ PS3); exact NTH1).
    assert (PWS5 : nthN slot (pws c5) 0 = pv) by exact PWS1.
    replace (-1 + b0 mod Z.of_N 19) with (b0 mod 19 - 1) by (cbn [Z.of_N]; lia).
    pose proof (Z.mod_pos_bound b0 19 ltac:(lia)) as BM.
    destruct (InflateApi2.inflatePrime_m ist (b0 mod 19 - 1) (b1 + 256 * b2)) as [ist2 rcp] eqn:EIP.
    pose proof (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG1 d5 st1 m5 c5) MC5) as (LA5 & LBL5 & errv5 & MO5).
    pose proof MO5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI5' & _ & _ & _ & SZ05 & _).
    (* ---- +0x2118 bnez s2 -> +0x2120: bits, value, inflatePrime's arguments (au19_prime) ---- *)
    eapply (W19.au19_prime _ RNG1 pv b0 b1 b2 m5 FR1 fc1); [exact PVR| exact BR3| exact BR4| exact BR5| intros X; exfalso; lia|].
    intros _.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { rewrite <- PWS5.
      replace (wz W19.AU_INFLATEPRIME) with (wz IP.A_INFLATEPRIME_r2) by (apply bv_eq; vm_compute; reflexivity).
      eapply (IPSITE F RNG1 d5 st1 m5 c5 slot z ist hnv (b0 mod 19 - 1) (b1 + 256 * b2));
        [ exact AS | exact FP1 | exact MC5 | exact DI5 | exact SLTN | exact NTH5 | lia | lia
        | unfold StackA.stk_shz0 in *;
          eapply (ShadowKitA.shz0_sub _ _ (ac_sp F - 131072) 131072); [| | | | | exact SZ05];
          unfold IP.IPRIME_STACK_A, KILL_STACK_A in *; lia
        | unfold W19.AU19_RET_PRIME; vm_compute; reflexivity | exact FRM1 ]. }
    intros ms6 PO6. unfold IP.iprime_postA_r2 in PO6. rewrite EIP in PO6. cbv beta iota zeta in PO6.
    destruct PO6 as (p0 & p1 & p2 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & p3 & p4 & p5 & p6 & FR6 & fc6 & m6
                     & -> & FRM6 & RCR & MC6 & DI6 & PR56).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    (* ==== the model's hstore (a pure step) is the site's re-filed state ==== *)
    set (e2 := {| h_kind := K_INF; h_p := Some (ZO_inf z ist2); h_n := hnv |}) in *.
    apply (A_hsiteA.implMDA_run_bind RNG1 _ (fun dd => (tt, sd_h dd (set_nthN slot (d_h dd) e2)))); [intros st0; reflexivity|].
    cbn [fst snd].
    set (dH := sd_h d5 (set_nthN slot (d_h d5) e2)) in *.
    assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (A_ksiteS.mfa_pc _ _ _ MF45); pose proof (A_ksiteS.mfa_fe _ _ _ MF45); lia).
    assert (MF5H : A_ksiteS.mfA 0 d5 dH) by (apply L15.mfA_sd_h15; exact PC5).
    assert (MF0H : A_ksiteS.mfA (1 + 0 + 0 + 0 + 0) d dH) by (eapply L15.mfA_trans15; [lia| lia| exact MF05| exact MF5H]).
    (* ==== the note: +0x215c mv s2,a0 ; fmt ; a0 = V ; a2 = bits ; a3 = value ; a4 = rc ; jal dsl_note (au19_note) ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz W19.AU19_RET_PRIME)) with (wz W19.AU19_RET_PRIME)
      by (apply bv_eq; vm_compute; reflexivity).
    apply A_zallocA.implMDA_prefix.
    eapply (W19.au19_note _ RNG1 (wz rcp) m6 FR6 fc6).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    change (DslBytes.s "inf_prime bits=" ++ sdecZ (b0 mod 19 - 1) ++ DslBytes.s " val=" ++ sdecZ (b1 + 256 * b2)
              ++ DslBytes.s " rc=" ++ sdecZ rcp ++ nl)
      with (prime_lineA (b0 mod 19 - 1) (b1 + 256 * b2) rcp).
    replace (wz W19.AU_DSL_NOTE) with (wz NS.A_DSL_NOTE) by (apply bv_eq; vm_compute; reflexivity).
    eapply ImplAKit.implMDA_mono.
    { eapply (NSITE F RNG1 dH st1 m6 c5 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_prime_bits
                (prime_lineA (b0 mod 19 - 1) (b1 + 256 * b2) rcp)
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i (b0 mod 19 - 1);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i (b1 + 256 * b2);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i rcp]
                W19.AU19_FMT (ac_sp F) []).
      - exact AS.
      - exact FP1.
      - exact MC6.
      - exact SMF0.
      - exact SMF3.
      - unfold NS.NOTE_STACK_A, ARM_STACK_A. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength. cbn [List.length Z.of_nat]. lia.
      - clear - A32. Z.div_mod_to_equations. lia.
      - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil. lia.
      - exact fmt_static_inf_primeA.
      - apply args_prime_staticA; lia.
      - apply prime_line_renders; lia.
      - apply fp_calls_inf_primeA.
      - apply prime_line_len.
      - apply prime_line_bytes.
      - pose proof (A_ksiteS.mfa_out_bytes _ _ _ MF0H). destruct RM as (_ & _ & RMo).
        unfold ARM_OUT_MAX, ARM_NOTES_MAX in RMo. nia.
      - exact FRM6. }
    cbv beta. intros [[] d6] st7 RNG7 ms7 [FPK7 PO7].
    unfold NS.note_postA in PO7.
    destruct PO7 as (r0 & r1 & r2 & e0 & e1 & e2' & e3 & e4 & e5 & e6 & e7 & r3 & r4 & r5 & r6 & FR7 & fc7 & m7
                     & -> & FRM7 & Ed7 & MC7 & PR67 & MU7 & WM7 & KP7).
    cbn [snd] in Ed7, MC7. subst d6.
    apply A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
    set (ln := prime_lineA (b0 mod 19 - 1) (b1 + 256 * b2) rcp) in *.
    set (d7 := NS.vnote_dA true ln dH) in *.
    match type of MC7 with MemInvAc _ _ _ _ _ _ _ _ _ ?cc => set (c7 := cc) in * end.
    pose proof (prime_line_len (b0 mod 19 - 1) (b1 + 256 * b2) rcp) as LL. fold ln in LL.
    assert (PCH : d_pc dH <= d_fe dH) by (pose proof (A_ksiteS.mfa_pc _ _ _ MF0H); pose proof (A_ksiteS.mfa_fe _ _ _ MF0H); lia).
    assert (MFH7 : A_ksiteS.mfA 1 dH d7) by (apply L15.vnote_dA_mf; [lia| exact PCH]).
    assert (MF07 : A_ksiteS.mfA (1 + 0 + 0 + 0 + 0 + 1) d d7) by (eapply L15.mfA_trans15; [lia| lia| exact MF0H| exact MFH7]).
    assert (DI7 : dinv d7).
    { apply L15.vnote_dA_dinv; [lia| | exact DI6].
      pose proof (A_ksiteS.mfa_out_bytes _ _ _ MF0H). destruct RM as (_ & _ & RMo). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RMo. nia. }
    assert (PLP7 : 0 < Z.of_nat (length (d_prog d7))) by (rewrite (A_ksiteS.mfa_prog _ _ _ MF07); unfold zlength in PLP; exact PLP).
    assert (FPK17 : AFpZone.fpk (ac_L F) RNG RNG7) by (eapply AFpZone.fpk_trans; [exact FPK1| exact FPK7]).
    pose proof (AFpZoneA.fpA_fpk_minvc AI librep hp glob_shzA F RNG RNG7 RNG7 d7 st7 m7 c7 AS MC7 FPK17 FP) as FP7.
    assert (PR07 : presFA AI F (winVA F) m m7).
    { eapply (ASpPres.presFA_trans AI); [exact PR05|]. eapply (ASpPres.presFA_trans AI); [exact PR56| exact PR67]. }
    pose proof (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG7 d7 st7 m7 c7) MC7) as (LA7 & LBL7 & errv7 & MO7).
    pose proof MO7 as (V7 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI7 & _).
    pose proof (ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG7 d7 st7 m7 c7 AS MC7 PLP7) as (WFC7 & _).
    (* ==== +0x217c snez s4,s2 ; j +0x35f0 (au19_tail), the tail, the join ==== *)
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz W19.AU19_RET_NOTE)) with (wz W19.AU19_RET_NOTE)
      by (apply bv_eq; vm_compute; reflexivity).
    eapply (W19.au19_tail _ RNG7 rcp m7 FR7 fc7); [exact RCR|].
    replace (wz W19.AU19_TAIL) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_GENERIC)
      by (apply bv_eq; vm_compute; reflexivity).
    rewrite rc_okZ_snez19.
    assert (RZ : 0 <= (if rcp =? 0 then 0 else 1) <= 2) by (destruct (rcp =? 0); lia).
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_generic _ F RNG7 c7 FR7 fc7 WFC7 m7
              (Z.of_N 19) (if rcp =? 0 then 0 else 1));
      [ lia | exact RZ | | exact V7 | exact MI7 | ].
    + split; [exact AOK|]. split; [exact S1SP|]. split; [exact SLT|]. split; [exact FP7|].
      eapply (TK.pslotsA_presF AI F m m7); [lia| lia| exact SLT47| exact (proj1 (TK.v_below_spA F AOK))| exact PR07| exact PSL].
    + eapply (TK.exit_genA librep hp AI glob_shzA LR_FRAMEc LR_VM LAWS 19%N F RNG RNG7 d d7 st7 m m7 c7 (if rcp =? 0 then 0 else 1));
        [ exact AOK | exact S1SP | exact SLT47 | exact FRM7 | exact RZ | exact NOK | exact NLE | exact NSK | exact FPK17 | exact MC7
        | exact PSL | exact PSC | exact PR07 | exact DI7 | exact (L15.mfA_arm_frame15 (1 + 0 + 0 + 0 + 0 + 1) d d7 ltac:(lia) MF07) ].
  Qed.
  (**      the budget fields kept at 19 lift arm_stmtA 19 to the composition's form (ArmBudA.arm_stmtAxB_of0) *)
  Variable exit_kitA : mem -> Prop.
  Hypothesis BK19 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 19%N.
  Hypothesis BKK19 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 19%N.
  Theorem prime_A_xB : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 19%N.
  Proof.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxB_of0 RESV zstepD zkill_def zkill_inf zser_def zser_inf
             librep hp AI glob_shzA exit_kitA 19%N BK19 BKK19 prime_A).
  Qed.
End Arm19A.

(* ====================================================================== *)
(** ** AU_A19 at the AU instance (RA-1 edition 2): the librep / hp laws from the representation laws RL by
    LibRepAP.LIB_LAWS_A_ok (          's RA-2 form, as AU_A25_proof) *)
(* ====================================================================== *)
Section Arm19Inst.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
  #[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.

  Hypothesis Z19 : zstepD 19%N = ZArmsGen.op_inf_prime (amallocD RESV) afreeD psa_so set_so_psa.
  Hypothesis RL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.rep_lawsA
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis WISITE : WI.want_inf_siteA_r2_stmt RESV LIB HPA AI glob_shzA.
  Hypothesis IPSITE : IP.inflatePrime_siteA_r2_stmt LIB HPA AI glob_shzA.
  Hypothesis NSITE : NS.note_siteA_r2_stmt LIB HPA AI glob_shzA.
  Hypothesis BK19 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 19%N.
  Hypothesis BKK19 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 19%N.

  Theorem AU_A19_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A19.AU_A19_stmt
                           RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Proof.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LIB_LAWS_A_ok _ _ _ _ RL) as LL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A19.AU_A19_stmt.
    eapply prime_A_xB;
      first [ exact Z19 | exact LAWS | exact WISITE | exact IPSITE | exact NSITE | exact BK19 | exact BKK19
            | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_frameA _ _ LL)
            | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_vmA _ _ LL) ].
  Qed.
End Arm19Inst.

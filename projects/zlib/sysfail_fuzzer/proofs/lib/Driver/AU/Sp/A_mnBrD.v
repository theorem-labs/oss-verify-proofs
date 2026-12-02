(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Namei.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells ITree Nodes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require RDriverBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require F_syscalls.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitE0. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_mnKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RDriver_ifaceSAU SAUSpInv SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import SysfailMainStmtAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnCtxA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnWRA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnBrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnBrB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation fp_le := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le.
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
Local Notation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
Local Notation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
Local Notation astate := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
Local Notation rd_keep := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS).
Local Notation got_ssp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp.
Local Notation ssp_guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard.

Section MnBrD.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variables (L : alayout) (usp lo : Z) (m1 : mem) (RNG0 : footprint) (st1 : astate) (LB1 : list ablock).
  Hypothesis HUSP : HIGHMEM_LO <= lo /\ ATOP + 4096 <= lo /\ lo <= usp - 48 - MN_STACK_A /\ usp mod 16 = 0
                    /\ usp + 192 <= 2 ^ 47.
  Hypothesis HRSTK : rng RNG0 lo (usp + -48 - lo).
  Hypothesis HRIMG : rng RNG0 AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo).
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= ssp_guard /\ ssp_guard + 8 <= snd iv.
  Hypothesis H1_heap : AHEAPa L RNG0 st1 LB1 m1.
  Local Notation MRC := (mrc AI L usp lo m1 RNG0).
  Local Notation SP := (wz (usp + -128)).

   
  Lemma mrc_ssp : forall RNG st LB m canary, MRC RNG st LB m ->
    rw_cells psegsAUS m1 got_ssp [C8 (wz ssp_guard)] -> rw_cells psegsAUS m1 ssp_guard [C8 canary] ->
    rw_cells psegsAUS m got_ssp [C8 (wz ssp_guard)] /\ rw_cells psegsAUS m ssp_guard [C8 canary].
  Proof.
    intros RNG st LB m canary (HP & _ & _ & _ & _ & KP & _) G1 G2.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP) as R.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ H1_heap) as R1.
    split.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitE0.cells_keepA; [exact G1|].
      intros x Hx. cbn in Hx. unfold got_ssp, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp in Hx.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep_none;
        [apply R1| apply R]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI; lia.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitE0.cells_keepA; [exact G2|].
      destruct ACI_SSP as (iv & IN & I1 & I2).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as I0.
      intros x Hx. cbn in Hx. destruct (KP x) as [E W].
      + unfold ssp_guard, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard in *. lia.
      + right. left. split; [exists iv; split; [exact IN| unfold ssp_guard in *; lia]|].
        unfold A_READ_STAGE, A_READ_STAGE_LEN, RERRNO_A, ssp_guard, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard in *.
        split; lia.
      + split; [unfold Mem.mrd; rewrite E; reflexivity| exact W].
  Qed.

  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_STAGE : exists iv, In iv CI /\ fst iv <= A_STG_WLO /\ A_STG_WHI <= snd iv.

   
  Lemma mrc_munch_keep : forall RNG st LB (m m' : mem) W,
    MRC RNG st LB m -> munch W m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (usp + -128) ->
    Forall (fun iv => (lo <= fst iv /\ snd iv <= usp + -128) \/ (RERRNO_A <= fst iv /\ snd iv <= RERRNO_A + 4)) W ->
    (exists errv, rw_cells psegsAUS m' RERRNO_A [C4 errv] /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.RDriverBaseSA.errno0_ok errv) ->
    MRC RNG st LB m'.
  Proof.
    intros RNG st LB m m' W (HP & MI & ST & SZ & SW & KP & ERR & (sj & SJL & SJ) & FP) MU WM MI' ST' FW ER'.
    destruct HUSP as (U0 & U1 & U2 & U3 & U4).
    unfold MN_STACK_A, A_MN_FRAME, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.TR_STACK_SAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_TR_FRAME, ArmStmtSAU.ARM_STACK_A in U2. unfold HIGHMEM_LO in U0.
    pose proof (@ATOP_lo rc) as AL.
    assert (OUT : forall x, (x < lo \/ usp + -128 <= x) -> (x < RERRNO_A \/ RERRNO_A + 4 <= x) -> outside W x).
    { intros x H1 H2. clear -FW H1 H2. induction FW as [|[a b] W' Hw FW' IH]; cbn [outside]; [exact I|].
      split; [| exact IH]. cbn [fst snd] in Hw. lia. }
    assert (KX : forall x, 0 <= x < 2 ^ 64 -> (x < lo \/ usp + -128 <= x) -> (x < RERRNO_A \/ RERRNO_A + 4 <= x) ->
                 rd_keep m m' x).
    { intros x Hx H1 H2. split; [| apply WM].
      unfold Mem.mrd. rewrite (MU (Mem.wa x)); [reflexivity|]. rewrite Mem.wa_unsigned by lia. apply OUT; assumption. }
    split.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI); [exact HP| exact MU| exact WM|].
      destruct ACI_ERRNO as ([e1 e2] & INE & IE1 & IE2). cbn [fst snd] in IE1, IE2.
      clear -FW U0 U1 U2 U4 AL INE IE1 IE2. induction FW as [|[a b] W' Hw FW' IH]; constructor; [| exact IH].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_app_range; unfold fst, snd in *; cbv beta iota in *.
      destruct Hw as [Hw|Hw].
      - left. left. lia.
      - left. right. left. exists (e1, e2). split; [exact INE|]. unfold fst, snd; cbv beta iota. lia. }
    split; [exact MI'|].
    split; [exact ST'|].
    split.
    { unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.TR_STACK_SAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_TR_FRAME, ArmStmtSAU.ARM_STACK_A in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitE0.shz0_keepA; [exact SZ| lia| lia|].
      intros a' Ha'. rewrite shadow_of_div8 by lia. unfold SHB. apply KX; unfold RERRNO_A; Z.div_mod_to_equations; lia. }
    split.
    { unfold stk_shw, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.TR_STACK_SAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_TR_FRAME, ArmStmtSAU.ARM_STACK_A in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitE0.shw_keepA; [exact SW| lia| lia|].
      intros a' Ha'. rewrite shadow_of_div8 by lia. unfold SHB. apply KX; unfold RERRNO_A; Z.div_mod_to_equations; lia. }
    split.
    { eapply DrvAgree.magree_trans; [exact KP|].
      eapply (mn_keep_munch AI usp W m m'); [lia| lia| lia| exact U3| exact MU| exact WM|].
      clear -FW U0 U2. induction FW as [|[a b] W' Hw FW' IH]; constructor; [| exact IH].
      unfold mn_wsafe; unfold fst, snd in *; cbv beta iota in *. destruct Hw as [Hw|Hw].
      - left. unfold HIGHMEM_LO. lia.
      - right. right. right. left. exact Hw. }
    split; [exact ER'|].
    split; [| exact FP].
    exists sj. split; [exact SJL|].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitE0.cells_keepA; [exact SJ|].
    intros x Hx. cbn [cells_size csize] in Hx. unfold A_READ_STAGE_LEN, A_READ_STAGE in Hx. rewrite ?Z2Nat.id in Hx by lia.
    apply KX; unfold A_READ_STAGE, RERRNO_A in *; lia.
  Qed.

   
  Lemma implMDA_msys_w : forall {X} RNG n (dec : resp -> option X) (s : PStateA)
      (Q : X -> PStateA -> footprint -> machine_state -> Prop) ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (msys n dec) s
      (fun a s' RNG' ms' => (exists rsp, dec rsp = Some a) -> Q a s' RNG' ms') ms ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (msys n dec) s Q ms.
  Proof.
    intros X RNG n dec s Q ms H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA, msys in *. cbn [enode OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF] in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp RNG' HF. specialize (Hk rsp RNG' HF).
    destruct (dec rsp) as [a|] eqn:E; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF] in *; [| exact Hk].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono; [exact Hk|]. intros ms2 HQ. exact (HQ (ex_intro _ rsp E)).
  Qed.

   
  Lemma mn_close_br : forall RNG (s : PStateA) LB (m : mem) (fd : Z) (gp : word)
      (Q : sret -> PStateA -> footprint -> machine_state -> Prop)
      (t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    MRC RNG (psa_m s) LB m -> 3 <= fd <= 4096 ->
    (forall (a : sret) (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       MRC RNG (psa_m s) LB m' ->
       (forall (x : Z) (cs : list cell), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= x ->
          x + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegsAUS m x cs -> rw_cells psegsAUS m' x cs) ->
       Q a s RNG
         (MS (mkR (wz A_MN_CL_RA) SP gp (wz RATP_A) t0' t1' t2' s0 s1
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.close_ret a) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (wz A_MN_CL_RA) fc None m' (seg_rom psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (msys (NClose fd) dec_close) s Q
      (MS (mkR (wz A_MN_CL_RA) SP gp (wz RATP_A) t0 t1 t2 s0 s1 (wz fd) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz A_MN_CLOSE) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until fc. intros MR FD K.
    pose proof MR as (HP & MI & ST & SZ & SW & KP & (errv & ER & EOK) & STG & FP).
    destruct HUSP as (U0 & U1 & U2 & U3 & U4).
    unfold MN_STACK_A, A_MN_FRAME, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.TR_STACK_SAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_TR_FRAME, ArmStmtSAU.ARM_STACK_A in U2. unfold HIGHMEM_LO in U0.
    apply implMDA_msys_w. apply A_mnKitA.implMDA_msysA.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_epost_mono.
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.close_spec RNG (wz A_MN_CL_RA) SP gp (wz RATP_A)
                t0 t1 t2 s0 s1 (wz fd) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m fd errv lo);
        try change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.errno_addr (wz RATP_A)) with RERRNO_A;
        rewrite ?(unsigned_lit (usp + -128)) by lia; rewrite ?(unsigned_lit RATP_A) by (unfold RATP_A; lia).
      all: try first [ reflexivity | exact ST | exact MI | exact ER | lia | (unfold RATP_A, RERRNO_A; lia)
                     | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FP| exact HRSTK| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrA.mzap]| lia| lia])
                     | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FP| exact HRIMG| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrA.mzap]| unfold RATP_A, RERRNO_A; lia| unfold RATP_A, RERRNO_A; lia]) ].
    - intros a RNG' ms' PO DEC.
      destruct PO as (ER' & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                      & EMS & MU & WM & MI' & ST' & AE). subst ms' RNG'.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.errno_addr (wz RATP_A)) with RERRNO_A in MU, AE.
      rewrite (unsigned_lit (usp + -128)) in MU, ST' by lia.
      replace (ret_pc (wz A_MN_CL_RA)) with (wz A_MN_CL_RA)
        by (symmetry; apply ret_pc_even; unfold A_MN_CL_RA; [lia| reflexivity]).
      change (seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs) with (seg_rom psegsAUS).
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs with psegsAUS in MU, WM, MI', ST', AE.
      apply K;
        [| intros x cs HX1 HX2 RW; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact RW| exact MU|];
           unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HX1; pose proof (@ATOP_lo rc) as AL;
           cbn [disjoint_from]; unfold RERRNO_A, RATP_A; repeat split; lia].
      eapply (mrc_munch_keep RNG (psa_m s) LB m m' _ MR MU WM MI'); [replace (usp + -128) with (usp - 128) by lia; exact ST'| |].
      + apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; unfold fst, snd; cbv beta iota.
        * left. lia.
        * right. unfold RERRNO_A, RATP_A. lia.
      + eexists. split; [exact AE|]. destruct DEC as (rsp & DEC). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.close_errno. destruct a as [e|e]; cbv beta iota; try exact EOK. match goal with |- context [Z.eqb e ?k] => destruct (Z.eqb e k) end; [exact EOK|]. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Decode.dec_plain_Some _ _ _ DEC) as (ci & _ & HE). right; rewrite unsigned_lit by lia; lia.
  Qed.

   
  Lemma mn_open_br : forall RNG (s : PStateA) LB (m : mem) (P1 : Z) (path : list byte) (canary gp : word)
      (Q : sret -> PStateA -> footprint -> machine_state -> Prop)
      (t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    MRC RNG (psa_m s) LB m ->
    bytes_at psegsAUS m1 P1 (path ++ [Z_to_bv 8 0]) -> usp + 8 <= P1 -> P1 + Z.of_nat (length path) + 1 <= 2 ^ 47 ->
    rng RNG0 P1 (Z.of_nat (length path) + 1) -> ~ In (Z_to_bv 8 0) path -> path_has_slash path = false ->
    rw_cells psegsAUS m1 got_ssp [C8 (wz ssp_guard)] -> rw_cells psegsAUS m1 ssp_guard [C8 canary] ->
    (forall (a : sret) (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       MRC RNG (psa_m s) LB m' ->
       (match a with SVal fd => 3 <= fd <= 4096 | SErr e => 1 <= e <= 4095 end) ->
       Q a s RNG
         (MS (mkR (wz A_MN_OPEN_RA) SP gp (wz RATP_A) t0' t1' t2' s0 s1
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.open_ret a) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (wz A_MN_OPEN_RA) fc None m' (seg_rom psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (msys (NOpenR path) dec_open)     s Q
      (MS (mkR (wz A_MN_OPEN_RA) SP gp (wz RATP_A) t0 t1 t2 s0 s1 (wz P1) (wz 0) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz A_MN_OPEN) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until fc. intros MR PB HP1 HP2 RP NUL NSL G1 G2 K.
    pose proof (mrc_ssp RNG (psa_m s) LB m canary MR G1 G2) as [G1' G2'].
    pose proof MR as (HP & MI & ST & SZ & SW & KP & (errv & ER & EOK) & STG & FP).
    destruct HUSP as (U0 & U1 & U2 & U3 & U4).
    unfold MN_STACK_A, A_MN_FRAME, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.TR_STACK_SAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_TR_FRAME, ArmStmtSAU.ARM_STACK_A in U2. unfold HIGHMEM_LO in U0.
    assert (PB' : bytes_at psegsAUS m P1 (path ++ [Z_to_bv 8 0])).
    { eapply DrvAgree.bytes_at_magree; [exact KP| exact PB|]. intros a Ha. left.
      rewrite length_app in Ha. cbn [length] in Ha. lia. }
    apply A_mnKitA.implMDA_msysA.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_epost_mono.
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.open_spec RNG (wz A_MN_OPEN_RA) SP gp (wz RATP_A)
                t0 t1 t2 s0 s1 (wz P1) (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                path errv canary lo);
        try change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.errno_addr (wz RATP_A)) with RERRNO_A;
        rewrite ?(unsigned_lit (usp + -128)) by lia; rewrite ?(unsigned_lit P1) by lia;
        rewrite ?(unsigned_lit RATP_A) by (unfold RATP_A; lia).
      all: unfold got_ssp, ssp_guard, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard in *.
      all: try first [ reflexivity | exact ST | exact MI | exact ER | exact PB' | exact G1' | exact G2' | exact NUL | exact NSL
                     | lia | (unfold RATP_A, RERRNO_A; lia)
                     | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FP| exact HRSTK| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrA.mzap]| lia| lia])
                     | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FP| exact RP| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrA.mzap])
                     | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FP| exact HRIMG| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrA.mzap])
                     | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FP| exact HRIMG| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrA.mzap]| unfold RATP_A, RERRNO_A; lia| unfold RATP_A, RERRNO_A; lia]) ].
    - intros a RNG' ms' PO.
      destruct PO as (ER' & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                      & EMS & MU & WM & MI' & ST' & AE & _ & _ & _ & RA). subst ms' RNG'.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.errno_addr (wz RATP_A)) with RERRNO_A in MU, AE.
      rewrite (unsigned_lit (usp + -128)) in MU, ST' by lia.
      replace (ret_pc (wz A_MN_OPEN_RA)) with (wz A_MN_OPEN_RA)
        by (symmetry; apply ret_pc_even; unfold A_MN_OPEN_RA; [lia| reflexivity]).
      change (seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs) with (seg_rom psegsAUS).
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs with psegsAUS in MU, WM, MI', ST', AE.
      apply K; [| exact RA].
      eapply (mrc_munch_keep RNG (psa_m s) LB m m' _ MR MU WM MI'); [replace (usp + -128) with (usp - 128) by lia; exact ST'| |].
      + apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; unfold fst, snd; cbv beta iota.
        * left. lia.
        * right. unfold RERRNO_A, RATP_A. lia.
      + eexists. split; [exact AE|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.open_errno. destruct a as [e|e]; cbv beta iota in RA |- *; first [exact EOK | (right; rewrite unsigned_lit by lia; lia)].
  Qed.
End MnBrD.

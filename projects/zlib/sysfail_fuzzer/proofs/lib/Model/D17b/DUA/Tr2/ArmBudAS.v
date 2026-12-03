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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad DslPrimD DslRunD DriverDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require ASpPure ASpPureL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require ArmBudA ArmBudA2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require ArmStmtAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ArmStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ablk3 := (aptrA * Z * Z)%type.

Section ArmBudAS.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation ACT := (arm_actA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation BKEEP := (ArmBudA2.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  

  #[local] Abbreviation BKKEEP := (ArmBudA2.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf).

   
  Definition arm_stmtAxTSB (k : N) : Prop :=
    forall (F : actxA) (RNG : ExecF.footprint) (d : DS) (s : PStateA)
           (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell)
           (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> MemInvA librep hp AI glob_shzA F RNG d s m ->
      cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
      dinv d -> arm_roomA d ->
      d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> d_nbits d = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      gp = wz (ac_gp F) -> tp = wz RATP_A -> s4 = wz (Z.of_N k) -> frm0 fc -> exit_kitA m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
      trrec_okA (ac_L F) m (ac_s1 F) (bv_unsigned s0) ->
      ac_sp F <= bv_unsigned s0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at psegs m (shadow_of (ac_fr F)) 4 ->    
      bud_pre d ->
      ImplA.implMDA RNG (ACT k d) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                                  /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m gp tp s0 r s' RNG' ms'
                                  /\ bud_post (snd r))
            (MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6)
                FR (wz (A_ARM_ENTRY k)) fc None m (seg_rom psegs)).

   
  Lemma arm_stmtAxTSB_ofTB : forall k,
    ArmBudA2.arm_stmtAxTB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA k ->
    arm_stmtAxTSB k.
  Proof. intros k H. unfold arm_stmtAxTSB. intros. eapply H; eassumption. Qed.

   
  Lemma arm_stmtAxTSB_ofB : forall k,
    ArmBudA2.arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA k ->
    arm_stmtAxTSB k.
  Proof. intros k H. unfold arm_stmtAxTSB. intros. eapply H; eassumption. Qed.

   
  Theorem arm_stmtAxTSB_of : forall (PS : DS -> Prop) k,
    (forall F RNG d s m, MemInvA librep hp AI glob_shzA F RNG d s m -> PS d) ->
    ArmStmtAS.arm_stmtAxTS RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA k ->
    BKEEP PS k ->
    BKKEEP PS k ->
    arm_stmtAxTSB k.
  Proof.
    intros PS k MPS AT BKk BKKk. unfold arm_stmtAxTSB.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
      AOK ESP FP MI FSZ AFR AFK DI AR NOK NLE NSK NB RV Egp Etp Es5 FC XK SM2 TRR TOP HSW BPRE.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    - eapply (ArmBudA.implMDA_tall_and RNG _ s _
                (fun p : (unit * DS) * PStateA => dbud (BUD_W * (d_steps d - 1) + BUD_F + BUD_W) (snd (fst p))
                                                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.BlkDef.dblk (snd (fst p)))).
      + eapply AT; eassumption.
      + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.BlkLift.tall_and2.
        * eapply ArmBudA2.bud_keepA_act; [exact BKk| exact DI| exact (MPS F RNG d s m MI)| exact BPRE].
        * eapply ArmBudA2.blk_keepA_act; [exact BKKk| exact DI| exact (MPS F RNG d s m MI)| exact BPRE].
    - intros [u d'] s' RNG' ms' [[FL PO] [BD KD]]. split; [exact FL|]. split; [exact PO|]. cbn [fst snd] in BD, KD |- *.
      eapply ArmBudA2.bud_post_of_fl; [eapply ArmBudA2.arm_postA_fl; exact PO| exact BD| exact KD].
  Qed.

  Theorem arm_stmtAxTSB_of0 : forall k,
    ArmStmtAS.arm_stmtAxTS RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA k ->
    BKEEP (fun _ => True) k -> BKKEEP (fun _ => True) k -> arm_stmtAxTSB k.
  Proof. intros k AT BKk BKKk. exact (arm_stmtAxTSB_of (fun _ => True) k (fun _ _ _ _ _ _ => I) AT BKk BKKk). Qed.

   
  Theorem arm_stmtAxTSB_ofT : forall (PS : DS -> Prop) k,
    (forall F RNG d s m, MemInvA librep hp AI glob_shzA F RNG d s m -> PS d) ->
    arm_stmtAxT RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA k ->
    BKEEP PS k ->
    BKKEEP PS k ->
    arm_stmtAxTSB k.
  Proof.
    intros PS k MPS AT BKk BKKk. apply (arm_stmtAxTSB_of PS k MPS); [|exact BKk|exact BKKk].
    exact (ArmStmtAS.arm_stmtAxTS_of RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA k AT).
  Qed.

  Theorem arm_stmtAxTSB_ofX : forall (PS : DS -> Prop) k,
    (forall F RNG d s m, MemInvA librep hp AI glob_shzA F RNG d s m -> PS d) ->
    arm_stmtAx RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA k ->
    BKEEP PS k ->
    BKKEEP PS k ->
    arm_stmtAxTSB k.
  Proof.
    intros PS k MPS AX BKk BKKk. apply arm_stmtAxTSB_ofB.
    exact (ArmBudA2.arm_stmtAxB_of RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA
             PS k MPS AX BKk BKKk).
  Qed.
End ArmBudAS.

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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require ArmBudA.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require BlkDef BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ArmStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ablk3 := (aptrA * Z * Z)%type.

 
Lemma account_funA_h_steps : forall opn rc0 (d : DS),
  d_h (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp.ASpPure.account_funA opn rc0 d) = d_h d
  /\ d_steps (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp.ASpPure.account_funA opn rc0 d) = d_steps d.
Proof.
  intros opn rc0 d. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp.ASpPure.account_funA. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; destruct d; split; reflexivity.
Qed.

Section ArmBudA2.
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
  #[local] Abbreviation TGT := (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation ACT := (arm_actA RESV zstepD zkill_def zkill_inf zser_def zser_inf).

   
  Definition bud_keepA (PS : DS -> Prop) (k : N) : Prop :=
    forall (d : DS) (s : PStateA) (B : Z), BUD_F <= B -> dinv d -> PS d -> dbud B d ->
      tall (fun p : (Z * DS) * PStateA => dbud (B + BUD_W) (snd (fst p))) (dtD_step TGT k d s).

   
  Definition blk_keepA (PS : DS -> Prop) (k : N) : Prop :=
    forall (d : DS) (s : PStateA) (B : Z), BUD_F <= B -> dinv d -> PS d -> dbud B d ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.BlkDef.dblk d ->
      tall (fun p : (Z * DS) * PStateA => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.BlkDef.dblk (snd (fst p)))
           (dtD_step TGT k d s).

   
   
  Definition arm_stmtAxB (k : N) : Prop :=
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
      bud_pre d ->
      ImplA.implMDA RNG (ACT k d) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                                  /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m gp tp s0 r s' RNG' ms'
                                  /\ bud_post (snd r))
            (MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6)
                FR (wz (A_ARM_ENTRY k)) fc None m (seg_rom psegs)).

  #[local] Abbreviation ASTX := (arm_stmtAx RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA
                                   exit_kitA).
  #[local] Abbreviation ASTP := (ArmBudA.arm_stmtAxP RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI
                                   glob_shzA exit_kitA).

  

  Lemma arm_postA_fl : forall F k T sn st fsv d m gp tp s0 u d' s' RNG' ms',
    arm_postA librep hp AI glob_shzA F k T sn st fsv d m gp tp s0 (u, d') s' RNG' ms' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp.ASpPure.fl_relA (Z.of_N k) d d'.
  Proof.
    intros until ms'. intros P. unfold arm_postA in P.
    destruct P as (ra' & t0' & t1' & t2' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & c2 & c3 & c4 & c5 & t3' & t4' & t5' & t6'
                   & X' & hv' & h2' & FR' & fc' & m' & _ & _ & _ & _ & _ & _ & FL).
    exact FL.
  Qed.

   
  Lemma bud_keepA_act : forall (PS : DS -> Prop) k (d : DS) (s : PStateA),
    bud_keepA PS k -> dinv d -> PS d -> bud_pre d ->
    tall (fun p : (unit * DS) * PStateA => dbud (BUD_W * (d_steps d - 1) + BUD_F + BUD_W) (snd (fst p))) (ACT k d s).
  Proof.
    intros PS k d s BKk DI HPS BPRE. pose proof BPRE as [S1 [BP _]].
    unfold arm_actA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverDFacts.tall_mbind.
    - apply (BKk d s (BUD_W * (d_steps d - 1) + BUD_F)); [unfold BUD_W, BUD_F; lia| exact DI| exact HPS| exact BP].
    - intros [r d1] st1 H1. cbn [fst snd] in H1 |- *.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp.ASpPureL.accountD_eqA.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.modifyD.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverDFacts.tall_mret. cbn [fst snd].
      eapply dbud_eqh; [exact H1| exact (proj1 (account_funA_h_steps _ _ _))].
  Qed.

   
  Lemma blk_keepA_act : forall (PS : DS -> Prop) k (d : DS) (s : PStateA),
    blk_keepA PS k -> dinv d -> PS d -> bud_pre d ->
    tall (fun p : (unit * DS) * PStateA => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.BlkDef.dblk (snd (fst p)))
         (ACT k d s).
  Proof.
    intros PS k d s BKKk DI HPS BPRE. pose proof BPRE as [S1 [BP KP]].
    unfold arm_actA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.bindD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverDFacts.tall_mbind.
    - apply (BKKk d s (BUD_W * (d_steps d - 1) + BUD_F)); [unfold BUD_W, BUD_F; lia| exact DI| exact HPS| exact BP| exact KP].
    - intros [r d1] st1 K1. cbn [fst snd] in K1 |- *.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp.ASpPureL.accountD_eqA.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.modifyD.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverDFacts.tall_mret. cbn [fst snd].
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.BlkDef.dblk_eqh _ _ K1 (proj1 (account_funA_h_steps _ _ _))).
  Qed.

   
  Lemma bud_post_of_fl : forall k (d d' : DS),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp.ASpPure.fl_relA (Z.of_N k) d d' ->
    dbud (BUD_W * (d_steps d - 1) + BUD_F + BUD_W) d' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.BlkDef.dblk d' -> bud_post d'.
  Proof.
    intros k d d' FL BD KD. destruct FL as (rc1 & d4 & _ & _ & AF & E). subst d'.
    unfold bud_post. split; [| exact KD]. eapply dbud_mono; [exact BD|].
    rewrite (proj2 (account_funA_h_steps _ _ _)). pose proof (af_steps _ _ AF) as ES. lia.
  Qed.

  Theorem arm_stmtAxB_ofP : forall (PS : DS -> Prop) k,
    (forall F RNG d s m, MemInvA librep hp AI glob_shzA F RNG d s m -> PS d) -> ASTP k -> bud_keepA PS k ->
    blk_keepA PS k -> arm_stmtAxB k.
  Proof.
    intros PS k MPS AP BKk BKKk. unfold arm_stmtAxB.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
      AOK ESP FP MI FSZ AFR AFK DI AR NOK NLE NSK NB RV Egp Etp Es5 FC XK SM2 BPRE.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    - eapply (ArmBudA.implMDA_tall_and RNG _ s _
                (fun p : (unit * DS) * PStateA => dbud (BUD_W * (d_steps d - 1) + BUD_F + BUD_W) (snd (fst p))
                                                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.BlkDef.dblk (snd (fst p)))).
      + eapply AP; eassumption.
      + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.BlkLift.tall_and2 _ _ _
                 (bud_keepA_act PS k d s BKk DI (MPS F RNG d s m MI) BPRE)
                 (blk_keepA_act PS k d s BKKk DI (MPS F RNG d s m MI) BPRE)).
    - intros [u d'] s' RNG' ms' [[FL PO] [BD KD]]. split; [exact FL|]. split; [exact PO|]. cbn [fst snd] in BD, KD |- *.
      exact (bud_post_of_fl k d d' (arm_postA_fl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PO) BD KD).
  Qed.

  Theorem arm_stmtAxB_of : forall (PS : DS -> Prop) k,
    (forall F RNG d s m, MemInvA librep hp AI glob_shzA F RNG d s m -> PS d) -> ASTX k -> bud_keepA PS k ->
    blk_keepA PS k -> arm_stmtAxB k.
  Proof.
    intros PS k MPS AX BKk BKKk.
    exact (arm_stmtAxB_ofP PS k MPS (ArmBudA.arm_stmtAxP_of RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI
                                        glob_shzA exit_kitA k AX) BKk BKKk).
  Qed.

   
  Theorem arm_stmtAxB_of0 : forall k, ASTX k -> bud_keepA (fun _ => True) k -> blk_keepA (fun _ => True) k ->
    arm_stmtAxB k.
  Proof. intros k AX BKk BKKk. exact (arm_stmtAxB_of (fun _ => True) k (fun _ _ _ _ _ _ => I) AX BKk BKKk). Qed.

  

  

  Definition arm_stmtAxTB (k : N) : Prop :=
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
      trrec_okA (ac_L F) m (ac_s1 F) (bv_unsigned s0) -> bud_pre d ->
      ImplA.implMDA RNG (ACT k d) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                                  /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m gp tp s0 r s' RNG' ms'
                                  /\ bud_post (snd r))
            (MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6)
                FR (wz (A_ARM_ENTRY k)) fc None m (seg_rom psegs)).

  #[local] Abbreviation ASTT := (arm_stmtAxT RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA
                                   exit_kitA).

   
  Theorem arm_stmtAxTB_of : forall (PS : DS -> Prop) k,
    (forall F RNG d s m, MemInvA librep hp AI glob_shzA F RNG d s m -> PS d) -> ASTT k -> bud_keepA PS k ->
    blk_keepA PS k -> arm_stmtAxTB k.
  Proof.
    intros PS k MPS AT BKk BKKk. unfold arm_stmtAxTB.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
      AOK ESP FP MI FSZ AFR AFK DI AR NOK NLE NSK NB RV Egp Etp Es5 FC XK SM2 TRR BPRE.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    - eapply (ArmBudA.implMDA_tall_and RNG _ s _
                (fun p : (unit * DS) * PStateA => dbud (BUD_W * (d_steps d - 1) + BUD_F + BUD_W) (snd (fst p))
                                                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.BlkDef.dblk (snd (fst p)))).
      + eapply AT; eassumption.
      + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.BlkLift.tall_and2 _ _ _
                 (bud_keepA_act PS k d s BKk DI (MPS F RNG d s m MI) BPRE)
                 (blk_keepA_act PS k d s BKKk DI (MPS F RNG d s m MI) BPRE)).
    - intros [u d'] s' RNG' ms' [[FL PO] [BD KD]]. split; [exact FL|]. split; [exact PO|]. cbn [fst snd] in BD, KD |- *.
      exact (bud_post_of_fl k d d' (arm_postA_fl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PO) BD KD).
  Qed.

  Theorem arm_stmtAxTB_of0 : forall k, ASTT k -> bud_keepA (fun _ => True) k -> blk_keepA (fun _ => True) k ->
    arm_stmtAxTB k.
  Proof. intros k AT BKk BKKk. exact (arm_stmtAxTB_of (fun _ => True) k (fun _ _ _ _ _ _ => I) AT BKk BKKk). Qed.
End ArmBudA2.

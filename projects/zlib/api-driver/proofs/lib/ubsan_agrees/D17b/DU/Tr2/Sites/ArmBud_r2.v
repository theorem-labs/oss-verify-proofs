(*                              SITE ArmBud_r2, UBSan (DU) TWIN (           ,    ) of                   (         , md5         ,
   PROVED), from 11-15 D17b/DslSpec/ArmBudP.v:61-99 (account_fun_h_steps, arm_stmtPxB_of, arm_stmtPxB_of0) carried to the r2 UBSan
   arm contract D17b/DU/Tr2/ArmStmtP (          ). Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.ArmBud_r2 (   ).
   The text is the plain twin's word for word except the image modules (AddrU, DUImg, DU RMalloc*, DU StdioFiles, ExitKitU,
   D17b/DU/Tr2/ArmStmtP); the DU arm_stmtPx / arm_stmtPxB / arm_postP have the plain arity (the plain s3 / s11 slots carry
   s5 / s10 on DU), so the proof is the plain proof. bud_keep / blk_keep are the image-free DslSpec/BudLift.v:59 /
   DslSpec/BlkLift.v:44 definitions. tall_mbind / tall_mret restated by     (11-15 DslSpec/DriverDFacts.v:90,94).
   Use in a UBSan arm proof (   ): Hypotheses BK<k> : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) k and
   BKK<k> : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) k; then
   ArmBud_r2.arm_stmtPxB_of0 .. k (your arm_stmtPx k) BK<k> BKK<k> : arm_stmtPxB .. k. No open proof, no assumed statement. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Export BudLift.   (* LAST *)
Import ListNotations.
Import ITree.Exc.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Notation mem := (word -> option byte).
#[local] Abbreviation DS := (dstate bptr zt zobj).

(** (11-15 DslSpec/DriverDFacts.v:90 and :94, restated by    ) *)
Lemma tall_mbind : forall {St A B} (m : Monad.M St A) (f : A -> Monad.M St B) (P : A * St -> Prop) (Q : B * St -> Prop) s,
  tall P (m s) -> (forall a s', P (a, s') -> tall Q (f a s')) -> tall Q (Monad.mbind m f s).
Proof. intros St A B m f P Q s Hm Hf. unfold Monad.mbind. eapply tall_ebind; [exact Hm|]. intros [a s'] H. apply Hf. exact H. Qed.

Lemma tall_mret : forall {St A} (a : A) (Q : A * St -> Prop) (s : St), Q (a, s) -> tall Q (Monad.mret a s).
Proof. intros St A a Q s H. exact H. Qed.

Section ArmBud_r2.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  #[local] Abbreviation ASTX := (arm_stmtPx zstepD zkill_def zkill_inf zser_def zser_inf librep hp).
  #[local] Abbreviation ASTB := (arm_stmtPxB zstepD zkill_def zkill_inf zser_def zser_inf librep hp).
  #[local] Abbreviation BK := (bud_keep zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation BKK := (blk_keep zstepD zkill_def zkill_inf zser_def zser_inf).

  (** the accounting changes neither the slots nor d_steps *)
  Lemma account_fun_h_steps : forall opn rc0 (d : DS),
    d_h (account_fun opn rc0 d) = d_h d /\ d_steps (account_fun opn rc0 d) = d_steps d.
  Proof.
    intros opn rc0 d. unfold account_fun.
    destruct (norm_rc rc0 =? DSL_OK); [| destruct (norm_rc rc0 =? DSL_LIBERR)]; split; reflexivity.
  Qed.

  Theorem arm_stmtPxB_of : forall (PS : DS -> Prop) k,
    (forall F d s m, MemInvP librep hp F d s m -> PS d) -> ASTX k -> BK PS k -> BKK PS k -> ASTB k.
  Proof.
    intros PS k MPS AX BKk BKKk. unfold arm_stmtPxB.
    intros F d s ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
      AOK MI SC DI AR NOK NLE NSK NB Egp Etp Es5 FC XK BPRE.
    pose proof BPRE as [S1 [BP KP]].
    eapply implM_mono.
    - eapply (implM_tall_and psegs _ _ _
                (fun p : (unit * DS) * PState => dbud (BUD_W * (d_steps d - 1) + BUD_F + BUD_W) (snd (fst p))
                                                 /\ dblk (snd (fst p)))).
      + eapply AX; eassumption.
      + (* the budget and dblk across the step, then across its accounting *)
        unfold bindD. eapply tall_mbind.
        * eapply tall_and2.
          -- apply (BKk d s (BUD_W * (d_steps d - 1) + BUD_F)); [unfold BUD_W, BUD_F; lia| exact DI| exact (MPS F d s m MI)| exact BP].
          -- apply (BKKk d s (BUD_W * (d_steps d - 1) + BUD_F)); [unfold BUD_W, BUD_F; lia| exact DI| exact (MPS F d s m MI)| exact BP| exact KP].
        * intros [r d1] st1 [H1 K1]. cbn [fst snd] in H1, K1 |- *. rewrite accountD_eq.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.modify, modifyD. apply tall_mret. cbn [fst snd].
          split; [eapply dbud_eqh; [exact H1| exact (proj1 (account_fun_h_steps _ _ _))]
                 | exact (dblk_eqh _ _ K1 (proj1 (account_fun_h_steps _ _ _)))].
    - intros [u d'] s' ms' [PO [BD KD]]. split; [exact PO|]. cbn [fst snd] in BD, KD |- *.
      unfold arm_postP in PO.
      destruct PO as (ra' & t0' & t1' & t2' & s0' & s1' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & s2' & s5' & s10'
                      & t3' & t4' & t5' & t6' & FR' & fc' & m' & _ & _ & _ & _ & _ & FL).
      destruct FL as (rc1 & d4 & _ & _ & AF & ->).
      unfold bud_post. split; [| exact KD]. eapply dbud_mono; [exact BD|].
      rewrite (proj2 (account_fun_h_steps _ _ _)). pose proof (af_steps _ _ AF) as ES. lia.
  Qed.

  Theorem arm_stmtPxB_of0 : forall k, ASTX k -> BK (fun _ => True) k -> BKK (fun _ => True) k -> ASTB k.
  Proof. intros k AX BKk BKKk. exact (arm_stmtPxB_of (fun _ => True) k (fun _ _ _ _ _ => I) AX BKk BKKk). Qed.
End ArmBud_r2.

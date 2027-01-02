(* The 28 arms at one OWNA / REQOK: DRV_T's ARMS / TICKS / FL from
   the arm packages, by a 28-way case split, every arm applied positionally (its About signature), at any OWNA / REQOK
   with the rule hypotheses and REQ_ROOM / REQ_ARENA:
   - arms 0 / 1 / 2 / 25 / 26 / 27: MokPrimA, at CAPS := MokCapsA.CAPS with vstable (flaws_vm),
     flaws (flaws_CAPS), LIBF2 (MokLibA.LIBF2_CAPS), CAPS_BYTES (MokCapsKitA.CAPS_BYTES_ok);
   - arms 3-8: MokArmsDef38B / MokArmsDef38C, INIT_DEF by MokDefCapsA;
   - arms 9-13: MokArmsDef2, INIT_DEF / COPY_DEF by MokDefCapsA;
   - arms 14-24: MokInfGlueI;
   - ticks: MokTickKitA (0 / 1 / 2 / 25-27), MokDefTick38A (3-8), MokDefTickA (9-13), MokInfTickI (14-24). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokLogicA MokCapsA MokPrimA MokCapsKitA MokLibA MokTickKitA MokArmsDef2 MokArmsDef38B MokArmsDef38C MokDefCapsA MokDefTickA MokDefTick38A MokInfGlueI MokInfTickI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DState DslMonad DslPrimD DslRunD ZHooksD ZArmsD ZArmsGen DslZlibD DslZlibDA.
Import ListNotations.
Open Scope Z_scope.

(** a property of the 28 arm numbers, case by case *)
Lemma cases28 : forall (P : N -> Prop), P 0%N -> P 1%N -> P 2%N -> P 3%N -> P 4%N -> P 5%N -> P 6%N -> P 7%N -> P 8%N ->
  P 9%N -> P 10%N -> P 11%N -> P 12%N -> P 13%N -> P 14%N -> P 15%N -> P 16%N -> P 17%N -> P 18%N -> P 19%N -> P 20%N ->
  P 21%N -> P 22%N -> P 23%N -> P 24%N -> P 25%N -> P 26%N -> P 27%N -> forall k, (k < 28)%N -> P k.
Proof.
  intros P H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 k Hk.
  rewrite <- (N2Nat.id k) in *. remember (N.to_nat k) as n eqn:En. clear En.
  assert (Hn : (n < 28)%nat) by lia. clear Hk.
  do 28 (destruct n as [|n]; [assumption|]). lia.
Qed.

Section ArmsAll.
  Variable NMAX : nat.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
  Local Notation LOGOK := (MokCapsA.LOGOK REQOK).
  Local Notation CAPS := MokCapsA.CAPS.
  Local Notation ZSTEP := (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).

  Hypothesis IOR : MokLogicA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis AMR : MokLogicA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Hypothesis RPR : MokLogicA.REPLAY_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK.
  Hypothesis OWNA_so : forall X s v mo, OWNA X s mo -> OWNA X (set_so_psa v s) mo.
  Hypothesis HREQ : MokCapsA.REQ_ROOM REQOK.
  Hypothesis HAR : MokCapsA.REQ_ARENA REQOK.

  Lemma CAR : MokCapsA.ARENA_LAW REQOK.
  Proof. exact (MokCapsA.ARENA_ok REQOK HAR). Qed.

  (** DRV_T's FL *)
  Theorem FL_A : forall Xdrv, MokPrimA.flaws REQOK LOGOK Xdrv (CAPS Xdrv).
  Proof. exact (MokCapsKitA.flaws_CAPS REQOK MokCapsA.CAPS_VM_ok MokCapsA.SET_ok MokCapsA.CLR_ok MokCapsA.ZLIFT_ok CAR). Qed.

  Lemma VST : forall Xdrv, MokPrimA.vstable (CAPS Xdrv).
  Proof. intros Xdrv. eapply MokCapsKitA.flaws_vm; first [exact MokCapsA.CAPS_VM_ok | exact MokCapsA.SET_ok
    | exact MokCapsA.CLR_ok | exact MokCapsA.ZLIFT_ok | exact CAR]. Qed.

  Lemma LIB : MokPrimA.LIBF2 LOGOK CAPS.
  Proof. exact (MokLibA.LIBF2_CAPS REQOK HREQ). Qed.

  Local Notation ARM := (MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP).
  Local Notation G := (MokPrimA.ARM_T_1 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK LOGOK IOR AMR RPR OWNA_so CAPS FL_A LIB
                         MokCapsKitA.CAPS_BYTES_ok).

  (** DRV_T's ARMS *)
  Theorem ARMS_A : forall k, (k < 28)%N -> ARM k.
  Proof.
    apply cases28.
    - exact (MokPrimA.ARM_T_0 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so CAPS VST).
    - exact G.
    - exact (MokPrimA.ARM_T_2 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK LOGOK IOR AMR RPR OWNA_so CAPS FL_A LIB).
    - exact (MokArmsDef38B.ARM_T_3 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR OWNA_so RPR MokCapsA.CAPS_VM_ok
               MokCapsA.SET_ok MokCapsA.CLR_ok MokCapsA.ZLIFT_ok CAR (MokDefCapsA.init_def_A REQOK HREQ)).
    - exact (MokArmsDef38B.ARM_T_4 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR OWNA_so RPR MokCapsA.CAPS_VM_ok
               MokCapsA.SET_ok MokCapsA.CLR_ok MokCapsA.ZLIFT_ok CAR (MokDefCapsA.init_def_A REQOK HREQ)).
    - exact (MokArmsDef38B.ARM_T_5 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR OWNA_so RPR MokCapsA.CAPS_VM_ok
               MokCapsA.SET_ok MokCapsA.CLR_ok MokCapsA.ZLIFT_ok CAR (MokDefCapsA.init_def_A REQOK HREQ)).
    - exact (MokArmsDef38C.ARM_T_6 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR OWNA_so RPR MokCapsA.CAPS_VM_ok
               MokCapsA.SET_ok MokCapsA.CLR_ok MokCapsA.ZLIFT_ok CAR (MokDefCapsA.init_def_A REQOK HREQ)).
    - exact (MokArmsDef38C.ARM_T_7 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR OWNA_so RPR MokCapsA.CAPS_VM_ok
               MokCapsA.SET_ok MokCapsA.CLR_ok MokCapsA.ZLIFT_ok CAR (MokDefCapsA.init_def_A REQOK HREQ)).
    - exact (MokArmsDef38C.ARM_T_8 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR OWNA_so RPR MokCapsA.CAPS_VM_ok
               MokCapsA.SET_ok MokCapsA.CLR_ok MokCapsA.ZLIFT_ok CAR (MokDefCapsA.init_def_A REQOK HREQ)).
    - exact (MokArmsDef2.ARM_T_9 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR OWNA_so RPR MokCapsA.CAPS_VM_ok
               MokCapsA.SET_ok MokCapsA.CLR_ok MokCapsA.ZLIFT_ok CAR (MokDefCapsA.init_def_A REQOK HREQ)).
    - exact (MokArmsDef2.ARM_T_10 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR OWNA_so RPR MokCapsA.CAPS_VM_ok
               MokCapsA.SET_ok MokCapsA.CLR_ok MokCapsA.ZLIFT_ok CAR (MokDefCapsA.init_def_A REQOK HREQ)).
    - exact (MokArmsDef2.ARM_T_11 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR OWNA_so RPR MokCapsA.CAPS_VM_ok
               MokCapsA.SET_ok MokCapsA.CLR_ok MokCapsA.ZLIFT_ok CAR (MokDefCapsA.init_def_A REQOK HREQ)).
    - exact (MokArmsDef2.ARM_T_12 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR OWNA_so RPR MokCapsA.CAPS_VM_ok
               MokCapsA.SET_ok MokCapsA.CLR_ok MokCapsA.ZLIFT_ok CAR (MokDefCapsA.init_def_A REQOK HREQ)
               (MokDefCapsA.copy_def_A REQOK HREQ)).
    - exact (MokArmsDef2.ARM_T_13 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR OWNA_so RPR MokCapsA.CAPS_VM_ok
               MokCapsA.SET_ok MokCapsA.CLR_ok MokCapsA.ZLIFT_ok CAR (MokDefCapsA.init_def_A REQOK HREQ)).
    - exact (MokInfGlueI.ARM_T_14 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR RPR OWNA_so HREQ HAR).
    - exact (MokInfGlueI.ARM_T_15 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR RPR OWNA_so HREQ HAR).
    - exact (MokInfGlueI.ARM_T_16 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR RPR OWNA_so HREQ HAR).
    - exact (MokInfGlueI.ARM_T_17 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR RPR OWNA_so HREQ HAR).
    - exact (MokInfGlueI.ARM_T_18 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR RPR OWNA_so HREQ HAR).
    - exact (MokInfGlueI.ARM_T_19 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR RPR OWNA_so HREQ HAR).
    - exact (MokInfGlueI.ARM_T_20 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR RPR OWNA_so HREQ HAR).
    - exact (MokInfGlueI.ARM_T_21 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR RPR OWNA_so HREQ HAR).
    - exact (MokInfGlueI.ARM_T_22 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR RPR OWNA_so HREQ HAR).
    - exact (MokInfGlueI.ARM_T_23 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR RPR OWNA_so HREQ HAR).
    - exact (MokInfGlueI.ARM_T_24 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR RPR OWNA_so HREQ).
    - exact (MokPrimA.ARM_T_25 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK LOGOK IOR RPR OWNA_so CAPS FL_A).
    - exact (MokPrimA.ARM_T_26 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so CAPS VST).
    - exact (MokPrimA.ARM_T_27 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK LOGOK IOR AMR RPR OWNA_so CAPS FL_A).
  Qed.

  (** DRV_T's TICKS *)
  Theorem TICKS_A : forall k, (k < 28)%N -> MokLogicA.TICK_T ZSTEP k.
  Proof.
    apply cases28.
    - exact (MokTickKitA.TICK_T_0 RESV).
    - exact (MokTickKitA.TICK_T_1 RESV).
    - exact (MokTickKitA.TICK_T_2 RESV).
    - exact (MokDefTick38A.TICK_T_3 RESV).
    - exact (MokDefTick38A.TICK_T_4 RESV).
    - exact (MokDefTick38A.TICK_T_5 RESV).
    - exact (MokDefTick38A.TICK_T_6 RESV).
    - exact (MokDefTick38A.TICK_T_7 RESV).
    - exact (MokDefTick38A.TICK_T_8 RESV).
    - exact (MokDefTickA.TICK_T_9 RESV).
    - exact (MokDefTickA.TICK_T_10 RESV).
    - exact (MokDefTickA.TICK_T_11 RESV).
    - exact (MokDefTickA.TICK_T_12 RESV).
    - exact (MokDefTickA.TICK_T_13 RESV).
    - exact (MokInfTickI.TICK_T_14 RESV).
    - exact (MokInfTickI.TICK_T_15 RESV).
    - exact (MokInfTickI.TICK_T_16 RESV).
    - exact (MokInfTickI.TICK_T_17 RESV).
    - exact (MokInfTickI.TICK_T_18 RESV).
    - exact (MokInfTickI.TICK_T_19 RESV).
    - exact (MokInfTickI.TICK_T_20 RESV).
    - exact (MokInfTickI.TICK_T_21 RESV).
    - exact (MokInfTickI.TICK_T_22 RESV).
    - exact (MokInfTickI.TICK_T_23 RESV).
    - exact (MokInfTickI.TICK_T_24 RESV).
    - exact (MokTickKitA.TICK_T_25 RESV).
    - exact (MokTickKitA.TICK_T_26 RESV).
    - exact (MokTickKitA.TICK_T_27 RESV).
  Qed.
End ArmsAll.

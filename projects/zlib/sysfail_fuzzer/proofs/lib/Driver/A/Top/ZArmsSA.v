(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.                               
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.                               
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe Stdio StepB RSim RSimProg PState PTotal
  AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFactsR. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsFacts12R. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsR. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsDef4R. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsInf5R. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsInf6R.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsSysR.                 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogCompress. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogUncompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ZArmsModelSA.       
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGenS ZArmsGenS48.          
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunS.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require KillTblSA ZArmsKitkSA ZArmsRkSA ZArmsRkBSA ZArmsSysRkSA ZArmsRgzkSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require ZArmsRgz38kSA.                        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError GzErrorS.                      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS GzOpenArmS GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsGen.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section ZArmsA. Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
   
  Variables (scP scA : Z).
  Variables (Phi1 Phi2 : node -> Model -> Prop).
   
  Variable RX : list (bptr * aptr * Z) -> rel PState PStateA.
  Hypothesis HXget : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 -> ps_so s1 = psa_so s2.
  Hypothesis HXset : forall X s1 mo1 s2 mo2 v, RX X s1 mo1 s2 mo2 -> RX X (set_so_ps v s1) mo1 (set_so_psa v s2) mo2.
  Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
  Hypothesis HXmodels : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 ->
    m_halted mo1 = None /\ m_halted mo2 = None /\ m_fds mo1 = m_fds mo2 /\ m_fsys mo1 = m_fsys mo2.
   
  Context {RXcap : list (bptr * aptr * Z) -> Z -> Prop}.
  Context {CAP : Z -> list (bptr * aptr * Z) -> list (N * (bptr * aptr * Z)) -> list (bptr * aptr * Z) -> Prop}.
  Context {LROOM : nat -> Z -> Prop}.
  Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim nstep nstep nexit nexit Phi1 Phi2 (RX X) (raw_malloc n) (amallocD RESV n) (QM RX X n).
  Variable CL : CapLaws RXcap CAP LROOM.
  Hypothesis HF : forall X p q n,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim nstep nstep nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (raw_free p) (afreeD q) (fun _ _ => RX X).

  

  Hypothesis HKgzA_Ck : forall g : GzStateS.gzst, GzCloseRunS.gzclose_ok g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSD (CAP:=CAP) (T:=zt) (H:=zobj) nstep nstep Phi1 Phi2 RX
      (ZArmsD.zkillD_gz raw_malloc raw_free g) (ZArmsD.zkillD_gz (amallocD RESV) afreeD g).
  Hypothesis HKgzA_Rk : forall k, 0 <= k -> forall g : GzStateS.gzst, GzCloseRunS.gzclose_ok g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSD
      (CAP:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.CAPr (CAP:=CAP) (LROOM:=LROOM) k) (T:=zt) (H:=zobj)
      nstep nstep Phi1 Phi2 RX (ZArmsD.zkillD_gz raw_malloc raw_free g) (ZArmsD.zkillD_gz (amallocD RESV) afreeD g).

  #[local] Abbreviation RSDatA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) nstep nstep Phi1 Phi2 RX).
   
  #[local] Abbreviation ZS1 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS scP).
  #[local] Abbreviation ZSA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA RESV scA).
   
  #[local] Abbreviation armA k := (forall E (w : dstate (bptr * aptr) zt zobj), LROOM (length (d_blocks w)) ARM_ROOM ->
    OKH (d_h w) -> RSDatA E w (ZS1 k) (ZSA k) eqA).

   
  Hypothesis AR_39 : armA 39%N.
  Hypothesis AR_40 : armA 40%N.  Hypothesis AR_41 : armA 41%N.  Hypothesis AR_42 : armA 42%N.  Hypothesis AR_43 : armA 43%N.
  Hypothesis AR_44 : armA 44%N.  Hypothesis AR_45 : armA 45%N.  Hypothesis AR_46 : armA 46%N.  Hypothesis AR_47 : armA 47%N.
  Hypothesis AR_48 : armA 48%N.  Hypothesis AR_49 : armA 49%N.  Hypothesis AR_50 : armA 50%N.  Hypothesis AR_51 : armA 51%N.
  Hypothesis AR_52 : armA 52%N.  Hypothesis AR_53 : armA 53%N.  Hypothesis AR_54 : armA 54%N.  Hypothesis AR_55 : armA 55%N.
  Hypothesis AR_56 : armA 56%N.  Hypothesis AR_57 : armA 57%N.  Hypothesis AR_58 : armA 58%N.

  

  #[local] Ltac lo :=
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGenS48.z_stepS_fin,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGenS.z_stepS_allP,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.z_stepSA_all;
    cbn [N.leb N.compare Pos.compare Pos.compare_cont];
    try unfold z_stepD_allP.
   
  #[local] Ltac postT := let HQ := fresh "HQ" in intros ?w ?a1 ?a2 HQ; exact (proj1 HQ).
   
  #[local] Ltac instA L :=
    intros E0 w0 _ HO0; lo; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_post;
    [ exact (L _ _ _ _ nstep nstep Phi1 Phi2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.sub1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.same1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.io1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.sub1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.same1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.io1
               ps_so set_so_ps psa_so set_so_psa raw_malloc (amallocD RESV) raw_free afreeD
               RX HXget HXset HXperm _ _ _ CL HF HKgzA_Ck E0 w0 (KillTblSA.TBLk_of_OKH _ HO0))
    | postT ].
  

  #[local] Ltac instAk L :=
    intros E0 w0 HR0 HO0; lo; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_post;
    [ exact (L _ _ _ _ nstep nstep Phi1 Phi2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.sub1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.same1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.io1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.sub1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.same1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.io1
               ps_so set_so_ps psa_so set_so_psa raw_malloc (amallocD RESV) raw_free afreeD
               RX HXget HXset HXperm _ _ _ HM CL HF HKgzA_Rk E0 w0 ARM_ROOM ltac:(unfold ARM_ROOM; lia) HR0
               (KillTblSA.TBLk_of_OKH _ HO0))
    | postT ].
   
  #[local] Ltac instAkO L :=
    intros E0 w0 HR0 HO0; lo; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_post;
    [ exact (L _ _ _ _ nstep nstep Phi1 Phi2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.sub1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.same1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.io1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.sub1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.same1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.io1
               ps_so set_so_ps psa_so set_so_psa raw_malloc (amallocD RESV) raw_free afreeD
               RX HXget HXset HXperm _ _ _ HM CL HF HKgzA_Rk E0 w0 ARM_ROOM ltac:(unfold ARM_ROOM; lia) HR0 HO0)
    | postT ].
   
  #[local] Ltac rsysA :=
    first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.sub1
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.same1
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.io1
          | exact HXget | exact HXset | exact HXperm | exact HM | exact CL ].
  #[local] Ltac instSys L := intros E0 w0 _ _; revert E0 w0; lo; eapply L; rsysA.
  

  #[local] Ltac instSysK L :=
    intros E0 w0 _ HO0; lo; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_post;
    [ eapply L;
      first [ exact (KillTblSA.TBLk_of_OKH _ HO0) | rsysA
            | exact (ZArmsKitkSA.killD_RGk nstep nstep Phi1 Phi2 raw_malloc (amallocD RESV) raw_free afreeD RX HXperm CL HF
                       HKgzA_Ck) ]
    | postT ].

  

  Lemma armA_0 : armA 0%N.    Proof. instA @ZArmsRkSA.arm0_RgT. Qed.
  Lemma armA_1 : armA 1%N.
  Proof.
    intros E0 w0 HR0 HO0. lo. cbn [z_stepD_all]. rewrite !op_compress_hand.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_post;
    [ exact (ZArmsRkBSA.compress_RkT nstep nstep Phi1 Phi2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.sub1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.same1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.io1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.sub1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.same1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.io1
               ps_so set_so_ps psa_so set_so_psa raw_malloc (amallocD RESV) raw_free afreeD
               RX HXget HXset HXperm HM CL HF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.LOGC2 HKgzA_Rk E0 w0 ARM_ROOM ltac:(unfold ARM_ROOM; lia) HR0
               (KillTblSA.TBLk_of_OKH _ HO0))
    | postT ].
  Qed.
  Lemma armA_2 : armA 2%N.
  Proof.
    intros E0 w0 HR0 HO0. lo. cbn [z_stepD_all]. rewrite !op_uncompress_hand.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_post;
    [ exact (ZArmsRkBSA.uncompress_RkT nstep nstep Phi1 Phi2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.sub1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.same1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.io1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.sub1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.same1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.io1
               ps_so set_so_ps psa_so set_so_psa raw_malloc (amallocD RESV) raw_free afreeD
               RX HXget HXset HXperm HM CL HF ZLogUncompress.LOGU2 HKgzA_Rk E0 w0 ARM_ROOM ltac:(unfold ARM_ROOM; lia) HR0
               (KillTblSA.TBLk_of_OKH _ HO0))
    | postT ].
  Qed.
  Lemma armA_3 : armA 3%N.    Proof. instAk @ZArmsRkSA.arm3_RkT. Qed.
  Lemma armA_4 : armA 4%N.    Proof. instAk @ZArmsRkSA.arm4_RkT. Qed.
  Lemma armA_5 : armA 5%N.    Proof. instAk @ZArmsRkSA.arm5_RkT. Qed.
  Lemma armA_6 : armA 6%N.    Proof. instAk @ZArmsRkSA.arm6_RkT. Qed.
  Lemma armA_7 : armA 7%N.    Proof. instAk @ZArmsRkSA.arm7_RkT. Qed.
  Lemma armA_8 : armA 8%N.    Proof. instAk @ZArmsRkSA.arm8_RkT. Qed.
  Lemma armA_9 : armA 9%N.    Proof. instAk @ZArmsRkSA.arm9_RkT. Qed.
  Lemma armA_10 : armA 10%N.  Proof. instAk @ZArmsRkSA.arm10_RkT. Qed.
  Lemma armA_11 : armA 11%N.  Proof. instAk @ZArmsRkSA.arm11_RkT. Qed.
  Lemma armA_12 : armA 12%N.  Proof. instAkO @ZArmsRkBSA.arm12_RkOT. Qed.
  Lemma armA_13 : armA 13%N.  Proof. instAk @ZArmsRkSA.arm13_RkT. Qed.
  Lemma armA_14 : armA 14%N.  Proof. instAk @ZArmsRkSA.arm14_RkT. Qed.
  Lemma armA_15 : armA 15%N.  Proof. instAk @ZArmsRkSA.arm15_RkT. Qed.
  Lemma armA_16 : armA 16%N.  Proof. instAkO @ZArmsRkSA.arm16_RkOT. Qed.
  Lemma armA_17 : armA 17%N.  Proof. instAk @ZArmsRkSA.arm17_RkT. Qed.
  Lemma armA_18 : armA 18%N.  Proof. instAk @ZArmsRkSA.arm18_RkT. Qed.
  Lemma armA_19 : armA 19%N.  Proof. instAk @ZArmsRkSA.arm19_RkT. Qed.
  Lemma armA_20 : armA 20%N.  Proof. instAkO @ZArmsRkBSA.arm20_RkOT. Qed.
  Lemma armA_21 : armA 21%N.  Proof. instAk @ZArmsRkSA.arm21_RkT. Qed.
  Lemma armA_22 : armA 22%N.  Proof. instAk @ZArmsRkSA.arm22_RkT. Qed.
  Lemma armA_23 : armA 23%N.  Proof. instAkO @ZArmsRkBSA.arm23_RkOT. Qed.
  Lemma armA_24 : armA 24%N.  Proof. instAk @ZArmsRkBSA.arm24_RkT. Qed.
  Lemma armA_25 : armA 25%N.  Proof. instA @ZArmsRkSA.arm25_RgT. Qed.
   
  Lemma armA_26 : armA 26%N.
  Proof.
    intros E0 w0 _ _. lo. cbn [z_stepD_all]. rewrite !op_checksum_hand.
    exact (checksum_R nstep nstep Phi1 Phi2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.sub1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.same1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.io1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.sub1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.same1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.io1
             ps_so set_so_ps psa_so set_so_psa RX HXget HXset E0 w0).
  Qed.
  Lemma armA_28 : armA 28%N.  Proof. instSys @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsSysR.sys_plan_R. Qed.
  Lemma armA_29 : armA 29%N.  Proof. instSys @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsSysR.file_set_R. Qed.
  Lemma armA_30 : armA 30%N.  Proof. instSysK @ZArmsSysRkSA.file_get_RkT. Qed.
  Lemma armA_31 : armA 31%N.  Proof. instSys @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsSysR.file_unlink_R. Qed.
  Lemma armA_32 : armA 32%N.  Proof. instSys @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsSysR.sys_stat_R. Qed.
  Lemma armA_33 : armA 33%N.  Proof. instSysK @ZArmsSysRkSA.fd_open_RkT. Qed.
  Lemma armA_34 : armA 34%N.  Proof. instSys @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsSysR.fd_close_R. Qed.
  Lemma armA_37 : armA 37%N.  Proof. instSys @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsSysR.gz_buffer_R. Qed.
  

  Lemma armA_35 : armA 35%N.
  Proof.
    intros E0 w0 HR0 HO0. lo. eapply RSDat_room_eqA.
    exact (@ZArmsRgzkSA.arm35_RkT _ _ _ _ nstep nstep Phi1 Phi2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.sub1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.same1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.io1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.sub1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.same1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.io1
             ps_so set_so_ps psa_so set_so_psa raw_malloc (amallocD RESV) raw_free afreeD
             RX HXget HXset HXperm _ _ _ HM CL HF HKgzA_Rk E0 w0 ARM_ROOM ltac:(vm_compute; discriminate) HR0
             (KillTblSA.TBLk_of_OKH _ HO0)).
  Qed.
  Lemma armA_36 : armA 36%N.
  Proof.
    intros E0 w0 HR0 HO0. lo. eapply RSDat_room_eqA.
    exact (@ZArmsRgzkSA.arm36_RkT _ _ _ _ nstep nstep Phi1 Phi2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.sub1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.same1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.io1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.sub1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.same1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.io1
             ps_so set_so_ps psa_so set_so_psa raw_malloc (amallocD RESV) raw_free afreeD
             RX HXget HXset HXperm _ _ _ HM CL HF HKgzA_Rk E0 w0 ARM_ROOM ltac:(vm_compute; discriminate) HR0
             (KillTblSA.TBLk_of_OKH _ HO0)).
  Qed.
  

  Lemma armA_38 : armA 38%N.
  Proof.
    intros E0 w0 HR0 HO0. lo. eapply RSDat_room_eqA.
    exact (@ZArmsRgz38kSA.arm38_RkOT _ _ _ _ nstep nstep Phi1 Phi2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.sub1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.same1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.io1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.sub1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.same1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.io1
             ps_so set_so_ps psa_so set_so_psa raw_malloc (amallocD RESV) raw_free afreeD
             RX HXget HXset HXperm _ _ _ HM CL HF HKgzA_Rk E0 w0 ARM_ROOM ltac:(vm_compute; discriminate) HR0 HO0).
  Qed.

   
  Theorem HA_A : forall k, (k < 59)%N -> k <> 27%N ->
    forall E (w : dstate (bptr * aptr) zt zobj), LROOM (length (d_blocks w)) ARM_ROOM -> OKH (d_h w) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) nstep nstep Phi1 Phi2 RX E w
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS scP k)
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA RESV scA k) eqA.
  Proof.
    intros k Hk Hne.
    assert (Hn : (N.to_nat k < 59)%nat) by lia.
    rewrite <- (N2Nat.id k).
    remember (N.to_nat k) as n eqn:En.
    destruct n as [|n]; [exact armA_0|].
    destruct n as [|n]; [exact armA_1|].
    destruct n as [|n]; [exact armA_2|].
    destruct n as [|n]; [exact armA_3|].
    destruct n as [|n]; [exact armA_4|].
    destruct n as [|n]; [exact armA_5|].
    destruct n as [|n]; [exact armA_6|].
    destruct n as [|n]; [exact armA_7|].
    destruct n as [|n]; [exact armA_8|].
    destruct n as [|n]; [exact armA_9|].
    destruct n as [|n]; [exact armA_10|].
    destruct n as [|n]; [exact armA_11|].
    destruct n as [|n]; [exact armA_12|].
    destruct n as [|n]; [exact armA_13|].
    destruct n as [|n]; [exact armA_14|].
    destruct n as [|n]; [exact armA_15|].
    destruct n as [|n]; [exact armA_16|].
    destruct n as [|n]; [exact armA_17|].
    destruct n as [|n]; [exact armA_18|].
    destruct n as [|n]; [exact armA_19|].
    destruct n as [|n]; [exact armA_20|].
    destruct n as [|n]; [exact armA_21|].
    destruct n as [|n]; [exact armA_22|].
    destruct n as [|n]; [exact armA_23|].
    destruct n as [|n]; [exact armA_24|].
    destruct n as [|n]; [exact armA_25|].
    destruct n as [|n]; [exact armA_26|].
    destruct n as [|n]; [exfalso; apply Hne; lia|].
    destruct n as [|n]; [exact armA_28|].
    destruct n as [|n]; [exact armA_29|].
    destruct n as [|n]; [exact armA_30|].
    destruct n as [|n]; [exact armA_31|].
    destruct n as [|n]; [exact armA_32|].
    destruct n as [|n]; [exact armA_33|].
    destruct n as [|n]; [exact armA_34|].
    destruct n as [|n]; [exact armA_35|].
    destruct n as [|n]; [exact armA_36|].
    destruct n as [|n]; [exact armA_37|].
    destruct n as [|n]; [exact armA_38|].
    destruct n as [|n]; [exact AR_39|].
    destruct n as [|n]; [exact AR_40|].
    destruct n as [|n]; [exact AR_41|].
    destruct n as [|n]; [exact AR_42|].
    destruct n as [|n]; [exact AR_43|].
    destruct n as [|n]; [exact AR_44|].
    destruct n as [|n]; [exact AR_45|].
    destruct n as [|n]; [exact AR_46|].
    destruct n as [|n]; [exact AR_47|].
    destruct n as [|n]; [exact AR_48|].
    destruct n as [|n]; [exact AR_49|].
    destruct n as [|n]; [exact AR_50|].
    destruct n as [|n]; [exact AR_51|].
    destruct n as [|n]; [exact AR_52|].
    destruct n as [|n]; [exact AR_53|].
    destruct n as [|n]; [exact AR_54|].
    destruct n as [|n]; [exact AR_55|].
    destruct n as [|n]; [exact AR_56|].
    destruct n as [|n]; [exact AR_57|].
    destruct n as [|n]; [exact AR_58|].
    lia.
  Qed.

   
  Theorem HKd_A : forall z ds, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSD (CAP:=CAP) nstep nstep Phi1 Phi2 RX
    (zkillD_defP z ds) (zkillD_def (amallocD RESV) afreeD z ds).
  Proof. intros z ds. exact (zkillD_def_R nstep nstep Phi1 Phi2 raw_malloc (amallocD RESV) raw_free afreeD RX HXperm CL HF z ds). Qed.
  Theorem HKi_A : forall z st, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSD (CAP:=CAP) nstep nstep Phi1 Phi2 RX
    (zkillD_infP z st) (zkillD_inf (amallocD RESV) afreeD z st).
  Proof. intros z st. exact (zkillD_inf_R nstep nstep Phi1 Phi2 raw_malloc (amallocD RESV) raw_free afreeD RX HXperm CL HF z st). Qed.
   
End ZArmsA.

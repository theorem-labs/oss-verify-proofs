(* pc-inflate            (C2 / J3-B, DEV): every library arm and both destructors in lockstep at side 1 = P and side 2 =
   the ASan model: the three Section hypotheses (HA / HKd / HKi) of g-residue's DUA/J3/RunDA.runDA_R.
   - side 1: Spec/PState over mallocng (DslSpec/ZArmsGen.z_stepD_allP, ZArmsD.zkillD_defP / zkillD_infP);
   - side 2: DUA/ModelA's PStateA over the ASan allocator (z_stepD_all / zkillD_def / zkillD_inf at amallocD RESV /
     afreeD, with psa_so / set_so_psa);
   - both at Lib/Nodes.nstep (EquivD.sub1 / same1 / io1 on each side).
   The guards Phi1 / Phi2, the relation RX and its laws, and RSimD's capacity record (RXcap / CAP / LROOM, HM, CL, HF)
   are Section Variables, as in RSimD's own Section; RunDA takes them at PhiP / PhiPA, RXA, CL_A, HM_A, HF_A.
   Every arm is an existing lemma generic in both sides (ZArmsR's RZ, ZArmsDef4, ZArmsInf5, ZArmsInf6, ZArmsFacts12's
      , ZArmsFactsR); an arm with library grants is taken at kk := ARM_ROOM and closed with RSimD.RSDat_room_eqA, as
   ZArmsR.instZk does at P. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe Stdio StepB RSim RSimProg PState PTotal
  AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsFactsR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsDef4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsInf5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsInf6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogCompress ZLogUncompress.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export ZArmsD ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section ZArmsA. Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variables (Phi1 Phi2 : node -> Model -> Prop).
  (** RSimD's relation laws, at side 1 = PState and side 2 = PStateA *)
  Variable RX : list (bptr * aptr * Z) -> rel PState PStateA.
  Hypothesis HXget : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 -> ps_so s1 = psa_so s2.
  Hypothesis HXset : forall X s1 mo1 s2 mo2 v, RX X s1 mo1 s2 mo2 -> RX X (set_so_ps v s1) mo1 (set_so_psa v s2) mo2.
  Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
  Hypothesis HXmodels : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 ->
    m_halted mo1 = None /\ m_halted mo2 = None /\ m_fds mo1 = m_fds mo2 /\ m_fsys mo1 = m_fsys mo2.
  (** RSimD's capacity record and the allocator pairs (mallocng / the ASan allocator) *)
  Context {RXcap : list (bptr * aptr * Z) -> Z -> Prop}.
  Context {CAP : Z -> list (bptr * aptr * Z) -> list (N * (bptr * aptr * Z)) -> list (bptr * aptr * Z) -> Prop}.
  Context {LROOM : nat -> Z -> Prop}.
  Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSim.rsim nstep nstep nexit nexit Phi1 Phi2 (RX X) (raw_malloc n) (amallocD RESV n) (QM RX X n).
  Variable CL : CapLaws RXcap CAP LROOM.
  Hypothesis HF : forall X p q n,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSim.rsim nstep nstep nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (raw_free p) (afreeD q) (fun _ _ => RX X).

  #[local] Abbreviation RSDatA := (RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) nstep nstep Phi1 Phi2 RX).
  #[local] Abbreviation ZSA := (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).
  (** one arm's share of RunDA's HA *)
  #[local] Abbreviation armA k := (forall E (w : dstate (bptr * aptr) zt zobj), LROOM (length (d_blocks w)) ARM_ROOM ->
    OKH (d_h w) -> RSDatA E w (z_stepD_allP k) (ZSA k) eqA).

  (** an arm without library grants (ZArmsR's ARM) *)
  #[local] Ltac instA L :=
    intros E0 w0 _ _; unfold z_stepD_allP;
    first [ exact (L _ _ _ _ nstep nstep Phi1 Phi2 EquivD.sub1 EquivD.same1 EquivD.io1 EquivD.sub1 EquivD.same1 EquivD.io1
                     ps_so set_so_ps psa_so set_so_psa raw_malloc (amallocD RESV) raw_free afreeD
                     RX HXget HXset HXperm _ _ _ HM CL HF E0 w0)
          | exact (L _ _ _ _ nstep nstep Phi1 Phi2 EquivD.sub1 EquivD.same1 EquivD.io1 EquivD.sub1 EquivD.same1 EquivD.io1
                     ps_so set_so_ps psa_so set_so_psa raw_malloc (amallocD RESV) raw_free afreeD
                     RX HXget HXset HXperm _ _ _ CL HF E0 w0)
          | exact (L _ _ _ _ nstep nstep Phi1 Phi2 EquivD.sub1 EquivD.same1 EquivD.io1 EquivD.sub1 EquivD.same1 EquivD.io1
                     ps_so set_so_ps psa_so set_so_psa raw_malloc (amallocD RESV) raw_free afreeD
                     RX HXget HXset HXperm HXmodels _ _ _ HM CL HF E0 w0) ].
  (** an arm with library grants (ARMk): its room proof at kk = ARM_ROOM, then eqA *)
  #[local] Ltac instAk L :=
    intros E0 w0 HR0 _; unfold z_stepD_allP; eapply RSDat_room_eqA;
    first [ exact (L _ _ _ _ nstep nstep Phi1 Phi2 EquivD.sub1 EquivD.same1 EquivD.io1 EquivD.sub1 EquivD.same1 EquivD.io1
                     ps_so set_so_ps psa_so set_so_psa raw_malloc (amallocD RESV) raw_free afreeD
                     RX HXget HXset HXperm _ _ _ HM CL HF E0 w0 ARM_ROOM ltac:(unfold ARM_ROOM; lia) HR0)
          | exact (L _ _ _ _ nstep nstep Phi1 Phi2 EquivD.sub1 EquivD.same1 EquivD.io1 EquivD.sub1 EquivD.same1 EquivD.io1
                     ps_so set_so_ps psa_so set_so_psa raw_malloc (amallocD RESV) raw_free afreeD
                     RX HXget HXset HXperm HXmodels _ _ _ HM CL HF E0 w0 ARM_ROOM ltac:(unfold ARM_ROOM; lia) HR0) ].
  (** a value-fact arm (ARMkO): the same, with the handle table's OKH *)
  #[local] Ltac instAkO L :=
    intros E0 w0 HR0 HO0; unfold z_stepD_allP; eapply RSDat_room_eqA;
    first [ exact (L _ _ _ _ nstep nstep Phi1 Phi2 EquivD.sub1 EquivD.same1 EquivD.io1 EquivD.sub1 EquivD.same1 EquivD.io1
                     ps_so set_so_ps psa_so set_so_psa raw_malloc (amallocD RESV) raw_free afreeD
                     RX HXget HXset HXperm _ _ _ HM CL HF E0 w0 ARM_ROOM ltac:(unfold ARM_ROOM; lia) HR0 HO0)
          | exact (L _ _ _ _ nstep nstep Phi1 Phi2 EquivD.sub1 EquivD.same1 EquivD.io1 EquivD.sub1 EquivD.same1 EquivD.io1
                     ps_so set_so_ps psa_so set_so_psa raw_malloc (amallocD RESV) raw_free afreeD
                     RX HXget HXset HXperm HXmodels _ _ _ HM CL HF E0 w0 ARM_ROOM ltac:(unfold ARM_ROOM; lia) HR0 HO0) ].

  Lemma armA_0 : armA 0%N.   Proof. instA @arm0_Rg. Qed.
  Lemma armA_25 : armA 25%N. Proof. instA @arm25_Rg. Qed.
  Lemma armA_3 : armA 3%N.   Proof. instAk @arm3_Rk. Qed.
  Lemma armA_4 : armA 4%N.   Proof. instAk @arm4_Rk. Qed.
  Lemma armA_5 : armA 5%N.   Proof. instAk @arm5_Rk. Qed.
  Lemma armA_6 : armA 6%N.   Proof. instAk @arm6_Rk. Qed.
  Lemma armA_7 : armA 7%N.   Proof. instAk @arm7_Rk. Qed.
  Lemma armA_8 : armA 8%N.   Proof. instAk @arm8_Rk. Qed.
  Lemma armA_9 : armA 9%N.   Proof. instAk @arm9_Rk. Qed.
  Lemma armA_10 : armA 10%N. Proof. instAk @arm10_Rk. Qed.
  Lemma armA_11 : armA 11%N. Proof. instAk @arm11_Rk. Qed.
  Lemma armA_13 : armA 13%N. Proof. instAk @arm13_Rk. Qed.
  Lemma armA_14 : armA 14%N. Proof. instAk @arm14_Rk. Qed.
  Lemma armA_15 : armA 15%N. Proof. instAk @arm15_Rk. Qed.
  Lemma armA_17 : armA 17%N. Proof. instAk @arm17_Rk. Qed.
  Lemma armA_18 : armA 18%N. Proof. instAk @arm18_Rk. Qed.
  Lemma armA_19 : armA 19%N. Proof. instAk @arm19_Rk. Qed.
  Lemma armA_21 : armA 21%N. Proof. instAk @arm21_Rk. Qed.
  Lemma armA_22 : armA 22%N. Proof. instAk @arm22_Rk. Qed.
  Lemma armA_24 : armA 24%N. Proof. instAk @arm24_Rk. Qed.
  Lemma armA_12 : armA 12%N. Proof. instAkO @arm12_RkO. Qed.
  Lemma armA_16 : armA 16%N. Proof. instAkO @arm16_RkO. Qed.
  Lemma armA_20 : armA 20%N. Proof. instAkO @arm20_RkO. Qed.
  Lemma armA_23 : armA 23%N. Proof. instAkO @arm23_RkO. Qed.

  (** ops 1 / 2 (compress / uncompress): ZArmsFacts12's room lemmas under the proved entry-point logs *)
  Lemma armA_1 : armA 1%N.
  Proof.
    intros E0 w0 HR0 _. unfold z_stepD_allP. cbn [z_stepD_all]. rewrite !op_compress_hand. eapply RSDat_room_eqA.
    exact (compress_Rk nstep nstep Phi1 Phi2 EquivD.sub1 EquivD.same1 EquivD.io1 EquivD.sub1 EquivD.same1 EquivD.io1
             ps_so set_so_ps psa_so set_so_psa raw_malloc (amallocD RESV) raw_free afreeD
             RX HXget HXset HXperm HM CL HF ZLogCompress.LOGC2 E0 w0 ARM_ROOM ltac:(unfold ARM_ROOM; lia) HR0).
  Qed.
  Lemma armA_2 : armA 2%N.
  Proof.
    intros E0 w0 HR0 _. unfold z_stepD_allP. cbn [z_stepD_all]. rewrite !op_uncompress_hand. eapply RSDat_room_eqA.
    exact (uncompress_Rk nstep nstep Phi1 Phi2 EquivD.sub1 EquivD.same1 EquivD.io1 EquivD.sub1 EquivD.same1 EquivD.io1
             ps_so set_so_ps psa_so set_so_psa raw_malloc (amallocD RESV) raw_free afreeD
             RX HXget HXset HXperm HM CL HF ZLogUncompress.LOGU2 E0 w0 ARM_ROOM ltac:(unfold ARM_ROOM; lia) HR0).
  Qed.
  (** op 26 (checksum): allocates nothing (ZArmsFactsR.checksum_R) *)
  Lemma armA_26 : armA 26%N.
  Proof.
    intros E0 w0 _ _. unfold z_stepD_allP. cbn [z_stepD_all]. rewrite !op_checksum_hand.
    exact (checksum_R nstep nstep Phi1 Phi2 EquivD.sub1 EquivD.same1 EquivD.io1 EquivD.sub1 EquivD.same1 EquivD.io1
             ps_so set_so_ps psa_so set_so_psa RX HXget HXset E0 w0).
  Qed.

  (** RunDA's HA: every arm but the exit (27) *)
  Theorem HA_A : forall k, (k < 28)%N -> k <> 27%N ->
    forall E (w : dstate (bptr * aptr) zt zobj), LROOM (length (d_blocks w)) ARM_ROOM -> OKH (d_h w) ->
      RSimD.RSDat (CAP:=CAP) nstep nstep Phi1 Phi2 RX E w (z_stepD_allP k)
        (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa k) eqA.
  Proof.
    intros k Hk Hne.
    assert (Hn : (N.to_nat k < 28)%nat) by lia.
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
    destruct n as [|n]; [exfalso; apply Hne; lia| lia].
  Qed.

  (** RunDA's HKd / HKi: the destructors' logs are frees only (ZArmsFactsR's LiftR) *)
  Theorem HKd_A : forall z ds, RSimD.RSD (CAP:=CAP) nstep nstep Phi1 Phi2 RX
    (zkillD_defP z ds) (zkillD_def (amallocD RESV) afreeD z ds).
  Proof. intros z ds. exact (zkillD_def_R nstep nstep Phi1 Phi2 raw_malloc (amallocD RESV) raw_free afreeD RX HXperm CL HF z ds). Qed.
  Theorem HKi_A : forall z st, RSimD.RSD (CAP:=CAP) nstep nstep Phi1 Phi2 RX
    (zkillD_infP z st) (zkillD_inf (amallocD RESV) afreeD z st).
  Proof. intros z st. exact (zkillD_inf_R nstep nstep Phi1 Phi2 raw_malloc (amallocD RESV) raw_free afreeD RX HXperm CL HF z st). Qed.
End ZArmsA.

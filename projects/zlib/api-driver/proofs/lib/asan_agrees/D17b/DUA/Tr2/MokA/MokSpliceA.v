(* THE SPLICE: MokA.MOK_A and MokA.ROOM_A for every start, i.e.
   AsanTopT / AsanTopC's MOK1_A and ROOM_A word for word (mok_splice / room_splice), at the instance (NMAX_A,
   the start constants, K_SEC := 2^22, H_A, LIM_A, REQOK_A), composed from: MokFinalA (mok_top / room_top),
   MokDrvA's DRV_T, MokInstA's rule terms, the malloc and free fit walks (MokMallocFitA / MokFreeFitA and their
   ghost-fds forms), the start (MokInvStartA / MokStartA / MokStartFitA / MokOpenStartA), J3's start and MI2, the 28 arm
   packages through MokArmsAllA, and MokStartFactsA.start_factsA. The Section has no hypothesis.
   Every application at NMAX_A is positional (its About signature): a search there makes the unifier unfold
   Z.to_nat 2^24 into a unary nat. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState DeflateApi2.
Import -(notations) ZIface DeflateState Deflate InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem ITree Nodes RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad Stdio AsanCtrl AsanQTot AsanQTotM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Driver RSimProg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 ModelX NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_j2pHeap AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.J3 Require PhiPA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokInvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.MokA Require HighWaterA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.MokA Require HwFaA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokLogicA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokCapsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokPrimA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokRulesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokIoA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokInstA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokReqA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokRoomA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokOwnXA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokHpreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokDrvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokFinalA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokStartA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokInvStartA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokMallocFitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokFreeFitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokStartFitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokArmsAllA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokStartFactsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DState DslMonad DslPrimD DslRunD ZHooksD ZArmsD ZArmsGen DslZlibD DslZlibDA.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** H_A is non-negative on the 31 classes (it is negative below class 1, where hw_ok never reads it) *)
Lemma H_A_cls : forall c, 1 <= c <= 31 -> 0 <= MokRoomA.H_A c.
Proof.
  assert (SP : forallb (fun c => 0 <? size_of_class c) (map Z.of_nat (seq 1 31)) = true) by (vm_compute; reflexivity).
  intros c Hc. unfold MokRoomA.H_A. apply Z.div_pos; [unfold MokRoomA.ALLOC_CAP_A, UWIN, K_USER_MAP; lia|].
  rewrite forallb_forall in SP. apply Z.ltb_lt. apply SP. apply in_map_iff. exists (Z.to_nat c).
  split; [lia|]. apply in_seq. lia.
Qed.

Definition H0_A (c : Z) : Z := Z.max 0 (MokRoomA.H_A c).

Lemma hw_ok_H0 : forall st, HighWaterA.hw_ok H0_A st -> HighWaterA.hw_ok MokRoomA.H_A st.
Proof. intros st Hw c Hc. pose proof (Hw c Hc) as E. unfold H0_A in E. rewrite Z.max_r in E by exact (H_A_cls c Hc). exact E. Qed.

Definition KS : Z := 4194304.

(* DRV_T takes the ghost-fds rules (amrF_i / hfrF_i:
   MokMallocFdsA / MokFreeFdsA at the instance) and the start's open guard (open0_i: MokOpenStartA.openg_start);
   drv_i's pre gains MokLogicFdsA.OPENG, MokFinalA's mok_top / room_top take open0_i. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokLogicFdsA MokFreeFdsA MokMallocFdsA MokOpenStartA.
Section SpliceA.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option BvBase.byte) (mo : Model).
  Local Notation LL := (AsanTopDefs.L_start en V).
  Local Notation s0 := (AsanTopDefs.s0A LL).
  Local Notation mo0 := (AsanTopDefs.demat mo).
  Local Notation RESV := (A_j2pHeap.RESV_of LL).
  Local Notation PREM := (MokFinalA.PREM en inp w V m mo).
  (* the instance *)
  Local Notation NMAX := MokRoomA.NMAX_A.
  Local Notation B6 := (MokInvStartA.B6s V).
  Local Notation L6 := MokInvStartA.L6s.
  Local Notation B8 := (MokInvStartA.B8s V).
  Local Notation NL0 := MokInvStartA.NL0s.
  Local Notation NA0 := MokStartA.A0_PAGES.
  Local Notation N0 := (MokInvStartA.N0s mo).
  Local Notation Y0 := (MokInvStartA.Y0s mo).
  Local Notation H := MokRoomA.H_A.
  Local Notation LIM := MokRoomA.LIM_A.
  Local Notation OWNA := (MokRulesA.OWNA_A LIM).
  Local Notation REQOK := MokReqA.REQOK_A.
  Local Notation LOGOK := (MokCapsA.LOGOK REQOK).
  Local Notation INV := (MokLogicA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 KS H OWNA).
  #[local] Notation CAPS := MokCapsA.CAPS.
  #[local] Notation flaws := (MokPrimA.flaws REQOK LOGOK).
  #[local] Notation ZSTEP := (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).

  (* MokStartFitA's three start facts, per start (the input's launch facts; the working folder and channel reader of
     the start-up's model at main's entry). inv_core_i and mok_splice / room_splice use them. *)
  (* No start-fact hypotheses:
     HVI from MOK_A's / ROOM_A's own premise (inv_core_i takes it), HCWD / HRDR from j_mod (MainEntry.am_cwd /
     am_chan) *)

  (** the free walk: MokFreeFitA.hfr_fit *)
  (** J3's io fact: PhiPA.MI2_pres *)
  Lemma MI2 : forall n mo rsp mo' evs, nstep n mo rsp mo' evs -> RSimProg.io_node n ->
    minv (strip mo) -> m_halted mo = None -> minv (strip mo') /\ m_halted mo' = None.
  Proof. exact PhiPA.MI2_pres. Qed.
  (** the 28 arms, the ticks and FL: MokArmsAllA *)
  (** the start facts, under PREM: MokStartFactsA.start_factsA,
      projection by projection *)
  Lemma START_F : PREM ->
    (forall a, B6 <= a < B6 + L6 ->
       (MokInvA.in_rng a (ABase.al_space_beg LL + K_SPACE_SIZE) 0x1000 <-> ~ in_ivs a (vm_noaccess (m_vmmaps mo))))
    /\ (forall a, MokInvA.in_rng a (ABase.al_space_beg LL + K_SPACE_SIZE) 0x1000 ->
          page_in_ranges (page_base (Z_to_bv 64 a)) (m_vm_lazy mo) = false)
    /\ (forall p, page_in_ranges p (m_vm_lazy mo) = true ->
          exists b s, In (b, s) (vm_maps (m_vmmaps mo)) /\ bv_unsigned b < bv_unsigned p + page_size
                      /\ bv_unsigned p < bv_unsigned b + bv_unsigned s)
    /\ (forall a n, In (a, n) (vm_noaccess (m_vmmaps mo)) -> 0 < bv_unsigned n)
    /\ (forall q, In q (m_vm_lazy mo) -> bv_unsigned (fst q) mod 4096 = 0 /\ bv_unsigned (snd q) mod 4096 = 0).
  Proof.
    intros (J & _). destruct (MokStartFactsA.start_factsA _ _ _ _ _ _ J) as (S1 & S2 & S3 & S4 & S5).
    split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4| exact S5].
  Qed.

  (** the splice's arithmetic picks *)
  Lemma HLIM : LIM = target_alloc_limit.
  Proof. vm_compute. reflexivity. Qed.
  Lemma HNA : NA0 <= Z.of_nat NMAX.
  Proof. unfold MokRoomA.NMAX_A. rewrite (Z2Nat.id 16777216) by lia. vm_compute. discriminate. Qed.
  Lemma HNL : asan_eager + Z.of_nat NMAX * 4096 <= target_alloc_limit.
  Proof. unfold MokRoomA.NMAX_A. rewrite (Z2Nat.id 16777216) by lia. vm_compute. discriminate. Qed.
  Lemma HK : MokDrvA.COSTM <= KS.
  Proof. unfold MokDrvA.COSTM, KS. lia. Qed.
  Lemma HKS : 0 <= KS.
  Proof. unfold KS. lia. Qed.
  Lemma HH0 : forall c, 0 <= H0_A c.
  Proof. intros c. unfold H0_A. lia. Qed.
  (* NMAX_A is Z.to_nat 2^24: a unifier that unfolds it builds a unary nat of 16.7M (a search-based draft ran past
     600 s and 15 GB); the terms below are positional *)
  Local Opaque MokRoomA.NMAX_A.

  (** the start bounds HB of the fit walks, from the start *)
  Lemma HB_of : PREM -> 0 <= NL0 <= 2 ^ 30 /\ 0 <= NA0 <= 5 * 2 ^ 20 /\ 0 <= N0 <= 2 ^ 12 /\ 0 <= Y0 <= 2 ^ 45
                        /\ 0 <= KS <= 2 ^ 22.
  Proof.
    intros HP. pose proof HP as (J & _).
    assert (NY : 0 <= N0 <= 2 ^ 12 /\ 0 <= Y0 <= 2 ^ 45) by (eapply MokInvStartA.start_n0y0; eassumption).
    (* the start's page counts NL0 / NA0 are computed in place
       from the start-up data *)
    let x := eval vm_compute in NL0 in change NL0 with x.
    let x := eval vm_compute in NA0 in change NA0 with x.
    unfold KS. lia.
  Qed.

  (** the rule terms at the instance *)
  Lemma amr_i : PREM -> MokLogicA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 KS H OWNA REQOK.
  Proof. intros HP. exact (MokMallocFitA.amr_fit RESV B6 L6 B8 NL0 NA0 N0 Y0 KS (HB_of HP)). Qed.
  Lemma hfr_i : PREM -> MokLogicA.AFREE_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 KS H OWNA.
  Proof. intros HP. exact (MokFreeFitA.hfr_fit B6 L6 B8 NL0 NA0 N0 Y0 KS (HB_of HP)). Qed.
  (** the rule terms in their ghost-fds forms (MokMallocFdsA / MokFreeFdsA at the instance) *)
  Lemma amrF_i : PREM -> MokLogicFdsA.AMALLOC_FDS NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 KS H OWNA REQOK.
  Proof. intros HP. exact (MokMallocFdsA.amr_fds_fit RESV B6 L6 B8 NL0 NA0 N0 Y0 KS (HB_of HP)). Qed.
  Lemma hfrF_i : PREM -> MokLogicFdsA.AFREE_FDS NMAX B6 L6 B8 NL0 NA0 N0 Y0 KS H OWNA.
  Proof. intros HP. exact (MokFreeFdsA.hfr_fds_fit B6 L6 B8 NL0 NA0 N0 Y0 KS (HB_of HP)). Qed.
  Lemma ior_i : MokLogicA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 KS H OWNA.
  Proof. exact (MokIoA.io_rule_ok NMAX B6 L6 B8 NL0 NA0 N0 Y0 KS H LIM MI2). Qed.
  Lemma rpr_i : PREM -> @MokLogicA.REPLAY_RULE NMAX _ RESV B6 L6 B8 NL0 NA0 N0 Y0 KS H OWNA DslZlib.zt DslZlib.zobj LOGOK.
  Proof.
    intros HP. eapply MokLogicA.replay_rule.
    - exact (amr_i HP).
    - exact (hfr_i HP).
    - exact (MokRulesA.OWNA_A_perm LIM).
    - exact (MokCapsA.LZA_ok REQOK).
    - exact (MokCapsA.LZD_ok REQOK).
    - exact (MokCapsA.LZF_ok REQOK).
  Qed.

  (** MokFinalA's DRV *)
  Lemma drv_i : PREM -> forall (Q : Empty_set -> MokLogicA.tassn),
    MokLogicA.mspecT NMAX (fun s mo RNG A k => (s = s0 /\ INV [] s mo RNG A k /\ k = 0) /\ MokLogicFdsA.OPENG (nth 1 (map (map bv_unsigned) (in_argv inp)) []) mo)
      (AsanTopDefs.progA RESV (map (map bv_unsigned) (in_argv inp))) Q.
  Proof.
    intros HP Q. eapply (MokDrvA.DRV_T NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 KS H OWNA REQOK LOGOK).
    - exact ior_i.
    - exact (amrF_i HP).
    - exact (rpr_i HP).
    - exact (hfrF_i HP).
    - exact (MokRulesA.OWNA_A_so LIM).
    - exact (MokRulesA.OWNA_A_perm LIM).
    - exact (MokArmsAllA.FL_A REQOK MokReqA.req_arena_A).
    - exact (MokArmsAllA.ARMS_A NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 KS H OWNA REQOK ior_i (amr_i HP) (rpr_i HP)
               (MokRulesA.OWNA_A_so LIM) MokReqA.req_room_A MokReqA.req_arena_A).
    - exact (MokArmsAllA.TICKS_A RESV).
    - exact MokReqA.req_drv_A.
    - exact HK.
  Qed.

  (** MokFinalA's OPEN0, from J's amodel (MokOpenStartA.openg_start) *)
  Lemma open0_i : valid_input_either inp -> PREM ->
    MokLogicFdsA.OPENG (nth 1 (map (map bv_unsigned) (in_argv inp)) []) mo0.
  Proof. intros HVI (J & _). exact (MokOpenStartA.openg_start _ _ _ _ HVI (A_j2pBase.j_mod _ _ _ _ _ _ J)). Qed.

  (** MokFinalA's INV_CORE at H_A (MokStartFitA.inv_core_fit at H0_A, then hw_ok on the 31 classes) *)
  Lemma inv_core_i : valid_input_either inp -> PREM ->
    OWNA [] s0 mo0 /\ MokInvA.kall B6 L6 B8 NL0 N0 Y0 (psa_m s0) mo0
    /\ HighWaterA.ahw (psa_m s0) /\ HighWaterA.hw_ok H (psa_m s0)
    /\ MokInvA.secs (psa_m s0) [] = [] /\ 0 <= MokInvA.carved_total (psa_m s0) /\ 0 <= a_nres (psa_m s0)
    /\ 0 <= NA0 /\ 0 <= KS /\ nonlazy_bytes mo0 + Z.of_nat NMAX * page_size <= vm_limit (m_vmmaps mo0).
  Proof.
    intros HVI HP.
    assert (IC : OWNA [] s0 mo0 /\ MokInvA.kall B6 L6 B8 NL0 N0 Y0 (psa_m s0) mo0
      /\ HighWaterA.ahw (psa_m s0) /\ HighWaterA.hw_ok H0_A (psa_m s0)
      /\ MokInvA.secs (psa_m s0) [] = [] /\ 0 <= MokInvA.carved_total (psa_m s0) /\ 0 <= a_nres (psa_m s0)
      /\ 0 <= NA0 /\ 0 <= KS /\ nonlazy_bytes mo0 + Z.of_nat NMAX * page_size <= vm_limit (m_vmmaps mo0)).
    { (* positional, from About: an eassumption search here ran past 30 s *)
      destruct (START_F HP) as (S1 & S2 & S3 & S4 & S5).
        exact (MokStartFitA.inv_core_fit en inp w V m mo NMAX KS H0_A LIM S1 S2 S3 S4 S5 HLIM HH0 HKS HNL
                 HVI HP). }
    destruct IC as (I1 & I2 & I3 & I4 & I5).
    split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact (hw_ok_H0 _ I4)| exact I5].
  Qed.

  Theorem mok_splice : MokA.MOK_A en inp w V m mo.
  Proof.
    intros J HAT HSEC HVA HVI.   (* HVI from MOK_A's own premise *)
    exact (MokFinalA.mok_top en inp w V m mo NMAX B6 L6 B8 NL0 NA0 N0 Y0 KS H LIM drv_i (open0_i HVI) (inv_core_i HVI)
             (MokStartA.RNG0s en V mo) (MokStartA.A0s en V)
             (fun HP HF => MokStartFitA.inv_fp_fit en inp w V m mo NMAX HNA HNL HP HF)
             (MokStartFitA.mok_of_fit en inp w V m mo NMAX) J HAT HSEC HVA HVI).
  Qed.

  Theorem room_splice : MokA.ROOM_A en inp w V m mo.
  Proof.
    intros J HAT HSEC HVA HVI.   (* HVI from ROOM_A's own premise *)
    exact (MokFinalA.room_top en inp w V m mo NMAX B6 L6 B8 NL0 NA0 N0 Y0 KS H LIM drv_i (open0_i HVI) (inv_core_i HVI)
             J HAT HSEC HVA HVI).
  Qed.
End SpliceA.

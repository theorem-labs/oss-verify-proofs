(* The splice's start piece: MokFinalA's start hypotheses INV_CORE /
   INV_FP / MOK_OF at the instance, from MokInvStartA / MokStartA and MokRulesA.owna_init, at their
   constants (B6s / L6s / B8s / NL0s / A0_PAGES / N0s / Y0s) and (RNG0, A0) := (RNG0s, A0s). Open, as Section
   hypotheses: MokInvStartA's start-up plan facts (SP_NOACC / SP_NOLAZY / LAZY_OWNED / NOACC_POS / LAZY_AL, texts copied)
   and the splice's picks (NMAX, K_SEC, H, LIM). OWNA_A [] at the start is proved (owna_start). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem ITree Nodes RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import AsanCtrl AsanQTot AsanQTotM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import AcctCore ExecF NodesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J3 Require J3StartA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokInvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.MokA Require HighWaterA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.MokA Require HwFaA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokOwnXA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokRoomA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokRulesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokFinalA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokStartA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokInvStartA.
Import ListNotations.
Open Scope Z_scope.

Section StartFitA.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model).
  Variable NMAX : nat.
  Variables (K_SEC : Z) (H : Z -> Z) (LIM : Z).
  Local Notation LL := (AsanTopDefs.L_start en V).
  Local Notation s0 := (AsanTopDefs.s0A LL).
  Local Notation mo0 := (AsanTopDefs.demat mo).
  Local Notation OWNA := (MokRulesA.OWNA_A LIM).
  Local Notation PREM := (MokFinalA.PREM en inp w V m mo).
  Local Notation HFIT := (MokFinalA.HFIT en inp).
  (* the constants *)
  Local Notation B6 := (MokInvStartA.B6s V).
  Local Notation L6 := MokInvStartA.L6s.
  Local Notation B8 := (MokInvStartA.B8s V).
  Local Notation NL0 := MokInvStartA.NL0s.
  Local Notation NA0 := MokStartA.A0_PAGES.
  Local Notation N0 := (MokInvStartA.N0s mo).
  Local Notation Y0 := (MokInvStartA.Y0s mo).
  Local Notation RNG0 := (MokStartA.RNG0s en V mo).
  Local Notation A0 := (MokStartA.A0s en V).

  (** MokInvStartA's start-up plan facts, word for word (the plan's extension) *)
  Hypothesis SP_NOACC : forall a, B6 <= a < B6 + L6 ->
    (MokInvA.in_rng a (ABase.al_space_beg LL + K_SPACE_SIZE) 0x1000 <-> ~ in_ivs a (vm_noaccess (m_vmmaps mo))).
  Hypothesis SP_NOLAZY : forall a, MokInvA.in_rng a (ABase.al_space_beg LL + K_SPACE_SIZE) 0x1000 ->
    page_in_ranges (page_base (Z_to_bv 64 a)) (m_vm_lazy mo) = false.
  Hypothesis LAZY_OWNED : forall p, page_in_ranges p (m_vm_lazy mo) = true ->
    exists b s, In (b, s) (vm_maps (m_vmmaps mo)) /\ bv_unsigned b < bv_unsigned p + page_size /\ bv_unsigned p < bv_unsigned b + bv_unsigned s.
  Hypothesis NOACC_POS : forall a n, In (a, n) (vm_noaccess (m_vmmaps mo)) -> 0 < bv_unsigned n.
  Hypothesis LAZY_AL : forall q, In q (m_vm_lazy mo) -> bv_unsigned (fst q) mod 4096 = 0 /\ bv_unsigned (snd q) mod 4096 = 0.

  (** the splice's picks *)
  Hypothesis HLIM : LIM = target_alloc_limit.
  Hypothesis HH : forall c, 0 <= H c.
  Hypothesis HKS : 0 <= K_SEC.
  Hypothesis HNA : NA0 <= Z.of_nat NMAX.
  Hypothesis HNL : asan_eager + Z.of_nat NMAX * 4096 <= target_alloc_limit.
  (* MokStartA's and J3StartA's three start facts (the input's launch facts; the working folder and channel reader of
     the start-up's model at main's entry).
     owna_start / inv_core_fit / mok_of_fit use them. *)
  Hypothesis HVI : valid_input_either inp.
  (* HCWD / HRDR are no hypotheses (j_mod's amodel states them) *)

  (** OWNA_A [] at main's entry: akeep / not halted from J3's start (J3StartA.j3_startA), minvA from MokStartA, the
      rest from ainit (HwFaA.fa_init, MokOwnXA.ownx_init) *)
  Lemma owna_start : PREM -> OWNA [] s0 mo0.
  Proof.
    intros HP. pose proof HP as (J & HAT & _ & _ & HL).
    pose proof (@J3StartA.j3_startA rc en inp w V m mo en J HAT HVI)
      as ((Hk & _ & _ & _ & _ & _ & _ & _ & _ & Hha & _) & _).
    apply MokRulesA.owna_init; [exact Hk| reflexivity| rewrite HLIM; exact HL| | exact Hha| apply HwFaA.fa_init|
                                apply MokOwnXA.ownx_init].
    eapply MokStartA.minvA_start; eassumption.
  Qed.

  (** MokFinalA's INV_CORE, word for word at these constants *)
  Theorem inv_core_fit : PREM ->
    OWNA [] s0 mo0 /\ MokInvA.kall B6 L6 B8 NL0 N0 Y0 (psa_m s0) mo0
    /\ HighWaterA.ahw (psa_m s0) /\ HighWaterA.hw_ok H (psa_m s0)
    /\ MokInvA.secs (psa_m s0) [] = [] /\ 0 <= MokInvA.carved_total (psa_m s0) /\ 0 <= a_nres (psa_m s0)
    /\ 0 <= NA0 /\ 0 <= K_SEC /\ nonlazy_bytes mo0 + Z.of_nat NMAX * page_size <= vm_limit (m_vmmaps mo0).
  Proof.
    intros HP. pose proof (owna_start HP) as HO. pose proof HP as (J & HAT & _ & _ & HL).
    eapply MokInvStartA.inv_core_full; try eassumption. lia.
  Qed.

  (** MokFinalA's INV_FP, word for word at (RNG0s, A0s) *)
  Theorem inv_fp_fit : PREM -> HFIT ->
    MokInvA.mok_finvy NA0 0 (psa_m s0) [] mo0 RNG0 A0 /\ ITreeAU2.acct_ok NMAX RNG0 A0 mo0.
  Proof.
    intros HP _. pose proof HP as (J & HAT & _ & _ & HL).
    eapply MokInvStartA.inv_fp_start; try eassumption. lia.
  Qed.

  (** MokRoomA.room_max_A at these start constants (its bounds HB from MokInvStartA's start_n0y0 and the computed
      asan_eager / A0_PAGES), for the splice's K_SEC within 2^22 *)
  Theorem room_max_start : PREM -> 0 <= K_SEC <= 2 ^ 22 ->
    MokInvA.ROOM_MAX MokRoomA.NMAX_A NL0 NA0 N0 Y0 MokRoomA.CARVE_MAX_A MokRoomA.PTR_MAX_A MokRoomA.SEC_MAX_A K_SEC
      MokRoomA.RMAP_MAX_A MokRoomA.LIM_A.
  Proof.
    intros HP HK. pose proof HP as (J & _).
    assert (NY : 0 <= N0 <= 2 ^ 12 /\ 0 <= Y0 <= 2 ^ 45) by (eapply MokInvStartA.start_n0y0; eassumption).
    (* NL0 / NA0 are computed in place
       from the start-up data *)
    apply MokRoomA.room_max_A;
      [ let x := eval vm_compute in NL0 in change NL0 with x; lia
      | let x := eval vm_compute in NA0 in change NA0 with x; lia | lia | lia | lia].
  Qed.

  (** MokFinalA's MOK_OF, word for word at (RNG0s, A0s) *)
  Theorem mok_of_fit : (PREM -> HFIT -> MokA.tsafeA2 NMAX RNG0 A0 (AsanTopDefs.t_start en inp V) mo0) ->
    MokA.MOK_A en inp w V m mo.
  Proof.
    (* MOK_A_of_tsafe at MokStartA's three start facts and MOK_A's launch facts (MokFinalA.HFIT) *)
    intros T. apply (MokStartA.MOK_A_of_tsafe en inp w V m mo).
    intros J HAT HSEC HVA HL HSP HVE LOK. exists NMAX.
    exact (T (conj J (conj HAT (conj HSEC (conj HVA HL)))) (conj HSP (conj HVE LOK))).
  Qed.
End StartFitA.

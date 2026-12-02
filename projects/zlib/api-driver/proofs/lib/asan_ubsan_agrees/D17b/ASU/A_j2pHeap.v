From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ALayout. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARepQ. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ASec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ADepot. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AHeapP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AInstance.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mainStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pStk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pLay. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pSh0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pSec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pDep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pFake.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).
Local Notation AMALLOC_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC.
Local Notation AFREE_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC.

Definition A_J2P_U : list (list Z) :=
  ArmStmtA.ATRACES_A
  ++ map (fun r => [AMALLOC_PC; r]) A_mainStmt.A_MN_MALLOC_RAS
  ++ map (fun r => [AFREE_PC; r]) A_mainStmt.A_MN_FREE_RAS
  ++ map (fun r => [AMALLOC_PC; r; A_mainStmt.A_MN_TR_RA]) SpineStmtA.A_TR_MALLOC_RAS
  ++ map (fun r => [AMALLOC_PC; r]) SpineStmtA.A_TR_MALLOC_RAS
  ++ [[AFREE_PC; SpineStmtA.A_TR_FREE_RA; A_mainStmt.A_MN_TR_RA]; [AFREE_PC; SpineStmtA.A_TR_FREE_RA];
      [AMALLOC_PC; A_mainStmt.A_DZ_MALLOC_RA]; [AMALLOC_PC]; [AFREE_PC]].

Lemma A_J2P_U_len : (length A_J2P_U <= 4096)%nat.
Proof. apply Nat.leb_le. vm_compute. reflexivity. Qed.
Lemma A_J2P_U_bud : 3 + ADepot.BUD A_J2P_U (fun _ => 0) 0 < 1048576.
Proof. apply Z.ltb_lt. vm_compute. reflexivity. Qed.
Lemma A_J2P_U_cnt : 1 + ADepot.CNT A_J2P_U (fun _ => 0) 0 < 65536.
Proof. apply Z.ltb_lt. vm_compute. reflexivity. Qed.

Definition RESV_of (L : ABase.alayout) : list (Z * Z) :=
  [(ABase.AIMG_LO, ABase.AIMG_HI); (0x7fff7000, 0x10007fff8000);
   (4096 * ABase.al_V L 221%nat, 4096 * ABase.al_V L 221%nat + 137439023104);
   (ABase.al_ptr_array L, ABase.al_ptr_array L + 0x800000);
   (ABase.al_t L, ABase.al_t L + 4096); (ABase.al_ctx L, ABase.al_ctx L + 65536);
   (ABase.al_nodes L, ABase.al_nodes L + 1048576); (ABase.al_store L, ABase.al_store L + 8388608);
   (ABase.al_fake L, ABase.al_fake L + 11571200); (4096 * ABase.al_V L 323%nat, 4096 * ABase.al_V L 323%nat + 4096);
   (4096 * ABase.al_V L 91%nat, 4096 * ABase.al_V L 91%nat + 0x10000);
   (4096 * ABase.al_V L 220%nat, 4096 * ABase.al_V L 220%nat + 0x38e000);
   (4096 * ABase.al_V L 258%nat, 4096 * ABase.al_V L 258%nat + 4096);
   (4096 * ABase.al_V L 503%nat, 4096 * ABase.al_V L 503%nat + 4096);
   (4096 * ABase.al_V L 584%nat, 4096 * ABase.al_V L 584%nat + 4096)].

Lemma aresv_of : forall L RESV, incl (RESV_of L) RESV -> AMalloc_iface.aresv_ok L RESV.
Proof.
  intros L RESV HI.
  assert (P : forall lo hi, In (lo, hi) (RESV_of L) -> AMalloc_iface.pcov RESV lo hi).
  { intros lo hi Hin x Hx. exists (lo, hi). split; [apply HI; exact Hin | exact Hx]. }
  unfold AMalloc_iface.aresv_ok. repeat (match goal with |- _ /\ _ => split end).
  15: (apply P; first [ solve [unfold RESV_of; cbn [In]; repeat (first [left; reflexivity | right])] | (cbn; tauto) ]).
  14: (apply P; first [ solve [unfold RESV_of; cbn [In]; repeat (first [left; reflexivity | right])] | (cbn; tauto) ]).
  13: (apply P; first [ solve [unfold RESV_of; cbn [In]; repeat (first [left; reflexivity | right])] | (cbn; tauto) ]).
  12: (apply P; first [ solve [unfold RESV_of; cbn [In]; repeat (first [left; reflexivity | right])] | (cbn; tauto) ]).
  11: (apply P; first [ solve [unfold RESV_of; cbn [In]; repeat (first [left; reflexivity | right])] | (cbn; tauto) ]).
  10: (apply P; first [ solve [unfold RESV_of; cbn [In]; repeat (first [left; reflexivity | right])] | (cbn; tauto) ]).
  9: (apply P; first [ solve [unfold RESV_of; cbn [In]; repeat (first [left; reflexivity | right])] | (cbn; tauto) ]).
  8: (apply P; first [ solve [unfold RESV_of; cbn [In]; repeat (first [left; reflexivity | right])] | (cbn; tauto) ]).
  7: (apply P; first [ solve [unfold RESV_of; cbn [In]; repeat (first [left; reflexivity | right])] | (cbn; tauto) ]).
  6: (apply P; first [ solve [unfold RESV_of; cbn [In]; repeat (first [left; reflexivity | right])] | (cbn; tauto) ]).
  5: (apply P; first [ solve [unfold RESV_of; cbn [In]; repeat (first [left; reflexivity | right])] | (cbn; tauto) ]).
  4: (apply P; first [ solve [unfold RESV_of; cbn [In]; repeat (first [left; reflexivity | right])] | (cbn; tauto) ]).
  3: (apply P; first [ solve [unfold RESV_of; cbn [In]; repeat (first [left; reflexivity | right])] | (cbn; tauto) ]).
  2: (apply P; first [ solve [unfold RESV_of; cbn [In]; repeat (first [left; reflexivity | right])] | (cbn; tauto) ]).
  1: (apply P; first [ solve [unfold RESV_of; cbn [In]; repeat (first [left; reflexivity | right])] | (cbn; tauto) ]).
  all: (apply P; first [ solve [unfold RESV_of; cbn [In]; repeat (first [left; reflexivity | right])] | (cbn; tauto) ]).
Qed.

Lemma rng0 : forall (RNG : footprint) x, (forall b, 0 <= b < 2 ^ 64 -> RNG b 0%nat) -> 0 <= x < 2 ^ 64 -> rng RNG x 0.
Proof.
  intros RNG x H0 Hx. split; [lia|]. split; [lia|]. intros b j H1 H2.
  assert (j = 0%nat) by lia. subst j. apply H0. lia.
Qed.

Section JHEAP.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.
  Local Notation usp := (bv_unsigned (en_sp en)).
  Local Notation LL := (jL (bv_unsigned (en_sp en)) V A_J2P_U).

  Ltac jconj := repeat (match goal with |- _ /\ _ => split end).

  Lemma j_inU : forall t, In t A_J2P_U -> In t (ABase.al_U LL).
  Proof. intros t H. exact H. Qed.

  Lemma j_amp_traces : ArmStmtA.atraces_okA LL.
  Proof. apply Forall_forall. intros t Ht. apply j_inU. unfold A_J2P_U. apply in_or_app. left. exact Ht. Qed.

  Lemma j_amp_mtr : forall r, In r A_mainStmt.A_MN_MALLOC_RAS -> In [AMALLOC_PC; r] (ABase.al_U LL).
  Proof.
    intros r Hr. apply j_inU. unfold A_J2P_U. apply in_or_app. right. apply in_or_app. left.
    apply (in_map (fun r => [AMALLOC_PC; r])). exact Hr.
  Qed.

  Lemma j_amp_ftr : forall r, In r A_mainStmt.A_MN_FREE_RAS -> In [AFREE_PC; r] (ABase.al_U LL).
  Proof.
    intros r Hr. apply j_inU. unfold A_J2P_U. do 2 (apply in_or_app; right). apply in_or_app. left.
    apply (in_map (fun r => [AFREE_PC; r])). exact Hr.
  Qed.

  Lemma j_amp_trm : forall r, In r SpineStmtA.A_TR_MALLOC_RAS ->
    In (AMALLOC_PC :: r :: SpineStmtA.atr_unw LL (Z_to_bv 64 (usp - 128)) (Z_to_bv 64 A_mainStmt.A_MN_TR_RA)) (ABase.al_U LL).
  Proof.
    intros r Hr. apply j_inU. unfold SpineStmtA.atr_unw. destruct (_ <? _).
    - replace (bv_unsigned (Z_to_bv 64 A_mainStmt.A_MN_TR_RA)) with A_mainStmt.A_MN_TR_RA by (vm_compute; reflexivity).
      unfold A_J2P_U. do 3 (apply in_or_app; right). apply in_or_app. left.
      apply (in_map (fun r => [AMALLOC_PC; r; A_mainStmt.A_MN_TR_RA])). exact Hr.
    - unfold A_J2P_U. do 4 (apply in_or_app; right). apply in_or_app. left.
      apply (in_map (fun r => [AMALLOC_PC; r])). exact Hr.
  Qed.

  Lemma j_amp_trf :
    In (AFREE_PC :: SpineStmtA.A_TR_FREE_RA :: SpineStmtA.atr_unw LL (Z_to_bv 64 (usp - 128)) (Z_to_bv 64 A_mainStmt.A_MN_TR_RA))
       (ABase.al_U LL).
  Proof.
    apply j_inU. unfold SpineStmtA.atr_unw. destruct (_ <? _).
    - replace (bv_unsigned (Z_to_bv 64 A_mainStmt.A_MN_TR_RA)) with A_mainStmt.A_MN_TR_RA by (vm_compute; reflexivity).
      unfold A_J2P_U. do 5 (apply in_or_app; right). cbn. tauto.
    - unfold A_J2P_U. do 5 (apply in_or_app; right). cbn. tauto.
  Qed.

  Lemma j_amp_zal : In [AMALLOC_PC; A_mainStmt.A_DZ_MALLOC_RA] (ABase.al_U LL) /\ In [AMALLOC_PC] (ABase.al_U LL)
                    /\ In [AFREE_PC] (ABase.al_U LL).
  Proof. jconj; apply j_inU; unfold A_J2P_U; do 5 (apply in_or_app; right); cbn; tauto. Qed.

  Lemma j_arelro : ARep.arelro m.
  Proof.
    intros i Hi. unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi.
    apply (j_img_none en inp w V m mo J ABase.ARELRO_LO ABase.ARELRO_HI ltac:(vm_compute; reflexivity)). rewrite wa_unsigned by lia. unfold ABase.ARELRO_LO, ABase.ARELRO_HI. lia.
  Qed.

  Lemma j_arng : forall RNG, (forall b, 0 <= b < 2 ^ 64 -> RNG b 0%nat) ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (ABase.al_t LL) 4096 -> rng RNG (ABase.al_ctx LL) 65536 ->
    rng RNG (ABase.al_nodes LL) 1048576 -> rng RNG (ABase.al_store LL) 8388608 ->
    rng RNG (ABase.al_space_beg LL + K_SPACE_SIZE) K_SPACE_EXTRA ->
    rng RNG (ABase.al_fake LL) 11571200 -> rng RNG (shad (ABase.al_fake LL)) (shlen 11571200) ->
    rng RNG (ALayout.al_dtls LL) 4096 ->
    rng RNG (shad (ABase.al_space_beg LL) - 4096) (shlen K_SPACE_SIZE + 4096) ->
    AHeapP.arng LL RNG (jst LL).
  Proof.
    intros RNG H0 R1 R2 R3 R4 R5 R6 R7 R8 R9 R10.
    pose proof (j_space_rng en inp w V m mo J A_J2P_U) as (S1 & S2).
    unfold AHeapP.arng. split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
    split; [exact R5|]. split; [exact R6|]. split; [exact R7|]. split; [exact R8|]. split; [exact R9|].
    split.
    { intros c Hc. cbv zeta. unfold get_cls, jst, ainit. cbn [a_cls]. rewrite lookup_empty.
      cbn [default aclass0 c_mapped_user c_mapped_free_array].
      unfold ARep.afreearr, ARep.aregion, K_REGION, K_FREEARR_OFF, shlen, K_NUM_CLASSES in *.
      change (Z.shiftr 0 3) with 0. change (2 ^ 32) with 4294967296. change (2 ^ 64) with 18446744073709551616 in H0.
      change (2 ^ 47) with 140737488355328 in S2.
      split; [|split; [|split]].
      - apply rng0; [exact H0|]. change (2 ^ 64) with 18446744073709551616. lia.
      - apply rng0; [exact H0|]. change (2 ^ 64) with 18446744073709551616.
        unfold shad, ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - apply rng0; [exact H0|]. change (2 ^ 64) with 18446744073709551616. lia.
      - apply rng0; [exact H0|]. change (2 ^ 64) with 18446744073709551616.
        unfold shad, ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    split.
    { unfold jst, ainit. cbn [a_nres]. apply rng0; [exact H0|].
      unfold ABase.al_ptr_array, jL. cbn [ABase.al_V]. rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
        ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]).
      pose proof (j_V _ _ _ _ _ _ J 226%nat) as B. change (2 ^ 64) with 18446744073709551616 in B |- *.
      jpvar V J 226%nat P. lia. }
    split; [constructor|].
    intros c Hc. eapply rng_sub; [exact R10| |].
    - unfold ARep.aregion, shad, ASHOFF, K_REGION, K_NUM_CLASSES in *. rewrite !Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. change (2 ^ 32) with 4294967296. Z.div_mod_to_equations. lia.
    - unfold ARep.aregion, shad, ASHOFF, shlen, UWIN, K_REGION, K_SPACE_SIZE, K_NUM_CLASSES in *.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. change (2 ^ 32) with 4294967296.
      change (2 ^ 37) with 137438953472. Z.div_mod_to_equations. lia.
  Qed.

  Lemma j_arep : ARep.AREP AInstance.AHI LL (jst LL) jX m.
  Proof.
    pose proof A_J2P_U_len as HU.
    unfold ARep.AREP. split; [eapply j_awf; eauto|]. split; [eapply j_arep_rt; eauto|].
    split; [eapply j_ainstance; eauto|]. split; [eapply j_athread; eauto|].
    split.
    { intros c Hc. split; [eapply j_aregion_cells; eauto|]. split; [eapply j_afreearray; eauto|].
      split; [eapply j_aslots; eauto | eapply j_aslot_shadow; eauto]. }
    split; [cbn [ARep.ah_quar AInstance.AHI]; eapply j_aquar; eauto|].
    split; [cbn [ARep.ah_sec AInstance.AHI]; eapply j_asec; eauto|].
    split; [cbn [ARep.ah_depot AInstance.AHI]; exact (j_adepot en inp w V m mo J HAT A_J2P_U HU A_J2P_U_bud A_J2P_U_cnt)|].
    split; [exact j_arelro|]. split; [eapply j_arep_rt2; eauto|].
    split; [intros c Hc; eapply j_ashadow_avail; eauto | eapply j_arep_rt3; eauto].
  Qed.

  Lemma j_aheap : forall RNG, (forall b, 0 <= b < 2 ^ 64 -> RNG b 0%nat) ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (ABase.al_t LL) 4096 -> rng RNG (ABase.al_ctx LL) 65536 ->
    rng RNG (ABase.al_nodes LL) 1048576 -> rng RNG (ABase.al_store LL) 8388608 ->
    rng RNG (ABase.al_space_beg LL + K_SPACE_SIZE) K_SPACE_EXTRA ->
    rng RNG (ABase.al_fake LL) 11571200 -> rng RNG (shad (ABase.al_fake LL)) (shlen 11571200) ->
    rng RNG (ALayout.al_dtls LL) 4096 ->
    rng RNG (shad (ABase.al_space_beg LL) - 4096) (shlen K_SPACE_SIZE + 4096) ->
    AHeapP.AHEAP_P AInstance.AHI LL RNG (jst LL) [] m.
  Proof.
    intros RNG H0 R1 R2 R3 R4 R5 R6 R7 R8 R9 R10. pose proof A_J2P_U_len as HU.
    unfold AHeapP.AHEAP_P. split; [exact (j_alayout_ok en inp w V m mo J HAT A_J2P_U HU)|].
    split; [exact (j_arng RNG H0 R1 R2 R3 R4 R5 R6 R7 R8 R9 R10)|].
    split; [exists jX; split; [exact j_arep | eapply j_ablocks; eauto]|].
    cbn [ARep.ah_fake AInstance.AHI]. exact (j_afake en inp w V m mo J HAT A_J2P_U HU).
  Qed.
End JHEAP.

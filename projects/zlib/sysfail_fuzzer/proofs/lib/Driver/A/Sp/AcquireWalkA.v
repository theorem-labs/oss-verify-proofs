(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import U_u8.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

 
Definition vnx (v : vmc) : vmc := set_pc v (u8_pc v).
 
Definition wdA_lv (v : vmc) (P : list byte) : Z := u8_val v P mod 11 - 1.
Definition wdA_wb (v : vmc) (P : list byte) : Z := wbA (u8_val (vnx v) P mod 8) (u8_val (vnx (vnx v)) P mod 3).
Definition wdA_ml (v : vmc) (P : list byte) : Z := u8_val (vnx (vnx (vnx v))) P mod 9 + 1.
Definition wdA_st (v : vmc) (P : list byte) : Z := u8_val (vnx (vnx (vnx (vnx v)))) P mod 5.
 
Definition wdA_v5 (v : vmc) : vmc := vnx (vnx (vnx (vnx (vnx v)))).


Local Strategy expand [wdA_lv wdA_wb wdA_ml wdA_st].

 
Lemma wd_shz0_one : forall {rc : runConstT} m x, shz0 psegsAS m x 1 -> u8ro psegsAS m (Z.shiftr x 3 + SHB) [Z_to_bv 8 0].
Proof.
  intros rc m x S. unfold shz0, nshz in S. replace (x + 1 - 1) with x in S by lia.
  rewrite Z.sub_diag in S. exact S.
Qed.

Section WantDefW.
  Context {rc : runConstT}.
  Variables (RNG : footprint)
            (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA hn lo : Z).
  Hypothesis HvA : zu64 vA.
  Hypothesis Hhn : zu64 hn.
  Hypothesis LO : lo + 96 <= sp.
  Hypothesis LOA : ATOP <= lo.
  Hypothesis SPH : sp <= 2^47.
  Hypothesis FSTK : rng RNG lo (sp - lo).

   
  Definition wd_frameW (m : mem) (nloc : word) : Prop :=
    exists j0, rw_cells psegsAS m (sp + -96) (wd_frameA j0 nloc x1 x8 x9 x18 x19 x20 x21 x22 x23 x24).

   
  Definition wd_retA (Q : machine_state -> Prop) (m : mem) (res : Z)
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) : Prop :=
    stk psegsAS m lo sp ->
      Q (MS (mkR x1 (wz sp) x3 x4 y5 y6 y7 x8 x9 (wz res) y11 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
            F (ret_pc x1) fc None m (seg_rom psegsAS)).

  Lemma wd_frng : rng RNG (sp + -96) 96.
  Proof. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]. Qed.

  Lemma wd_frame_n : forall m j0 nloc,
    rw_cells psegsAS m (sp + -96) (wd_frameA j0 nloc x1 x8 x9 x18 x19 x20 x21 x22 x23 x24) ->
    rw_cells psegsAS m (sp + -88) [C8 nloc].
  Proof.
    intros m j0 nloc H. unfold wd_frameA in H.
    change (CB 8 j0 :: C8 nloc :: ?r) with ([CB 8 j0] ++ [C8 nloc] ++ r) in H.
    apply ABytes.rw_cells_app in H as [_ H]. apply ABytes.rw_cells_app in H as [H _].
    cbn [cells_size csize Nat.add] in H. replace (sp + -96 + Z.of_nat 8) with (sp + -88) in H by lia. exact H.
  Qed.

   
  Lemma wd_keep_above : forall m m' nloc a n,
    stk psegsAS m lo (sp + -96) -> wd_frameW m nloc -> munch [(a, a + n)] m m' -> wmono psegsAS m m' -> sp <= a ->
    stk psegsAS m' lo (sp + -96) /\ wd_frameW m' nloc.
  Proof.
    intros m m' nloc a n ST [j0 FR] MU WM HA. split.
    - eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. cbn [disjoint_from]. split; [lia| exact I].
    - exists j0. eapply rw_cells_transport; [exact FR| exact MU| exact WM|]. unfold wd_frameA.
      cbn [cells_size csize Nat.add]. cbn [disjoint_from]. split; [lia| exact I].
  Qed.

   
  Lemma wd_epiA : forall (Q : machine_state -> Prop) (m : mem) (nloc : word) (res : Z)
      (y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y28 y29 y30 y31 : word),
    stk psegsAS m lo (sp + -96) -> wd_frameW m nloc ->
    wd_retA Q m res y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ->
    evtF psegsAS RNG Q (MS (mkR y1 (wz (sp + -96)) x3 x4 y5 y6 y7 y8 (wz res) y10 y11 y12 y13 y14 y15 y16 y17
                              y18 y19 y20 y21 y22 y23 y24 x25 x26 x27 y28 y29 y30 y31)
                         F (wz A_WD_RET) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q m nloc res y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y28 y29 y30 y31
           ST [j0 FR] K.
    pose proof (@ATOP_lo rc) as AL.
    eapply (wdA_ret F fc sp Q RNG m j0 nloc x1 x8 x9 x18 x19 x20 x21 x22 x23 x24); [lia| lia| exact FR| exact wd_frng|].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. apply K.
    pose proof (stk_release psegsAS m lo (sp + -96) _ ST FR ltac:(lia)) as X.
    unfold wd_frameA in X. cbn [cells_size csize Nat.add] in X. replace (sp + -96 + Z.of_nat 96) with sp in X by lia.
    exact X.
  Qed.

   
  Lemma wd_enterA : forall (Q : machine_state -> Prop) (m : mem)
      (x5 x6 x7 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    stk psegsAS m lo sp -> mem_inv psegsAS m -> shbase_ok psegsAS m ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (forall (m' : mem),
       munch [(sp + -96, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (sp + -96) ->
       wd_frameW m' (wz 0) -> shbase_ok psegsAS m' ->
       evtF psegsAS RNG Q
         (MS (mkR (wz A_WD_RET_HGET) (wz (sp + -96)) x3 x4 x5 x6 x7 (wz hn) x9 (wz vA) (wz 3) (wz (sp + -88))
                  x13 x14 x15 x16 x17 (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
             F (wz AddrAS.f_dsl_hget) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz hn) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz A_WD) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q m x5 x6 x7 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 ST MI SHB0 RIMG K.
    pose proof (@ATOP_lo rc) as AL.
    destruct (stk_carve psegsAS m lo sp 96 ST ltac:(lia)) as [ST1 [junk FRj]].
    change (Z.of_nat 96) with 96 in ST1, FRj.
    replace (sp - 96) with (sp + -96) in ST1, FRj by lia.
    pose proof (rw_cells_split_CB psegsAS m (sp + -96) [] 96 junk [] [8%nat; 8%nat; 80%nat] FRj eq_refl) as FR3.
    cbn [app mk_CB_cells] in FR3.
    eapply (wdA_w1 F fc sp vA Q RNG m hn); [lia| lia| exact MI| exact SHB0| exact FR3| exact wd_frng| exact RIMG|].
    intros m' MU WM MI' SHB' FR' y10.
    apply K; try assumption.
    - eapply stk_transport_disjoint; [exact ST1| exact MU| exact WM|]. cbn [disjoint_from]. split; [lia| exact I].
    - eexists. exact FR'.
  Qed.

   
  Lemma wd_hit0A : forall (Q : machine_state -> Prop) (m : mem) (pv : Z) (nloc : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    hn = 0 -> 0 < pv < 2^64 ->
    stk psegsAS m lo (sp + -96) -> wd_frameW m nloc -> mem_inv psegsAS m ->
    wd_retA Q m pv y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) x9 (wz pv) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 y28 y29 y30 y31)
          F (ret_pc (wz A_WD_RET_HGET)) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q m pv nloc y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 H0 PVR ST FW MI K.
    pose proof (@ATOP_lo rc) as AL. pose proof FW as [j0 FR].
    pose proof (wd_frame_n m j0 nloc FR) as NC. rewrite <- (MState.Z_to_bv_bv_unsigned nloc) in NC.
    pose proof (bv_unsigned_in_range 64 nloc) as NR. unfold bv_modulus in NR. change (2 ^ Z.of_N 64) with (2 ^ 64) in NR.
    eapply (wdA_w2 F fc sp vA Q RNG m pv hn (bv_unsigned nloc) (wz 0)); [lia| lia| lia| lia| exact MI| exact NC
      | exact wd_frng| intros _ HN; lia| intros E0; lia| | intros _ HN; lia].
    intros _ _. eapply wd_epiA; [exact ST| exact FW| exact K].
  Qed.

   
  Lemma wd_hitNA : forall (Q : machine_state -> Prop) (m : mem) (pv : Z) (nloc hv : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    hn <> 0 -> 0 < pv < 2^64 -> sp <= hn -> hn + 8 <= 2 ^ 47 ->
    rw_cells psegsAS m hn [C8 hv] -> u8ro psegsAS m (Z.shiftr hn 3 + SHB) [Z_to_bv 8 0] ->
    rng RNG hn 8 -> rng RNG (Z.shiftr hn 3 + SHB) 1 ->
    stk psegsAS m lo (sp + -96) -> wd_frameW m nloc -> mem_inv psegsAS m ->
    (forall (m' : mem),
       munch [(hn, hn + 8)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rw_cells psegsAS m' hn [C8 nloc] ->
       wd_retA Q m' pv y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) x9 (wz pv) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 y28 y29 y30 y31)
          F (ret_pc (wz A_WD_RET_HGET)) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q m pv nloc hv y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HN PVR HL HH HC HS RH RS ST FW MI K.
    pose proof (@ATOP_lo rc) as AL. pose proof FW as [j0 FR].
    pose proof (wd_frame_n m j0 nloc FR) as NC. rewrite <- (MState.Z_to_bv_bv_unsigned nloc) in NC.
    pose proof (bv_unsigned_in_range 64 nloc) as NR. unfold bv_modulus in NR. change (2 ^ Z.of_N 64) with (2 ^ 64) in NR.
    assert (SHL : Z.shiftr hn 3 + SHB + 1 <= sp - 96).
    { unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    eapply (wdA_w2 F fc sp vA Q RNG m pv hn (bv_unsigned nloc) hv); [lia| lia| lia| lia| exact MI| exact NC
      | exact wd_frng| intros _ _; exact (conj HL (conj HH (conj HC (conj HS (conj RH (conj RS SHL))))))| intros E0; lia| intros _ H0; lia| ].
    intros _ _ m' MU WM MI' HC' _ y10.
    destruct (wd_keep_above m m' nloc hn 8 ST FW MU WM HL) as [ST' FW'].
    eapply wd_epiA; [exact ST'| exact FW'|]. apply K; [exact MU| exact WM| exact MI'|].
    rewrite MState.Z_to_bv_bv_unsigned in HC'. exact HC'.
  Qed.

   
  Lemma wd_missA : forall (Q : machine_state -> Prop) (m : mem) (nloc : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    wd_frameW m nloc -> mem_inv psegsAS m ->
    evtF psegsAS RNG Q
      (MS (mkR (wz A_WD_RET_ZA) (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) x9 (wz vA) (wz 112) y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 y28 y29 y30 y31)
          F (wz AddrAS.f_dsl_zalloc) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) x9 (wz 0) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 y28 y29 y30 y31)
          F (ret_pc (wz A_WD_RET_HGET)) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q m nloc y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 FW MI K.
    pose proof (@ATOP_lo rc) as AL. pose proof FW as [j0 FR].
    pose proof (wd_frame_n m j0 nloc FR) as NC. rewrite <- (MState.Z_to_bv_bv_unsigned nloc) in NC.
    pose proof (bv_unsigned_in_range 64 nloc) as NR. unfold bv_modulus in NR. change (2 ^ Z.of_N 64) with (2 ^ 64) in NR.
    eapply (wdA_w2 F fc sp vA Q RNG m 0 hn (bv_unsigned nloc) (wz 0)); [lia| lia| lia| lia| exact MI| exact NC
      | exact wd_frng| intros E0; lia| | intros E0; lia| intros E0; lia].
    intros _ y10. eapply wdA_w3. exact K.
  Qed.

   
  Lemma wd_nullA : forall (Q : machine_state -> Prop) (m : mem) (nloc : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    stk psegsAS m lo (sp + -96) -> wd_frameW m nloc ->
    wd_retA Q m 0 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) x9 (wz 0) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 y28 y29 y30 y31)
          F (ret_pc (wz A_WD_RET_ZA)) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q m nloc y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ST FW K.
    pose proof (@ATOP_lo rc) as AL.
    eapply (wdA_w4 F fc sp vA Q RNG m 0 1 (wz 0) (wz 0) (wz 0)); [lia| lia| lia| right; reflexivity| intros E0; lia| | intros E0; lia].
    intros _. apply wdA_r0. eapply wd_epiA; [exact ST| exact FW| exact K].
  Qed.

  

  Lemma wd_choiceA : forall (Q : machine_state -> Prop) (m : mem) (v : vmc) (P : list byte) (q : Z)
      (y1 y5 y6 y7 z10 z11 z12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (forall (m' : mem),
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> VAT psegsAS m' vA (wdA_v5 v) ->
       u8ro psegsAS m' (mv_prog v) P -> shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       evtF psegsAS RNG Q
         (MS (mkR (wz A_WD_RET_DI) (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) (wz q) (wz q) (wz (wdA_lv v P)) (wz 8)
                  (wz (wdA_wb v P)) (wz (wdA_ml v P)) (wz (wdA_st v P)) (wz AddrAS.d___str__43) (wz 112)
                  (wz vA) (wz (wdA_lv v P)) (wz (wdA_wb v P)) (wz (wdA_ml v P)) (wz (wdA_st v P)) x23 (wz SHB)
                  x25 x26 x27 y28 y29 y30 y31)
             F (wz AddrAS.f_deflateInit2_) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) (wz q) z10 z11 z12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WD_U1) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q m v P q y1 y5 y6 y7 z10 z11 z12 y13 y14 y15 y16 y17 y28 y29 y30 y31
           V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS RIMG K.
    pose proof (u8_pre_next vA v P PRE) as PRE1.
    pose proof (u8_pre_next vA _ P PRE1) as PRE2.
    pose proof (u8_pre_next vA _ P PRE2) as PRE3.
    pose proof (u8_pre_next vA _ P PRE3) as PRE4.
     
    eapply (wdA_u1 F fc sp vA Q RNG m v P hn q); try eassumption.
    intros m1 w11 w14 w15 V1 PB1 MI1 SZV1 SZP1 MU1 WM1.
     
    eapply (wdA_u2 F fc sp vA Q RNG m1 (vnx v) P hn q); try eassumption.
    intros m2 u11 u15 V2 PB2 MI2 SZV2 SZP2 MU2 WM2.
     
    pose proof (Z.mod_pos_bound (u8_val (vnx v) P) 8 ltac:(lia)) as BS.
    eapply (wdA_u3 F fc sp vA Q RNG m2 (vnx (vnx v)) P hn q (u8_val (vnx v) P mod 8)); try eassumption.
    intros m3 t11 t14 t15 t16 V3 PB3 MI3 SZV3 SZP3 MU3 WM3.
     
    eapply (wdA_u4 F fc sp vA Q RNG m3 (vnx (vnx (vnx v))) P hn q); try eassumption.
    intros m4 r11 r14 r15 V4 PB4 MI4 SZV4 SZP4 MU4 WM4.
     
    eapply (wdA_u5 F fc sp vA Q RNG m4 (vnx (vnx (vnx (vnx v)))) P hn q); try eassumption.
    intros m5 s10 s11 s12 s13 V5 PB5 MI5 SZV5 SZP5 MU5 WM5.
     
    apply (wdA_c1 F fc sp vA Q RNG m5 q (wdA_lv v P) (wdA_wb v P) (wdA_ml v P) (wdA_st v P)).
    apply K; try assumption.
    - eapply munch_trans; [exact MU1|]. eapply munch_trans; [exact MU2|]. eapply munch_trans; [exact MU3|].
      eapply munch_trans; [exact MU4| exact MU5].
    - eapply wmono_trans; [exact WM1|]. eapply wmono_trans; [exact WM2|]. eapply wmono_trans; [exact WM3|].
      eapply wmono_trans; [exact WM4| exact WM5].
  Qed.

   
  Lemma wd_rcbadA : forall (Q : machine_state -> Prop) (m : mem) (q wb : Z) (r nloc : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y21 y22 y28 y29 y30 y31 : word),
    bv_unsigned r <> 0 ->
    stk psegsAS m lo (sp + -96) -> wd_frameW m nloc ->
    wd_retA Q m 0 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) (wz q) y10 y11 y12 y13 y14 y15 y16 y17
               (wz vA) y19 (wz wb) y21 y22 r (wz SHB) x25 x26 x27 y28 y29 y30 y31)
          F (ret_pc (wz A_WD_RET_NOTE)) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q m q wb r nloc y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y21 y22 y28 y29 y30 y31 RN ST FW K.
    pose proof (bv_unsigned_in_range 64 r) as RR. unfold bv_modulus in RR. change (2 ^ Z.of_N 64) with (2 ^ 64) in RR.
    rewrite <- (MState.Z_to_bv_bv_unsigned r).
    eapply (wdA_c3 F fc sp vA Q RNG m q wb (bv_unsigned r)); [lia| intros E0; lia|].
    intros _. apply wdA_r0. eapply wd_epiA; [exact ST| exact FW| exact K].
  Qed.

   
  Lemma wd_putA : forall (Q : machine_state -> Prop) (m : mem) (q wb : Z)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y21 y22 y28 y29 y30 y31 : word),
    evtF psegsAS RNG Q
      (MS (mkR (wz A_WD_RET_HPUT) (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) (wz q) (wz vA) (wz 3) (wz q) (wz (wb + 64))
               y14 y15 y16 y17 (wz vA) (wz (wb + 64)) (wz wb) y21 y22 (wz 0) (wz SHB) x25 x26 x27 y28 y29 y30 y31)
          F (wz AddrAS.f_dsl_hput) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) (wz q) y10 y11 y12 y13 y14 y15 y16 y17
               (wz vA) y19 (wz wb) y21 y22 (wz 0) (wz SHB) x25 x26 x27 y28 y29 y30 y31)
          F (ret_pc (wz A_WD_RET_NOTE)) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q m q wb y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y21 y22 y28 y29 y30 y31 K.
    eapply (wdA_c3 F fc sp vA Q RNG m q wb 0); [lia| intros _; exact K| intros E0; lia].
  Qed.

   
  Lemma wd_put0A : forall (Q : machine_state -> Prop) (m : mem) (q n : Z) (nloc : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y28 y29 y30 y31 : word),
    hn = 0 ->
    stk psegsAS m lo (sp + -96) -> wd_frameW m nloc -> mem_inv psegsAS m ->
    wd_retA Q m q y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) (wz q) y10 y11 y12 y13 y14 y15 y16 y17
               (wz vA) (wz n) y20 y21 y22 y23 (wz SHB) x25 x26 x27 y28 y29 y30 y31)
          F (ret_pc (wz A_WD_RET_HPUT)) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q m q n nloc y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y28 y29 y30 y31 H0 ST FW MI K.
    pose proof (@ATOP_lo rc) as AL.
    eapply (wdA_c4 F fc sp vA Q RNG m hn n (wz 0)); [unfold zu64 in Hhn; lia| lia| lia| exact MI| intros HN; lia| | intros HN; lia].
    intros _. eapply wd_epiA; [exact ST| exact FW| exact K].
  Qed.

   
  Lemma wd_putNA : forall (Q : machine_state -> Prop) (m : mem) (q n : Z) (nloc hv : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y28 y29 y30 y31 : word),
    hn <> 0 -> sp <= hn -> hn + 8 <= 2 ^ 47 ->
    rw_cells psegsAS m hn [C8 hv] -> u8ro psegsAS m (Z.shiftr hn 3 + SHB) [Z_to_bv 8 0] ->
    rng RNG hn 8 -> rng RNG (Z.shiftr hn 3 + SHB) 1 ->
    stk psegsAS m lo (sp + -96) -> wd_frameW m nloc -> mem_inv psegsAS m ->
    (forall (m' : mem),
       munch [(hn, hn + 8)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rw_cells psegsAS m' hn [C8 (wz n)] ->
       wd_retA Q m' q y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) (wz q) y10 y11 y12 y13 y14 y15 y16 y17
               (wz vA) (wz n) y20 y21 y22 y23 (wz SHB) x25 x26 x27 y28 y29 y30 y31)
          F (ret_pc (wz A_WD_RET_HPUT)) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q m q n nloc hv y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y28 y29 y30 y31
           HN HL HH HC HS RH RS ST FW MI K.
    pose proof (@ATOP_lo rc) as AL.
    assert (SHL : Z.shiftr hn 3 + SHB + 1 <= sp - 96).
    { unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    eapply (wdA_c4 F fc sp vA Q RNG m hn n hv); [unfold zu64 in Hhn; lia| lia| lia| exact MI
      | intros _; exact (conj HL (conj HH (conj HC (conj HS (conj RH (conj RS SHL))))))| intros H0; lia| ].
    intros _ m' MU WM MI' HC' w10.
    destruct (wd_keep_above m m' nloc hn 8 ST FW MU WM HL) as [ST' FW'].
    eapply wd_epiA; [exact ST'| exact FW'|]. apply K; assumption.
  Qed.

  

  Lemma wd_hooksA : forall (Q : machine_state -> Prop) (m : mem) (q : Z) (z64 z24 j64 j72 j80 : list byte)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    0 < q -> q mod 8 = 0 ->
     
    (AddrAS.img_hi <= q /\ q + 112 <= 2147446784) \/ (17594333495296 <= q /\ q + 112 <= ATOP) ->
    rw_cells psegsAS m q [CB 64 z64; CB 8 j64; CB 8 j72; CB 8 j80; CB 24 z24] -> shz0 psegsAS m q 112 ->
    rw_cells psegsAS m AddrAS.d_fa_ready [C1 (Z_to_bv 8 1)] -> mem_inv psegsAS m ->
    rng RNG q 112 -> rng RNG (shadow_of q) 14 -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (forall (m' : mem) (z10 z11 z12 : word),
       munch [(q + 64, q + 88)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' q [CB 64 z64; C8 (wz AddrAS.f_fa_zalloc_hook); C8 (wz AddrAS.f_fa_zfree_hook); C8 (wz 0); CB 24 z24] ->
       evtF psegsAS RNG Q
         (MS (mkR y1 (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) (wz q) z10 z11 z12 y13 y14 y15 y16 y17
                  (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 y28 y29 y30 y31)
             F (wz A_WD_U1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp + -96)) x3 x4 y5 y6 y7 (wz hn) x9 (wz q) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 y28 y29 y30 y31)
          F (ret_pc (wz A_WD_RET_ZA)) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q m q z64 z24 j64 j72 j80 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
           Q0 Q8 QB CQ SZQ FAR MI RQ RQS RIMG K.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    change [CB 64 z64; CB 8 j64; CB 8 j72; CB 8 j80; CB 24 z24]
      with ([CB 64 z64] ++ [CB 8 j64; CB 8 j72; CB 8 j80] ++ [CB 24 z24]) in CQ.
    apply ABytes.rw_cells_app in CQ as [C64 CQ]. apply ABytes.rw_cells_app in CQ as [CMID C24].
    cbn [cells_size csize Nat.add] in CMID, C24.
    replace (q + Z.of_nat 64) with (q + 64) in CMID, C24 by lia.
    change [CB 8 j64; CB 8 j72; CB 8 j80] with ([CB 8 j64] ++ [CB 8 j72] ++ [CB 8 j80]) in CMID.
    apply ABytes.rw_cells_app in CMID as [M1 CMID]. apply ABytes.rw_cells_app in CMID as [M2 M3].
    cbn [cells_size csize Nat.add] in M2, M3.
    destruct (ABytes.c8_of_CB m _ _ M1) as (w64 & W64 & _).
    destruct (ABytes.c8_of_CB m _ _ M2) as (w72 & W72 & _).
    destruct (ABytes.c8_of_CB m _ _ M3) as (w80 & W80 & _).
    assert (CW : rw_cells psegsAS m (q + 64) [C8 w64; C8 w72; C8 w80]).
    { change [C8 w64; C8 w72; C8 w80] with ([C8 w64] ++ [C8 w72] ++ [C8 w80]).
      apply ABytes.rw_cells_app. split; [exact W64|]. apply ABytes.rw_cells_app. cbn [cells_size csize Nat.add].
      split; [exact W72| exact W80]. }
    assert (SH : forall k, 0 <= k -> k + 1 <= 112 -> u8ro psegsAS m (Z.shiftr (q + k) 3 + SHB) [Z_to_bv 8 0]).
    { intros k K0 K1. apply wd_shz0_one.
      eapply (ShadowKitA.shz0_sub psegsAS m q 112); [lia| lia| lia| lia| destruct QB; lia| exact SZQ]. }
    eapply (wdA_w4 F fc sp vA Q RNG m q 1 w64 w72 w80); [lia| lia| lia| right; reflexivity| | intros E0; lia| ].
    - intros _.
      split; [destruct QB; lia|]. split; [destruct QB; lia|].
      split. { unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
               destruct QB as [QB|QB]; [right| left]; Z.div_mod_to_equations; lia. }
      split; [exact MI|]. split; [exact (proj1 FAR)|]. split; [exact CW|].
      split; [exact (SH 64 ltac:(lia) ltac:(lia))|]. split; [exact (SH 72 ltac:(lia) ltac:(lia))|].
      split; [exact (SH 80 ltac:(lia) ltac:(lia))|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RQ| lia| lia]|].
      split; [exact RQS| exact RIMG].
    - intros _ m' MU WM MI' CW' z10 z11 z12.
      replace (hookA 1 AddrAS.f_fa_zalloc_hook) with AddrAS.f_fa_zalloc_hook in CW' by reflexivity.
      replace (hookA 1 AddrAS.f_fa_zfree_hook) with AddrAS.f_fa_zfree_hook in CW' by reflexivity.
      apply K; [exact MU| exact WM| exact MI'|].
      change [CB 64 z64; C8 (wz AddrAS.f_fa_zalloc_hook); C8 (wz AddrAS.f_fa_zfree_hook); C8 (wz 0); CB 24 z24]
        with ([CB 64 z64] ++ [C8 (wz AddrAS.f_fa_zalloc_hook); C8 (wz AddrAS.f_fa_zfree_hook); C8 (wz 0)] ++ [CB 24 z24]).
      apply ABytes.rw_cells_app. split.
      + eapply rw_cells_transport; [exact C64| exact MU| exact WM|]. cbn [cells_size csize Nat.add disjoint_from].
        split; [lia| exact I].
      + apply ABytes.rw_cells_app. cbn [cells_size csize Nat.add].
        replace (q + Z.of_nat 64) with (q + 64) by lia. split; [exact CW'|].
        eapply rw_cells_transport; [exact C24| exact MU| exact WM|]. cbn [cells_size csize Nat.add disjoint_from].
        split; [lia| exact I].
  Qed.
End WantDefW.

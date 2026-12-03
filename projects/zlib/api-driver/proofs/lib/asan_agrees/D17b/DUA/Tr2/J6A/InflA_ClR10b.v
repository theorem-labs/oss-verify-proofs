(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver world, the hard NU chain: HNE-2 A7's NU forms out (cle_ok / icl_end lose NUv and bits < 8; LENH is arm_stmtA_L7 LEN_, InflA_LenWa edition 3) *)
(*                    driver (unpadded) world, second mechanical pass: 0 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_ClR10b.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*                      , zlib 1.4 (minigzip ASan): CODELENS over the relation, part 10b: DISTS built, and the loop's
   whole end from iclE at icl_E against J6U's cd_after.
   - cle_ok: ret := 0, mode := LEN_ (InflA_Cl7a.icl_dists_ok); with flush = Z_TREES the leave (InflA_Cl8a's
     ia_leave_trees: arm_postA's ALeave), else LEN_'s entry, then LEN_'s arm through the Section hypothesis LENH.
     At 1.4 the DISTS-built path does not reload t2, so LENH is LEN_'s arm from ENTRYA_L7 (InflA_LenWa: ENTRYA_L without
     t2); LEN_ and LEN read t2 only after writing it.
   - icl_end: cd_after's six ends (cle_noeob, cle_lens + cle_lensbad / cle_dists + cle_distsbad / cle_ok); pinvc at the
     loop's end gives the calls' bounds (cdA), ret = 0 and LEN_'s pinvc (J6U InfcClPinvU.cl_pinvc).
   The 1.3.1 text was        's (          ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Callee6i InfcClPinvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflA_ClS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflDisp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Lb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require Import InflA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR9a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR10a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Ok.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Variable HPv : (word -> option byte) -> Prop.
  Hypothesis HPmf : forall put0 put1 M M', HPv M -> MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= ca_NO v ->
                    HPv M'.
  Hypothesis ITC : itcall_ia v HPv RNG.
  Hypothesis LENH : arm_stmtA_L7 LEN_.   (*            1.4: LEN_'s arm from ENTRYA_L7 (t2 not reloaded) *)
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  Local Ltac wo :=
    repeat (apply cell_write_other; [| lia | zg | lia | rewrite ?length_Z_to_le_bytes'; zg
                                    | rewrite ?length_Z_to_le_bytes'; zg]);
    first [assumption | apply cell_write_same; [lia | zg]].
  Local Ltac open_lr HL :=
    destruct HL as (HM & HP & MF & HX & RG & KP & L2 & L8 & L9 & L18 & L21 & L25 & L24 & L3 & L4 & L22 & L26 & L27
                    & L20 & L19 & C112 & C504 & C488x & Hm & Hge & HD & Hret0);
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin);
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin;
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI);
    pose proof (ia_fpF v RNG FP C) as FpF; pose proof (ia_fpS v RNG FP) as FpS;
    pose proof (ia_fpSs v RNG FP C) as FpSs; pose proof (ia_fpZ v RNG FP) as FpZ; pose proof (ia_fpZs v RNG FP C) as FpZs;
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _);
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).

  (** res_frameN with put's bound: MFRAMEA0 to some put inside the output *)
  Lemma resN_mf0 : forall (w : iw) (M : word -> option byte) (res : ares unit) (M' : word -> option byte),
    res_frameN v w M res M' -> res_put_le NO res -> exists p, MFRAMEA0 v (ir_put (w_r w)) p M M' /\ p <= NO.
  Proof using.
    intros w M res M' H P. destruct res as [u w'|w'|rc w']; cbn [res_frameN res_put_le] in H, P;
      exists (ir_put (w_r w')); split; [exact H | exact P | exact H | exact P | exact H | exact P].
  Qed.

  Lemma icl_LEN_eq : icl_LEN_ = pca_arm LEN_.
  Proof. vm_compute. reflexivity. Qed.

  (** DISTS built: LEN_'s arm, or the Z_TREES leave *)
  Lemma cle_ok : forall (w0 : iw) (M0 : word -> option byte) (s s2 : inflate_state) (c : icall) (r : iregs)
                        (R : bvmap 5 word) (M : word -> option byte),
    lrA v HPv w0 M0 s s2 c r R M -> getr R 10 = zw 0 ->
    is_wrap s2 = is_wrap s -> is_wbits s2 = is_wbits s -> is_flags s2 = is_flags s -> is_havedict s2 = is_havedict s ->
    same_blocksA s s2 ->
    pinvc NI NO WN TOT0 (mkW (iset_mode s2 LEN_) c (irset_ret (irset_ret r 0) 0)) ->
    res_put_le NO (cdC_res (ca_flush v) s2 c (irset_ret r 0) 0) ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw icl_DR) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w0 M0 (cdC_res (ca_flush v) s2 c (irset_ret r 0) 0) R' M' pc' /\ HPv M'.
  Proof using C FP HPmf LENH.
    intros w0 M0 s s2 c r R M HL H10 Ew Eb Ef Eh SB PL PB.
    open_lr HL.
    pose proof (ia_fs v _ _ 416 _ HM ltac:(unfold ia_fslots; ia_inl)) as C432.
    pose proof (cell_mod s6a_segs _ (FA + 416) 8 _ (ca_FK v mod 2 ^ 64) C432
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C432'.
    assert (Hfk : 0 <= ca_FK v mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    pose proof (ia_fs v _ _ 408 _ HM ltac:(unfold ia_fslots; ia_inl)) as C424.
    pose proof (ia_fs v _ _ 456 _ HM ltac:(unfold ia_fslots; ia_inl)) as C440.
    pose proof (ia_fs v _ _ 464 _ HM ltac:(unfold ia_fslots; ia_inl)) as C472.
    pose proof (ia_fs v _ _ 480 _ HM ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (ia_fs v _ _ 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C456.
    rewrite ShadowSym.shadow_of_div in C456.
    pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488. unfold BAD in C488.
    pose proof (ia_fs v _ _ 232 _ HM ltac:(unfold ia_fslots; ia_inl)) as C232.
    pose proof (la_nextc _ _ _ HM) as C496. cbn [w_r] in C496.
    assert (W296 : forall y : word, FA + 288 <= bv_unsigned y < FA + 296 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    assert (WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    pose proof (ia_flush v C) as Hfl.
    pose proof (icl_dists_ok M R FA S (ir_left r) (ca_FK v mod 2 ^ 64)) as W. iaA_feedq W.
    specialize (W (ca_flush v) (I0 + ir_next r)). iaA_feedq W.
    destruct W as (R1 & MS1 & R1_10 & R1_1 & R1_29 & R1_28 & R1_31 & R1_26 & R1_30 & FR1).
    rewrite zw_mod in R1_10.   (* InflCtx6a r7: a0 = FK, LFIXA / LFIXLA's last conjunct *)
    lazymatch type of MS1 with mstepsF _ _ _ (mkst _ _ ?Mx _) => set (M1 := Mx) in * end.
    set (wL := mkW (iset_mode s2 LEN_) c (irset_ret (irset_ret r 0) 0)).
    (* LEN_'s state over the two stores *)
    pose proof (lmemA_ret v C (mkW s2 c r) (irset_ret (irset_ret r 0) 0) M 0 HM eq_refl eq_refl eq_refl Rput
                  eq_refl) as HMa.
    cbn [wset_r] in HMa.
    pose proof (lmemA_upd_mode v (mkW s2 c (irset_ret (irset_ret r 0) 0)) _ LEN_ C HMa Rput) as HMb.
    assert (HML : LMEMA v wL M1) by exact HMb.
    assert (MF1 : MFRAMEA0 v (ir_put r) (ir_put r) M M1).
    { unfold M1.
      apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_F v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; zg]. }
    pose proof (HPmf _ _ _ _ HP MF1 ltac:(lia) ltac:(lia)) as HP1.
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X. destruct X as (_ & _ & _ & _ & _ & _ & Xmsg & _).
    assert (HXL : LXA v wL).
    { apply (LXA_chg v s c r _ _ _ HX).
      - rewrite Hm. unfold CODELENS, HEAD. lia.
      - rewrite Hm. unfold CODELENS, BAD. lia.
      - exact Ew.
      - exact Eb.
      - exact Ef.
      - exact Eh.
      - cbn [is_mode iset_mode]. unfold live_modeA, LEN_, SYNC. lia.
      - cbn [is_mode iset_mode]. unfold bk_okA, LEN_, LENEXT, DIST. split; intros X; discriminate X.
      - cbn [is_mode iset_mode]. unfold LEN_, FLAGS. lia.
      - reflexivity.
      - cbn [ir_ret irset_ret]. lia.
      - exact Xmsg. }
    destruct KP as (K1 & K2 & K3 & K4 & K5 & K6).
    assert (MFA : MFRAMEA v (ir_put (w_r w0)) (ir_put (w_r wL)) M0 M1).
    { unfold wL. cbn [w_r ir_put irset_ret]. rewrite <- K1. exact (mfA_trans v _ _ _ _ _ _ MF (MFRAMEA_of0 v _ _ _ _ MF1)). }
    assert (SBL : same_blocksA (w_s w0) (w_s wL)).
    { apply (sbA_trans _ s); [exact K6|]. apply (sbA_trans _ s2); [exact SB | split; [reflexivity | split; reflexivity]]. }
    assert (C488L : cell s6a_segs M1 (FA + 488) 8 (Z.shiftr (S + 108) 3)) by (unfold M1; wo).
    assert (K26 : getr R1 26 = zw (I0 + ir_next (w_r wL))) by exact R1_26.
    assert (K29 : getr R1 29 = zw (ir_left (w_r wL))) by exact R1_29.
    assert (K27 : getr R1 27 = zw (ir_have (w_r wL))) by (iaA_keepr; exact L27).
    assert (K20 : getr R1 20 = zw (ir_hold (w_r wL))) by (iaA_keepr; exact L20).
    assert (K19 : getr R1 19 = zw (ir_bits (w_r wL))) by (iaA_keepr; exact L19).
    rewrite <- ShadowSym.shadow_of_div in R1_30.
    unfold cdC_res in PB |- *. replace (negb (0 =? 0)) with false in PB |- * by reflexivity. cbv iota in PB |- *.
    revert PB. destruct (Z.eqb_spec (ca_flush v) Z_TREES) as [E6|N6]; intros PB.
    - (* Z_TREES: the leave *)
      replace (if ca_flush v =? 6 then icl_VT else icl_LEN_) with icl_VT in MS1
        by (rewrite E6; reflexivity).
      pose proof (la_sh _ _ _ HML) as (Zs1 & Zz1 & _).
      pose proof (ia_fs v _ _ 360 _ HML ltac:(unfold ia_fslots; ia_inl)) as C368.
      rewrite ShadowSym.shadow_of_div in C368.
      pose proof (ia_fs v _ _ 456 _ HML ltac:(unfold ia_fslots; ia_inl)) as C440L.
      assert (C296 : cell s6a_segs M1 (FA + 288) 8 0) by (unfold M1; wo).
      pose proof (ia_leave_trees M1 R1 FA S ZP 0) as W. iaA_feedq W.
      destruct W as (R2 & MS2 & R2_23 & FR2).
      exists R2, M1, pca_leave. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
      split; [| exact HP1].
      cbn [arm_postA]. split; [reflexivity|]. split; [| exact MFA].
      split; [exact (LMEMAN_of v _ _ HML)|]. split; [exact HXL|]. split; [exact SBL|].
      cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA].
      split; [iaA_keepr; repeat split; assumption|].
      split; [iaA_keepr; repeat split; assumption|].
      exact R2_23.
    - (* LEN_'s arm *)
      replace (if ca_flush v =? 6 then icl_VT else icl_LEN_) with (pca_arm LEN_) in MS1
        by (replace (ca_flush v =? 6) with false by (symmetry; apply Z.eqb_neq; exact N6);
            first [exact icl_LEN_eq | symmetry; exact icl_LEN_eq]).
      assert (HE : ENTRYA_L7 v wL R1 M1).
      { split; [exact HML|]. split; [exact HXL|].
        split; [unfold LFIXA7; iaA_keepr; repeat split; assumption|].
        split; [unfold LVARSA; cbv zeta; repeat split; assumption | exact C488L]. }
      destruct (LENH v RNG wL R1 M1 C FP eq_refl HE PL) as (R2 & M2 & pc2 & MS2 & POST & FRN).
      rewrite (disp_LEN_ (ca_flush v) wL eq_refl) in POST, FRN.
      destruct (resN_mf0 wL M1 _ M2 FRN PB) as (p & MF2 & Hp).
      exists R2, M2, pc2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
      split; [exact (arm_postA_chain v w0 wL M0 M1 _ R2 M2 pc2 SBL MFA POST)|].
      exact (HPmf _ _ _ _ HP (mfa0_trans2 v _ _ _ _ _ _ MF1 MF2) ltac:(lia) Hp).
  Qed.

  (** the loop's whole end *)
  Lemma icl_end : forall (w0 : iw) (M0 : word -> option byte) (s : inflate_state) (c : icall) (r : iregs)
                         (R : bvmap 5 word) (M : word -> option byte),
    iclE v w0 M0 (mkW s c r) R M -> HPv M0 -> pinvc NI NO WN TOT0 (mkW s c r) ->
    res_put_le NO (cd_after (ca_flush v) s c r) ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw icl_E) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w0 M0 (cd_after (ca_flush v) s c r) R' M' pc' /\ HPv M'.
  Proof using C FP HPmf ITC LENH.
    intros w0 M0 s c r R M HE HP0 PI PB.
    pose proof HE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hm & _ & Hge).
    cbn [w_s] in Hm, Hge.
    destruct (cdA_of_pinv _ _ _ _ s c r PI Hm Hge) as (HD & Hret0).
    unfold cd_after in PB |- *.
    destruct (Z.eq_dec (arr_get (is_lens s) 256) 0) as [E0|E0].
    - replace (arr_get (is_lens s) 256 =? 0) with true in PB |- * by (symmetry; apply Z.eqb_eq; exact E0).
      cbv iota in PB |- *.
      destruct (cle_noeob v C RNG FP HPv HPmf w0 M0 s c r R M HE HP0 E0) as (R' & M' & MS & POST & HP).
      exists R', M', (pca_arm BAD). split; [exact MS|]. split; [exact POST | exact HP].
    - replace (arr_get (is_lens s) 256 =? 0) with false in PB |- * by (symmetry; apply Z.eqb_neq; exact E0).
      cbv iota in PB |- *.
      destruct (cle_lens v C RNG FP HPv HPmf ITC w0 M0 s c r R M HE HP0 HD Hret0 E0)
        as (R1 & M1 & MS1 & HL & R1_10 & Hret1 & Htab & Lt & Lw & ABt).
      unfold cdB_res in PB |- *.
      destruct (Z.eq_dec (Callee6i.it_ret (cd_call1 s)) 0) as [Z1|Z1].
      + rewrite Z1 in PB |- *. replace (negb (0 =? 0)) with false in PB |- * by reflexivity. cbv iota in PB |- *.
        destruct (cle_dists v C RNG FP HPv HPmf ITC w0 M0 s c r R1 M1 (cd_call1 s) HL
                    ltac:(rewrite R1_10, Z1; reflexivity) (Htab Z1) Lt Lw ABt)
          as (R2 & M2 & MS2 & HL2 & R2_10 & Hret2).
        assert (SB2 : same_blocksA s (cd_S2 (cd_S1 s (cd_call1 s)) (cd_call2 (cd_S1 s (cd_call1 s)))))
          by (split; [reflexivity | split; reflexivity]).
        destruct (Z.eq_dec (Callee6i.it_ret (cd_call2 (cd_S1 s (cd_call1 s)))) 0) as [Z2|Z2].
        * rewrite Z2 in PB |- *.
          pose proof (InfcClPinvU.cl_pinvc _ _ _ _ s c r PI Hm Hge Hret0 E0 Z1 Z2) as PL.
          destruct (cle_ok w0 M0 s _ c r R2 M2 HL2
                      ltac:(rewrite R2_10, Z2; reflexivity) eq_refl eq_refl eq_refl eq_refl
                      SB2 PL PB) as (R3 & M3 & pc3 & MS3 & POST & HP3).
          exists R3, M3, pc3.
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
          split; [exact POST | exact HP3].
        * unfold cdC_res. replace (negb (Callee6i.it_ret (cd_call2 (cd_S1 s (cd_call1 s))) =? 0)) with true
            by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Z2).
          cbv iota.
          destruct (cle_distsbad v C RNG FP HPv HPmf w0 M0 s _ c r R2 M2 _ HL2 R2_10 ltac:(lia) eq_refl eq_refl eq_refl
                      eq_refl SB2) as (R3 & M3 & MS3 & POST & HP3).
          exists R3, M3, (pca_arm BAD).
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
          split; [exact POST | exact HP3].
      + replace (negb (Callee6i.it_ret (cd_call1 s) =? 0)) with true
          by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Z1).
        cbv iota.
        destruct (cle_lensbad v C RNG FP HPv HPmf w0 M0 s c r R1 M1 (cd_call1 s) HL R1_10 ltac:(lia))
          as (R2 & M2 & MS2 & POST & HP2).
        exists R2, M2, (pca_arm BAD). split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
        split; [exact POST | exact HP2].
  Qed.
End Ok.
End FXG.

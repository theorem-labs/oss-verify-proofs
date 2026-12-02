(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                  , after build a3d: the driver's J6U lenlens_codelens_pinvc takes the bounds HI HO (a3d l.62) (1) *)
(*                    driver (unpadded) world, mechanical part: ivar_ref -> ivar_16 (2) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LlR5a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate() G4, LENLENS over the relation, part 5 (       ,           ): CODES's two ends and LENLENS's arm.
   - ll_bad: CODES not built: ret, "invalid code lengths set", mode = BAD, the dispatch head, BAD's arm (bad_head).
   - ll_ok: CODES built: have := 0, ret := 0, mode := CODELENS, into CODELENS's entry with ENTRYA_W and pinvc
     (J6U's lenlens_codelens_pinvc).
   - arm_LENLENS_X: LENLENS's arm from LMEMAn, LXA, LFIXA, the locals and pinvc (the dispatch's ENTRYA, and TABLE's
     fall-through), against J6U's arm_LENLENS_run / _leave and ll_after; CODELENS's arm is InflA_ClR11a.arm_CODELENS_W.
     arm_LENLENS_H: arm_stmtA_H LENLENS HP. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InfcLoop.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Callee6i InfcLlU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflA_ClS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlR2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlR4a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma disp_LENLENS : forall flush w, is_mode (w_s w) = LENLENS ->
  dispatch ivar_16 flush w = arm_LENLENS ivar_16 flush w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.

(* `t = ll_call s` used at type `t = inflate_table ..` made ll_ok's Qed hang (the kernel unfolded inflate_table on
   the symbolic lens); E0 puts ll_call on the expected side, and ll_ok's Qed now takes 0.14 s. *)
Lemma ll_call_it : forall s t, t = ll_call s ->
  inflate_table CODES (is_lens s) 0 19 (is_codes s) 0 7 (is_work s)
  = (Callee6i.it_ret t, Callee6i.it_tbl t, Callee6i.it_table t, Callee6i.it_bits t, Callee6i.it_work t).
Proof.
  intros s t Et.
  assert (E0 : ll_call s = inflate_table CODES (is_lens s) 0 19 (is_codes s) 0 7 (is_work s))
    by (unfold ll_call; reflexivity).
  rewrite <- E0, <- Et. exact (it_eta t).
Qed.

Lemma ll_ok_pinvc : forall NI NO WN TOT0 s c r t, 0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 ->
  pinvc NI NO WN TOT0 (mkW s c r) -> is_mode s = LENLENS -> is_have s = 19 -> Callee6i.it_ret t = 0 ->
  t = ll_call s -> pinvc NI NO WN TOT0 (mkW (iset_mode (iset_have (ll_S1 s t) 0) CODELENS) c (irset_ret r 0)).
Proof.
  intros NI NO WN TOT0 s c r t HI HO PI Hm H19 Hret Et.
  (* 1.4: J6U's lemma no longer takes the two bounds *)
  exact (lenlens_codelens_pinvc NI NO WN TOT0 HI HO s c r _ _ _ _ _ PI Hm H19 (ll_call_it s t Et) Hret).
Qed.

Section Ends.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Variable HPv : (word -> option byte) -> Prop.
  Hypothesis HPmf : forall put0 put1 M M', HPv M -> MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= ca_NO v ->
                    HPv M'.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  Local Ltac wo :=
    repeat (apply cell_write_other; [| lia | zg | lia | rewrite ?length_Z_to_le_bytes'; zg
                                    | rewrite ?length_Z_to_le_bytes'; zg]);
    first [assumption | apply cell_write_same; [lia | zg]].
  (* zlib 1.4 (                 ): lcr carries LMEMAN (llmem), opened here at a stale next n0 (rn); the callee-saved
     registers s6 = left (L22), s10 = next (L21n), s7 = have's shadow byte (L21); the returns reload t5 / t6 from
     frames 448 / 464 *)
  (*                speed edit (proof only): the old open_lcr (2.4 s u in one sentence) as two sentences open_lcr1 /
     open_lcr2, same tactics in the same order; open_lcr2 gets the memory hypothesis HM that open_lcr1 introduces *)
  Local Ltac open_lcr1 HL :=
    destruct HL as (HMn & HP & MF & HX & RG & KP & L2 & L8 & L9 & L18 & L25 & L23 & L20 & L3 & L4 & L26 & L19 & L24
                    & L22 & L21n & L21 & L10 & C504 & Hm & H19 & PI & Hret);
    let HMo := fresh "HMo" in
    pose proof HMn as HMo; unfold llmem, LMEMAN in HMo; destruct HMo as (n0 & HM); cbn [wset_r w_r] in HM;
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin);
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin;
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI);
    pose proof (ia_fpF v RNG FP C) as FpF; pose proof (ia_fpS v RNG FP) as FpS;
    pose proof (ia_fpSs v RNG FP C) as FpSs; pose proof (ia_fpZ v RNG FP) as FpZ; pose proof (ia_fpZs v RNG FP C) as FpZs;
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _);
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
  Local Ltac open_lcr2 Mx HM :=
    pose proof (ia_fs v _ _ 416 _ HM ltac:(unfold ia_fslots; ia_inl)) as C432;
    pose proof (cell_mod s6a_segs _ (FA + 416) 8 _ (ca_FK v mod 2 ^ 64) C432
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C432';
    assert (Hfk : 0 <= ca_FK v mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia);
    pose proof (ia_fs v _ _ 408 _ HM ltac:(unfold ia_fslots; ia_inl)) as C424;
    pose proof (ia_fs v _ _ 480 _ HM ltac:(unfold ia_fslots; ia_inl)) as C480;
    pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488; unfold BAD in C488;
    pose proof (ia_fs v _ _ 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C448; rewrite ShadowSym.shadow_of_div in C448;
    pose proof (ia_fs v _ _ 464 _ HM ltac:(unfold ia_fslots; ia_inl)) as C464;
    assert (W296 : forall y : word, FA + 288 <= bv_unsigned y < FA + 296 -> Mx y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia);
    assert (W496 : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> Mx y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia);
    assert (WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> Mx y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).

  (** CODES not built *)
  Lemma ll_bad : forall (w0 : iw) (M0 : word -> option byte) (s2 : inflate_state) (c : icall) (r : iregs)
                        (t : Z * arr * Z * Z * arr) (R : bvmap 5 word) (M : word -> option byte),
    lcr v HPv w0 M0 s2 c r t R M -> (Callee6i.it_ret t = 1 \/ Callee6i.it_ret t = -1) ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw icd_R) M s6a_rom) (mkst R' (zw (pca_arm BAD)) M' s6a_rom)
      /\ arm_postA v w0 M0 (ARun tt (mkW (iset_mode (ll_S1 s2 t) BAD) (icset_msg c MSG_invalid_code_lengths_set)
                                         (irset_ret r (Callee6i.it_ret t)))) R' M' (pca_arm BAD)
      /\ HPv M'.
  Proof using C FP HPmf.
    intros w0 M0 s2 c r t R M HL Hret1. open_lcr1 HL. open_lcr2 M HM.
    assert (Hputn : 0 <= ir_put (irset_next r n0) <= NO) by exact Rput.
    pose proof (ia_fs v _ _ 224 _ HM ltac:(unfold ia_fslots; ia_inl)) as C224.
    pose proof (ia_fs v _ _ 456 _ HM ltac:(unfold ia_fslots; ia_inl)) as C440.
    assert (WZ : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M y <> None)
      by (intros y Hy; apply (la_map_Z _ _ _ HM); lia).
    assert (R10 : getr R 10 = zw (Callee6i.it_ret t mod 2 ^ 64)) by (rewrite zw_mod; exact L10).
    assert (Hrt : 0 <= Callee6i.it_ret t mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    assert (Hrt0 : Callee6i.it_ret t mod 2 ^ 64 <> 0).
    { destruct Hret1 as [E|E]; rewrite E;
        [change (1 mod 2 ^ 64) with 1 | change ((-1) mod 2 ^ 64) with 18446744073709551615]; lia. }
    (* 1.4: the walk's premises fed by search (InflA_Ll4a's Section Ret generalizes only what each walk uses) *)
    pose proof (icd_bad M R FA S ZP (ir_left r) (I0 + ir_next r) (ca_FK v mod 2 ^ 64)) as W. iaA_feed W.
    specialize (W (Callee6i.it_ret t mod 2 ^ 64)). iaA_feed W.
    destruct W as (R1 & MS1 & R1_10 & R1_1 & R1_28 & R1_31 & R1_7 & R1_29 & R1_30 & FR1).
    (* InflCtx6a r7: the bad path's reload of frame 432 gives a0 = FK *)
    assert (R1_10' : getr R1 10 = zw (ca_FK v)) by (rewrite R1_10; f_equal; apply Z.mod_small; pose proof (ia_FK v C); lia).
    assert (R1_30s : getr R1 30 = zw (shadow_of (S + 8))) by (rewrite R1_30, ShadowSym.shadow_of_div; reflexivity).
    (* ret to frame 288, then next back to frame 496 (LMEMAN -> LMEMA), then the message and the mode *)
    pose proof (lmemA_ret v C (mkW (ll_S1 s2 t) c (irset_next r n0)) (irset_ret (irset_next r n0) (Callee6i.it_ret t)) M
                  (Callee6i.it_ret t mod 2 ^ 64) HM eq_refl eq_refl eq_refl Hputn
                  ltac:(rewrite Z.mod_mod by lia; reflexivity)) as HM0.
    cbn [wset_r] in HM0.
    pose proof (lmemA_next v (mkW (ll_S1 s2 t) c (irset_ret (irset_next r n0) (Callee6i.it_ret t)))
                  (irset_ret r (Callee6i.it_ret t)) _ C HM0 eq_refl eq_refl eq_refl Hputn) as HM1.
    cbn [wset_r] in HM1.
    pose proof (lmemA_msg v (mkW (ll_S1 s2 t) c (irset_ret r (Callee6i.it_ret t))) _ MSG_invalid_code_lengths_set
                  AddrA.d_inflate____str__9 C HM1 Rput ltac:(right; vm_compute; left; reflexivity)) as HM2.
    cbn [wset_c w_s w_c w_r] in HM2.
    pose proof (lmemA_upd_mode v (mkW (ll_S1 s2 t) (icset_msg c MSG_invalid_code_lengths_set)
                                      (irset_ret r (Callee6i.it_ret t))) _ BAD C HM2 Rput) as HM3.
    cbn [wset_s w_s w_c w_r] in HM3.
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X. destruct X as (_ & _ & _ & _ & _ & _ & Xmsg & _).
    assert (HX3 : LXA v (mkW (iset_mode (ll_S1 s2 t) BAD) (icset_msg c MSG_invalid_code_lengths_set)
                             (irset_ret r (Callee6i.it_ret t)))).
    { apply (LXA_chg v s2 c r _ _ _ HX); try reflexivity.
      - rewrite Hm. unfold LENLENS, HEAD. lia.
      - rewrite Hm. unfold LENLENS, BAD. lia.
      - cbn [is_mode iset_mode]. unfold live_modeA, BAD, SYNC. lia.
      - cbn [is_mode iset_mode]. unfold bk_okA, BAD, LENEXT, DIST. split; intros X; discriminate X.
      - cbn [is_mode iset_mode]. unfold BAD, FLAGS. lia.
      - cbn [ir_ret irset_ret]. lia.
      - cbn [ic_msg icset_msg]. unfold MSG_invalid_code_lengths_set. lia. }
    set (M3 := wbytes (wbytes (wbytes (wbytes M (zw (FA + 288)) (Z_to_le_bytes 8 (Callee6i.it_ret t mod 2 ^ 64)))
                                      (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r)))
                              (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_inflate____str__9))
                      (zw (S + 8)) (Z_to_le_bytes 4 16209)).
    assert (MF3 : MFRAMEA0 v (ir_put r) (ir_put r) M M3).
    { unfold M3.
      apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_Z v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_F v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_F v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; zg]. }
    pose proof (HPmf _ _ _ _ HP MF3 ltac:(lia) ltac:(lia)) as HP3.
    destruct KP as (K1 & K2 & K3 & K4 & K5 & K6).
    assert (MFA : MFRAMEA v (ir_put (w_r w0)) (ir_put r) M0 M3).
    { rewrite <- K1. exact (mfA_trans v _ _ _ _ _ _ MF (MFRAMEA_of0 v _ _ _ _ MF3)). }
    assert (SB3 : same_blocksA (w_s w0) (iset_mode (ll_S1 s2 t) BAD)).
    { apply (sbA_trans _ s2); [exact K6 | split; [reflexivity | split; reflexivity]]. }
    assert (HF1 : LFIXA v R1).
    { unfold LFIXA. iaA_keepr. repeat split; assumption. }
    assert (B24 : getr R1 27 = zw (ir_have r)) by (iaA_keepr; exact L24).
    assert (B26 : getr R1 20 = zw (ir_hold r)) by (iaA_keepr; exact L26).
    assert (B19 : getr R1 19 = zw (ir_bits r)) by (iaA_keepr; exact L19).
    assert (HM3' : LMEMA v (mkW (iset_mode (ll_S1 s2 t) BAD) (icset_msg c MSG_invalid_code_lengths_set)
                                (irset_ret r (Callee6i.it_ret t))) M3) by exact HM3.
    destruct (bad_head v C RNG FP HPv HPmf w0 M0 (mkW (iset_mode (ll_S1 s2 t) BAD) (icset_msg c MSG_invalid_code_lengths_set)
                (irset_ret r (Callee6i.it_ret t))) R1 _ HM3' HX3 HF1 B24 B26 B19 R1_29 eq_refl Rput
                ltac:(cbn [w_r ir_next irset_ret]; lia) HP3 MFA SB3) as (R2 & M2 & MS2 & POST & HP2).
    exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|]. split; [exact POST | exact HP2].
  Qed.

  (** CODES built: into CODELENS's entry *)
  Lemma ll_ok : forall (w0 : iw) (M0 : word -> option byte) (s2 : inflate_state) (c : icall) (r : iregs)
                       (t : Z * arr * Z * Z * arr) (R : bvmap 5 word) (M : word -> option byte),
    lcr v HPv w0 M0 s2 c r t R M -> Callee6i.it_ret t = 0 -> t = ll_call s2 ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw icd_R) M s6a_rom) (mkst R' (zw icl_A) M' s6a_rom)
      /\ ENTRYA_W v (mkW (iset_mode (iset_have (ll_S1 s2 t) 0) CODELENS) c (irset_ret r 0)) R' M'
      /\ pinvc NI NO WN TOT0 (mkW (iset_mode (iset_have (ll_S1 s2 t) 0) CODELENS) c (irset_ret r 0))
      /\ HPv M' /\ MFRAMEA v (ir_put (w_r w0)) (ir_put r) M0 M'
      /\ same_blocksA (w_s w0) (iset_mode (iset_have (ll_S1 s2 t) 0) CODELENS).
  Proof using C FP HPmf.
    intros w0 M0 s2 c r t R M HL Hret0 Et. open_lcr1 HL. open_lcr2 M HM.
    assert (Hputn : 0 <= ir_put (irset_next r n0) <= NO) by exact Rput.
    pose proof (ia_fs v _ _ 208 _ HM ltac:(unfold ia_fslots; ia_inl)) as C216.
    assert (WS140 : forall y : word, S + 156 <= bv_unsigned y < S + 160 -> M y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    assert (R10 : getr R 10 = zw 0) by (rewrite L10, Hret0; reflexivity).
    (* 1.4: the walk's premises fed by search *)
    pose proof (icd_ok M R FA S (ir_left r) (I0 + ir_next r) (ca_FK v mod 2 ^ 64)) as W. iaA_feed W.
    destruct W as (R1 & MS1 & R1_10 & R1_1 & R1_29 & R1_30 & R1_31 & R1_26 & R1_11 & FR1).
    assert (R1_30s : getr R1 30 = zw (shadow_of (S + 8))) by (rewrite R1_30, ShadowSym.shadow_of_div; reflexivity).
    (* the memory relation at the stale next n0 (1.4: no store to frame 496 before CODELENS's entry) *)
    pose proof (lmemA_upd_have v (mkW (ll_S1 s2 t) c (irset_next r n0)) M 0 C HM Hputn) as HMa.
    cbn [wset_s w_s w_c w_r] in HMa.
    pose proof (lmemA_ret v C (mkW (iset_have (ll_S1 s2 t) 0) c (irset_next r n0)) (irset_ret (irset_next r n0) 0) _ 0
                  HMa eq_refl eq_refl eq_refl Hputn eq_refl) as HMb.
    cbn [wset_r] in HMb.
    pose proof (lmemA_upd_mode v (mkW (iset_have (ll_S1 s2 t) 0) c (irset_ret (irset_next r n0) 0)) _ CODELENS C HMb
                  Hputn) as HMc.
    cbn [wset_s w_s w_c w_r] in HMc.
    set (M1 := wbytes (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 0)) (zw (FA + 288)) (Z_to_le_bytes 8 0))
                      (zw (S + 8)) (Z_to_le_bytes 4 16198)).
    assert (HM1 : LMEMAN v (mkW (iset_mode (iset_have (ll_S1 s2 t) 0) CODELENS) c (irset_ret r 0)) M1)
      by (exists n0; exact HMc).
    assert (MF1 : MFRAMEA0 v (ir_put r) (ir_put r) M M1).
    { unfold M1.
      apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_F v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_S v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; zg]. }
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X. destruct X as (_ & _ & _ & _ & _ & _ & Xmsg & _).
    assert (HX1 : LXA v (mkW (iset_mode (iset_have (ll_S1 s2 t) 0) CODELENS) c (irset_ret r 0))).
    { apply (LXA_chg v s2 c r _ _ _ HX); try reflexivity.
      - rewrite Hm. unfold LENLENS, HEAD. lia.
      - rewrite Hm. unfold LENLENS, BAD. lia.
      - cbn [is_mode iset_mode]. unfold live_modeA, CODELENS, SYNC. lia.
      - cbn [is_mode iset_mode]. unfold bk_okA, CODELENS, LENEXT, DIST. split; intros X; discriminate X.
      - cbn [is_mode iset_mode]. unfold CODELENS, FLAGS. lia.
      - cbn [ir_ret irset_ret]. lia.
      - exact Xmsg. }
    pose proof (ll_ok_pinvc NI NO WN TOT0 s2 c r t ltac:(pose proof (ia_I0 v C); lia)
                  ltac:(pose proof (ia_P0 v C); lia) PI Hm H19 Hret0 Et) as PIC.
    destruct KP as (K1 & K2 & K3 & K4 & K5 & K6).
    (* InflCtx6a r7: the return path's reload of frame 432 gives a0 = FK *)
    assert (R1_10' : getr R1 10 = zw (ca_FK v)) by (rewrite R1_10; f_equal; apply Z.mod_small; pose proof (ia_FK v C); lia).
    exists R1, M1. split; [exact MS1|].
    split.
    - split; [exact HM1|]. split; [exact HX1|].
      split; [unfold LFIXA_W; iaA_keepr; repeat split; assumption|].
      split; [unfold LVARSA; cbv zeta; cbn [w_r irset_ret ir_next ir_have ir_hold ir_bits ir_left];
              split; [exact R1_26|]; split; [iaA_keepr; exact L24|]; split; [iaA_keepr; exact L26|];
              split; [iaA_keepr; exact L19 | exact R1_29]|].
      unfold M1. wo.
    - split; [exact PIC|]. split; [exact (HPmf _ _ _ _ HP MF1 ltac:(lia) ltac:(lia))|].
      split; [rewrite <- K1; exact (mfA_trans v _ _ _ _ _ _ MF (MFRAMEA_of0 v _ _ _ _ MF1))|].
      apply (sbA_trans _ s2); [exact K6 | split; [reflexivity | split; reflexivity]].
  Qed.
End Ends.
End FXG.

(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_TabR2a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate() G4, TABLE over the relation, part 2 (       ,           ): the counts (InflA_Tab2a) against J6U's
   arm_TABLE_run.
   - tb_bits / tb_s_eq / tb_cnt: tb_s's three counts as the machine computes them; cdrop3: the three DROPBITS.
   - tab_okR: the counts in range: to LENLENS's entry (itab_LL) with LMEMAn, LXA, LFIXA, LVARSA and pinvc
     (J6U's table_lenlens_pinvc), for InflA_LlR6a.arm_LENLENS_X.
   - tab_badR: a count out of range: "too many length or distance symbols", mode := BAD, the dispatch head, BAD's arm
     (InflA_ClR9a.bad_head). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflA_ClS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_Tab0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_Tab10a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_TabR1a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** the counts *)
Lemma tb_bits : forall h, 0 <= h ->
  BITSv h 5 = h mod 2 ^ 5 /\ BITSv (Z.shiftr h 5) 5 = h mod 2 ^ 10 / 2 ^ 5
  /\ BITSv (Z.shiftr (Z.shiftr h 5) 5) 4 = h mod 2 ^ 14 / 2 ^ 10.
Proof.
  intros h Hh. unfold BITSv. change (zmask 5) with (Z.ones 5). change (zmask 4) with (Z.ones 4).
  rewrite (Z.shiftr_shiftr h 5 5) by lia. change (5 + 5) with 10.
  rewrite !tb_land_wrap32_ones by (try apply Z.shiftr_nonneg; lia).
  rewrite !Z.shiftr_div_pow2 by lia.
  split; [reflexivity|].
  split; [rewrite (mod_div_pow h 5 5) by lia; reflexivity|].
  rewrite (mod_div_pow h 10 4) by lia. reflexivity.
Qed.

Lemma tb_s_eq : forall s h, 0 <= h ->
  tb_s s h = iset_ncode (iset_ndist (iset_nlen s (h mod 2 ^ 5 + 257)) (h mod 2 ^ 10 / 2 ^ 5 + 1))
                        (h mod 2 ^ 14 / 2 ^ 10 + 4).
Proof.
  intros s h Hh. destruct (tb_bits h Hh) as (E1 & E2 & E3). unfold tb_s. rewrite E1, E2, E3. reflexivity.
Qed.

Lemma tb_cnt : forall s h, 0 <= h ->
  is_nlen (tb_s s h) = h mod 2 ^ 5 + 257 /\ is_ndist (tb_s s h) = h mod 2 ^ 10 / 2 ^ 5 + 1.
Proof. intros s h Hh. rewrite (tb_s_eq s h Hh). destruct s; split; reflexivity. Qed.

(*                speed edit: ADDED lemma c3_unf (the three cdrop record updates on a constructor, by
   reflexivity); cdrop3 rewrites with it in place of `unfold cdrop, irset_bits, irset_hold` (Qed 3.2 -> 0.2 s u) *)
Lemma c3_unf : forall n h p l ho b i o rt,
  cdrop (cdrop (cdrop (mkIR n h p l ho b i o rt) 5) 5) 4
  = mkIR n h p l (Z.shiftr (Z.shiftr (Z.shiftr ho 5) 5) 4) (wrap32 (wrap32 (wrap32 (b - 5) - 5) - 4)) i o rt.
Proof. intros. reflexivity. Qed.

Lemma cdrop3 : forall r1, 0 <= ir_hold r1 -> 14 <= ir_bits r1 < 2 ^ 32 ->
  cdrop (cdrop (cdrop r1 5) 5) 4
  = mkIR (ir_next r1) (ir_have r1) (ir_put r1) (ir_left r1) (ir_hold r1 / 2 ^ 14) (ir_bits r1 - 14) (ir_in r1)
         (ir_out r1) (ir_ret r1).
Proof.
  intros [n h p l ho b i o rt] Hh Hb. cbn [ir_hold ir_bits] in Hh, Hb. rewrite c3_unf.
  cbn [ir_hold ir_bits ir_next ir_have ir_put ir_left ir_in ir_out ir_ret].
  rewrite !Z.shiftr_div_pow2 by lia.
  replace (ho / 2 ^ 5 / 2 ^ 5 / 2 ^ 4) with (ho / 2 ^ 14) by (rewrite !Z.div_div by lia; reflexivity).
  rewrite (wrap32_id (b - 5)) by lia. rewrite (wrap32_id (b - 5 - 5)) by lia. rewrite wrap32_id by lia.
  f_equal; lia.
Qed.

Lemma itab_A_eq : itab_A = pca_arm TABLE.
Proof. vm_compute. reflexivity. Qed.
Lemma itab_LL_eq : itab_LL = pca_arm LENLENS.
Proof. vm_compute. reflexivity. Qed.
Lemma itab_D_eq : itab_D = pca_disp.
Proof. vm_compute. reflexivity. Qed.

Section Cnt.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Variable HPv : (word -> option byte) -> Prop.
  Hypothesis HPmf : forall put0 put1 M M', HPv M -> MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= ca_NO v ->
                    HPv M'.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  Local Ltac wo :=
    repeat (apply cell_write_other; [| lia | zg | lia | rewrite ?length_Z_to_le_bytes'; zg
                                    | rewrite ?length_Z_to_le_bytes'; zg]);
    first [assumption | apply cell_write_same; [lia | zg]].
  (* the counts' common facts, from LMEMA at the arm's entry and tbe at the counts *)
  Local Ltac open_cnt HM HT Mx Rx rx :=
    destruct HT as (HF & G21 & G24 & G26 & G19 & G30 & RG1 & B14); cbn [w_r] in G21, G24, G26, G19, G30, B14;
    pose proof RG1 as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin);
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin;
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI);
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10);
    pose proof (ia_fpF v RNG FP C) as FpF; pose proof (ia_fpS v RNG FP) as FpS; pose proof (ia_fpSs v RNG FP C) as FpSs;
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _);
    pose proof (ia_fs v _ _ 144 _ HM ltac:(unfold ia_fslots; ia_inl)) as C120;
    pose proof (ia_fs v _ _ 136 _ HM ltac:(unfold ia_fslots; ia_inl)) as C112;
    pose proof (ia_fs v _ _ 128 _ HM ltac:(unfold ia_fslots; ia_inl)) as C104;
    pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488; unfold BAD in C488;
    assert (WS : forall y : word, S + 144 <= bv_unsigned y < S + 160 -> Mx y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia);
    assert (W8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> Mx y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia);
    assert (L22' : getr Rx 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)) by (rewrite F22, ShadowSym.shadow_of_div; reflexivity);
    assert (Hh64 : 0 <= ir_hold rx < 2 ^ 64)
      by (split; [lia|]; eapply Z.lt_le_trans; [apply Rhold|]; apply Z.pow_le_mono_r; lia).

  (** the counts in range: to LENLENS's entry *)
  Lemma tab_okR : forall (s : inflate_state) (c : icall) (r r1 : iregs) (R : bvmap 5 word) (M : word -> option byte),
    LMEMA v (mkW s c r) M -> LXA v (mkW s c r) -> cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    pinvc NI NO WN TOT0 (mkW s c r) -> is_mode s = TABLE -> HPv M ->
    NEEDBITS 14 (mkW s c r) = ARun tt (mkW s c r1) -> tbe v (mkW s c r1) R ->
    ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_in r1 = ir_in r ->
    (286 <? is_nlen (tb_s s (ir_hold r1))) || (30 <? is_ndist (tb_s s (ir_hold r1))) = false ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw itab_E) M s6a_rom) (mkst R' (zw (pca_arm LENLENS)) M' s6a_rom)
      /\ LMEMAn v (mkW (iset_mode (iset_have (tb_s s (ir_hold r1)) 0) LENLENS) c (cdrop (cdrop (cdrop r1 5) 5) 4)) M'
      /\ LXA v (mkW (iset_mode (iset_have (tb_s s (ir_hold r1)) 0) LENLENS) c (cdrop (cdrop (cdrop r1 5) 5) 4))
      /\ LFIXA v R'
      /\ LVARSA v (mkW (iset_mode (iset_have (tb_s s (ir_hold r1)) 0) LENLENS) c (cdrop (cdrop (cdrop r1 5) 5) 4)) R'
      /\ pinvc NI NO WN TOT0 (mkW (iset_mode (iset_have (tb_s s (ir_hold r1)) 0) LENLENS) c
                                  (cdrop (cdrop (cdrop r1 5) 5) 4))
      /\ HPv M' /\ MFRAMEA0 v (ir_put r) (ir_put r) M M'.
  Proof using C FP HPmf.
    intros s c r r1 R M HM HX C504 PI Hm HP HN HT Ep Eo Er Ei Hc.
    pose proof (table_lenlens_pinvc NI NO WN TOT0 ltac:(pose proof (ia_I0 v C); lia)
                  ltac:(pose proof (ia_P0 v C); lia) s c r r1 PI Hm HN Hc) as PI4.
    (* HNE-2 A7: put's bound from tbe's RGA of r1 (RGA_of_pinvc now asks 4 <= next) *)
    assert (Rput0 : 0 <= ir_put r <= NO).
    { pose proof HT as (_ & _ & _ & _ & _ & _ & RG1 & _). pose proof RG1 as (_ & _ & _ & _ & _ & _ & Rp1 & _).
      cbn [w_r] in Rp1. rewrite Ep in Rp1. exact Rp1. }
    open_cnt HM HT M R r1.
    pose proof (ia_fs v _ _ 208 _ HM ltac:(unfold ia_fslots; ia_inl)) as C216.
    pose proof (tb_cnt s (ir_hold r1) ltac:(lia)) as (En & Ed).
    apply Bool.orb_false_iff in Hc. destruct Hc as (Hc1 & Hc2). apply Z.ltb_ge in Hc1, Hc2.
    rewrite En in Hc1. rewrite Ed in Hc2.
    destruct (itab_cnt_ok M R FA S (ir_hold r1) (ir_bits r1) F9 F25 G26 G19 F7 L22' HFA HS HSa Hh64 ltac:(lia) DS AmS
                Zs C120 C112 C104 C216 C488 WS W8 RNG FpF FpS FpSs ltac:(lia) ltac:(lia))
      as (R' & MS & R'_26 & R'_19 & FR).
    pose proof (cdrop3 r1 ltac:(lia) ltac:(lia)) as E3.
    remember (cdrop (cdrop (cdrop r1 5) 5) 4) as r4 eqn:Er4.
    (* the five stores, over LMEMA with the entry's registers *)
    pose proof (lmemA_upd_nlen v (mkW s c r) M (ir_hold r1 mod 2 ^ 5 + 257) C HM Rput0) as HMa.
    cbn [wset_s w_s w_c w_r] in HMa.
    pose proof (lmemA_upd_ndist v _ _ (ir_hold r1 mod 2 ^ 10 / 2 ^ 5 + 1) C HMa Rput0) as HMb.
    cbn [wset_s w_s w_c w_r] in HMb.
    pose proof (lmemA_upd_ncode v _ _ (ir_hold r1 mod 2 ^ 14 / 2 ^ 10 + 4) C HMb Rput0) as HMc.
    cbn [wset_s w_s w_c w_r] in HMc.
    rewrite <- (tb_s_eq s (ir_hold r1) ltac:(lia)) in HMc.
    pose proof (lmemA_upd_have v _ _ 0 C HMc Rput0) as HMd. cbn [wset_s w_s w_c w_r] in HMd.
    pose proof (lmemA_upd_mode v _ _ LENLENS C HMd Rput0) as HMe. cbn [wset_s w_s w_c w_r] in HMe.
    lazymatch type of MS with mstepsF _ _ _ (mkst _ _ ?Mx _) => set (M1 := Mx) in * end.
    assert (HM1 : LMEMA v (mkW (iset_mode (iset_have (tb_s s (ir_hold r1)) 0) LENLENS) c r) M1) by exact HMe.
    assert (C504' : cell s6a_segs M1 (FA + 488) 8 (Z.shiftr (S + 108) 3)) by (unfold M1; wo).
    pose proof (lmemAn_of v _ _ HM1 C504') as HMn.
    pose proof (lmemAn_rset v _ r4 M1 HMn ltac:(rewrite E3; exact Ep) ltac:(rewrite E3; exact Eo)
                  ltac:(rewrite E3; exact Er)) as HMn'.
    cbn [wset_r] in HMn'.
    assert (MF : MFRAMEA0 v (ir_put r) (ir_put r) M M1).
    { unfold M1.
      apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_S v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; zg]. }
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X. destruct X as (_ & _ & _ & _ & _ & Xret & Xmsg & _).
    exists R', M1. split; [rewrite <- itab_LL_eq; exact MS|].
    split; [exact HMn'|].
    split.
    { apply (LXA_chg v s c r _ _ _ HX); try reflexivity.
      - rewrite Hm. unfold TABLE, HEAD. lia.
      - rewrite Hm. unfold TABLE, BAD. lia.
      - cbn [is_mode iset_mode]. unfold live_modeA, LENLENS, SYNC. lia.
      - cbn [is_mode iset_mode]. unfold bk_okA, LENLENS, LENEXT, DIST. split; intros X; discriminate X.
      - cbn [is_mode iset_mode]. unfold LENLENS, FLAGS. lia.
      - rewrite E3. exact Ei.
      - rewrite E3. cbn [ir_ret]. rewrite Er. lia.
      - exact Xmsg. }
    split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
    split.
    { unfold LVARSA. cbv zeta. cbn [w_r]. rewrite E3. cbn [ir_next ir_have ir_hold ir_bits ir_left].
      split; [iaA_keepr; exact G21|]. split; [iaA_keepr; exact G24|].
      split; [exact R'_26|]. split; [exact R'_19|]. iaA_keepr; exact G30. }
    split; [exact PI4|].
    split; [exact (HPmf _ _ _ _ HP MF ltac:(lia) ltac:(lia)) | exact MF].
  Qed.

  (** a count out of range: BAD *)
  Lemma tab_badR : forall (s : inflate_state) (c : icall) (r r1 : iregs) (R : bvmap 5 word) (M : word -> option byte),
    LMEMA v (mkW s c r) M -> LXA v (mkW s c r) -> pinvc NI NO WN TOT0 (mkW s c r) -> is_mode s = TABLE -> HPv M ->
    tbe v (mkW s c r1) R ->
    ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_in r1 = ir_in r ->
    (286 <? is_nlen (tb_s s (ir_hold r1))) || (30 <? is_ndist (tb_s s (ir_hold r1))) = true ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw itab_E) M s6a_rom) (mkst R' (zw (pca_arm BAD)) M' s6a_rom)
      /\ arm_postA v (mkW s c r) M
           (ARun tt (mkW (iset_mode (tb_s s (ir_hold r1)) BAD) (icset_msg c MSG_too_many_length_or_distance_symbols)
                         (cdrop (cdrop (cdrop r1 5) 5) 4))) R' M' (pca_arm BAD)
      /\ HPv M'.
  Proof using C FP HPmf.
    intros s c r r1 R M HM HX PI Hm HP HT Ep Eo Er Ei Hc.
    (* HNE-2 A7: put's bound from tbe's RGA of r1 (RGA_of_pinvc now asks 4 <= next) *)
    assert (Rput0 : 0 <= ir_put r <= NO).
    { pose proof HT as (_ & _ & _ & _ & _ & _ & RG1 & _). pose proof RG1 as (_ & _ & _ & _ & _ & _ & Rp1 & _).
      cbn [w_r] in Rp1. rewrite Ep in Rp1. exact Rp1. }
    open_cnt HM HT M R r1.
    pose proof (tb_cnt s (ir_hold r1) ltac:(lia)) as (En & Ed).
    apply Bool.orb_true_iff in Hc. rewrite En, Ed in Hc.
    assert (Hbad : 29 < ir_hold r1 mod 2 ^ 5
                   \/ (ir_hold r1 mod 2 ^ 5 <= 29 /\ 30 <= ir_hold r1 mod 2 ^ 10 / 2 ^ 5)).
    { destruct Hc as [X|X]; apply Z.ltb_lt in X; lia. }
    pose proof (ia_fs v _ _ 224 _ HM ltac:(unfold ia_fslots; ia_inl)) as C224.
    assert (WZ : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M y <> None)
      by (intros y Hy; apply (la_map_Z _ _ _ HM); lia).
    assert (WF : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    destruct (itab_cnt_bad M R FA S (ir_hold r1) (ir_bits r1) F9 F25 G26 G19 F7 L22' HFA HFAa HS HSa Hh64 ltac:(lia)
                DS AmS AmF Zs C120 C112 C104 C488 WS W8 RNG FpF FpS FpSs ZP (I0 + ir_next r1) Hbad G21 ltac:(lia)
                HZ HZa DZS DZF AmZ Zz C224 WZ WF FpZ FpZs)
      as (R1 & MS1 & R1_26 & R1_19 & FR1).
    pose proof (cdrop3 r1 ltac:(lia) ltac:(lia)) as E3.
    remember (cdrop (cdrop (cdrop r1 5) 5) 4) as r4 eqn:Er4.
    (* the six stores *)
    pose proof (lmemA_upd_nlen v (mkW s c r) M (ir_hold r1 mod 2 ^ 5 + 257) C HM Rput0) as HMa.
    cbn [wset_s w_s w_c w_r] in HMa.
    pose proof (lmemA_upd_ndist v _ _ (ir_hold r1 mod 2 ^ 10 / 2 ^ 5 + 1) C HMa Rput0) as HMb.
    cbn [wset_s w_s w_c w_r] in HMb.
    pose proof (lmemA_upd_ncode v _ _ (ir_hold r1 mod 2 ^ 14 / 2 ^ 10 + 4) C HMb Rput0) as HMc.
    cbn [wset_s w_s w_c w_r] in HMc.
    rewrite <- (tb_s_eq s (ir_hold r1) ltac:(lia)) in HMc.
    pose proof (lmemA_next v (mkW (tb_s s (ir_hold r1)) c r) r4 _ C HMc ltac:(rewrite E3; exact Ep)
                  ltac:(rewrite E3; exact Eo) ltac:(rewrite E3; exact Er) Rput0) as HMd.
    cbn [wset_r] in HMd.
    assert (Enx : ir_next r4 = ir_next r1) by (rewrite E3; reflexivity).
    rewrite Enx in HMd.
    assert (Pr4 : 0 <= ir_put r4 <= NO) by (rewrite E3; cbn [ir_put]; lia).
    pose proof (lmemA_msg v (mkW (tb_s s (ir_hold r1)) c r4) _ MSG_too_many_length_or_distance_symbols
                  AddrA.d_inflate____str__8 C HMd Pr4 ltac:(right; vm_compute; left; reflexivity)) as HMe.
    cbn [wset_c w_s w_c w_r] in HMe.
    pose proof (lmemA_upd_mode v (mkW (tb_s s (ir_hold r1)) (icset_msg c MSG_too_many_length_or_distance_symbols) r4) _
                  BAD C HMe Pr4) as HMf.
    cbn [wset_s w_s w_c w_r] in HMf.
    lazymatch type of MS1 with mstepsF _ _ _ (mkst _ _ ?Mx _) => set (M1 := Mx) in * end.
    assert (HM1 : LMEMA v (mkW (iset_mode (tb_s s (ir_hold r1)) BAD)
                               (icset_msg c MSG_too_many_length_or_distance_symbols) r4) M1)
      by exact HMf.
    assert (MF1 : MFRAMEA0 v (ir_put r) (ir_put r) M M1).
    { unfold M1.
      apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_Z v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_F v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_S v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; zg]. }
    pose proof (HPmf _ _ _ _ HP MF1 ltac:(lia) ltac:(lia)) as HP1.
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X. destruct X as (_ & _ & _ & _ & _ & Xret & _).
    assert (HX1 : LXA v (mkW (iset_mode (tb_s s (ir_hold r1)) BAD)
                             (icset_msg c MSG_too_many_length_or_distance_symbols) r4)).
    { apply (LXA_chg v s c r _ _ _ HX); try reflexivity.
      - rewrite Hm. unfold TABLE, HEAD. lia.
      - rewrite Hm. unfold TABLE, BAD. lia.
      - cbn [is_mode iset_mode]. unfold live_modeA, BAD, SYNC. lia.
      - cbn [is_mode iset_mode]. unfold bk_okA, BAD, LENEXT, DIST. split; intros X; discriminate X.
      - cbn [is_mode iset_mode]. unfold BAD, FLAGS. lia.
      - rewrite E3. exact Ei.
      - rewrite E3. cbn [ir_ret]. rewrite Er. lia.
      - cbn [ic_msg icset_msg]. unfold MSG_too_many_length_or_distance_symbols. lia. }
    assert (HF1 : LFIXA v R1) by (unfold LFIXA; iaA_keepr; repeat split; assumption).
    assert (B24 : getr R1 27 = zw (ir_have r4)) by (rewrite E3; iaA_keepr; exact G24).
    assert (B26 : getr R1 20 = zw (ir_hold r4)) by (rewrite E3; exact R1_26).
    assert (B19 : getr R1 19 = zw (ir_bits r4)) by (rewrite E3; exact R1_19).
    assert (B30 : getr R1 29 = zw (ir_left r4)) by (rewrite E3; iaA_keepr; exact G30).
    assert (MFA : MFRAMEA v (ir_put (w_r (mkW s c r))) (ir_put r4) M M1).
    { cbn [w_r]. rewrite E3. cbn [ir_put]. rewrite Ep. exact (MFRAMEA_of0 v _ _ _ _ MF1). }
    destruct (bad_head v C RNG FP HPv HPmf (mkW s c r) M
                (mkW (iset_mode (tb_s s (ir_hold r1)) BAD) (icset_msg c MSG_too_many_length_or_distance_symbols) r4)
                R1 M1 HM1 HX1 HF1 B24 B26 B19 B30 eq_refl Pr4 ltac:(cbn [w_r]; rewrite E3; cbn [ir_next]; lia) HP1 MFA
                ltac:(split; [reflexivity | split; reflexivity]))
      as (R2 & M2 & MS2 & POST & HP2).
    exists R2, M2. split; [rewrite itab_D_eq in MS1; exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    split; [exact POST | exact HP2].
  Qed.
End Cnt.
End FXG.

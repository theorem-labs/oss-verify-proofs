(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells ByteFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA A_flag A_u32 H_flagP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hgetA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A27_s6_stmt SA_A27_s6x_stmt SA_A27_s6f_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.

Definition SA27_FILL_LOOP : Z := (addr! (AddrAS.f_dsl_step + 0x4f9c)).    

 
Lemma sa27_fb_acc : forall k x acc,
  DslState.fill_bytes k x acc = (rev acc ++ fst (DslState.fill_bytes k x []), snd (DslState.fill_bytes k x [])).
Proof.
  induction k as [|k IH]; intros x acc; cbn [DslState.fill_bytes].
  - unfold rev'. rewrite <- !rev_alt. cbn. rewrite app_nil_r. reflexivity.
  - rewrite IH. rewrite (IH _ [_]). cbn [rev app fst snd]. rewrite <- app_assoc. reflexivity.
Qed.

Lemma sa27_fb_snoc : forall i x,
  DslState.fill_bytes (S i) x [] =
    (fst (DslState.fill_bytes i x []) ++ [DslState.fill_byte (DslState.xorshift_next (snd (DslState.fill_bytes i x [])))],
     DslState.xorshift_next (snd (DslState.fill_bytes i x []))).
Proof.
  induction i as [|i IH]; intros x.
  - reflexivity.
  - change (DslState.fill_bytes (S (S i)) x [])
      with (DslState.fill_bytes (S i) (DslState.xorshift_next x) [DslState.fill_byte (DslState.xorshift_next x)]).
    change (DslState.fill_bytes (S i) x [])
      with (DslState.fill_bytes i (DslState.xorshift_next x) [DslState.fill_byte (DslState.xorshift_next x)]).
    rewrite (sa27_fb_acc (S i) _ [_]), (sa27_fb_acc i _ [_]). rewrite IH. cbn [rev app fst snd].
    try rewrite <- app_assoc. reflexivity.
Qed.

Lemma sa27_fb_len : forall i x, length (fst (DslState.fill_bytes i x [])) = i.
Proof.
  induction i as [|i IH]; intros x; [reflexivity|].
  rewrite sa27_fb_snoc. cbn [fst]. rewrite length_app, IH. cbn. lia.
Qed.

 
Lemma sa27_cbs_step : forall (bs F : list byte) (o n : nat) (b : byte), length F = n -> (o + n < length bs)%nat ->
  upd (firstn o bs ++ F ++ skipn (o + n) bs) (o + n) b = firstn o bs ++ (F ++ [b]) ++ skipn (o + n + 1) bs.
Proof.
  intros bs F o n b HF HL.
  assert (HO : length (firstn o bs) = o) by (rewrite length_firstn; lia).
  rewrite upd_firstn_skipn by (rewrite !length_app, length_skipn; lia).
  set (A := firstn o bs) in *.
  assert (E1 : firstn (o + n) (A ++ F ++ skipn (o + n) bs) = A ++ F).
  { rewrite app_assoc, firstn_app, length_app, HO, HF.
    replace (o + n - (o + n))%nat with 0%nat by lia. rewrite firstn_O, app_nil_r.
    apply firstn_all2. rewrite length_app, HO, HF. lia. }
  assert (E2 : skipn (S (o + n)) (A ++ F ++ skipn (o + n) bs) = skipn (o + n + 1) bs).
  { rewrite app_assoc, skipn_app, length_app, HO, HF.
    rewrite skipn_all2 by (rewrite length_app, HO, HF; lia).
    replace (S (o + n) - (o + n))%nat with 1%nat by lia. rewrite skipn_skipn. cbn [app]. f_equal; lia. }
  rewrite E1, E2. rewrite <- !app_assoc. reflexivity.
Qed.

Section SA27S6FPf.
  Context {rc : runConstT}.

   
  Lemma sa27s6f_evtF_eq : forall (RNG : footprint) (Q : machine_state -> Prop) (s s' : machine_state),
    evtF psegsAS RNG Q s -> s = s' -> evtF psegsAS RNG Q s'.
  Proof. intros RNG Q s s' H E. subst s'. exact H. Qed.

  Lemma sa27s6f_le1_lit : forall v, 0 <= v < 2^64 -> le1 (Z_to_bv 64 v) = [Z_to_bv 8 v].
  Proof. intros v Hv. unfold le1. rewrite unsigned_lit by lia. reflexivity. Qed.

   
  Lemma sa27_lxor64 : forall a b, 0 <= a < 2 ^ 64 -> 0 <= b < 2 ^ 64 -> 0 <= Z.lxor a b < 2 ^ 64.
  Proof.
    intros a b Ha Hb. split; [apply Z.lxor_nonneg; lia|].
    destruct (Z.eq_dec (Z.lxor a b) 0) as [E|NE]; [lia|].
    assert (Hl : Z.log2 (Z.lxor a b) <= Z.max (Z.log2 a) (Z.log2 b)) by (apply Z.log2_lxor; lia).
    assert (Z.log2 a < 64) by (destruct (Z.eq_dec a 0) as [->|]; [cbn; lia| apply Z.log2_lt_pow2; lia]).
    assert (Z.log2 b < 64) by (destruct (Z.eq_dec b 0) as [->|]; [cbn; lia| apply Z.log2_lt_pow2; lia]).
    apply Z.log2_lt_pow2; [pose proof (Z.lxor_nonneg a b); lia| lia].
  Qed.

  Lemma sa27_shr64_rng : forall x k, 0 <= x < 2 ^ 64 -> 0 <= k -> 0 <= Z.shiftr x k < 2 ^ 64.
  Proof.
    intros x k Hx Hk. rewrite Z.shiftr_div_pow2 by lia.
    assert (1 <= 2 ^ k) by (pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) Hk); lia).
    split; [apply Z.div_pos; lia|]. apply Z.le_lt_trans with x; [apply Z.div_le_upper_bound; nia| lia].
  Qed.

  Lemma sa27_xs_rng : forall x, 0 <= x < 2 ^ 64 -> 0 <= DslState.xorshift_next x < 2 ^ 64.
  Proof.
    intros x Hx. unfold DslState.xorshift_next, DslBytes.shr64, DslBytes.shl64. rewrite !DslBytes.m64_mod.
    unfold DslBytes.two64. change 18446744073709551616 with (2 ^ 64).
    pose proof (sa27_lxor64 x (Z.shiftr x 12) Hx (sa27_shr64_rng x 12 Hx ltac:(lia))) as H1.
    set (x1 := Z.lxor x (Z.shiftr x 12)) in *.
    pose proof (Z.mod_pos_bound (Z.shiftl x1 25) (2 ^ 64) ltac:(lia)) as H2.
    pose proof (sa27_lxor64 x1 _ H1 H2) as H3.
    set (x2 := Z.lxor x1 (Z.shiftl x1 25 mod 2 ^ 64)) in *.
    exact (sa27_lxor64 x2 _ H3 (sa27_shr64_rng x2 27 H3 ltac:(lia))).
  Qed.

  Lemma sa27_fb_rng : forall i x, 0 <= x < 2 ^ 64 -> 0 <= snd (DslState.fill_bytes i x []) < 2 ^ 64.
  Proof.
    induction i as [|i IH]; intros x Hx; [exact Hx|].
    rewrite sa27_fb_snoc. cbn [snd]. apply sa27_xs_rng. apply IH. exact Hx.
  Qed.

   
  Lemma sa27_xs_eq : forall x, 0 <= x < 2 ^ 64 ->
    Z.lxor
      (Z.shiftr (Z.lxor (Z.shiftl (Z.lxor (Z.shiftr x 12) x) 25
                          mod 18446744073709551616)
                        (Z.lxor (Z.shiftr x 12) x)) 27)
      (Z.lxor (Z.shiftl (Z.lxor (Z.shiftr x 12) x) 25
                mod 18446744073709551616)
              (Z.lxor (Z.shiftr x 12) x))
    = DslState.xorshift_next x.
  Proof.
    intros x Hx.
    unfold DslState.xorshift_next, DslBytes.shr64, DslBytes.shl64. rewrite !DslBytes.m64_mod. unfold DslBytes.two64.
    rewrite (Z.lxor_comm (Z.shiftr x 12) x).
    set (x1 := Z.lxor x (Z.shiftr x 12)).
    rewrite (Z.lxor_comm (Z.shiftl x1 25 mod 18446744073709551616) x1).
    apply Z.lxor_comm.
  Qed.

   
  Lemma sa27_fb_mach : forall x, 0 <= x < 2 ^ 64 ->
    Z_to_bv 8 (Z.shiftr ((x * 1332534557) mod 18446744073709551616) 24) = Z_to_bv 8 (DslState.fill_byte x).
  Proof.
    intros x Hx. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with (2 ^ 8).
    unfold DslState.fill_byte, DslState.rand_mult_lo. rewrite !DslBytes.m32_mod. unfold DslBytes.two32.
    change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
    change 18446744073709551616 with (2 ^ 64). change 4294967296 with (2 ^ 32). change 0x4F6CDD1D with 1332534557.
    rewrite Z.mul_mod_idemp_l by lia.
    rewrite !Z.shiftr_div_pow2 by lia.
    rewrite Z.mod_mod by lia.
    apply Z.bits_inj'. intros n Hn.
    destruct (Z_lt_dec n 8).
    - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.div_pow2_bits by lia.
      rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
    - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
  Qed.

  Section Loop.
    Variables (Q : machine_state -> Prop) (RNG : footprint) (SP S1 vA C off nn L mk fl x0 SV SPB NB r : Z) (v : vmc)
      (bs : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x8 x15 x18 x19 x22 x23 x25 x30 x31 : word).
    Hypotheses (NP : 0 < nn) (OFF : 0 <= off) (LP : 1 <= L) (OL : off + L <= nn) (SL : length bs = Z.to_nat nn)
      (X0 : 0 <= x0 < 2 ^ 64) (MKR : 0 <= mk < 2 ^ 64) (FLR : 0 <= fl < 2 ^ 64)
      (RV : amem_rng vA 648) (AL : vA mod 8 = 0) (RC : amem_rng C nn) (CV : C + nn <= vA \/ vA + 648 <= C)
      (ESV : id (SV = Z.shiftr vA 3 + SHB)) (EPB : id (SPB = Z.shiftr C 3 + SHB))
      (NBR : id (NB = (C + nn - 1) / 8 - C / 8 + 1)) (HNB : Z.of_nat (length (shz_bytes C nn r)) = NB)
      (LAST : shz_last_ok C nn r)
      (SV0 : SHB <= SV) (SVT : SV + 81 <= HIGHMEM_LO) (SP0 : SHB <= SPB) (SPT : SPB + NB <= HIGHMEM_LO)
      (FV : rng RNG vA 648) (FVS : rng RNG SV 81) (FC : rng RNG C nn) (FCS : rng RNG SPB NB).
    Hypothesis (K : forall m' : word -> option byte,
       VAT psegsAS m' vA (set_rng v (snd (DslState.fill_bytes (Z.to_nat L) x0 []))) ->
       rw_cells psegsAS m' C [CB (Z.to_nat nn)
         (firstn (Z.to_nat off) bs ++ map (Z_to_bv 8) (fst (DslState.fill_bytes (Z.to_nat L) x0 []))
          ++ skipn (Z.to_nat (off + L)) bs)] ->
       munch [(vA + 168, vA + 176); (C, C + nn)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       forall y5 y6 y10 y11 y12 y13 y14 y16 y28 y29 : word,
       evtF psegsAS RNG Q
         (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 y5 y6 (Z_to_bv 64 fl) x8 (Z_to_bv 64 S1) y10 y11 y12 y13 y14 x15 y16 (Z_to_bv 64 mk)
                  x18 x19 (Z_to_bv 64 vA) (Z_to_bv 64 L) x22 x23 (Z_to_bv 64 off) x25
                  (Z_to_bv 64 2) (Z_to_bv 64 SHB) y28 y29 x30 x31)
             F (Z_to_bv 64 SA27_JOIN) fc None m' (seg_rom psegsAS))).

     
    Ltac sa27f_meq :=
      first [ reflexivity
            | f_equal; try reflexivity; try (cbv beta delta [mkR]);
              repeat (match goal with |- TNode _ _ _ = TNode _ _ _ => f_equal | |- Some _ = Some _ => f_equal end);
              try reflexivity;
              try (lazymatch goal with |- Z_to_bv 64 _ = Z_to_bv 64 _ => f_equal;
                     repeat match goal with |- context [?a mod 18446744073709551616] =>
                       rewrite (Z.mod_small a 18446744073709551616) by lia end;
                     lia end) ].

     
    Ltac hideH H := let T := type of H in change T with (id T) in H.

    Lemma sa27_fill_loop : forall (k : nat) (i : Z) (m1 : word -> option byte) (y5 y6 y11 y29 : word),
      (0 < k)%nat -> 0 <= i -> i + Z.of_nat k = L ->
      VAT psegsAS m1 vA (set_rng v (snd (DslState.fill_bytes (Z.to_nat i) x0 []))) ->
      rw_cells psegsAS m1 C [CB (Z.to_nat nn)
        (firstn (Z.to_nat off) bs ++ map (Z_to_bv 8) (fst (DslState.fill_bytes (Z.to_nat i) x0 []))
         ++ skipn (Z.to_nat (off + i)) bs)] ->
      u8ro psegsAS m1 SV (repeat (Z_to_bv 8 0) 81) -> u8ro psegsAS m1 SPB (shz_bytes C nn r) -> mem_inv psegsAS m1 ->
      munch [(vA + 168, vA + 176); (C, C + nn)] m m1 -> wmono psegsAS m m1 ->
      evtF psegsAS RNG Q
        (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 y5 y6 (Z_to_bv 64 fl) x8 (Z_to_bv 64 S1) (Z_to_bv 64 (vA + 168)) y11 (Z_to_bv 64 i)
                 (Z_to_bv 64 (C + off)) (Z_to_bv 64 1332534557) x15 (Z_to_bv 64 (Z.of_nat k)) (Z_to_bv 64 mk)
                 x18 x19 (Z_to_bv 64 vA) (Z_to_bv 64 L) x22 x23 (Z_to_bv 64 off) x25
                 (Z_to_bv 64 2) (Z_to_bv 64 SHB) (Z_to_bv 64 (SV + 21)) y29 x30 x31)
            F (Z_to_bv 64 SA27_FILL_LOOP) fc None m1 (seg_rom psegsAS)).
    Proof.
      induction k as [|k IH]; intros i m1 y5 y6 y11 y29 KP I0 IK V1 CPY SZV SZU MI MU WM; [lia|].
      hideH IH.
      pose proof K as KH. hideH KH. clear K.
      pose proof (A_hgetA.amem_rng_bnd _ _ RV) as [VA0 VA47].
      pose proof (A_hgetA.amem_rng_bnd _ _ RC) as [C0 C47].
      pose proof RV as RVu. pose proof RC as RCu. unfold amem_rng, SHB, HIGHMEM_LO in RVu, RCu.
      pose proof SVT as SVTu. pose proof SPT as SPTu. unfold HIGHMEM_LO in SVTu, SPTu.
      assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
      assert (SHBp : 0 < SHB) by (unfold SHB; lia).
      pose proof (A_hgetA.shadow_side2A vA 648 _ _ _ _ RV SV0 SVT SP0 SPT) as SVR.
      pose proof (A_hgetA.shadow_side2A C nn _ _ _ _ RC SV0 SVT SP0 SPT) as SVRC.
      assert (OIN : off + i < nn) by lia.
      assert (HO : Z.to_nat (off + i) = (Z.to_nat off + Z.to_nat i)%nat) by lia.
      assert (EI : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      assert (LB : (Z.to_nat off + Z.to_nat i < length bs)%nat) by (rewrite SL; lia).
      pose proof (sa27_fb_rng (Z.to_nat i) x0 X0) as XR.
      pose proof (sa27_fb_len (Z.to_nat i) x0) as FL.
      rewrite HO in CPY.
      remember (snd (DslState.fill_bytes (Z.to_nat i) x0 [])) as xi eqn:EXI.
      remember (fst (DslState.fill_bytes (Z.to_nat i) x0 [])) as Fi eqn:EFI.
      assert (LM : length (map (Z_to_bv 8) Fi) = Z.to_nat i) by (rewrite length_map; exact FL).
      remember (firstn (Z.to_nat off) bs ++ map (Z_to_bv 8) Fi ++ skipn (Z.to_nat off + Z.to_nat i) bs) as cbs eqn:ECB.
      assert (LEN : length cbs = Z.to_nat nn) by (rewrite ECB, !length_app, length_firstn, LM, length_skipn; lia).
      hideH EXI. hideH EFI. hideH ECB.
      pose proof (sa27_xs_rng xi XR) as XNR.
      pose proof (fill_byte_range (DslState.xorshift_next xi)) as FBR.
      remember (DslState.xorshift_next xi) as xn eqn:EXN. hideH EXN.
      vat_open V1.
      unfold SA27_FILL_LOOP.
      hideH SVR. hideH SVRC. hideH CV.
      shz_rd SZV 21. zstep. zstep. if_true.
      zstep. zstep.
      zstep. zstep.
      remember (Z.lxor (Z.shiftr xi 12) xi) as x1v eqn:EX1.
      assert (X1R : 0 <= x1v < 2 ^ 64) by (rewrite EX1; apply sa27_lxor64; [apply sa27_shr64_rng; lia| lia]).
      hideH EX1.
      zstep. zstep.
      remember (Z.lxor (Z.shiftl x1v 25 mod 18446744073709551616) x1v) as x2v eqn:EX2.
      assert (X2R : 0 <= x2v < 2 ^ 64) by (rewrite EX2; apply sa27_lxor64; [apply Z.mod_pos_bound; lia| lia]).
      hideH EX2.
      zstep. zstep.
      assert (EXS : Z.lxor (Z.shiftr x2v 27) x2v = xn)
        by (unfold id in EX1, EX2, EXN; subst x2v x1v; rewrite EXN; apply (sa27_xs_eq xi XR)).
      rewrite EXS.
      zstep.
      hideH RVu. hideH RCu. hideH HO. hideH EI. hideH LB. hideH LM. hideH FL. hideH LEN. hideH SL.
      unfold id in SVR, CV. zstep. hideH SVR. hideH CV.
      unfold id in RVu, RCu, HO, EI, LB, LM, FL, LEN, SL. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        assert (SZPc : shz psegsAS mc C nn)
          by (exists r; split; [exact LAST| unfold id in EPB; unfold shadow_of; rewrite <- EPB; exact SZU]) end.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        destruct (shz_read psegsAS mc C nn (C + off + i) ltac:(lia) ltac:(lia) ltac:(lia) SZPc ltac:(lia)) as (ks & RDP & AOK) end.
      unfold shadow_of in RDP. clear SZPc.
      set (QS := Z.shiftr (C + off + i) 3 + SHB) in *.
      lazymatch type of RDP with mrd ?s ?mm (wa QS) = _ =>
        assert (RDQ : ov_read_bytes s mm (wa QS) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end.
      assert (QSin : SPB <= QS /\ QS + 1 <= SPB + NB).
      { unfold QS. unfold id in EPB, NBR. rewrite EPB, NBR. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        assert (C / 8 <= (C + off + i) / 8) by (apply Z.div_le_mono; lia).
        assert ((C + off + i) / 8 <= (C + nn - 1) / 8) by (apply Z.div_le_mono; lia).
        lia. }
      zstep.
      pose proof (u8arr_of_rw_cells _ _ _ _ _ CPY) as DA.
      replace (C + off + i) with (C + Z.of_nat (Z.to_nat off + Z.to_nat i)) by lia.
      remember (Z.of_nat (Z.to_nat off + Z.to_nat i)) as j eqn:EJ2.
      assert (JR : 0 <= j < nn) by (rewrite EJ2; lia).
      assert (EJ : j = off + i) by (rewrite EJ2; lia).
      hideH EJ2.
      pose proof (u8arr_store_ok psegsAS _ _ _ j (wa (C + j)) DA ltac:(rewrite LEN; lia) eq_refl) as SOK.
      assert (MR : 0 <= Z.shiftr ((xn * 1332534557) mod 18446744073709551616) 24 < 2 ^ 64).
      { pose proof (Z.mod_pos_bound (xn * 1332534557) 18446744073709551616 ltac:(lia)) as PB.
        apply sa27_shr64_rng; lia. }
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      - subst ks. zstep. if_false.
        zstep. zstep.
        match goal with |- context [Z_to_bv 64 ?e] => lazymatch e with context [k] =>
          replace e with (Z.of_nat k)
            by (clear - IK OL C0 C47 OFF I0; rewrite ?Zpos_P_of_succ_nat in *; rewrite ?Z.mod_small by lia; lia) end end.
        zstep.
        pose proof (u8arr_write psegsAS _ _ _ j (Z_to_bv 8 (DslState.fill_byte xn)) DA ltac:(rewrite LEN; lia)) as DA2.
        clear DA CPY.
        hideH RVu. hideH RCu. hideH HO. hideH EI. hideH LB. hideH LM. hideH FL. hideH LEN. hideH SL. hideH EJ.
        unfold id in SVRC, CV. zstep.
        rewrite sa27s6f_le1_lit by exact MR. rewrite (sa27_fb_mach xn XNR).
        store_done. hideH SVRC. hideH CV.
        unfold id in RVu, RCu, HO, EI, LB, LM, FL, LEN, SL, EJ2. clear EJ JR. subst j.
        pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as CPY2. rewrite upd_length, LEN, Nat2Z.id in CPY2. clear DA2.
        zstep. zstep.
        unfold id in EXI, EFI, ECB, EXN.
        destruct k as [|k].
        + first [if_false | (brF_f B9; clear B9)].
          zstep.
          unfold id in KH.
          assert (EL : Z.to_nat L = S (Z.to_nat i)) by lia.
          assert (EOL : Z.to_nat (off + L) = (Z.to_nat off + Z.to_nat i + 1)%nat) by lia.
          lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
            eapply sa27s6f_evtF_eq; [eapply (KH mm)| sa27f_meq] end.
          * rewrite EL, sa27_fb_snoc. cbn [snd]. rewrite <- EXI, <- EXN. vat_close. exact V1.
          * rewrite EL, sa27_fb_snoc, EOL. cbn [fst]. rewrite <- EXI, <- EFI, <- EXN, map_app. cbn [map].
            rewrite <- (sa27_cbs_step bs (map (Z_to_bv 8) Fi) (Z.to_nat off) (Z.to_nat i) _ LM LB), <- ECB. exact CPY2.
          * exact MU.
          * exact WM.
          * exact MI.
        + first [if_true | (brF_t B9; clear B9)].
          unfold id in IH.
          lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
            eapply sa27s6f_evtF_eq; [eapply (IH (i + 1) mm)| sa27f_meq] end.
          * clear. lia.
          * clear - I0. lia.
          * clear - IK. lia.
          * rewrite EI, sa27_fb_snoc. cbn [snd]. rewrite <- EXI, <- EXN. vat_close. exact V1.
          * rewrite EI, sa27_fb_snoc. cbn [fst]. rewrite <- EXI, <- EFI, <- EXN, map_app. cbn [map].
            replace (Z.to_nat (off + (i + 1))) with (Z.to_nat off + Z.to_nat i + 1)%nat by lia.
            rewrite <- (sa27_cbs_step bs (map (Z_to_bv 8) Fi) (Z.to_nat off) (Z.to_nat i) _ LM LB), <- ECB. exact CPY2.
          * exact SZV.
          * exact SZU.
          * exact MI.
          * exact MU.
          * exact WM.
      - assert (KR : 1 <= ks <= 7) by (clear - AOK KN; destruct AOK as [A0|(A1 & A2)]; lia).
        rewrite (sxb_small ks) by lia.
        zstep. brF_t K3. clear K3.
        zstep. zstep.
        rewrite (lts_land7 (C + j) ks)
          by (clear - AOK KR OFF I0 C0 C47 OIN EJ JR; try (destruct AOK as [A0|(A1 & A2)]); lia).
        try (lazymatch goal with |- context [if true then ?a else ?c] => change (if true then a else c) with a end).
        zstep. zstep.
        match goal with |- context [Z_to_bv 64 ?e] => lazymatch e with context [k] =>
          replace e with (Z.of_nat k)
            by (clear - IK OL C0 C47 OFF I0; rewrite ?Zpos_P_of_succ_nat in *; rewrite ?Z.mod_small by lia; lia) end end.
        zstep.
        pose proof (u8arr_write psegsAS _ _ _ j (Z_to_bv 8 (DslState.fill_byte xn)) DA ltac:(rewrite LEN; lia)) as DA2.
        clear DA CPY.
        hideH RVu. hideH RCu. hideH HO. hideH EI. hideH LB. hideH LM. hideH FL. hideH LEN. hideH SL. hideH EJ.
        unfold id in SVRC, CV. zstep.
        rewrite sa27s6f_le1_lit by exact MR. rewrite (sa27_fb_mach xn XNR).
        store_done. hideH SVRC. hideH CV.
        unfold id in RVu, RCu, HO, EI, LB, LM, FL, LEN, SL, EJ2. clear EJ JR. subst j.
        pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as CPY2. rewrite upd_length, LEN, Nat2Z.id in CPY2. clear DA2.
        zstep. zstep.
        unfold id in EXI, EFI, ECB, EXN.
        destruct k as [|k].
        + first [if_false | (brF_f B9; clear B9)].
          zstep.
          unfold id in KH.
          assert (EL : Z.to_nat L = S (Z.to_nat i)) by lia.
          assert (EOL : Z.to_nat (off + L) = (Z.to_nat off + Z.to_nat i + 1)%nat) by lia.
          lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
            eapply sa27s6f_evtF_eq; [eapply (KH mm)| sa27f_meq] end.
          * rewrite EL, sa27_fb_snoc. cbn [snd]. rewrite <- EXI, <- EXN. vat_close. exact V1.
          * rewrite EL, sa27_fb_snoc, EOL. cbn [fst]. rewrite <- EXI, <- EFI, <- EXN, map_app. cbn [map].
            rewrite <- (sa27_cbs_step bs (map (Z_to_bv 8) Fi) (Z.to_nat off) (Z.to_nat i) _ LM LB), <- ECB. exact CPY2.
          * exact MU.
          * exact WM.
          * exact MI.
        + first [if_true | (brF_t B9; clear B9)].
          unfold id in IH.
          lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
            eapply sa27s6f_evtF_eq; [eapply (IH (i + 1) mm)| sa27f_meq] end.
          * clear. lia.
          * clear - I0. lia.
          * clear - IK. lia.
          * rewrite EI, sa27_fb_snoc. cbn [snd]. rewrite <- EXI, <- EXN. vat_close. exact V1.
          * rewrite EI, sa27_fb_snoc. cbn [fst]. rewrite <- EXI, <- EFI, <- EXN, map_app. cbn [map].
            replace (Z.to_nat (off + (i + 1))) with (Z.to_nat off + Z.to_nat i + 1)%nat by lia.
            rewrite <- (sa27_cbs_step bs (map (Z_to_bv 8) Fi) (Z.to_nat off) (Z.to_nat i) _ LM LB), <- ECB. exact CPY2.
          * exact SZV.
          * exact SZU.
          * exact MI.
          * exact MU.
          * exact WM.
    Qed.
  End Loop.


  Lemma sa27_shr168 : forall a, Z.shiftr (a + 168) 3 = Z.shiftr a 3 + 21.
  Proof.
    intros a. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    replace (a + 168) with (a + 21 * 8) by lia. rewrite Z.div_add by lia. reflexivity.
  Qed.

  Lemma sa27_set_rng_id : forall v : vmc, set_rng v (mv_rng v) = v.
  Proof. intros v. destruct v. reflexivity. Qed.

   
  Ltac sa27m_zfix :=
    rewrite ?sa27_shr168;
    repeat match goal with |- context [?a mod 18446744073709551616] => rewrite (Z.mod_small a 18446744073709551616) by lia end;
    rewrite ?sa27_shr168;
    lia.

  Ltac sa27m_meq :=
    first [ reflexivity
          | f_equal; try reflexivity; try (cbv beta delta [mkR]);
            repeat (match goal with |- TNode _ _ _ = TNode _ _ _ => f_equal | |- Some _ = Some _ => f_equal end);
            try reflexivity;
            try (lazymatch goal with |- Z_to_bv 64 _ = Z_to_bv 64 _ => f_equal; sa27m_zfix end) ].

  Lemma sa27_s6f : sa27_s6f_stmt.
  Proof.
    unfold sa27_s6f_stmt.
    intros Q RNG SP S1 vA C off nn l16m mk fl v bs m F fc x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x23 x25
      x28 x29 x30 x31 NP OFFR L16 MKR FLR SL VWF AL V0 SZ0 RV MI CPY SZC RC C40 CV CS VS HS1 S1T FS FV FVS FC FCS K.
    unfold VSIZE in *.
    pose proof (rw_cells_bound _ _ _ _ C40) as C40B. cbn [cells_size csize Nat.add] in C40B.
    assert (SHBp : 0 < SHB) by (unfold SHB; lia).
    assert (OFF : 0 <= off) by lia.
    pose proof (A_hgetA.amem_rng_bnd _ _ RV) as [VA0 VA47].
    pose proof (A_hgetA.nshz_alA vA 81 ltac:(lia) AL ltac:(lia)) as N81. change (8 * 81) with 648 in N81.
    change (Z.to_nat 81) with 81%nat in N81.
    pose proof (A_hgetA.shadow_topA vA 648 RV ltac:(lia)) as [SV0 SVT].
    rewrite N81 in SVT. change (Z.of_nat 81) with 81 in SVT.
    pose proof SZ0 as SZV. unfold shz0 in SZV. rewrite N81 in SZV.
    rewrite N81 in FVS. change (Z.of_nat 81) with 81 in FVS.
    pose proof (A_hgetA.amem_rng_bnd _ _ RC) as [C0 C47].
    pose proof (A_hgetA.shadow_topA C nn RC NP) as [SP0 SPT].
    pose proof SZC as (r & LAST & SZU).
    pose proof (A_hgetA.shz_len_divA C nn r ltac:(lia) NP) as NBv.
    rewrite (A_hgetA.nshz_lenA C nn r ltac:(lia) NP) in SPT, FCS.
    unfold shadow_of in SZV, SZU, FVS, FCS, SV0, SVT, SP0, SPT.
    set (NB := Z.of_nat (length (shz_bytes C nn r))) in *.
    assert (HNB : Z.of_nat (length (shz_bytes C nn r)) = NB) by reflexivity.
    clearbody NB. assert (NBR : id (NB = (C + nn - 1) / 8 - C / 8 + 1)) by exact NBv. clear NBv.
    set (SPB := Z.shiftr C 3 + SHB) in *; assert (EPB : id (SPB = Z.shiftr C 3 + SHB)) by reflexivity; clearbody SPB.
    set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV.
    assert (ESV0 : SV = Z.shiftr vA 3 + SHB) by exact ESV.
    pose proof SVT as SVTu. pose proof SPT as SPTu. unfold HIGHMEM_LO in SVTu, SPTu.
    pose proof (wf_rng _ VWF) as X0.
    set (L := sa27_lenf l16m off nn) in *.
    assert (LR : 1 <= L /\ off + L <= nn) by (unfold L, sa27_lenf; destruct (Z.ltb_spec l16m (nn - off)); lia).
    destruct LR as [LP OL].
    assert (V0' : VAT psegsAS m vA (set_rng v (snd (DslState.fill_bytes (Z.to_nat 0) (mv_rng v) []))))
      by (rewrite <- (sa27_set_rng_id v) in V0; exact V0).
    assert (CPY' : rw_cells psegsAS m C [CB (Z.to_nat nn)
             (firstn (Z.to_nat off) bs ++ map (Z_to_bv 8) (fst (DslState.fill_bytes (Z.to_nat 0) (mv_rng v) []))
              ++ skipn (Z.to_nat (off + 0)) bs)])
      by (rewrite Z.add_0_r; change (fst (DslState.fill_bytes (Z.to_nat 0) (mv_rng v) [])) with (@nil Z);
          cbn [map app]; rewrite firstn_skipn; exact CPY).
    pose proof (munch_refl [(vA + 168, vA + 176); (C, C + nn)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    unfold SA27_FILL.
    zstep. zstep. zstep. zstep.
    destruct (Z.ltb_spec l16m (nn - off)) as [LT|GE].
    - brF_t B0. clear B0.
      assert (EL : l16m + 1 = L) by (unfold L, sa27_lenf; destruct (Z.ltb_spec l16m (nn - off)); lia).
      zstep. try (brF_f B1; clear B1).
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply sa27s6f_evtF_eq;
        [ eapply sa27_fill_loop with (Q := Q) (RNG := RNG) (SP := SP) (S1 := S1) (vA := vA) (C := C) (off := off) (nn := nn)
            (L := L) (mk := mk) (fl := fl) (x0 := mv_rng v) (SV := SV) (SPB := SPB) (NB := NB) (r := r) (v := v) (bs := bs)
            (m := m) (F := F) (fc := fc) (x1 := x1) (x3 := x3) (x4 := x4) (x8 := x8) (x15 := x15) (x18 := x18) (x19 := x19)
            (x22 := Z_to_bv 64 l16m) (x23 := x23) (x25 := x25) (x30 := x30) (x31 := x31) (k := Z.to_nat L) (i := 0) (m1 := m)
        | sa27m_meq ].
      all: try (first [ exact K | exact V0' | exact CPY' | exact SZV | exact SZU | exact MU | exact WM | exact MI | assumption ]).
      all: try lia.
    - brF_f B0. clear B0.
      assert (EL : nn - off = L) by (unfold L, sa27_lenf; destruct (Z.ltb_spec l16m (nn - off)); lia).
      zstep. zstep. try (brF_f B1; clear B1).
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply sa27s6f_evtF_eq;
        [ eapply sa27_fill_loop with (Q := Q) (RNG := RNG) (SP := SP) (S1 := S1) (vA := vA) (C := C) (off := off) (nn := nn)
            (L := L) (mk := mk) (fl := fl) (x0 := mv_rng v) (SV := SV) (SPB := SPB) (NB := NB) (r := r) (v := v) (bs := bs)
            (m := m) (F := F) (fc := fc) (x1 := x1) (x3 := x3) (x4 := x4) (x8 := x8) (x15 := x15) (x18 := x18) (x19 := x19)
            (x22 := Z_to_bv 64 l16m) (x23 := x23) (x25 := x25) (x30 := x30) (x31 := x31) (k := Z.to_nat L) (i := 0) (m1 := m)
        | sa27m_meq ].
      all: try (first [ exact K | exact V0' | exact CPY' | exact SZV | exact SZU | exact MU | exact WM | exact MI | assumption ]).
      all: try lia.
  Qed.
End SA27S6FPf.

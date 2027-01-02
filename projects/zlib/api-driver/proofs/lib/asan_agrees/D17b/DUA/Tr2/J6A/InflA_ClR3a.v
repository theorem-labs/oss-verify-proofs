(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_ClR3a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*                      , zlib 1.4 (minigzip ASan): CODELENS over the relation, part 3: the loop's end relation iclE
   (at icl_E +0x1b18), the stores a trip makes into the state block (have, lens[i]) over LMEMA and MFRAMEA0, and the
   literal length (iclc_lit, on InflA_Cl3a.icl_lit): from here (iclc, icl_D) with val < 16 to the loop's head (iclr)
   or its end (iclE), at IbA_ClMa.litw. ASan stores have + 1 first and lens[have] = val second. At 1.4 next is in
   frame 496 all through the loop (LMEMA), so the 1.3.1 LMEMAn forms (lmemAn_have / lmemAn_lens) are LMEMA forms
   here (InflMemS6a.lmemA_upd_have and lmemA_lens below). The 1.3.1 text was        's (          ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require Import InflA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma cells_ext : forall segs (M : word -> option byte) P st (w : nat) n f g,
  cells segs M P st w n f -> (forall i, 0 <= i < n -> f i = g i) -> cells segs M P st w n g.
Proof. intros segs M P st w n f g H E i Hi. rewrite <- (E i Hi). exact (H i Hi). Qed.

Lemma shiftr_lt : forall h b c, 0 <= c <= b -> 0 <= h < 2 ^ b -> 0 <= Z.shiftr h c < 2 ^ (b - c).
Proof.
  intros h b c Hc Hh. rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.pow_pos_nonneg 2 c ltac:(lia) ltac:(lia)).
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
  rewrite <- Z.pow_add_r by lia. replace (c + (b - c)) with b by lia. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Sto.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** the loop's end relation at icl_E (+0x1b18). The end reloads t4 / t3 / t2 from frames 112 / 456 / 480; s10 (x26)
      = ndist's shadow address and frame 504 = nlen's (the LENS-built path's DISTS call reads them), a2 (x12) = nlen
      (the LENS call's argument); next is frame 496's (LMEMA) *)
  Definition iclE (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let s := w_s w in let r := w_r w in
    LMEMA v w M /\ cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3)
    /\ MFRAMEA0 v (ir_put r) (ir_put r) M0 M /\ LXA v w /\ RGA v w /\ clkeep w0 w /\ LFIXc v R
    /\ getr R 20 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r) /\ getr R 27 = zw (ir_have r)
    /\ cell s6a_segs M (FA + 112) 8 (ir_left r)
    /\ getr R 26 = zw ((S + 152) / 2 ^ 3 + 2147450880) /\ getr R 12 = zw (is_nlen s)
    /\ cell s6a_segs M (FA + 504) 8 ((S + 148) / 2 ^ 3 + 2147450880)
    /\ is_mode s = CODELENS /\ ia_clinv s /\ is_nlen s + is_ndist s <= is_have s.

  (** a store into the state block is one of MFRAMEA0's *)
  Lemma mfa0_S : forall p M0 M a bs, MFRAMEA0 v p p M0 M -> S <= a -> a + Z.of_nat (length bs) <= S + 7176 ->
    MFRAMEA0 v p p M0 (wbytes M (zw a) bs).
  Proof using C.
    intros p M0 M a bs (Hp & HG & HE) H1 H2. pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    split; [exact Hp|]. split; [intros x Hx; apply wbytes_grows, HG, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7. rewrite wbytes_inside; [exact (HE x A1 A2 A3 A4 A5 A6 A7) | lia | lia |].
    intros Hx. apply A5. lia.
  Qed.

  (** a store into one of the frame's slots or temporaries is one of MFRAMEA0's *)
  Lemma mfa0_F : forall p M0 M a bs, MFRAMEA0 v p p M0 M -> FA <= a -> a + Z.of_nat (length bs) <= sp ->
    MFRAMEA0 v p p M0 (wbytes M (zw a) bs).
  Proof using C.
    intros p M0 M a bs (Hp & HG & HE) H1 H2.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    unfold IA_SAVE in *.
    split; [exact Hp|]. split; [intros x Hx; apply wbytes_grows, HG, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7. rewrite wbytes_inside; [exact (HE x A1 A2 A3 A4 A5 A6 A7) | lia | lia |].
    intros Hx. apply A1. lia.
  Qed.

  Lemma mfa0_trans : forall p M0 M1 M2, MFRAMEA0 v p p M0 M1 -> MFRAMEA0 v p p M1 M2 -> MFRAMEA0 v p p M0 M2.
  Proof using.
    intros p M0 M1 M2 (Hp & G1 & E1) (_ & G2 & E2). split; [exact Hp|]. split; [intros x Hx; apply G2, G1, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7. rewrite (E2 x A1 A2 A3 A4 A5 A6 A7). exact (E1 x A1 A2 A3 A4 A5 A6 A7).
  Qed.

  Lemma mfa0_refl : forall p M, MFRAMEA0 v p p M M.
  Proof using. intros p M. split; [lia|]. split; [intros x Hx; exact Hx | intros; reflexivity]. Qed.

  (** lens[i]'s store over LMEMA *)
  Lemma lmemA_lens : forall (w : iw) (M : word -> option byte) (i x : Z), LMEMA v w M -> 0 <= i < 320 ->
    arr_len (is_lens (w_s w)) = 320 -> 0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_lens (w_s w) (arr_set (is_lens (w_s w)) i x)))
      (wbytes M (zw (S + 168 + i * 2 ^ 1)) (Z_to_le_bytes 2 x)).
  Proof using C.
    intros w M i x HM Hi AL Hput.
    pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    pose proof (ia_lay v C) as (_ & _ & _ & _ & _ & S47 & _).
    replace (S + 168 + i * 2 ^ 1) with (S + 168 + 2 * i) by lia.
    apply (lmemA_sw v w _ M _ _ C HM);
      [lia | rewrite length_Z_to_le_bytes'; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | | | | | intros _; reflexivity
      | exact Hput].
    - exact (isl_scalars_lens_cell s6a_segs IA_LENFIX IA_DISTFIX M S (ISP ZP WB) (iset_head (w_s w) (ca_hd v)) i x
               (la_sc _ _ _ HM) ltac:(lia) ltac:(unfold isl_SIZE; lia) Hi).
    - pose proof (cells_write_cell s6a_segs M (S + 168) 2 2 320 _ i x (la_lens _ _ _ HM)
                    ltac:(cbn; lia) Hi ltac:(lia) ltac:(lia)) as H.
      apply (cells_ext _ _ _ _ _ _ _ _ H). intros j Hj. cbn [iset_lens is_lens wset_r w_s].
      destruct (Z.eq_dec j i) as [E|Hne].
      + subst j. rewrite Z.eqb_refl. rewrite arr_get_set_same by lia. reflexivity.
      + rewrite (proj2 (Z.eqb_neq j i) Hne). rewrite arr_get_set_other by lia. reflexivity.
    - apply cells_write_other;
        [exact (la_work _ _ _ HM) | cbn; lia | lia | lia | lia | rewrite length_Z_to_le_bytes'; cbn; lia
        | rewrite length_Z_to_le_bytes'; cbn; lia].
    - apply cells_write_other;
        [exact (la_codes _ _ _ HM) | cbn; lia | lia | lia | lia | rewrite length_Z_to_le_bytes'; cbn; lia
        | rewrite length_Z_to_le_bytes'; cbn; lia].
  Qed.
End Sto.

Section Lit.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** litw as the walk's stores make it: have first, then lens[have] *)
  Lemma litw_eq : forall here w, 0 <= code_val here < 16 -> 0 <= is_have (w_s w) < 2 ^ 31 ->
    0 <= code_bits here <= ir_bits (w_r w) -> ir_bits (w_r w) < 64 ->
    litw here w
    = wset_r (wset_s (wset_s w (iset_have (w_s w) (is_have (w_s w) + 1)))
                     (iset_lens (iset_have (w_s w) (is_have (w_s w) + 1))
                                (arr_set (is_lens (w_s w)) (is_have (w_s w)) (code_val here))))
             (irset_bits (irset_hold (w_r w) (Z.shiftr (ir_hold (w_r w)) (code_bits here)))
                         (ir_bits (w_r w) - code_bits here)).
  Proof using.
    intros here w Hv Hh Hb Hb64. unfold litw, dropw. destruct w as [s c r]. cbn [w_s w_r w_c wset_r wset_s] in *.
    rewrite (wrap16_id (code_val here)) by lia. rewrite (wrap32_id (ir_bits r - code_bits here)) by lia.
    cbn [is_have iset_lens]. rewrite (wrap32_id (is_have s + 1)) by lia. reflexivity.
  Qed.

  (** a literal length: lens[have] = val, have + 1, DROPBITS(here.bits); the loop's check *)
  Lemma iclc_lit : forall (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word) (M : word -> option byte)
                          (here : Z),
    iclc v w0 M0 w R M here -> code_val here < 16 -> ia_clinv (w_s (litw here w)) ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw icl_D) M s6a_rom)
                    (mkst R' (zw (if is_have (w_s (litw here w)) <? is_nlen (w_s w) + is_ndist (w_s w)
                                  then icl_H else icl_E)) M' s6a_rom)
      /\ (if is_have (w_s (litw here w)) <? is_nlen (w_s w) + is_ndist (w_s w)
          then iclr v w0 M0 (litw here w) R' M' else iclE v w0 M0 (litw here w) R' M').
  Proof using C FP.
    intros w0 M0 w R M here HC Hv CI'.
    destruct HC as (HM & C488 & MF & HX & RG & KP & HF & G20 & G6 & G27 & C112 & G15 & G17 & G16 & G5 & G14 & G26
                    & G12 & C504 & Hm & CI & Hlt & (ix & G29 & Bix & Eix) & G13 & Rh & Hcb & Hcbb).
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (la_codes _ _ _ HM) as TAB. pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (la_nextc _ _ _ HM) as C496.
    pose proof (ia_fs v _ M 208 _ HM ltac:(unfold ia_fslots; ia_inl)) as C216.
    pose proof (ia_fs v _ M 400 _ HM ltac:(unfold ia_fslots; ia_inl)) as C408.
    assert (WS : forall y : word, S + 156 <= bv_unsigned y < S + 808 -> M y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    pose proof HF as ((F2 & F8 & F9 & F18 & F25 & F23 & F20 & F3 & F4 & F1 & F31 & F10) & F30).
    pose proof RG as (Rn & Rh0 & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    pose proof CI as (CnL & CnD & CH & Cok & Crep & Clb & CL15 & AL & AW & AC & AR).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    assert (H64 : 0 <= ir_hold (w_r w) < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Rhold|]. apply Z.pow_le_mono_r; lia. }
    assert (Hp10 : 2 ^ is_lenbits (w_s w) <= 1024) by (change 1024 with (2 ^ 10); apply Z.pow_le_mono_r; lia).
    subst here.
    pose proof (icl_lit M R FA S (ir_hold (w_r w)) (ir_bits (w_r w)) ix (code_bits (arr_get (is_codes (w_s w)) ix))
                  (is_have (w_s w)) (is_nlen (w_s w) + is_ndist (w_s w)) (ir_have (w_r w)) (I0 + ir_next (w_r w))
                  (arr_get (is_codes (w_s w)))) as W.
    iaA_feedq W.
    destruct W as (R' & MS & R'_20 & R'_19 & R'_17 & R'_7 & R'_28 & FR').
    set (here := arr_get (is_codes (w_s w)) ix) in *.
    pose proof (code_val_bound here) as Hvb.
    rewrite (litw_eq here w ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) in CI' |- *.
    cbn [wset_r wset_s w_s w_r w_c is_have iset_lens iset_have is_nlen is_ndist] in CI' |- *.
    exists R', (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1)))
                       (zw (S + 168 + is_have (w_s w) * 2 ^ 1)) (Z_to_le_bytes 2 (code_val here))).
    split; [exact MS|].
    (* the parts both ends share *)
    set (s1 := iset_have (w_s w) (is_have (w_s w) + 1)) in *.
    assert (HM1 : LMEMA v (wset_s w s1) (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1))))
      by (exact (lmemA_upd_have v w M _ C HM Rput)).
    pose proof (lmemA_lens v C (wset_s w s1) _ (is_have (w_s w)) (code_val here) HM1 ltac:(lia) AL Rput) as HM2.
    cbn [wset_s w_s w_r] in HM2.
    assert (HM3 : forall r', ir_next r' = ir_next (w_r w) -> ir_put r' = ir_put (w_r w) -> ir_out r' = ir_out (w_r w) ->
              ir_ret r' = ir_ret (w_r w) ->
              LMEMA v (wset_r (wset_s (wset_s w s1) (iset_lens s1 (arr_set (is_lens (w_s w)) (is_have (w_s w))
                                                                          (code_val here)))) r')
                (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1)))
                        (zw (S + 168 + is_have (w_s w) * 2 ^ 1)) (Z_to_le_bytes 2 (code_val here))))
      by (intros r' E0 E1 E2 E3; exact (lmemA_rset v _ r' _ HM2 E0 E1 E2 E3)).
    assert (MF2 : MFRAMEA0 v (ir_put (w_r w)) (ir_put (w_r w)) M0
                    (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1)))
                            (zw (S + 168 + is_have (w_s w) * 2 ^ 1)) (Z_to_le_bytes 2 (code_val here)))).
    { apply mfa0_S; [exact C | apply mfa0_S; [exact C | exact MF | lia | rewrite length_Z_to_le_bytes'; cbn; lia]
                    | lia | rewrite length_Z_to_le_bytes'; cbn; lia]. }
    assert (Wo : forall a n y, 0 <= a -> a + Z.of_nat n <= 2 ^ 64 -> (a + Z.of_nat n <= S \/ S + 7176 <= a) ->
                   cell s6a_segs M a n y ->
                   cell s6a_segs (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1)))
                                         (zw (S + 168 + is_have (w_s w) * 2 ^ 1)) (Z_to_le_bytes 2 (code_val here))) a n y).
    { intros a n y Ha0 Ha1 Ha Cy.
      apply cell_write_other; [apply cell_write_other; [exact Cy | ..] | ..]; rewrite ?length_Z_to_le_bytes'; cbn; lia. }
    assert (RG' : RGA v (wset_r (wset_s (wset_s w s1) (iset_lens s1 (arr_set (is_lens (w_s w)) (is_have (w_s w))
                                                                         (code_val here))))
                                (irset_bits (irset_hold (w_r w) (Z.shiftr (ir_hold (w_r w)) (code_bits here)))
                                            (ir_bits (w_r w) - code_bits here)))).
    { unfold RGA. cbn [wset_r wset_s w_s w_r w_c irset_bits irset_hold ir_next ir_have ir_bits ir_hold ir_left ir_put].
      pose proof (shiftr_lt (ir_hold (w_r w)) (ir_bits (w_r w)) (code_bits here) ltac:(lia) Rhold).
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ Rin))))))); lia. }
    assert (HF' : LFIXc v R') by (unfold LFIXc, LFIXcp; iaA_keepr; exact HF).
    assert (G20' : getr R' 20 = zw (Z.shiftr (ir_hold (w_r w)) (code_bits here))).
    { rewrite R'_20. f_equal. rewrite Z.shiftr_div_pow2 by lia. reflexivity. }
    destruct (Z.ltb_spec (is_have (w_s w) + 1) (is_nlen (w_s w) + is_ndist (w_s w))) as [Hl1|Hg1].
    - (* back to the loop's head *)
      unfold iclr. cbv zeta. cbn [wset_r wset_s w_s w_r w_c irset_bits irset_hold ir_next ir_have ir_bits ir_hold
                                    ir_left ir_put is_mode is_nlen is_ndist is_have is_lenbits iset_lens iset_have].
      split; [apply HM3; reflexivity|]. split; [apply Wo; [lia | cbn; lia | cbn; lia | exact C488]|].
      split; [exact MF2|]. split; [exact HX|]. split; [exact RG'|].
      split; [exact KP|]. split; [exact HF'|].
      split; [exact G20'|]. split; [rewrite R'_19; reflexivity|].
      split; [exact R'_7|]. split; [iaA_keepr; exact G27|]. split; [exact R'_28|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | exact C112]|].
      split; [iaA_keepr; exact G15|]. split; [exact R'_17|]. split; [iaA_keepr; exact G16|].
      split; [iaA_keepr; exact G5|]. split; [iaA_keepr; exact G14|]. split; [iaA_keepr; exact G26|].
      split; [iaA_keepr; exact G12|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | exact C504]|].
      split; [exact Hm | exact CI'].
    - (* the loop's end *)
      unfold iclE. cbv zeta. cbn [wset_r wset_s w_s w_r w_c irset_bits irset_hold ir_next ir_have ir_bits ir_hold
                                    ir_left ir_put is_mode is_nlen is_ndist is_have is_lenbits iset_lens iset_have].
      split; [apply HM3; reflexivity|]. split; [apply Wo; [lia | cbn; lia | cbn; lia | exact C488]|].
      split; [exact MF2|]. split; [exact HX|]. split; [exact RG'|].
      split; [exact KP|]. split; [exact HF'|].
      split; [exact G20'|]. split; [rewrite R'_19; reflexivity|]. split; [iaA_keepr; exact G27|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | exact C112]|].
      split; [iaA_keepr; exact G26|]. split; [iaA_keepr; exact G12|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | exact C504]|].
      split; [exact Hm|]. split; [exact CI' | unfold s1; cbn [is_have is_nlen is_ndist iset_have]; lia].
  Qed.
End Lit.
End FXG.

(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, second mechanical pass: 3 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part:  *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_StA1a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G3 (       ,           ;          ): STORED on the walk relation, part 1: BYTEBITS and
   NEEDBITS(32) against the model, in InflGzTmA2's form over InflA_St1a's walks and InflGzTmA2.gloop:
   - ssh / sse: the relation at the loop's head (+0xb04; a1 = a3 = next, a4 = bits) and at the check (+0x1184);
   - ist_trip, ist_dryR, ist_loopn (frame 496 stale: the loop keeps next in s5);
   - ist_nb: from the arm (+0xae4) to the check or inf_leave, against the model's NEEDBITS 32 (mkW s c (r_bb r))
     (J6U/InflA_Stored's r_bb = BYTEBITS). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflA_Stored.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_StLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_St1a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module SD := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflA_Stored.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section StL.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** at the loop's head *)
  Definition ssh (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    LFIXA v R /\ getr R 26 = zw (I0 + ir_next r) /\ getr R 27 = zw (ir_have r) /\ getr R 20 = zw (ir_hold r)
    /\ getr R 19 = zw (ir_bits r) /\ getr R 29 = zw (ir_left r)
    /\ getr R 11 = zw (I0 + ir_next r) /\ getr R 13 = zw (I0 + ir_next r) /\ getr R 14 = zw (ir_bits r)
    /\ RGA v w /\ ir_bits r <= 31.

  (** at the check (+0x1184) *)
  Definition sse (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    LFIXA v R /\ getr R 26 = zw (I0 + ir_next r) /\ getr R 27 = zw (ir_have r) /\ getr R 20 = zw (ir_hold r)
    /\ getr R 19 = zw (ir_bits r) /\ getr R 29 = zw (ir_left r) /\ RGA v w /\ 32 <= ir_bits r.

  (** one byte from the head *)
  Lemma ist_trip : forall (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word) (M : word -> option byte),
    ssh (mkW s c r) R -> ir_have r <> 0 -> shz s6a_segs M I0 NI ->
    cell s6a_segs M (I0 + ir_next r) 1 (arr_get (ic_input c) (ir_next r)) ->
    exists R',
      (ir_bits r <= 23 /\ mstepsF s6a_segs RNG (mkst R (zw ist_H) M s6a_rom) (mkst R' (zw ist_H) M s6a_rom)
       /\ ssh (pull1 (mkW s c r)) R')
      \/ (24 <= ir_bits r /\ mstepsF s6a_segs RNG (mkst R (zw ist_H) M s6a_rom) (mkst R' (zw ist_X) M s6a_rom)
          /\ sse (pull1 (mkW s c r)) R').
  Proof using C FP.
    intros s c r R M HT H0 Zi Cb.
    destruct HT as (HF & G21 & G24 & G26 & G19 & G30 & G11 & G13 & G14 & RG & Hb31).
    cbn [w_r] in G21, G24, G26, G19, G30, G11, G13, G14, Hb31.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    destruct (RGA_pull1 v C (mkW s c r) RG ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
      as (RG1 & Ehold & Ebits & Ehave & Enext & Hbyte).
    cbn [w_r w_c] in Ehold, Ebits, Ehave, Enext, Hbyte.
    pose proof (ia_fpI4 v RNG FP C ltac:(lia)) as FpI. pose proof (ia_fpIs4 v RNG FP C ltac:(lia)) as FpIs.
    destruct (Z_le_gt_dec (ir_bits r) 23) as [B23|B24].
    - destruct (ist_step_h M R (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r) (arr_get (ic_input c) (ir_next r))
                  I0 NI G11 G13 G14 G21 G19 G24 F25 G26 Rhold ltac:(lia) ltac:(lia) Hbyte ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) Zi Cb RNG FpI FpIs B23)
        as (R' & MS & R'_26 & R'_19 & R'_14 & R'_24 & R'_21 & R'_11 & R'_13 & FR).
      exists R'. left. split; [exact B23|]. split; [exact MS|].
      unfold ssh. cbv zeta.
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [rewrite R'_21, Enext; f_equal; lia|].
      split; [rewrite R'_24, Ehave; reflexivity|].
      split; [rewrite R'_26, Ehold; reflexivity|].
      split; [rewrite R'_19, Ebits; reflexivity|].
      split; [iaA_keepr; exact G30|].
      split; [rewrite R'_11, Enext; f_equal; lia|].
      split; [rewrite R'_13, Enext; f_equal; lia|].
      split; [rewrite R'_14, Ebits; reflexivity|].
      split; [exact RG1 | rewrite Ebits; lia].
    - destruct (ist_step_e M R (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r) (arr_get (ic_input c) (ir_next r))
                  I0 NI G11 G13 G14 G21 G19 G24 F25 G26 Rhold ltac:(lia) ltac:(lia) Hbyte ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) Zi Cb RNG FpI FpIs ltac:(lia))
        as (R' & MS & R'_26 & R'_19 & R'_14 & R'_24 & R'_21 & R'_11 & R'_13 & FR).
      exists R'. right. split; [lia|]. split; [exact MS|].
      unfold sse. cbv zeta.
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [rewrite R'_21, Enext; f_equal; lia|].
      split; [rewrite R'_24, Ehave; reflexivity|].
      split; [rewrite R'_26, Ehold; reflexivity|].
      split; [rewrite R'_19, Ebits; reflexivity|].
      split; [iaA_keepr; exact G30|].
      split; [exact RG1 | rewrite Ebits; lia].
  Qed.

  (** have = 0 at the head: to inf_leave *)
  Lemma ist_dryR : forall (w0 : iw) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word)
                          (M : word -> option byte),
    ssh (mkW s c r) R -> ir_have r = 0 -> LMEMA v w0 M -> ir_ret (w_r w0) = ir_ret r ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ist_H) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ LREGA_leave v (mkW s c r) R'.
  Proof using C FP.
    intros w0 s c r R M HT H0 HM Ert.
    destruct HT as (HF & G21 & G24 & G26 & G19 & G30 & G11 & G13 & G14 & RG & Hb31).
    cbn [w_r] in G21, G24, G26, G19, G30, G11, G13, G14, Hb31.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpZs v RNG FP C) as FpZs.
    assert (G24' : getr R 27 = zw 0) by (rewrite G24, H0; reflexivity).
    destruct (ist_dry RNG M R G24') as (R1 & MS1 & FR1).
    pose proof (la_retc _ _ _ HM) as C296. rewrite Ert in C296.
    pose proof (cell_mod s6a_segs M (FA + 288) 8 _ (ir_ret r mod 2 ^ 64) C296
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C296'.
    assert (Hrt : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    pose proof (ia_fs v _ _ 360 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
    rewrite ShadowSym.shadow_of_div in C368.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    (* zlib 1.4 (                 ): STORED's dry leave is TABLE's stub +0x4890, InflA_Ll5a.ia_leave_tab (the same
       shape as the header family's ios_leave); its premises fed by search *)
    pose proof (ia_fs v _ _ 456 _ HM ltac:(unfold ia_fslots; ia_inl)) as C440.
    pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs. pose proof (ia_fpZ v RNG FP) as FpZ.
    assert (F9' : getr R1 9 = zw FA) by (rewrite FR1; exact F9).
    assert (F25' : getr R1 21 = zw SHB) by (rewrite FR1; exact F25).
    assert (G13' : getr R1 13 = zw (I0 + ir_next r)) by (rewrite FR1; exact G13).
    pose proof (ia_leave_tab M R1 FA S ZP (ir_ret r mod 2 ^ 64)) as W. iaA_feed W.
    specialize (W (I0 + ir_next r)). iaA_feed W.
    destruct W as (R2 & MS2 & R2_21 & R2_27 & FR2).
    exists R2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]. cbn [w_r].
    split; [rewrite ?FR2 by reflexivity; rewrite ?FR1; repeat split; assumption|].
    split; [split; [exact R2_21|]; split; [rewrite FR2 by reflexivity; rewrite FR1; exact G24|];
            split; [rewrite FR2 by reflexivity; rewrite FR1; exact G26|];
            split; [rewrite FR2 by reflexivity; rewrite FR1; exact G19
                   | rewrite FR2 by reflexivity; rewrite FR1; exact G30]|].
    rewrite R2_27. apply zw_neg_mod.
  Qed.

  (** NEEDBITS(32) from the head, frame 496 maybe stale *)
  Lemma ist_loopn : forall (s : inflate_state) (c : icall) (r : iregs) (n0 : Z) (R : bvmap 5 word)
                           (M : word -> option byte),
    LMEMA v (mkW s c (irset_next r n0)) M -> ssh (mkW s c r) R ->
    exists R' r1,
      ((NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c r1)
        /\ mstepsF s6a_segs RNG (mkst R (zw ist_H) M s6a_rom) (mkst R' (zw ist_X) M s6a_rom)
        /\ sse (mkW s c r1) R')
       \/ (NEEDBITS 32 (mkW s c r) = ALeave (mkW s c r1)
           /\ mstepsF s6a_segs RNG (mkst R (zw ist_H) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
           /\ LREGA_leave v (mkW s c r1) R'))
      /\ ir_put r1 = ir_put r /\ ir_out r1 = ir_out r /\ ir_ret r1 = ir_ret r /\ ir_in r1 = ir_in r
      /\ ir_left r1 = ir_left r.
  Proof using C FP.
    intros s c r n0 R M HM HT1.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HT1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & RG0 & Hb31). cbn [w_r] in Hb31.
    pose proof RG0 as (_ & _ & _ & Rb0 & _). cbn [w_r] in Rb0.
    pose proof (la_sh _ _ _ HM) as (_ & _ & Zi & _).
    set (P := fun (w : iw) (Rx : bvmap 5 word) => w_s w = s /\ w_c w = c /\ ir_ret (w_r w) = ir_ret r /\ ssh w Rx).
    assert (HP0 : P (mkW s c r) R) by (unfold P; cbn [w_s w_c w_r]; split; [reflexivity|]; split; [reflexivity|];
                                       split; [reflexivity | exact HT1]).
    destruct (gloop v RNG 32 ist_H ist_X M P sse
                ltac:(intros w Rx (_ & _ & _ & HT); pose proof HT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B);
                      cbv zeta in B; lia)
                ltac:(intros [s' c' r'] Rx (_ & _ & _ & HT) Hh;
                      pose proof HT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & RG & B); cbv zeta in B; cbn [w_r] in B, Hh;
                      pose proof RG as (_ & Rh & _ & Rb & _); cbn [w_r] in Rh, Rb;
                      destruct (RGA_pull1 v C (mkW s' c' r') RG ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
                        as (_ & _ & Eb & _); cbn [w_r] in Eb |- *; exact Eb)
                ltac:(intros [s' c' r'] Rx (Es & Ec & Er & HT) Hh; cbn [w_s w_c w_r] in Es, Ec, Er, Hh; subst s' c';
                      pose proof HT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & RG & B); cbv zeta in B; cbn [w_r] in B;
                      pose proof RG as (Rn & Rh & Rnh & _); cbn [w_r] in Rn, Rh, Rnh;
                      pose proof (lmemA_in_at v _ M (ir_next r') HM ltac:(lia)) as Cb; cbn [w_c] in Cb;
                      destruct (RGA_pull1 v C (mkW s c r') RG ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
                        as (_ & _ & Eb & _); cbn [w_r] in Eb;
                      destruct (ist_trip s c r' Rx M HT Hh (Zi ltac:(lia)) Cb) as (R' & [(B7 & MS & HT') | (B8 & MS & HE')]);
                      exists R'; [left | right]; (split; [cbn [w_r]; rewrite Eb; lia|]); (split; [exact MS|]);
                      [unfold P; cbn [pull1 w_s w_c w_r wset_r ir_ret]; split; [reflexivity|]; split; [reflexivity|];
                       split; [exact Er | exact HT'] | exact HE'])
                ltac:(intros [s' c' r'] Rx (Es & Ec & Er & HT) Hh; cbn [w_s w_c w_r] in Es, Ec, Er, Hh; subst s' c';
                      exact (ist_dryR (mkW s c (irset_next r n0)) s c r' Rx M HT Hh HM
                               ltac:(cbn [w_r ir_ret irset_next]; symmetry; exact Er)))
                8%nat (mkW s c r) R HP0 ltac:(cbn [w_r]; pose proof RG0 as (_ & _ & _ & Rb & _); cbn [w_r] in Rb; lia))
      as (R' & [s1 c1 r1] & RES & Es & Ec & Ep & Eo & Er & Ei & El).
    cbn [w_s w_c w_r] in Es, Ec, Ep, Eo, Er, Ei, El. subst s1 c1.
    exists R', r1. split; [| repeat split; assumption].
    unfold NEEDBITS. exact RES.
  Qed.

  (** BYTEBITS's closed form (J6U's r_bb_small) *)
  Definition rbb (r : iregs) : iregs :=
    mkIR (ir_next r) (ir_have r) (ir_put r) (ir_left r) (ir_hold r / 2 ^ (ir_bits r mod 8))
         (ir_bits r - ir_bits r mod 8) (ir_in r) (ir_out r) (ir_ret r).

  Lemma rbb_facts : forall s c r, RGA v (mkW s c r) ->
    SD.r_bb r = rbb r /\ RGA v (mkW s c (rbb r)) /\ Z.shiftr (ir_hold r) (Z.land (ir_bits r) 7) = ir_hold (rbb r)
    /\ ir_bits r - Z.land (ir_bits r) 7 = ir_bits (rbb r) /\ 0 <= ir_bits r mod 8 < 8
    /\ (32 <= ir_bits r -> 32 <= ir_bits (rbb r)) /\ (ir_bits r < 32 -> ir_bits (rbb r) < 32).
  Proof using.
    intros s c r RG. pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    destruct (SD.r_bb_small r Rb Rhold) as (Ebb & Hhb & Hm8 & Hml).
    assert (L7 : Z.land (ir_bits r) 7 = ir_bits r mod 2 ^ 3) by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
    pose proof (Z.div_mod (ir_bits r) 8 ltac:(lia)) as DM.
    split; [exact Ebb|].
    split.
    { unfold RGA, rbb. cbv zeta. cbn [w_s w_c w_r ir_next ir_have ir_put ir_left ir_hold ir_bits].
      refine (conj Rn (conj Rh (conj Rnh (conj _ (conj Hhb (conj Rlf (conj Rput Rin))))))). lia. }
    split; [unfold rbb; cbn [ir_hold]; rewrite L7, Z.shiftr_div_pow2 by lia; reflexivity|].
    split; [unfold rbb; cbn [ir_bits]; rewrite L7; reflexivity|].
    split; [exact Hm8|].
    split; intros B; unfold rbb; cbn [ir_bits]; lia.
  Qed.

  (** from the arm: BYTEBITS, then NEEDBITS(32) to the check or inf_leave *)
  Lemma ist_nb : forall (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word) (M : word -> option byte),
    LMEMA v (mkW s c r) M -> LFIXA v R -> LVARSA v (mkW s c r) R -> RGA v (mkW s c r) ->
    exists R' r1,
      ((NEEDBITS 32 (mkW s c (SD.r_bb r)) = ARun tt (mkW s c r1)
        /\ mstepsF s6a_segs RNG (mkst R (zw (pca_arm STORED)) M s6a_rom) (mkst R' (zw ist_X) M s6a_rom)
        /\ sse (mkW s c r1) R')
       \/ (NEEDBITS 32 (mkW s c (SD.r_bb r)) = ALeave (mkW s c r1)
           /\ mstepsF s6a_segs RNG (mkst R (zw (pca_arm STORED)) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
           /\ LREGA_leave v (mkW s c r1) R'))
      /\ ir_put r1 = ir_put r /\ ir_out r1 = ir_out r /\ ir_ret r1 = ir_ret r /\ ir_in r1 = ir_in r
      /\ ir_left r1 = ir_left r.
  Proof using C FP.
    intros s c r R M HM HF HV RG.
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    destruct (rbb_facts s c r RG) as (Ebb & RGb & Eh & Eb & Hm8 & B32 & B31).
    rewrite Ebb. rewrite <- ist_A_eq.
    assert (Hh64 : 0 <= ir_hold r < 2 ^ 64).
    { pose proof (Z.pow_le_mono_r 2 (ir_bits r) 64 ltac:(lia) ltac:(lia)). lia. }
    destruct (Z_le_gt_dec 32 (ir_bits r)) as [GE|LT].
    { destruct (ist_bb_big RNG M R (ir_hold r) (ir_bits r) V26 V19 Hh64 ltac:(lia)) as (R1 & MS1 & R1_26 & R1_19 & FR1).
      exists R1, (rbb r). split; [left|].
      - split; [exact (needbits_k_done 8 32 (mkW s c (rbb r)) ltac:(cbn [w_r]; exact (B32 GE)))|].
        split; [exact MS1|].
        unfold sse. cbv zeta. cbn [w_r].
        split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
        split; [iaA_keepr; unfold rbb; cbn [ir_next]; exact V21|].
        split; [iaA_keepr; unfold rbb; cbn [ir_have]; exact V24|].
        split; [rewrite R1_26, Eh; reflexivity|].
        split; [rewrite R1_19, Eb; reflexivity|].
        split; [iaA_keepr; unfold rbb; cbn [ir_left]; exact V30|].
        split; [exact RGb | exact (B32 GE)].
      - unfold rbb; cbn [ir_next ir_put ir_out ir_ret ir_in ir_left]. repeat split; lia. }
    destruct (ist_bb_small RNG M R (ir_hold r) (ir_bits r) (I0 + ir_next r) V26 V19 V21 Hh64 ltac:(lia) ltac:(lia))
      as (R1 & MS1 & R1_26 & R1_19 & R1_14 & R1_11 & R1_13 & FR1).
    assert (HT1 : ssh (mkW s c (rbb r)) R1).
    { unfold ssh. cbv zeta. cbn [w_r].
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [iaA_keepr; unfold rbb; cbn [ir_next]; exact V21|].
      split; [iaA_keepr; unfold rbb; cbn [ir_have]; exact V24|].
      split; [rewrite R1_26, Eh; reflexivity|].
      split; [rewrite R1_19, Eb; reflexivity|].
      split; [iaA_keepr; unfold rbb; cbn [ir_left]; exact V30|].
      split; [rewrite R1_11; unfold rbb; cbn [ir_next]; reflexivity|].
      split; [rewrite R1_13; unfold rbb; cbn [ir_next]; reflexivity|].
      split; [rewrite R1_14, Eb; reflexivity|].
      split; [exact RGb | pose proof (B31 ltac:(lia)); lia]. }
    pose proof (lmemA_rset v (mkW s c r) (irset_next (rbb r) (ir_next r)) M HM eq_refl eq_refl eq_refl eq_refl) as HM0.
    cbn [wset_r] in HM0.
    destruct (ist_loopn s c (rbb r) (ir_next r) R1 M HM0 HT1)
      as (R2 & r1 & [(HN & MS2 & HE2) | (HN & MS2 & LR)] & Ep & Eo & Er & Ei & El).
    - exists R2, r1. split; [left|].
      + split; [exact HN|]. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact HE2].
      + unfold rbb in Ep, Eo, Er, Ei, El; cbn [ir_put ir_out ir_ret ir_in ir_left] in Ep, Eo, Er, Ei, El.
        repeat split; assumption.
    - exists R2, r1. split; [right|].
      + split; [exact HN|]. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact LR].
      + unfold rbb in Ep, Eo, Er, Ei, El; cbn [ir_put ir_out ir_ret ir_in ir_left] in Ep, Eo, Er, Ei, El.
        repeat split; assumption.
  Qed.
End StL.
End FXG.

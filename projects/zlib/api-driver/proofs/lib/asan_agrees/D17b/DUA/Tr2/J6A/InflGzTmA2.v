(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, second mechanical pass: 3 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part:  *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzTmA2.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): TIME over the relation, part 2: NEEDBITS(32) against the model.
   - gloop: a NEEDBITS(K) byte loop in general, by induction on the fuel: from a head relation P (bits < K), a trip
     (back to the head with P, or on to the exit pcX with Q once bits >= K) and the dry case (have = 0: to inf_leave);
   - tsh / tse: TIME's relation at its loop's head (+0x2224; a1 = a3 = next, a4 = bits) and past it (+0x838);
   - itm_trip, itm_dryR, itm_loopn (frame 496 may be stale: FLAGS enters at +0x2218), itm_nb from the arm. 
   zlib 1.4 (mmap-port           ): tsh / tse's conjunct `getr R 22 = zw (Z.shiftr (S + 56) 3)` (1.3.1's x22) is now
   `getr R 7 = zw (S + 56)` (LFIXA's x7, as in InflGzHdA8's hdh / hde); itm_nb loses its x22 premise. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzOsA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzOsA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzTmA1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** a NEEDBITS(K) byte loop *)
Section GLoop.
  Variable v : icvA.
  Variable RNG : footprint.
  Variables (K pcH pcX : Z) (M : word -> option byte) (P Q : iw -> bvmap 5 word -> Prop).
  Hypothesis Pb : forall w R, P w R -> ir_bits (w_r w) < K.
  Hypothesis P8 : forall w R, P w R -> ir_have (w_r w) <> 0 -> ir_bits (w_r (pull1 w)) = ir_bits (w_r w) + 8.
  Hypothesis TRIP : forall w R, P w R -> ir_have (w_r w) <> 0 ->
    exists R',
      (ir_bits (w_r (pull1 w)) < K /\ mstepsF s6a_segs RNG (mkst R (zw pcH) M s6a_rom) (mkst R' (zw pcH) M s6a_rom)
       /\ P (pull1 w) R')
      \/ (K <= ir_bits (w_r (pull1 w)) /\ mstepsF s6a_segs RNG (mkst R (zw pcH) M s6a_rom) (mkst R' (zw pcX) M s6a_rom)
          /\ Q (pull1 w) R').
  Hypothesis DRY : forall w R, P w R -> ir_have (w_r w) = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw pcH) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ LREGA_leave v w R'.

  Lemma gloop : forall (k : nat) w R, P w R -> K - ir_bits (w_r w) <= 8 * Z.of_nat k ->
    exists R' w1,
      ((NEEDBITS_k k K w = ARun tt w1
        /\ mstepsF s6a_segs RNG (mkst R (zw pcH) M s6a_rom) (mkst R' (zw pcX) M s6a_rom) /\ Q w1 R')
       \/ (NEEDBITS_k k K w = ALeave w1
           /\ mstepsF s6a_segs RNG (mkst R (zw pcH) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
           /\ LREGA_leave v w1 R'))
      /\ w_s w1 = w_s w /\ w_c w1 = w_c w /\ ir_put (w_r w1) = ir_put (w_r w) /\ ir_out (w_r w1) = ir_out (w_r w)
      /\ ir_ret (w_r w1) = ir_ret (w_r w) /\ ir_in (w_r w1) = ir_in (w_r w) /\ ir_left (w_r w1) = ir_left (w_r w).
  Proof using Pb P8 TRIP DRY.
    induction k as [|k IH]; intros w R HP Hk.
    { exfalso. pose proof (Pb w R HP). lia. }
    pose proof (Pb w R HP) as Hb.
    destruct (Z.eq_dec (ir_have (w_r w)) 0) as [H0|H0].
    { destruct (DRY w R HP H0) as (R' & MS & LR).
      exists R', w. split; [right; split; [exact (nb_leave k K w Hb H0) | split; [exact MS | exact LR]]|].
      repeat split; reflexivity. }
    rewrite (needbits_k_pull k K w Hb H0).
    pose proof (P8 w R HP H0) as E8.
    assert (Fr : w_s (pull1 w) = w_s w /\ w_c (pull1 w) = w_c w /\ ir_put (w_r (pull1 w)) = ir_put (w_r w)
                 /\ ir_out (w_r (pull1 w)) = ir_out (w_r w) /\ ir_ret (w_r (pull1 w)) = ir_ret (w_r w)
                 /\ ir_in (w_r (pull1 w)) = ir_in (w_r w) /\ ir_left (w_r (pull1 w)) = ir_left (w_r w))
      by (destruct w as [s c r]; cbn [pull1 w_s w_c w_r wset_r ir_put ir_out ir_ret ir_in ir_left];
          repeat split; reflexivity).
    destruct (TRIP w R HP H0) as (R1 & [(B & MS1 & HP1) | (B & MS1 & HQ1)]).
    - destruct (IH (pull1 w) R1 HP1 ltac:(lia)) as (R2 & w2 & RES & Es & Ec & Ep & Eo & Er & Ei & El).
      exists R2, w2. destruct Fr as (Fs & Fc & Fp & Fo & Fr & Fi & Fl).
      split; [| rewrite Es, Ec, Ep, Eo, Er, Ei, El; repeat split; assumption].
      destruct RES as [(HN & MS2 & HQ) | (HN & MS2 & LR)].
      + left. split; [exact HN|]. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact HQ].
      + right. split; [exact HN|]. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact LR].
    - exists R1, (pull1 w). split; [left | exact Fr].
      split; [exact (needbits_k_done k K (pull1 w) B)|]. split; [exact MS1 | exact HQ1].
  Qed.
End GLoop.

Section TB.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** at the loop's head *)
  Definition tsh (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    LFIXA v R /\ getr R 26 = zw (I0 + ir_next r) /\ getr R 27 = zw (ir_have r) /\ getr R 20 = zw (ir_hold r)
    /\ getr R 19 = zw (ir_bits r) /\ getr R 29 = zw (ir_left r)
    /\ getr R 11 = zw (I0 + ir_next r) /\ getr R 13 = zw (I0 + ir_next r) /\ getr R 14 = zw (ir_bits r)
    /\ getr R 7 = zw (S + 56) /\ RGA v w /\ ir_bits r <= 31.

  (** on past the loop (+0x838) *)
  Definition tse (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    LFIXA v R /\ getr R 26 = zw (I0 + ir_next r) /\ getr R 27 = zw (ir_have r) /\ getr R 20 = zw (ir_hold r)
    /\ getr R 19 = zw (ir_bits r) /\ getr R 29 = zw (ir_left r) /\ getr R 7 = zw (S + 56) /\ RGA v w
    /\ 32 <= ir_bits r.

  (** one byte from the head *)
  Lemma itm_trip : forall (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word) (M : word -> option byte),
    tsh (mkW s c r) R -> ir_have r <> 0 -> shz s6a_segs M I0 NI ->
    cell s6a_segs M (I0 + ir_next r) 1 (arr_get (ic_input c) (ir_next r)) ->
    exists R',
      (ir_bits r <= 23 /\ mstepsF s6a_segs RNG (mkst R (zw itm_H) M s6a_rom) (mkst R' (zw itm_H) M s6a_rom)
       /\ tsh (pull1 (mkW s c r)) R')
      \/ (24 <= ir_bits r /\ mstepsF s6a_segs RNG (mkst R (zw itm_H) M s6a_rom) (mkst R' (zw itm_X) M s6a_rom)
          /\ tse (pull1 (mkW s c r)) R').
  Proof using C FP.
    intros s c r R M HT H0 Zi Cb.
    destruct HT as (HF & G21 & G24 & G26 & G19 & G30 & G11 & G13 & G14 & G1 & RG & Hb31).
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
    - destruct (itm_step_h M R (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r) (arr_get (ic_input c) (ir_next r))
                  I0 NI G11 G13 G14 G21 G19 G24 F25 G26 Rhold ltac:(lia) ltac:(lia) Hbyte ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) Zi Cb RNG FpI FpIs B23)
        as (R' & MS & R'_26 & R'_19 & R'_14 & R'_24 & R'_21 & R'_11 & R'_13 & FR).
      exists R'. left. split; [exact B23|]. split; [exact MS|].
      unfold tsh. cbv zeta.
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [rewrite R'_21, Enext; f_equal; lia|].
      split; [rewrite R'_24, Ehave; reflexivity|].
      split; [rewrite R'_26, Ehold; reflexivity|].
      split; [rewrite R'_19, Ebits; reflexivity|].
      split; [iaA_keepr; exact G30|].
      split; [rewrite R'_11, Enext; f_equal; lia|].
      split; [rewrite R'_13, Enext; f_equal; lia|].
      split; [rewrite R'_14, Ebits; reflexivity|].
      split; [iaA_keepr; exact G1|].
      split; [exact RG1 | rewrite Ebits; lia].
    - destruct (itm_step_e M R (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r) (arr_get (ic_input c) (ir_next r))
                  I0 NI G11 G13 G14 G21 G19 G24 F25 G26 Rhold ltac:(lia) ltac:(lia) Hbyte ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) Zi Cb RNG FpI FpIs ltac:(lia))
        as (R' & MS & R'_26 & R'_19 & R'_14 & R'_24 & R'_21 & R'_11 & R'_13 & FR).
      exists R'. right. split; [lia|]. split; [exact MS|].
      unfold tse. cbv zeta.
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [rewrite R'_21, Enext; f_equal; lia|].
      split; [rewrite R'_24, Ehave; reflexivity|].
      split; [rewrite R'_26, Ehold; reflexivity|].
      split; [rewrite R'_19, Ebits; reflexivity|].
      split; [iaA_keepr; exact G30|].
      split; [iaA_keepr; exact G1|].
      split; [exact RG1 | rewrite Ebits; lia].
  Qed.

  (** have = 0 at the head: to inf_leave *)
  Lemma itm_dryR : forall (w0 : iw) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word)
                          (M : word -> option byte),
    tsh (mkW s c r) R -> ir_have r = 0 -> LMEMA v w0 M -> ir_ret (w_r w0) = ir_ret r ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw itm_H) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ LREGA_leave v (mkW s c r) R'.
  Proof using C FP.
    intros w0 s c r R M HT H0 HM Ert.
    destruct HT as (HF & G21 & G24 & G26 & G19 & G30 & G11 & G13 & G14 & G1 & RG & Hb31).
    cbn [w_r] in G21, G24, G26, G19, G30, G11, G13, G14, Hb31.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpZs v RNG FP C) as FpZs.
    assert (G24' : getr R 27 = zw 0) by (rewrite G24, H0; reflexivity).
    destruct (itm_dry RNG M R G24') as (R1 & MS1 & FR1).
    pose proof (la_retc _ _ _ HM) as C296. rewrite Ert in C296.
    pose proof (cell_mod s6a_segs M (FA + 288) 8 _ (ir_ret r mod 2 ^ 64) C296
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C296'.
    assert (Hrt : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    pose proof (ia_fs v _ _ 360 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
    rewrite ShadowSym.shadow_of_div in C368.
    pose proof (la_sh _ _ _ HM) as (_ & Zz & _).
    destruct (ios_leave M R1 FA ZP (ir_ret r mod 2 ^ 64) ltac:(rewrite FR1; exact F9) ltac:(rewrite FR1; exact F25)
                HFA HZ HZa Hrt AmZ Zz C296' C368 RNG FpF FpZs (I0 + ir_next r)
                ltac:(rewrite FR1; exact G13) ltac:(lia))
      as (R2 & MS2 & R2_21 & R2_27 & FR2).
    exists R2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]. cbn [w_r].
    split; [rewrite ?FR2 by reflexivity; rewrite ?FR1; repeat split; assumption|].
    split; [split; [exact R2_21|]; split; [rewrite FR2 by reflexivity; rewrite FR1; exact G24|];
            split; [rewrite FR2 by reflexivity; rewrite FR1; exact G26|];
            split; [rewrite FR2 by reflexivity; rewrite FR1; exact G19 | rewrite FR2 by reflexivity; rewrite FR1; exact G30]|].
    rewrite R2_27. apply zw_neg_mod.
  Qed.

  (** NEEDBITS(32) from the head, frame 496 maybe stale *)
  Lemma itm_loopn : forall (s : inflate_state) (c : icall) (r : iregs) (n0 : Z) (R : bvmap 5 word)
                           (M : word -> option byte),
    LMEMA v (mkW s c (irset_next r n0)) M -> tsh (mkW s c r) R ->
    exists R' r1,
      ((NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c r1)
        /\ mstepsF s6a_segs RNG (mkst R (zw itm_H) M s6a_rom) (mkst R' (zw itm_X) M s6a_rom)
        /\ tse (mkW s c r1) R')
       \/ (NEEDBITS 32 (mkW s c r) = ALeave (mkW s c r1)
           /\ mstepsF s6a_segs RNG (mkst R (zw itm_H) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
           /\ LREGA_leave v (mkW s c r1) R'))
      /\ ir_put r1 = ir_put r /\ ir_out r1 = ir_out r /\ ir_ret r1 = ir_ret r /\ ir_in r1 = ir_in r
      /\ ir_left r1 = ir_left r.
  Proof using C FP.
    intros s c r n0 R M HM HT1.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HT1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RG0 & Hb31). cbn [w_r] in Hb31.
    pose proof RG0 as (_ & _ & _ & Rb0 & _). cbn [w_r] in Rb0.
    pose proof (la_sh _ _ _ HM) as (_ & _ & Zi & _).
    set (P := fun (w : iw) (Rx : bvmap 5 word) => w_s w = s /\ w_c w = c /\ ir_ret (w_r w) = ir_ret r /\ tsh w Rx).
    assert (HP0 : P (mkW s c r) R) by (unfold P; cbn [w_s w_c w_r]; split; [reflexivity|]; split; [reflexivity|];
                                       split; [reflexivity | exact HT1]).
    destruct (gloop v RNG 32 itm_H itm_X M P tse
                ltac:(intros w Rx (_ & _ & _ & HT); pose proof HT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B);
                      cbv zeta in B; lia)
                ltac:(intros [s' c' r'] Rx (_ & _ & _ & HT) Hh;
                      pose proof HT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RG & B); cbv zeta in B; cbn [w_r] in B, Hh;
                      pose proof RG as (_ & Rh & _ & Rb & _); cbn [w_r] in Rh, Rb;
                      destruct (RGA_pull1 v C (mkW s' c' r') RG ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
                        as (_ & _ & Eb & _); cbn [w_r] in Eb |- *; exact Eb)
                ltac:(intros [s' c' r'] Rx (Es & Ec & Er & HT) Hh; cbn [w_s w_c w_r] in Es, Ec, Er, Hh; subst s' c';
                      pose proof HT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RG & B); cbv zeta in B; cbn [w_r] in B;
                      pose proof RG as (Rn & Rh & Rnh & _); cbn [w_r] in Rn, Rh, Rnh;
                      pose proof (lmemA_in_at v _ M (ir_next r') HM ltac:(lia)) as Cb; cbn [w_c] in Cb;
                      destruct (RGA_pull1 v C (mkW s c r') RG ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
                        as (_ & _ & Eb & _); cbn [w_r] in Eb;
                      destruct (itm_trip s c r' Rx M HT Hh (Zi ltac:(lia)) Cb) as (R' & [(B7 & MS & HT') | (B8 & MS & HE')]);
                      exists R'; [left | right]; (split; [cbn [w_r]; rewrite Eb; lia|]); (split; [exact MS|]);
                      [unfold P; cbn [pull1 w_s w_c w_r wset_r ir_ret]; split; [reflexivity|]; split; [reflexivity|];
                       split; [exact Er | exact HT'] | exact HE'])
                ltac:(intros [s' c' r'] Rx (Es & Ec & Er & HT) Hh; cbn [w_s w_c w_r] in Es, Ec, Er, Hh; subst s' c';
                      exact (itm_dryR (mkW s c (irset_next r n0)) s c r' Rx M HT Hh HM ltac:(cbn [w_r ir_ret irset_next];
                                                                                          symmetry; exact Er)))
                8%nat (mkW s c r) R HP0 ltac:(cbn [w_r]; pose proof RG0 as (_ & _ & _ & Rb & _); cbn [w_r] in Rb; lia))
      as (R' & [s1 c1 r1] & RES & Es & Ec & Ep & Eo & Er & Ei & El).
    cbn [w_s w_c w_r] in Es, Ec, Ep, Eo, Er, Ei, El. subst s1 c1.
    exists R', r1. split; [| repeat split; assumption].
    unfold NEEDBITS. exact RES.
  Qed.

  (** NEEDBITS(32) from TIME's arm *)
  Lemma itm_nb : forall (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word) (M : word -> option byte),
    LMEMA v (mkW s c r) M -> LFIXA v R -> LVARSA v (mkW s c r) R -> RGA v (mkW s c r) ->
    exists R' r1,
      ((NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c r1)
        /\ mstepsF s6a_segs RNG (mkst R (zw itm_A) M s6a_rom) (mkst R' (zw itm_X) M s6a_rom)
        /\ tse (mkW s c r1) R')
       \/ (NEEDBITS 32 (mkW s c r) = ALeave (mkW s c r1)
           /\ mstepsF s6a_segs RNG (mkst R (zw itm_A) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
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
    destruct (Z_le_gt_dec 32 (ir_bits r)) as [B32|B31].
    { destruct (itm_skip RNG M R (ir_bits r) V19 ltac:(lia)) as (R1 & MS1 & FR1).
      exists R1, r. split; [left|].
      - split; [exact (needbits_k_done 8 32 (mkW s c r) B32)|]. split; [exact MS1|].
        unfold tse. cbv zeta. cbn [w_r].
        split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
        split; [iaA_keepr; exact V21|]. split; [iaA_keepr; exact V24|]. split; [iaA_keepr; exact V26|].
        split; [iaA_keepr; exact V19|]. split; [iaA_keepr; exact V30|].
        split; [iaA_keepr; exact F31|]. split; [exact RG | exact B32].
      - repeat split; reflexivity. }
    destruct (itm_head RNG M R (ir_bits r) (I0 + ir_next r) V19 V21 ltac:(lia) ltac:(lia))
      as (R1 & MS1 & R1_11 & R1_13 & R1_14 & FR1).
    assert (HT1 : tsh (mkW s c r) R1).
    { unfold tsh. cbv zeta. cbn [w_r].
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [iaA_keepr; exact V21|]. split; [iaA_keepr; exact V24|]. split; [iaA_keepr; exact V26|].
      split; [iaA_keepr; exact V19|]. split; [iaA_keepr; exact V30|].
      split; [exact R1_11|]. split; [exact R1_13|]. split; [exact R1_14|].
      split; [iaA_keepr; exact F31|].
      split; [exact RG | lia]. }
    pose proof (lmemA_rset v (mkW s c r) (irset_next r (ir_next r)) M HM eq_refl eq_refl eq_refl eq_refl) as HM0.
    cbn [wset_r] in HM0.
    destruct (itm_loopn s c r (ir_next r) R1 M HM0 HT1)
      as (R2 & r1 & [(HN & MS2 & HE2) | (HN & MS2 & LR)] & Ep & Eo & Er & Ei & El).
    - exists R2, r1. split; [left | repeat split; assumption].
      split; [exact HN|]. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact HE2].
    - exists R2, r1. split; [right | repeat split; assumption].
      split; [exact HN|]. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact LR].
  Qed.
End TB.
End FXG.

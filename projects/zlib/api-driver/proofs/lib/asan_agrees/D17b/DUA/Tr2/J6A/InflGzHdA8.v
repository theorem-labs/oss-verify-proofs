(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, second mechanical pass: 3 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part:  *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzHdA8.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): HEAD over the relation, part 1: from the arm (+0x4c0) with the
   locals in registers and wrap <> 0, NEEDBITS(16) against the model, with at most two bytes (InflGzHdA1's walks; the
   twin of        's InflA_TabR1a for TABLE's NEEDBITS(14), whose kit it uses).
   - hdh: the relation at the loop's head ihd_H (a1 = a4 = s5 = next, a5 = s3 = bits, a2 = wrap);
   - hde: at the tail ihd_T (a2 = wrap);
   - ihd_trip: one byte from the head, back to the head (old bits <= 7) or on to the tail;
   - ihd_dryR: have = 0 at the head: ihd_dry then ihd_leave to inf_leave, LREGA_leave;
   - ihd_nb: NEEDBITS(16)'s run to the tail, or its leave. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                LiaTuning cleanup pass off in this file *)

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section HB.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** at the loop's head.
      zlib 1.4 (                 ): the 1.3.1 conjunct `ra = (S + 48) >> 3` (x22 after the register map) holds in no
      1.4 register; the record check reloads it from frame 504 (ENTRYA's 5th conjunct). Its place is taken by
      t2 = S + 56 (x7), which the loop keeps, so the relation keeps its shape. *)
  Definition hdh (wrap : Z) (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    LFIXA v R /\ getr R 26 = zw (I0 + ir_next r) /\ getr R 27 = zw (ir_have r) /\ getr R 20 = zw (ir_hold r)
    /\ getr R 19 = zw (ir_bits r) /\ getr R 29 = zw (ir_left r)
    /\ getr R 11 = zw (I0 + ir_next r) /\ getr R 14 = zw (I0 + ir_next r) /\ getr R 15 = zw (ir_bits r)
    /\ getr R 12 = zw wrap /\ getr R 7 = zw (S + 56) /\ RGA v w /\ ir_bits r <= 15.

  (** at the tail *)
  Definition hde (wrap : Z) (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    LFIXA v R /\ getr R 26 = zw (I0 + ir_next r) /\ getr R 27 = zw (ir_have r) /\ getr R 20 = zw (ir_hold r)
    /\ getr R 19 = zw (ir_bits r) /\ getr R 29 = zw (ir_left r) /\ getr R 12 = zw wrap /\ getr R 7 = zw (S + 56) /\ RGA v w
    /\ 16 <= ir_bits r.

  (** one byte from the head *)
  Lemma ihd_trip : forall wrap (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word) (M : word -> option byte),
    hdh wrap (mkW s c r) R -> ir_have r <> 0 -> shz s6a_segs M I0 NI ->
    cell s6a_segs M (I0 + ir_next r) 1 (arr_get (ic_input c) (ir_next r)) ->
    exists R',
      (ir_bits r <= 7 /\ mstepsF s6a_segs RNG (mkst R (zw ihd_H) M s6a_rom) (mkst R' (zw ihd_H) M s6a_rom)
       /\ hdh wrap (pull1 (mkW s c r)) R')
      \/ (8 <= ir_bits r /\ mstepsF s6a_segs RNG (mkst R (zw ihd_H) M s6a_rom) (mkst R' (zw ihd_T) M s6a_rom)
          /\ hde wrap (pull1 (mkW s c r)) R').
  Proof using C FP.
    intros wrap s c r R M HT H0 Zi Cb.
    destruct HT as (HF & G21 & G24 & G26 & G19 & G30 & G11 & G14 & G15 & G12 & G1 & RG & Hb15).
    cbn [w_r] in G21, G24, G26, G19, G30, G11, G14, G15, Hb15.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    destruct (RGA_pull1 v C (mkW s c r) RG ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
      as (RG1 & Ehold & Ebits & Ehave & Enext & Hbyte).
    cbn [w_r w_c] in Ehold, Ebits, Ehave, Enext, Hbyte.
    pose proof (ia_fpI4 v RNG FP C ltac:(lia)) as FpI. pose proof (ia_fpIs4 v RNG FP C ltac:(lia)) as FpIs.
    destruct (Z_le_gt_dec (ir_bits r) 7) as [B7|B8].
    - destruct (ihd_step_h M R (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r) (arr_get (ic_input c) (ir_next r))
                  I0 NI G11 G14 G15 G21 G19 G24 F25 G26 Rhold ltac:(lia) ltac:(lia) Hbyte ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) Zi Cb RNG FpI FpIs B7)
        as (R' & MS & R'_26 & R'_19 & R'_15 & R'_24 & R'_21 & R'_11 & R'_14 & FR).
      exists R'. left. split; [exact B7|]. split; [exact MS|].
      unfold hdh. cbv zeta.
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [rewrite R'_21, Enext; f_equal; lia|].
      split; [rewrite R'_24, Ehave; reflexivity|].
      split; [rewrite R'_26, Ehold; reflexivity|].
      split; [rewrite R'_19, Ebits; reflexivity|].
      split; [iaA_keepr; exact G30|].
      split; [rewrite R'_11, Enext; f_equal; lia|].
      split; [rewrite R'_14, Enext; f_equal; lia|].
      split; [rewrite R'_15, Ebits; reflexivity|].
      split; [iaA_keepr; exact G12|].
      split; [iaA_keepr; exact G1|].
      split; [exact RG1 | rewrite Ebits; lia].
    - destruct (ihd_step_e M R (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r) (arr_get (ic_input c) (ir_next r))
                  I0 NI G11 G14 G15 G21 G19 G24 F25 G26 Rhold ltac:(lia) ltac:(lia) Hbyte ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) Zi Cb RNG FpI FpIs ltac:(lia))
        as (R' & MS & R'_26 & R'_19 & R'_15 & R'_24 & R'_21 & R'_11 & R'_14 & FR).
      exists R'. right. split; [lia|]. split; [exact MS|].
      unfold hde. cbv zeta.
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [rewrite R'_21, Enext; f_equal; lia|].
      split; [rewrite R'_24, Ehave; reflexivity|].
      split; [rewrite R'_26, Ehold; reflexivity|].
      split; [rewrite R'_19, Ebits; reflexivity|].
      split; [iaA_keepr; exact G30|].
      split; [iaA_keepr; exact G12|].
      split; [iaA_keepr; exact G1|].
      split; [exact RG1 | rewrite Ebits; lia].
  Qed.

  (** have = 0 at the head: to inf_leave *)
  Lemma ihd_dryR : forall wrap (w0 : iw) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word)
                          (M : word -> option byte),
    hdh wrap (mkW s c r) R -> ir_have r = 0 -> LMEMA v w0 M -> ir_ret (w_r w0) = ir_ret r ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_H) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ LREGA_leave v (mkW s c r) R'.
  Proof using C FP.
    intros wrap w0 s c r R M HT H0 HM Ert.
    destruct HT as (HF & G21 & G24 & G26 & G19 & G30 & G11 & G14 & G15 & G12 & G1 & RG & Hb15).
    cbn [w_r] in G21, G24, G26, G19, G30, G11, G14, G15, Hb15.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpZs v RNG FP C) as FpZs.
    assert (G24' : getr R 27 = zw 0) by (rewrite G24, H0; reflexivity).
    destruct (ihd_dry RNG M R G24') as (R1 & MS1 & FR1).
    pose proof (la_retc _ _ _ HM) as C296. rewrite Ert in C296.
    pose proof (cell_mod s6a_segs M (FA + 288) 8 _ (ir_ret r mod 2 ^ 64) C296
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C296'.
    assert (Hrt : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    pose proof (ia_fs v _ _ 360 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
    rewrite ShadowSym.shadow_of_div in C368.
    pose proof (la_sh _ _ _ HM) as (_ & Zz & _).
    destruct (ihd_leave M R1 FA ZP (ir_ret r mod 2 ^ 64) ltac:(rewrite FR1; exact F9) ltac:(rewrite FR1; exact F25)
                HFA HZ HZa Hrt AmZ Zz C296' C368 RNG FpF FpZs (I0 + ir_next r)
                ltac:(rewrite FR1; exact G14) ltac:(lia))
      as (R2 & MS2 & R2_21 & R2_27 & FR2).
    exists R2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]. cbn [w_r].
    split; [rewrite ?FR2 by reflexivity; rewrite ?FR1; repeat split; assumption|].
    split; [split; [exact R2_21|]; split; [rewrite FR2 by reflexivity; rewrite FR1; exact G24|];
            split; [rewrite FR2 by reflexivity; rewrite FR1; exact G26|];
            split; [rewrite FR2 by reflexivity; rewrite FR1; exact G19 | rewrite FR2 by reflexivity; rewrite FR1; exact G30]|].
    rewrite R2_27. apply zw_neg_mod.
  Qed.

  (** NEEDBITS(16) from the arm, wrap <> 0 *)
  Lemma ihd_nb : forall (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word) (M : word -> option byte),
    LMEMA v (mkW s c r) M -> LFIXA v R -> LVARSA v (mkW s c r) R -> RGA v (mkW s c r) ->
    is_wrap s <> 0 -> 0 <= is_wrap s < 8 -> getr R 7 = zw (S + 56) ->
    exists R' r1,
      ((NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1)
        /\ mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom) (mkst R' (zw ihd_T) M s6a_rom)
        /\ hde (is_wrap s) (mkW s c r1) R')
       \/ (NEEDBITS 16 (mkW s c r) = ALeave (mkW s c r1)
           /\ mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
           /\ LREGA_leave v (mkW s c r1) R'))
      /\ ir_put r1 = ir_put r /\ ir_out r1 = ir_out r /\ ir_ret r1 = ir_ret r /\ ir_in r1 = ir_in r
      /\ ir_left r1 = ir_left r.
  Proof using C FP.
    intros s c r R M HM HF HV RG Hw0 Hw8 V1.
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof (la_sh _ _ _ HM) as (Zs & _ & Zi & _).
    pose proof (ia_fs v _ _ 384 _ HM ltac:(unfold ia_fslots; ia_inl)) as C400.
    pose proof (isl_wrap s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)) as Cw. cbn [is_wrap iset_head w_s] in Cw.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    destruct (Z_le_gt_dec 16 (ir_bits r)) as [B16|B15].
    { (* enough bits *)
      (*            the placed InflGzHdA1.ihd_skip takes no x / Hx (its r2 proof term does not use them, so closing
         Section Pre drops them; About ihd_skip,       as09): the 11-15 arguments (I0 + ir_next r) and its Hx lia go *)
      destruct (ihd_skip M R FA S (is_wrap s) (ir_bits r) F9 F25 V19 HFA HS HSa AmS Zs C400 Cw
                  ltac:(lia) RNG FpF FpS FpSs ltac:(lia)) as (R1 & MS1 & R1_12 & FR1).
      exists R1, r. split; [left|].
      - split; [exact (needbits_k_done 8 16 (mkW s c r) B16)|]. split; [exact MS1|].
        unfold hde. cbv zeta. cbn [w_r].
        split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
        split; [iaA_keepr; exact V21|]. split; [iaA_keepr; exact V24|]. split; [iaA_keepr; exact V26|].
        split; [iaA_keepr; exact V19|]. split; [iaA_keepr; exact V30|]. split; [exact R1_12|]. split; [iaA_keepr; exact V1|].
        split; [exact RG | exact B16].
      - repeat split; reflexivity. }
    destruct (ihd_head M R FA S (is_wrap s) (I0 + ir_next r) (ir_bits r) F9 F25 V19 V21 HFA HS HSa AmS Zs C400 Cw
                ltac:(lia) ltac:(lia) RNG FpF FpS FpSs ltac:(lia)) as (R1 & MS1 & R1_11 & R1_14 & R1_15 & R1_12 & FR1).
    assert (HT1 : hdh (is_wrap s) (mkW s c r) R1).
    { unfold hdh. cbv zeta. cbn [w_r].
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [iaA_keepr; exact V21|]. split; [iaA_keepr; exact V24|]. split; [iaA_keepr; exact V26|].
      split; [iaA_keepr; exact V19|]. split; [iaA_keepr; exact V30|].
      split; [exact R1_11|]. split; [exact R1_14|]. split; [exact R1_15|]. split; [exact R1_12|]. split; [iaA_keepr; exact V1|].
      split; [exact RG | lia]. }
    destruct (Z.eq_dec (ir_have r) 0) as [H0|H0].
    { (* nothing to pull *)
      destruct (ihd_dryR (is_wrap s) (mkW s c r) s c r R1 M HT1 H0 HM eq_refl) as (R2 & MS2 & LR2).
      exists R2, r. split; [right|].
      - split; [exact (nb_leave 7 16 (mkW s c r) ltac:(cbn [w_r]; lia) H0)|].
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact LR2].
      - repeat split; reflexivity. }
    pose proof (lmemA_inbyte v (mkW s c r) M RNG 0 C FP HM ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia)
                  ltac:(cbn [w_r]; lia)) as (Cb0 & _ & _ & _ & _).
    rewrite !Z.add_0_r in Cb0. cbn [w_r w_c] in Cb0.
    destruct (RGA_pull1 v C (mkW s c r) RG ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
      as (RG1 & Ehold & Ebits & Ehave & Enext & Hbyte).
    cbn [w_r w_c] in Ehold, Ebits, Ehave, Enext, Hbyte.
    set (r1 := w_r (pull1 (mkW s c r))) in *.
    assert (Ep : pull1 (mkW s c r) = mkW s c r1) by reflexivity.
    destruct (ihd_trip (is_wrap s) s c r R1 M HT1 H0 (Zi ltac:(lia)) Cb0) as (R2 & [(B7 & MS2 & HT2) | (B8 & MS2 & HE2)]).
    2: { (* one byte, then the tail *)
      exists R2, r1. split; [left|].
      - split; [rewrite <- Ep; apply (nb_pull 7 16 (mkW s c r)); cbn [w_r]; [lia | exact H0 | fold r1; lia]|].
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | rewrite <- Ep; exact HE2].
      - repeat split; reflexivity. }
    rewrite Ep in HT2.
    destruct (Z.eq_dec (ir_have r1) 0) as [H1|H1].
    { (* one byte, then nothing to pull *)
      destruct (ihd_dryR (is_wrap s) (mkW s c r) s c r1 R2 M HT2 H1 HM eq_refl) as (R3 & MS3 & LR3).
      exists R3, r1. split; [right|].
      - split; [unfold NEEDBITS; rewrite (needbits_k_pull 7 16 (mkW s c r) ltac:(cbn [w_r]; lia) H0), Ep;
                exact (nb_leave 6 16 (mkW s c r1) ltac:(cbn [w_r]; lia) H1)|].
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)) | exact LR3].
      - repeat split; reflexivity. }
    (* two bytes *)
    pose proof (lmemA_inbyte v (mkW s c r) M RNG 1 C FP HM ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia)
                  ltac:(cbn [w_r]; lia)) as (Cb1 & _ & _ & _ & _).
    cbn [w_r w_c] in Cb1.
    assert (Cb1' : cell s6a_segs M (I0 + ir_next r1) 1 (arr_get (ic_input c) (ir_next r1))).
    { rewrite Enext. replace (I0 + (ir_next r + 1)) with (I0 + ir_next r + 1) by lia. exact Cb1. }
    destruct (ihd_trip (is_wrap s) s c r1 R2 M HT2 H1 (Zi ltac:(lia)) Cb1') as (R3 & [(B7' & _ & _) | (B8' & MS3 & HE3)]).
    { exfalso. rewrite Ebits in B7'. lia. }
    set (r2 := w_r (pull1 (mkW s c r1))) in *.
    assert (Ep2 : pull1 (mkW s c r1) = mkW s c r2) by reflexivity.
    exists R3, r2. split; [left|].
    - split; [unfold NEEDBITS; rewrite (needbits_k_pull 7 16 (mkW s c r) ltac:(cbn [w_r]; lia) H0), Ep, <- Ep2;
              apply (nb_pull 6 16 (mkW s c r1)); cbn [w_r]; [lia | exact H1 | unfold r2; cbn [pull1 w_r wset_r ir_bits];
              rewrite wrap32_id; lia]|].
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))
             | rewrite <- Ep2; exact HE3].
    - unfold r2, r1. cbn [pull1 w_r wset_r ir_put ir_out ir_ret ir_in ir_left]. repeat split; reflexivity.
  Qed.
End HB.
End FXG.

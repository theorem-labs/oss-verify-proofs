(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require InflA_Head3a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require MsgA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputCtxA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputMemA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputStateA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputHeadA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputArmsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputFactsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_G4Lb. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputRegistersA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputTemporaryFrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflGzHdA2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflGzHdA3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflGzHdA5. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputGzHdA8A. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputGzHdA9A. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputGzHdA10A.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section P4.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

   
  Lemma hd_mpreC : forall s c r1 R M R1 R3 M1,
    0 < is_wrap s < 8 -> Z.land (is_wrap s) 1 <> 0 -> InflA_Head3a.InflA_Head1.hx (ir_hold r1) mod 31 = 0 ->
    mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom) (mkst R3 (zw ihd_Z1) M1 s6a_rom) ->
    (forall q, reg_in q [11; 13]%bv = false -> getr R3 q = getr R1 q) ->
    LMEMA v (mkW s c r1) M1 -> hde v (is_wrap s) (mkW s c r1) R1 ->
    exists R4, mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom) (mkst R4 (zw ihd_M) M1 s6a_rom)
      /\ (forall q, reg_in q [11; 12; 13; 14]%bv = false -> getr R4 q = getr R1 q).
  Proof using FP.
    intros s c r1 R M R1 R3 M1 Hw W1 Hd MS3 FR3 HM1 HH.
    pose proof HH as (HF & G21 & G24 & G26 & G19 & G30 & G12 & G1 & RG & B16).
    cbn [w_r] in G21, G24, G26, G19, G30, B16.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
    destruct (ihd_z1_ok _ R3 (is_wrap s) (ir_hold r1) ltac:(iaA_keepr; exact G12) ltac:(iaA_keepr; exact G26)
                Hw Hh64 (la_rod _ _ _ HM1) RNG (fa_img _ _ FP) W1 Hd) as (R4 & MS4 & FR4).
    exists R4. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4)|].
    intros q Hq. rewrite (FR4 q Hq). apply FR3. eapply reg_in_sub; [| exact Hq]; reflexivity.
  Qed.

   
  Lemma hd_mbadC : forall s c r r1 R M R1 R3 M1,
    ENTRYA v (mkW s c r) R M -> 0 < is_wrap s < 8 -> Z.land (is_wrap s) 1 <> 0 ->
    InflA_Head3a.InflA_Head1.hx (ir_hold r1) mod 31 = 0 -> ir_hold r1 mod 2 ^ 4 <> 8 ->
    mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom) (mkst R3 (zw ihd_Z1) M1 s6a_rom) ->
    (forall q, reg_in q [11; 13]%bv = false -> getr R3 q = getr R1 q) ->
    LMEMA v (mkW s c r1) M1 -> hde v (is_wrap s) (mkW s c r1) R1 ->
    ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_in r1 = ir_in r -> ir_left r1 = ir_left r ->
    exists R' M',
      hd_pre v RNG (mkW s c r) (mkW (iset_mode s BAD) (icset_msg c MSG_unknown_compression_method) r1) R M M1 R' M'.
  Proof using C FP.
    intros s c r r1 R M R1 R3 M1 HE Hw W1 Hd Hm MS3 FR3 HM1 HH Ep Eo Er Ei El.
    pose proof HE as (_ & HX & _).
    destruct (hd_mpreC s c r1 R M R1 R3 M1 Hw W1 Hd MS3 FR3 HM1 HH) as (R4 & MS4 & FR4).
    pose proof HH as (HF & G21 & G24 & G26 & G19 & G30 & G12 & G1 & RG & B16).
    cbn [w_r] in G21, G24, G26, G19, G30, B16.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
    pose proof (la_sh _ _ _ HM1) as (Zs & Zz & _).
    pose proof (ia_fs v _ _ 224 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C224.
    pose proof (ia_fs v _ _ 408 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C424.
    pose proof (ia_fs v _ _ 416 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C432.
    pose proof (ia_fs v _ _ 456 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C440.
    pose proof (ia_fs v _ _ 448 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C456.
    rewrite (ShadowSym.shadow_of_div (S + 8)) in C456.
    pose proof (ia_fs v _ _ 464 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C472.
    pose proof (ia_fs v _ _ 480 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (ia_fs v _ _ 472 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C488.
    pose proof (la_map_S _ _ _ HM1) as MS. unfold mapped in MS.
    pose proof (la_map_Z _ _ _ HM1) as MZ. unfold mapped in MZ.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    assert (Hm' : Z.land (ir_hold r1) 15 <> 8) by (change 15 with (Z.ones 4); rewrite Z.land_ones by lia; exact Hm).
    destruct (ihd_mbad M1 R4 FA S ZP FK (ir_hold r1) (ir_left r1) ltac:(iaA_keepr; exact F9)
                ltac:(iaA_keepr; exact F25) ltac:(iaA_keepr; exact G26) ltac:(iaA_keepr; exact G30)
                HFA HFAa HS HSa HZ HZa (ia_FK _ C) Hh64 ltac:(lia) DS DZS DZF AmS AmZ Zs Zz
                C224 C424 C432 C440 C456 C472 C480 C488
                ltac:(intros y Hy; apply MS; lia) ltac:(intros y Hy; apply MZ; lia) RNG FpF FpS FpSs FpZ FpZs Hm')
      as (R5 & MS5 & A10 & A22 & A7 & A29 & A28 & A31 & A30 & FR5).
    apply (hd_badC v C RNG s c r r1 R M M1 R5 MSG_unknown_compression_method AddrAS.d_inflate____str__2 HX RG HM1).
    - exact (mstepsF_trans s6a_segs RNG _ _ _ MS4 MS5).
    - apply (LFIXA_rest v R1 R5 HF); first [assumption | (iaA_keepr; reflexivity)].
    - iaA_keepr. exact G24.
    - iaA_keepr. exact G26.
    - iaA_keepr. exact G19.
    - exact A30.
    - right. vm_compute. left. reflexivity.
    - unfold MSG_unknown_compression_method. lia.
    - exact Ep.
    - exact Eo.
    - exact Er.
    - exact Ei.
    - exact El.
  Qed.

   
  Lemma RGA_drop4 : forall s c r1, RGA v (mkW s c r1) -> 4 <= ir_bits r1 ->
    RGA v (mkW s c (irset_bits (irset_hold r1 (ir_hold r1 / 2 ^ 4)) (ir_bits r1 - 4))).
  Proof.
    intros s c r1 RG Hb4.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    assert (Hq : 0 <= ir_hold r1 / 2 ^ 4 < 2 ^ (ir_bits r1 - 4)).
    { split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
      rewrite <- Z.pow_add_r by lia. replace (4 + (ir_bits r1 - 4)) with (ir_bits r1) by lia. lia. }
    unfold RGA. cbn [w_s w_c w_r].
    destruct r1; cbn in *.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    exact Rin.
  Qed.

  

  Lemma hd_wbadC : forall s c r r1 R M R1 R3 M1,
    ENTRYA v (mkW s c r) R M -> 0 < is_wrap s < 8 -> Z.land (is_wrap s) 1 <> 0 ->
    InflA_Head3a.InflA_Head1.hx (ir_hold r1) mod 31 = 0 -> ir_hold r1 mod 2 ^ 4 = 8 ->
    15 < ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 ->
    mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom) (mkst R3 (zw ihd_Z1) M1 s6a_rom) ->
    (forall q, reg_in q [11; 13]%bv = false -> getr R3 q = getr R1 q) ->
    LMEMA v (mkW s c r1) M1 -> hde v (is_wrap s) (mkW s c r1) R1 ->
    ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_in r1 = ir_in r -> ir_left r1 = ir_left r ->
    exists R' M',
      hd_pre v RNG (mkW s c r)
        (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_window_size)
             (irset_bits (irset_hold r1 (ir_hold r1 / 2 ^ 4)) (ir_bits r1 - 4))) R M M1 R' M'.
  Proof using C FP.
    intros s c r r1 R M R1 R3 M1 HE Hw W1 Hd Hm Hwl MS3 FR3 HM1 HH Ep Eo Er Ei El.
    pose proof HE as (_ & HX & _).
    destruct (hd_mpreC s c r1 R M R1 R3 M1 Hw W1 Hd MS3 FR3 HM1 HH) as (R4 & MS4 & FR4).
    pose proof HH as (HF & G21 & G24 & G26 & G19 & G30 & G12 & G1 & RG & B16).
    cbn [w_r] in G21, G24, G26, G19, G30, B16.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
    pose proof (la_sh _ _ _ HM1) as (Zs & Zz & _).
    pose proof (ia_fs v _ _ 224 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C224.
    pose proof (ia_fs v _ _ 408 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C424.
    pose proof (ia_fs v _ _ 416 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C432.
    pose proof (ia_fs v _ _ 456 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C440.
    pose proof (ia_fs v _ _ 448 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C456.
    rewrite (ShadowSym.shadow_of_div (S + 8)) in C456.
    pose proof (ia_fs v _ _ 464 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C472.
    pose proof (ia_fs v _ _ 480 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (ia_fs v _ _ 472 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C488.
    pose proof (la_map_S _ _ _ HM1) as MS. unfold mapped in MS.
    pose proof (la_map_Z _ _ _ HM1) as MZ. unfold mapped in MZ.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    destruct (ihd_wbad M1 R4 FA S ZP FK (ir_hold r1) (ir_left r1) ltac:(iaA_keepr; exact F9)
                ltac:(iaA_keepr; exact F25) ltac:(iaA_keepr; exact G26) ltac:(iaA_keepr; exact G30)
                HFA HFAa HS HSa HZ HZa (ia_FK _ C) Hh64 ltac:(lia) DS DZS DZF AmS AmZ Zs Zz
                C224 C424 C432 C440 C456 C472 C480 C488
                ltac:(intros y Hy; apply MS; lia) ltac:(intros y Hy; apply MZ; lia) RNG FpF FpS FpSs FpZ FpZs
                (ir_bits r1) ltac:(iaA_keepr; exact G19) ltac:(lia) Hm ltac:(lia))
      as (R5 & MS5 & A10 & A22 & A7 & A29 & A28 & A31 & A30 & A19 & A26 & FR5).
    apply (hd_badC v C RNG s c r _ R M M1 R5 MSG_invalid_window_size AddrAS.d_inflate____str__3 HX
             (RGA_drop4 s c r1 RG ltac:(lia))
             (lmemA_rset v (mkW s c r1) (irset_bits (irset_hold r1 (ir_hold r1 / 2 ^ 4)) (ir_bits r1 - 4)) M1 HM1
                eq_refl eq_refl eq_refl eq_refl)).
    - exact (mstepsF_trans s6a_segs RNG _ _ _ MS4 MS5).
    - apply (LFIXA_rest v R1 R5 HF); first [assumption | (iaA_keepr; reflexivity)].
    - iaA_keepr. exact G24.
    - exact A26.
    - exact A19.
    - exact A30.
    - right. vm_compute. left. reflexivity.
    - unfold MSG_invalid_window_size. lia.
    - exact Ep.
    - exact Eo.
    - exact Er.
    - exact Ei.
    - exact El.
  Qed.

   
  Lemma hd_wbad2C : forall s c r r1 R M R1 R3 M1,
    ENTRYA v (mkW s c r) R M -> 0 < is_wrap s < 8 -> Z.land (is_wrap s) 1 <> 0 ->
    InflA_Head3a.InflA_Head1.hx (ir_hold r1) mod 31 = 0 -> ir_hold r1 mod 2 ^ 4 = 8 ->
    ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 <= 15 -> is_wbits s <> 0 -> is_wbits s < ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 ->
    mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom) (mkst R3 (zw ihd_Z1) M1 s6a_rom) ->
    (forall q, reg_in q [11; 13]%bv = false -> getr R3 q = getr R1 q) ->
    LMEMA v (mkW s c r1) M1 -> hde v (is_wrap s) (mkW s c r1) R1 ->
    ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_in r1 = ir_in r -> ir_left r1 = ir_left r ->
    exists R' M',
      hd_pre v RNG (mkW s c r)
        (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_window_size)
             (irset_bits (irset_hold r1 (ir_hold r1 / 2 ^ 4)) (ir_bits r1 - 4))) R M M1 R' M'.
  Proof using C FP.
    intros s c r r1 R M R1 R3 M1 HE Hw W1 Hd Hm Hwl Hw0 Hwlt MS3 FR3 HM1 HH Ep Eo Er Ei El.
    destruct (hd_mpreC s c r1 R M R1 R3 M1 Hw W1 Hd MS3 FR3 HM1 HH) as (R4 & MS4 & FR4).
    pose proof HE as (_ & HX & _).
    pose proof HX as (_ & (X2a & _) & _). cbn [w_s] in X2a.
    pose proof HH as (HF & G21 & G24 & G26 & G19 & G30 & G12 & G1 & RG & B16).
    cbn [w_r] in G21, G24, G26, G19, G30, B16.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
    pose proof (la_sh _ _ _ HM1) as (Zs & Zz & _).
    pose proof (isl_wbits s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ (la_sc _ _ _ HM1)) as C56.
    cbn [is_wbits iset_head w_s] in C56.
    pose proof (ia_fs v _ _ 24 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C40.
    pose proof (ia_fs v _ _ 224 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C224.
    pose proof (ia_fs v _ _ 408 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C424.
    pose proof (ia_fs v _ _ 416 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C432.
    pose proof (ia_fs v _ _ 456 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C440.
    pose proof (ia_fs v _ _ 448 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C456.
    rewrite (ShadowSym.shadow_of_div (S + 8)) in C456.
    pose proof (ia_fs v _ _ 464 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C472.
    pose proof (ia_fs v _ _ 480 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (ia_fs v _ _ 472 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C488.
    pose proof (la_map_S _ _ _ HM1) as MS. unfold mapped in MS.
    pose proof (la_map_Z _ _ _ HM1) as MZ. unfold mapped in MZ.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    destruct (ihd_wbad2 M1 R4 FA S ZP FK (ir_hold r1) (ir_left r1) ltac:(iaA_keepr; exact F9)
                ltac:(iaA_keepr; exact F25) ltac:(iaA_keepr; exact G26) ltac:(iaA_keepr; exact G30)
                HFA HFAa HS HSa HZ HZa (ia_FK _ C) Hh64 ltac:(lia) DS DZS DZF AmS AmZ Zs Zz
                C40 C224 C424 C432 C440 C456 C472 C480 C488
                ltac:(intros y Hy; apply MS; lia) ltac:(intros y Hy; apply MZ; lia) RNG FpF FpS FpSs FpZ FpZs
                (ir_bits r1) ltac:(iaA_keepr; exact G19) ltac:(lia) Hm (is_wbits s) C56 ltac:(lia) ltac:(lia)
                Hw0 Hwlt)
      as (R5 & MS5 & A10 & A22 & A7 & A29 & A28 & A31 & A30 & A19 & A26 & FR5).
    apply (hd_badC v C RNG s c r _ R M M1 R5 MSG_invalid_window_size AddrAS.d_inflate____str__3 HX
             (RGA_drop4 s c r1 RG ltac:(lia))
             (lmemA_rset v (mkW s c r1) (irset_bits (irset_hold r1 (ir_hold r1 / 2 ^ 4)) (ir_bits r1 - 4)) M1 HM1
                eq_refl eq_refl eq_refl eq_refl)).
    - exact (mstepsF_trans s6a_segs RNG _ _ _ MS4 MS5).
    - apply (LFIXA_rest v R1 R5 HF); first [assumption | (iaA_keepr; reflexivity)].
    - iaA_keepr. exact G24.
    - exact A26.
    - exact A19.
    - exact A30.
    - right. vm_compute. left. reflexivity.
    - unfold MSG_invalid_window_size. lia.
    - exact Ep.
    - exact Eo.
    - exact Er.
    - exact Ei.
    - exact El.
  Qed.
   
  Local Ltac norec HD0 HE Hw Hng MS1 HH Ep Eo Er core :=
    let R3 := fresh "R3" in let MS3 := fresh "MS3" in let FR3 := fresh "FR3" in let HM1 := fresh "HM1" in
    destruct (hd_zpre v C RNG FP _ _ _ _ _ _ _ HD0 HE Hw Hng MS1 HH Ep Eo Er) as (R3 & MS3 & FR3 & HM1);
    let R' := fresh "R'" in let M' := fresh "M'" in let HP := fresh "HP" in
    destruct (core R3 _ MS3 ltac:(intros q Hq; apply FR3; eapply reg_in_sub; [| exact Hq]; reflexivity) HM1)
      as (R' & M' & HP);
    apply (hd_pre_post v C RNG FP _ _ _ _ _ R' M' HP);
    let L := fresh "L" in
    pose proof (ia_lay v C) as (L & _ & L' & _);
    apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; left; lia].

  Lemma hd_mbadP : forall s c r r1 R M R1,
    ca_hd v = 0 -> ENTRYA v (mkW s c r) R M -> 0 < is_wrap s < 8 -> Z.land (is_wrap s) 1 <> 0 ->
    InflA_Head3a.InflA_Head1.hx (ir_hold r1) mod 31 = 0 -> ir_hold r1 mod 2 ^ 4 <> 8 ->
    (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615) ->
    mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom) (mkst R1 (zw ihd_T) M s6a_rom) ->
    hde v (is_wrap s) (mkW s c r1) R1 ->
    ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_in r1 = ir_in r -> ir_left r1 = ir_left r ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm HEAD)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_unknown_compression_method) r1))
                   R' M' pc'.
  Proof using C FP.
    intros s c r r1 R M R1 HD0 HE Hw W1 Hd Hm Hng MS1 HH Ep Eo Er Ei El.
    norec HD0 HE Hw Hng MS1 HH Ep Eo Er
      (fun R3 M1 MS3 FR3 HM1 => hd_mbadC s c r r1 R M R1 R3 M1 HE Hw W1 Hd Hm MS3 FR3 HM1 HH Ep Eo Er Ei El).
  Qed.

  Lemma hd_wbadP : forall s c r r1 R M R1,
    ca_hd v = 0 -> ENTRYA v (mkW s c r) R M -> 0 < is_wrap s < 8 -> Z.land (is_wrap s) 1 <> 0 ->
    InflA_Head3a.InflA_Head1.hx (ir_hold r1) mod 31 = 0 -> ir_hold r1 mod 2 ^ 4 = 8 ->
    15 < ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 ->
    (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615) ->
    mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom) (mkst R1 (zw ihd_T) M s6a_rom) ->
    hde v (is_wrap s) (mkW s c r1) R1 ->
    ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_in r1 = ir_in r -> ir_left r1 = ir_left r ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm HEAD)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M
           (ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_window_size)
                         (irset_bits (irset_hold r1 (ir_hold r1 / 2 ^ 4)) (ir_bits r1 - 4)))) R' M' pc'.
  Proof using C FP.
    intros s c r r1 R M R1 HD0 HE Hw W1 Hd Hm Hwl Hng MS1 HH Ep Eo Er Ei El.
    norec HD0 HE Hw Hng MS1 HH Ep Eo Er
      (fun R3 M1 MS3 FR3 HM1 => hd_wbadC s c r r1 R M R1 R3 M1 HE Hw W1 Hd Hm Hwl MS3 FR3 HM1 HH Ep Eo Er Ei El).
  Qed.

  Lemma hd_wbad2P : forall s c r r1 R M R1,
    ca_hd v = 0 -> ENTRYA v (mkW s c r) R M -> 0 < is_wrap s < 8 -> Z.land (is_wrap s) 1 <> 0 ->
    InflA_Head3a.InflA_Head1.hx (ir_hold r1) mod 31 = 0 -> ir_hold r1 mod 2 ^ 4 = 8 ->
    ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 <= 15 -> is_wbits s <> 0 -> is_wbits s < ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 ->
    (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615) ->
    mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom) (mkst R1 (zw ihd_T) M s6a_rom) ->
    hde v (is_wrap s) (mkW s c r1) R1 ->
    ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_in r1 = ir_in r -> ir_left r1 = ir_left r ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm HEAD)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M
           (ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_window_size)
                         (irset_bits (irset_hold r1 (ir_hold r1 / 2 ^ 4)) (ir_bits r1 - 4)))) R' M' pc'.
  Proof using C FP.
    intros s c r r1 R M R1 HD0 HE Hw W1 Hd Hm Hwl Hw0 Hwlt Hng MS1 HH Ep Eo Er Ei El.
    norec HD0 HE Hw Hng MS1 HH Ep Eo Er
      (fun R3 M1 MS3 FR3 HM1 =>
         hd_wbad2C s c r r1 R M R1 R3 M1 HE Hw W1 Hd Hm Hwl Hw0 Hwlt MS3 FR3 HM1 HH Ep Eo Er Ei El).
  Qed.
End P4.
End FXG.

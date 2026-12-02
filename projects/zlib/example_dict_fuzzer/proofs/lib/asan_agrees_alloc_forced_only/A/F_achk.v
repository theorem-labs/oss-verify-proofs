(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
                                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_m2s I_consts I_qck D_kit I_memcpyw I_memsetw I_strnlenw.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_achk () := "K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_achk4chkrC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3accC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01K47Corelib4Init9Datatypes4list01I47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8I_consts=region_in_memK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5I_qck6chk_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5I_qck8qc_wordsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5I_qck6rng_okI47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega7Formula01C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3subK46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1Z7add_0_rC47Corelib4Init5Logic6eq_indK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03C47Corelib4Init5Logic8eq_ind_rK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01K47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow4shadC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5I_qck3al8C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8ro_cellsK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5asegsI47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums1Z01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K46Stdlib9micromega=RingMicromega3Op201C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow5sh_okK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareI47Corelib4Init5Logic2or00K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes3nat01I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5R_m2s;kHighMemEndC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5R_m2s>kHighShadowEndC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5R_m2s:kLowMemEndC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit8agree_onc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_achk:chkr_boundC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffK46Stdlib9micromega=RingMicromega5Psatz07K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr05C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit9agree_subC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit>bytes_at_agreeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC47Corelib4Init3Nat3addK46Stdlib9micromega:ZMicromega;ZArithProof03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit>ro_cells_agreeC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega=RingMicromega5Psatz05I47Corelib4Init9Datatypes3nat00C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_achk9SHADOW_LOc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_achk9SHADOW_HIC46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5munchC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsideC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit>agree_of_munchc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_achk:chkr_agreeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3ivlc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_achk4ictxC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A9I_memcpyw6icellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A9I_memsetw9icells_msC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:I_strnlenw9icells_snC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5R_m2s9m2s_cellsc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_achk5in_rlC45stdpp9bitvector;definitions7Z_to_bvK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell04C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit>rw_cells_agreeC46Stdlib9micromega;ZifyClasses6eq_iffC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_achk3ICRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3SHBc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_achk:ictx_agree".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition chkr (m : mem) (p n : Z) : Prop :=
  acc asegs m p n
  /\ (forall i, 0 <= i < n -> exists w : word, ro_cells asegs m (al8 (shad (p + i))) [C8 w])
  /\ (region_in_mem p n /\ n <= 2^40).

Lemma chkr_chk_ok : forall m p n, chkr m p n -> chk_ok m p n.
Proof.
  intros m p n (AC & QW & RO). split; [exact AC|]. split; [| intros _; exact RO].
  intros Hn. destruct (QW 0 ltac:(lia)) as (w1 & W1). destruct (QW (n - 1) ltac:(lia)) as (w2 & W2).
  exists w1, w2. rewrite Z.add_0_r in W1. replace (p + (n - 1)) with (p + n - 1) in W2 by lia. split; assumption.
Qed.

Lemma chkr_sub : forall m p n p' n', chkr m p n -> p <= p' -> p' + n' <= p + n -> 0 <= n' -> chkr m p' n'.
Proof.
  intros m p n p' n' (AC & QW & RO) H1 H2 H3. split; [| split].
  - intros i Hi. replace (p' + i) with (p + (p' - p + i)) by lia. apply AC. lia.
  - intros i Hi. replace (p' + i) with (p + (p' - p + i)) by lia. apply QW. lia.
  - destruct RO as (RIM & Hb). split; [| lia].
    unfold region_in_mem in *. lia.
Qed.

Lemma chkr_bound : forall m p n, chkr m p n -> 0 <= p /\ p + n + 8 <= kHighMemEnd.
Proof. intros m p n (_ & _ & (RIM & _)). unfold region_in_mem, kLowMemEnd, kHighShadowEnd, kHighMemEnd in *. lia. Qed.

Definition SHADOW_LO : Z := 0x7fff8000.
Definition SHADOW_HI : Z := 0x10007fff8007.

Lemma chkr_agree : forall m m' p n, chkr m p n ->
  agree_on (fun x => SHADOW_LO <= x < SHADOW_HI) m m' -> chkr m' p n.
Proof.
  intros m m' p n C AG. pose proof (chkr_bound m p n C) as (H0 & H1). unfold kHighMemEnd in H1.
  destruct C as (AC & QW & RO). split; [| split; [| exact RO]].
  - intros i Hi. destruct (AC i Hi) as (b & Hb & Ok). exists b. split; [| exact Ok].
    apply (bytes_at_agree asegs m m' _ _ Hb). apply (agree_sub _ _ _ _ AG). intros x Hx. cbn [length] in Hx.
    unfold SHADOW_LO, SHADOW_HI, shad, SHB in *. Z.div_mod_to_equations. lia.
  - intros i Hi. destruct (QW i Hi) as (w & Hw). exists w.
    apply (ro_cells_agree asegs m m' _ _ Hw). apply (agree_sub _ _ _ _ AG). intros x Hx. cbn [cells_size csize] in Hx.
    unfold SHADOW_LO, SHADOW_HI, al8, shad, SHB in *. Z.div_mod_to_equations. lia.
Qed.

Lemma chkr_munch : forall W m m' p n, chkr m p n -> munch W m m' ->
  (forall x, SHADOW_LO <= x < SHADOW_HI -> outside W x) -> chkr m' p n.
Proof.
  intros W m m' p n C MU HW. apply (chkr_agree m m' p n C). apply (agree_of_munch W m m' _ MU). exact HW.
Qed.

Definition ictx (m : mem) : Prop := icells m /\ icells_ms m /\ icells_sn m /\ m2s_cells m.

Fixpoint in_rl (l : list (Z * Z)) (x : Z) : Prop :=
  match l with [] => False | (lo, hi) :: l' => (lo <= x < hi) \/ in_rl l' x end.
Definition ICR : list (Z * Z) :=
  [(0xbc840, 0xbc870); (0xbd3b8, 0xbd3c0); (0xbe580, 0xbe588); (0xbe668, 0xbe670); (0xbe6b8, 0xbe6c8);
   (0xc5938, 0xc5940); (0xc6618, 0xc6638); (0x157563, 0x157564)].

Lemma ictx_agree : forall m m', ictx m -> agree_on (in_rl ICR) m m' -> wmono asegs m m' -> ictx m'.
Proof.
  intros m m' ((G2 & G1 & RM & SHC & RI) & (M1 & M2 & M3 & M4 & M5) & (N1 & N2 & N3 & N4 & N5 & N6 & N7) & (X1 & X2 & X3)) AG WM.
  assert (RO : forall A cs, ro_cells asegs m A cs -> (forall x, A <= x < A + Z.of_nat (cells_size cs) -> in_rl ICR x) ->
                 ro_cells asegs m' A cs).
  { intros A cs H HX. apply (ro_cells_agree asegs m m' _ _ H). apply (agree_sub _ _ _ _ AG). exact HX. }
  assert (RW : forall A cs, rw_cells asegs m A cs -> (forall x, A <= x < A + Z.of_nat (cells_size cs) -> in_rl ICR x) ->
                 rw_cells asegs m' A cs).
  { intros A cs H HX. apply (rw_cells_agree asegs m m' _ _ H); [| exact WM].
    apply (agree_sub _ _ _ _ AG). exact HX. }
  unfold in_rl, ICR.
  split; [| split; [| split]].
  - split; [| split; [| split; [| split]]]; (apply RO; [assumption| cbn [cells_size csize]; intros x Hx; cbn; lia]).
  - split; [| split; [| split; [| split]]]; (apply RO; [assumption| cbn [cells_size csize]; intros x Hx; cbn; lia]).
  - split; [| split; [| split; [| split; [| split; [| split]]]]];
      first [ apply RO; [assumption| cbn [cells_size csize]; intros x Hx; cbn; lia]
            | apply RW; [assumption| cbn [cells_size csize]; intros x Hx; cbn; lia] ].
  - split; [| split]; (apply RW; [assumption| cbn [cells_size csize]; intros x Hx; cbn; lia]).
Qed.

Lemma ictx_munch : forall W m m', ictx m -> munch W m m' -> wmono asegs m m' ->
  (forall x, in_rl ICR x -> outside W x) -> ictx m'.
Proof.
  intros W m m' C MU WM HW. apply (ictx_agree m m' C); [| exact WM]. apply (agree_of_munch W m m' _ MU). exact HW.
Qed.

Definition PFX_A : Z := 0x10b6c.
Definition XDIG_A : Z := 0x26268.
Definition NULLS_A : Z := 0x207b9.
Definition rod_chk (m : mem) : Prop := chkr m PFX_A 10 /\ chkr m XDIG_A 16 /\ chkr m NULLS_A 7.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_S01_T6_walk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma lxor_onesSAU : forall x, 0 <= x < 2 ^ 64 -> Z.lxor (x mod 2 ^ 64) (2 ^ 64 - 1) = 2 ^ 64 - 1 - x.
Proof.
  intros x H.
  assert (O : Z.ones 64 = 2 ^ 64 - 1) by reflexivity.
  rewrite <- O.
  assert (E : Z.lxor (x mod 2 ^ 64) (Z.ones 64) = Z.land (Z.lnot x) (Z.ones 64)).
  { apply Z.bits_inj'; intros n Hn. rewrite Z.lxor_spec, Z.land_spec, Z.lnot_spec by lia.
    destruct (Z.lt_ge_cases n 64) as [L|L].
    - rewrite Z.mod_pow2_bits_low, Z.ones_spec_low by lia. destruct (Z.testbit x n); reflexivity.
    - rewrite Z.mod_pow2_bits_high, Z.ones_spec_high by lia. rewrite andb_false_r. reflexivity. }
  rewrite E, Z.land_ones, Z.lnot_eq_pred_opp, O by lia.
  rewrite <- (Z.mod_add (- x - 1) 1 (2 ^ 64)) by lia. rewrite Z.mod_small by lia. lia.
Qed.

 
Lemma c0_fieldsSAU : forall c0, 0 <= c0 < 256 ->
  Z.land c0 3 = c0 mod 4 /\ Z.land (Z.shiftr c0 2) 1 = (if Z.testbit c0 2 then 1 else 0)
  /\ Z.shiftl SAU_STEP0 (Z.land (Z.shiftr c0 2) 6 mod 64) = Z.shiftl SAU_STEP0 (2 * ((c0 / 8) mod 4)).
Proof.
  intros c0 H.
  assert (HB : forallb (fun n : nat => let c := Z.of_nat n in
                 (Z.land c 3 =? c mod 4)
                 && (Z.land (Z.shiftr c 2) 1 =? (if Z.testbit c 2 then 1 else 0))
                 && (Z.shiftl SAU_STEP0 (Z.land (Z.shiftr c 2) 6 mod 64) =? Z.shiftl SAU_STEP0 (2 * ((c / 8) mod 4))))
                 (seq 0 256) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in HB. specialize (HB (Z.to_nat c0) ltac:(apply in_seq; lia)). cbv zeta in HB.
  rewrite Z2Nat.id in HB by lia. rewrite !andb_true_iff, !Z.eqb_eq in HB. tauto.
Qed.



Definition t6_recSAU (Fk X : Z) (fkr shv cfg pay paylen rng cfglen rep : Z) : trslotsSAU :=
  TRSSAU (Fk + 128) (Z.lxor ((Fk + 224) mod 2 ^ 64) (2 ^ 64 - 1)) (Fk + 112) Fk fkr shv 0 SAU_FMT_SNAP SAU_FMT_ALLOCS
         cfg AddrAUS.d_ihdr (Fk + 48) (Z.shiftl SAU_STEP0 (Z.land (Z.shiftr X 2) 6 mod 64)) (Z.land (Z.shiftr X 2) 1)
         (Z.land X 3 + 1) pay paylen rng (Z.land X 3) cfglen (Fk + 136) (Fk + 120) (Fk + 816) SAU_FMT_SHORT (Fk + 208)
         SAU_SCW_BASE SAU_SCD_BASE SAU_SCO_BASE SAU_SCI_BASE SAU_STR_TRUNC rep SAU_FNV_PRIME SAU_FNV_BASIS.

 
Lemma t6_slots_cellsSAU : forall Fk X fkr shv cfg pay paylen rng cfglen rep,
  t6_slotsSAU Fk X (Z_to_bv 64 fkr) (Z_to_bv 64 shv) (Z_to_bv 64 cfg) (Z_to_bv 64 pay) (Z_to_bv 64 paylen)
              (Z_to_bv 64 rng) (Z_to_bv 64 cfglen) (Z_to_bv 64 rep)
  = slotsSAU_cells (t6_recSAU Fk X fkr shv cfg pay paylen rng cfglen rep).
Proof. intros. reflexivity. Qed.



Lemma t6_slots_invSAU : forall (F : actxA) (K : spconstSAU) (Fk X rep : Z),
  0 <= X < 256 -> 0 <= Fk + 224 < 2 ^ 64 ->
  V_A F = Fk + 32 -> ac_fr F = Fk ->
  k_repeats K = 1 + X mod 4 -> k_terse K = Z.testbit X 2 ->
  k_step_max K = Z.shiftl SAU_STEP0 (2 * ((X / 8) mod 4)) ->
  let s := t6_recSAU Fk X Fk (shadow_of (Fk + 32)) (ac_cfg F) (ac_pay F) (zlength (k_prog K))
                     (seed_ofSAU (nth 1 (k_cfg K) 0)) (zlength (k_cfg K)) rep in
  slots_invSAU F K s /\ flags_slotsSAU s false.
Proof.
  intros F K Fk X rep X0 FR EV EF KR KT KS s.
  destruct (c0_fieldsSAU X X0) as (C1 & C2 & C3).
  pose proof (lxor_onesSAU (Fk + 224) FR) as LX.
  subst s. unfold slots_invSAU, slots_ctxSAU, flags_slotsSAU.
  cbv [t6_recSAU ta_vp96 ta_nvh ta_vp80 ta_fr ta_fkr ta_shv ta_any_failed ta_fmt_snap ta_fmt_allocs ta_cfg ta_ihdr
       ta_vpc ta_step_max ta_terse ta_repeats ta_pay ta_pay_len ta_rng ta_rep_last ta_cfg_len ta_vp104 ta_vp88
       ta_line ta_fmt_short ta_varena ta_scw ta_scd ta_sco ta_sci ta_str_trunc ta_rep ta_fnvp ta_fnvb].
  rewrite EV, EF, KR, KT, KS, C1, C2, C3, LX.
  repeat split; try reflexivity; try lia; destruct (Z.testbit X 2); reflexivity.
Qed.

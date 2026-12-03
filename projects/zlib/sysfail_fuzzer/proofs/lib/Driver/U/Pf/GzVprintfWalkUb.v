(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import GzVprintfWalkUbS.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.
#[local] Abbreviation mem := (word -> option byte).
Local Ltac bf K := first [br_f K; try clear K | idtac].
Local Ltac brc :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let H := fresh "C" in
      first [assert (H : c = true) by (vm_compute; reflexivity) | assert (H : c = false) by (vm_compute; reflexivity)];
      rewrite H; cbv iota; clear H
  end.
Local Ltac wval := first [ rewrite unsigned_lit by lia; reflexivity
                         | unfold zx32; rewrite ?unsigned_lit by lia; rewrite ?Z.mod_small by lia; rewrite ?unsigned_lit by lia;
                           reflexivity ].
 
Local Ltac ultac := unfold bv_ltu; try unfold zx32; rewrite ?unsigned_lit by lia; rewrite ?Z.mod_small by lia;
                    rewrite ?unsigned_lit by lia.
Local Ltac ltu_dec :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if bv_ltu ?x ?y then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      first [ assert (K : bv_ltu x y = false) by (ultac; apply Z.ltb_ge; lia)
            | assert (K : bv_ltu x y = true) by (ultac; apply Z.ltb_lt; lia) ];
      rewrite K; cbv iota; clear K
  | |- evt _ _ (MS _ _ (if negb (bv_ltu ?x ?y) then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      first [ assert (K : bv_ltu x y = false) by (ultac; apply Z.ltb_ge; lia)
            | assert (K : bv_ltu x y = true) by (ultac; apply Z.ltb_lt; lia) ];
      rewrite K; cbn [negb]; cbv iota; clear K
  end.

 
Local Ltac bz_dec :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if negb (bv_eqb ?x ?y) then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      first [ assert (K : bv_eqb x y = true)
                by (unfold bv_eqb; try unfold z64; rewrite ?unsigned_lit_wrap; apply Z.eqb_eq;
                    rewrite ?Z.mod_small by lia; lia)
            | assert (K : bv_eqb x y = false)
                by (unfold bv_eqb; try unfold z64; rewrite ?unsigned_lit_wrap; apply Z.eqb_neq;
                    rewrite ?Z.mod_small by lia; lia) ];
      rewrite K; cbn [negb]; cbv iota; clear K
  | |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      first [ assert (K : bv_eqb x y = true)
                by (unfold bv_eqb; try unfold z64; rewrite ?unsigned_lit_wrap; apply Z.eqb_eq;
                    rewrite ?Z.mod_small by lia; lia)
            | assert (K : bv_eqb x y = false)
                by (unfold bv_eqb; try unfold z64; rewrite ?unsigned_lit_wrap; apply Z.eqb_neq;
                    rewrite ?Z.mod_small by lia; lia) ];
      rewrite K; cbv iota; clear K
  end.
 
Local Ltac s32z_dec v E :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      first [ assert (K : bv_eqb x y = true) by (rewrite E; vm_compute; reflexivity)
            | assert (K : bv_eqb x y = false)
                by (unfold bv_eqb; try unfold z64; rewrite ?unsigned_lit_wrap; apply Z.eqb_neq;
                    let HH := fresh "HH" in intro HH; apply E; destruct (Z_lt_le_dec v 0);
                    [rewrite Z.mod_small in HH by lia | rewrite Z.mod_small in HH by lia]; lia) ];
      rewrite K; cbv iota; clear K
  | |- evt _ _ (MS _ _ (if negb (bv_eqb ?x ?y) then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      first [ assert (K : bv_eqb x y = true) by (rewrite E; vm_compute; reflexivity)
            | assert (K : bv_eqb x y = false)
                by (unfold bv_eqb; try unfold z64; rewrite ?unsigned_lit_wrap; apply Z.eqb_neq;
                    let HH := fresh "HH" in intro HH; apply E; destruct (Z_lt_le_dec v 0);
                    [rewrite Z.mod_small in HH by lia | rewrite Z.mod_small in HH by lia]; lia) ];
      rewrite K; cbn [negb]; cbv iota; clear K
  end.

 
Lemma trap200_one : forall ia sz, 0 <= ia -> 0 <= sz -> (0 < ia \/ sz = 0) ->
  Z.lxor (Z.b2z (0 <? ia)) (Z.b2z (sz + ia <? 1)) = 1.
Proof.
  intros ia sz I0 S0 [I | Z0];
    destruct (Z.ltb_spec 0 ia); destruct (Z.ltb_spec (sz + ia) 1); cbn; first [reflexivity | lia].
Qed.

Lemma gzv_vac_skip_machineU : gzv_vac_skip_machineU_stmt.
Proof.
  unfold gzv_vac_skip_machineU_stmt. intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 RA RS Hnv HP.
  unfold gz_cells, c4, c8, pick in Hc. cbv zeta in Hnv.
  set (nv := if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) in Hc, Hnv, HP. clearbody nv.
  subst p.
  zstep. zstep.
  destruct Hnv as [Z0 | (NZ & NA & IA0 & IAS & IAP & ROOM)].
  - subst nv. zstep. brc.
    apply evt_done. eapply HP; wval.
  - zstep. bf B0.
    zstep. zstep. zstep.
    rewrite (zb_lxor_ones nv) by lia.
    ltu_dec.
    zstep. zstep. zstep. zstep.
    rewrite (Z.mod_small (gz_size g) 4294967296) by lia.
    ltu_dec.
    zstep. zstep. zstep. zstep.
    rewrite (trap200_one ia (gz_size g)) by lia.
    brc.
    zstep. zstep.
    rewrite (Z.mod_small (gz_avail_in g) 4294967296) by lia.
    ltu_dec.
    apply evt_done. eapply HP; wval.
Qed.

Lemma gzv_vac_to_comp_machineU : gzv_vac_to_comp_machineU_stmt.
Proof.
  unfold gzv_vac_to_comp_machineU_stmt. intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 RA RS Hnv HP.
  unfold gz_cells, c4, c8, pick in Hc. cbv zeta in Hnv.
  set (nv := if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) in Hc, Hnv, HP. clearbody nv.
  destruct Hnv as (NZ & NA & IA0 & IAS & IAP & NOROOM).
  subst p.
  zstep. zstep.
  zstep. bf B0.
  zstep. zstep. zstep.
  rewrite (zb_lxor_ones nv) by lia.
  ltu_dec.
  zstep. zstep. zstep. zstep.
  rewrite (Z.mod_small (gz_size g) 4294967296) by lia.
  ltu_dec.
  zstep. zstep. zstep. zstep.
  rewrite (trap200_one ia (gz_size g)) by lia.
  brc.
  zstep. zstep.
  rewrite (Z.mod_small (gz_avail_in g) 4294967296) by lia.
  ltu_dec.
  zstep. zstep. zstep.
  apply evt_done. eapply HP; first [reflexivity | wval].
Qed.

Lemma gzv_vac_avail0_machineU : gzv_vac_avail0_machineU_stmt.
Proof.
  unfold gzv_vac_avail0_machineU_stmt. intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 A0 IA RE MI HE HZ.
  unfold gz_s32 in RE.
  unfold gz_cells, c4, c8, pick in Hc. rewrite A0 in Hc. cbn [Z.eqb] in Hc.
  subst p.
  replace (ret_pc (Z_to_bv 64 (AddrUS.f_gzvprintf + 224))) with (Z_to_bv 64 (AddrUS.f_gzvprintf + 224))
    by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  pose proof (munch_refl [(bv_unsigned s0 + 136, bv_unsigned s0 + 144)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep. zstep. brc.
  zstep. zstep. zstep. zstep.
  rewrite (sx32_small (gz_err g)) by lia.
  zstep.
  destruct (Z.eq_dec (gz_err g) 0) as [E0 | N0].
  - s32z_dec (gz_err g) E0.
    zstep. apply evt_done.
    eapply (HZ E0);
      [ wval | reflexivity | reflexivity | exact MU | exact WM | exact MI
      | unfold gz_cells, c4, c8, pick; rewrite A0; cbn [Z.eqb]; exact Hc ].
  - s32z_dec (gz_err g) N0.
    apply evt_done.
    eapply (HE N0);
      [ wval | reflexivity | rewrite ?unsigned_lit_wrap; reflexivity | reflexivity
      | exact MU | exact WM | exact MI
      | unfold gz_cells, c4, c8, pick; rewrite A0; cbn [Z.eqb]; exact Hc ].
Qed.

Lemma gzv_vac_to_memmove_machineU : gzv_vac_to_memmove_machineU_stmt.
Proof.
  unfold gzv_vac_to_memmove_machineU_stmt. intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 A0 IA NV MI HP.
  unfold gz_cells, c4, c8, pick in Hc.
  replace (gz_avail_in g =? 0) with false in Hc by (symmetry; apply Z.eqb_neq; lia).
  subst p.
  replace (ret_pc (Z_to_bv 64 (AddrUS.f_gzvprintf + 224))) with (Z_to_bv 64 (AddrUS.f_gzvprintf + 224))
    by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
    let K := fresh "K" in
    assert (K : bv_eqb x y = false)
      by (unfold bv_eqb, zx32; try unfold z64; rewrite (unsigned_lit (gz_avail_in g)) by lia;
          rewrite (Z.mod_small (gz_avail_in g)) by lia; rewrite !unsigned_lit by lia; apply Z.eqb_neq; lia);
    rewrite K; cbv iota; clear K
  end.
  zstep. zstep.
  apply evt_done. eapply HP; wval.
Qed.

Lemma gzv_vac_after_memmove_machineU : gzv_vac_after_memmove_machineU_stmt.
Proof.
  unfold gzv_vac_after_memmove_machineU_stmt. intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 A0 SZ IA NV MI HP.
  unfold gz_cells, c4, c8, pick in Hc.
  replace (gz_avail_in g =? 0) with false in Hc by (symmetry; apply Z.eqb_neq; lia).
  subst p.
  replace (ret_pc (Z_to_bv 64 (AddrUS.f_gzvprintf + 244))) with (Z_to_bv 64 (AddrUS.f_gzvprintf + 244))
    by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  pose proof (munch_refl [(bv_unsigned s0 + 136, bv_unsigned s0 + 144)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep. zstep. zstep. zstep. zstep.
  apply evt_done.
  eapply HP; [ wval | | exact MU | exact WM | exact MI | ].
  - rewrite (sx32_small (gz_size g)), (sx32_small (gz_avail_in g)) by lia.
    rewrite (unsigned_lit (gz_size g)), (unsigned_lit (gz_avail_in g)) by lia.
    destruct (gz_size g <? gz_avail_in g); first [reflexivity | vm_compute; reflexivity].
  - unfold gz_cells, c4, c8, pick.
    change (gz_avail_in (gz_set_next_in (GpBuf 0) g)) with (gz_avail_in g).
    change (gz_next_in (gz_set_next_in (GpBuf 0) g)) with (GpBuf 0).
    replace (gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    cbn [gz_ptr_val]. rewrite Z.add_0_r.
    exact Hc.
Qed.

Lemma gzv_stall_test_machineU : gzv_stall_test_machineU_stmt.
Proof.
  unfold gzv_stall_test_machineU_stmt. intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 RA S3 HS0 HA0 HA1.
  unfold gz_s32 in RA.
  unfold gz_cells, c4, c8, pick in Hc.
  subst p.
  zstep.
  destruct S3 as [S30 | S31].
  - bz_dec.
    zstep. rewrite (sx32_small (gz_again g)) by lia.
    zstep.
    destruct (Z.eq_dec (gz_again g) 0) as [E0 | N0].
    + s32z_dec (gz_again g) E0.
      zstep. rewrite (sx32_small (gz_again g)) by lia.
      zstep. s32z_dec (gz_again g) E0.
      apply evt_done. apply (HA0 E0).
    + s32z_dec (gz_again g) N0.
      apply evt_done. apply (HS0 S30 N0). rewrite ?unsigned_lit_wrap. reflexivity.
  - bz_dec.
    zstep. rewrite (sx32_small (gz_again g)) by lia.
    zstep.
    destruct (Z.eq_dec (gz_again g) 0) as [E0 | N0].
    + s32z_dec (gz_again g) E0.
      apply evt_done. apply (HA0 E0).
    + s32z_dec (gz_again g) N0.
      apply evt_done. apply (HA1 S31 N0).
Qed.

 
Lemma gzv_stall_call_machineU : gzv_stall_call_machineU_stmt.
Proof.
  unfold gzv_stall_call_machineU_stmt. intros until P. intros HP.
  zstep. zstep. zstep. zstep. zstep.
  apply evt_done. eapply HP;
    [ reflexivity | rewrite ?unsigned_lit_wrap; reflexivity | rewrite unsigned_lit by lia; reflexivity ].
Qed.

 
Lemma gzv_stall_machineU : gzv_stall_machineU_stmt.
Proof.
  unfold gzv_stall_machineU_stmt. intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 RE HP.
  unfold gz_s32 in RE.
  unfold gz_cells, c4, c8, pick in Hc.
  subst p.
  replace (ret_pc (Z_to_bv 64 (AddrUS.f_gzvprintf + 316))) with (Z_to_bv 64 (AddrUS.f_gzvprintf + 316))
    by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  zstep. rewrite (sx32_small (gz_err g)) by lia.
  zstep.
  apply evt_done. eapply HP. rewrite ?unsigned_lit_wrap. reflexivity.
Qed.

 
Lemma gzv_err_test_machineU : gzv_err_test_machineU_stmt.
Proof.
  unfold gzv_err_test_machineU_stmt. intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 RE HZ HE.
  unfold gz_s32 in RE.
  unfold gz_cells, c4, c8, pick in Hc.
  subst p.
  zstep. zstep. zstep. rewrite (sx32_small (gz_err g)) by lia.
  zstep.
  destruct (Z.eq_dec (gz_err g) 0) as [E0 | N0].
  - lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      assert (K : bv_eqb x y = true) by (rewrite E0; vm_compute; reflexivity);
      rewrite K; cbv iota; clear K
    end.
    apply evt_done. apply (HZ E0); reflexivity.
  - lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      assert (K : bv_eqb x y = false)
        by (unfold bv_eqb; try unfold z64; rewrite ?unsigned_lit_wrap; apply Z.eqb_neq;
            intro HH; apply N0; destruct (Z_lt_le_dec (gz_err g) 0);
            [rewrite Z.mod_small in HH by lia | rewrite Z.mod_small in HH by lia]; lia);
      rewrite K; cbv iota; clear K
    end.
    apply evt_done. apply (HE N0); [reflexivity | reflexivity | rewrite ?unsigned_lit_wrap; reflexivity].
Qed.

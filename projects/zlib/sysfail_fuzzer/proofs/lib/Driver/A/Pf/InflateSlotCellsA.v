(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
Import ListNotations. Local Open Scope Z_scope.
  Lemma vat_hn15 : forall (m : mem) (vA : Z) (v : vmc) (j : nat) (k p n0 : Z),
    VAT psegsAS m vA v -> length (mv_h v) = NHANDLES -> nth_error (mv_h v) j = Some (k, p, n0) ->
    rw_cells psegsAS m (vA + 208 + 24 * Z.of_nat j) [C8 (wz n0)].
  Proof.
    intros m vA v j k p n0 V HL NTH.
    apply (proj1 (VAT_hsplit psegsAS m vA v HL)) in V. destruct V as (_ & VH & _).
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegsAS m (vA + 192) pre (k, p, n0) post)) in VH. destruct VH as (_ & VE & _).
    rewrite LPRE in VE. unfold hcell in VE.
    pose proof (proj1 (Startup_kit.rw_cells_app psegsAS m _ [C4 (wz k); C4 (wz 0); C8 (wz p)] [C8 (wz n0)]) VE) as [_ X0].
    change (Z.of_nat (cells_size [C4 (wz k); C4 (wz 0); C8 (wz p)])) with 16 in X0.
    replace (vA + 192 + 24 * Z.of_nat j + 16) with (vA + 208 + 24 * Z.of_nat j) in X0 by lia. exact X0.
  Qed.

  Lemma vat_hset15 : forall (m m' : mem) (vA : Z) (v : vmc) (j : nat) (k p n0 nv : Z),
    VAT psegsAS m vA v -> length (mv_h v) = NHANDLES -> nth_error (mv_h v) j = Some (k, p, n0) ->
    munch [(vA + 208 + 24 * Z.of_nat j, vA + 208 + 24 * Z.of_nat j + 8)] m m' -> wmono psegsAS m m' ->
    rw_cells psegsAS m' (vA + 208 + 24 * Z.of_nat j) [C8 (wz nv)] ->
    VAT psegsAS m' vA (set_h v (set_nth j (mv_h v) (k, p, nv))).
  Proof.
    intros m m' vA v j k p n0 nv V HL NTH MU WM CN.
    assert (JL : (j < 16)%nat) by (unfold NHANDLES in HL; rewrite <- HL; apply nth_error_Some; congruence).
    apply (proj1 (VAT_hsplit psegsAS m vA v HL)) in V. destruct V as (VLO' & VH & VHI).
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). subst j. rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegsAS m (vA + 192) pre (k, p, n0) post)) in VH. destruct VH as (VH1 & VE & VH2).
    unfold hcell in VE.
    assert (HL1 : Z.of_nat (cells_size (hcells pre)) = 24 * Z.of_nat (length pre))
      by (rewrite hcells_size, Nat2Z.inj_mul; reflexivity).
    assert (HL2 : Z.of_nat (cells_size (hcells post)) = 24 * (15 - Z.of_nat (length pre))).
    { rewrite hcells_size, Nat2Z.inj_mul. change (Z.of_nat 24) with 24. f_equal.
      rewrite EHS, length_app in HL. cbn [length] in HL. unfold NHANDLES in HL. lia. }
    assert (HL' : length (mv_h (set_h v (set_nth (length pre) (mv_h v) (k, p, nv)))) = NHANDLES)
      by (cbn [mv_h set_h]; rewrite length_set_nth; exact HL).
    apply (proj2 (VAT_hsplit psegsAS _ vA _ HL')). cbn [mv_h set_h].
    rewrite EHS, ASegKitA.set_nth_mid.
    split; [| split].
    - eapply ShadowKitA.rw_cells_munch; [exact VLO'| exact MU|]. intros x Hx. rewrite vcells_lo_size in Hx. cbn [outside]. lia.
    - apply (proj2 (hcells_split3 psegsAS _ (vA + 192) pre (k, p, nv) post)).
      split; [| split].
      + eapply ShadowKitA.rw_cells_munch; [exact VH1| exact MU|]. intros x Hx. rewrite HL1 in Hx. cbn [outside]. lia.
      + unfold hcell.
        apply (proj2 (Startup_kit.rw_cells_app psegsAS m' _ [C4 (wz k); C4 (wz 0); C8 (wz p)] [C8 (wz nv)])).
        apply (proj1 (Startup_kit.rw_cells_app psegsAS m _ [C4 (wz k); C4 (wz 0); C8 (wz p)] [C8 (wz n0)])) in VE.
        split.
        * eapply ShadowKitA.rw_cells_munch;[exact (proj1 VE)|exact MU|]. intros x range.
          change (Z.of_nat (cells_size [C4 (wz k);C4 (wz 0);C8 (wz p)])) with 16 in range.
          cbn [outside];lia.
        * change (Z.of_nat (cells_size [C4 (wz k);C4 (wz 0);C8 (wz p)])) with 16.
          replace (vA+192+24*Z.of_nat (length pre)+16) with (vA+208+24*Z.of_nat(length pre)) by lia. exact CN.
      + eapply ShadowKitA.rw_cells_munch; [exact VH2| exact MU|]. intros x Hx. rewrite HL2 in Hx. cbn [outside]. lia.
    - eapply ShadowKitA.rw_cells_munch; [exact VHI| exact MU|]. intros x Hx. cbn in Hx. cbn [outside]. lia.
  Qed.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState DeflateGz GzHeader RefDeflateRel DeflInvCore DeflInvMain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzDinvFacts GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DeflMuDefs DeflMuGm DeflMuB0 DeflMuB1 DeflMuL2.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

 
Lemma deflate_gm_ai : forall z ds inp ao flush, 0 <= flush <= 5 ->
  GzDinvFacts.gz_dinv z ds -> DeflateState.ds_gzhead ds = 0 -> RefDeflateRel.zcall_ok (mkZCall inp ao z) ->
  DeflateState.cs_avail_in (DeflateState.ds_strm (fst (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) flush)))
  = zlength inp - zr_consumed (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) flush)).
Proof.
  intros z ds inp ao flush HF5 (DI0 & LB & AD & _) G0 ZC.
  destruct (GzDinvFacts.DI_status ds DI0) as (N1 & N2 & N3 & N4).
  rewrite (ZdDeflGzU.deflate_gm_null GzHeader.gz_header_zero ds (mkZCall inp ao z) flush G0 N1 N2 N3 N4).
  cbn [snd fst]. unfold DeflateState.zret_of_cs. cbn [zr_consumed].
  set (s := DeflateState.set_strm ds (DeflateState.cstrm_of_call (mkZCall inp ao z))).
  pose proof (DeflInvCore.dcore_entry (DeflateState.ds_w_size ds) (DeflateState.ds_hash_size ds) (DeflateState.ds_lit_bufsize ds * 4)
                (zlength inp) ao (zs_total_out z) ds (mkZCall inp ao z) DI0 ZC AD eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as D.
  fold s in D.
  assert (HF : 0 <= flush < 16) by lia.
  destruct (DeflInvCore.core_inv (DeflateState.ds_w_size ds) (DeflateState.ds_hash_size ds) (DeflateState.ds_lit_bufsize ds * 4)
              (zlength inp) ao (zs_total_out z) DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds LB flush HF s D)
    as (_ & D1 & _).
  pose proof (DeflInvCore.co_call _ _ _ _ _ _ _ D1) as CL1. pose proof (dc_in _ _ _ _ CL1) as IN1.
  lia.
Qed.

 
Lemma wok_cfg : forall g z ds, gz_wok g -> gz_size g <> 0 -> gz_direct g = 0 -> gz_strm g = GzDef z ds ->
  DeflateState.ds_w_size ds = 32768 /\ DeflateState.ds_lit_bufsize ds = 16384 /\ 0 <= gz_avail_out g <= gz_size g.
Proof.
  intros g z ds W NZ DZ EG. pose proof W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZN).
  destruct (ZN NZ) as (_ & _ & _ & _ & D0).
  destruct (D0 DZ) as (b & os & z0 & ds0 & q & OUT & ZL & BL & ES & GH & WS & LBS & HD & NO & N0 & NQ & QS & AO).
  rewrite EG in ES. injection ES as <- <-. lia.
Qed.

 
Lemma gm_strm2 : forall s c1 c2, DeflateState.cs_avail_in c1 = DeflateState.cs_avail_in c2 ->
  DeflMuGm.mu_gm (DeflateState.set_strm s c1) = DeflMuGm.mu_gm (DeflateState.set_strm s c2).
Proof.
  intros s c1 c2 E. rewrite <- (DeflMuL2.gm_set_strm (DeflateState.set_strm s c1) c2) by (destruct s; cbn; congruence).
  destruct s; reflexivity.
Qed.

Lemma gm_bounds : forall s, DeflateState.ds_lit_bufsize s = 16384 -> 0 <= DeflMuDefs.mu_beta s ->
  0 <= DeflateState.ds_pending s -> 0 <= DeflateState.ds_bi_valid s ->
  0 <= DeflMuGm.mu_gm s <= DeflMuDefs.mu_run s + 16 + 8 + 65536.
Proof.
  intros s L B P V. unfold DeflMuGm.mu_gm, DeflMuGm.mu_H, DeflMuGm.mu_T, DeflMuGm.mu_F, DeflMuDefs.mu_run, DeflMuDefs.mu_blocks.
  rewrite L.
  assert (0 <= (DeflMuDefs.mu_beta s + (16384 - 2)) / (16384 - 1)) by (apply Z.div_pos; lia).
  assert (0 <= (DeflateState.ds_bi_valid s + 7) / 8) by (apply Z.div_pos; lia).
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; nia.
Qed.

Definition W (g : gzst) : Prop := GzWriteRun.gz_wokw g /\ 8 <= gz_size g /\ gz_direct g = 0.

Section Fuel.
   
  Hypothesis STEP : forall g flush, GzWriteRun.gz_wokw g -> 8 <= gz_size g -> gz_direct g = 0 -> 0 <= flush <= 5 ->
    0 < gz_avail_out g ->
    let '(g', _, rc, made) := defl_step g [] flush in rc <> ZW_STREAM_ERROR ->
    exists z ds, gz_strm g = GzDef z ds
      /\ GzDinvFacts.gz_dinv z ds /\ DeflateState.ds_gzhead ds = 0
      /\ RefDeflateRel.zcall_ok (mkZCall (in_src g []) (gz_avail_out g) z)
      /\ zr_rc (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g []) (gz_avail_out g) z) flush))
         <> Z_STREAM_ERROR
      /\ made = zlength (zr_output (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds
                                           (mkZCall (in_src g []) (gz_avail_out g) z) flush)))
      /\ gz_strm g' = GzDef (zr_strm (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds
                                           (mkZCall (in_src g []) (gz_avail_out g) z) flush)))
                           (fst (DeflateGz.deflate_gm GzHeader.gz_header_zero ds
                                   (mkZCall (in_src g []) (gz_avail_out g) z) flush))
      /\ gz_avail_in g' = gz_avail_in g - zr_consumed (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds
                                                            (mkZCall (in_src g []) (gz_avail_out g) z) flush))
      /\ gz_avail_out g' = gz_avail_out g - made
      /\ GzWriteRun.gz_wokw g' /\ gz_size g' = gz_size g /\ gz_direct g' = gz_direct g
      /\ 0 <= gz_avail_out g'
      /\ zlength (in_src g []) = gz_avail_in g
      /\ zlength (in_src g' []) = gz_avail_in g'.
   
  Hypothesis CALL : forall g, W g -> exists z ds, gz_strm g = GzDef z ds
      /\ GzDinvFacts.gz_dinv z ds /\ RefDeflateRel.zcall_ok (mkZCall (in_src g []) (gz_avail_out g) z)
      /\ zlength (in_src g []) = gz_avail_in g.
   
  Hypothesis NONFILL3 : forall g flush, GzWriteRun.gz_wokw g -> 8 <= gz_size g -> 0 <= flush <= 5 -> 0 < gz_avail_out g ->
    let '(g1, _, rc1, made1) := defl_step g [] flush in rc1 <> ZW_STREAM_ERROR -> 0 < made1 -> 0 < gz_avail_out g1 ->
    let '(_, _, rc2, made2) := defl_step g1 [] flush in rc2 = ZW_STREAM_ERROR \/ made2 = 0.

  Lemma cfg_W : forall g z ds, W g -> gz_strm g = GzDef z ds ->
    DeflateState.ds_lit_bufsize ds <= DeflateState.ds_w_size ds.
  Proof using.
    intros g z ds (WK & S8 & DZ) EG. destruct WK as [WK _].
    destruct (wok_cfg g z ds WK ltac:(lia) DZ EG) as (A & B & _). lia.
  Qed.

  Lemma glue_W : forall flush, 0 <= flush <= 5 -> forall g, W g -> 0 < gz_avail_out g ->
    let '(g', _, rc, made) := defl_step g [] flush in rc <> ZW_STREAM_ERROR ->
    exists z ds, gz_strm g = GzDef z ds
      /\ GzDinvFacts.gz_dinv z ds /\ DeflateState.ds_gzhead ds = 0 /\ RefDeflateRel.zcall_ok (mkZCall (in_src g []) (gz_avail_out g) z)
      /\ zr_rc (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g []) (gz_avail_out g) z) flush)) <> Z_STREAM_ERROR
      /\ made = zlength (zr_output (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g []) (gz_avail_out g) z) flush)))
      /\ gz_strm g' = GzDef (zr_strm (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g []) (gz_avail_out g) z) flush)))
                           (fst (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g []) (gz_avail_out g) z) flush))
      /\ gz_avail_out g' = gz_avail_out g - made /\ 0 <= gz_avail_out g'
      /\ W g' /\ gz_size g' = gz_size g
      /\ zlength (in_src g' []) = DeflateState.cs_avail_in (DeflateState.ds_strm
           (fst (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g []) (gz_avail_out g) z) flush))).
  Proof using STEP.
    intros flush HF g (WK & S8 & DZ) A0. pose proof (STEP g flush WK S8 DZ HF A0) as ST.
    destruct (defl_step g [] flush) as [[[g' e] rc] made] eqn:ES. intros NE.
    destruct (ST NE) as (z & ds & EG & DI & G0 & ZC & NE2 & MD & EG' & AI' & AO' & WK' & SZ & DR & AO0 & L0 & L1).
    exists z, ds. pose proof (deflate_gm_ai z ds (in_src g []) (gz_avail_out g) flush HF DI G0 ZC) as AI.
    refine (conj EG (conj DI (conj G0 (conj ZC (conj NE2 (conj MD (conj EG' (conj AO' (conj AO0
              (conj (conj WK' (conj _ _)) (conj SZ _))))))))))); lia.
  Qed.

  Lemma reset_W : forall g, W g -> W (DeflMuL2.gz_reset_out g) /\ DeflMuL2.Phi (DeflMuL2.gz_reset_out g) = DeflMuL2.Phi g
    /\ 0 < gz_avail_out (DeflMuL2.gz_reset_out g) <= gz_size g
    /\ (gz_avail_out g = 0 \/ gz_avail_out g = gz_size g -> gz_avail_out (DeflMuL2.gz_reset_out g) = gz_size g)
    /\ (gz_avail_out g <> 0 -> DeflMuL2.gz_reset_out g = g).
  Proof using CALL.
    intros g (WK & S8 & DZ).
    destruct (GzCompRunPf.ao_keep g WK) as (WK' & _ & _).
    change (GzCompRunPf.ao_fix g) with (DeflMuL2.gz_reset_out g) in WK'.
    pose proof (GzCompRunPf.ao_fix_pos g (proj1 WK) ltac:(lia) DZ) as POS.
    change (GzCompRunPf.ao_fix g) with (DeflMuL2.gz_reset_out g) in POS.
    unfold DeflMuL2.gz_reset_out in *.
    destruct (Z.eqb_spec (gz_avail_out g) 0) as [Z0|Z0].
    - split; [split; [exact WK' | split; [exact S8 | exact DZ]]|].
      split.
      { unfold DeflMuL2.Phi. cbn [gz_strm gz_set_next gz_set_next_out gz_set_avail_out].
        destruct (gz_strm g); first [ (apply gm_strm2; reflexivity) | reflexivity ]. }
      cbn [gz_avail_out gz_set_next gz_set_next_out gz_set_avail_out] in *. split; [lia|]. split; [intros _; reflexivity | intros X; lia].
    - destruct (CALL g (conj WK (conj S8 DZ))) as (z & ds & EG & _ & _ & _).
      destruct (wok_cfg g z ds (proj1 WK) ltac:(lia) DZ EG) as (_ & _ & AOB).
      split; [split; [exact WK | split; [exact S8 | exact DZ]]|]. split; [reflexivity|]. split; [lia|].
      split; [intros [X|X]; [lia | exact X] | intros _; reflexivity].
  Qed.

  Lemma phi_W : forall g, W g -> 0 <= DeflMuL2.Phi g
    /\ (0 <= gz_avail_in g < 2 ^ 32 /\ DeflMuL2.Phi g <= 4 * gz_avail_in g + gz_avail_in g / 4095 + 860000).
  Proof using CALL.
    intros g Wg. pose proof Wg as (WK & S8 & DZ).
    destruct (CALL g Wg) as (z & ds & EG & DI & ZC & IL).
    destruct (wok_cfg g z ds (proj1 WK) ltac:(lia) DZ EG) as (_ & LB & _).
    pose proof (DeflMuB1.call_bounds z ds (in_src g []) (gz_avail_out g) DI ZC LB) as CB. cbv zeta in CB.
    set (s := DeflateState.set_strm ds (DeflateState.cstrm_of_call (mkZCall (in_src g []) (gz_avail_out g) z))) in *.
    destruct CB as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11).
    pose proof (DeflMuB0.mu0_bound s C1 C2 C3 C4 C5 C6 C7 C8) as M0.
    pose proof (gm_bounds s C7 C9 C10 C11) as GB.
    assert (EP : DeflMuL2.Phi g = DeflMuGm.mu_gm s) by (unfold DeflMuL2.Phi; rewrite EG; reflexivity).
    assert (AI : DeflateState.cs_avail_in (DeflateState.ds_strm s) = gz_avail_in g) by (rewrite <- IL; reflexivity).
    rewrite AI in M0, C8. rewrite EP. lia.
  Qed.

   
  Theorem dloop_fuel_of : GzCompRunPf.DLOOP_FUEL.
  Proof using STEP CALL NONFILL3.
    unfold GzCompRunPf.DLOOP_FUEL. intros g flush WK S8 DZ HF.
    assert (EF : GzCompRunPf.fl_ends = DeflMuL2.fl_ends) by reflexivity. rewrite EF.
    apply (DeflMuL2.fl_ends_dfuel flush HF W).
    - exact reset_W.
    - intros g0 (_ & X & _). exact X.
    - intros g0 W0. exact (proj1 (phi_W g0 W0)).
    - exact (DeflMuL2.pass_of_glue flush HF W cfg_W (glue_W flush HF)).
    - intros g0 (WK0 & S80 & _) A0. exact (NONFILL3 g0 flush WK0 S80 HF A0).
    - intros g0 W0. exact (proj2 (phi_W g0 W0)).
    - split; [exact WK | split; [exact S8 | exact DZ]].
  Qed.
End Fuel.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DeflMuStep GzDeflNonfill.

 
Theorem dloop_fuel : GzCompRunPf.DLOOP_FUEL.
Proof.
  exact (dloop_fuel_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DeflMuStep.defl_step_glue
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DeflMuStep.wok_call
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDeflNonfill.defl_step_nonfill_ends).
Qed.

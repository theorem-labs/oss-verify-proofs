(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState DeflateGz GzHeader RefDeflateRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzDinvFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DeflMuDefs DeflMuGm DeflMuB0.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

 
Fixpoint fl_ends (flush : Z) (fuel : nat) (g : gzst) : bool :=
  match fuel with
  | O => false
  | S f =>
      let g := if gz_avail_out g =? 0 then gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size g) g)) else g in
      let '(g', _, rc, made) := defl_step g [] flush in
      if (rc =? ZW_STREAM_ERROR) || (made =? 0) then true else fl_ends flush f g'
  end.

Definition gz_reset_out (g : gzst) : gzst :=
  if gz_avail_out g =? 0 then gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size g) g)) else g.

 
Definition Phi (g : gzst) : Z :=
  match gz_strm g with
  | GzDef z ds => DeflMuGm.mu_gm (DeflateState.set_strm ds (DeflateState.cstrm_of_call (mkZCall (in_src g []) (gz_avail_out g) z)))
  | _ => 0
  end.

 
Definition need (g : gzst) : Z :=
  if (gz_avail_out g =? 0) || (gz_avail_out g =? gz_size g) then Phi g / 2 + 2 else (Phi g + 5) / 2 + 3.

 
Lemma gm_set_strm : forall s c, DeflateState.cs_avail_in c = DeflateState.cs_avail_in (DeflateState.ds_strm s) ->
  DeflMuGm.mu_gm (DeflateState.set_strm s c) = DeflMuGm.mu_gm s.
Proof.
  intros s c E. unfold DeflMuGm.mu_gm, DeflMuGm.mu_H, DeflMuGm.mu_T, DeflMuGm.mu_F, DeflMuDefs.mu_run,
    DeflMuDefs.mu_blocks, DeflMuDefs.mu_beta. destruct s; cbn. rewrite E. reflexivity.
Qed.

Section Pass.
  Variable flush : Z.
  Hypothesis Hflush : 0 <= flush <= 5.
  Variable W : gzst -> Prop.
  Hypothesis CFG : forall g z ds, W g -> gz_strm g = GzDef z ds -> DeflateState.ds_lit_bufsize ds <= DeflateState.ds_w_size ds.
   
  Hypothesis GLUE : forall g, W g -> 0 < gz_avail_out g ->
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

  Lemma pass_of_glue : forall g, W g -> 0 < gz_avail_out g ->
    let '(g', _, rc, made) := defl_step g [] flush in rc <> ZW_STREAM_ERROR ->
    W g' /\ 0 <= made /\ gz_avail_out g' = gz_avail_out g - made /\ 0 <= gz_avail_out g' /\ gz_size g' = gz_size g
    /\ made + Phi g' <= Phi g + DeflMuGm.mu_mk flush.
  Proof using Hflush CFG GLUE.
    intros g Wg A0. pose proof (GLUE g Wg A0) as GL.
    destruct (defl_step g [] flush) as [[[g' e] rc] made] eqn:ES. intros NE.
    destruct (GL NE) as (z & ds & EG & DI & G0 & ZC & NE2 & MD & EG' & AO' & AO0 & W' & SZ & AI').
    set (call := mkZCall (in_src g []) (gz_avail_out g) z) in *.
    pose proof (DeflMuGm.deflate_gm_mu z ds (in_src g []) (gz_avail_out g) flush Hflush DI G0 (CFG g z ds Wg EG) ZC A0 NE2) as B.
    fold call in B.
    assert (P0 : Phi g = DeflMuGm.mu_gm (DeflateState.set_strm ds (DeflateState.cstrm_of_call call)))
      by (unfold Phi; rewrite EG; reflexivity).
    assert (P1 : Phi g' = DeflMuGm.mu_gm (fst (DeflateGz.deflate_gm GzHeader.gz_header_zero ds call flush))).
    { unfold Phi. rewrite EG'. apply gm_set_strm. rewrite <- AI'. reflexivity. }
    assert (Z0 : 0 <= made) by (rewrite MD; unfold zlength; lia).
    repeat split; try assumption; lia.
  Qed.
End Pass.

Section Count.
  Variable flush : Z.
  Hypothesis Hflush : 0 <= flush <= 5.
  Variable W : gzst -> Prop.

   
  Hypothesis RESET_OK : forall g, W g -> W (gz_reset_out g) /\ Phi (gz_reset_out g) = Phi g
    /\ 0 < gz_avail_out (gz_reset_out g) <= gz_size g
    /\ (gz_avail_out g = 0 \/ gz_avail_out g = gz_size g -> gz_avail_out (gz_reset_out g) = gz_size g)
    /\ (gz_avail_out g <> 0 -> gz_reset_out g = g).
  Hypothesis SIZE8 : forall g, W g -> 8 <= gz_size g.
  Hypothesis PHI_NN : forall g, W g -> 0 <= Phi g.
   
  Hypothesis PASS : forall g, W g -> 0 < gz_avail_out g ->
    let '(g', _, rc, made) := defl_step g [] flush in rc <> ZW_STREAM_ERROR ->
    W g' /\ 0 <= made /\ gz_avail_out g' = gz_avail_out g - made /\ 0 <= gz_avail_out g' /\ gz_size g' = gz_size g
    /\ made + Phi g' <= Phi g + DeflMuGm.mu_mk flush.
   
  Hypothesis NONFILL : forall g, W g -> 0 < gz_avail_out g ->
    let '(g1, _, rc1, made1) := defl_step g [] flush in rc1 <> ZW_STREAM_ERROR -> 0 < made1 -> 0 < gz_avail_out g1 ->
    let '(_, _, rc2, made2) := defl_step g1 [] flush in rc2 = ZW_STREAM_ERROR \/ made2 = 0.

  Lemma mk_le6 : DeflMuGm.mu_mk flush <= 6.
  Proof using. unfold DeflMuGm.mu_mk. destruct ((1 <=? flush) && (flush <=? 3)); lia. Qed.

  Lemma need_ge2 : forall g, W g -> 2 <= need g.
  Proof using PHI_NN.
    intros g Wg. pose proof (PHI_NN g Wg) as N. unfold need.
    assert (0 <= Phi g / 2) by (apply Z.div_pos; lia). assert (0 <= (Phi g + 5) / 2) by (apply Z.div_pos; lia).
    destruct ((gz_avail_out g =? 0) || (gz_avail_out g =? gz_size g)); lia.
  Qed.

  Theorem fl_ends_need : forall f g, W g -> need g <= Z.of_nat f -> fl_ends flush f g = true.
  Proof using Hflush RESET_OK SIZE8 PHI_NN PASS NONFILL.
    induction f as [|f IH]; intros g Wg NF.
    { pose proof (need_ge2 g Wg). lia. }
    cbn [fl_ends]. fold (gz_reset_out g).
    destruct (RESET_OK g Wg) as (W1 & P1 & A1 & AF & AK).
    set (g1 := gz_reset_out g) in *.
    pose proof (PASS g1 W1 ltac:(lia)) as PS. pose proof (NONFILL g1 W1 ltac:(lia)) as NL.
    destruct (defl_step g1 [] flush) as [[[g' e] rc] made] eqn:ES.
    destruct ((rc =? ZW_STREAM_ERROR) || (made =? 0)) eqn:EB; [reflexivity|].
    apply orb_false_iff in EB as [EB1 EB2]. apply Z.eqb_neq in EB1. apply Z.eqb_neq in EB2.
    destruct (PS EB1) as (W' & M0 & AO' & AO'0 & SZ' & DROP).
    pose proof mk_le6 as MK. pose proof (PHI_NN g' W') as N'. pose proof (PHI_NN g Wg) as N.
    pose proof (SIZE8 g1 W1) as S8. pose proof (SIZE8 g Wg) as S8g.
    destruct (Z.eq_dec (gz_avail_out g') 0) as [FILL|NOFILL].
    -  
      apply IH; [exact W'|].
      assert (NG' : need g' = Phi g' / 2 + 2)
        by (unfold need; rewrite FILL; reflexivity).
      rewrite NG'. unfold need in NF.
      destruct (Z.eq_dec (gz_avail_out g) 0) as [Z0|Z0].
      + assert (E1 : gz_avail_out g1 = gz_size g) by (apply AF; left; exact Z0).
        replace ((gz_avail_out g =? 0) || (gz_avail_out g =? gz_size g)) with true in NF by (rewrite Z0; reflexivity).
        assert (MS : made = gz_size g) by lia.
        assert (Phi g' <= Phi g - 2) by lia.
        assert (Phi g' / 2 <= (Phi g - 2) / 2) by (apply Z.div_le_mono; lia).
        assert (E2 : (Phi g - 2) / 2 = Phi g / 2 - 1)
          by (replace (Phi g) with ((Phi g - 2) + 1 * 2) at 2 by ring; rewrite Z.div_add by lia; ring).
        rewrite Nat2Z.inj_succ in NF. lia.
      + rewrite (AK Z0) in *. subst g1.
        destruct (Z.eqb_spec (gz_avail_out g) (gz_size g)) as [ZS|ZS].
        * replace ((gz_avail_out g =? 0) || true) with true in NF by (destruct (gz_avail_out g =? 0); reflexivity).
          assert (MS : made = gz_size g) by lia.
          assert (Phi g' <= Phi g - 2) by lia.
          assert (Phi g' / 2 <= (Phi g - 2) / 2) by (apply Z.div_le_mono; lia).
          assert (E2 : (Phi g - 2) / 2 = Phi g / 2 - 1)
            by (replace (Phi g) with ((Phi g - 2) + 1 * 2) at 2 by ring; rewrite Z.div_add by lia; ring).
          rewrite Nat2Z.inj_succ in NF. lia.
        * replace ((gz_avail_out g =? 0) || false) with false in NF
            by (replace (gz_avail_out g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Z0); reflexivity).
          assert (Phi g' <= Phi g + 5) by lia.
          assert (Phi g' / 2 <= (Phi g + 5) / 2) by (apply Z.div_le_mono; lia).
          rewrite Nat2Z.inj_succ in NF. lia.
    -  
      destruct f as [|f0].
      { exfalso. pose proof (need_ge2 g Wg). rewrite Nat2Z.inj_succ in NF. cbn in NF. lia. }
      cbn [fl_ends]. fold (gz_reset_out g').
      destruct (RESET_OK g' W') as (_ & _ & _ & _ & AK').
      rewrite (AK' NOFILL).
      specialize (NL EB1 ltac:(lia) ltac:(lia)).
      destruct (defl_step g' [] flush) as [[[g'' e'] rc2] made2].
      destruct NL as [X|X]; rewrite X; [rewrite Z.eqb_refl; reflexivity | rewrite Z.eqb_refl, orb_true_r; reflexivity].
  Qed.

   
  Hypothesis MU0 : forall g, W g -> 0 <= gz_avail_in g < 2 ^ 32
    /\ Phi g <= 4 * gz_avail_in g + gz_avail_in g / 4095 + 860000.

  Theorem fl_ends_dfuel : forall g, W g -> fl_ends flush (dfuel g) g = true.
  Proof using Hflush RESET_OK SIZE8 PHI_NN PASS NONFILL MU0.
    intros g Wg. apply fl_ends_need; [exact Wg|].
    destruct (MU0 g Wg) as (N & B). pose proof (PHI_NN g Wg) as P.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DeflMuB0.mu0_fuel (gz_avail_in g) N) as F.
    unfold dfuel. rewrite Z2Nat.id by lia.
    assert (A1 : Phi g / 2 + 2 <= (Phi g + 5) / 2 + 3)
      by (assert (Phi g / 2 <= (Phi g + 5) / 2) by (apply Z.div_le_mono; lia); lia).
    assert (A2 : (Phi g + 5) / 2 + 3 <= (4 * gz_avail_in g + gz_avail_in g / 4095 + 860000 + 24) / 2 + 2).
    { assert (X : (Phi g + 5) / 2 + 3 = (Phi g + 11) / 2)
        by (replace (Phi g + 11) with ((Phi g + 5) + 3 * 2) by ring; rewrite Z.div_add by lia; ring).
      assert (Y : (4 * gz_avail_in g + gz_avail_in g / 4095 + 860000 + 24) / 2 + 2
                  = (4 * gz_avail_in g + gz_avail_in g / 4095 + 860000 + 28) / 2)
        by (replace (4 * gz_avail_in g + gz_avail_in g / 4095 + 860000 + 28)
              with ((4 * gz_avail_in g + gz_avail_in g / 4095 + 860000 + 24) + 2 * 2) by ring;
            rewrite Z.div_add by lia; ring).
      rewrite X, Y. apply Z.div_le_mono; lia. }
    unfold need. destruct ((gz_avail_out g =? 0) || (gz_avail_out g =? gz_size g)); lia.
  Qed.
End Count.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState DeflateGz GzHeader RefDeflateRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DeflMuDefs DeflMuGm DeflMuB0.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

 
Fixpoint fl_endsx (flush : Z) (fuel : nat) (g : gzst) (ext : list Z) : bool :=
  match fuel with
  | O => false
  | S f =>
      let g := if gz_avail_out g =? 0
               then gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size g) g)) else g in
      let '(g', ext', rc, made) := GzWrite_m.defl_step g ext flush in
      if (rc =? GzWrite_m.ZW_STREAM_ERROR) || (made =? 0) then true else fl_endsx flush f g' ext'
  end.

 
Definition rs_out (g : gzst) : gzst :=
  if gz_avail_out g =? 0 then gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size g) g)) else g.

Lemma fl_endsx_S : forall flush f g ext, fl_endsx flush (S f) g ext =
  (let '(g', ext', rc, made) := defl_step (rs_out g) ext flush in
   if (rc =? ZW_STREAM_ERROR) || (made =? 0) then true else fl_endsx flush f g' ext').
Proof. reflexivity. Qed.

 
Definition PhiX (g : gzst) (ext : list Z) : Z :=
  match gz_strm g with
  | GzDef z ds =>
      DeflMuGm.mu_gm (DeflateState.set_strm ds (DeflateState.cstrm_of_call (mkZCall (in_src g ext) (gz_avail_out g) z)))
  | _ => 0
  end.

 
Definition needX (g : gzst) (ext : list Z) : Z :=
  if (gz_avail_out g =? 0) || (gz_avail_out g =? gz_size g) then PhiX g ext / 2 + 2 else (PhiX g ext + 5) / 2 + 3.

 
Lemma gm_set_strm_x : forall s c, DeflateState.cs_avail_in c = DeflateState.cs_avail_in (DeflateState.ds_strm s) ->
  DeflMuGm.mu_gm (DeflateState.set_strm s c) = DeflMuGm.mu_gm s.
Proof.
  intros s c E. unfold DeflMuGm.mu_gm, DeflMuGm.mu_H, DeflMuGm.mu_T, DeflMuGm.mu_F, DeflMuDefs.mu_run,
    DeflMuDefs.mu_blocks, DeflMuDefs.mu_beta. destruct s; cbn. rewrite E. reflexivity.
Qed.

Section PassX.
  Variable flush : Z.
  Hypothesis Hflush : 0 <= flush <= 5.
  Variable W : gzst -> list Z -> Prop.
  Hypothesis CFG : forall g ext z ds, W g ext -> gz_strm g = GzDef z ds ->
    DeflateState.ds_lit_bufsize ds <= DeflateState.ds_w_size ds.
   
  Hypothesis GLUE : forall g ext, W g ext -> 0 < gz_avail_out g ->
    let '(g', ext', rc, made) := defl_step g ext flush in rc <> ZW_STREAM_ERROR ->
    exists z ds, gz_strm g = GzDef z ds
      /\ GzDinvFacts.gz_dinv z ds /\ DeflateState.ds_gzhead ds = 0
      /\ RefDeflateRel.zcall_ok (mkZCall (in_src g ext) (gz_avail_out g) z)
      /\ zr_rc (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g ext) (gz_avail_out g) z) flush))
         <> Z_STREAM_ERROR
      /\ made = zlength (zr_output (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds
                                            (mkZCall (in_src g ext) (gz_avail_out g) z) flush)))
      /\ gz_strm g' = GzDef (zr_strm (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds
                                             (mkZCall (in_src g ext) (gz_avail_out g) z) flush)))
                           (fst (DeflateGz.deflate_gm GzHeader.gz_header_zero ds
                                   (mkZCall (in_src g ext) (gz_avail_out g) z) flush))
      /\ gz_avail_out g' = gz_avail_out g - made /\ 0 <= gz_avail_out g'
      /\ W g' ext' /\ gz_size g' = gz_size g
      /\ zlength (in_src g' ext') = DeflateState.cs_avail_in (DeflateState.ds_strm
           (fst (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g ext) (gz_avail_out g) z) flush))).

  Lemma pass_of_gluex : forall g ext, W g ext -> 0 < gz_avail_out g ->
    let '(g', ext', rc, made) := defl_step g ext flush in rc <> ZW_STREAM_ERROR ->
    W g' ext' /\ 0 <= made /\ gz_avail_out g' = gz_avail_out g - made /\ 0 <= gz_avail_out g'
    /\ gz_size g' = gz_size g /\ made + PhiX g' ext' <= PhiX g ext + DeflMuGm.mu_mk flush.
  Proof using Hflush CFG GLUE.
    intros g ext Wg A0. pose proof (GLUE g ext Wg A0) as GL.
    destruct (defl_step g ext flush) as [[[g' e] rc] made] eqn:ES. intros NE.
    destruct (GL NE) as (z & ds & EG & DI & G0 & ZC & NE2 & MD & EG' & AO' & AO0 & W' & SZ & AI').
    set (call := mkZCall (in_src g ext) (gz_avail_out g) z) in *.
    pose proof (DeflMuGm.deflate_gm_mu z ds (in_src g ext) (gz_avail_out g) flush Hflush DI G0 (CFG g ext z ds Wg EG)
                  ZC A0 NE2) as B.
    fold call in B.
    assert (P0 : PhiX g ext = DeflMuGm.mu_gm (DeflateState.set_strm ds (DeflateState.cstrm_of_call call)))
      by (unfold PhiX; rewrite EG; reflexivity).
    assert (P1 : PhiX g' e = DeflMuGm.mu_gm (fst (DeflateGz.deflate_gm GzHeader.gz_header_zero ds call flush))).
    { unfold PhiX. rewrite EG'. apply gm_set_strm_x. rewrite <- AI'. reflexivity. }
    assert (Z0 : 0 <= made) by (rewrite MD; unfold zlength; lia).
    repeat split; try assumption; lia.
  Qed.
End PassX.

Section CountX.
  Variable flush : Z.
  Hypothesis Hflush : 0 <= flush <= 5.
  Variable W : gzst -> list Z -> Prop.

   
  Hypothesis RESET_OK : forall g ext, W g ext -> W (rs_out g) ext /\ PhiX (rs_out g) ext = PhiX g ext
    /\ 0 < gz_avail_out (rs_out g) <= gz_size g
    /\ (gz_avail_out g = 0 \/ gz_avail_out g = gz_size g -> gz_avail_out (rs_out g) = gz_size g)
    /\ (gz_avail_out g <> 0 -> rs_out g = g).
  Hypothesis SIZE8 : forall g ext, W g ext -> 8 <= gz_size g.
  Hypothesis PHI_NN : forall g ext, W g ext -> 0 <= PhiX g ext.
   
  Hypothesis PASS : forall g ext, W g ext -> 0 < gz_avail_out g ->
    let '(g', ext', rc, made) := defl_step g ext flush in rc <> ZW_STREAM_ERROR ->
    W g' ext' /\ 0 <= made /\ gz_avail_out g' = gz_avail_out g - made /\ 0 <= gz_avail_out g'
    /\ gz_size g' = gz_size g /\ made + PhiX g' ext' <= PhiX g ext + DeflMuGm.mu_mk flush.
   
  Hypothesis NONFILL : forall g ext, W g ext -> 0 < gz_avail_out g ->
    let '(g1, ext1, rc1, made1) := defl_step g ext flush in
    rc1 <> ZW_STREAM_ERROR -> 0 < made1 -> 0 < gz_avail_out g1 ->
    let '(_, _, rc2, made2) := defl_step g1 ext1 flush in rc2 = ZW_STREAM_ERROR \/ made2 = 0.

  Lemma mk_le6_x : DeflMuGm.mu_mk flush <= 6.
  Proof using. unfold DeflMuGm.mu_mk. destruct ((1 <=? flush) && (flush <=? 3)); lia. Qed.

  Lemma needX_ge2 : forall g ext, W g ext -> 2 <= needX g ext.
  Proof using PHI_NN.
    intros g ext Wg. pose proof (PHI_NN g ext Wg) as N. unfold needX.
    assert (0 <= PhiX g ext / 2) by (apply Z.div_pos; lia).
    assert (0 <= (PhiX g ext + 5) / 2) by (apply Z.div_pos; lia).
    destruct ((gz_avail_out g =? 0) || (gz_avail_out g =? gz_size g)); lia.
  Qed.

  Theorem fl_endsx_need : forall f g ext, W g ext -> needX g ext <= Z.of_nat f -> fl_endsx flush f g ext = true.
  Proof using Hflush RESET_OK SIZE8 PHI_NN PASS NONFILL.
    induction f as [|f IH]; intros g ext Wg NF.
    { pose proof (needX_ge2 g ext Wg). lia. }
    rewrite fl_endsx_S.
    destruct (RESET_OK g ext Wg) as (W1 & P1 & A1 & AF & AK).
    set (g1 := rs_out g) in *.
    pose proof (PASS g1 ext W1 ltac:(lia)) as PS. pose proof (NONFILL g1 ext W1 ltac:(lia)) as NL.
    destruct (defl_step g1 ext flush) as [[[g' e] rc] made] eqn:ES.
    destruct ((rc =? ZW_STREAM_ERROR) || (made =? 0)) eqn:EB; [reflexivity|].
    apply orb_false_iff in EB as [EB1 EB2]. apply Z.eqb_neq in EB1. apply Z.eqb_neq in EB2.
    destruct (PS EB1) as (W' & M0 & AO' & AO'0 & SZ' & DROP).
    pose proof mk_le6_x as MK. pose proof (PHI_NN g' e W') as N'. pose proof (PHI_NN g ext Wg) as N.
    pose proof (SIZE8 g1 ext W1) as S8. pose proof (SIZE8 g ext Wg) as S8g.
    destruct (Z.eq_dec (gz_avail_out g') 0) as [FILL|NOFILL].
    -  
      apply IH; [exact W'|].
      assert (NG' : needX g' e = PhiX g' e / 2 + 2)
        by (unfold needX; rewrite FILL; reflexivity).
      rewrite NG'. unfold needX in NF.
      destruct (Z.eq_dec (gz_avail_out g) 0) as [Z0|Z0].
      + assert (E1 : gz_avail_out g1 = gz_size g) by (apply AF; left; exact Z0).
        replace ((gz_avail_out g =? 0) || (gz_avail_out g =? gz_size g)) with true in NF by (rewrite Z0; reflexivity).
        assert (MS : made = gz_size g) by lia.
        assert (PhiX g' e <= PhiX g ext - 2) by lia.
        assert (PhiX g' e / 2 <= (PhiX g ext - 2) / 2) by (apply Z.div_le_mono; lia).
        assert (E2 : (PhiX g ext - 2) / 2 = PhiX g ext / 2 - 1)
          by (replace (PhiX g ext) with ((PhiX g ext - 2) + 1 * 2) at 2 by ring; rewrite Z.div_add by lia; ring).
        rewrite Nat2Z.inj_succ in NF. lia.
      + rewrite (AK Z0) in *. subst g1.
        destruct (Z.eqb_spec (gz_avail_out g) (gz_size g)) as [ZS|ZS].
        * replace ((gz_avail_out g =? 0) || true) with true in NF by (destruct (gz_avail_out g =? 0); reflexivity).
          assert (MS : made = gz_size g) by lia.
          assert (PhiX g' e <= PhiX g ext - 2) by lia.
          assert (PhiX g' e / 2 <= (PhiX g ext - 2) / 2) by (apply Z.div_le_mono; lia).
          assert (E2 : (PhiX g ext - 2) / 2 = PhiX g ext / 2 - 1)
            by (replace (PhiX g ext) with ((PhiX g ext - 2) + 1 * 2) at 2 by ring; rewrite Z.div_add by lia; ring).
          rewrite Nat2Z.inj_succ in NF. lia.
        * replace ((gz_avail_out g =? 0) || false) with false in NF
            by (replace (gz_avail_out g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Z0); reflexivity).
          assert (PhiX g' e <= PhiX g ext + 5) by lia.
          assert (PhiX g' e / 2 <= (PhiX g ext + 5) / 2) by (apply Z.div_le_mono; lia).
          rewrite Nat2Z.inj_succ in NF. lia.
    -  
      destruct f as [|f0].
      { exfalso. pose proof (needX_ge2 g ext Wg). rewrite Nat2Z.inj_succ in NF. cbn in NF. lia. }
      rewrite fl_endsx_S.
      destruct (RESET_OK g' e W') as (_ & _ & _ & _ & AK').
      rewrite (AK' NOFILL).
      specialize (NL EB1 ltac:(lia) ltac:(lia)).
      destruct (defl_step g' e flush) as [[[g'' e'] rc2] made2].
      destruct NL as [X|X]; rewrite X; [rewrite Z.eqb_refl; reflexivity | rewrite Z.eqb_refl, orb_true_r; reflexivity].
  Qed.

   
  Hypothesis MU0 : forall g ext, W g ext -> 0 <= gz_avail_in g < 2 ^ 32
    /\ PhiX g ext <= 4 * gz_avail_in g + gz_avail_in g / 4095 + 860000.

  Theorem fl_endsx_dfuel : forall g ext, W g ext -> fl_endsx flush (dfuel g) g ext = true.
  Proof using Hflush RESET_OK SIZE8 PHI_NN PASS NONFILL MU0.
    intros g ext Wg. apply fl_endsx_need; [exact Wg|].
    destruct (MU0 g ext Wg) as (N & B). pose proof (PHI_NN g ext Wg) as P.
    pose proof (DeflMuB0.mu0_fuel (gz_avail_in g) N) as F.
    unfold dfuel. rewrite Z2Nat.id by lia.
    assert (A1 : PhiX g ext / 2 + 2 <= (PhiX g ext + 5) / 2 + 3)
      by (assert (PhiX g ext / 2 <= (PhiX g ext + 5) / 2) by (apply Z.div_le_mono; lia); lia).
    assert (A2 : (PhiX g ext + 5) / 2 + 3 <= (4 * gz_avail_in g + gz_avail_in g / 4095 + 860000 + 24) / 2 + 2).
    { assert (X : (PhiX g ext + 5) / 2 + 3 = (PhiX g ext + 11) / 2)
        by (replace (PhiX g ext + 11) with ((PhiX g ext + 5) + 3 * 2) by ring; rewrite Z.div_add by lia; ring).
      assert (Y : (4 * gz_avail_in g + gz_avail_in g / 4095 + 860000 + 24) / 2 + 2
                  = (4 * gz_avail_in g + gz_avail_in g / 4095 + 860000 + 28) / 2)
        by (replace (4 * gz_avail_in g + gz_avail_in g / 4095 + 860000 + 28)
              with ((4 * gz_avail_in g + gz_avail_in g / 4095 + 860000 + 24) + 2 * 2) by ring;
            rewrite Z.div_add by lia; ring).
      rewrite X, Y. apply Z.div_le_mono; lia. }
    unfold needX. destruct ((gz_avail_out g =? 0) || (gz_avail_out g =? gz_size g)); lia.
  Qed.
End CountX.

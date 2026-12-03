(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts GzErrorS StrError GzReadM GzReadFuel GzReadRun
  GzReadRunL GzReadDecompL GzReadDecompB GzReadCarS GzReadUiPf GzReadErrdeadPf GzReadRunPd.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzReadRunPf.
Import ListNotations.
Open Scope Z_scope.

 
 
 


Lemma msgR_le_mpL_room : forall g r x, GzReadM.gz_serious g = false -> ret_ok (fst (fst r)) = true ->
  GzReadRun.gz_atE x = GzReadRun.gz_atE (snd r) -> msgR g r <= 2 - GzReadRunL.gz_mpL x.
Proof.
  intros g r x SG OK AX. pose proof (GzReadRunPd.mpL_range x) as MX.
  assert (M1 : GzReadRun.gz_atE (snd r) = true -> GzReadRunL.gz_mpL x <= 1)
    by (intros A; apply GzReadRunPd.mpL_atE; rewrite AX; exact A).
  unfold msgR. rewrite OK, SG.
  destruct (GzReadRun.gz_atE (snd r)) eqn:A; destruct (GzReadM.gz_serious (snd r)); cbv [andb orb negb].
  all: try specialize (M1 A); lia.
Qed.

 
 
 
Lemma gz_decomp_user_runPdS_B_of : GzReadCarS.gz_inflate_hm_ui_stmt -> GzReadCarS.gz_inflate_hm_errdead_stmt ->
  GzReadDecompB.gz_decomp_user_runPdS_stmtB.
Proof.
  intros UIH D2 g f n N0 N1 ((RH & H0) & MO) RW HG SG.
  pose proof (size_pos_gzip g RH HG) as SZ.
  assert (D : dinv g) by exact (conj (conj RH MO) (conj SZ RW)).
  unfold GzReadFuel.rd_decomp, GzReadM.gz_decomp_m.
  eapply (gz_runLd_bindS (n_dlR g) (GzReadRun.gz_decomp_user_nS g) 2 0 2 ZHooksD.G0); [lia | lia |
    apply decomp_loop_runLP; [exact UIH | exact D2 | exact D | lia | lia] |].
  intros [[ret bytes] g1] kept ((D1 & P1 & S1 & L1 & H1 & NW & Z1) & XX).
  cbn [fst snd] in D1, P1, S1, L1, H1, NW, Z1.
  cbv beta iota zeta.
  pose proof D1 as ((RH1 & MO1) & SZ1 & RW1).
  pose proof XX as (_ & _ & _ & X4). cbn [snd] in X4. pose proof (X4 SG) as SG1.
  pose proof (nowin_range g) as NR0. pose proof (nowin_range g1) as NR1.
  pose proof (msgR_range g (ret, bytes, g1)) as MRr. pose proof (phi_nowin g) as PH0.
  assert (PSI1 : GzReadRun.gz_phi g1 = GzReadRun.gz_phi g - GzReadRun.gz_nowin g + GzReadRun.gz_nowin g1)
    by (unfold GzReadRun.gz_phi; rewrite Z1; lia).
  assert (GOOD : ret_ok ret = true -> n_dlR g (ret, bytes, g1) <= GzReadRun.gz_phi g - GzReadRun.gz_phi g1).
  { intros OKr. pose proof (okf_serious g (ret, bytes, g1) SG OKr XX) as O0. unfold n_dlR. cbn [snd]. lia. }
  assert (BAD : n_dlR g (ret, bytes, g1) <= GzReadRun.gz_phi g + 1) by (unfold n_dlR; cbn [snd]; lia).
  destruct (ret =? ZIface.Z_STREAM_END) eqn:RS.
  { assert (OKr : ret_ok ret = true) by (unfold ret_ok; rewrite RS, orb_true_r; reflexivity).
    pose proof (GOOD OKr) as G1.
    apply gz_runLd_ret; [| lia |].
    - unfold GzReadRun.gz_decomp_user_nS. cbn [fst snd]. rewrite phi_set_how, phi_set_junk, phi_set_have.
      cbn [Z.eqb Pos.eqb]. lia.
    - unfold GzReadRun.rrelUW, GzReadRun.rrelI; cbn [fst snd].
      split.
      + split; [|exact RW1]. split.
        * change (GzReadRun.gz_rhinvE (gz_set_how LOOK (gz_set_junk 0 (gz_set_have 0 g1)))).
          split; [apply rhinv_set_how_look, rhinv_set_junk, rhinv_set_have0; exact RH1 | exact MO1].
        * split; [exact P1 | exact S1].
      + split; [intros _; rewrite phi_set_how, phi_set_junk, phi_set_have; lia|].
        split; [exact SG1|].
        transitivity (Z.of_nat (length bytes)); [apply Z.eq_le_incl; reflexivity | exact L1]. }
  match goal with |- context [if ret =? ?K then 0 else -1] => destruct (ret =? K) eqn:RO end.
  { assert (OKr : ret_ok ret = true).
    { apply Z.eqb_eq in RO. unfold ret_ok. apply orb_true_iff. left. apply Z.eqb_eq. exact RO. }
    pose proof (GOOD OKr) as G1.
    apply gz_runLd_ret; [| lia |].
    - unfold GzReadRun.gz_decomp_user_nS. cbn [fst snd]. rewrite phi_set_have. cbn [Z.eqb Pos.eqb]. lia.
    - unfold GzReadRun.rrelUW, GzReadRun.rrelI; cbn [fst snd].
      split.
      + split; [|exact RW1]. split.
        * change (GzReadRun.gz_rhinvE (gz_set_have 0 g1)). split; [apply rhinv_set_have0; exact RH1 | exact MO1].
        * split; [exact P1 | exact S1].
      + split; [intros _; rewrite phi_set_have; lia|].
        split; [exact SG1|].
        transitivity (Z.of_nat (length bytes)); [apply Z.eq_le_incl; reflexivity | exact L1]. }
  apply gz_runLd_ret; [| lia |].
  - unfold GzReadRun.gz_decomp_user_nS. cbn [fst snd]. cbn [Z.eqb Pos.eqb]. lia.
  - unfold GzReadRun.rrelUW, GzReadRun.rrelI; cbn [fst snd].
    split.
    + split; [|exact RW1]. split.
      * change (GzReadRun.gz_rhinvE (gz_set_have 0 g1)). split; [apply rhinv_set_have0; exact RH1 | exact MO1].
      * split; [exact P1 | exact S1].
    + split; [intros X; cbn in X; discriminate X|].
      split; [exact SG1|].
      transitivity (Z.of_nat (length bytes)); [apply Z.eq_le_incl; reflexivity | exact L1].
Qed.

 
 
 
Lemma gz_decomp_user_runPdL_B_of : GzReadCarS.gz_inflate_hm_ui_stmt -> GzReadCarS.gz_inflate_hm_errdead_stmt ->
  GzReadDecompB.gz_decomp_user_runPdL_stmtB.
Proof.
  intros UIH D2 g f n N0 N1 ((RH & H0) & MO) RW HG AE SG.
  pose proof (size_pos_gzip g RH HG) as SZ.
  assert (D : dinv g) by exact (conj (conj RH MO) (conj SZ RW)).
  assert (MG : GzReadRunL.gz_mpL g = 2) by (unfold GzReadRunL.gz_mpL; rewrite SG, AE; reflexivity).
  unfold GzReadFuel.rd_decomp, GzReadM.gz_decomp_m.
  eapply (gz_runLd_bindS (n_dlR g) (GzReadDecompL.gz_decomp_user_nL g) 2 0 2 ZHooksD.G0); [lia | lia |
    apply decomp_loop_runLP; [exact UIH | exact D2 | exact D | lia | lia] |].
  intros [[ret bytes] g1] kept ((D1 & P1 & S1 & L1 & H1 & NW & Z1) & XX).
  cbn [fst snd] in D1, P1, S1, L1, H1, NW, Z1.
  cbv beta iota zeta.
  pose proof D1 as ((RH1 & MO1) & SZ1 & RW1).
  pose proof XX as (X1 & _ & _ & _). cbn [fst snd] in X1.
  pose proof (nowin_range g) as NR0. pose proof (nowin_range g1) as NR1.
  pose proof (msgR_range g (ret, bytes, g1)) as MRr. pose proof (phi_nowin g) as PH0.
  assert (PSI1 : GzReadRun.gz_phi g1 = GzReadRun.gz_phi g - GzReadRun.gz_nowin g + GzReadRun.gz_nowin g1)
    by (unfold GzReadRun.gz_phi; rewrite Z1; lia).
  assert (GOOD : forall x, ret_ok ret = true -> GzReadRun.gz_phi x = GzReadRun.gz_phi g1 ->
                 GzReadRun.gz_atE x = GzReadRun.gz_atE g1 ->
                 n_dlR g (ret, bytes, g1) <= GzReadRunL.gz_psiL g - GzReadRunL.gz_psiL x
                 /\ GzReadRunL.gz_psiL x <= GzReadRunL.gz_psiL g).
  { intros x OKr PX AX.
    pose proof (msgR_le_mpL_room g (ret, bytes, g1) x SG OKr AX) as M. pose proof (GzReadRunPd.mpL_range x) as MX.
    unfold n_dlR, GzReadRunL.gz_psiL. cbn [snd]. rewrite MG, PX. split; lia. }
  assert (BAD : n_dlR g (ret, bytes, g1) <= GzReadRunL.gz_psiL g + 1)
    by (unfold n_dlR, GzReadRunL.gz_psiL; cbn [snd]; rewrite MG; lia).
   
  assert (SER : ret_ok ret = true -> GzReadM.gz_serious g1 = true ->
                gz_err g1 = Z_MEM_ERROR /\ GzReadRun.gz_atE g1 = true).
  { intros OKr SR. destruct (X1 OKr) as [E | (_ & _ & A1 & E1)]; [rewrite SG in E; congruence|].
    exact (conj E1 A1). }
  destruct (ret =? ZIface.Z_STREAM_END) eqn:RS.
  { assert (OKr : ret_ok ret = true) by (unfold ret_ok; rewrite RS, orb_true_r; reflexivity).
    destruct (GOOD (gz_set_how LOOK (gz_set_junk 0 (gz_set_have (Z.of_nat (length bytes)) g1))) OKr eq_refl eq_refl)
      as (G1 & G2).
    apply gz_runLd_ret; [| lia |].
    - unfold GzReadDecompL.gz_decomp_user_nL. cbn [fst snd]. cbn [Z.eqb Pos.eqb]. lia.
    - unfold GzReadRun.rrelUW, GzReadRun.rrelI; cbn [fst snd].
      split.
      + split; [|exact RW1]. split.
        * change (GzReadRun.gz_rhinvE (gz_set_how LOOK (gz_set_junk 0 (gz_set_have 0 g1)))).
          split; [apply rhinv_set_how_look, rhinv_set_junk, rhinv_set_have0; exact RH1 | exact MO1].
        * split; [exact P1 | exact S1].
      + split; [intros _; exact G2|].
        split; [intros _ SR; exact (SER OKr SR)|].
        transitivity (Z.of_nat (length bytes)); [apply Z.eq_le_incl; reflexivity | exact L1]. }
  match goal with |- context [if ret =? ?K then 0 else -1] => destruct (ret =? K) eqn:RO end.
  { assert (OKr : ret_ok ret = true).
    { apply Z.eqb_eq in RO. unfold ret_ok. apply orb_true_iff. left. apply Z.eqb_eq. exact RO. }
    destruct (GOOD (gz_set_have (Z.of_nat (length bytes)) g1) OKr eq_refl eq_refl) as (G1 & G2).
    apply gz_runLd_ret; [| lia |].
    - unfold GzReadDecompL.gz_decomp_user_nL. cbn [fst snd]. cbn [Z.eqb Pos.eqb]. lia.
    - unfold GzReadRun.rrelUW, GzReadRun.rrelI; cbn [fst snd].
      split.
      + split; [|exact RW1]. split.
        * change (GzReadRun.gz_rhinvE (gz_set_have 0 g1)). split; [apply rhinv_set_have0; exact RH1 | exact MO1].
        * split; [exact P1 | exact S1].
      + split; [intros _; exact G2|].
        split; [intros _ SR; exact (SER OKr SR)|].
        transitivity (Z.of_nat (length bytes)); [apply Z.eq_le_incl; reflexivity | exact L1]. }
  apply gz_runLd_ret; [| lia |].
  - unfold GzReadDecompL.gz_decomp_user_nL. cbn [fst snd]. cbn [Z.eqb Pos.eqb]. lia.
  - unfold GzReadRun.rrelUW, GzReadRun.rrelI; cbn [fst snd].
    split.
    + split; [|exact RW1]. split.
      * change (GzReadRun.gz_rhinvE (gz_set_have 0 g1)). split; [apply rhinv_set_have0; exact RH1 | exact MO1].
      * split; [exact P1 | exact S1].
    + split; [intros X; cbn in X; discriminate X|].
      split; [intros X; discriminate X|].
      transitivity (Z.of_nat (length bytes)); [apply Z.eq_le_incl; reflexivity | exact L1].
Qed.

 
 
 
Lemma gz_decomp_user_runPdS_B : GzReadDecompB.gz_decomp_user_runPdS_stmtB.
Proof. exact (gz_decomp_user_runPdS_B_of GzReadUiPf.gz_inflate_hm_ui GzReadErrdeadPf.gz_inflate_hm_errdead). Qed.

Lemma gz_decomp_user_runPdL_B : GzReadDecompB.gz_decomp_user_runPdL_stmtB.
Proof. exact (gz_decomp_user_runPdL_B_of GzReadUiPf.gz_inflate_hm_ui GzReadErrdeadPf.gz_inflate_hm_errdead). Qed.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzReadM GzReadFuel GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadLfrS.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRun GzReadRunPf GzReadUiPf GzReadFuelSPf.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation strerr := StrError.strerror_m.

 
Definition floop (f n : nat) (g : gzst) : GH -> SMG (Z * gzst) :=
  fun hk => GzReadM.gz_fetch_loop strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
              (@GzReadFuel.rd_decomp strerr f) hk n g.
 
Definition fagain (f n : nat) (g1 : gzst) : GH -> SMG (Z * gzst) :=
  fun hk => if (gz_have g1 =? 0) && ((gz_eof g1 =? 0) || (0 <? gz_avail_in g1)) then floop f n g1 hk
            else ZIface.sret (0, g1).
 
Definition frest_look (f n : nat) (r : Z * gzst) : GH -> SMG (Z * gzst) :=
  fun hk => let '(rc, g1) := r in
            if rc =? -1 then ZIface.sret (-1, g1)
            else if gz_how g1 =? LOOK then ZIface.sret (0, g1)
            else fagain f n g1 hk.
 
Definition frest_decomp (f n : nat) (r : Z * list Z * gzst) : GH -> SMG (Z * gzst) :=
  fun hk => let '(rc, _, g1) := r in
            if rc =? -1 then ZIface.sret (-1, g1) else fagain f n g1 hk.

 
Lemma floop_look : forall (f n : nat) (g : gzst) (hk : GH), (gz_how g =? LOOK) = true ->
  floop f (S n) g hk = ZIface.sbind (GzReadFuel.rd_look strerr hk g) (fun r => frest_look f n r hk).
Proof.
  intros f n g hk H. unfold floop. cbn [GzReadM.gz_fetch_loop]. rewrite H. reflexivity.
Qed.

 
Lemma floop_decomp : forall (f n : nat) (g : gzst) (hk : GH),
  (gz_how g =? LOOK) = false -> (gz_how g =? COPY) = false -> (gz_how g =? GZIP) = true ->
  floop f (S n) g hk
  = ZIface.sbind (GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToOut (2 * gz_size g))
      (fun r => frest_decomp f n r hk).
Proof.
  intros f n g hk H1 H2 H3. unfold floop. cbn [GzReadM.gz_fetch_loop]. rewrite H1, H2, H3. reflexivity.
Qed.

 
Lemma floop_lf : forall (garb : Z -> Z -> Z) (f n : nat) (g : gzst),
  GzReadLfrS.lf (floop f n g (ZHooksS.hooksS garb)).
Proof.
  intros garb f n g. unfold floop.
  exact (GzReadLfrS.fetch_loop_lf strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
           (@GzReadFuel.rd_decomp strerr f) GzReadLfrS.error_h_lf
           (fun garb0 g0 => GzReadLfrS.lf_of_lfr garb0 _ (GzReadLfrS.rd_look_lfr strerr garb0 g0))
           (fun garb0 g0 tgt k => GzReadLfrS.lf_of_lfr garb0 _ (GzReadLfrS.rd_decomp_lfr strerr f garb0 g0 tgt k))
           garb n g).
Qed.

Lemma fagain_lfr : forall (garb : Z -> Z -> Z) (f n : nat) (g1 : gzst), GzRunFacts.gz_lfr garb (fagain f n g1).
Proof.
  intros garb f n g1. apply GzReadLfrS.lfr_of_lf. unfold fagain.
  destruct ((gz_have g1 =? 0) && ((gz_eof g1 =? 0) || (0 <? gz_avail_in g1))); [apply floop_lf| apply GzReadLfrS.lf_ret].
Qed.

Lemma frest_look_lfr : forall (garb : Z -> Z -> Z) (f n : nat) (r : Z * gzst),
  GzRunFacts.gz_lfr garb (frest_look f n r).
Proof.
  intros garb f n [rc g1]. apply GzReadLfrS.lfr_of_lf. unfold frest_look.
  destruct (rc =? -1); [apply GzReadLfrS.lf_ret|].
  destruct (gz_how g1 =? LOOK); [apply GzReadLfrS.lf_ret|].
  exact (GzReadLfrS.lf_of_lfr garb _ (fagain_lfr garb f n g1)).
Qed.

Lemma frest_decomp_lfr : forall (garb : Z -> Z -> Z) (f n : nat) (r : Z * list Z * gzst),
  GzRunFacts.gz_lfr garb (frest_decomp f n r).
Proof.
  intros garb f n [[rc bs] g1]. apply GzReadLfrS.lfr_of_lf. unfold frest_decomp.
  destruct (rc =? -1); [apply GzReadLfrS.lf_ret|].
  exact (GzReadLfrS.lf_of_lfr garb _ (fagain_lfr garb f n g1)).
Qed.

 
Lemma floop_run : forall (f n : nat) (g1 : gzst) (K : list N),
  GzReadRun.gz_rhinvE g1 -> GzReadRun.gz_rdW g1 -> Permutation (gz_blks g1) K ->
  GzRunFacts.gz_runL 5 (4 * Z.of_nat n) ZHooksD.G0 (floop f n g1) K (GzReadRun.rrelW g1).
Proof.
  intros f n g1 K RE RW P.
  assert (NB : forall r, GzReadRunPf.n_fetch g1 r <= 5).
  { intros [r0 g']. rewrite GzReadRunPf.n_fetch_val.
    pose proof (GzReadRunPf.phi_range g1). pose proof (GzReadRunPf.phi_range g'). destruct (r0 =? -1); lia. }
  apply (GzRunFacts.gz_runL_of_runLd (GzReadRunPf.n_fetch g1) 5 (4 * Z.of_nat n) ZHooksD.G0); [exact NB|].
  unfold floop.
  apply GzReadRunPf.fetch_loop_run;
    [exact GzReadUiPf.gz_init2_ui | exact GzReadUiPf.gz_resetH_ui | exact GzReadUiPf.gz_inflate_hm_ui
    | intros x y; unfold ZHooksD.G0; lia | exact RE | exact RW | exact P].
Qed.

Lemma fagain_run : forall (f n : nat) (g1 : gzst) (K : list N),
  GzReadRun.gz_rhinvE g1 -> GzReadRun.gz_rdW g1 -> Permutation (gz_blks g1) K ->
  GzRunFacts.gz_runL 5 (4 * Z.of_nat n) ZHooksD.G0 (fagain f n g1) K (GzReadRun.rrelW g1).
Proof.
  intros f n g1 K RE RW P. unfold fagain.
  destruct ((gz_have g1 =? 0) && ((gz_eof g1 =? 0) || (0 <? gz_avail_in g1))); [exact (floop_run f n g1 K RE RW P)|].
  apply GzRunFacts.gz_runL_ret; [lia| lia|]. exact (conj (conj RE (conj P eq_refl)) RW).
Qed.

 
Lemma frest_look_run : forall (f n : nat) (g : gzst) (r : Z * gzst) (kept : list N),
  GzReadRun.rrelW g r kept ->
  GzRunFacts.gz_runL 5 (4 * Z.of_nat n) ZHooksD.G0 (frest_look f n r) (gz_blks (snd r)) (GzReadRun.rrelW (snd r)).
Proof.
  intros f n g [rc g1] kept ((RE & _ & _) & RW). cbn [snd] in *. unfold frest_look.
  destruct (rc =? -1);
    [apply GzRunFacts.gz_runL_ret; [lia| lia| exact (conj (conj RE (conj (Permutation_refl _) eq_refl)) RW)]|].
  destruct (gz_how g1 =? LOOK);
    [apply GzRunFacts.gz_runL_ret; [lia| lia| exact (conj (conj RE (conj (Permutation_refl _) eq_refl)) RW)]|].
  exact (fagain_run f n g1 _ RE RW (Permutation_refl _)).
Qed.

 
Lemma fj_sys : forall (g : gzst) (gh gh' : ZHooksS.zgS), ZHooksS.gs_sys gh = ZHooksS.gs_sys gh' ->
  GzReadFuelSPf.fj g gh -> GzReadFuelSPf.fj g gh'.
Proof.
  intros g gh gh' E. unfold GzReadFuelSPf.fj, GzReadFuelSPf.qm. rewrite E. exact (fun H => H).
Qed.
Lemma fm_sys : forall (g : gzst) (gh gh' : ZHooksS.zgS), ZHooksS.gs_sys gh = ZHooksS.gs_sys gh' ->
  GzReadFuelSPf.fm g gh = GzReadFuelSPf.fm g gh'.
Proof.
  intros g gh gh' E. unfold GzReadFuelSPf.fm, GzReadFuelSPf.qm. rewrite E. reflexivity.
Qed.

 
Lemma frest_decomp_run : forall (f n : nat) (g : gzst) (r : Z * list Z * gzst) (kept : list N),
  GzReadRun.rrelW g r kept ->
  GzRunFacts.gz_runL 5 (4 * Z.of_nat n) ZHooksD.G0 (frest_decomp f n r) (gz_blks (snd r)) (GzReadRun.rrelW (snd r)).
Proof.
  intros f n g [[rc bs] g1] kept ((RE & _ & _) & RW). cbn [snd] in *. unfold frest_decomp.
  destruct (rc =? -1);
    [apply GzRunFacts.gz_runL_ret; [lia| lia| exact (conj (conj RE (conj (Permutation_refl _) eq_refl)) RW)]|].
  exact (fagain_run f n g1 _ RE RW (Permutation_refl _)).
Qed.

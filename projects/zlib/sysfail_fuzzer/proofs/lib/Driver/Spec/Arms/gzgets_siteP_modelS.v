(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzReadM GzReadFuel GzRunFacts
  GzReadRun GzReadRunL GzReadRunPd GzGetsM GzReadLfrS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require gzgets_siteP_runWS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadSkipWS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).

 
 
 
Definition gm_gl (f : nat) (fuel : nat) (left : Z) (acc : list Z) (g : gzst) : GH -> SMG (list Z * gzst) :=
  fun hk => GzGetsM.gzgets_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
              fuel f left acc g.
Definition gm_gtail (len : Z) (r : list Z * gzst) : GH -> SMG (option (list Z) * gzst) :=
  fun _ => let '(bytes, g) := r in
    if (length bytes =? 0)%nat && (1 <? len) then ZIface.sret (None, g) else ZIface.sret (Some (bytes ++ [0]), g).
Definition gm_kround (f : nat) (len : Z) (fu : nat) (left : Z) (acc : list Z) (g : gzst) (a : Z * gzst)
    : GH -> SMG (option (list Z) * gzst) :=
  fun hk => ZIface.sbind
    (let '(r, g1) := a in
     if (gz_have g =? 0) && (r =? -1) && (gz_have g1 =? 0) then ZIface.sret (acc, g1)
     else if gz_have g1 =? 0 then ZIface.sret (acc, gz_set_past 1 g1)
     else
       let n0 := Z.min (gz_have g1) left in
       let chunk := firstn (Z.to_nat n0) (GzGetsM.gz_x_avail g1) in
       let '(n, found) := match GzGetsM.eol_index chunk 0 with Some i => (i + 1, true) | None => (n0, false) end in
       let g2 := GzGetsM.gz_x_consume n g1 in
       let acc2 := acc ++ firstn (Z.to_nat n) chunk in
       if (left - n =? 0) || found then ZIface.sret (acc2, g2) else gm_gl f fu (left - n) acc2 g2 hk)
    (fun r => gm_gtail len r hk).
Definition gm_PDR (g : gzst) (r : Z * gzst) (kept : list N) : Prop :=
  GzReadRun.rrelW g r kept
  /\ (GzReadRun.gz_exitR r = false -> GzReadRunL.gz_psiL (snd r) <= GzReadRunL.gz_psiL g)
  /\ (GzReadRun.gz_atE g = true -> gz_how g <> COPY -> gz_have (snd r) = 0)
  /\ (fst r = 0 -> GzReadM.gz_serious (snd r) = true ->
        GzReadM.gz_serious g = true \/ (gz_err (snd r) = Z_MEM_ERROR /\ GzReadRun.gz_atE (snd r) = true)).

 
 
 
Lemma gm_runL_ext : forall {A} n j garb (m1 m2 : GH -> SMG A) own R,
  (forall gh, m1 (ZHooksS.hooksS garb) gh = m2 (ZHooksS.hooksS garb) gh) ->
  GzRunFacts.gz_runL n j garb m2 own R -> GzRunFacts.gz_runL n j garb m1 own R.
Proof. intros A n j garb m1 m2 own R E H gh SW. rewrite E. exact (H gh SW). Qed.

Lemma gm_bind_tail : forall n j (m : GH -> SMG (list Z * gzst)) len own, 0 <= n -> 0 <= j ->
  GzRunFacts.gz_runL n j ZHooksD.G0 m own (fun _ _ => True) ->
  GzRunFacts.gz_runL n j ZHooksD.G0 (fun hk => ZIface.sbind (m hk) (fun r => gm_gtail len r hk)) own (fun _ _ => True).
Proof.
  intros n j m len own N0 J0 H. replace n with (n + 0) by lia. replace j with (j + 0) by lia.
  apply (GzRunFacts.gz_runL_bind n j 0 0 ZHooksD.G0 m (fun r hk => gm_gtail len r hk) own
           (fun _ _ => True) (fun _ _ => True)); [lia | exact H |].
  intros [bytes g2] kept _. unfold gm_gtail. cbv beta iota.
  destruct ((length bytes =? 0)%nat && (1 <? len)); apply GzRunFacts.gz_runL_ret; first [lia | exact I].
Qed.

                                                                                   
Lemma gm_krun : forall f len fu left acc g a kept, gm_PDR g a kept ->
  GzRunFacts.gz_runL 8 8 ZHooksD.G0 (gm_kround f len fu left acc g a) (gz_blks (snd a)) (fun _ _ => True).
Proof.
  intros f len fu left acc g [r g1] kept PD. cbn [snd] in *.
  destruct PD as (((RHE & _ & _) & RDW) & _). cbn [snd] in RHE, RDW.
  assert (HI : GzReadSkipWS.INVW g1) by exact (conj RHE RDW).
  pose proof (GzReadSkipWS.psiL_range g1) as PR.
  pose proof (GzReadSkipWS.INVW_have_nonneg g1 HI) as HV.
  unfold gm_kround. apply gm_bind_tail; [lia | lia |]. cbv beta iota.
  destruct (gz_have g1 =? 0) eqn:EH.
  - rewrite andb_true_r. destruct ((gz_have g =? 0) && (r =? -1)); cbv beta iota;
      apply GzRunFacts.gz_runL_ret; first [lia | exact I].
  - rewrite andb_false_r. cbv beta iota. apply Z.eqb_neq in EH.
    destruct (Z.ltb_spec 0 left) as [LP|LN].
    + apply (gm_runL_ext _ _ _ _ (fun hk => GzGetsM.gzgets_loop strerr gzerr (@GzReadFuel.rd_look strerr)
                                              (@GzReadFuel.rd_decomp strerr f) hk (S fu) f left acc g1)).
      { intros gh. cbn [GzGetsM.gzgets_loop].
        assert (EH' : (gz_have g1 =? 0) = false) by (apply Z.eqb_neq; exact EH).
        rewrite EH'. unfold ZIface.sbind, ZIface.sret. cbn [Prog.mbind fst snd andb]. rewrite ?EH'. reflexivity. }
      pose proof (gzgets_siteP_runWS.gzs43_loop_runW GzReadRunPd.gz_fetch_runPdL (S fu) f left acc g1 LP HI) as HR.
      eapply GzRunFacts.gz_runL_weaken; [| | | exact HR]; [lia | lia | intros; exact I].
    + assert (E0 : Z.min (gz_have g1) left = left) by lia.
      cbv zeta. rewrite E0. replace (Z.to_nat left) with 0%nat by lia.
      change (firstn 0 (GzGetsM.gz_x_avail g1)) with (@nil Z). change (GzGetsM.eol_index [] 0) with (@None Z).
      cbv beta iota. rewrite Z.sub_diag. cbn [Z.eqb orb].
      apply GzRunFacts.gz_runL_ret; first [lia | exact I].
Qed.

 
 
 
Lemma gm_loop_lf : forall garb fuel f ffuel left acc g,
  GzReadLfrS.lf (GzGetsM.gzgets_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                   (ZHooksS.hooksS garb) fuel ffuel left acc g).
Proof.
  intros garb fuel f ffuel. induction fuel as [|fu IH]; intros left acc g; cbn [GzGetsM.gzgets_loop];
    GzReadLfrS.lf_go ltac:(first [apply IH
                                 | apply (GzReadLfrS.lf_of_lfr garb _ (GzReadLfrS.gz_fetch_m_lfr_rd strerr f garb _ _))]).
Qed.

                                             
Lemma gm_klfr : forall f len fu left acc g a, GzRunFacts.gz_lfr ZHooksD.G0 (gm_kround f len fu left acc g a).
Proof.
  intros f len fu left acc g a. apply GzReadLfrS.lfr_of_lf. unfold gm_kround, gm_gtail.
  GzReadLfrS.lf_go ltac:(first [unfold gm_gl; apply gm_loop_lf]).
Qed.

 
 
 
Lemma gm_sbind_ret_inv : forall {St A B} (m : ZIface.SM St A) (k : A -> ZIface.SM St B) s b s',
  ZIface.sbind m k s = Prog.MRet (b, s') -> exists a s1, m s = Prog.MRet (a, s1) /\ k a s1 = Prog.MRet (b, s').
Proof.
  intros St A B m k s b s' E. unfold ZIface.sbind in E.
  destruct (m s) as [[a s1]|bs k'|c|k'] eqn:E1; cbn [Prog.mbind fst snd] in E; try discriminate.
  exists a, s1. split; [reflexivity | exact E].
Qed.

Lemma gm_fetch_loop_res : forall f (hk : GH) fuel g gh a gh',
  GzReadM.gz_fetch_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk fuel g gh
  = Prog.MRet (a, gh') -> fst a = 0 \/ fst a = -1.
Proof.
  intros f hk fuel. induction fuel as [|fu IH]; intros g gh a gh' E; cbn [GzReadM.gz_fetch_loop] in E;
    repeat (cbv beta iota zeta in E;
      match goal with
      | E : Prog.MRet _ = Prog.MRet (?a, _) |- _ =>
          injection E as Ea _; subst a; cbn [fst]; first [left; reflexivity | right; reflexivity]
      | E : ZIface.sret _ _ = _ |- _ => unfold ZIface.sret in E
      | E : ZIface.sbind _ _ _ = Prog.MRet _ |- _ => apply gm_sbind_ret_inv in E; destruct E as (? & ? & _ & E)
      | E : GzReadM.gz_fetch_loop _ _ _ _ _ _ _ _ = _ |- _ => exact (IH _ _ _ _ E)
      | E : context [match ?x with _ => _ end] |- _ => destruct x
      end).
Qed.

Lemma gm_fetch_res : forall f (hk : GH) fuel g gh a gh',
  GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk fuel g gh
  = Prog.MRet (a, gh') -> fst a = 0 \/ fst a = -1.
Proof.
  intros f hk fuel g gh a gh' E. unfold GzReadM.gz_fetch_m in E.
  destruct (GzReadM.gz_serious g && (gz_again g =? 0)).
  - unfold ZIface.sret in E. injection E as Ea _. subst a. right. reflexivity.
  - exact (gm_fetch_loop_res f hk fuel g gh a gh' E).
Qed.

 
Lemma gm_fetch_runPdR : forall g f, GzReadRun.gz_rinvE g -> GzReadRun.gz_rdW g ->
  GzRunFacts.gz_runLd (GzReadRunL.gz_fetch_nL g) 5 ZHooksD.G0
    (fun hk => GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f g)
    (gz_blks g) (fun r kept => gm_PDR g r kept /\ (fst r = 0 \/ fst r = -1)).
Proof.
  intros g f RI W gh SW.
  destruct (GzReadRunPd.gz_fetch_runPdL g f RI W gh SW) as (a & gh' & es & E & L & S & C & EV & T & N & Q & P & SW' & R0).
  exists a, gh', es.
  split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact EV|]. split; [exact T|].
  split; [exact N|]. split; [exact Q|]. split; [exact P|]. split; [exact SW'|].
  split; [exact R0 | exact (gm_fetch_res f _ f g gh a gh' E)].
Qed.



Lemma gm_fres_counter : forall g, GzReadSkipWS.INVW g -> gz_have g = 0 ->
  gm_PDR g (5, g) (gz_blks g) /\ ~ (fst (5, g) = 0 \/ fst (5, g) = -1).
Proof.
  intros g [RHE RDW] H0. split.
  - split; [split; [split; [exact RHE | split; [apply Permutation.Permutation_refl | reflexivity]] | exact RDW]|].
    split; [intros _; cbn [snd]; lia|]. split; [intros _ _; exact H0|]. intros E. cbn [fst] in E. discriminate E.
  - cbn [fst]. lia.
Qed.

 
Lemma gm_fres : forall g r kept, gm_PDR g r kept /\ (fst r = 0 \/ fst r = -1) -> fst r = 0 \/ fst r = -1.
Proof. intros g r kept [_ H]. exact H. Qed.

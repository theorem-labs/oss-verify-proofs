(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState ZHooksS GzErrorS GzRunFacts StrError GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
Import ListNotations.
Open Scope Z_scope.

 
Definition zsrel (g : gzst) (own : list N) (r : Z * gzst) (kept : list N) : Prop :=
  GzWriteRun.gz_wokw (snd r) /\ Permutation (gz_blks (snd r)) kept /\ gz_size (snd r) = gz_size g
  /\ (fst r <> -1 -> gz_skip (snd r) = 0)
  /\ ((fst r = 0 /\ kept = own) \/ (fst r = -1 /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1)).

Lemma zero_loop_s0 : GzCompRunPf.DLOOP_FUEL -> forall fuel first g own, GzWriteRun.gz_wokw g -> 8 <= gz_size g ->
  Permutation (gz_blks g) own -> (Z.to_nat (gz_skip g) < fuel)%nat ->
  GzRunFacts.gz_runLd GzCompRunPf.ntz 1 ZHooksD.G0
    (fun hk => zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel first g) own (zsrel g own).
Proof.
  intros NFF fuel. induction fuel as [|f IH]; intros first g own WW S8 P FU; [lia |].
  cbn [zero_loop]. cbv zeta.
  assert (NZ : gz_size g <> 0) by lia.
  pose proof WW as (W & X). pose proof W as (MD & W1 & W2 & DR & SK & AG & RS & FN & Z0 & ZN).
  destruct (ZN NZ) as (SZ & (bi & bs & EI & LI & BI) & INC & D1 & D0).
  set (n := if gz_skip g <? gz_size g then gz_skip g else gz_size g).
  assert (N0 : 0 <= n <= gz_skip g /\ n <= gz_size g /\ (gz_skip g <> 0 -> 1 <= n))
    by (unfold n; destruct (gz_skip g <? gz_size g) eqn:L; [apply Z.ltb_lt in L | apply Z.ltb_ge in L]; lia).
  destruct N0 as (N0a & N0b & N0c).
  set (g1 := if first then gz_set_in (buf_set (gz_in g) (splice (buf_bytes (gz_in g)) 0 (repeat 0 (Z.to_nat n)))) g else g).
  set (gin := gz_set_next_in (GpBuf 0) (gz_set_avail_in n g1)).
  assert (GI : GzWriteRun.gz_wokw gin /\ gz_blks gin = gz_blks g /\ gz_self gin = gz_self g /\ gz_size gin = gz_size g
               /\ gz_skip gin = gz_skip g /\ gz_avail_in gin = n /\ gz_err gin = gz_err g
               /\ gz_pos gin = gz_pos g /\ gz_have gin = gz_have g).
  { assert (INn : GzCompRunPf.in_okv (GpBuf 0) n (gz_want g) (gz_size g)).
    { destruct (Z.eq_dec n 0) as [E|E].
      - left. split; [exact E|]. right. exists 0. split; [reflexivity | lia].
      - right. exists 0. split; [reflexivity|]. lia. }
    unfold gin, g1. destruct first.
    - rewrite EI. cbn [buf_set buf_bytes].
      split; [split|].
      + apply GzCompRunPf.wok_setin_av; [exact W | exact NZ | exists bs; exact EI | | | exact INn].
        * rewrite GzCompRunPf.zlen_splice; [exact LI | lia |]. unfold zlen at 1. rewrite repeat_length. lia.
        * apply GzCompRunPf.byte_list_splice; [exact BI | apply GzCompRunPf.byte_list_repeat0].
      + apply (GzCompRunPf.wokx_frame g); try reflexivity. exact X.
      + split; [unfold gz_blks; rewrite EI; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
    - split; [split|].
      + apply GzCompRunPf.wok_av; [exact W | exact NZ | exact INn].
      + apply (GzCompRunPf.wokx_frame g); try reflexivity. exact X.
      + split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [reflexivity|]. split; [reflexivity|]. split; reflexivity. }
  destruct GI as (WI & BI' & SI & ZI & KI & AI & RI & PI & HI).
  eapply (GzCompRunPf.runLd_bind_gen GzCompRunPf.ntz 1 (fun a b => GzCompRunPf.ntz b - GzCompRunPf.ntz a)
            (fun a => if fst a =? -1 then 0 else 1) (fun a => if fst a =? -1 then 1 else 0) GzCompRunPf.ntz 1);
    [intros; cbv beta; lia | lia | intros a; cbv beta; destruct (fst a =? -1); lia
    | apply GzCompRunPf.comp_m_drain; [exact NFF | exact WI | rewrite ZI; exact S8 | rewrite BI'; exact P] |].
  intros [r g2] kept ((W2' & P2 & C2 & D2) & DR'). cbn [fst snd] in W2', P2, C2, D2, DR'.
  destruct C2 as (Es & Ez & Ew & Ei & Ek & Ed & Av & Nx & Er & Ep & Eh).
  rewrite SI in Es. rewrite ZI in Ez. rewrite KI in Ek. rewrite AI in Av. rewrite RI in Er. rewrite PI in Ep. rewrite HI in Eh.
  pose proof (proj1 W2') as (_ & Wa & _).
  destruct D2 as [(R0 & ->)|(R0 & L2)]; subst r.
  - pose proof (DR' eq_refl) as A2.
    split; [cbv beta; cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
    cbv beta iota zeta. cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv iota.
    set (g3 := gz_set_skip (gz_skip g2 - (n - gz_avail_in g2)) (gz_set_pos (SysState.s64 (gz_pos g2 + (n - gz_avail_in g2))) g2)).
    assert (W3 : GzWriteRun.gz_wokw g3).
    { split; [apply GzCompRunPf.wok_skip_pos; [exact (proj1 W2') | lia]
             | apply (GzCompRunPf.wokx_frame g2); try reflexivity; exact (proj2 W2')]. }
    assert (K3 : gz_skip g3 = gz_skip g - n)
      by (change (gz_skip g3) with (gz_skip g2 - (n - gz_avail_in g2)); rewrite Ek, A2; lia).
    destruct (gz_skip g3 =? 0) eqn:S3.
    + apply GzCompRunPf.runLd_ret; [unfold GzCompRunPf.ntz; cbn [fst]; lia | lia |].
      split; [exact W3|]. split; [exact P2|]. split; [exact Ez|].
      split; [intros _; apply Z.eqb_eq; exact S3|]. left; split; reflexivity.
    + apply Z.eqb_neq in S3.
      assert (SKn : gz_skip g <> 0) by (clear - S3 K3 N0a; lia).
      specialize (N0c SKn).
      eapply GzCompRunPf.runLd_weaken_rel;
        [apply Z.le_refl | | apply IH; [exact W3 | change (8 <= gz_size g2); rewrite Ez; exact S8 | exact P2 |]].
      * intros r k' (Wr & Pr & Zr & Sr & Dr).
        split; [assert (N1 : GzCompRunPf.ntz (0, g2) = 0) by reflexivity; rewrite N1; lia|].
        split; [exact Wr|]. split; [exact Pr|]. split; [rewrite Zr; exact Ez|]. split; [exact Sr | exact Dr].
      * rewrite K3. clear - FU K3 N0a N0c SK. lia.
  - split; [cbv beta; cbn [fst]; rewrite Z.eqb_refl; lia|].
    cbv beta iota zeta. cbn [fst]. rewrite Z.eqb_refl. cbv iota.
    set (g3 := gz_set_skip (gz_skip g2 - (n - gz_avail_in g2)) (gz_set_pos (SysState.s64 (gz_pos g2 + (n - gz_avail_in g2))) g2)).
    assert (W3 : GzWriteRun.gz_wokw g3).
    { split; [apply GzCompRunPf.wok_skip_pos; [exact (proj1 W2') | lia]
             | apply (GzCompRunPf.wokx_frame g2); try reflexivity; exact (proj2 W2')]. }
    apply GzCompRunPf.runLd_ret; [unfold GzCompRunPf.ntz; cbn [fst]; rewrite Z.eqb_refl; lia | lia |].
    split.
    + split; [apply GzCompRunPf.wok_av; [exact (proj1 W3) | change (gz_size g2 <> 0); rewrite Ez; exact NZ | ]
             | apply (GzCompRunPf.wokx_frame g3); try reflexivity; exact (proj2 W3)].
      left. split; [reflexivity|]. right. exists 0. split; [reflexivity|]. change (0 <= 0 <= 2 * gz_want g2). lia.
    + split; [exact P2|]. split; [exact Ez|].
      split; [intros H; exfalso; apply H; reflexivity | right; split; [reflexivity | exact L2]].
Qed.

 
Lemma zero_rest_s0 : GzCompRunPf.DLOOP_FUEL -> forall g own, GzWriteRun.gz_wokw g -> 8 <= gz_size g ->
  Permutation (gz_blks g) own ->
  GzRunFacts.gz_runLd GzCompRunPf.ntz 1 ZHooksD.G0
    (fun hk => ZIface.sbind (if gz_avail_in g =? 0 then ZIface.sret (0, g)
                             else gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ZW_NO_FLUSH)
                 (fun rg => let '(r1, g1) := rg in
                            if r1 =? -1 then ZIface.sret (-1, g1)
                            else zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat (gz_skip g1))) true g1))
    own (zsrel g own).
Proof.
  intros NFF g own WW S8 P.
  eapply (GzCompRunPf.runLd_bind_gen GzCompRunPf.ntz 1 (fun a b => GzCompRunPf.ntz b - GzCompRunPf.ntz a)
            (fun a => if fst a =? -1 then 0 else 1) (fun a => if fst a =? -1 then 1 else 0) GzCompRunPf.ntz 1)
    with (R1 := GzCompRunPf.cm_rel g own);
    [intros; cbv beta; lia | lia | intros a; cbv beta; destruct (fst a =? -1); lia | |].
  - destruct (gz_avail_in g =? 0).
    + apply GzCompRunPf.runLd_ret; [apply GzCompRunPf.ntz_nn | lia |].
      split; [exact WW|]. split; [exact P|]. split; [exact (proj2 (proj2 (GzCompRunPf.dl_refl g WW)))|].
      left; split; reflexivity.
    + apply GzCompRunPf.comp_m_nz; [exact WW | unfold ZW_NO_FLUSH; lia | lia | exact P].
  - intros [r1 g1] kept (W1 & P1 & C1 & D1). cbn [fst snd] in W1, P1, C1, D1.
    destruct D1 as [(R0 & ->)|(R0 & L1)]; subst r1.
    + split; [cbv beta; cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
      cbv beta iota. cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv iota.
      eapply GzCompRunPf.runLd_weaken_rel;
        [apply Z.le_refl | | apply zero_loop_s0; [exact NFF | exact W1 | rewrite (proj1 (proj2 C1)); exact S8 | exact P1 | lia]].
      intros r k' (Wr & Pr & Zr & Sr & Dr).
      split; [assert (N0 : GzCompRunPf.ntz (0, g1) = 0) by reflexivity; rewrite N0; lia|].
      split; [exact Wr|]. split; [exact Pr|]. split; [rewrite Zr; exact (proj1 (proj2 C1))|]. split; [exact Sr | exact Dr].
    + split; [cbv beta; cbn [fst]; rewrite Z.eqb_refl; lia|].
      cbv beta iota. cbn [fst]. rewrite Z.eqb_refl. cbv iota.
      apply GzCompRunPf.runLd_ret; [unfold GzCompRunPf.ntz; cbn [fst]; rewrite Z.eqb_refl; lia | lia |].
      split; [exact W1|]. split; [exact P1|]. split; [exact (proj1 (proj2 C1))|].
      split; [intros H; exfalso; apply H; reflexivity | right; split; [reflexivity | exact L1]].
Qed.



Theorem gz_zero_skip0 : GzCompRunPf.DLOOP_FUEL -> forall g, GzWriteRun.gz_wokw g -> 0 < gz_skip g ->
  GzRunFacts.gz_runLd (fun _ => 8) 8 ZHooksD.G0
    (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) (gz_blks g)
    (fun r _ => (fst r = 0 \/ fst r = -1) /\ (fst r <> -1 -> gz_skip (snd r) = 0)).
Proof.
  intros NFF g WW SKP. unfold gz_zero_m.
  destruct (Z.eq_dec (gz_size g) 0) as [SZ|NZ].
  - assert (E : (gz_size g =? 0) = true) by (apply Z.eqb_eq; exact SZ). rewrite E. cbv beta iota.
    eapply (GzCompRunPf.runLd_bind_add (fun _ => 7) 7 (fun _ _ => 1) 1);
      [lia | intros; cbv beta; lia
      | apply GzRunFacts.gz_runLd_of_runL; apply GzCompRunPf.init_runL6; [exact WW | exact SZ] |].
    intros [r0 g1] kept (WR & RS & SK1 & PS1 & HV1). unfold GzWriteRun.wrel in WR. cbn [fst snd] in WR, RS, SK1, PS1, HV1.
    destruct WR as (W1 & P1 & S1 & ES1).
    destruct RS as [(R0 & SZ1)|(R0 & NZ1)]; subst r0.
    + cbv beta iota. replace (-1 =? -1) with true by reflexivity. cbv iota.
      apply GzCompRunPf.runLd_ret; [cbv beta; lia | lia |].
      split; [right; reflexivity | intros H; exfalso; apply H; reflexivity].
    + cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
      assert (S81 : 8 <= gz_size g1).
      { pose proof (proj1 W1) as (_ & Wa & _ & _ & _ & _ & _ & _ & _ & ZN1). destruct (ZN1 NZ1) as (E1 & _). lia. }
      eapply GzCompRunPf.runLd_weaken_rel with (j := 1);
        [lia | | apply zero_rest_s0; [exact NFF | exact W1 | exact S81 | exact P1]].
      intros r k' (_ & _ & _ & Sr & Dr). split; [pose proof (GzCompRunPf.ntz_le1 r); lia |].
      split; [destruct Dr as [(D0 & _) | (D0 & _)]; [left | right]; exact D0 | exact Sr].
  - assert (E : (gz_size g =? 0) = false) by (apply Z.eqb_neq; exact NZ). rewrite E. cbv beta iota.
    eapply (GzCompRunPf.runLd_bind_add (fun _ => 0) 0 (fun _ _ => 8) 8);
      [lia | intros; cbv beta; lia
      | apply GzCompRunPf.runLd_ret with (R := fun a kept => a = (0, g) /\ kept = gz_blks g); [lia | lia | split; reflexivity] |].
    intros a kept (-> & ->). cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
    assert (S8 : 8 <= gz_size g).
    { pose proof (proj1 WW) as (_ & Wa & _ & _ & _ & _ & _ & _ & _ & ZN). destruct (ZN NZ) as (E1 & _). lia. }
    eapply GzCompRunPf.runLd_weaken_rel with (j := 1);
      [lia | | apply zero_rest_s0; [exact NFF | exact WW | exact S8 | apply Permutation_refl]].
    intros r k' (_ & _ & _ & Sr & Dr). split; [pose proof (GzCompRunPf.ntz_le1 r); lia |].
    split; [destruct Dr as [(D0 & _) | (D0 & _)]; [left | right]; exact D0 | exact Sr].
Qed.

 
Corollary gz_zero_skip0_at : GzCompRunPf.DLOOP_FUEL -> forall g gh a gh', GzWriteRun.gz_wokw g -> 0 < gz_skip g ->
  SysState.sys_wf (ZHooksS.gs_sys gh) ->
  gz_zero_m (ZHooksS.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0)) StrError.strerror_m g gh
    = MRet (a, gh') ->
  (fst a = 0 \/ fst a = -1) /\ (fst a <> -1 -> gz_skip (snd a) = 0).
Proof.
  intros NFF g gh a gh' WW SKP SW E.
  destruct (gz_zero_skip0 NFF g WW SKP gh SW) as (a0 & gh0 & es & E0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & R0).
  cbv beta in E0. rewrite E in E0. injection E0 as <- <-. exact R0.
Qed.

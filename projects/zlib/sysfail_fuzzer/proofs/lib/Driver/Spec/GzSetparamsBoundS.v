(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState GzErrorS StrError GzRunS GzRunFacts GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzWriteRun GzSetparamsM.
Import ListNotations.
Open Scope Z_scope.

 
Definition gzsp_bound_stmt : Prop :=
  forall g lv st (gh gh' : ZHooksS.zgS) r g',
    gz_u32 (gz_have g) -> (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    GzBoundS.gz_lowU g -> GzBoundS.gz_sum g < 2^62 ->
    SysState.sys_wf (ZHooksS.gs_sys gh) ->
    GzSetparamsM.gzsetparams_m (ZHooksS.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0))
      StrError.strerror_m g lv st gh = Prog.MRet ((r, g'), gh') ->
    GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g' <= GzBoundS.gz_sum g /\ gz_mode g' = gz_mode g.

 
Lemma mbind_ret_invB : forall {A B} (m : Prog.M A) (f : A -> Prog.M B) b,
  Prog.mbind m f = Prog.MRet b -> exists a, m = Prog.MRet a /\ f a = Prog.MRet b.
Proof.
  intros A B m f b H. destruct m as [a| bs k| c| k]; cbn in H;
    [exists a; split; [reflexivity| exact H]| discriminate H| discriminate H| discriminate H].
Qed.

 
Definition spb (g x : gzst) : Prop :=
  GzBoundS.gz_lowU x /\ GzBoundS.gz_sum x <= GzBoundS.gz_sum g /\ gz_mode x = gz_mode g.

Lemma spb_fields : forall g x y, gz_skip y = gz_skip x -> gz_pos y = gz_pos x -> gz_have y = gz_have x ->
  gz_mode y = gz_mode x -> spb g x -> spb g y.
Proof.
  intros g x y E1 E2 E3 E4 (L & S & M). unfold spb, GzBoundS.gz_lowU, GzBoundS.gz_sum in *.
  rewrite E1, E2, E3, E4. split; [exact L|]. split; [exact S | exact M].
Qed.

Lemma params_step_fields : forall x lv st,
  gz_skip (GzSetparamsM.params_step x lv st) = gz_skip x /\ gz_pos (GzSetparamsM.params_step x lv st) = gz_pos x
  /\ gz_have (GzSetparamsM.params_step x lv st) = gz_have x /\ gz_mode (GzSetparamsM.params_step x lv st) = gz_mode x.
Proof.
  intros x lv st. unfold GzSetparamsM.params_step.
  destruct (gz_strm x); try (repeat split; reflexivity).
  match goal with |- context [let '(_, _) := ?p in _] => destruct p end.
  repeat split; reflexivity.
Qed.

Lemma err_none_wokwB : forall g e, GzWriteRun.gz_wokw g -> GzWriteRun.gz_wokw (gz_error_m g e None None).
Proof.
  intros g e (W & _ & B & C). split; [exact W|]. split; [intros _; reflexivity|]. split; [exact B | exact C].
Qed.

 
Lemma err_none_stepB : forall g e (gh gh1 : ZHooksS.zgS) g1, SysState.sys_wf (ZHooksS.gs_sys gh) ->
  GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g e None gh = Prog.MRet (g1, gh1) ->
  g1 = gz_error_m g e None None /\ SysState.sys_wf (ZHooksS.gs_sys gh1).
Proof.
  intros g e gh gh1 g1 SW H. unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h in H.
  destruct (gz_msg_freed g) as [b|].
  - cbv [ZIface.sbind] in H. apply mbind_ret_invB in H as ([u s1] & H1 & H2). cbn [fst snd] in H2.
    cbv [ZIface.sret] in H2. injection H2 as E1 E2. subst g1 gh1.
    destruct (GzRunFacts.gz_runL_free ZHooksD.G0 b [b] (fun _ _ => True) (or_introl eq_refl) I gh SW)
      as (a & gh2 & es & E & _ & _ & _ & _ & _ & _ & _ & _ & SW2 & _).
    cbv beta in E. rewrite E in H1. injection H1 as _ E2. subst s1. split; [reflexivity | exact SW2].
  - cbv [ZIface.sbind ZIface.sret] in H. cbn [Prog.mbind fst snd] in H. injection H as E1 E2. subst g1 gh1.
    split; [reflexivity | exact SW].
Qed.

Section GzSetparamsBound.
   
  Hypothesis ZERO_B : GzWriteRun.gz_zero_run_fine_b_stmt.
  Hypothesis COMP_B : GzWriteRun.gz_comp_run_L_b_stmt.

  Lemma gzsp_bound : gzsp_bound_stmt.
  Proof using ZERO_B COMP_B.
    intros g lv st gh gh' r g' HU WM LOW SUM SW H. fold (spb g g'). unfold GzSetparamsM.gzsetparams_m in H.
    assert (P0 : spb g g) by (split; [exact LOW|]; split; [lia | reflexivity]).
    match type of H with context [if ?c then _ else _] => destruct c eqn:C0 end.
    { cbv [ZIface.sret] in H. injection H as E1 E2 E3. subst g'. exact P0. }
     
    apply orb_false_iff in C0 as [C0 _]. apply orb_false_iff in C0 as [C0 _].
    apply negb_false_iff, Z.eqb_eq in C0. pose proof (WM C0) as W0.
    cbv [ZIface.sbind] in H. apply mbind_ret_invB in H as ([g1 s1] & H1 & H). cbn [fst snd] in H.
    destruct (err_none_stepB g Z_OK gh s1 g1 SW H1) as (EG1 & SW1). subst g1.
    assert (P1 : spb g (gz_error_m g Z_OK None None)) by (eapply spb_fields; [reflexivity ..| exact P0]).
    assert (W1 : GzWriteRun.gz_wokw (gz_error_m g Z_OK None None)) by (apply err_none_wokwB; exact W0).
    set (g1 := gz_error_m g Z_OK None None) in *.
    match type of H with context [if ?c then _ else _] => destruct c end.
    { cbv [ZIface.sret] in H. injection H as E1 E2 E3. subst g'. exact P1. }
    apply mbind_ret_invB in H as ([[r1 g2] s2] & H2 & H). cbn [fst snd] in H.
     
    assert (Q2 : spb g g2 /\ GzWriteRun.gz_wokw g2 /\ SysState.sys_wf (ZHooksS.gs_sys s2)).
    { destruct (gz_skip g1 =? 0) eqn:CS.
      - cbv [ZIface.sret] in H2. injection H2 as E1 E2 E3. subst. split; [exact P1|]. split; [exact W1 | exact SW1].
      - apply Z.eqb_neq in CS. destruct P1 as ((LS & LP) & S1 & M1).
        assert (BND : GzBoundS.gz_bndU g1).
        { split; [split; assumption|]. unfold GzBoundS.GZ_BND. lia. }
        assert (U32 : gz_u32 (gz_have g1)) by (change (gz_u32 (gz_have g)); exact HU).
        destruct (ZERO_B g1 W1 ltac:(lia) BND U32 s1 SW1)
          as (a & gh2 & es & E & _ & _ & _ & _ & _ & _ & _ & _ & SW2 & (WR & LK & SK)).
        cbv beta in E. rewrite E in H2. injection H2 as E1 E2. subst a s2.
        destruct WR as (WW & _ & _ & _). cbn [snd] in WW, LK, SK.
        split; [| split; [exact WW | exact SW2]].
        split; [exact (LK (conj LS LP))|]. split; [lia|].
        destruct WW as ((MW & _) & _). rewrite MW, C0. reflexivity. }
    destruct Q2 as (P2 & W2 & SW2).
    destruct (r1 =? -1).
    { cbv [ZIface.sret] in H. injection H as E1 E2 E3. subst g'. exact P2. }
    apply mbind_ret_invB in H as ([[r2 g3] s3] & H3 & H). cbn [fst snd] in H.
     
    assert (P3 : spb g g3).
    { destruct (gz_size g2 =? 0).
      { cbv [ZIface.sret] in H3. injection H3 as E1 E2 E3. subst. exact P2. }
      destruct (gz_avail_in g2 =? 0).
      { cbv [ZIface.sret] in H3. injection H3 as E1 E2 E3. subst g3.
        destruct (params_step_fields g2 lv st) as (F1 & F2 & F3 & F4). eapply spb_fields; eassumption. }
      apply mbind_ret_invB in H3 as ([[r4 g4] s4] & H4 & H3). cbn [fst snd] in H3.
      cbv [ZIface.sret] in H3. injection H3 as E1 E2 E3. subst r2 g3 s3.
      destruct (COMP_B g2 Z_BLOCK W2 ltac:(unfold Z_BLOCK; lia) s2 SW2)
        as (a & gh4 & es & E & _ & _ & _ & _ & _ & _ & _ & _ & _ & (WR & LK & SK)).
      cbv beta in E. rewrite E in H4. injection H4 as E1 E2. subst a s4.
      destruct WR as (WW & _ & _ & _). cbn [snd] in WW, LK, SK.
      destruct P2 as (L2 & S2 & M2).
      assert (P4 : spb g g4).
      { split; [exact (LK L2)|]. split; [lia|]. destruct WW as ((MW & _) & _). rewrite MW, C0. reflexivity. }
      destruct (r4 =? -1); [exact P4|].
      destruct (params_step_fields g4 lv st) as (F1 & F2 & F3 & F4). eapply spb_fields; eassumption. }
    destruct (r2 =? -1); cbv [ZIface.sret] in H; injection H as E1 E2 E3; subst g'; [exact P3|].
    eapply spb_fields; [reflexivity .. | exact P3].
  Qed.
End GzSetparamsBound.

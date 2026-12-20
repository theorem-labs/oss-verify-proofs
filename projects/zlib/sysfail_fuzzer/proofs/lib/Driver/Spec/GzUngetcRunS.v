(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState StrError GzErrorS GzErrorRun GzReadM GzReadFuel
  GzRunFacts GzReadRun GzReadRunL GzReadRunPf GzReadRunPd GzRdOpsM GzReadLfrS GzReadFuelSPf GzReadCP0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW GzReadReadW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadLoopDS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation INVW := GzReadSkipW.INVW.

 
 
Definition ug_head (g : gzst) (hk : GH) : SMG gzst :=
  if (gz_how g =? LOOK) && (gz_have g =? 0)
  then ZIface.sbind (GzReadFuel.rd_look strerr hk g) (fun r => ZIface.sret (snd r))
  else ZIface.sret g.

 
Definition ug_tail (c : Z) (r : Z * gzst) (hk : GH) : SMG (Z * gzst) :=
  if fst r =? -1 then ZIface.sret (-1, snd r)
  else if c <? 0 then ZIface.sret (-1, snd r)
  else if gz_have (snd r) =? 0 then ZIface.sret (c, GzRdOpsM.gz_push_empty c (snd r))
  else if gz_have (snd r) =? 2 * gz_size (snd r) then
    if GzReadM.gz_serious (snd r) then ZIface.sret (-1, snd r)
    else ZIface.sbind (GzErrorS.gz_error_h hk (snd r) ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room))
           (fun g4 => ZIface.sret (-1, g4))
  else ZIface.sret (c, GzRdOpsM.gz_push c (if gz_next (snd r) =? 0 then GzRdOpsM.gz_slide (snd r) else snd r)).

 
Definition ug_skp (sf f : nat) (g2 : gzst) (hk : GH) : SMG (Z * gzst) :=
  if negb (gz_skip g2 =? 0)
  then GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk sf f g2
  else ZIface.sret (0, g2).

 
Definition ug_ac (g1 : gzst) (hk : GH) : SMG gzst :=
  if negb (gz_again g1 =? 0) then GzErrorS.gz_error_h hk g1 Z_OK None else ZIface.sret g1.

 
Definition ug_after_ac (sf f : nat) (c : Z) (g2 : gzst) (hk : GH) : SMG (Z * gzst) :=
  ZIface.sbind (ug_skp sf f g2 hk) (fun r => ug_tail c r hk).

 
Definition ug_rest (sf f : nat) (c : Z) (g1 : gzst) (hk : GH) : SMG (Z * gzst) :=
  if GzReadM.gz_serious g1 && (gz_again g1 =? 0) && (gz_size g1 =? 0) then ZIface.sret (-1, g1)
  else ZIface.sbind (ug_ac g1 hk) (fun g2 => ug_after_ac sf f c g2 hk).

 
Lemma ug_model_eq : forall (sf f : nat) (c : Z) (g : gzst) (hk : GH),
  gz_mode g = GZ_READ ->
  GzRdOpsM.gzungetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk sf f c g
  = ZIface.sbind (ug_head g hk) (fun g1 => ug_rest sf f c g1 hk).
Proof.
  intros sf f c g hk HM. unfold GzRdOpsM.gzungetc_m. rewrite HM, Z.eqb_refl. cbn [negb]. reflexivity.
Qed.

 
#[local] Lemma rinvE_of : forall g, INVW g -> gz_have g = 0 -> GzReadRun.gz_rinvE g.
Proof. intros g [[RH M] _] H0. exact (conj (conj RH H0) M). Qed.

Lemma ug_head_runL : forall g, INVW g ->
  GzRunFacts.gz_runL 4 4 ZHooksD.G0 (ug_head g) (gz_blks g)
    (fun g1 kept => Permutation (gz_blks g1) kept /\ INVW g1).
Proof.
  intros g HI. unfold ug_head.
  destruct ((gz_how g =? LOOK) && (gz_have g =? 0)) eqn:EL.
  - apply andb_true_iff in EL as [_ H0]. apply Z.eqb_eq in H0.
    pose proof HI as [_ W].
    eapply GzReadRunPf.gz_runL_bindN with (n1 := 4) (j1 := 4) (n2 := 0) (j2 := 0) (R1 := GzReadRun.rrelW g);
      [lia | lia | lia | exact (GzReadRunPd.gz_look_runW g (rinvE_of g HI H0) W) |].
    intros r kept [[[RH1 MO1] [P1 _]] W1]. apply GzRunFacts.gz_runL_ret; [lia | lia |].
    split; [exact P1 | exact (conj (conj RH1 MO1) W1)].
  - apply GzRunFacts.gz_runL_ret; [lia | lia | split; [apply Permutation_refl | exact HI]].
Qed.

Lemma ug_tail_runL : forall c r, INVW (snd r) ->
  GzRunFacts.gz_runL 1 1 ZHooksD.G0 (ug_tail c r) (gz_blks (snd r)) (fun _ _ => True).
Proof.
  intros c [rc g3] HI. cbn [snd] in HI. unfold ug_tail. cbn [fst snd].
  destruct (rc =? -1); [apply GzRunFacts.gz_runL_ret; [lia | lia | exact I]|].
  destruct (c <? 0); [apply GzRunFacts.gz_runL_ret; [lia | lia | exact I]|].
  destruct (gz_have g3 =? 0); [apply GzRunFacts.gz_runL_ret; [lia | lia | exact I]|].
  destruct (gz_have g3 =? 2 * gz_size g3); [| apply GzRunFacts.gz_runL_ret; [lia | lia | exact I]].
  destruct (GzReadM.gz_serious g3); [apply GzRunFacts.gz_runL_ret; [lia | lia | exact I]|].
  eapply GzReadRunPf.gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0); [lia | lia | lia | |].
  - apply GzErrorRun.gz_error_runL; [exact (GzReadSkipW.INVW_msgok g3 HI) | apply Permutation_refl |].
    intros s Es b. injection Es as <-.
    apply GzReadRunPf.req_ok_msg; [exact (GzReadSkipW.INVW_path g3 HI) | apply Nat.leb_le; reflexivity].
  - intros g4 kept4 _. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
Qed.

Lemma ug_skp_runL : forall sf f g2, INVW g2 ->
  GzRunFacts.gz_runL 6 6 ZHooksD.G0 (ug_skp sf f g2) (gz_blks g2)
    (fun r kept => INVW (snd r) /\ Permutation (gz_blks (snd r)) kept).
Proof.
  intros sf f g2 HI. unfold ug_skp. pose proof (GzReadSkipW.psiL_range g2) as PR.
  destruct (negb (gz_skip g2 =? 0)).
  - unfold GzReadM.gz_skip_m.
    eapply GzRunFacts.gz_runL_weaken; [| | | exact (GzReadLoopDS.gz_skip_loop_runL (@GzReadFuel.rd_look strerr)
        (@GzReadFuel.rd_decomp strerr f) f GzReadRunL.gz_psiL INVW
        (GzReadSkipW.fetch_inst GzReadRunPd.gz_fetch_runPdL f) GzReadSkipW.INVW_msgok GzReadSkipW.INVW_path
        GzReadSkipW.INVW_skip_have GzReadSkipW.psiL_skip_have GzReadSkipW.psiL_nonneg GzReadSkipW.psiL_eofmsg
        GzReadSkipW.INVW_have_nonneg GzReadSkipW.INVW_eof GzReadSkipW.INVW_eof_err sf g2 HI)]; [lia | lia |].
    intros a k (HI1 & P1 & _). exact (conj HI1 P1).
  - apply GzRunFacts.gz_runL_ret; [lia | lia | exact (conj HI (Permutation_refl _))].
Qed.

Lemma ug_ac_runL : forall g1, INVW g1 ->
  GzRunFacts.gz_runL 1 1 ZHooksD.G0 (ug_ac g1) (gz_blks g1) (fun g2 kept => Permutation (gz_blks g2) kept /\ INVW g2).
Proof.
  intros g1 HI. unfold ug_ac. destruct (negb (gz_again g1 =? 0)).
  - eapply GzRunFacts.gz_runL_weaken; [| | | apply GzErrorRun.gz_error_runL;
      [exact (GzReadSkipW.INVW_msgok g1 HI) | apply Permutation_refl | intros s Es; discriminate Es]]; [lia | lia |].
    intros g2 kept (P & alloc & ->). split; [exact P|].
    apply GzReadReadW.rdl_INVW_error; [exact HI | cbn; left; reflexivity].
  - apply GzRunFacts.gz_runL_ret; [lia | lia | split; [apply Permutation_refl | exact HI]].
Qed.

Lemma ug_after_ac_runL : forall sf f c g2, INVW g2 ->
  GzRunFacts.gz_runL 7 7 ZHooksD.G0 (ug_after_ac sf f c g2) (gz_blks g2) (fun _ _ => True).
Proof.
  intros sf f c g2 HI. unfold ug_after_ac.
  eapply GzReadRunPf.gz_runL_bindN with (n1 := 6) (j1 := 6) (n2 := 1) (j2 := 1); [lia | lia | lia |
    exact (ug_skp_runL sf f g2 HI) |].
  intros r kept [HI3 P3]. eapply GzRunFacts.gz_runL_perm; [exact P3 | | exact (ug_tail_runL c r HI3)].
  intros a k k' _ H. exact H.
Qed.

Lemma ug_rest_runL : forall sf f c g1, INVW g1 ->
  GzRunFacts.gz_runL 8 8 ZHooksD.G0 (ug_rest sf f c g1) (gz_blks g1) (fun _ _ => True).
Proof.
  intros sf f c g1 HI. unfold ug_rest.
  destruct (GzReadM.gz_serious g1 && (gz_again g1 =? 0) && (gz_size g1 =? 0));
    [apply GzRunFacts.gz_runL_ret; [lia | lia | exact I]|].
  eapply GzReadRunPf.gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 7) (j2 := 7); [lia | lia | lia |
    exact (ug_ac_runL g1 HI) |].
  intros g2 kept [P2 HI2]. eapply GzRunFacts.gz_runL_perm; [exact P2 | | exact (ug_after_ac_runL sf f c g2 HI2)].
  intros a k k' _ H. exact H.
Qed.

 
Lemma ug_tail_lfr : forall c r, GzRunFacts.gz_lfr ZHooksD.G0 (ug_tail c r).
Proof.
  intros c r. unfold ug_tail.
  repeat (apply GzRunFacts.gz_lfr_if; [try apply GzRunFacts.gz_lfr_ret|]); try apply GzRunFacts.gz_lfr_ret.
  apply GzRunFacts.gz_lfr_bind; [apply GzReadLfrS.gz_error_h_lfr | intros a; apply GzRunFacts.gz_lfr_ret].
Qed.

Lemma ug_after_ac_lfr : forall sf f c g2, GzRunFacts.gz_lfr ZHooksD.G0 (ug_after_ac sf f c g2).
Proof.
  intros sf f c g2. unfold ug_after_ac.
  apply GzRunFacts.gz_lfr_bind; [| intros r; apply ug_tail_lfr].
  unfold ug_skp. apply GzRunFacts.gz_lfr_if; [| apply GzRunFacts.gz_lfr_ret].
  apply GzReadLfrS.gz_skip_m_lfr_rd.
Qed.

Lemma ug_rest_lfr : forall sf f c g1, GzRunFacts.gz_lfr ZHooksD.G0 (ug_rest sf f c g1).
Proof.
  intros sf f c g1. unfold ug_rest. apply GzRunFacts.gz_lfr_if; [apply GzRunFacts.gz_lfr_ret|].
  apply GzRunFacts.gz_lfr_bind; [| intros g2; apply ug_after_ac_lfr].
  unfold ug_ac. apply GzRunFacts.gz_lfr_if; [apply GzReadLfrS.gz_error_h_lfr | apply GzRunFacts.gz_lfr_ret].
Qed.

 
Lemma ug_head_skip : forall garb g gh g1 gh', ug_head g (ZHooksS.hooksS garb) gh = Prog.MRet (g1, gh') ->
  gz_skip g1 = gz_skip g.
Proof.
  intros garb g gh g1 gh' H. unfold ug_head in H.
  destruct ((gz_how g =? LOOK) && (gz_have g =? 0)).
  - apply GzReadCP0.sbind_mret in H as (r & gh1 & E1 & H). apply GzReadCP0.sret_mret in H as (-> & _).
    exact (GzReadFuelSPf.gz_look_skip garb g gh r gh1 E1).
  - apply GzReadCP0.sret_mret in H as (-> & _). reflexivity.
Qed.

Lemma ug_ac_skip : forall garb g1 gh g2 gh', ug_ac g1 (ZHooksS.hooksS garb) gh = Prog.MRet (g2, gh') ->
  gz_skip g2 = gz_skip g1.
Proof.
  intros garb g1 gh g2 gh' H. unfold ug_ac in H.
  destruct (negb (gz_again g1 =? 0)).
  - exact (GzReadFuelSPf.gz_error_h_skip garb g1 Z_OK None gh g2 gh' H).
  - apply GzReadCP0.sret_mret in H as (-> & _). reflexivity.
Qed.

(* ASan inflate() G4, CODELENS's model invariant (       ,           ). spec/zmodel/InfBackClinv.bk_clinv asks
   lenbits <= 7, which an inflate() CODELENS entered from the dispatch does not give (pinvc's sinv bounds the
   code-length code's root only by 2 ^ lenbits <= next <= 1444). ia_clinv is bk_clinv with 1 <= lenbits <= 10; it
   holds at a CODELENS dispatch entry (ia_clinv_of_pinvc), and codelens_body keeps it (codelens_body_iaclinv, the copy
   of InfBackTabs.codelens_body_clinv, which never reads the lenbits bound). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvKit
  InftreesCoverage InflateInvC InfBack InflateIeqKit InflateIeqArms3 InfBackArrs1 InfBackArrs4 InfBackArrs5
  InfBackClinv InfBackTabs.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Definition ia_clinv (s : inflate_state) : Prop :=
  257 <= is_nlen s <= 286 /\ 1 <= is_ndist s <= 30 /\ 0 <= is_have s <= is_nlen s + is_ndist s
  /\ ctab_ok s = true /\ ctab_rep s /\ 1 <= is_lenbits s <= 10
  /\ (forall i, 0 <= i < is_have s -> 0 <= arr_get (is_lens s) i <= 15)
  /\ arr_len (is_lens s) = 320 /\ arr_len (is_work s) = 288 /\ arr_len (is_codes s) = 1444
  /\ ARRB (is_lens s) (is_work s) (is_codes s).

(** the code-length code's root: 2 ^ lenbits <= next <= 1444 *)
Lemma ctab_lenbits : forall s, ctab_ok s = true -> is_lencode s = CDyn 0 /\ 1 <= is_lenbits s <= 10
  /\ 2 ^ is_lenbits s <= is_next s <= 1444.
Proof.
  intros s H. unfold ctab_ok in H. destruct (ctab_ok_cases _ _ _ _ H) as (E & Hn & T).
  destruct (tab_ok_root _ _ _ _ T) as ((T1 & T2) & T3 & _).
  split; [exact E|]. split; [| lia]. split; [exact T1|].
  destruct (Z.le_gt_cases (is_lenbits s) 10) as [L|L]; [exact L|].
  assert (P : 2 ^ 11 <= 2 ^ is_lenbits s) by (apply Z.pow_le_mono_r; lia). change (2 ^ 11) with 2048 in P. lia.
Qed.

(** at a CODELENS dispatch entry *)
Lemma ia_clinv_of_pinvc : forall NI NO WN TOT0 w, pinvc NI NO WN TOT0 w -> is_mode (w_s w) = CODELENS ->
  ia_clinv (w_s w).
Proof.
  intros NI NO WN TOT0 w P Hm.
  destruct P as (_ & LR & SI & _).
  assert (AR : ARRB (is_lens (w_s w)) (is_work (w_s w)) (is_codes (w_s w))).
  { clear - LR. unfold LRNGq, SRNGq in LR. cbv zeta in LR.
    repeat match goal with H : _ /\ _ |- _ => destruct H end. assumption. }
  unfold sinv in SI. cbv zeta in SI.
  destruct SI as (_ & _ & (A1 & A2 & A3) & _ & _ & HC & _ & _ & _ & _ & _ & _ & HR).
  destruct (HC Hm) as (H1 & H2 & H3 & Cok & Hl).
  pose proof (ctab_lenbits _ Cok) as (_ & Hlb & _).
  unfold ia_clinv.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact Cok|]. split; [exact (HR Hm)|].
  split; [exact Hlb|]. split; [exact Hl|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3 | exact AR].
Qed.

(** a repeat's tail, one run (InfBackTabs.rep1 for ia_clinv) *)
Ltac rep1i CL0 HB AL AR HLV HNL HND CTOK CREP HLB AW AC :=
  match goal with |- context [if ?nl + ?nd <? ?hv + ?cp then _ else _] =>
    destruct (Z.ltb_spec (nl + nd) (hv + cp)) as [OV|OK]; wred;
    [ cbn [apost1 w_s]; exact CL0 | ];
    rewrite lens_repeat_eq; wred;
    match goal with |- context [loopZ cp (lrstep ?Bv) (?l0, hv, cp)] =>
      let EL := fresh "EL" in let RI := fresh "RI" in let RA := fresh "RA" in
      pose proof (lrepeat_inv cp Bv l0 hv HB AL ltac:(lia) ltac:(lia) ltac:(lia) HLV) as RI;
      destruct (loopZ cp (lrstep Bv) (l0, hv, cp)) as [[l' h'] c'] eqn:EL;
      pose proof (RINV_eq _ _ _ _ RI EL) as RI'; clear RI; cbn [RINV] in RI';
      pose proof (lrep_arrb_eq cp Bv (l0, hv, cp) l' h' c' _ _ AR EL) as RA;
      destruct RI' as (RI1 & RI2 & RI3 & RI4 & RI5 & RI6);
      cbn [apost1 w_s]; unfold ia_clinv; cbn [is_nlen is_ndist is_have is_lens is_work is_codes];
      split; [exact HNL|]; split; [exact HND|]; split; [lia|];
      split; [exact CTOK|]; split; [exact CREP|]; split; [exact HLB|];
      split; [exact RI6|]; split; [exact RI4|]; split; [exact AW|]; split; [exact AC | exact RA]
    end
  end.

Lemma codelens_body_iaclinv : forall (w w' : iw) (c : bool),
  ia_clinv (w_s w) -> is_have (w_s w) < is_nlen (w_s w) + is_ndist (w_s w) ->
  codelens_body w = ARun c w' -> ia_clinv (w_s w').
Proof.
  intros w w' c0 CL HLT E.
  enough (G : apost1 (fun _ w' => ia_clinv (w_s w')) (codelens_body w)) by (rewrite E in G; exact G).
  destruct w as [s c r]. cbn [w_s] in CL, HLT.
  dst s. pose proof CL as CL0.
  destruct CL as (HNL & HND & HH & CTOK & CREP & HLB & HLV & AL & AW & AC & AR).
  cbn [is_nlen is_ndist is_have is_lens is_work is_codes is_lenbits] in HNL, HND, HH, HLB, HLV, AL, AW, AC, AR, HLT.
  unfold codelens_body. wred.
  dc1; wred; [| exact I | exact I].
  pose proof (code_val_bound here) as CVB.
  destruct (Z.ltb_spec (code_val here) 16) as [V16|V16]; wred.
  { cbn [apost1 w_s]. rewrite (wrap32_id (f_have + 1)) by lia. rewrite (wrap16_id (code_val here)) by lia.
    unfold ia_clinv. cbn [is_nlen is_ndist is_have is_lens is_work is_codes].
    split; [exact HNL|]. split; [exact HND|]. split; [lia|].
    split; [exact CTOK|]. split; [exact CREP|]. split; [exact HLB|].
    split.
    { intros i Hi. rewrite arr_get_set. unfold arr_inb. rewrite AL.
      destruct (Z.eqb_spec f_have i) as [<-|NE]; cbn [andb].
      - replace ((0 <=? f_have) && (f_have <? 320)) with true
          by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia). lia.
      - apply HLV. lia. }
    split; [rewrite arr_len_set; exact AL|]. split; [exact AW|]. split; [exact AC|].
    apply ARRB_lens_set; [exact AR | lia]. }
  destruct (code_val here =? 16) eqn:E16; wred.
  { nb1; wred; [| exact I | exact I].
    destruct (Z.eqb_spec f_have 0) as [Z0|NZ]; wred.
    { cbn [apost1 w_s]. exact CL0. }
    pose proof (HLV (f_have - 1) ltac:(lia)) as RB.
    match goal with |- context [BITSv ?h 2] => pose proof (BITSv_root h 2 ltac:(lia)) as B2; change (2 ^ 2) with 4 in B2 end.
    rep1i CL0 RB AL AR HLV HNL HND CTOK CREP HLB AW AC. }
  destruct (code_val here =? 17) eqn:E17; wred.
  { nb1; wred; [| exact I | exact I].
    match goal with |- context [BITSv ?h 3] => pose proof (BITSv_root h 3 ltac:(lia)) as B3; change (2 ^ 3) with 8 in B3 end.
    assert (RB : 0 <= 0 <= 15) by lia.
    rep1i CL0 RB AL AR HLV HNL HND CTOK CREP HLB AW AC. }
  nb1; wred; [| exact I | exact I].
  match goal with |- context [BITSv ?h 7] => pose proof (BITSv_root h 7 ltac:(lia)) as B7; change (2 ^ 7) with 128 in B7 end.
  assert (RB : 0 <= 0 <= 15) by lia.
  rep1i CL0 RB AL AR HLV HNL HND CTOK CREP HLB AW AC.
Qed.

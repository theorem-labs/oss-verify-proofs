(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzRunS GzRunFacts GzOpenM GzDopenM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS StrError GzWrite_m GzWriteRun GzWriteTotPf GzPutRunPf
  GzSetparamsM.
Import ListNotations.
Open Scope Z_scope.

 
Definition reqQ (Q : Z -> Prop) (e : ZHooksD.zev) : Prop := match e with ZHooksD.ZA _ r => Q r | _ => True end.
Definition gz_totQ {A : Type} (Q : Z -> Prop) (garb : Z -> Z -> Z)
    (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (R : A -> Prop) : Prop :=
  forall gh, exists a gh' es, m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh')
    /\ ZHooksS.gs_log gh' = rev es ++ ZHooksS.gs_log gh /\ Forall (reqQ Q) es /\ R a.

Lemma gz_totQ_of_totL : forall {A} (Q : Z -> Prop) garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) R,
  (forall b r, ZLiftFacts.req_okT (ZHooksD.ZA b r) -> Q r) -> GzRunFacts.gz_totL garb m R -> gz_totQ Q garb m R.
Proof.
  intros A Q garb m R HQ H gh. destruct (H gh) as (a & gh' & es & E & L & F & HR).
  exists a, gh', es. split; [exact E|]. split; [exact L|]. split; [| exact HR].
  eapply Forall_impl; [| exact F]. intros [b r| t| b]; cbn [reqQ]; [apply HQ | intros; exact I | intros; exact I].
Qed.

Lemma gz_totQ_weaken : forall {A} Q garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (R R' : A -> Prop),
  (forall a, R a -> R' a) -> gz_totQ Q garb m R -> gz_totQ Q garb m R'.
Proof.
  intros A Q garb m R R' HR H gh. destruct (H gh) as (a & gh' & es & E & L & F & R0).
  exists a, gh', es. repeat split; [exact E | exact L | exact F | exact (HR _ R0)].
Qed.

Lemma gz_totQ_ret : forall {A} Q garb (a : A) (R : A -> Prop), R a -> gz_totQ Q garb (fun _ => ZIface.sret a) R.
Proof. intros A Q garb a R HR gh. exists a, gh, []. repeat split; [constructor | exact HR]. Qed.

Lemma gz_totQ_bind : forall {A B} Q garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A)
    (k : A -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS B) (R1 : A -> Prop) (R : B -> Prop),
  gz_totQ Q garb m R1 -> (forall a, R1 a -> gz_totQ Q garb (k a) R) ->
  gz_totQ Q garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) R.
Proof.
  intros A B Q garb m k R1 R H1 H2 gh.
  destruct (H1 gh) as (a & gh1 & es1 & E1 & L1 & Q1 & HR1).
  destruct (H2 a HR1 gh1) as (b & gh2 & es2 & E2 & L2 & Q2 & HR2).
  exists b, gh2, (es1 ++ es2).
  split; [unfold ZIface.sbind; rewrite E1; cbn [Prog.mbind fst snd]; exact E2|].
  split; [rewrite L2, L1, rev_app_distr, app_assoc; reflexivity|].
  split; [apply Forall_app; split; [exact Q1 | exact Q2] | exact HR2].
Qed.

Lemma gz_totQ_malloc : forall Q garb size (R : option (Prog.blk * (Z -> Z)) -> Prop),
  Q size -> R None -> (forall t, R (Some (Z.to_N t, garb t))) ->
  gz_totQ Q garb (fun hk => ZHooksS.gh_malloc hk size) R.
Proof.
  intros Q garb size R HQ HN HS gh. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_malloc]. unfold ZHooksS.tramp_alloc.
  match goal with |- context [if ?c then _ else _] => destruct c end.
  - eexists _, _, [ZHooksD.ZD (ZHooksS.gs_tick gh)]. split; [reflexivity|]. split; [reflexivity|].
    split; [repeat constructor | exact HN].
  - eexists _, _, [ZHooksD.ZA (Z.to_N (ZHooksS.gs_tick gh)) size]. split; [reflexivity|]. split; [reflexivity|].
    split; [constructor; [exact HQ | constructor] | exact (HS _)].
Qed.

 
Lemma gz_totQ_of_totL_any : forall {A} Q garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) R,
  (forall b r, ZLiftFacts.req_okT (ZHooksD.ZA b r) -> Q r) -> GzRunFacts.gz_totL garb m R -> gz_totQ Q garb m R.
Proof. exact @gz_totQ_of_totL. Qed.

 
Lemma req_ok_range : forall b r, 1 <= r <= 8388640 -> ZLiftFacts.req_okT (ZHooksD.ZA b r).
Proof. intros b r H. unfold ZLiftFacts.req_okT, ArmSpec.LIBREQ_MAX. lia. Qed.

 
Ltac tot_step :=
  first
    [ apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True); [| intros ? _]
    | apply GzRunFacts.gz_totL_ret; exact I
    | apply GzRunFacts.gz_totL_free; exact I
    | apply GzRunFacts.gz_totL_open; intros; exact I
    | apply GzRunFacts.gz_totL_lseek; intros; exact I
    | apply GzRunFacts.gz_totL_fcntl; intros; exact I ].

 
Lemma gz_fd_flags_totL : forall garb gm fd,
  GzRunFacts.gz_totL garb (fun hk => GzOpenM.gz_fd_flags hk gm fd) (fun _ => True).
Proof.
  intros garb gm fd. unfold GzOpenM.gz_fd_flags. tot_step.
  - destruct (gm_nonblock gm); cbv beta iota; repeat tot_step.
  - destruct (gm_cloexec gm); cbv beta iota; repeat tot_step.
Qed.

 
Lemma gz_open_tail_totL : forall garb self pblk path gm fd,
  GzRunFacts.gz_totL garb (fun hk => GzOpenM.gz_open_tail hk self pblk path gm fd) (fun _ => True).
Proof.
  intros garb self pblk path gm fd. unfold GzOpenM.gz_open_tail.
  destruct (gm_mode gm =? GZ_APPEND); cbv beta iota; [repeat tot_step|].
  destruct (gm_mode gm =? GZ_READ); cbv beta iota; repeat tot_step.
Qed.

 
Lemma gz_open_m_totL : forall garb path fd mode, Z.of_nat (length path) + 1 <= 8388640 ->
  GzRunFacts.gz_totL garb (fun hk => GzOpenM.gz_open_m hk path fd mode) (fun _ => True).
Proof.
  intros garb path fd mode HP. unfold GzOpenM.gz_open_m. tot_step.
  - apply GzRunFacts.gz_totL_malloc; [intros b; apply req_ok_range; unfold GzOpenM.GZ_STATE_SIZE; lia | exact I |
                                      intros t; exact I].
  - match goal with r : option _ |- _ => destruct r as [[self ?]|] end; cbv beta iota; [| repeat tot_step].
    destruct (gz_mode_of mode) as [gm|]; cbv beta iota; [| repeat tot_step].
    tot_step.
    + apply GzRunFacts.gz_totL_malloc; [intros b; apply req_ok_range; lia | exact I | intros t; exact I].
    + match goal with r : option _ |- _ => destruct r as [[pblk ?]|] end; cbv beta iota; [| repeat tot_step].
      destruct (fd =? -1); cbv beta iota.
      * tot_step; [repeat tot_step|].
        match goal with fd' : Z |- _ => destruct (fd' =? -1) end; cbv beta iota;
          [repeat tot_step | apply gz_open_tail_totL].
      * tot_step; [apply gz_fd_flags_totL | apply gz_open_tail_totL].
Qed.

 
Theorem gzopen_m_total : forall garb path mode, (length path <= 255)%nat ->
  GzRunS.gz_totalS garb (fun hk => GzOpenM.gzopen_m hk path mode).
Proof.
  intros garb path mode HL. apply GzRunFacts.gz_totalS_of_totL with (R := fun _ => True).
  unfold GzOpenM.gzopen_m. apply gz_open_m_totL. lia.
Qed.

 
Theorem gzdopen_m_total : forall garb fd mode, Z.of_nat (length (GzDopenM.gzdopen_path fd)) + 1 <= 8388640 ->
  GzRunS.gz_totalS garb (fun hk => GzDopenM.gzdopen_m hk fd mode).
Proof.
  intros garb fd mode HP. apply GzRunFacts.gz_totalS_of_totL with (R := fun _ => True).
  unfold GzDopenM.gzdopen_m. destruct (fd <? 0); cbv beta iota; [repeat tot_step|].
  tot_step.
  - apply GzRunFacts.gz_totL_malloc; [intros b; apply req_ok_range; unfold GzDopenM.GZDOPEN_PATH_SIZE; lia | exact I |
                                      intros t; exact I].
  - match goal with r : option _ |- _ => destruct r as [[pb ?]|] end; cbv beta iota; [| repeat tot_step].
    tot_step; [apply gz_open_m_totL; exact HP|]. repeat tot_step.
Qed.

 
Lemma req0_of_ok : forall b r, ZLiftFacts.req_okT (ZHooksD.ZA b r) -> 0 <= r.
Proof. intros b r H. cbn [ZLiftFacts.req_okT] in H. lia. Qed.

Ltac totq_step :=
  first
    [ apply gz_totQ_bind with (R1 := fun _ => True); [| intros ? _]
    | apply gz_totQ_ret; exact I
    | apply (gz_totQ_of_totL _ _ _ _ req0_of_ok);
      first [ apply GzRunFacts.gz_totL_free | apply GzRunFacts.gz_totL_open | apply GzRunFacts.gz_totL_lseek
            | apply GzRunFacts.gz_totL_fcntl ]; intros; exact I
    | match goal with |- context [let (_, _) := ?x in _] => destruct x; cbv beta iota end
    | match goal with |- context [if ?c then _ else _] => destruct c; cbv beta iota end
    | match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x; cbv beta iota end ].

Lemma gz_open_m_totQ0 : forall garb path fd mode,
  gz_totQ (fun r => 0 <= r) garb (fun hk => GzOpenM.gz_open_m hk path fd mode) (fun _ => True).
Proof.
  intros garb path fd mode. unfold GzOpenM.gz_open_m. totq_step.
  - apply gz_totQ_malloc; [unfold GzOpenM.GZ_STATE_SIZE; lia | exact I | intros t; exact I].
  - match goal with r : option _ |- _ => destruct r as [[self ?]|] end; cbv beta iota; [| repeat totq_step].
    destruct (gz_mode_of mode) as [gm|]; cbv beta iota; [| repeat totq_step].
    totq_step.
    + apply gz_totQ_malloc; [lia | exact I | intros t; exact I].
    + match goal with r : option _ |- _ => destruct r as [[pblk ?]|] end; cbv beta iota; [| repeat totq_step].
      destruct (fd =? -1); cbv beta iota.
      * totq_step; [repeat totq_step|].
        match goal with fd' : Z |- _ => destruct (fd' =? -1) end; cbv beta iota;
          [repeat totq_step | apply (gz_totQ_of_totL _ _ _ _ req0_of_ok); apply gz_open_tail_totL].
      * totq_step; [apply (gz_totQ_of_totL _ _ _ _ req0_of_ok); apply gz_fd_flags_totL |
                    apply (gz_totQ_of_totL _ _ _ _ req0_of_ok); apply gz_open_tail_totL].
Qed.

 
Theorem gzopen_m_totQ0 : forall garb path mode,
  gz_totQ (fun r => 0 <= r) garb (fun hk => GzOpenM.gzopen_m hk path mode) (fun _ => True).
Proof. intros garb path mode. unfold GzOpenM.gzopen_m. apply gz_open_m_totQ0. Qed.

 
Theorem gzdopen_m_totQ0 : forall garb fd mode,
  gz_totQ (fun r => 0 <= r) garb (fun hk => GzDopenM.gzdopen_m hk fd mode) (fun _ => True).
Proof.
  intros garb fd mode. unfold GzDopenM.gzdopen_m. destruct (fd <? 0); cbv beta iota; [repeat totq_step|].
  totq_step.
  - apply gz_totQ_malloc; [unfold GzDopenM.GZDOPEN_PATH_SIZE; lia | exact I | intros t; exact I].
  - match goal with r : option _ |- _ => destruct r as [[pb ?]|] end; cbv beta iota; [| repeat totq_step].
    totq_step; [apply gz_open_m_totQ0|]. repeat totq_step.
Qed.

 
Lemma reqs0_of_totQ : forall {A} garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) R,
  gz_totQ (fun r => 0 <= r) garb m R ->
  forall gh a gh', ZHooksS.gs_log gh = [] -> m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') ->
    Forall (fun e => match e with ZHooksD.ZA _ r => 0 <= r | _ => True end) (ZHooksS.gs_log gh').
Proof.
  intros A garb m R H gh a gh' L0 E. destruct (H gh) as (a1 & gh1 & es & E1 & L1 & F & _).
  rewrite E in E1. injection E1 as <- <-. rewrite L1, L0, app_nil_r. apply Forall_rev.
  eapply Forall_impl; [| exact F]. intros [b r| t| b]; cbn [reqQ]; auto.
Qed.



Theorem gzsetparams_m_totQ0 : forall g level strategy, (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) ->
  gz_totQ (fun r => 0 <= r) ZHooksD.G0
    (fun hk => GzSetparamsM.gzsetparams_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g level strategy)
    (fun _ => True).
Proof.
  intros g level strategy HW. unfold GzSetparamsM.gzsetparams_m.
  destruct (gz_mode g =? GZ_WRITE) eqn:EM; cbn [negb orb]; [| repeat totq_step].
  destruct ((negb (gz_err g =? Z_OK) && (gz_again g =? 0)) || negb (gz_direct g =? 0)); cbv beta iota;
    [repeat totq_step|].
  assert (W : GzWriteRun.gz_wokw g) by (apply HW; apply Z.eqb_eq; exact EM).
  apply gz_totQ_bind with (R1 := fun g1 => GzWriteRun.gz_wokw g1 /\ gz_path g1 = gz_path g /\ gz_skip g1 = gz_skip g).
  { apply (gz_totQ_of_totL _ _ _ _ req0_of_ok). apply GzPutRunPf.err0_totL. exact W. }
  intros g1 (W1 & _ & _).
  destruct ((level =? gz_level g1) && (strategy =? gz_strategy g1)); cbv beta iota; [repeat totq_step|].
  apply gz_totQ_bind with (R1 := fun rz : Z * gzst => GzWriteRun.gz_wokw (snd rz)).
  { destruct (gz_skip g1 =? 0) eqn:ES; cbv beta iota.
    - apply gz_totQ_ret. exact W1.
    - apply (gz_totQ_of_totL _ _ _ _ req0_of_ok). eapply GzRunFacts.gz_totL_weaken; [| apply GzWriteTotPf.gz_zero_tot].
      + intros r (Wr & _). exact Wr.
      + exact W1.
      + pose proof W1 as ((_ & _ & _ & _ & HS & _) & _). apply Z.eqb_neq in ES. lia. }
  intros [r1 g2] W2. cbn [snd] in W2. cbv beta iota.
  destruct (r1 =? -1); cbv beta iota; [repeat totq_step|].
  totq_step; [| repeat totq_step].
  destruct (gz_size g2 =? 0); cbv beta iota; [repeat totq_step|].
  destruct (gz_avail_in g2 =? 0); cbv beta iota; [repeat totq_step|].
  totq_step; [| repeat totq_step].
  apply (gz_totQ_of_totL _ _ _ _ req0_of_ok). eapply GzRunFacts.gz_totL_weaken; [| apply GzWriteTotPf.gz_comp_tot].
  - intros r _. exact I.
  - exact W2.
  - unfold ZIface.Z_BLOCK. lia.
Qed.

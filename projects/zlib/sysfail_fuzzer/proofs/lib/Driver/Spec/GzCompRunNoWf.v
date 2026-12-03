(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateState DeflateGz GzHeader Api14 DeflateHdrpDef
  RefDeflateRel DeflateLz DeflInitLib DeflInvInit DeflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzRunS GzRunFacts GzPathS GzErrorRun StrError
  GzDinvFacts GzWriteRunPf GzWriteRun GzBoundS SysState SysStateBody GzRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzCompRunPf.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).



Lemma gz_runL_write_res_nowf : forall garb fd bs own R, Forall (fun b => 0 <= b < 256) bs ->
  (forall r, r = -1 \/ 0 <= r <= ZIface.zlength bs -> R r own) ->
  GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => ZHooksS.gh_write hk fd bs) own R.
Proof.
  intros garb fd bs own R BS HR gh. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_write]. unfold ZHooksS.sys_step.
  assert (N0 : 0 <= ZIface.zlength bs) by (unfold ZIface.zlength; lia).
  match goal with |- context [SysState.sys_write ?s0 ?e0 ?f0 ?b0 ?n0 ?u0] =>
    pose proof (GzRunFacts.sys_write_res s0 e0 f0 b0 n0 u0 N0) as RB;
    destruct (SysState.sys_write s0 e0 f0 b0 n0 u0) as [[r e'] s'] eqn:EF
  end.
  cbn [fst snd] in RB.
  eexists _, _, []. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact I|].
  split; [reflexivity|]. split; [cbn; lia|]. split; [constructor|]. split; [cbn; lia|].
  exact (HR _ RB).
Qed.
 
Lemma ret_err_nowf : forall g0 own (ext : list Z) g1 kept,
  GzWriteRun.gz_wokw g1 /\ Permutation (gz_blks g1) kept /\ cr g0 g1 /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1 ->
  GzRunNoWf.gz_runL_nowf 0 0 ZHooksD.G0 (fun _ => ZIface.sret (-1, g1, ext)) kept (err_rel g0 own ext).
Proof.
  intros g0 own ext g1 kept (W & P & C & L). apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. unfold err_rel. cbn [fst snd].
  split; [exact W|]. split; [exact P|]. split; [exact C|]. split; [reflexivity|]. split; [reflexivity | exact L].
Qed.

 
Lemma runLd_bind_gen_nowf : forall {A B} (n1 : A -> Z) j1 (n2 : A -> B -> Z) (j2 d : A -> Z) (N : B -> Z) J garb
    (m : GH -> SMG A) (k : A -> GH -> SMG B) own R1 R,
  (forall a b, n1 a + n2 a b <= N b) -> j1 <= J -> (forall a, d a + j2 a <= J) ->
  GzRunNoWf.gz_runLd_nowf n1 j1 garb m own R1 ->
  (forall a kept, R1 a kept ->
     Z.of_nat (length kept) - Z.of_nat (length own) <= d a /\ GzRunNoWf.gz_runLd_nowf (n2 a) (j2 a) garb (k a) kept R) ->
  GzRunNoWf.gz_runLd_nowf N J garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) own R.
Proof.
  intros A B n1 j1 n2 j2 d N J garb m k own R1 R HN HJ1 HJ2 H1 H2 gh.
  destruct (H1 gh) as (a & gh1 & es1 & E1 & L1 & S1 & C1 & EV1 & T1 & N1 & Q1 & P1 & HR1).
  destruct (H2 a _ HR1) as (DL & H2').
  destruct (H2' gh1) as (b & gh2 & es2 & E2 & L2 & S2 & C2 & EV2 & T2 & N2 & Q2 & P2 & HR2).
  exists b, gh2, (es1 ++ es2).
  split; [unfold ZIface.sbind; rewrite E1; cbn [Prog.mbind fst snd]; exact E2|].
  split; [rewrite L2, L1, rev_app_distr, app_assoc; reflexivity|].
  split; [rewrite S2, S1; reflexivity|]. split; [rewrite C2, C1; reflexivity|].
  split.
  { apply GzRunFacts.gz_events_ok_app. split; [exact EV1|]. rewrite <- T1.
    eapply GzRunFacts.gz_events_ok_mono2; [exact EV2 | | intros x []].
    intros x Hx. destruct (GzRunFacts.gz_kept_incl es1 own x Hx) as [Hx'|Hx']; [left; exact Hx'|].
    right. rewrite app_nil_r. apply in_rev. rewrite rev_involutive. exact Hx'. }
  split; [rewrite T2, T1, GzRunFacts.gz_tick_end_app; reflexivity|].
  split; [rewrite GzRunFacts.gz_ntick_app, Nat2Z.inj_add; specialize (HN a b); lia|].
  split; [apply Forall_app; split; [exact Q1 | exact Q2]|].
  split.
  { rewrite GzRunFacts.gz_peak_app. rewrite GzRunFacts.gz_peak_shift.
    pose proof (GzRunFacts.gz_net_le_kept es1 own) as NK. specialize (HJ2 a). lia. }
  rewrite GzRunS.gz_kept_app. exact HR2.
Qed.

 
Lemma runLd_ret_nowf : forall {A} (n : A -> Z) j garb (a : A) own R, 0 <= n a -> 0 <= j -> R a own ->
  GzRunNoWf.gz_runLd_nowf n j garb (fun _ => ZIface.sret a) own R.
Proof.
  intros A n j garb a own R N0 J0 HR gh. exists a, gh, [].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact I|]. split; [reflexivity|]. split; [cbn; lia|]. split; [constructor|].
  split; [cbn; lia|]. exact HR.
Qed.

 
Lemma runLd_weaken_rel_nowf : forall {A} (n f : A -> Z) j j' garb (m : GH -> SMG A) own R R',
  j <= j' -> (forall a kept, R a kept -> n a <= f a /\ R' a kept) ->
  GzRunNoWf.gz_runLd_nowf n j garb m own R -> GzRunNoWf.gz_runLd_nowf f j' garb m own R'.
Proof.
  intros A n f j j' garb m own R R' Hj HF H gh.
  destruct (H gh) as (a & gh' & es & E & L & S & C & EV & T & K & Q & P & R0).
  destruct (HF a _ R0) as (NF & R1).
  exists a, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|].
  split; [exact EV|]. split; [exact T|]. split; [lia|]. split; [exact Q|]. split; [lia|].
  exact R1.
Qed.

 
Lemma bind00_nowf : forall {A B} garb (m : GH -> SMG A) (k : A -> GH -> SMG B) own R1 R,
  GzRunNoWf.gz_runL_nowf 0 0 garb m own R1 -> (forall a kept, R1 a kept -> GzRunNoWf.gz_runL_nowf 0 0 garb (k a) kept R) ->
  GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) own R.
Proof. intros A B garb m k own R1 R H1 H2. exact (GzRunNoWf.gz_runL_bind_nowf 0 0 0 0 garb m k own R1 R (Z.le_refl 0) H1 H2). Qed.

 
Lemma gz_runL_set_errno_nowf : forall garb v own R, R tt own -> GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => ZHooksS.gh_set_errno hk v) own R.
Proof.
  intros garb v own R HR gh. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_set_errno].
  eexists _, _, []. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact I|].
  split; [reflexivity|]. split; [cbn; lia|]. split; [constructor|]. split; [cbn; lia|].
  exact HR.
Qed.

 
Lemma wr_out_runL_nowf : forall garb fuel g own, byte_list (buf_bytes (gz_out g)) ->
  GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => wr_out hk fuel g) own (fun r kept => kept = own /\ wo_rel g (snd r)).
Proof.
  intros garb fuel. induction fuel as [|f IH]; intros g own BL.
  - cbn [wr_out]. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; [reflexivity | left; reflexivity]].
  - cbn [wr_out]. destruct (gz_next g <? ptr_off (gz_next_out g)) eqn:LT.
    2: { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; [reflexivity | left; reflexivity]]. }
    apply Z.ltb_lt in LT.
    set (bs := zfirst (Z.min (ptr_off (gz_next_out g) - gz_next g) WMAX) (zskip (gz_next g) (buf_bytes (gz_out g)))).
    assert (BS : Forall (fun b => 0 <= b < 256) bs).
    { unfold bs, zfirst, zskip. apply Forall_firstn_c, Forall_skipn_c. exact BL. }
    assert (LB : ZIface.zlength bs <= ptr_off (gz_next_out g) - gz_next g).
    { unfold bs, zfirst, ZIface.zlength. rewrite length_firstn. unfold WMAX. lia. }
    unfold write0.
    eapply bind00_nowf with (R1 := fun rg kept => kept = own /\ (fst rg = -1 \/ 0 <= fst rg <= ZIface.zlength bs)
                                            /\ snd rg = gz_set_again 0 g).
    + eapply bind00_nowf with (R1 := fun _ kept => kept = own); [apply gz_runL_set_errno_nowf; reflexivity|].
      intros [] kept ->.
      eapply bind00_nowf with (R1 := fun r kept => kept = own /\ (r = -1 \/ 0 <= r <= ZIface.zlength bs)).
      * apply gz_runL_write_res_nowf; [exact BS | intros r Hr; split; [reflexivity | exact Hr]].
      * intros r kept (-> & Hr). apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
        split; [reflexivity|]. split; [exact Hr | reflexivity].
    + intros [r g1] kept (-> & Hr & E1). cbn [fst snd] in Hr, E1. subst g1. destruct (r <? 0) eqn:RN.
      * apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; [reflexivity|]]. right. exists (gz_next g).
        split; [destruct g; reflexivity | lia].
      * apply Z.ltb_ge in RN.
        eapply GzRunNoWf.gz_runL_weaken_nowf; [apply Z.le_refl | apply Z.le_refl | | apply IH; destruct g; exact BL].
        intros a kept (-> & WR). split; [reflexivity|]. right.
        destruct WR as [E|(nx & E & B1)].
        -- exists (gz_next g + r). rewrite E. split; [destruct g; reflexivity | lia].
        -- exists nx. rewrite E. split; [destruct g; reflexivity|]. destruct g; cbn in B1. cbn. lia.
Qed.

 
Lemma dloop_runL_nowf : forall fuel g flush ret own, GzWriteRun.gz_wokw g -> 0 <= flush <= 5 ->
  GzRunNoWf.gz_runL_nowf 0 0 ZHooksD.G0 (fun hk => dloop hk fuel g [] flush ret) own
    (fun r kept => kept = own /\ snd r = [] /\ dl_rel g (snd (fst r))).
Proof.
  intros fuel. induction fuel as [|f IH]; intros g flush ret own WW FL.
  - cbn [dloop]. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity|]. split; [reflexivity | apply dl_refl; exact WW].
  - cbn [dloop].
    eapply bind00_nowf with (R1 := fun og kept => kept = own /\ wo_rel g (snd og)).
    { destruct (_ || _).
      - apply wr_out_runL_nowf.
        pose proof (proj1 WW) as (_ & _ & _ & _ & _ & _ & _ & _ & Z0 & ZN).
        destruct (Z.eq_dec (gz_size g) 0) as [E|E].
        + destruct (Z0 E) as (_ & O0 & _). rewrite O0. apply Forall_nil.
        + destruct (ZN E) as (_ & _ & _ & D1 & D0). destruct (gz_direct g =? 0) eqn:DZ.
          * apply Z.eqb_eq in DZ. destruct (D0 DZ) as (bo & os & _ & _ & _ & EO & _ & BO & _). rewrite EO. exact BO.
          * apply Z.eqb_neq in DZ. pose proof (proj1 WW) as (_ & _ & _ & DR & _).
            destruct DR as [DR|DR]; [contradiction|]. destruct (D1 DR) as (O0 & _). rewrite O0. apply Forall_nil.
      - apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity | left; reflexivity]. }
    intros [ok g1] kept (-> & WR). cbn [snd] in WR. cbv beta iota.
    pose proof (wo_keep g g1 WW WR) as D1.
    destruct ok; cbn [negb].
    2: { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity|]. split; [reflexivity | exact D1]. }
    change (if gz_avail_out g1 =? 0 then gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size g1) g1))
            else g1) with (ao_fix g1).
    pose proof (dl_trans _ _ _ D1 (ao_keep g1 (proj1 D1))) as D2.
    destruct (defl_step (ao_fix g1) [] flush) as [[[g3 ext3] rc] made] eqn:ED.
    destruct (ds_keep (ao_fix g1) flush g3 ext3 rc made (proj1 D2) FL ED) as (D3 & ->).
    pose proof (dl_trans _ _ _ D2 D3) as D4.
    destruct (rc =? ZW_STREAM_ERROR).
    { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity|]. split; [reflexivity | exact D4]. }
    destruct (made =? 0).
    { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity|]. split; [reflexivity | exact D4]. }
    eapply GzRunNoWf.gz_runL_weaken_nowf; [apply Z.le_refl | apply Z.le_refl | | apply (IH g3 flush rc own (proj1 D4) FL)].
    intros a k (E1 & E2 & D5). split; [exact E1|]. split; [exact E2 | exact (dl_trans _ _ _ D4 D5)].
Qed.

 
Lemma gz_runL_malloc_nowf : forall garb size own R,
  (forall b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksD.ZA b size)) ->
  R None own -> (forall t, R (Some (Z.to_N t, garb t)) (own ++ [Z.to_N t])) ->
  GzRunNoWf.gz_runL_nowf 1 1 garb (fun hk => ZHooksS.gh_malloc hk size) own R.
Proof.
  intros garb size own R RQ HN HS gh. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_malloc]. unfold ZHooksS.tramp_alloc.
  match goal with |- context [if ?c then _ else _] => destruct c end.
  - eexists _, _, [ZHooksD.ZD (ZHooksS.gs_tick gh)]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [split; [reflexivity | exact I]|].
    split; [reflexivity|]. split; [cbn; lia|]. split; [repeat constructor|]. split; [cbn; lia|].
    exact HN.
  - eexists _, _, [ZHooksD.ZA (Z.to_N (ZHooksS.gs_tick gh)) size]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [split; [reflexivity | exact I]|].
    split; [reflexivity|]. split; [cbn; lia|]. split; [constructor; [exact (RQ _) | constructor]|].
    split; [cbn; lia|]. exact (HS _).
Qed.

 
Lemma gz_error_runL_nowf : forall garb g err msg own,
  (gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg) ->
  Permutation (gz_blks g) own ->
  (forall s, msg = Some s -> forall b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g s))) ->
  GzRunNoWf.gz_runL_nowf 1 1 garb (fun hk => GzErrorS.gz_error_h hk g err msg) own
    (fun g1 kept => Permutation (gz_blks g1) kept /\ exists alloc, g1 = gz_error_m g err msg alloc).
Proof.
  intros garb g err msg own HA P RQ. unfold GzErrorS.gz_error_h.
  eapply (GzRunNoWf.gz_runL_weaken_nowf (0 + 1) (0 + 1) 1 1); [lia | lia | intros a k H; exact H |].
  apply (GzRunNoWf.gz_runL_bind_nowf 0 0 1 1) with (R1 := fun _ kept => Permutation (GzErrorRun.gz_blks_nomsg g) kept); [lia | |].
  - unfold GzErrorS.gz_msg_free_h, gz_msg_freed. pose proof (GzErrorRun.gz_blks_msg g) as PM.
    destruct (gz_msg g) as [|b s] eqn:EM; cbv beta iota.
    + cbn [GzErrorRun.msgblk app] in PM. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
      eapply perm_trans; [apply Permutation_sym; exact PM | exact P].
    + destruct (gz_err g =? Z_MEM_ERROR) eqn:EE.
      * apply Z.eqb_eq in EE. pose proof (HA EE) as X. discriminate X.
      * cbn [GzErrorRun.msgblk app] in PM.
        assert (P2 : Permutation own (b :: GzErrorRun.gz_blks_nomsg g)) by (eapply perm_trans; [apply Permutation_sym; exact P | exact PM]).
        apply GzRunNoWf.gz_runL_free_nowf.
        -- eapply Permutation_in; [apply Permutation_sym; exact P2 | left; reflexivity].
        -- pose proof (GzRunFacts.gz_rem1_perm_cong b _ _ P2) as P3. cbn [GzRunS.gz_rem1] in P3. rewrite N.eqb_refl in P3.
           apply Permutation_sym. exact P3.
  - intros [] kept PK. destruct msg as [s|].
    + destruct (err =? Z_MEM_ERROR) eqn:EE.
      * eapply (GzRunNoWf.gz_runL_weaken_nowf 0 0 1 1); [lia | lia | intros a k H; exact H |].
        apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split.
        -- cbn [gz_error_m]. rewrite EE. eapply perm_trans; [apply GzErrorRun.blks_errmsg | exact PK].
        -- exists None. cbn [gz_error_m]. rewrite EE. reflexivity.
      * eapply (GzRunNoWf.gz_runL_weaken_nowf (1 + 0) (1 + 0) 1 1); [lia | lia | intros a k H; exact H |].
        apply (GzRunNoWf.gz_runL_bind_nowf 1 1 0 0) with
          (R1 := fun r kept' => match r with None => kept' = kept
                               | Some (b, _) => kept' = kept ++ [b] end); [lia | |].
        -- apply gz_runL_malloc_nowf; [exact (RQ s eq_refl) | reflexivity | intros t; reflexivity].
        -- intros r kept' E. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. cbn [option_map].
           destruct r as [[b f]|]; subst kept'.
           ++ split.
              ** cbn [gz_error_m]. rewrite EE. eapply perm_trans; [apply GzErrorRun.blks_errmsg|]. cbn [GzErrorRun.msgblk app].
                 eapply perm_trans; [apply Permutation_cons_append | apply Permutation_app_tail; exact PK].
              ** exists (Some b). reflexivity.
           ++ split.
              ** cbn [gz_error_m]. rewrite EE. eapply perm_trans; [apply GzErrorRun.blks_errmsg | exact PK].
              ** exists None. reflexivity.
    + eapply (GzRunNoWf.gz_runL_weaken_nowf 0 0 1 1); [lia | lia | intros a k H; exact H |].
      apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split.
      * cbn [gz_error_m]. eapply perm_trans; [apply GzErrorRun.blks_errmsg | exact PK].
      * exists None. reflexivity.
Qed.

 
Lemma gzerr_runL_nowf : forall g0 g err s own, dl_rel g0 g -> Permutation (gz_blks g0) own -> (length s <= 40)%nat ->
  gz_s32 err ->
  GzRunNoWf.gz_runL_nowf 1 1 ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g err (Some s)) own
    (fun g1 kept => GzWriteRun.gz_wokw g1 /\ Permutation (gz_blks g1) kept /\ cr g0 g1
                    /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1).
Proof.
  intros g0 g err s own (WW & BL & C0) P LS SE.
  assert (P' : Permutation (gz_blks g) own) by (rewrite BL; exact P).
  eapply GzRunNoWf.gz_runL_weaken_nowf; [apply Z.le_refl | apply Z.le_refl | | apply gz_error_runL_nowf].
  - intros g1 kept (P1 & alloc & E1). subst g1.
    pose proof (gz_error_m_wokw6 g err (Some s) alloc WW) as W1.
    pose proof (gz_error_m_err g err (Some s) alloc) as EE.
    destruct (GzErrorRun.gz_error_m_errmsg g err (Some s) alloc) as (e & m & EQ & _ & _).
    rewrite EQ in W1, P1, EE |- *.
    assert (Se : gz_s32 e)
      by (change (gz_err (gz_set_errmsg e m g)) with e in EE; destruct EE as [-> | ->]; [exact SE | exact s32_mem]).
    split; [exact W1|]. split; [exact P1|].
    split.
    { eapply cr_trans; [exact C0|]. pose proof (wok_avail_nn g (proj1 WW)) as A.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [reflexivity|]. split; [change (0 <= gz_avail_in g <= gz_avail_in g); lia|].
      split; [intros _; reflexivity|]. split; [intros _; exact Se|]. split; reflexivity. }
    rewrite <- (Permutation_length P1), <- (Permutation_length P'). pose proof (len_errmsg g e m). lia.
  - exact (proj1 (proj2 WW)).
  - exact P'.
  - intros s' E b. injection E as <-. apply msg_req_ok; [exact (proj2 (proj2 (proj2 WW))) | exact LS].
Qed.

 
Lemma err_ret_runL_nowf : forall g0 g err s own (ext : list Z), dl_rel g0 g -> Permutation (gz_blks g0) own ->
  (length s <= 40)%nat -> gz_s32 err ->
  GzRunNoWf.gz_runL_nowf 1 1 ZHooksD.G0
    (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g err (Some s)) (fun g1 => ZIface.sret (-1, g1, ext))) own
    (err_rel g0 own ext).
Proof.
  intros g0 g err s own ext D P LS SE.
  eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 0 0); [lia | lia | lia | apply (gzerr_runL_nowf g0 g err s own D P LS SE) |].
  intros g1 kept H. apply ret_err_nowf. exact H.
Qed.

 
Lemma gz_runL_errno_nowf : forall garb own R, (forall e, R e own) -> GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => ZHooksS.gh_errno hk) own R.
Proof.
  intros garb own R HR gh. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_errno].
  eexists _, _, []. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact I|].
  split; [reflexivity|]. split; [cbn; lia|]. split; [constructor|]. split; [cbn; lia|].
  exact (HR _).
Qed.

 
Lemma gz_runLd_of_runL_nowf : forall {A} n j garb (m : GH -> SMG A) own R,
  GzRunNoWf.gz_runL_nowf n j garb m own R -> GzRunNoWf.gz_runLd_nowf (fun _ => n) j garb m own R.
Proof. intros A n j garb m own R H gh. exact (H gh). Qed.

 
Lemma tail_runLd_nowf : forall g flush own, GzWriteRun.gz_wokw g -> 0 <= flush <= 5 -> Permutation (gz_blks g) own ->
  GzRunNoWf.gz_runLd_nowf ntk 1 ZHooksD.G0
    (fun hk => gz_comp_tail hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] flush) own (rc_rel g own).
Proof.
  intros g flush own WW FL P. unfold gz_comp_tail.
  destruct (negb (gz_reset g =? 0) && (gz_avail_in g =? 0) && (flush =? ZW_NO_FLUSH)).
  { apply runLd_ret_nowf; [apply ntk_nn | lia |].
    split; [exact WW|]. split; [exact P|]. split; [exact (proj2 (proj2 (dl_refl g WW)))|]. split; [reflexivity|].
    left. split; reflexivity. }
  cbv zeta.
  assert (D0 : dl_rel g (if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g))).
  { destruct (gz_reset g =? 0); [apply dl_refl; exact WW|].
    pose proof (rs_keep g WW) as R1. exact (dl_trans _ _ _ R1 (dl_reset 0 _ (or_introl eq_refl) (proj1 R1))). }
  revert D0. generalize (if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g)). intros g0 D0.
  eapply (runLd_bind_gen_nowf (fun _ => 0) 0 (fun _ b => ntk b) (fun _ => 1) (fun _ => 0) ntk 1);
    [intros; cbv beta; lia | lia | intros; cbv beta; lia
    | apply gz_runLd_of_runL_nowf; apply dloop_runL_nowf; [exact (proj1 D0) | exact FL] |].
  intros [[co g1] ext1] kept (-> & E1 & D1). cbn [snd fst] in E1, D1. subst ext1.
  split; [cbv beta; lia|].
  pose proof (dl_trans _ _ _ D0 D1) as D2.
  cbv beta iota.
  destruct co as [|rt|].
  - apply runLd_ret_nowf; [apply ntk_nn | lia |].
    assert (D3 : dl_rel g (if flush =? ZW_FINISH then gz_set_reset 1 g1 else g1)).
    { destruct (flush =? ZW_FINISH); [exact (dl_trans _ _ _ D2 (dl_reset 1 g1 (or_intror eq_refl) (proj1 D2))) | exact D2]. }
    destruct D3 as (W3 & B3 & C3). cbn [fst snd].
    split; [exact W3|]. split; [rewrite B3; exact P|]. split; [exact C3|]. split; [reflexivity|]. left; split; reflexivity.
  - eapply runLd_weaken_rel_nowf with (n := fun _ => 1) (j := 1); [lia | | ].
    2: { apply gz_runLd_of_runL_nowf.
         eapply (GzRunNoWf.gz_runL_bindN_nowf 0 0 1 1) with (R1 := fun _ kept => kept = own);
           [lia | lia | lia | apply gz_runL_errno_nowf; intros; reflexivity |].
         intros e kept ->. cbv zeta.
         apply (err_ret_runL_nowf g); [apply dl_if_fin, dl_if_again; exact D2 | exact P | apply strerror_len
                                 | s32_const]. }
    intros r k' H. apply err_to_rc. exact H.
  - eapply runLd_weaken_rel_nowf with (n := fun _ => 1) (j := 1); [lia | | ].
    2: { apply gz_runLd_of_runL_nowf.
         apply (err_ret_runL_nowf g); [exact D2 | exact P | exact msg_corrupt_len | s32_const]. }
    intros r k' H. apply err_to_rc. exact H.
Qed.

 
Lemma werr_runL_nowf : forall g0 g own, dl_rel g0 g -> Permutation (gz_blks g0) own ->
  GzRunNoWf.gz_runL_nowf 1 1 ZHooksD.G0 (fun hk => werr hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) own
    (fun g1 kept => GzWriteRun.gz_wokw g1 /\ Permutation (gz_blks g1) kept /\ cr g0 g1
                    /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1).
Proof.
  intros g0 g own D P. unfold werr.
  eapply (GzRunNoWf.gz_runL_bindN_nowf 0 0 1 1) with (R1 := fun _ kept => kept = own);
    [lia | lia | lia | apply gz_runL_errno_nowf; intros; reflexivity |].
  intros e kept ->. apply gzerr_runL_nowf; [apply dl_if_again; exact D | exact P | apply strerror_len | s32_const].
Qed.

 
Lemma wr_direct_runL_nowf : forall fuel g own, GzWriteRun.gz_wokw g ->
  GzRunNoWf.gz_runL_nowf 0 0 ZHooksD.G0 (fun hk => wr_direct hk fuel g []) own
    (fun r kept => kept = own /\ snd r = [] /\ dl_rel g (snd (fst r))).
Proof.
  intros fuel. induction fuel as [|f IH]; intros g own WW.
  - cbn [wr_direct]. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity|]. split; [reflexivity | apply dl_refl; exact WW].
  - cbn [wr_direct]. destruct (gz_avail_in g =? 0) eqn:A0.
    { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity|]. split; [reflexivity | apply dl_refl; exact WW]. }
    apply Z.eqb_neq in A0. pose proof WW as (W & X).
    destruct (wok_in g W) as (I1 & I0).
    assert (NZ : gz_size g <> 0) by (intros E; exact (A0 (I0 E))).
    pose proof W as (_ & W1 & _ & _ & _ & _ & R & F & _ & ZN).
    destruct (ZN NZ) as (SZ & (bi & bs & EI & _ & BI) & _ & _ & _).
    destruct (I1 NZ) as [(A1 & _)|(q & ENI & Q0 & AP & QA)]; [contradiction|].
    set (bs1 := zfirst (Z.min (gz_avail_in g) WMAX) (in_src g [])).
    assert (BS : Forall (fun b => 0 <= b < 256) bs1).
    { unfold bs1, in_src. rewrite ENI, EI. cbn [buf_bytes]. unfold zfirst, zskip.
      apply Forall_firstn_c, Forall_firstn_c, Forall_skipn_c. exact BI. }
    assert (LB : ZIface.zlength bs1 <= gz_avail_in g).
    { unfold bs1, zfirst, ZIface.zlength. rewrite length_firstn. pose proof (wok_avail_nn g W). lia. }
    unfold write0.
    eapply bind00_nowf with (R1 := fun rg kept => kept = own /\ (fst rg = -1 \/ 0 <= fst rg <= ZIface.zlength bs1)
                                            /\ snd rg = gz_set_again 0 g).
    + eapply bind00_nowf with (R1 := fun _ kept => kept = own); [apply gz_runL_set_errno_nowf; reflexivity|].
      intros [] kept ->.
      eapply bind00_nowf with (R1 := fun r kept => kept = own /\ (r = -1 \/ 0 <= r <= ZIface.zlength bs1)).
      * apply gz_runL_write_res_nowf; [exact BS | intros r Hr; split; [reflexivity | exact Hr]].
      * intros r kept (-> & Hr). apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
        split; [reflexivity|]. split; [exact Hr | reflexivity].
    + intros [r g1] kept (-> & Hr & E1). cbn [fst snd] in Hr, E1. subst g1.
      pose proof (dl_again 0 g (or_introl eq_refl) WW) as DA.
      destruct (r <? 0) eqn:RN.
      * apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [reflexivity|]. split; [reflexivity | exact DA].
      * apply Z.ltb_ge in RN.
        assert (R0 : 0 <= r <= gz_avail_in g) by lia.
        unfold in_adv. change (gz_next_in (gz_set_again 0 g)) with (gz_next_in g). rewrite ENI. cbv beta iota zeta.
        set (g2 := gz_set_avail_in (gz_avail_in (gz_set_again 0 g) - r) (gz_set_next_in (ptr_add (GpBuf q) r) (gz_set_again 0 g))).
        pose proof (proj1 DA) as (WA & XA').
        assert (D2 : dl_rel (gz_set_again 0 g) g2).
        { split; [split|].
          - apply (wok_frame (gz_set_again 0 g)); try reflexivity.
            + intros q' _ H; exact H.
            + left; reflexivity.
            + exact R.
            + exact F.
            + intros _. change (in_okv (ptr_add (GpBuf q) r) (gz_avail_in g - r) (gz_want g) (gz_size g)).
              apply in_okv_adv;
                [right; exists q; split; [reflexivity|]; split; [exact Q0|]; split; [exact AP | exact QA] | lia | lia | lia].
            + intros E. exfalso. exact (NZ E).
            + exact WA.
          - apply (wokx_frame (gz_set_again 0 g)); try reflexivity. exact XA'.
          - split; [reflexivity|].
            split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
            split; [reflexivity|].
            split; [change (0 <= gz_avail_in g - r <= gz_avail_in g); lia|].
            split; [intros E; exfalso; exact (A0 E)|]. split; [exact (fun H => H)|]. split; reflexivity. }
        eapply GzRunNoWf.gz_runL_weaken_nowf; [apply Z.le_refl | apply Z.le_refl | | apply (IH g2 own (proj1 D2))].
        intros a k (E1 & E2 & D3). split; [exact E1|]. split; [exact E2|]. exact (dl_trans _ _ _ (dl_trans _ _ _ DA D2) D3).
Qed.

 
Lemma comp_k_runLd_nowf : forall g flush own, GzWriteRun.gz_wokw g -> 0 <= flush <= 5 -> Permutation (gz_blks g) own ->
  GzRunNoWf.gz_runLd_nowf ntk 1 ZHooksD.G0
    (fun hk => comp_k hk (GzErrorS.gz_error_h hk) StrError.strerror_m [] flush (0, g)) own (rc_rel g own).
Proof.
  intros g flush own WW FL P. unfold comp_k. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv iota.
  destruct (negb (gz_direct g =? 0)) eqn:DN.
  - eapply (runLd_bind_gen_nowf (fun _ => 0) 0 (fun _ b => ntk b) (fun _ => 1) (fun _ => 0) ntk 1);
      [intros; cbv beta; lia | lia | intros; cbv beta; lia
      | apply gz_runLd_of_runL_nowf; apply wr_direct_runL_nowf; exact WW |].
    intros [[ok g1] ext1] kept (-> & E1 & D1). cbn [fst snd] in E1, D1. subst ext1. split; [cbv beta; lia|].
    cbv beta iota. destruct ok.
    + apply runLd_ret_nowf; [apply ntk_nn | lia |]. destruct D1 as (W1 & B1 & C1). cbn [fst snd].
      split; [exact W1|]. split; [rewrite B1; exact P|]. split; [exact C1|]. split; [reflexivity|]. left; split; reflexivity.
    + eapply runLd_weaken_rel_nowf with (n := fun _ => 1) (j := 1); [lia | | ].
      2: { apply gz_runLd_of_runL_nowf.
           eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 0 0); [lia | lia | lia | apply (werr_runL_nowf g g1 own D1 P) |].
           intros g2 kept2 H. apply ret_err_nowf. exact H. }
      intros r k' H. apply err_to_rc. exact H.
  - destruct (gz_finish g =? 0).
    + apply tail_runLd_nowf; assumption.
    + cbv zeta.
      pose proof (dl_finish 0 g (or_introl eq_refl) WW) as (WF & BF & CF).
      assert (PF : Permutation (gz_blks (gz_set_finish 0 g)) own) by (rewrite BF; exact P).
      destruct ((gz_avail_in (gz_set_finish 0 g) =? 0) && (flush =? ZW_FINISH)).
      * eapply runLd_weaken_rel_nowf; [apply Z.le_refl | | apply tail_runLd_nowf; [exact WF | exact FL | exact PF]].
        intros r k' H. split; [lia | exact (rc_shift _ _ _ _ _ CF H)].
      * set (gf := gz_set_finish 0 g) in *.
        pose proof (proj1 WF) as WokF. destruct (wok_in gf WokF) as (I1 & I0).
        pose proof (wok_avail_nn gf WokF) as AF.
        assert (DA : dl_rel gf (gz_set_avail_in 0 gf)).
        { pose proof WokF as (_ & Wa & _ & _ & _ & A1 & R1' & F1 & _ & ZNF).
          split; [split|].
          - apply (wok_frame gf); try reflexivity.
            + intros q _ H; exact H.
            + exact A1.
            + exact R1'.
            + exact F1.
            + intros NZ. change (in_okv (gz_next_in gf) 0 (gz_want gf) (gz_size gf)).
              destruct (ZNF NZ) as (SZF & _).
              destruct (I1 NZ) as [(_ & H)|(q & E & Q0 & _ & QA)]; [left; split; [reflexivity | exact H]|].
              left. split; [reflexivity|]. right. exists q. split; [exact E | lia].
            + exact WokF.
          - apply (wokx_frame gf); try reflexivity. exact (proj2 WF).
          - split; [reflexivity|].
            split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
            split; [reflexivity|].
            split; [change (0 <= 0 <= gz_avail_in gf); lia|]. split; [intros _; reflexivity|].
            split; [exact (fun H => H)|]. split; reflexivity. }
        eapply (runLd_bind_gen_nowf ntk 1 (fun a b => ntk b - ntk a) (fun a => if fst (fst a) =? -1 then 0 else 1)
                  (fun a => if fst (fst a) =? -1 then 1 else 0) ntk 1);
          [intros; cbv beta; lia | lia | intros a; cbv beta; destruct (fst (fst a) =? -1); lia
          | apply tail_runLd_nowf; [exact (proj1 DA) | unfold ZW_FINISH; lia | rewrite (proj1 (proj2 DA)); exact PF] |].
        intros [[r1 g1] ext1] kept (W1 & P1 & C1 & E1 & RR). cbn [fst snd] in W1, P1, C1, E1, RR. subst ext1.
        assert (WR : GzWriteRun.gz_wokw (gz_set_avail_in (gz_avail_in gf) g1) /\ cr gf (gz_set_avail_in (gz_avail_in gf) g1)).
        { destruct C1 as (Es & Ez & Ew & Ei & Ek & Ed & Av & Nx & Er & Ep & Eh).
          pose proof W1 as (Wk1 & Wx1). pose proof Wk1 as (_ & _ & _ & _ & _ & A1 & R1' & F1 & _).
          split; [split|].
          - apply (wok_frame g1); try reflexivity.
            + intros q _ H; exact H.
            + exact A1.
            + exact R1'.
            + exact F1.
            + intros NZ. change (in_okv (gz_next_in g1) (gz_avail_in gf) (gz_want g1) (gz_size g1)).
              change (gz_size g1 <> 0) in NZ. rewrite Ez in NZ.
              rewrite (Nx eq_refl), Ew, Ez. apply I1. exact NZ.
            + intros E0. change (gz_size g1 = 0) in E0. rewrite Ez in E0. exact (I0 E0).
            + exact Wk1.
          - apply (wokx_frame g1); try reflexivity. exact Wx1.
          - split; [exact Es|]. split; [exact Ez|]. split; [exact Ew|]. split; [exact Ei|]. split; [exact Ek|].
            split; [exact Ed|].
            split; [change (0 <= gz_avail_in gf <= gz_avail_in gf); lia|].
            split; [intros _; exact (Nx eq_refl)|]. split; [exact Er|]. split; [exact Ep | exact Eh]. }
        destruct WR as (WR & CR).
        destruct RR as [(R0 & ->)|(R0 & L1)]; subst r1.
        -- split; [cbv beta; cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
           cbv beta iota zeta. cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv iota.
           eapply runLd_weaken_rel_nowf; [apply Z.le_refl | | apply tail_runLd_nowf; [exact WR | exact FL | exact P1]].
           intros r k' H. split.
           ++ assert (N0 : ntk ((0, g1), []) = 0) by reflexivity. rewrite N0. lia.
           ++ exact (rc_shift _ _ _ _ _ (cr_trans _ _ _ CF CR) H).
        -- split; [cbv beta; cbn [fst]; rewrite Z.eqb_refl; lia|].
           cbv beta iota zeta. cbn [fst]. rewrite Z.eqb_refl. cbv iota.
           apply runLd_ret_nowf; [unfold ntk; cbn [fst]; rewrite Z.eqb_refl; lia | lia |].
           split; [exact WR|]. split; [exact P1|]. split; [exact (cr_trans _ _ _ CF CR)|]. split; [reflexivity|].
           right. split; [reflexivity | exact L1].
Qed.

 
Lemma comp_x_nz_nowf : forall g flush own, GzWriteRun.gz_wokw g -> 0 <= flush <= 5 -> gz_size g <> 0 -> Permutation (gz_blks g) own ->
  GzRunNoWf.gz_runLd_nowf ntk 1 ZHooksD.G0
    (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] flush) own (rc_rel g own).
Proof.
  intros g flush own WW FL NZ P.
  assert (E : (gz_size g =? 0) = false) by (apply Z.eqb_neq; exact NZ).
  unfold gz_comp_x. rewrite E.
  exact (comp_k_runLd_nowf g flush own WW FL P).
Qed.

 
Lemma gz_error_mem_runL_nowf : forall garb g msg own,
  (gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg) ->
  Permutation (gz_blks g) own ->
  GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => GzErrorS.gz_error_h hk g Z_MEM_ERROR msg) own
    (fun g1 kept => Permutation (gz_blks g1) kept /\ g1 = gz_error_m g Z_MEM_ERROR msg None).
Proof.
  intros garb g msg own HA P. unfold GzErrorS.gz_error_h.
  eapply (GzRunNoWf.gz_runL_weaken_nowf (0 + 0) (0 + 0) 0 0); [lia | lia | intros a k H; exact H |].
  apply (GzRunNoWf.gz_runL_bind_nowf 0 0 0 0)
    with (R1 := fun _ kept => Permutation (GzErrorRun.gz_blks_nomsg g) kept); [lia | |].
  - unfold GzErrorS.gz_msg_free_h, gz_msg_freed. pose proof (GzErrorRun.gz_blks_msg g) as PM.
    destruct (gz_msg g) as [|b s] eqn:EM; cbv beta iota.
    + cbn [GzErrorRun.msgblk app] in PM. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
      eapply perm_trans; [apply Permutation_sym; exact PM | exact P].
    + destruct (gz_err g =? Z_MEM_ERROR) eqn:EE.
      * apply Z.eqb_eq in EE. pose proof (HA EE) as X. discriminate X.
      * cbn [GzErrorRun.msgblk app] in PM.
        assert (P2 : Permutation own (b :: GzErrorRun.gz_blks_nomsg g))
          by (eapply perm_trans; [apply Permutation_sym; exact P | exact PM]).
        apply GzRunNoWf.gz_runL_free_nowf.
        -- eapply Permutation_in; [apply Permutation_sym; exact P2 | left; reflexivity].
        -- pose proof (GzRunFacts.gz_rem1_perm_cong b _ _ P2) as P3. cbn [GzRunS.gz_rem1] in P3.
           rewrite N.eqb_refl in P3. apply Permutation_sym. exact P3.
  - intros [] kept PK. destruct msg as [s|]; [rewrite Z.eqb_refl|];
      (apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]); split; try reflexivity;
      cbn [gz_error_m]; try rewrite Z.eqb_refl;
      (eapply perm_trans; [apply GzErrorRun.blks_errmsg | exact PK]).
Qed.

 
Lemma init_fail_tail6_nowf : forall n j garb g own,
  0 <= n -> 0 <= j -> GzWriteRun.gz_wokw g -> gz_size g = 0 -> Permutation (gz_blks g) own ->
  GzRunNoWf.gz_runL_nowf n j garb
    (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g Z_MEM_ERROR (Some MSG_OOM)) (fun g1 => ZIface.sret (-1, g1)))
    own (irel g).
Proof.
  intros n j garb g own N0 J0 WW SZ P.
  eapply (GzRunNoWf.gz_runL_weaken_nowf (0 + 0) (0 + 0)); [lia | lia | intros a k H; exact H |].
  apply (GzRunNoWf.gz_runL_bind_nowf 0 0 0 0)
    with (R1 := fun g1 kept => Permutation (gz_blks g1) kept /\ g1 = gz_error_m g Z_MEM_ERROR (Some MSG_OOM) None);
    [lia | apply gz_error_mem_runL_nowf; [exact (proj1 (proj2 WW)) | exact P] |].
  intros g1 kept [P1 E1]. subst g1. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
  unfold irel, GzWriteRun.wrel. cbn [fst snd].
  split; [split; [apply gz_error_m_wokw6; exact WW|]; split; [exact P1 | split; [reflexivity | intros _; s32_const]]|].
  split; [left; split; [reflexivity | exact SZ]|]. split; [reflexivity|]. split; reflexivity.
Qed.

 
Lemma gz_runL_zalloc_nowf : forall garb items size own R,
  (forall b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksD.ZA b (ZHooksD.req_zc items size))) ->
  R None own -> (forall t, R (Some (Z.to_N t, garb t)) (own ++ [Z.to_N t])) ->
  GzRunNoWf.gz_runL_nowf 1 1 garb (fun hk => ZIface.zalloc (ZHooksS.gh_z hk) items size) own R.
Proof.
  intros garb items size own R RQ HN HS gh. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_z ZIface.zalloc].
  unfold ZHooksS.tramp_alloc.
  match goal with |- context [if ?c then _ else _] => destruct c end.
  - eexists _, _, [ZHooksD.ZD (ZHooksS.gs_tick gh)]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [split; [reflexivity | exact I]|].
    split; [reflexivity|]. split; [cbn; lia|]. split; [repeat constructor|]. split; [cbn; lia|].
    exact HN.
  - eexists _, _, [ZHooksD.ZA (Z.to_N (ZHooksS.gs_tick gh)) (ZHooksD.req_zc items size)]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [split; [reflexivity | exact I]|].
    split; [reflexivity|]. split; [cbn; lia|]. split; [constructor; [exact (RQ _) | constructor]|].
    split; [cbn; lia|]. exact (HS _).
Qed.

 
Lemma k5_fail_runL_nowf : forall garb (s : DeflateState.deflate_state) (rest : list N) b0 (lw lp lh lb : list N) zr,
  gz_oblk (DeflateState.ds_pending_buf_blk s) = lb -> gz_oblk (DeflateState.ds_head_blk s) = lh ->
  gz_oblk (DeflateState.ds_prev_blk s) = lp -> gz_oblk (DeflateState.ds_window_blk s) = lw ->
  DeflateState.ds_self_blk s = b0 ->
  GzRunNoWf.gz_runL_nowf 0 0 garb
    (fun hk => ZIface.sbind (Deflate.deflateEnd_core (ZHooksS.gh_z hk) s) (fun _ => ZIface.sret (None, zr)))
    (((((rest ++ [b0]) ++ lw) ++ lp) ++ lh) ++ lb) (GzWriteRunPf.dinit_rel rest).
Proof.
  intros garb s rest b0 lw lp lh lb zr E1 E2 E3 E4 E5. subst lb lh lp lw b0.
  eapply (GzRunNoWf.gz_runL_bindN_nowf 0 0 0 0) with (R1 := fun _ kept => Permutation kept rest); [lia | lia | lia | |].
  - apply (GzRunNoWf.gz_runL_perm_nowf 0 0 garb _
             (gz_oblk (DeflateState.ds_pending_buf_blk s) ++ gz_oblk (DeflateState.ds_head_blk s)
              ++ gz_oblk (DeflateState.ds_prev_blk s) ++ gz_oblk (DeflateState.ds_window_blk s)
              ++ [DeflateState.ds_self_blk s] ++ rest)).
    + apply Permutation_sym, GzWriteRunPf.perm_rev_own.
    + intros ? k k' P Hk. exact (perm_trans (Permutation_sym P) Hk).
    + eapply GzRunNoWf.gz_runL_weaken_nowf with (n := 0) (j := 0) (R := fun _ kept => kept = rest);
        [lia | lia | intros ? k E; subst k; apply Permutation_refl |].
      apply GzRunNoWf.end_core_runL_nowf; reflexivity.
  - intros ? kept PK. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. unfold GzWriteRunPf.dinit_rel. cbn [fst]. exact PK.
Qed.

 
Lemma dinit14_runL_nowf : forall garb zc level strategy own,
  GzRunNoWf.gz_runL_nowf 5 5 garb (fun hk => Api14.deflateInit2_14_m (ZHooksS.gh_z hk) zc level 8 31 8 strategy) own
    (GzWriteRunPf.dinit_rel own).
Proof.
  intros garb zc level strategy own. unfold Api14.deflateInit2_14_m.
  match goal with |- context [if ?c then _ else _] => destruct c eqn:DB end.
  { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. unfold GzWriteRunPf.dinit_rel. cbn [fst]. apply Permutation_refl. }
  unfold Api14.dinit14_body.
  eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 4 4) with (R1 := fun r kept => kept = own ++ gz_oblk (option_map fst r)); [lia | lia | lia | |].
  { apply gz_runL_zalloc_nowf;
      [intros b; apply GzWriteRunPf.req_okT_of_bool; vm_compute; reflexivity | cbn [option_map gz_oblk]; rewrite app_nil_r; reflexivity
      | intros t; reflexivity]. }
  intros r0 kept E; subst kept. destruct r0 as [[b0 f0]|]; cbn [option_map gz_oblk]; cbv beta iota.
  2:{ eapply GzRunNoWf.gz_runL_weaken_nowf with (n := 0) (j := 0); [lia | lia | intros a k H; exact H |].
      apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. unfold GzWriteRunPf.dinit_rel. cbn [fst]. rewrite app_nil_r. reflexivity. }
  unfold Api14.dinit14_k1.
  eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 3 3) with (R1 := fun r kept => kept = (own ++ [b0]) ++ gz_oblk (option_map fst r));
    [lia | lia | lia | |].
  { apply gz_runL_zalloc_nowf;
      [intros b; apply GzWriteRunPf.req_okT_of_bool; vm_compute; reflexivity | cbn [option_map gz_oblk]; rewrite app_nil_r; reflexivity
      | intros t; reflexivity]. }
  intros rw kept E; subst kept. unfold Api14.dinit14_k2.
  eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 2 2)
    with (R1 := fun r kept => kept = ((own ++ [b0]) ++ gz_oblk (option_map fst rw)) ++ gz_oblk (option_map fst r));
    [lia | lia | lia | |].
  { apply gz_runL_zalloc_nowf;
      [intros b; rewrite DeflInitLib.s_win_w_size; apply GzWriteRunPf.req_okT_of_bool; vm_compute; reflexivity
      | cbn [option_map gz_oblk]; rewrite app_nil_r; reflexivity | intros t; reflexivity]. }
  intros rp kept E; subst kept. unfold Api14.dinit14_k3.
  eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 1 1)
    with (R1 := fun r kept => kept = (((own ++ [b0]) ++ gz_oblk (option_map fst rw)) ++ gz_oblk (option_map fst rp))
                                     ++ gz_oblk (option_map fst r));
    [lia | lia | lia | |].
  { apply gz_runL_zalloc_nowf;
      [intros b; rewrite DeflInitLib.s_prv_hash_size, DeflInitLib.s_win_hash_size; apply GzWriteRunPf.req_okT_of_bool; vm_compute;
       reflexivity
      | cbn [option_map gz_oblk]; rewrite app_nil_r; reflexivity | intros t; reflexivity]. }
  intros rh kept E; subst kept. unfold Api14.dinit14_k4.
  eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 0 0)
    with (R1 := fun r kept => kept = ((((own ++ [b0]) ++ gz_oblk (option_map fst rw)) ++ gz_oblk (option_map fst rp))
                                      ++ gz_oblk (option_map fst rh)) ++ gz_oblk (option_map fst r));
    [lia | lia | lia | |].
  { apply gz_runL_zalloc_nowf;
      [intros b; rewrite DeflInitLib.s_lbs_lit_bufsize; apply GzWriteRunPf.req_okT_of_bool; vm_compute; reflexivity
      | cbn [option_map gz_oblk]; rewrite app_nil_r; reflexivity | intros t; reflexivity]. }
  intros rb kept E; subst kept.
  destruct rw as [[bw fw]|]; destruct rp as [[bp fp]|]; destruct rh as [[bh fh]|]; destruct rb as [[bb fb]|];
    cbn [option_map gz_oblk]; GzWriteRunPf.k5_tac.
  1: {  
    match goal with |- context [Api14.deflateReset14 ?x] => set (SF := x) end.
    assert (CK : Deflate.deflateStateCheck SF = false) by reflexivity.
    assert (WR0 : DeflateState.ds_wrap SF = 2) by reflexivity.
    assert (DB0 : gz_def_blks SF = [b0; bw; bp; bh; bb]) by reflexivity.
    pose proof (GzWriteRunPf.reset14_fields SF CK WR0) as (RC & ST & WR & GH & DBK).
    destruct (Api14.deflateReset14 SF) as [s' rc] eqn:ER. cbn [fst snd] in RC, ST, WR, GH, DBK.
    apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. unfold GzWriteRunPf.dinit_rel. cbn [fst snd].
    split; [rewrite DBK, DB0; rewrite <- !app_assoc; reflexivity|].
    split; [cbn; exact RC|].
    split; [unfold Deflate.deflateStateCheck; rewrite ST; reflexivity|].
    split; [exact GH|].
    split; [apply DeflateHdrpDef.HDRP_gzip; [exact ST | exact WR]|].
     
    unfold SF in ER. exact (GzWriteRunPf.init_dinv_of_reset _ _ _ _ _ _ _ _ _ zc level strategy s' rc DB ER). }
   
  all: apply k5_fail_runL_nowf; reflexivity.
Qed.

 
Lemma free_perm_runL_nowf : forall garb b own rest R,
  Permutation own (b :: rest) -> (forall k, Permutation k rest -> R tt k) ->
  GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => ZHooksS.gh_free hk b) own R.
Proof.
  intros garb b own rest R P HR. apply GzRunNoWf.gz_runL_free_nowf.
  - eapply Permutation_in; [apply Permutation_sym; exact P | left; reflexivity].
  - apply HR. pose proof (GzRunFacts.gz_rem1_perm_cong b _ _ P) as P3. cbn [GzRunS.gz_rem1] in P3.
    rewrite N.eqb_refl in P3. exact P3.
Qed.

 
Lemma gz_runL_wit_nowf : forall {A} n j garb (m : GH -> SMG A) own R, GzRunNoWf.gz_runL_nowf n j garb m own R ->
  GzRunNoWf.gz_runL_nowf n j garb m own (fun a kept => R a kept /\ exists gh gh', m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh')).
Proof.
  intros A n j garb m own R H gh.
  destruct (H gh) as (a & gh' & es & E & L & S & C & EV & T & N & Q & P & R0).
  exists a, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact EV|].
  split; [exact T|]. split; [exact N|]. split; [exact Q|]. split; [exact P|].
  split; [exact R0 | exists gh, gh'; exact E].
Qed.

 
Lemma init_runL6_nowf : forall g, GzWriteRun.gz_wokw g -> gz_size g = 0 ->
  GzRunNoWf.gz_runL_nowf 7 7 ZHooksD.G0 (fun hk => gz_init_m hk (GzErrorS.gz_error_h hk) g) (gz_blks g) (irel g).
Proof.
  intros g WW SZ. pose proof WW as (WK & WX). pose proof WK as (MD & W2 & W8 & DR & SK & AG & RS & FN & Z0 & ZN).
  destruct (Z0 SZ) as (IN0 & OUT0 & STR0 & AV0). pose proof WX as (XA & XB & XC).
   
  unfold gz_init_m. cbv zeta. rewrite (GzWriteRunPf.land_2want (gz_want g)), (GzWriteRunPf.land_want (gz_want g)) by lia.
  eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 6 6)
    with (R1 := fun ri kept => match ri with None => kept = gz_blks g
                                | Some (bi, _) => kept = gz_blks g ++ [bi] end); [lia | lia | lia | |].
  { apply gz_runL_malloc_nowf; [intros b; apply GzWriteRunPf.req_okT_of_bool; apply andb_true_intro;
      split; apply Z.leb_le; lia | reflexivity | intros t; reflexivity]. }
  intros [[bi fi]|] kept HK; subst kept.
  2: { apply init_fail_tail6_nowf; [lia | lia | exact WW | exact SZ | apply Permutation_refl]. }
  destruct (gz_direct g =? 0) eqn:D0; cbn [negb].
  2: {  
    apply Z.eqb_neq in D0. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
    unfold irel, GzWriteRun.wrel. cbn [snd fst]. split; [split; [|split; [| split; [reflexivity | exact (fun ES => ES)]]]|].
    - split; [|split].
      + unfold gz_wok. cbn -[zlen fresh_bytes byte_list].
        split; [exact MD|]. split; [lia|]. split; [lia|]. split; [exact DR|]. split; [exact SK|].
        split; [exact AG|]. split; [exact RS|]. split; [exact FN|].
        split; [intros H; lia|]. intros _. split; [reflexivity|].
        split; [exists bi, (fresh_bytes fi (2 * gz_want g)); split; [reflexivity|];
                split; [apply GzWriteRunPf.zlen_fresh; lia | apply GzWriteRunPf.byte_list_fresh]|].
        split; [left; split; [exact AV0 | left; reflexivity]|].
        split; [intros _; split; [exact OUT0 | exact STR0]|]. intros H; lia.
      + exact XA.
      + split; [cbn; rewrite STR0; intros z ds H; discriminate H | exact XC].
    - eapply perm_trans; [| apply Permutation_refl].
      exact (GzWriteRunPf.blks_set_in g bi _ IN0).
    - split; [right; split; [reflexivity | cbn; lia]|]. split; [reflexivity|]. split; reflexivity. }
   
  apply Z.eqb_eq in D0.
  eapply (GzRunNoWf.gz_runL_bindN_nowf 1 1 5 5)
    with (R1 := fun ro kept => match ro with None => kept = gz_blks g ++ [bi]
                                | Some (bo, _) => kept = (gz_blks g ++ [bi]) ++ [bo] end); [lia | lia | lia | |].
  { apply gz_runL_malloc_nowf; [intros b; apply GzWriteRunPf.req_okT_of_bool; apply andb_true_intro;
      split; apply Z.leb_le; lia | reflexivity | intros t; reflexivity]. }
  intros [[bo fo]|] kept HK; subst kept.
  2: { eapply (GzRunNoWf.gz_runL_bindN_nowf 0 0 5 5) with (R1 := fun _ kept => Permutation kept (gz_blks g));
        [lia | lia | lia | |].
    - eapply free_perm_runL_nowf; [apply Permutation_sym, Permutation_cons_append | intros k Pk; exact Pk].
    - intros [] kept Pk. apply init_fail_tail6_nowf; [lia | lia | exact WW | exact SZ | apply Permutation_sym; exact Pk]. }
   
  eapply (GzRunNoWf.gz_runL_bindN_nowf 5 5 0 0); [lia | lia | lia | apply gz_runL_wit_nowf, dinit14_runL_nowf |].
  intros [od zr] kept (DRL & gh0 & gh1 & EQI). unfold GzWriteRunPf.dinit_rel in DRL. cbn [fst snd] in DRL.
  cbv beta in EQI.
  destruct od as [ds|].
  - destruct DRL as (-> & RC & CK & GH & HD & DVI).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzSizeInv.deflateInit2_14_wcfg in EQI.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzSizeInv.gz_wcfg in EQI. injection EQI as EWi ELi. rewrite RC, Z.eqb_refl.
    apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
    unfold irel, GzWriteRun.wrel. cbn [snd fst]. split; [split; [|split; [| split; [reflexivity | exact (fun ES => ES)]]]|].
    + split; [|split].
      * unfold gz_wok. cbn -[zlen fresh_bytes byte_list].
        split; [exact MD|]. split; [lia|]. split; [lia|]. split; [exact DR|]. split; [exact SK|].
        split; [exact AG|]. split; [exact RS|]. split; [exact FN|].
        split; [intros H; lia|]. intros _. split; [reflexivity|].
        split; [exists bi, (fresh_bytes fi (2 * gz_want g)); split; [reflexivity|];
                split; [apply GzWriteRunPf.zlen_fresh; lia | apply GzWriteRunPf.byte_list_fresh]|].
        split; [left; split; [exact AV0 | left; reflexivity]|].
        split; [intros H; lia|]. intros _.
        exists bo, (fresh_bytes fo (gz_want g)), (zr_strm zr), ds, 0.
        split; [reflexivity|]. split; [apply GzWriteRunPf.zlen_fresh; lia|]. split; [apply GzWriteRunPf.byte_list_fresh|].
        split; [reflexivity|]. split; [exact GH|]. split; [exact EWi|]. split; [exact ELi|]. split; [exact HD|].
        split; [reflexivity|].
        split; [lia|]. split; [lia|]. split; [lia | lia].
      * exact XA.
      * split; [cbn; intros z' ds' H; injection H as E1 E2; subst z' ds'; split; [exact CK | exact DVI] | exact XC].
    + change (gz_blks (gz_set_strm (GzDef (zr_strm zr) ds) (gz_set_out (Some (bo, fresh_bytes fo (gz_want g)))
               (gz_set_in (Some (bi, fresh_bytes fi (2 * gz_want g))) g))))
        with (gz_blks (gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_want g) (gz_set_size (gz_want g)
               (gz_set_next_in (GpAt 0) (gz_set_strm (GzDef (zr_strm zr) ds) (gz_set_out (Some (bo, fresh_bytes fo (gz_want g)))
               (gz_set_in (Some (bi, fresh_bytes fi (2 * gz_want g))) g))))))))).
      eapply perm_trans; [apply GzWriteRunPf.blks_set_strm; exact STR0|]. apply Permutation_app_tail.
      eapply perm_trans; [apply GzWriteRunPf.blks_set_out; exact OUT0|]. apply Permutation_app_tail.
      apply GzWriteRunPf.blks_set_in. exact IN0.
    + split; [right; split; [reflexivity | cbn; lia]|]. split; [reflexivity|]. split; reflexivity.
  -  
    eapply (GzRunNoWf.gz_runL_bindN_nowf 0 0 0 0) with (R1 := fun _ kept => Permutation kept (gz_blks g ++ [bi]));
      [lia | lia | lia | |].
    + eapply free_perm_runL_nowf; [| intros k Pk; exact Pk].
      eapply perm_trans; [exact DRL | apply Permutation_sym, Permutation_cons_append].
    + intros [] kept1 P1.
      eapply (GzRunNoWf.gz_runL_bindN_nowf 0 0 0 0) with (R1 := fun _ kept => Permutation kept (gz_blks g));
        [lia | lia | lia | |].
      * eapply free_perm_runL_nowf; [| intros k Pk; exact Pk].
        eapply perm_trans; [exact P1 | apply Permutation_sym, Permutation_cons_append].
      * intros [] kept2 P2. apply init_fail_tail6_nowf; [lia | lia | exact WW | exact SZ | apply Permutation_sym; exact P2].
Qed.

 
Lemma gz_runL_of_runLd_nowf : forall {A} (n : A -> Z) N j garb (m : GH -> SMG A) own R,
  (forall a, n a <= N) -> GzRunNoWf.gz_runLd_nowf n j garb m own R -> GzRunNoWf.gz_runL_nowf N j garb m own R.
Proof.
  intros A n N j garb m own R HN H gh.
  destruct (H gh) as (a & gh' & es & E & L & S & C & EV & T & K & Q & P & R0).
  exists a, gh', es. repeat (split; [eassumption|]). split; [specialize (HN a); lia|]. split; [exact Q|].
  split; [exact P|]. exact R0.
Qed.

 
Lemma comp_x_full_nowf : forall g flush, GzWriteRun.gz_wokw g -> 0 <= flush <= 5 ->
  GzRunNoWf.gz_runL_nowf 8 8 ZHooksD.G0
    (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] flush) (gz_blks g)
    (fun r kept => GzWriteRun.wrel g (fst (fst r), snd (fst r)) kept /\ bf g (snd (fst r))).
Proof.
  intros g flush WW FL. destruct (Z.eq_dec (gz_size g) 0) as [SZ|NZ].
  2: { apply (gz_runL_of_runLd_nowf ntk 8 8); [intros r; pose proof (ntk_le1 r); lia|].
       eapply runLd_weaken_rel_nowf with (j := 1); [lia | | apply comp_x_nz_nowf; [exact WW | exact FL | exact NZ | apply Permutation_refl]].
       intros r kept (W & P & C & _ & _). split; [lia|]. split; [| exact (cr_bf _ _ C)]. unfold GzWriteRun.wrel. cbn [snd].
       split; [exact W|]. split; [exact P | split; [exact (proj1 C) | exact (cr_s32 _ _ C)]]. }
  assert (E : (gz_size g =? 0) = true) by (apply Z.eqb_eq; exact SZ).
  unfold gz_comp_x. rewrite E. cbv beta iota.
  eapply (GzRunNoWf.gz_runL_bindN_nowf 7 7 1 1); [lia | lia | lia | apply init_runL6_nowf; [exact WW | exact SZ] |].
  intros [r0 g1] kept (WR & RS & SK & PS & HV). unfold GzWriteRun.wrel in WR. cbn [fst snd] in WR, RS, SK, PS, HV.
  destruct WR as (W1 & P1 & S1 & E1).
  assert (BF1 : bf g g1) by (split; [exact PS|]; split; [exact SK | exact HV]).
  destruct RS as [(R0 & SZ1)|(R0 & NZ1)]; subst r0.
  - cbv beta iota. replace (-1 =? -1) with true by reflexivity. cbv iota.
    apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [| exact BF1]. unfold GzWriteRun.wrel. cbn [fst snd]. split; [exact W1|].
    split; [exact P1 | split; [exact S1 | exact E1]].
  - apply (gz_runL_of_runLd_nowf ntk 1 1); [exact ntk_le1|].
    eapply runLd_weaken_rel_nowf; [apply Z.le_refl | | exact (comp_k_runLd_nowf g1 flush kept W1 FL P1)].
    intros r k' (W & P & C & _ & _). split; [lia|]. split; [| exact (bf_trans _ _ _ BF1 (cr_bf _ _ C))].
    unfold GzWriteRun.wrel. cbn [snd]. split; [exact W|]. split; [exact P|].
    split; [rewrite (proj1 C); exact S1 | intros H; exact (cr_s32 _ _ C (E1 H))].
Qed.

 
Theorem gz_comp_run_L_nowf : GzRunNoWf.gz_comp_run_L_stmt_nowf.
Proof.
  intros g flush WW FL. unfold gz_comp_m.
  eapply (GzRunNoWf.gz_runL_bindN_nowf 8 8 0 0); [lia | lia | lia | apply comp_x_full_nowf; assumption |].
  intros [[r g'] e] kept (H & _). cbv beta iota. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. exact H.
Qed.

 
Lemma runLd_bind_add_nowf : forall {A B} (n1 : A -> Z) j1 (n2 : A -> B -> Z) j2 (N : B -> Z) garb
    (m : GH -> SMG A) (k : A -> GH -> SMG B) own R1 R,
  0 <= j2 -> (forall a b, n1 a + n2 a b <= N b) ->
  GzRunNoWf.gz_runLd_nowf n1 j1 garb m own R1 ->
  (forall a kept, R1 a kept -> GzRunNoWf.gz_runLd_nowf (n2 a) j2 garb (k a) kept R) ->
  GzRunNoWf.gz_runLd_nowf N (j1 + j2) garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) own R.
Proof.
  intros A B n1 j1 n2 j2 N garb m k own R1 R J2 HN H1 H2 gh.
  destruct (H1 gh) as (a & gh1 & es1 & E1 & L1 & S1 & C1 & EV1 & T1 & N1 & Q1 & P1 & HR1).
  destruct (H2 a _ HR1 gh1) as (b & gh2 & es2 & E2 & L2 & S2 & C2 & EV2 & T2 & N2 & Q2 & P2 & HR2).
  exists b, gh2, (es1 ++ es2).
  split; [unfold ZIface.sbind; rewrite E1; cbn [Prog.mbind fst snd]; exact E2|].
  split; [rewrite L2, L1, rev_app_distr, app_assoc; reflexivity|].
  split; [rewrite S2, S1; reflexivity|]. split; [rewrite C2, C1; reflexivity|].
  split.
  { apply GzRunFacts.gz_events_ok_app. split; [exact EV1|]. rewrite <- T1.
    eapply GzRunFacts.gz_events_ok_mono2; [exact EV2 | | intros x []].
    intros x Hx. destruct (GzRunFacts.gz_kept_incl es1 own x Hx) as [Hx'|Hx']; [left; exact Hx'|].
    right. rewrite app_nil_r. apply in_rev. rewrite rev_involutive. exact Hx'. }
  split; [rewrite T2, T1, GzRunFacts.gz_tick_end_app; reflexivity|].
  split; [rewrite GzRunFacts.gz_ntick_app, Nat2Z.inj_add; specialize (HN a b); lia|].
  split; [apply Forall_app; split; [exact Q1 | exact Q2]|].
  split; [exact (GzRunFacts.gz_peak_app_le es1 es2 j1 j2 P1 P2 J2)|].
  rewrite GzRunS.gz_kept_app. exact HR2.
Qed.

 
Lemma comp_m_nz_nowf : forall g flush own, GzWriteRun.gz_wokw g -> 0 <= flush <= 5 -> gz_size g <> 0 -> Permutation (gz_blks g) own ->
  GzRunNoWf.gz_runLd_nowf ntz 1 ZHooksD.G0
    (fun hk => gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g flush) own (cm_rel g own).
Proof.
  intros g flush own WW FL NZ P. unfold gz_comp_m.
  eapply (runLd_bind_add_nowf ntk 1 (fun a b => ntz b - ntk a) 0 ntz);
    [lia | intros; cbv beta; lia | apply comp_x_nz_nowf; assumption |].
  intros [[r g'] e] kept (W & P' & C & _ & D). cbn [fst snd] in W, P', C, D. cbv beta iota.
  apply runLd_ret_nowf; [unfold ntz, ntk; cbn [fst]; lia | lia |].
  split; [exact W|]. split; [exact P'|]. split; [exact C | exact D].
Qed.

 
Theorem gz_comp_run_bufs_nowf : GzRunNoWf.gz_comp_run_bufs_stmt_nowf.
Proof.
  intros g flush WW FL NZ. apply (gz_runL_of_runLd_nowf ntz 1 1); [exact ntz_le1|].
  eapply runLd_weaken_rel_nowf; [apply Z.le_refl | | apply comp_m_nz_nowf; [exact WW | exact FL | exact NZ | apply Permutation_refl]].
  intros r kept (W & P & C & _). split; [lia|]. unfold GzWriteRun.wrel. split; [exact W|].
  split; [exact P | split; [exact (proj1 C) | exact (cr_s32 _ _ C)]].
Qed.

 
Lemma zero_loop_runLd_nowf : forall fuel first g own, GzWriteRun.gz_wokw g -> gz_size g <> 0 -> Permutation (gz_blks g) own ->
  GzRunNoWf.gz_runLd_nowf ntz 1 ZHooksD.G0
    (fun hk => zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel first g) own (zrel g own).
Proof.
  intros fuel. induction fuel as [|f IH]; intros first g own WW NZ P.
  { cbn [zero_loop]. apply runLd_ret_nowf; [apply ntz_nn | lia |].
    split; [exact WW|]. split; [exact P|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (fun H => H)|]. split; [intros B U; split; [exact B|]; split; [exact U | reflexivity]|].
    left; split; reflexivity. }
  cbn [zero_loop]. cbv zeta.
  pose proof WW as (W & X). pose proof W as (MD & W1 & W2 & DR & SK & AG & RS & FN & Z0 & ZN).
  destruct (ZN NZ) as (SZ & (bi & bs & EI & LI & BI) & INC & D1 & D0).
  set (n := if gz_skip g <? gz_size g then gz_skip g else gz_size g).
  assert (N0 : 0 <= n <= gz_skip g /\ n <= gz_size g)
    by (unfold n; destruct (gz_skip g <? gz_size g) eqn:L; [apply Z.ltb_lt in L | apply Z.ltb_ge in L]; lia).
  set (g1 := if first then gz_set_in (buf_set (gz_in g) (splice (buf_bytes (gz_in g)) 0 (repeat 0 (Z.to_nat n)))) g else g).
  set (gin := gz_set_next_in (GpBuf 0) (gz_set_avail_in n g1)).
  assert (GI : GzWriteRun.gz_wokw gin /\ gz_blks gin = gz_blks g /\ gz_self gin = gz_self g /\ gz_size gin = gz_size g
               /\ gz_skip gin = gz_skip g /\ gz_avail_in gin = n /\ gz_err gin = gz_err g
               /\ gz_pos gin = gz_pos g /\ gz_have gin = gz_have g).
  { assert (INn : in_okv (GpBuf 0) n (gz_want g) (gz_size g)).
    { destruct (Z.eq_dec n 0) as [E|E].
      - left. split; [exact E|]. right. exists 0. split; [reflexivity | lia].
      - right. exists 0. split; [reflexivity|]. lia. }
    unfold gin, g1. destruct first.
    - rewrite EI. cbn [buf_set buf_bytes].
      split; [split|].
      + apply wok_setin_av; [exact W | exact NZ | exists bs; exact EI | | | exact INn].
        * rewrite zlen_splice; [exact LI | lia |]. unfold zlen at 1. rewrite repeat_length. lia.
        * apply byte_list_splice; [exact BI | apply byte_list_repeat0].
      + apply (wokx_frame g); try reflexivity. exact X.
      + split; [unfold gz_blks; rewrite EI; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
    - split; [split|].
      + apply wok_av; [exact W | exact NZ | exact INn].
      + apply (wokx_frame g); try reflexivity. exact X.
      + split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [reflexivity|]. split; [reflexivity|]. split; reflexivity. }
  destruct GI as (WI & BI' & SI & ZI & KI & AI & RI & PI & HI).
  eapply (runLd_bind_gen_nowf ntz 1 (fun a b => ntz b - ntz a) (fun a => if fst a =? -1 then 0 else 1)
            (fun a => if fst a =? -1 then 1 else 0) ntz 1);
    [intros; cbv beta; lia | lia | intros a; cbv beta; destruct (fst a =? -1); lia
    | apply comp_m_nz_nowf; [exact WI | unfold ZW_NO_FLUSH; lia | rewrite ZI; exact NZ | rewrite BI'; exact P] |].
  intros [r g2] kept (W2' & P2 & C2 & D2). cbn [fst snd] in W2', P2, C2, D2.
  destruct C2 as (Es & Ez & Ew & Ei & Ek & Ed & Av & Nx & Er & Ep & Eh).
  rewrite SI in Es. rewrite ZI in Ez. rewrite KI in Ek. rewrite AI in Av. rewrite RI in Er. rewrite PI in Ep. rewrite HI in Eh.
  pose proof (proj1 W2') as (_ & Wa & _).
  destruct D2 as [(R0 & ->)|(R0 & L2)]; subst r.
  - split; [cbv beta; cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
    cbv beta iota zeta. cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv iota.
    set (g3 := gz_set_skip (gz_skip g2 - (n - gz_avail_in g2)) (gz_set_pos (SysState.s64 (gz_pos g2 + (n - gz_avail_in g2))) g2)).
    assert (W3 : GzWriteRun.gz_wokw g3).
    { split; [apply wok_skip_pos; [exact (proj1 W2') | lia] | apply (wokx_frame g2); try reflexivity; exact (proj2 W2')]. }
    assert (BN : GzBoundS.gz_bndU g -> gz_u32 (gz_have g) ->
                 GzBoundS.gz_bndU g3 /\ gz_u32 (gz_have g3) /\ GzBoundS.gz_sum g3 = GzBoundS.gz_sum g).
    { intros B U. exact (zstep_bnd g g2 (n - gz_avail_in g2) B U Ep Ek Eh ltac:(lia)). }
    destruct (gz_skip g3 =? 0).
    + apply runLd_ret_nowf; [unfold ntz; cbn [fst]; lia | lia |].
      split; [exact W3|]. split; [exact P2|]. split; [exact Es|]. split; [exact Ez|].
      split; [exact Er|]. split; [exact BN|]. left; split; reflexivity.
    + eapply runLd_weaken_rel_nowf; [apply Z.le_refl | | apply IH; [exact W3 | change (gz_size g2 <> 0); rewrite Ez; exact NZ | exact P2]].
      intros r k' (Wr & Pr & Sr & Zr & ERr & BNr & Dr). split; [assert (N1 : ntz (0, g2) = 0) by reflexivity; rewrite N1; lia|].
      split; [exact Wr|]. split; [exact Pr|]. split; [rewrite Sr; exact Es|]. split; [rewrite Zr; exact Ez|].
      split; [intros H; exact (ERr (Er H))|].
      split; [| exact Dr].
      intros B U. destruct (BN B U) as (B3 & U3 & S3). destruct (BNr B3 U3) as (Br & Ur & Sr').
      split; [exact Br|]. split; [exact Ur | rewrite Sr'; exact S3].
  - split; [cbv beta; cbn [fst]; rewrite Z.eqb_refl; lia|].
    cbv beta iota zeta. cbn [fst]. rewrite Z.eqb_refl. cbv iota.
    set (g3 := gz_set_skip (gz_skip g2 - (n - gz_avail_in g2)) (gz_set_pos (SysState.s64 (gz_pos g2 + (n - gz_avail_in g2))) g2)).
    assert (W3 : GzWriteRun.gz_wokw g3).
    { split; [apply wok_skip_pos; [exact (proj1 W2') | lia] | apply (wokx_frame g2); try reflexivity; exact (proj2 W2')]. }
    assert (BN : GzBoundS.gz_bndU g -> gz_u32 (gz_have g) ->
                 GzBoundS.gz_bndU g3 /\ gz_u32 (gz_have g3) /\ GzBoundS.gz_sum g3 = GzBoundS.gz_sum g).
    { intros B U. exact (zstep_bnd g g2 (n - gz_avail_in g2) B U Ep Ek Eh ltac:(lia)). }
    apply runLd_ret_nowf; [unfold ntz; cbn [fst]; rewrite Z.eqb_refl; lia | lia |].
    split.
    + split; [apply wok_av; [exact (proj1 W3) | change (gz_size g2 <> 0); rewrite Ez; exact NZ | ]
             | apply (wokx_frame g3); try reflexivity; exact (proj2 W3)].
      left. split; [reflexivity|]. right. exists 0. split; [reflexivity|]. change (0 <= 0 <= 2 * gz_want g2). lia.
    + split; [exact P2|]. split; [exact Es|]. split; [exact Ez|]. split; [exact Er|]. split; [exact BN|].
      right; split; [reflexivity | exact L2].
Qed.

 
Lemma zero_rest_nowf : forall g own, GzWriteRun.gz_wokw g -> gz_size g <> 0 -> Permutation (gz_blks g) own ->
  GzRunNoWf.gz_runLd_nowf ntz 1 ZHooksD.G0
    (fun hk => ZIface.sbind (if gz_avail_in g =? 0 then ZIface.sret (0, g)
                             else gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ZW_NO_FLUSH)
                 (fun rg => let '(r1, g1) := rg in
                            if r1 =? -1 then ZIface.sret (-1, g1)
                            else zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat (gz_skip g1))) true g1))
    own (zrel g own).
Proof.
  intros g own WW NZ P.
  eapply (runLd_bind_gen_nowf ntz 1 (fun a b => ntz b - ntz a) (fun a => if fst a =? -1 then 0 else 1)
            (fun a => if fst a =? -1 then 1 else 0) ntz 1) with (R1 := cm_rel g own);
    [intros; cbv beta; lia | lia | intros a; cbv beta; destruct (fst a =? -1); lia | |].
  - destruct (gz_avail_in g =? 0).
    + apply runLd_ret_nowf; [apply ntz_nn | lia |].
      split; [exact WW|]. split; [exact P|]. split; [exact (proj2 (proj2 (dl_refl g WW)))|]. left; split; reflexivity.
    + apply comp_m_nz_nowf; [exact WW | unfold ZW_NO_FLUSH; lia | exact NZ | exact P].
  - intros [r1 g1] kept (W1 & P1 & C1 & D1). cbn [fst snd] in W1, P1, C1, D1.
    destruct D1 as [(R0 & ->)|(R0 & L1)]; subst r1.
    + split; [cbv beta; cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
      cbv beta iota. cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv iota.
      eapply runLd_weaken_rel_nowf; [apply Z.le_refl | | apply zero_loop_runLd_nowf; [exact W1 | rewrite (proj1 (proj2 C1)); exact NZ | exact P1]].
      intros r k' (W & P' & S & Z & ER & BN & D). split; [assert (N0 : ntz (0, g1) = 0) by reflexivity; rewrite N0; lia|].
      split; [exact W|]. split; [exact P'|]. split; [rewrite S; exact (proj1 C1)|].
      split; [rewrite Z; exact (proj1 (proj2 C1))|]. split; [intros H; exact (ER (cr_s32 _ _ C1 H))|].
      split; [| exact D].
      intros B U. destruct (cr_bf _ _ C1) as (Ep & Ek & Eh).
      assert (B1 : GzBoundS.gz_bndU g1)
        by (unfold GzBoundS.gz_bndU, GzBoundS.gz_lowU, GzBoundS.gz_sum in *; rewrite Ep, Ek, Eh; exact B).
      assert (U1 : gz_u32 (gz_have g1)) by (rewrite Eh; exact U).
      destruct (BN B1 U1) as (Br & Ur & Sr). split; [exact Br|]. split; [exact Ur|].
      rewrite Sr. unfold GzBoundS.gz_sum. rewrite Ep, Ek, Eh. reflexivity.
    + split; [cbv beta; cbn [fst]; rewrite Z.eqb_refl; lia|].
      cbv beta iota. cbn [fst]. rewrite Z.eqb_refl. cbv iota.
      apply runLd_ret_nowf; [unfold ntz; cbn [fst]; rewrite Z.eqb_refl; lia | lia |].
      split; [exact W1|]. split; [exact P1|]. split; [exact (proj1 C1)|]. split; [exact (proj1 (proj2 C1))|].
      split; [exact (cr_s32 _ _ C1)|].
      split; [| right; split; [reflexivity | exact L1]].
      intros B U. destruct (cr_bf _ _ C1) as (Ep & Ek & Eh).
      unfold GzBoundS.gz_bndU, GzBoundS.gz_lowU, GzBoundS.gz_sum in *. cbn [snd]. rewrite Ep, Ek, Eh.
      split; [exact B|]. split; [exact U | reflexivity].
Qed.

 
Lemma zero_fine_gen_nowf : forall g, GzWriteRun.gz_wokw g -> 0 < gz_skip g ->
  GzRunNoWf.gz_runLd_nowf (fun r => if gz_size (snd r) =? 0 then 7 else 8) 8 ZHooksD.G0
    (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) (gz_blks g)
    (fun r kept => GzWriteRun.wrel g r kept
       /\ (GzBoundS.gz_bndU g -> gz_u32 (gz_have g) ->
             GzBoundS.gz_bndU (snd r) /\ gz_u32 (gz_have (snd r)) /\ GzBoundS.gz_sum (snd r) = GzBoundS.gz_sum g)).
Proof.
  intros g WW SKP. unfold gz_zero_m.
  destruct (Z.eq_dec (gz_size g) 0) as [SZ|NZ].
  - assert (E : (gz_size g =? 0) = true) by (apply Z.eqb_eq; exact SZ). rewrite E. cbv beta iota.
    eapply (runLd_bind_add_nowf (fun _ => 7) 7 (fun a b => (if gz_size (snd b) =? 0 then 7 else 8) - 7) 1);
      [lia | intros; cbv beta; lia | apply gz_runLd_of_runL_nowf; apply init_runL6_nowf; [exact WW | exact SZ] |].
    intros [r0 g1] kept (WR & RS & SK1 & PS1 & HV1). unfold GzWriteRun.wrel in WR. cbn [fst snd] in WR, RS, SK1, PS1, HV1.
    destruct WR as (W1 & P1 & S1 & ES1).
    assert (BN1 : GzBoundS.gz_bndU g -> gz_u32 (gz_have g) ->
                  GzBoundS.gz_bndU g1 /\ gz_u32 (gz_have g1) /\ GzBoundS.gz_sum g1 = GzBoundS.gz_sum g).
    { intros B U. unfold GzBoundS.gz_bndU, GzBoundS.gz_lowU, GzBoundS.gz_sum in *. rewrite PS1, SK1, HV1.
      split; [exact B|]. split; [exact U | reflexivity]. }
    destruct RS as [(R0 & SZ1)|(R0 & NZ1)]; subst r0.
    + cbv beta iota. replace (-1 =? -1) with true by reflexivity. cbv iota.
      apply runLd_ret_nowf; [cbn [snd]; rewrite SZ1, Z.eqb_refl; lia | lia |].
      split; [| exact BN1]. unfold GzWriteRun.wrel. cbn [snd]. split; [exact W1|]. split; [exact P1 | split; [exact S1 | exact ES1]].
    + cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
      eapply runLd_weaken_rel_nowf with (j := 1); [lia | | apply zero_rest_nowf; [exact W1 | exact NZ1 | exact P1]].
      intros r k' (W & P' & S & Z & ER & BN & _). cbv beta. split.
      * rewrite Z. destruct (gz_size g1 =? 0) eqn:E1; [apply Z.eqb_eq in E1; contradiction|]. pose proof (ntz_le1 r); lia.
      * split.
        -- unfold GzWriteRun.wrel. split; [exact W|]. split; [exact P'|]. split; [rewrite S; exact S1 | intros H; exact (ER (ES1 H))].
        -- intros B U. destruct (BN1 B U) as (B1 & U1 & S1'). destruct (BN B1 U1) as (Br & Ur & Sr).
           split; [exact Br|]. split; [exact Ur | rewrite Sr; exact S1'].
  - assert (E : (gz_size g =? 0) = false) by (apply Z.eqb_neq; exact NZ). rewrite E. cbv beta iota.
    eapply (runLd_bind_add_nowf (fun _ => 0) 0 (fun a b => if gz_size (snd b) =? 0 then 7 else 8) 8);
      [lia | intros; cbv beta; lia
      | apply runLd_ret_nowf with (R := fun a kept => a = (0, g) /\ kept = gz_blks g); [lia | lia | split; reflexivity] |].
    intros a kept (-> & ->). cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
    eapply runLd_weaken_rel_nowf with (j := 1); [lia | | apply zero_rest_nowf; [exact WW | exact NZ | apply Permutation_refl]].
    intros r k' (W & P' & S & Z & ER & BN & _). cbv beta. split.
    + pose proof (ntz_le1 r). destruct (gz_size (snd r) =? 0); lia.
    + split; [| exact BN]. unfold GzWriteRun.wrel. split; [exact W|]. split; [exact P' | split; [exact S | exact ER]].
Qed.

 
Theorem gz_zero_run_fine_nowf : GzRunNoWf.gz_zero_run_fine_stmt_nowf.
Proof.
  intros g WW SKP. eapply runLd_weaken_rel_nowf; [apply Z.le_refl | | exact (zero_fine_gen_nowf g WW SKP)].
  intros r kept (W & _). split; [lia | exact W].
Qed.

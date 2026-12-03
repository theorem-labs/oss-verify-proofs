(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From Stdlib Require Strings.String Strings.Ascii.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState SysStateBody GzErrorS GzRunS GzRunFacts GzPathS
  GzErrorRun StrError GzReadM GzReadFacts GzReadRun GzqS GzWriteRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateState Inflate InflateSync InflateArms InflateHead
  InflateHmBridge HarnessFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiInflHmWU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiInflHmU.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZInfKeep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiPRqb.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadCarS.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require GzHeader InflateIeqApi.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).

 
 

Lemma gz_runL_bindN : forall {A B} n1 j1 n2 j2 n j garb (m : GH -> SMG A) (k : A -> GH -> SMG B) own R1 R,
  n1 + n2 <= n -> j1 + j2 <= j -> 0 <= j2 ->
  GzRunFacts.gz_runL n1 j1 garb m own R1 -> (forall a kept, R1 a kept -> GzRunFacts.gz_runL n2 j2 garb (k a) kept R) ->
  GzRunFacts.gz_runL n j garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) own R.
Proof.
  intros A B n1 j1 n2 j2 n j garb m k own R1 R Hn Hj J2 H1 H2.
  eapply GzRunFacts.gz_runL_weaken; [exact Hn | exact Hj | intros a kp HR; exact HR |].
  exact (GzRunFacts.gz_runL_bind n1 j1 n2 j2 garb m k own R1 R J2 H1 H2).
Qed.

 
Lemma gz_runL_eqP : forall {A} n j garb (m : GH -> SMG A) own R (P : A -> Prop),
  GzRunFacts.gz_runL n j garb m own R ->
  (forall gh a gh', SysState.sys_wf (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') -> P a) ->
  GzRunFacts.gz_runL n j garb m own (fun a kept => R a kept /\ P a).
Proof.
  intros A n j garb m own R P H HP gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & N & Q & Pk & SW' & HR).
  exists a, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact EV|].
  split; [exact T|]. split; [exact N|]. split; [exact Q|]. split; [exact Pk|]. split; [exact SW'|].
  split; [exact HR | exact (HP gh a gh' SW E)].
Qed.

 
Lemma gz_runL_read_len : forall garb fd n own (R : Z * list Z -> list N -> Prop), 0 <= n ->
  (forall r, Z.of_nat (length (snd r)) <= n -> R r own) ->
  GzRunFacts.gz_runL 0 0 garb (fun hk => ZHooksS.gh_read hk fd n) own R.
Proof.
  intros garb fd n own R N0 HR gh SW. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_read]. unfold ZHooksS.sys_read_step.
  destruct (SysState.sys_read (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd n false) as [[[r e'] bs] s'] eqn:ER.
  pose proof (GzReadFacts.sys_read_len (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd n false N0) as LN.
  pose proof (SysStateBody.sys_read_wf (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd n false SW N0) as W.
  rewrite ER in LN, W.
  eexists _, _, []. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact I|].
  split; [reflexivity|]. split; [cbn; lia|]. split; [constructor|]. split; [cbn; lia|].
  split; [cbn [ZHooksS.gs_with ZHooksS.gs_sys]; exact W | exact (HR (r, bs) LN)].
Qed.

 
 

Lemma strerror_short : forall e, (length (StrError.strerror_m e) <= 40)%nat.
Proof.
  assert (FB : forallb (fun s => Nat.leb (length (String.list_ascii_of_string s)) 40) StrError.errmsg_strings = true)
    by (vm_compute; reflexivity).
  intros e. unfold StrError.strerror_m, StrError.bytes_of_string. rewrite length_map.
  destruct (Nat.lt_ge_cases (Z.to_nat (StrError.strerror_idx e)) (length StrError.errmsg_strings)) as [H|H].
  - pose proof (nth_In StrError.errmsg_strings String.EmptyString H) as HI.
    rewrite forallb_forall in FB. specialize (FB _ HI). apply Nat.leb_le in FB. exact FB.
  - rewrite nth_overflow by exact H. cbn. lia.
Qed.

Lemma req_ok_le : forall b r, 1 <= r <= 8388640 -> ZLiftFacts.req_okT (ZHooksD.ZA b r).
Proof. intros b r H. cbn [ZLiftFacts.req_okT]. exact H. Qed.

Lemma req_ok_msg : forall g s, GzPathS.gz_path_ok g -> (length s <= 40)%nat ->
  forall b, ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g s)).
Proof.
  intros g s HP HS b. apply req_ok_le. unfold gz_msg_size. unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in HP. lia.
Qed.

 
Lemma msgok_error_m : forall g err msg alloc, GzReadRun.gz_msgok (gz_error_m g err msg alloc).
Proof.
  intros g err msg alloc. destruct (GzErrorRun.gz_error_m_errmsg g err msg alloc) as (e & m & E & HM & _).
  rewrite E. unfold GzReadRun.gz_msgok. exact HM.
Qed.

Lemma error_m_fields : forall g err msg alloc,
  gz_self (gz_error_m g err msg alloc) = gz_self g /\ gz_in (gz_error_m g err msg alloc) = gz_in g.
Proof.
  intros g err msg alloc. destruct (GzErrorRun.gz_error_m_errmsg g err msg alloc) as (e & m & E & _ & _).
  rewrite E. split; reflexivity.
Qed.

 
Lemma blks_cong : forall g g', gz_self g' = gz_self g -> gz_path_blk g' = gz_path_blk g ->
  option_map fst (gz_in g') = option_map fst (gz_in g) -> option_map fst (gz_out g') = option_map fst (gz_out g) ->
  gz_msg g' = gz_msg g -> gz_strm g' = gz_strm g -> gz_blks g' = gz_blks g.
Proof.
  intros g g' S P I O M T. unfold gz_blks. rewrite S, P, M, T.
  destruct (gz_in g') as [[b x]|], (gz_in g) as [[b' x']|]; cbn in I; try discriminate; [injection I as ->|];
    destruct (gz_out g') as [[c y]|], (gz_out g) as [[c' y']|]; cbn in O; try discriminate;
    try (injection O as ->); reflexivity.
Qed.

 
 

Lemma gz_load_loop_runL : forall garb fuel fd len acc own, Z.of_nat (length acc) <= len ->
  GzRunFacts.gz_runL 0 0 garb (fun hk => GzReadM.gz_load_loop hk fuel fd len acc) own (fun _ kept => kept = own).
Proof.
  intros garb fuel. induction fuel as [|f IH]; intros fd len acc own HL; cbn [GzReadM.gz_load_loop]; cbv zeta.
  - apply GzRunFacts.gz_runL_ret; [lia | lia | reflexivity].
  - assert (G0 : 0 <= Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) by (unfold GzReadM.GZ_LOAD_MAX; lia).
    eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 0) (j2 := 0)
      (R1 := fun r kept => kept = own /\ Z.of_nat (length (snd r)) <= Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX);
      [lia | lia | lia | |].
    + apply gz_runL_read_len; [exact G0 | intros r Hr; split; [reflexivity | exact Hr]].
    + intros [ret bytes] kept E. cbv beta in E. destruct E as [-> HB]. cbn [snd] in HB. cbv beta iota.
      destruct (ret <=? 0); [apply GzRunFacts.gz_runL_ret; [lia | lia | reflexivity]|].
      destruct (Z.of_nat (length acc) + ret <? len); [|apply GzRunFacts.gz_runL_ret; [lia | lia | reflexivity]].
      apply IH. rewrite length_app, Nat2Z.inj_add. lia.
Qed.

 
Definition rload (g : gzst) (r : Z * list Z * gzst) (kept : list N) : Prop :=
  Permutation (gz_blks (snd r)) kept /\ GzReadRun.gz_msgok (snd r) /\ gz_self (snd r) = gz_self g /\ gz_in (snd r) = gz_in g.

Lemma gz_load_runL : forall garb g len own,
  0 <= len -> GzReadRun.gz_msgok g -> GzPathS.gz_path_ok g -> Permutation (gz_blks g) own ->
  GzRunFacts.gz_runL 1 1 garb (fun hk => GzReadM.gz_load_m strerr gzerr hk g len) own (rload g).
Proof.
  intros garb g len own L0 MO PO HP. unfold GzReadM.gz_load_m. cbv zeta.
  eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 1) (j2 := 1) (R1 := fun _ kept => kept = own);
    [lia | lia | lia | apply GzRunFacts.gz_runL_set_errno; reflexivity |].
  intros u kept E. cbv beta in E. subst kept.
  eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 1) (j2 := 1) (R1 := fun _ kept => kept = own);
    [lia | lia | lia | apply gz_load_loop_runL; cbn; lia |].
  intros [ret bytes] kept E. cbv beta in E. subst kept. cbv beta iota.
  destruct (ret <? 0).
  - eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 1) (j2 := 1) (R1 := fun _ kept => kept = own);
      [lia | lia | lia | apply GzRunFacts.gz_runL_errno; intros; reflexivity |].
    intros e kept E. cbv beta in E. subst kept.
    destruct (e =? SysState.EAGAIN); [destruct (negb (length bytes =? 0)%nat)|].
    + apply GzRunFacts.gz_runL_ret; [lia | lia |]. exact (conj HP (conj MO (conj eq_refl eq_refl))).
    + eapply gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0); [lia | lia | lia | |].
      * apply GzErrorRun.gz_error_runL; [exact MO | exact HP |].
        intros s Es b. injection Es as <-. apply req_ok_msg; [exact PO | apply strerror_short].
      * intros g2 kept E. cbv beta in E. destruct E as (P & alloc & ->).
        apply GzRunFacts.gz_runL_ret; [lia | lia |]. unfold rload. cbn [snd].
        destruct (error_m_fields (gz_set_again 1 (gz_set_again 0 g)) ZIface.Z_ERRNO (Some (StrError.strerror_m e)) alloc)
          as (S1 & I1).
        split; [exact P|]. split; [apply msgok_error_m|]. split; [rewrite S1; reflexivity | rewrite I1; reflexivity].
    + eapply gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0); [lia | lia | lia | |].
      * apply GzErrorRun.gz_error_runL; [exact MO | exact HP |].
        intros s Es b. injection Es as <-. apply req_ok_msg; [exact PO | apply strerror_short].
      * intros g2 kept E. cbv beta in E. destruct E as (P & alloc & ->).
        apply GzRunFacts.gz_runL_ret; [lia | lia |]. unfold rload. cbn [snd].
        destruct (error_m_fields (gz_set_again 0 g) ZIface.Z_ERRNO (Some (StrError.strerror_m e)) alloc) as (S1 & I1).
        split; [exact P|]. split; [apply msgok_error_m|]. split; [rewrite S1; reflexivity | rewrite I1; reflexivity].
  - destruct (ret =? 0); apply GzRunFacts.gz_runL_ret; try lia; exact (conj HP (conj MO (conj eq_refl eq_refl))).
Qed.

 
 

Definition rblk (g : gzst) (r : Z * gzst) (kept : list N) : Prop :=
  Permutation (gz_blks (snd r)) kept /\ GzReadRun.gz_msgok (snd r) /\ gz_self (snd r) = gz_self g.

Lemma gz_avail_blk_runL : forall garb g, GzReadRun.gz_rhinvE g -> 0 < gz_size g ->
  GzRunFacts.gz_runL 1 1 garb (fun hk => GzReadM.gz_avail_m strerr gzerr hk g) (gz_blks g) (rblk g).
Proof.
  intros garb g (RH & MO) S0. pose proof (GzReadM.gz_rhinv_path g RH) as PO.
  pose proof RH as (_ & _ & _ & _ & _ & AI & _). unfold GzReadM.gz_avail_m.
  destruct ((gz_err g =? Z_OK) || (gz_err g =? ZIface.Z_BUF_ERROR)); cbn [negb];
    [|apply GzRunFacts.gz_runL_ret; [lia | lia | exact (conj (Permutation_refl _) (conj MO eq_refl))]].
  destruct (gz_eof g =? 0); cbn [negb];
    [|apply GzRunFacts.gz_runL_ret; [lia | lia | exact (conj (Permutation_refl _) (conj MO eq_refl))]].
  destruct (gz_in g) as [[bi ii]|] eqn:EI;
    [|apply GzRunFacts.gz_runL_ret; [lia | lia | exact (conj (Permutation_refl _) (conj MO eq_refl))]].
  cbv zeta.
  eapply gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0); [lia | lia | lia | |].
  - apply gz_load_runL; [lia | exact MO | exact PO |].
    rewrite (blks_cong g (gz_set_in _ g)); [apply Permutation_refl | reflexivity | reflexivity | | reflexivity
                                            | reflexivity | reflexivity].
    cbn [gz_in gz_set_in]. rewrite EI. reflexivity.
  - intros [[rc bytes] g1] kept E. unfold rload in E. cbn [snd] in E. destruct E as (P & M & S & I).
    cbn [gz_in gz_self gz_set_in] in S, I. cbv beta iota zeta.
    destruct (rc =? -1); apply GzRunFacts.gz_runL_ret; try lia; unfold rblk; cbn [snd];
      (split; [rewrite (blks_cong g1); [exact P | reflexivity | reflexivity | cbn; rewrite I; reflexivity
                                         | reflexivity | reflexivity | reflexivity] |]);
      (split; [exact M | exact S]).
Qed.

Lemma gz_avail_run : GzReadRun.gz_avail_run_stmt.
Proof.
  unfold GzReadRun.gz_avail_run_stmt. intros g (RH & MO) S0.
  eapply GzRunFacts.gz_runL_weaken with (n := 1) (j := 1)
    (R := fun a kept => rblk g a kept /\ GzReadM.gz_rhinv (snd a)); [lia | lia | |].
  - intros [rc g'] kept ((P & M & S) & RH'). unfold GzReadRun.rrel, GzReadRun.rrelI, GzReadRun.gz_rhinvE.
    cbn [snd] in *. split; [split; [exact RH' | exact M]|]. split; [exact P | exact S].
  - apply gz_runL_eqP; [apply gz_avail_blk_runL; [exact (conj RH MO) | exact S0]|].
    intros gh [rc g'] gh' SW E. exact (proj2 (GzReadFacts.gz_avail_m_rhinv strerr ZHooksD.G0 g gh rc g' gh' RH S0 E)).
Qed.

 
 

 
Lemma gz_runL_noop : forall {A} garb (m : GH -> SMG A) own R,
  (forall gh, exists a, m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh) /\ R a own) ->
  GzRunFacts.gz_runL 0 0 garb m own R.
Proof.
  intros A garb m own R H gh SW. destruct (H gh) as (a & E & HR). exists a, gh, [].
  split; [exact E|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact I|].
  split; [reflexivity|]. split; [cbn; lia|]. split; [constructor|]. split; [cbn; lia|]. split; [exact SW | exact HR].
Qed.

 
Lemma ibw_reset : forall iv s z, ZiInflHmU.ibw (fst (fst (Inflate.inflateReset iv s z))) = ZiInflHmU.ibw s.
Proof.
  intros iv s z. unfold Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp.
  repeat (match goal with |- context [if ?b then _ else _] => destruct b end); destruct s; reflexivity.
Qed.

 
Lemma reset2_nowin : forall iv {St} (hooks : ZIface.zhooks St) s z wb (st : St), InflateState.is_window_blk s = None ->
  exists r, Inflate.inflateReset2 iv hooks s z wb st = Prog.MRet (r, st) /\ ZiInflHmU.ibw (fst (fst r)) = ZiInflHmU.ibw s.
Proof.
  intros iv St hooks s z wb st W. unfold Inflate.inflateReset2. rewrite W.
  repeat (cbv beta iota zeta; match goal with |- context [if ?b then _ else _] => destruct b end);
    cbv beta iota zeta; unfold ZIface.sbind, ZIface.sret; cbn [Prog.mbind];
    (eexists; split; [reflexivity|]); try reflexivity.
  all: rewrite ibw_reset; destruct s; reflexivity.
Qed.

 
Definition rinit (own : list N) (r : option InflateState.inflate_state * ZIface.ZRet) (kept : list N) : Prop :=
  match fst r with
  | None => Permutation kept own
  | Some st => kept = own ++ [InflateState.is_self_blk st] /\ InflateState.is_window_blk st = None
  end.

Lemma rem1_app_perm : forall b l, Permutation (GzRunS.gz_rem1 b (l ++ [b])) l.
Proof.
  intros b l. apply (Permutation_cons_inv (a := b)).
  eapply perm_trans; [apply Permutation_sym; apply GzRunFacts.gz_rem1_perm; apply in_or_app; right; left; reflexivity|].
  apply Permutation_sym, Permutation_cons_append.
Qed.

Lemma init2_runL : forall garb zc wb own,
  GzRunFacts.gz_runL 1 1 garb (fun hk => Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z hk) zc wb) own
    (rinit own).
Proof.
  intros garb zc wb own. unfold Inflate.inflateInit2_m. cbv zeta.
  eapply gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0)
    (R1 := fun r kept => match r with None => kept = own | Some (b, _) => kept = own ++ [b] end); [lia | lia | lia | |].
  - apply GzRunFacts.gz_runL_zalloc; [| reflexivity | intros t; reflexivity].
    intros b. apply req_ok_le. unfold ZHooksD.req_zc, InflateState.SIZEOF_inflate_state. vm_compute. split; discriminate.
  - intros [[b gf]|] kept E; cbv beta iota in E; subst kept.
    + eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 0) (j2 := 0)
        (R1 := fun r2 kept => kept = own ++ [b] /\ InflateState.is_self_blk (fst (fst r2)) = b
                             /\ InflateState.is_window_blk (fst (fst r2)) = None); [lia | lia | lia | |].
      * apply gz_runL_noop. intros gh. cbv beta.
        match goal with |- exists a, Inflate.inflateReset2 ?iv ?h ?s ?z ?w ?st = _ /\ _ =>
          destruct (reset2_nowin iv h s z w st eq_refl) as (r & E & IB) end.
        exists r. split; [exact E|]. unfold ZiInflHmU.ibw in IB. injection IB as Hs Hw _.
        split; [reflexivity|]. split; [rewrite Hs; reflexivity | rewrite Hw; reflexivity].
      * intros [[s1 z1] ret] kept E. cbv beta in E. destruct E as (-> & Hs & Hw). cbn [fst] in Hs, Hw. cbv beta iota.
        destruct (negb (ret =? ZIface.Z_OK)).
        -- eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 0) (j2 := 0)
             (R1 := fun _ kept => kept = GzRunS.gz_rem1 b (own ++ [b])); [lia | lia | lia | |].
           ++ apply GzRunFacts.gz_runL_zfree; [apply in_or_app; right; left; reflexivity | reflexivity].
           ++ intros u kept E. cbv beta in E. subst kept. apply GzRunFacts.gz_runL_ret; [lia | lia |].
              cbn [rinit fst]. apply rem1_app_perm.
        -- apply GzRunFacts.gz_runL_ret; [lia | lia |]. cbn [rinit fst]. split; [rewrite Hs; reflexivity | exact Hw].
    + apply GzRunFacts.gz_runL_ret; [lia | lia |]. cbn [rinit fst]. apply Permutation_refl.
Qed.

 
Definition rresetH (st : InflateState.inflate_state) (own : list N) (r : InflateState.inflate_state * ZIface.zstrm * Z)
    (kept : list N) : Prop :=
  InflateState.is_self_blk (fst (fst r)) = InflateState.is_self_blk st
  /\ ((InflateState.is_window_blk (fst (fst r)) = InflateState.is_window_blk st /\ kept = own)
      \/ (exists b, InflateState.is_window_blk st = Some b /\ InflateState.is_window_blk (fst (fst r)) = None
                    /\ kept = GzRunS.gz_rem1 b own)).

Lemma resetH_runL : forall garb st z own, (forall b, InflateState.is_window_blk st = Some b -> In b own) ->
  GzRunFacts.gz_runL 0 0 garb (fun hk => InflateSync.inflateResetH_m (ZHooksS.gh_z hk) st z) own (rresetH st own).
Proof.
  intros garb st z own HW. unfold InflateSync.inflateResetH_m, InflateSync.inflateResetH.
  destruct (Inflate.inflateStateCheck st).
  { apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity | left; split; reflexivity]. }
  eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 0) (j2 := 0)
    (R1 := fun s' kept => InflateState.is_self_blk s' = InflateState.is_self_blk st
             /\ ((InflateState.is_window_blk s' = InflateState.is_window_blk st /\ kept = own)
                 \/ (exists b, InflateState.is_window_blk st = Some b /\ InflateState.is_window_blk s' = None
                               /\ kept = GzRunS.gz_rem1 b own))); [lia | lia | lia | |].
  - destruct (negb (InflateState.is_wbits st =? InflateState.is_reqbits st)).
    + eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 0) (j2 := 0)
        (R1 := fun s' kept => InflateState.is_self_blk s' = InflateState.is_self_blk st
                 /\ ((InflateState.is_window_blk s' = InflateState.is_window_blk st /\ kept = own)
                     \/ (exists b, InflateState.is_window_blk st = Some b /\ InflateState.is_window_blk s' = None
                                   /\ kept = GzRunS.gz_rem1 b own))); [lia | lia | lia | |].
      * destruct (InflateState.is_window_blk st) as [b|] eqn:EW.
        -- eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 0) (j2 := 0)
             (R1 := fun _ kept => kept = GzRunS.gz_rem1 b own); [lia | lia | lia | |].
           ++ apply GzRunFacts.gz_runL_zfree; [exact (HW b eq_refl) | reflexivity].
           ++ intros u kept E. cbv beta in E. subst kept. apply GzRunFacts.gz_runL_ret; [lia | lia |].
              split; [destruct st; reflexivity|]. right. exists b. split; [reflexivity|]. split; [destruct st; reflexivity | reflexivity].
        -- apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity | left; split; [exact EW | reflexivity]].
      * intros s' kept E. apply GzRunFacts.gz_runL_ret; [lia | lia |].
        destruct E as (S1 & W1). split; [destruct s'; exact S1|]. destruct s'; exact W1.
    + apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity | left; split; reflexivity].
  - intros s' kept (S1 & W1). cbv zeta. apply GzRunFacts.gz_runL_ret; [lia | lia |]. unfold rresetH.
    pose proof (ibw_reset InflateState.ivar_ref (InflateState.iset_wrap s' (InflateState.is_reqwrap s')) z) as IB.
    unfold ZiInflHmU.ibw in IB. injection IB as Hs Hw _.
    rewrite Hs, Hw. split; [destruct s'; exact S1 | destruct s'; exact W1].
Qed.

 
 



Definition ilt (g : gzst) : Prop :=
  GzReadRun.gz_msgok g /\ GzPathS.gz_path_ok g /\ 0 <= gz_avail_in g <= gz_size g /\ 8 <= gz_want g <= 65536
  /\ (gz_size g = 0 -> gz_in g = None /\ gz_out g = None /\ gz_strm g = GzNoStrm).

Lemma ilt_of_rhinvE : forall g, GzReadRun.gz_rhinvE g -> ilt g.
Proof.
  intros g (RH & MO). pose proof (GzReadM.gz_rhinv_path g RH) as PO.
  destruct RH as (_ & _ & B & _ & _ & AI & _ & _ & _ & _ & _ & _ & _ & W & _ & N0 & _).
  split; [exact MO|]. split; [exact PO|]. split; [exact AI|]. split; [exact W|].
  intros S0. destruct B as [(_ & I & O) | (Hp & _)]; [|lia]. split; [exact I|]. split; [exact O | exact (N0 S0)].
Qed.

 
Definition core_eq (g1 g : gzst) : Prop :=
  gz_self g1 = gz_self g /\ gz_path_blk g1 = gz_path_blk g /\ gz_path g1 = gz_path g /\ gz_size g1 = gz_size g
  /\ gz_want g1 = gz_want g /\ gz_in g1 = gz_in g /\ gz_out g1 = gz_out g /\ gz_strm g1 = gz_strm g
  /\ gz_avail_in g1 = gz_avail_in g /\ gz_next_in g1 = gz_next_in g /\ gz_have g1 = gz_have g /\ gz_next g1 = gz_next g
  /\ gz_how g1 = gz_how g /\ gz_direct g1 = gz_direct g /\ gz_junk g1 = gz_junk g.

Ltac core_refl := unfold core_eq; repeat (split; [reflexivity|]); reflexivity.

Lemma core_error_m : forall g1 g err msg alloc, core_eq g1 g -> core_eq (gz_error_m g1 err msg alloc) g.
Proof.
  intros g1 g err msg alloc C. destruct (GzErrorRun.gz_error_m_errmsg g1 err msg alloc) as (e & m & E & _ & _).
  rewrite E. exact C.
Qed.

Lemma gz_load_loop_runL2 : forall garb fuel fd len acc own, Z.of_nat (length acc) <= len ->
  GzRunFacts.gz_runL 0 0 garb (fun hk => GzReadM.gz_load_loop hk fuel fd len acc) own
    (fun r kept => kept = own /\ Z.of_nat (length (snd r)) <= len).
Proof.
  intros garb fuel. induction fuel as [|f IH]; intros fd len acc own HL; cbn [GzReadM.gz_load_loop]; cbv zeta.
  - apply GzRunFacts.gz_runL_ret; [lia | lia | split; [reflexivity | exact HL]].
  - assert (G0 : 0 <= Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) by (unfold GzReadM.GZ_LOAD_MAX; lia).
    eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 0) (j2 := 0)
      (R1 := fun r kept => kept = own /\ Z.of_nat (length (snd r)) <= Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX);
      [lia | lia | lia | |].
    + apply gz_runL_read_len; [exact G0 | intros r Hr; split; [reflexivity | exact Hr]].
    + intros [ret bytes] kept E. cbv beta in E. destruct E as [-> HB]. cbn [snd] in HB. cbv beta iota.
      destruct (ret <=? 0); [apply GzRunFacts.gz_runL_ret; [lia | lia | split; [reflexivity | exact HL]]|].
      destruct (Z.of_nat (length acc) + ret <? len).
      * apply IH. rewrite length_app, Nat2Z.inj_add. lia.
      * apply GzRunFacts.gz_runL_ret; [lia | lia | split; [reflexivity|]]. cbn [snd]. rewrite length_app, Nat2Z.inj_add. lia.
Qed.

Definition rload2 (g : gzst) (len : Z) (r : Z * list Z * gzst) (kept : list N) : Prop :=
  Permutation (gz_blks (snd r)) kept /\ GzReadRun.gz_msgok (snd r) /\ core_eq (snd r) g
  /\ Z.of_nat (length (snd (fst r))) <= len.

Lemma gz_load_runL2 : forall garb g len own,
  0 <= len -> GzReadRun.gz_msgok g -> GzPathS.gz_path_ok g -> Permutation (gz_blks g) own ->
  GzRunFacts.gz_runL 1 1 garb (fun hk => GzReadM.gz_load_m strerr gzerr hk g len) own (rload2 g len).
Proof.
  intros garb g len own L0 MO PO HP. unfold GzReadM.gz_load_m. cbv zeta.
  eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 1) (j2 := 1) (R1 := fun _ kept => kept = own);
    [lia | lia | lia | apply GzRunFacts.gz_runL_set_errno; reflexivity |].
  intros u kept E. cbv beta in E. subst kept.
  eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 1) (j2 := 1)
    (R1 := fun r kept => kept = own /\ Z.of_nat (length (snd r)) <= len);
    [lia | lia | lia | apply gz_load_loop_runL2; cbn; lia |].
  intros [ret bytes] kept E. cbv beta in E. destruct E as [-> HL]. cbn [snd] in HL. cbv beta iota.
  destruct (ret <? 0).
  - eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 1) (j2 := 1) (R1 := fun _ kept => kept = own);
      [lia | lia | lia | apply GzRunFacts.gz_runL_errno; intros; reflexivity |].
    intros e kept E. cbv beta in E. subst kept.
    destruct (e =? SysState.EAGAIN); [destruct (negb (length bytes =? 0)%nat)|].
    + apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [exact HP|]. split; [exact MO|]. split; [core_refl | exact HL].
    + eapply gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0); [lia | lia | lia | |].
      * apply GzErrorRun.gz_error_runL; [exact MO | exact HP |].
        intros s Es b. injection Es as <-. apply req_ok_msg; [exact PO | apply strerror_short].
      * intros g2 kept E. cbv beta in E. destruct E as (P & alloc & ->).
        apply GzRunFacts.gz_runL_ret; [lia | lia |]. unfold rload2. cbn [snd fst].
        split; [exact P|]. split; [apply msgok_error_m|]. split; [apply core_error_m; core_refl | exact HL].
    + eapply gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0); [lia | lia | lia | |].
      * apply GzErrorRun.gz_error_runL; [exact MO | exact HP |].
        intros s Es b. injection Es as <-. apply req_ok_msg; [exact PO | apply strerror_short].
      * intros g2 kept E. cbv beta in E. destruct E as (P & alloc & ->).
        apply GzRunFacts.gz_runL_ret; [lia | lia |]. unfold rload2. cbn [snd fst].
        split; [exact P|]. split; [apply msgok_error_m|]. split; [apply core_error_m; core_refl | exact HL].
  - destruct (ret =? 0); apply GzRunFacts.gz_runL_ret; try lia;
      (split; [exact HP|]); (split; [exact MO|]); (split; [core_refl | exact HL]).
Qed.

 
Definition ravail (g : gzst) (r : Z * gzst) (kept : list N) : Prop :=
  Permutation (gz_blks (snd r)) kept /\ ilt (snd r) /\ gz_self (snd r) = gz_self g /\ gz_size (snd r) = gz_size g
  /\ gz_out (snd r) = gz_out g /\ gz_strm (snd r) = gz_strm g /\ option_map fst (gz_in (snd r)) = option_map fst (gz_in g)
  /\ gz_have (snd r) = gz_have g /\ gz_how (snd r) = gz_how g /\ gz_direct (snd r) = gz_direct g
  /\ gz_junk (snd r) = gz_junk g /\ gz_path_blk (snd r) = gz_path_blk g.

Lemma gz_avail_runL2 : forall garb g, ilt g ->
  GzRunFacts.gz_runL 1 1 garb (fun hk => GzReadM.gz_avail_m strerr gzerr hk g) (gz_blks g) (ravail g).
Proof.
  intros garb g IL. pose proof IL as (MO & PO & AI & WN & Z0).
  assert (RF : ravail g (0, g) (gz_blks g) /\ ravail g (-1, g) (gz_blks g)).
  { split; (split; [apply Permutation_refl|]); (split; [exact IL|]); repeat (split; [reflexivity|]); reflexivity. }
  unfold GzReadM.gz_avail_m.
  destruct ((gz_err g =? Z_OK) || (gz_err g =? ZIface.Z_BUF_ERROR)); cbn [negb];
    [|apply GzRunFacts.gz_runL_ret; [lia | lia | exact (proj2 RF)]].
  destruct (gz_eof g =? 0); cbn [negb]; [|apply GzRunFacts.gz_runL_ret; [lia | lia | exact (proj1 RF)]].
  destruct (gz_in g) as [[bi ii]|] eqn:EI; [|apply GzRunFacts.gz_runL_ret; [lia | lia | exact (proj1 RF)]].
  assert (S0 : gz_size g <> 0) by (intros S0; destruct (Z0 S0) as (I0 & _); congruence).
  cbv zeta.
  eapply gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0); [lia | lia | lia | |].
  - apply gz_load_runL2; [lia | exact MO | exact PO |].
    rewrite (blks_cong g (gz_set_in _ g)); [apply Permutation_refl | reflexivity | reflexivity | | reflexivity
                                            | reflexivity | reflexivity].
    cbn [gz_in gz_set_in]. rewrite EI. reflexivity.
  - intros [[rc bytes] g1] kept E. unfold rload2 in E. cbn [snd fst] in E. destruct E as (P & M & C & L).
    destruct C as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15).
    cbn [gz_self gz_path_blk gz_path gz_size gz_want gz_in gz_out gz_strm gz_avail_in gz_next_in gz_have gz_next gz_how
         gz_direct gz_junk gz_set_in] in C1, C2, C3, C4, C5, C6, C7, C8, C9, C10, C11, C12, C13, C14, C15.
    cbv beta iota zeta.
    assert (PB : forall y, Permutation (gz_blks (gz_set_in (Some (bi, y)) g1)) kept).
    { intros y. rewrite (blks_cong g1); [exact P | reflexivity | reflexivity | cbn; rewrite C6; reflexivity
                                         | reflexivity | reflexivity | reflexivity]. }
    destruct (rc =? -1); apply GzRunFacts.gz_runL_ret; try lia; unfold ravail; cbn [snd].
    + split; [exact (PB _)|]. split.
      { split; [exact M|]. split; [unfold GzPathS.gz_path_ok in *; cbn; rewrite C3; exact PO|].
        split; [cbn; rewrite C9, C4; exact AI|]. split; [cbn; rewrite C5; exact WN|].
        intros S1. cbn in S1. rewrite C4 in S1. exfalso. exact (S0 S1). }
      cbn. rewrite C1, C4, C7, C8, C11, C13, C14, C15, C2, EI. repeat (split; [reflexivity|]); reflexivity.
    + split; [rewrite (blks_cong g1); [exact P | reflexivity | reflexivity | cbn; rewrite C6; reflexivity
                                          | reflexivity | reflexivity | reflexivity]|].
      split.
      { split; [exact M|]. split; [unfold GzPathS.gz_path_ok in *; cbn; rewrite C3; exact PO|].
        split; [cbn; rewrite C4; lia|]. split; [cbn; rewrite C5; exact WN|].
        intros S1. cbn in S1. rewrite C4 in S1. exfalso. exact (S0 S1). }
      cbn. rewrite C1, C4, C7, C8, C11, C13, C14, C15, C2, EI. repeat (split; [reflexivity|]); reflexivity.
Qed.

 
 



Definition rla (g : gzst) (r : bool * gzst) (kept : list N) : Prop :=
  Permutation (gz_blks (snd r)) kept /\ ilt (snd r) /\ gz_self (snd r) = gz_self g /\ gz_path_blk (snd r) = gz_path_blk g
  /\ gz_have (snd r) = gz_have g /\ gz_how (snd r) = gz_how g /\ gz_direct (snd r) = gz_direct g
  /\ gz_junk (snd r) = gz_junk g /\ (fst r = true -> 0 < gz_size (snd r)).

 
Lemma blks_add3 : forall g g' bi bo z st, gz_in g = None -> gz_out g = None -> gz_strm g = GzNoStrm ->
  gz_self g' = gz_self g -> gz_path_blk g' = gz_path_blk g -> gz_msg g' = gz_msg g ->
  option_map fst (gz_in g') = Some bi -> option_map fst (gz_out g') = Some bo -> gz_strm g' = GzInf z st ->
  InflateState.is_window_blk st = None ->
  Permutation (gz_blks g') (((gz_blks g ++ [bi]) ++ [bo]) ++ [InflateState.is_self_blk st]).
Proof.
  intros g g' bi bo z st I0 O0 N0 S P M Hi Ho T W. unfold gz_blks. rewrite I0, O0, N0, S, P, M, T.
  destruct (gz_in g') as [[b x]|]; cbn in Hi; [injection Hi as ->| discriminate].
  destruct (gz_out g') as [[c y]|]; cbn in Ho; [injection Ho as ->| discriminate].
  unfold gz_strm_blks, gz_inf_blks, gz_oblk. rewrite W. cbn.
  destruct (gz_msg g) as [|m s]; cbn; [apply Permutation_refl|].
  apply perm_skip, perm_skip. eapply perm_trans; [apply perm_skip, perm_swap | apply perm_swap].
Qed.

 
Lemma look_fail_runL : forall garb g0 own,
  GzReadRun.gz_msgok g0 -> GzPathS.gz_path_ok g0 -> Permutation (gz_blks g0) own -> gz_size g0 = 0 ->
  gz_avail_in g0 = 0 -> 8 <= gz_want g0 <= 65536 -> gz_in g0 = None -> gz_out g0 = None -> gz_strm g0 = GzNoStrm ->
  GzRunFacts.gz_runL 0 0 garb
    (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g0 Z_MEM_ERROR (Some GzqS.gz_oom_bytes)) (fun g2 => ZIface.sret (false, g2)))
    own (rla g0).
Proof.
  intros garb g0 own MO PO HP S0 A0 WN I0 O0 N0.
  eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 0) (j2 := 0); [lia | lia | lia | |].
  - apply GzWriteRunPf.gz_error_mem_runL; [exact MO | exact HP].
  - intros g2 kept E. cbv beta in E. destruct E as (P & ->).
    apply GzRunFacts.gz_runL_ret; [lia | lia |].
    destruct (GzErrorRun.gz_error_m_errmsg g0 Z_MEM_ERROR (Some GzqS.gz_oom_bytes) None) as (e & m & E2 & HM & _).
    pose proof (msgok_error_m g0 Z_MEM_ERROR (Some GzqS.gz_oom_bytes) None) as MO2.
    unfold rla. cbn [snd fst]. rewrite E2 in P, MO2 |- *.
    split; [exact P|]. split.
    { split; [exact MO2|]. split; [exact PO|]. cbn. rewrite S0, A0. split; [lia|]. split; [exact WN|].
      intros _. split; [exact I0|]. split; [exact O0 | exact N0]. }
    repeat (split; [reflexivity|]). intros H. discriminate H.
Qed.

Lemma gz_look_alloc_runL : forall garb g, ilt g ->
  GzRunFacts.gz_runL 3 3 garb (fun hk => GzReadM.gz_look_alloc gzerr hk g) (gz_blks g) (rla g).
Proof.
  intros garb g IL. pose proof IL as (MO & PO & AI & WN & Z0). unfold GzReadM.gz_look_alloc.
  destruct (gz_size g =? 0) eqn:ES; cbn [negb].
  2:{ apply GzRunFacts.gz_runL_ret; [lia | lia |]. apply Z.eqb_neq in ES.
      split; [apply Permutation_refl|]. split; [exact IL|]. repeat (split; [reflexivity|]). intros _. cbn. lia. }
  apply Z.eqb_eq in ES. destruct (Z0 ES) as (I0 & O0 & N0).
  assert (A0 : gz_avail_in g = 0) by lia.
  cbv zeta.
  assert (W2 : (2 * gz_want g) mod 4294967296 = 2 * gz_want g) by (apply Z.mod_small; lia).
  eapply gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 2) (j2 := 2)
    (R1 := fun r kept => match r with None => kept = gz_blks g | Some (bi, _) => kept = gz_blks g ++ [bi] end);
    [lia | lia | lia | |].
  { apply GzRunFacts.gz_runL_malloc; [intros b; apply req_ok_le; lia | reflexivity | intros t; reflexivity]. }
  intros ri K1 E1.
  eapply gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 1) (j2 := 1)
    (R1 := fun r kept => match r with None => kept = K1 | Some (bo, _) => kept = K1 ++ [bo] end); [lia | lia | lia | |].
  { apply GzRunFacts.gz_runL_malloc; [intros b; apply req_ok_le; rewrite W2; lia | reflexivity | intros t; reflexivity]. }
  intros ro K2 E2.
   
  assert (FT : forall own, Permutation (gz_blks g) own ->
             GzRunFacts.gz_runL 1 1 garb
               (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk (gz_set_out None (gz_set_in None g)) Z_MEM_ERROR
                                           (Some GzqS.gz_oom_bytes)) (fun g2 => ZIface.sret (false, g2))) own (rla g)).
  { intros own HP. eapply GzRunFacts.gz_runL_weaken with (n := 0) (j := 0) (R := rla (gz_set_out None (gz_set_in None g)));
      [lia | lia | intros a kp H; exact H |].
    apply look_fail_runL; try exact MO; try exact PO; try exact WN; try exact ES; try exact A0; try reflexivity; try exact N0.
    rewrite (blks_cong g); [exact HP | reflexivity | reflexivity | cbn; rewrite I0; reflexivity | cbn; rewrite O0; reflexivity
                            | reflexivity | reflexivity]. }
  destruct ri as [[bi fi]|]; destruct ro as [[bo fo]|]; cbv beta iota in E1, E2; subst K1 K2; cbv beta iota zeta.
  -  
    eapply gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0); [lia | lia | lia | apply init2_runL |].
    intros [ost zr] K3 E3. cbv beta iota. destruct ost as [st|]; unfold rinit in E3; cbn [fst] in E3.
    + destruct E3 as (-> & W). apply GzRunFacts.gz_runL_ret; [lia | lia |].
      unfold rla. cbn [snd fst]. split.
      { apply (blks_add3 g _ bi bo (ZIface.zr_strm zr) st I0 O0 N0); try reflexivity; exact W. }
      split.
      { split; [exact MO|]. split; [exact PO|]. cbn. split; [lia|]. split; [exact WN|]. intros S1. lia. }
      repeat (split; [reflexivity|]). intros _. cbn. lia.
    +  
      eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 0) (j2 := 0)
        (R1 := fun _ kept => kept = GzRunS.gz_rem1 bo K3); [lia | lia | lia | |].
      { apply GzRunFacts.gz_runL_free; [| reflexivity]. apply (Permutation_in bo (Permutation_sym E3)).
        apply in_or_app; right; left; reflexivity. }
      intros u K4 E4. cbv beta in E4. subst K4.
      eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 0) (j2 := 0)
        (R1 := fun _ kept => kept = GzRunS.gz_rem1 bi (GzRunS.gz_rem1 bo K3)); [lia | lia | lia | |].
      { apply GzRunFacts.gz_runL_free; [| reflexivity].
        apply (Permutation_in bi (Permutation_sym (perm_trans (GzRunFacts.gz_rem1_perm_cong bo _ _ E3)
                                                  (rem1_app_perm bo _)))).
        apply in_or_app; right; left; reflexivity. }
      intros u2 K5 E5. cbv beta in E5. subst K5.
      eapply GzRunFacts.gz_runL_weaken with (n := 0) (j := 0)
        (R := rla (gz_set_size 0 (gz_set_out None (gz_set_in None (gz_set_avail_in 0 (gz_set_next_in (GpAt 0)
                 (gz_set_size (gz_want g) (gz_set_out (Some (bo, GzReadM.init_bytes fo ((2 * gz_want g) mod 4294967296)))
                   (gz_set_in (Some (bi, GzReadM.init_bytes fi (gz_want g))) g)))))))));
        [lia | lia | intros a kp H; exact H |].
      apply look_fail_runL; try exact MO; try exact PO; try exact WN; try reflexivity; try exact N0.
      rewrite (blks_cong g); [| reflexivity | reflexivity | cbn; rewrite I0; reflexivity | cbn; rewrite O0; reflexivity
                               | reflexivity | reflexivity].
      apply Permutation_sym.
      eapply perm_trans; [apply GzRunFacts.gz_rem1_perm_cong;
                          eapply perm_trans; [apply GzRunFacts.gz_rem1_perm_cong; exact E3 | apply rem1_app_perm]|].
      apply rem1_app_perm.
  -  
    eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 1) (j2 := 1) (R1 := fun _ kept => kept = gz_blks g ++ [bi]);
      [lia | lia | lia | cbn [option_map GzReadM.gz_free_opt]; apply GzRunFacts.gz_runL_ret; [lia | lia | reflexivity] |].
    intros u K4 E4. cbv beta in E4. subst K4.
    eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 1) (j2 := 1)
      (R1 := fun _ kept => kept = GzRunS.gz_rem1 bi (gz_blks g ++ [bi])); [lia | lia | lia | |].
    { cbn [option_map GzReadM.gz_free_opt]. apply GzRunFacts.gz_runL_free; [apply in_or_app; right; left; reflexivity | reflexivity]. }
    intros u2 K5 E5. cbv beta in E5. subst K5. apply FT. apply Permutation_sym, rem1_app_perm.
  -  
    eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 1) (j2 := 1)
      (R1 := fun _ kept => kept = GzRunS.gz_rem1 bo (gz_blks g ++ [bo])); [lia | lia | lia | |].
    { cbn [option_map GzReadM.gz_free_opt]. apply GzRunFacts.gz_runL_free; [apply in_or_app; right; left; reflexivity | reflexivity]. }
    intros u K4 E4. cbv beta in E4. subst K4.
    eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 1) (j2 := 1)
      (R1 := fun _ kept => kept = GzRunS.gz_rem1 bo (gz_blks g ++ [bo])); [lia | lia | lia |
       cbn [option_map GzReadM.gz_free_opt]; apply GzRunFacts.gz_runL_ret; [lia | lia | reflexivity] |].
    intros u2 K5 E5. cbv beta in E5. subst K5. apply FT. apply Permutation_sym, rem1_app_perm.
  -  
    eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 1) (j2 := 1) (R1 := fun _ kept => kept = gz_blks g);
      [lia | lia | lia | cbn [option_map GzReadM.gz_free_opt]; apply GzRunFacts.gz_runL_ret; [lia | lia | reflexivity] |].
    intros u K4 E4. cbv beta in E4. subst K4.
    eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 1) (j2 := 1) (R1 := fun _ kept => kept = gz_blks g);
      [lia | lia | lia | cbn [option_map GzReadM.gz_free_opt]; apply GzRunFacts.gz_runL_ret; [lia | lia | reflexivity] |].
    intros u2 K5 E5. cbv beta in E5. subst K5. apply FT. apply Permutation_refl.
Qed.

 
Lemma gz_avail_runL2K : forall garb g K, ilt g -> Permutation (gz_blks g) K ->
  GzRunFacts.gz_runL 1 1 garb (fun hk => GzReadM.gz_avail_m strerr gzerr hk g) K (ravail g).
Proof.
  intros garb g K IL P. apply (GzRunFacts.gz_runL_perm 1 1 garb _ (gz_blks g) K (ravail g) P);
    [| apply gz_avail_runL2; exact IL].
  intros a k k' Pk (Pa & R). exact (conj (perm_trans Pa Pk) R).
Qed.

 
 

 
Definition blksP (g : gzst) : list N :=
  [gz_self g; gz_path_blk g]
  ++ match gz_in g with Some (b, _) => [b] | None => [] end
  ++ match gz_out g with Some (b, _) => [b] | None => [] end
  ++ match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end.

Lemma blks_split : forall g, gz_blks g = blksP g ++ gz_strm_blks (gz_strm g).
Proof. intros g. unfold gz_blks, blksP. rewrite <- !app_assoc. reflexivity. Qed.

Definition rreset (g : gzst) (r : gzst) (kept : list N) : Prop :=
  Permutation (gz_blks r) kept /\ exists s', r = gz_set_strm s' g.

Lemma gz_inf_reset_runL : forall garb g own, Permutation (gz_blks g) own ->
  GzRunFacts.gz_runL 0 0 garb (fun hk => GzReadM.gz_inf_reset hk g) own (rreset g).
Proof.
  intros garb g own HP. unfold GzReadM.gz_inf_reset.
  destruct (gz_strm g) as [|z ds|z st] eqn:ES.
  1,2: apply GzRunFacts.gz_runL_ret; [lia | lia |]; split; [exact HP | exists (gz_strm g); destruct g; reflexivity].
  assert (EB : gz_blks g = blksP g ++ InflateState.is_self_blk st :: gz_oblk (InflateState.is_window_blk st))
    by (rewrite blks_split, ES; reflexivity).
  eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 0) (j2 := 0); [lia | lia | lia | |].
  - apply resetH_runL. intros b EW. apply (Permutation_in b HP). rewrite EB, EW. apply in_or_app. right. right. left.
    reflexivity.
  - intros [[st' z'] rc] kept (S1 & HW). cbn [fst] in S1, HW. cbv beta iota.
    apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [| exists (GzInf z' st'); reflexivity].
    rewrite (blks_split (gz_set_strm _ g)). cbn [gz_strm gz_set_strm gz_strm_blks]. unfold gz_inf_blks. rewrite S1.
    change (blksP (gz_set_strm (GzInf z' st') g)) with (blksP g).
    destruct HW as [(W1 & ->) | (b & EW & W1 & ->)].
    + rewrite W1. rewrite <- EB. exact HP.
    + rewrite W1. cbn [gz_oblk]. rewrite EW in EB. cbn [gz_oblk] in EB. rewrite EB in HP.
      replace (blksP g ++ [InflateState.is_self_blk st; b]) with ((blksP g ++ [InflateState.is_self_blk st]) ++ [b]) in HP
        by (rewrite <- app_assoc; reflexivity).
      apply Permutation_sym.
      eapply perm_trans; [apply GzRunFacts.gz_rem1_perm_cong; exact (Permutation_sym HP) | apply rem1_app_perm].
Qed.

 
Definition rlook (g : gzst) (r : Z * gzst) (kept : list N) : Prop :=
  Permutation (gz_blks (snd r)) kept /\ gz_self (snd r) = gz_self g /\ ilt (snd r).

 
Lemma look_commit_runL : forall garb n (F : gzst -> gzst) g g2 K, 0 <= n ->
  (forall x, gz_blks (F x) = gz_blks x) -> (forall x, gz_self (F x) = gz_self x) -> (forall x, ilt x -> ilt (F x)) ->
  Permutation (gz_blks g2) K -> gz_self g2 = gz_self g -> ilt g2 -> 0 < gz_size g2 ->
  GzRunFacts.gz_runL n n garb (fun hk => ZIface.sbind (GzReadM.gz_inf_reset hk g2) (fun g3 => ZIface.sret (0, F g3))) K
    (rlook g).
Proof.
  intros garb n F g g2 K N0 FB FS FI P2 S2 IL2 SZ.
  eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := n) (j2 := n); [lia | lia | lia | apply gz_inf_reset_runL; exact P2 |].
  intros g3 K3 (P3 & s' & ->). apply GzRunFacts.gz_runL_ret; [lia | lia |]. unfold rlook. cbn [snd].
  split; [rewrite FB; exact P3|]. split; [rewrite FS; exact S2|]. apply FI.
  destruct IL2 as (M & Pa & A & W & _). split; [exact M|]. split; [exact Pa|]. split; [exact A|]. split; [exact W|].
  intros S0. cbn in S0. lia.
Qed.

Lemma gz_look_runL2 : forall garb g, ilt g ->
  GzRunFacts.gz_runL 4 4 garb (fun hk => GzReadM.gz_look_m strerr gzerr hk g) (gz_blks g) (rlook g).
Proof.
  intros garb g IL. unfold GzReadM.gz_look_m.
  eapply gz_runL_bindN with (n1 := 3) (j1 := 3) (n2 := 1) (j2 := 1); [lia | lia | lia | apply gz_look_alloc_runL; exact IL |].
  intros [ok g1] K1 E1. destruct E1 as (P1 & IL1 & S1 & PB1 & H1 & HW1 & D1 & J1 & SZ1). cbn [fst snd] in *.
  cbv beta iota zeta.
  destruct ok; cbn [negb]; [| apply GzRunFacts.gz_runL_ret; [lia | lia | exact (conj P1 (conj S1 IL1))]].
  specialize (SZ1 eq_refl).
  assert (FI3 : forall (F : gzst -> gzst), (forall x, gz_msg (F x) = gz_msg x) -> (forall x, gz_err (F x) = gz_err x) ->
                (forall x, gz_path (F x) = gz_path x) -> (forall x, gz_avail_in (F x) = gz_avail_in x) ->
                (forall x, gz_size (F x) = gz_size x) -> (forall x, gz_want (F x) = gz_want x) ->
                (forall x, gz_in (F x) = gz_in x) -> (forall x, gz_out (F x) = gz_out x) -> (forall x, gz_strm (F x) = gz_strm x) ->
                forall x, ilt x -> ilt (F x)).
  { intros F Fm Fe Fp Fa Fs Fw Fi Fo Ft x (M & Pa & A & W & Z0). unfold ilt, GzReadRun.gz_msgok, GzPathS.gz_path_ok in *.
    rewrite Fm, Fe, Fp, Fa, Fs, Fw, Fi, Fo, Ft. exact (conj M (conj Pa (conj A (conj W Z0)))). }
  destruct ((gz_direct g1 =? -1) || (gz_junk g1 =? 0)).
  - destruct ((gz_junk g1 =? 0) && (gz_avail_in g1 =? 0)).
    + eapply gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0); [lia | lia | lia | apply gz_avail_runL2K; [exact IL1 | exact P1] |].
      intros [rc g2] K2 E2. destruct E2 as (P2 & IL2 & S2 & Z2 & _). cbn [fst snd] in *. cbv beta iota.
      destruct (rc =? -1); [apply GzRunFacts.gz_runL_ret; [lia | lia | exact (conj P2 (conj (eq_trans S2 S1) IL2))]|].
      destruct (gz_avail_in g2 =? 0); [apply GzRunFacts.gz_runL_ret; [lia | lia | exact (conj P2 (conj (eq_trans S2 S1) IL2))]|].
      apply look_commit_runL; try lia; try (intros x; reflexivity); try exact P2; try exact (eq_trans S2 S1); try exact IL2.
      apply FI3; intros x; reflexivity.
    + apply look_commit_runL; try lia; try (intros x; reflexivity); try exact P1; try exact S1; try exact IL1.
      apply FI3; intros x; reflexivity.
  - eapply gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0); [lia | lia | lia | apply gz_avail_runL2K; [exact IL1 | exact P1] |].
    intros [rc g2] K2 E2. destruct E2 as (P2 & IL2 & S2 & Z2 & O2 & _). cbn [fst snd] in *. cbv beta iota.
    destruct (rc =? -1); [apply GzRunFacts.gz_runL_ret; [lia | lia | exact (conj P2 (conj (eq_trans S2 S1) IL2))]|].
    destruct ((gz_avail_in g2 =? 0) || (negb (gz_again g2 =? 0) && (gz_avail_in g2 <? 4)));
      [apply GzRunFacts.gz_runL_ret; [lia | lia | exact (conj P2 (conj (eq_trans S2 S1) IL2))]|].
    destruct ((3 <? gz_avail_in g2) && GzReadM.gz_magic4 (GzReadM.gz_in_bytes g2)).
    + apply look_commit_runL; try lia; try (intros x; reflexivity); try exact P2; try exact (eq_trans S2 S1); try exact IL2.
      apply FI3; intros x; reflexivity.
    + apply GzRunFacts.gz_runL_ret; [lia | lia |]. unfold rlook. cbn [snd].
      destruct (gz_out g2) as [[bo oo]|] eqn:EO.
      * split; [rewrite (blks_cong g2); [exact P2 | reflexivity | reflexivity | reflexivity | cbn; rewrite EO; reflexivity
                                          | reflexivity | reflexivity]|].
        split; [exact (eq_trans S2 S1)|].
        destruct IL2 as (M & Pa & A & W & _). split; [exact M|]. split; [exact Pa|]. cbn. split; [lia|]. split; [exact W|].
        intros S0. lia.
      * split; [rewrite (blks_cong g2); [exact P2 | reflexivity | reflexivity | reflexivity | cbn; rewrite EO; reflexivity
                                          | reflexivity | reflexivity]|].
        split; [exact (eq_trans S2 S1)|].
        destruct IL2 as (M & Pa & A & W & _). split; [exact M|]. split; [exact Pa|]. cbn. split; [lia|]. split; [exact W|].
        intros S0. lia.
Qed.

 
Lemma gz_look_runB : GzReadRun.gz_look_runB_stmt.
Proof.
  unfold GzReadRun.gz_look_runB_stmt. intros g ((RH & H0) & MO). unfold GzReadFuel.rd_look.
  eapply GzRunFacts.gz_runL_weaken with (n := 4) (j := 4) (R := rlook g); [lia | lia | |].
  - intros r kept (P & S & IL). unfold GzReadRun.rrelB. split; [exact P|]. split; [exact S | exact (proj1 IL)].
  - apply gz_look_runL2. apply ilt_of_rhinvE. exact (conj RH MO).
Qed.



Definition wbr (s : InflateState.inflate_state) : Z * Z := (InflateState.is_wbits s, InflateState.is_reqbits s).

Lemma wbr_restore : forall w, wbr (InflateState.w_s (InflateState.RESTORE w)) = wbr (InflateState.w_s w).
Proof. intros [s c r]. destruct s; reflexivity. Qed.

Lemma wbr_went : forall s zc, wbr (InflateState.w_s (InflateHmBridge.went s zc)) = wbr s.
Proof.
  intros s zc. unfold InflateHmBridge.went. cbv zeta.
  match goal with |- context [if ?b then _ else _] => destruct b end; destruct s; reflexivity.
Qed.

Lemma wbr_len : forall s l, wbr (InflateState.iset_length s l) = wbr s.
Proof. intros s l. destruct s; reflexivity. Qed.
Lemma wbr_mode : forall s v, wbr (InflateState.iset_mode s v) = wbr s.
Proof. intros s v. destruct s; reflexivity. Qed.

Lemma wbr_srel : forall w1 w2, InflateHmBridge.srel w1 w2 -> wbr (InflateState.w_s w1) = wbr (InflateState.w_s w2).
Proof.
  intros w1 w2 [->|(l & -> & _)]; [reflexivity|]. unfold InflateHmBridge.wl. cbn [InflateState.w_s]. apply wbr_len.
Qed.

Lemma wbr_lv_pre : forall w, wbr (fst (InflateHmBridge.lv_pre w)) = wbr (InflateState.w_s w).
Proof.
  intros w. rewrite <- (wbr_restore w). unfold InflateHmBridge.lv_pre. cbv zeta.
  match goal with |- context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end;
    cbv beta iota delta [fst snd]; destruct (InflateState.w_s (InflateState.RESTORE w)); reflexivity.
Qed.

Lemma wbr_uw_core : forall s src e cp, wbr (HarnessFacts.uw_core s src e cp) = wbr s.
Proof.
  intros s src e cp. unfold HarnessFacts.uw_core. cbv zeta.
  repeat (match goal with |- context [if ?b then _ else _] =>
            lazymatch b with context [if _ then _ else _] => fail | _ => destruct b end end; cbv beta iota).
  all: destruct s; reflexivity.
Qed.

Lemma wbr_uw_fresh : forall s b g, wbr (HarnessFacts.uw_fresh s b g) = wbr s.
Proof. intros s b g. unfold HarnessFacts.uw_fresh. destruct s; reflexivity. Qed.

Lemma wbr_lv_fin : forall fl w a,
  wbr (fst (InflateHmBridge.lv_fin fl w (InflateHmBridge.lv_so fl w a))) = wbr (InflateState.w_s w).
Proof.
  intros fl w a. unfold InflateHmBridge.lv_fin, InflateHmBridge.lv_so.
  destruct (InflateHmBridge.lv_need fl w);
    [destruct (InflateState.is_window_blk (fst (InflateHmBridge.lv_pre w))); [| destruct a as [[b g]|]] |];
    cbn [fst]; rewrite ?wbr_uw_core, ?wbr_uw_fresh, ?wbr_mode; apply wbr_lv_pre.
Qed.

 
Lemma wbr_loop : forall iv fl w, (InflateState.is_wbits (InflateState.w_s w) =? 0) = false ->
  wbr (InflateState.w_s (snd (InflateArms.inf_loop iv fl w))) = wbr (InflateState.w_s w).
Proof.
  intros iv fl w NZ. destruct (ZInfKeep.inf_loop_keepsB iv fl w NZ) as [K _].
  unfold wbr. rewrite (ZInfKeep.ibk_wbits _ _ K), (ZiPRqb.inf_loop_keep_rqb iv fl w). reflexivity.
Qed.

Lemma gz_inflate_hm_wbits : GzReadCarS.gz_inflate_hm_wbits_stmt.
Proof.
  unfold GzReadCarS.gz_inflate_hm_wbits_stmt.
  intros St hooks st zc fl hd g st' zr hd' g' NZ H.
  assert (WB : wbr st' = wbr st).
  { destruct (Inflate.inflateStateCheck st) eqn:C.
    - unfold InflateHead.inflate_hm in H. rewrite C in H. unfold ZIface.sret in H.
      injection H as E _ _ _. subst st'. reflexivity.
    - rewrite (InflateHmBridge.inflate_hm_went InflateState.ivar_16 hooks st zc fl hd C) in H.
      assert (NZ0 : (InflateState.is_wbits (InflateState.w_s (InflateHmBridge.went st zc)) =? 0) = false).
      { pose proof (wbr_went st zc) as E. unfold wbr in E. injection E as E1 _. rewrite E1. apply Z.eqb_neq. exact NZ. }
      pose proof (InflateHmBridge.hsim_loop InflateState.ivar_16 fl (InflateHmBridge.went st zc)
                    (InflateHmBridge.went st zc) hd (InflateHmBridge.srel_refl _)) as LR.
      pose proof (wbr_loop InflateState.ivar_16 fl (InflateHmBridge.went st zc) NZ0) as WL.
      rewrite wbr_went in WL.
      revert H LR WL.
      destruct (InflateHead.inf_loop_h InflateState.ivar_16 fl (InflateHmBridge.went st zc, hd)) as [stop1 [wh hd1]].
      destruct (InflateArms.inf_loop InflateState.ivar_16 fl (InflateHmBridge.went st zc)) as [stop2 wp].
      intros H [_ S] WL. cbn [fst snd] in S, WL. cbv beta iota in H.
      rewrite <- WL, <- (wbr_srel _ _ S).
      destruct stop1 as [|rc].
      + unfold ZIface.sbind in H.
        destruct (InflateHead.inf_leave_h hooks fl wh g) as [[x g1]| | |] eqn:EL; cbn [Prog.mbind] in H; try discriminate H.
        unfold ZIface.sret in H. injection H as Ex _ _. subst x.
        destruct (InflateHmBridge.inf_leave_h_ret hooks fl wh g _ g1 EL) as [a Ea].
        pose proof (wbr_lv_fin fl wh a) as F. rewrite <- Ea in F. exact F.
      + unfold ZIface.sret in H. injection H as E _ _ _. subst st'. reflexivity. }
  unfold wbr in WB. injection WB as E1 E2. split; assumption.
Qed.

 
Lemma gz_inflate_hm_wq : GzReadCarS.gz_inflate_hm_wq_stmt.
Proof.
  unfold GzReadCarS.gz_inflate_hm_wq_stmt, GzReadCarS.wq.
  intros St hooks st inp left z g st' zr hd' g' (E & NZ) H.
  assert (NZw : InflateState.is_wbits st <> 0) by (rewrite E; exact NZ).
  destruct (gz_inflate_hm_wbits St hooks st _ _ _ g st' zr hd' g' NZw H) as [W R].
  rewrite W, R. split; [exact E | exact NZ].
Qed.

 
Lemma wbr_inflateReset : forall iv s z, wbr (fst (fst (Inflate.inflateReset iv s z))) = wbr s.
Proof.
  intros iv s z. unfold Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp.
  destruct (Inflate.inflateStateCheck s); [reflexivity|]. cbv zeta.
  repeat (match goal with |- context [if ?b then _ else _] => destruct b end); destruct s; reflexivity.
Qed.

Lemma wbr_wrap : forall s v, wbr (InflateState.iset_wrap s v) = wbr s.
Proof. intros s v. destruct s; reflexivity. Qed.

 
Lemma gz_resetH_wq : GzReadCarS.gz_resetH_wq_stmt.
Proof.
  unfold GzReadCarS.gz_resetH_wq_stmt, GzReadCarS.wq.
  intros St hooks st z g st' z' rc g' (E & NZ) H.
  assert (WB : wbr st' = wbr st).
  { unfold InflateSync.inflateResetH_m in H.
    destruct (Inflate.inflateStateCheck st) eqn:C.
    - unfold InflateSync.inflateResetH in H. rewrite C in H. unfold ZIface.sret in H.
      injection H as Es _ _ _. subst st'. reflexivity.
    - rewrite (InflateSync.inflateResetH_noop InflateState.ivar_ref hooks st z C E) in H.
      unfold ZIface.sret in H. injection H as ER _.
      pose proof (wbr_inflateReset InflateState.ivar_ref (InflateState.iset_wrap st (InflateState.is_reqwrap st)) z) as W.
      rewrite ER in W. cbn [fst] in W. rewrite W. apply wbr_wrap. }
  unfold wbr in WB. injection WB as E1 E2. rewrite E1, E2. split; [exact E | exact NZ].
Qed.



Lemma reset2_31 : forall St (hooks : ZIface.zhooks St) s z g x g',
  Inflate.inflateStateCheck s = false -> InflateState.is_window_blk s = None ->
  Inflate.inflateReset2 InflateState.ivar_16 hooks s z 31 g = Prog.MRet (x, g') ->
  x = Inflate.inflateReset InflateState.ivar_16
        (InflateState.iset_reqbits (InflateState.iset_wbits
           (InflateState.iset_reqwrap (InflateState.iset_wrap s 6) 6) 15) 15) z.
Proof.
  intros St hooks s z g x g' C W H. unfold Inflate.inflateReset2 in H. cbv beta in H. rewrite C in H.
  rewrite W in H. cbn -[Inflate.inflateReset] in H.
  change (Z.land 31 15) with 15 in H. change (Z.shiftr 31 4 + 5) with 6 in H.
  change (negb (15 =? 0) && ((15 <? 8) || (15 <? 15))) with false in H.
  cbv beta iota in H. unfold ZIface.sbind, ZIface.sret in H. cbn [Prog.mbind] in H.
  injection H as E _. symmetry. exact E.
Qed.



Lemma init2_inv : forall St (hooks : ZIface.zhooks St) zc wb g st zr g',
  Inflate.inflateInit2_m InflateState.ivar_16 hooks zc wb g = Prog.MRet ((Some st, zr), g') ->
  exists b (gb : Z -> Z) g1 z2 g2,
    Inflate.inflateReset2 InflateState.ivar_16 hooks
      (InflateState.iset_mode (InflateState.iset_window (InflateState.iset_window_blk
         (InflateState.is_of_oracle (InflateState.iv_lay InflateState.ivar_16) (fun _ : Z => 0) b) None)
         (ZIface.arr_make 0 0)) InflateState.HEAD)
      (ZIface.zs_set_msg ZIface.MSG_NULL (ZIface.zc_strm zc)) wb g1 = Prog.MRet ((st, z2, ZIface.Z_OK), g2).
Proof.
  intros St hooks zc wb g st zr g' H.
  unfold Inflate.inflateInit2_m in H. unfold ZIface.sbind in H.
  match type of H with context [ZIface.zalloc hooks ?a ?c g] =>
    destruct (ZIface.zalloc hooks a c g) as [[r g1]| | |] eqn:EZ end;
    cbn [Prog.mbind] in H; try discriminate H.
  destruct r as [[b gb]|].
  2: { unfold ZIface.sret in H. injection H as E1 _ _. discriminate E1. }
  cbv beta iota zeta delta [fst snd] in H.
  match type of H with context [Inflate.inflateReset2 ?iv hooks ?s ?zz wb g1] =>
    destruct (Inflate.inflateReset2 iv hooks s zz wb g1) as [[[[s2 z2] r2] g2]| | |] eqn:E2 end;
    cbn [Prog.mbind] in H; try discriminate H.
  cbv beta iota in H.
  destruct (negb (r2 =? ZIface.Z_OK)) eqn:R.
  - unfold ZIface.sbind, ZIface.sret in H.
    match type of H with context [ZIface.zfree hooks ?bb ?gg] =>
      destruct (ZIface.zfree hooks bb gg) as [[u g3]| | |] end; cbn [Prog.mbind] in H; discriminate H.
  - unfold ZIface.sret in H. injection H as Es _ _. subst s2.
    apply negb_false_iff, Z.eqb_eq in R. subst r2.
    exists b, gb, g1, z2, g2. exact E2.
Qed.

Lemma gz_init2_wq : GzReadCarS.gz_init2_wq_stmt.
Proof.
  unfold GzReadCarS.gz_init2_wq_stmt, GzReadCarS.wq.
  intros St hooks z g st zr g' H.
  destruct (init2_inv St hooks _ 31 g st zr g' H) as (b & gb & g1 & z2 & g2 & E2).
  set (s0 := InflateState.iset_mode (InflateState.iset_window (InflateState.iset_window_blk
         (InflateState.is_of_oracle (InflateState.iv_lay InflateState.ivar_16) (fun _ : Z => 0) b) None)
         (ZIface.arr_make 0 0)) InflateState.HEAD) in E2.
  assert (C0 : Inflate.inflateStateCheck s0 = false) by (unfold s0; reflexivity).
  assert (W0 : InflateState.is_window_blk s0 = None) by (unfold s0; reflexivity).
  clearbody s0.
  pose proof (reset2_31 St hooks s0 _ g1 _ g2 C0 W0 E2) as Ex.
  pose proof (f_equal (fun t => wbr (fst (fst t))) Ex) as W. cbv beta in W.
  rewrite wbr_inflateReset in W. cbn [fst] in W.
  assert (W15 : wbr (InflateState.iset_reqbits (InflateState.iset_wbits
            (InflateState.iset_reqwrap (InflateState.iset_wrap s0 6) 6) 15) 15) = (15, 15)) by reflexivity.
  rewrite W15 in W. unfold wbr in W. injection W as E1 E2'. rewrite E1, E2'. split; [reflexivity | discriminate].
Qed.



Definition sw (s : InflateState.inflate_state) : N * option N := (InflateState.is_self_blk s, InflateState.is_window_blk s).

Definition rhm (st : InflateState.inflate_state) (own : list N)
    (x : InflateState.inflate_state * ZIface.ZRet * GzHeader.gz_header) (kept : list N) : Prop :=
  InflateState.is_self_blk (fst (fst x)) = InflateState.is_self_blk st
  /\ ((InflateState.is_window_blk (fst (fst x)) = InflateState.is_window_blk st /\ kept = own)
      \/ (InflateState.is_window_blk st = None
          /\ exists b, InflateState.is_window_blk (fst (fst x)) = Some b /\ kept = own ++ [b])).

 
Lemma sw_split2 : forall s t, sw s = sw t ->
  InflateState.is_self_blk s = InflateState.is_self_blk t /\ InflateState.is_window_blk s = InflateState.is_window_blk t.
Proof. intros s t H. exact (conj (f_equal fst H) (f_equal snd H)). Qed.
Lemma sw_split : forall s a b, sw s = (a, b) -> InflateState.is_self_blk s = a /\ InflateState.is_window_blk s = b.
Proof. intros s a b H. exact (conj (f_equal fst H) (f_equal snd H)). Qed.

Lemma sw_ibw : forall s t, ZiInflHmU.ibw s = ZiInflHmU.ibw t -> sw s = sw t.
Proof. intros s t E. unfold ZiInflHmU.ibw in E. injection E as E1 E2 _. unfold sw. rewrite E1, E2. reflexivity. Qed.
Lemma sw_len : forall s l, sw (InflateState.iset_length s l) = sw s.
Proof. intros s l. destruct s; reflexivity. Qed.
Lemma sw_mode : forall s v, sw (InflateState.iset_mode s v) = sw s.
Proof. intros s v. destruct s; reflexivity. Qed.
Lemma sw_srel : forall w1 w2, InflateHmBridge.srel w1 w2 -> sw (InflateState.w_s w1) = sw (InflateState.w_s w2).
Proof.
  intros w1 w2 [->|(l & -> & _)]; [reflexivity|]. unfold InflateHmBridge.wl. cbn [InflateState.w_s]. apply sw_len.
Qed.
Lemma sw_lv_pre : forall w, sw (fst (InflateHmBridge.lv_pre w)) = sw (InflateState.w_s w).
Proof.
  intros w. rewrite <- (sw_ibw _ _ (ZiInflHmU.ibw_restore w)). unfold InflateHmBridge.lv_pre. cbv zeta.
  match goal with |- context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end;
    cbv beta iota delta [fst snd]; destruct (InflateState.w_s (InflateState.RESTORE w)); reflexivity.
Qed.
Lemma sw_uw_core : forall s src e cp, sw (HarnessFacts.uw_core s src e cp) = sw s.
Proof. intros s src e cp. apply sw_ibw. apply ZiInflHmU.ibw_uw_core. Qed.
Lemma sw_uw_fresh : forall s b g,
  sw (HarnessFacts.uw_fresh s b g) = (InflateState.is_self_blk s, Some b).
Proof. intros s b g. unfold HarnessFacts.uw_fresh. destruct s; reflexivity. Qed.

 
Lemma sw_lv_fin_noalloc : forall fl w a,
  (InflateHmBridge.lv_need fl w = false \/ InflateState.is_window_blk (fst (InflateHmBridge.lv_pre w)) <> None) ->
  sw (fst (InflateHmBridge.lv_fin fl w (InflateHmBridge.lv_so fl w a))) = sw (InflateState.w_s w).
Proof.
  intros fl w a H. unfold InflateHmBridge.lv_fin, InflateHmBridge.lv_so.
  destruct (InflateHmBridge.lv_need fl w); [| cbn [fst]; apply sw_lv_pre].
  destruct H as [H|H]; [discriminate H|].
  destruct (InflateState.is_window_blk (fst (InflateHmBridge.lv_pre w))) eqn:EW; [| exfalso; exact (H eq_refl)].
  cbn [fst]. rewrite sw_uw_core. apply sw_lv_pre.
Qed.



Lemma leave_noalloc_ret : forall {St : Type} (hooks : ZIface.zhooks St) fl w (g : St),
  (InflateHmBridge.lv_need fl w = false \/ InflateState.is_window_blk (fst (InflateHmBridge.lv_pre w)) <> None) ->
  exists x, InflateHead.inf_leave_h hooks fl w g = Prog.MRet (x, g).
Proof.
  intros St hooks fl w g H. rewrite ZiInflHmU.zihm_leave_eq.
  eapply ZiInflHmU.zihm_uw_noalloc; [exact H | intros so; destruct so; eexists; reflexivity].
Qed.

Lemma gz_runL_hm : forall garb st zc fl hd own, 8 <= InflateState.is_wbits st <= 15 ->
  GzRunFacts.gz_runL 1 1 garb
    (fun hk => InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z hk) st zc fl hd) own (rhm st own).
Proof.
  intros garb st zc fl hd own WB.
  destruct (Inflate.inflateStateCheck st) eqn:C.
  { eapply GzRunFacts.gz_runL_weaken with (n := 0) (j := 0); [lia | lia | intros a kept Ha; exact Ha |].
    apply gz_runL_noop. intros gh. eexists. split.
    - unfold InflateHead.inflate_hm. rewrite C. reflexivity.
    - unfold rhm. cbn [fst]. split; [reflexivity | left; split; reflexivity]. }
  assert (NZ0 : (InflateState.is_wbits (InflateState.w_s (InflateHmBridge.went st zc)) =? 0) = false).
  { pose proof (wbr_went st zc) as E. unfold wbr in E. injection E as E1 _. rewrite E1. apply Z.eqb_neq. lia. }
  pose proof (InflateHmBridge.hsim_loop InflateState.ivar_16 fl (InflateHmBridge.went st zc)
                (InflateHmBridge.went st zc) hd (InflateHmBridge.srel_refl _)) as LR.
  pose proof (ZiInflHmU.inf_loop_ibw InflateState.ivar_16 fl (InflateHmBridge.went st zc)) as IB.
  rewrite ZiInflHmU.ibw_went in IB.
  pose proof (wbr_loop InflateState.ivar_16 fl (InflateHmBridge.went st zc) NZ0) as WL. rewrite wbr_went in WL.
  assert (HW : forall gh : ZHooksS.zgS,
            InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) st zc fl hd gh =
            (let '(stop, x) := InflateHead.inf_loop_h InflateState.ivar_16 fl (InflateHmBridge.went st zc, hd) in
             let '(w, hd) := x in
             match stop with
             | InflateArms.SRet rc => ZIface.sret ((InflateState.w_s w, InflateState.zret_of_icall (InflateState.w_c w) rc), hd)
             | InflateArms.SLeave =>
                 ZIface.sbind (InflateHead.inf_leave_h (ZHooksS.gh_z (ZHooksS.hooksS garb)) fl w) (fun r => ZIface.sret (r, hd))
             end) gh).
  { intros gh. rewrite (InflateHmBridge.inflate_hm_went InflateState.ivar_16 _ st zc fl hd C). reflexivity. }
  revert HW LR IB WL.
  destruct (InflateHead.inf_loop_h InflateState.ivar_16 fl (InflateHmBridge.went st zc, hd)) as [stop1 [wh hd1]].
  destruct (InflateArms.inf_loop InflateState.ivar_16 fl (InflateHmBridge.went st zc)) as [stop2 wp].
  intros HW [_ S] IB WL. cbn [fst snd] in S, IB, WL. cbv beta iota in HW.
  assert (SWh : sw (InflateState.w_s wh) = sw st) by (rewrite (sw_srel _ _ S); exact (sw_ibw _ _ IB)).
  assert (WBh : wbr (InflateState.w_s wh) = wbr st) by (rewrite (wbr_srel _ _ S); exact WL).
  destruct (sw_split2 _ _ SWh) as [Sself Swin].
  destruct stop1 as [|rc].
  -  
    destruct (InflateHmBridge.lv_need fl wh) eqn:N;
      [destruct (InflateState.is_window_blk (fst (InflateHmBridge.lv_pre wh))) as [bw|] eqn:EW|].
    +  
      eapply GzRunFacts.gz_runL_weaken with (n := 0) (j := 0); [lia | lia | intros a kept Ha; exact Ha |].
      apply gz_runL_noop. intros gh. cbv beta. rewrite HW. unfold ZIface.sbind.
      assert (NA : InflateHmBridge.lv_need fl wh = false \/ InflateState.is_window_blk (fst (InflateHmBridge.lv_pre wh)) <> None)
        by (right; rewrite EW; discriminate).
      destruct (leave_noalloc_ret (ZHooksS.gh_z (ZHooksS.hooksS garb)) fl wh gh NA) as [x EL].
      rewrite EL. cbn [Prog.mbind]. eexists. split; [reflexivity|].
      destruct (InflateHmBridge.inf_leave_h_ret _ fl wh gh x gh EL) as [a Ea]. subst x.
      destruct (sw_split2 _ _ (sw_lv_fin_noalloc fl wh a NA)) as [F1 F2].
      unfold rhm. cbn [fst]. rewrite F1, F2. split; [exact Sself | left; split; [exact Swin | reflexivity]].
    +  
      set (items := ZIface.shl32 1 (InflateState.is_wbits (fst (InflateHmBridge.lv_pre wh)))).
      set (R' := fun (a : option (Prog.blk * (Z -> Z))) kept =>
                   rhm st own (InflateHmBridge.lv_fin fl wh (InflateHmBridge.lv_so fl wh a), hd1) kept).
      assert (Wst : InflateState.is_window_blk st = None).
      { rewrite <- Swin. destruct (sw_split2 _ _ (sw_lv_pre wh)) as [_ P2]. rewrite <- P2. exact EW. }
      assert (Sel : InflateState.is_self_blk (fst (InflateHmBridge.lv_pre wh)) = InflateState.is_self_blk st).
      { destruct (sw_split2 _ _ (sw_lv_pre wh)) as [P1 _]. rewrite P1. exact Sself. }
      assert (Wb : InflateState.is_wbits (fst (InflateHmBridge.lv_pre wh)) = InflateState.is_wbits st).
      { pose proof (wbr_lv_pre wh) as P. rewrite WBh in P. unfold wbr in P. injection P as P1 _. exact P1. }
      assert (REQ : forall b, ZLiftFacts.req_okT (ZHooksD.ZA b (ZHooksD.req_zc items 1))).
      { intros b. unfold ZLiftFacts.req_okT, ZHooksD.req_zc, items. rewrite Wb.
        rewrite (InflateIeqApi.shl32_wbits23 (InflateState.is_wbits st)) by lia.
        unfold ZIface.mul32, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ArmSpec.LIBREQ_MAX. rewrite Z.mul_1_r.
        assert (2 ^ 8 <= 2 ^ InflateState.is_wbits st <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
        assert (P8 : 2 ^ 8 = 256) by reflexivity. assert (P15 : 2 ^ 15 = 32768) by reflexivity.
        assert (P32 : 2 ^ 32 = 4294967296) by reflexivity.
        rewrite ZIface.wrap32_id by lia. lia. }
      assert (HN : R' None own).
      { unfold R', rhm, InflateHmBridge.lv_fin, InflateHmBridge.lv_so. rewrite N, EW. cbn [fst].
        destruct (sw_split2 _ _ (sw_mode (fst (InflateHmBridge.lv_pre wh)) InflateState.MEM)) as [P1 P2].
        rewrite P1, P2, Sel, EW, Wst. split; [reflexivity | left; split; reflexivity]. }
      assert (HS : forall t, R' (Some (Z.to_N t, garb t)) (own ++ [Z.to_N t])).
      { intros t. unfold R', rhm, InflateHmBridge.lv_fin, InflateHmBridge.lv_so. rewrite N, EW. cbn [fst].
        pose proof (sw_uw_core (HarnessFacts.uw_fresh (fst (InflateHmBridge.lv_pre wh)) (Z.to_N t) (garb t))
                      (InflateState.ic_outbuf (snd (InflateHmBridge.lv_pre wh))) (InflateState.ic_next_out (snd (InflateHmBridge.lv_pre wh)))
                      (InflateHmBridge.lv_out wh)) as P.
        rewrite sw_uw_fresh in P. destruct (sw_split _ _ _ P) as [P1 P2]. rewrite P1, P2, Sel.
        split; [reflexivity | right; split; [exact Wst | exists (Z.to_N t); split; reflexivity]]. }
      intros gh SWF.
      destruct (GzRunFacts.gz_runL_zalloc garb items 1 own R' REQ HN HS gh SWF)
        as (a & gh1 & es & E & L & S1 & C1 & EV & T & K & Q & P & SW' & R0).
      exists (InflateHmBridge.lv_fin fl wh (InflateHmBridge.lv_so fl wh a), hd1), gh1, es.
      split.
      { cbv beta. rewrite HW. unfold ZIface.sbind.
        rewrite (ZiInflHmWU.inf_leave_h_alloc (ZHooksS.gh_z (ZHooksS.hooksS garb)) fl wh gh a gh1 N EW E).
        cbn [Prog.mbind]. reflexivity. }
      repeat (split; [eassumption|]). exact R0.
    +  
      eapply GzRunFacts.gz_runL_weaken with (n := 0) (j := 0); [lia | lia | intros a kept Ha; exact Ha |].
      apply gz_runL_noop. intros gh. cbv beta. rewrite HW. unfold ZIface.sbind.
      assert (NA : InflateHmBridge.lv_need fl wh = false \/ InflateState.is_window_blk (fst (InflateHmBridge.lv_pre wh)) <> None)
        by (left; exact N).
      destruct (leave_noalloc_ret (ZHooksS.gh_z (ZHooksS.hooksS garb)) fl wh gh NA) as [y Ey].
      rewrite Ey. cbn [Prog.mbind]. eexists. split; [reflexivity|].
      destruct (InflateHmBridge.inf_leave_h_ret _ fl wh gh y gh Ey) as [a Ea]. subst y.
      destruct (sw_split2 _ _ (sw_lv_fin_noalloc fl wh a NA)) as [F1 F2].
      unfold rhm. cbn [fst]. rewrite F1, F2. split; [exact Sself | left; split; [exact Swin | reflexivity]].
  -  
    eapply GzRunFacts.gz_runL_weaken with (n := 0) (j := 0); [lia | lia | intros a kept Ha; exact Ha |].
    apply gz_runL_noop. intros gh. cbv beta. rewrite HW. eexists. split; [reflexivity|].
    unfold rhm. cbn [fst]. split; [exact Sself | left; split; [exact Swin | reflexivity]].
Qed.



Definition n_hm (st : InflateState.inflate_state) (x : InflateState.inflate_state * ZIface.ZRet * GzHeader.gz_header) : Z :=
  match InflateState.is_window_blk st with
  | Some _ => 0
  | None => match InflateState.is_window_blk (fst (fst x)) with
            | Some _ => 1
            | None => if ZIface.zr_rc (snd (fst x)) =? ZIface.Z_MEM_ERROR then 1 else 0
            end
  end.
Lemma n_hm_nonneg : forall st x, 0 <= n_hm st x.
Proof.
  intros st x. unfold n_hm. destruct (InflateState.is_window_blk st); [lia|].
  destruct (InflateState.is_window_blk (fst (fst x))); [lia|]. destruct (_ =? _); lia.
Qed.

Lemma gz_runLd_hm : forall garb st zc fl hd own, 8 <= InflateState.is_wbits st <= 15 ->
  GzRunFacts.gz_runLd (n_hm st) 1 garb
    (fun hk => InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z hk) st zc fl hd) own (rhm st own).
Proof.
  intros garb st zc fl hd own WB.
  assert (NOOP : forall (m : GH -> SMG (InflateState.inflate_state * ZIface.ZRet * GzHeader.gz_header)),
             GzRunFacts.gz_runL 0 0 garb m own (rhm st own) -> GzRunFacts.gz_runLd (n_hm st) 1 garb m own (rhm st own)).
  { intros m H. apply (GzRunFacts.gz_runLd_weaken (fun _ => 0) (n_hm st) 0 1 garb m own (rhm st own) (rhm st own));
      [intros x; apply n_hm_nonneg | lia | intros a k Ha; exact Ha | apply GzRunFacts.gz_runLd_of_runL; exact H]. }
  destruct (Inflate.inflateStateCheck st) eqn:C.
  { apply NOOP. apply gz_runL_noop. intros gh. eexists. split.
    - unfold InflateHead.inflate_hm. rewrite C. reflexivity.
    - unfold rhm. cbn [fst]. split; [reflexivity | left; split; reflexivity]. }
  assert (NZ0 : (InflateState.is_wbits (InflateState.w_s (InflateHmBridge.went st zc)) =? 0) = false).
  { pose proof (wbr_went st zc) as E. unfold wbr in E. injection E as E1 _. rewrite E1. apply Z.eqb_neq. lia. }
  pose proof (InflateHmBridge.hsim_loop InflateState.ivar_16 fl (InflateHmBridge.went st zc)
                (InflateHmBridge.went st zc) hd (InflateHmBridge.srel_refl _)) as LR.
  pose proof (ZiInflHmU.inf_loop_ibw InflateState.ivar_16 fl (InflateHmBridge.went st zc)) as IB.
  rewrite ZiInflHmU.ibw_went in IB.
  pose proof (wbr_loop InflateState.ivar_16 fl (InflateHmBridge.went st zc) NZ0) as WL. rewrite wbr_went in WL.
  assert (HW : forall gh : ZHooksS.zgS,
            InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) st zc fl hd gh =
            (let '(stop, x) := InflateHead.inf_loop_h InflateState.ivar_16 fl (InflateHmBridge.went st zc, hd) in
             let '(w, hd) := x in
             match stop with
             | InflateArms.SRet rc => ZIface.sret ((InflateState.w_s w, InflateState.zret_of_icall (InflateState.w_c w) rc), hd)
             | InflateArms.SLeave =>
                 ZIface.sbind (InflateHead.inf_leave_h (ZHooksS.gh_z (ZHooksS.hooksS garb)) fl w) (fun r => ZIface.sret (r, hd))
             end) gh).
  { intros gh. rewrite (InflateHmBridge.inflate_hm_went InflateState.ivar_16 _ st zc fl hd C). reflexivity. }
  revert HW LR IB WL.
  destruct (InflateHead.inf_loop_h InflateState.ivar_16 fl (InflateHmBridge.went st zc, hd)) as [stop1 [wh hd1]].
  destruct (InflateArms.inf_loop InflateState.ivar_16 fl (InflateHmBridge.went st zc)) as [stop2 wp].
  intros HW [_ S] IB WL. cbn [fst snd] in S, IB, WL. cbv beta iota in HW.
  assert (SWh : sw (InflateState.w_s wh) = sw st) by (rewrite (sw_srel _ _ S); exact (sw_ibw _ _ IB)).
  assert (WBh : wbr (InflateState.w_s wh) = wbr st) by (rewrite (wbr_srel _ _ S); exact WL).
  destruct (sw_split2 _ _ SWh) as [Sself Swin].
  destruct stop1 as [|rc].
  - destruct (InflateHmBridge.lv_need fl wh) eqn:N;
      [destruct (InflateState.is_window_blk (fst (InflateHmBridge.lv_pre wh))) as [bw|] eqn:EW|].
    + apply NOOP. apply gz_runL_noop. intros gh. cbv beta. rewrite HW. unfold ZIface.sbind.
      assert (NA : InflateHmBridge.lv_need fl wh = false \/ InflateState.is_window_blk (fst (InflateHmBridge.lv_pre wh)) <> None)
        by (right; rewrite EW; discriminate).
      destruct (leave_noalloc_ret (ZHooksS.gh_z (ZHooksS.hooksS garb)) fl wh gh NA) as [x EL].
      rewrite EL. cbn [Prog.mbind]. eexists. split; [reflexivity|].
      destruct (InflateHmBridge.inf_leave_h_ret _ fl wh gh x gh EL) as [a Ea]. subst x.
      destruct (sw_split2 _ _ (sw_lv_fin_noalloc fl wh a NA)) as [F1 F2].
      unfold rhm. cbn [fst]. rewrite F1, F2. split; [exact Sself | left; split; [exact Swin | reflexivity]].
    + set (items := ZIface.shl32 1 (InflateState.is_wbits (fst (InflateHmBridge.lv_pre wh)))).
      set (R' := fun (a : option (Prog.blk * (Z -> Z))) kept =>
                   rhm st own (InflateHmBridge.lv_fin fl wh (InflateHmBridge.lv_so fl wh a), hd1) kept).
      assert (Wst : InflateState.is_window_blk st = None).
      { rewrite <- Swin. destruct (sw_split2 _ _ (sw_lv_pre wh)) as [_ P2]. rewrite <- P2. exact EW. }
      assert (Sel : InflateState.is_self_blk (fst (InflateHmBridge.lv_pre wh)) = InflateState.is_self_blk st).
      { destruct (sw_split2 _ _ (sw_lv_pre wh)) as [P1 _]. rewrite P1. exact Sself. }
      assert (Wb : InflateState.is_wbits (fst (InflateHmBridge.lv_pre wh)) = InflateState.is_wbits st).
      { pose proof (wbr_lv_pre wh) as P. rewrite WBh in P. unfold wbr in P. injection P as P1 _. exact P1. }
      assert (REQ : forall b, ZLiftFacts.req_okT (ZHooksD.ZA b (ZHooksD.req_zc items 1))).
      { intros b. unfold ZLiftFacts.req_okT, ZHooksD.req_zc, items. rewrite Wb.
        rewrite (InflateIeqApi.shl32_wbits23 (InflateState.is_wbits st)) by lia.
        unfold ZIface.mul32, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ArmSpec.LIBREQ_MAX. rewrite Z.mul_1_r.
        assert (2 ^ 8 <= 2 ^ InflateState.is_wbits st <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
        assert (P8 : 2 ^ 8 = 256) by reflexivity. assert (P15 : 2 ^ 15 = 32768) by reflexivity.
        assert (P32 : 2 ^ 32 = 4294967296) by reflexivity.
        rewrite ZIface.wrap32_id by lia. lia. }
      assert (HN : R' None own).
      { unfold R', rhm, InflateHmBridge.lv_fin, InflateHmBridge.lv_so. rewrite N, EW. cbn [fst].
        destruct (sw_split2 _ _ (sw_mode (fst (InflateHmBridge.lv_pre wh)) InflateState.MEM)) as [P1 P2].
        rewrite P1, P2, Sel, EW, Wst. split; [reflexivity | left; split; reflexivity]. }
      assert (HS : forall t, R' (Some (Z.to_N t, garb t)) (own ++ [Z.to_N t])).
      { intros t. unfold R', rhm, InflateHmBridge.lv_fin, InflateHmBridge.lv_so. rewrite N, EW. cbn [fst].
        pose proof (sw_uw_core (HarnessFacts.uw_fresh (fst (InflateHmBridge.lv_pre wh)) (Z.to_N t) (garb t))
                      (InflateState.ic_outbuf (snd (InflateHmBridge.lv_pre wh))) (InflateState.ic_next_out (snd (InflateHmBridge.lv_pre wh)))
                      (InflateHmBridge.lv_out wh)) as P.
        rewrite sw_uw_fresh in P. destruct (sw_split _ _ _ P) as [P1 P2]. rewrite P1, P2, Sel.
        split; [reflexivity | right; split; [exact Wst | exists (Z.to_N t); split; reflexivity]]. }
      intros gh SWF.
      destruct (GzRunFacts.gz_runL_zalloc garb items 1 own R' REQ HN HS gh SWF)
        as (a & gh1 & es & E & L & S1 & C1 & EV & T & K & Q & P & SW' & R0).
      assert (NH : n_hm st (InflateHmBridge.lv_fin fl wh (InflateHmBridge.lv_so fl wh a), hd1) = 1).
      { unfold n_hm. rewrite Wst. cbn [fst snd]. unfold InflateHmBridge.lv_fin, InflateHmBridge.lv_so. rewrite N, EW.
        destruct a as [[b gg]|].
        - pose proof (sw_uw_core (HarnessFacts.uw_fresh (fst (InflateHmBridge.lv_pre wh)) b gg)
                        (InflateState.ic_outbuf (snd (InflateHmBridge.lv_pre wh)))
                        (InflateState.ic_next_out (snd (InflateHmBridge.lv_pre wh))) (InflateHmBridge.lv_out wh)) as PP.
          rewrite sw_uw_fresh in PP. destruct (sw_split _ _ _ PP) as [_ P2]. rewrite P2. reflexivity.
        - destruct (sw_split2 _ _ (sw_mode (fst (InflateHmBridge.lv_pre wh)) InflateState.MEM)) as [_ P2].
          rewrite P2, EW. reflexivity. }
      exists (InflateHmBridge.lv_fin fl wh (InflateHmBridge.lv_so fl wh a), hd1), gh1, es.
      split.
      { cbv beta. rewrite HW. unfold ZIface.sbind.
        rewrite (ZiInflHmWU.inf_leave_h_alloc (ZHooksS.gh_z (ZHooksS.hooksS garb)) fl wh gh a gh1 N EW E).
        cbn [Prog.mbind]. reflexivity. }
      split; [exact L|]. split; [exact S1|]. split; [exact C1|]. split; [exact EV|]. split; [exact T|].
      split; [rewrite NH; exact K|]. split; [exact Q|]. split; [exact P|]. split; [exact SW' | exact R0].
    + apply NOOP. apply gz_runL_noop. intros gh. cbv beta. rewrite HW. unfold ZIface.sbind.
      assert (NA : InflateHmBridge.lv_need fl wh = false \/ InflateState.is_window_blk (fst (InflateHmBridge.lv_pre wh)) <> None)
        by (left; exact N).
      destruct (leave_noalloc_ret (ZHooksS.gh_z (ZHooksS.hooksS garb)) fl wh gh NA) as [y Ey].
      rewrite Ey. cbn [Prog.mbind]. eexists. split; [reflexivity|].
      destruct (InflateHmBridge.inf_leave_h_ret _ fl wh gh y gh Ey) as [a Ea]. subst y.
      destruct (sw_split2 _ _ (sw_lv_fin_noalloc fl wh a NA)) as [F1 F2].
      unfold rhm. cbn [fst]. rewrite F1, F2. split; [exact Sself | left; split; [exact Swin | reflexivity]].
  - apply NOOP. apply gz_runL_noop. intros gh. cbv beta. rewrite HW. eexists. split; [reflexivity|].
    unfold rhm. cbn [fst]. split; [exact Sself | left; split; [exact Swin | reflexivity]].
Qed.




 
Lemma gz_runLd_bind2 : forall {A B} (n1 : A -> Z) (n2 : A -> B -> Z) (N : B -> Z) j1 j2 j garb (m : GH -> SMG A)
    (k : A -> GH -> SMG B) own R1 R,
  0 <= j2 -> j1 + j2 <= j ->
  GzRunFacts.gz_runLd n1 j1 garb m own R1 ->
  (forall a kept, R1 a kept ->
     GzRunFacts.gz_runLd (n2 a) j2 garb (k a) kept (fun b kept' => R b kept' /\ n1 a + n2 a b <= N b)) ->
  GzRunFacts.gz_runLd N j garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) own R.
Proof.
  intros A B n1 n2 N j1 j2 j garb m k own R1 R J2 HJ H1 H2 gh SW.
  destruct (H1 gh SW) as (a & gh1 & es1 & E1 & L1 & S1 & C1 & EV1 & T1 & N1 & Q1 & P1 & SW1 & HR1).
  destruct (H2 a _ HR1 gh1 SW1) as (b & gh2 & es2 & E2 & L2 & S2 & C2 & EV2 & T2 & N2 & Q2 & P2 & SW2 & HR2 & HN).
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
  split; [rewrite GzRunFacts.gz_ntick_app, Nat2Z.inj_add; lia|].
  split; [apply Forall_app; split; [exact Q1 | exact Q2]|].
  split; [pose proof (GzRunFacts.gz_peak_app_le es1 es2 j1 j2 P1 P2 J2); lia|].
  split; [exact SW2|]. rewrite GzRunS.gz_kept_app. exact HR2.
Qed.

 
Lemma gz_runLd_bind0 : forall {A B} (N : B -> Z) j1 j2 j garb (m : GH -> SMG A) (k : A -> GH -> SMG B) own R1 R,
  0 <= j2 -> j1 + j2 <= j ->
  GzRunFacts.gz_runL 0 j1 garb m own R1 ->
  (forall a kept, R1 a kept -> GzRunFacts.gz_runLd N j2 garb (k a) kept R) ->
  GzRunFacts.gz_runLd N j garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) own R.
Proof.
  intros A B N j1 j2 j garb m k own R1 R J2 HJ H1 H2.
  apply (gz_runLd_bind2 (fun _ => 0) (fun _ => N) N j1 j2 j garb m k own R1 R J2 HJ);
    [apply GzRunFacts.gz_runLd_of_runL; exact H1|].
  intros a kept HR. apply (GzRunFacts.gz_runLd_weaken N N j2 j2 garb (k a) kept R); [intros b; lia | lia | | exact (H2 a kept HR)].
  intros b kept' Hb. split; [exact Hb | lia].
Qed.

 
Lemma gz_runLd_bindL : forall {A B} (N : B -> Z) n1 j1 j2 j garb (m : GH -> SMG A) (k : A -> GH -> SMG B) own R1 R,
  0 <= j2 -> j1 + j2 <= j ->
  GzRunFacts.gz_runL n1 j1 garb m own R1 ->
  (forall a kept, R1 a kept -> GzRunFacts.gz_runLd (fun b => N b - n1) j2 garb (k a) kept R) ->
  GzRunFacts.gz_runLd N j garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) own R.
Proof.
  intros A B N n1 j1 j2 j garb m k own R1 R J2 HJ H1 H2.
  apply (gz_runLd_bind2 (fun _ => n1) (fun _ b => N b - n1) N j1 j2 j garb m k own R1 R J2 HJ);
    [apply GzRunFacts.gz_runLd_of_runL; exact H1|].
  intros a kept HR.
  apply (GzRunFacts.gz_runLd_weaken (fun b => N b - n1) (fun b => N b - n1) j2 j2 garb (k a) kept R);
    [intros b; lia | lia | | exact (H2 a kept HR)].
  intros b kept' Hb. split; [exact Hb | lia].
Qed.

 
Lemma gz_runLd_ret : forall {A} (N : A -> Z) j garb (a : A) own R, 0 <= N a -> 0 <= j -> R a own ->
  GzRunFacts.gz_runLd N j garb (fun _ => ZIface.sret a) own R.
Proof.
  intros A N j garb a own R NA J HR gh SW. exists a, gh, [].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact I|]. split; [reflexivity|]. split; [cbn; lia|]. split; [constructor|].
  split; [cbn; lia|]. split; [exact SW | exact HR].
Qed.

Definition n_rc1 {X Y : Type} (r : Z * X * Y) : Z := if fst (fst r) =? -1 then 1 else 0.
Definition n_rc {Y : Type} (r : Z * Y) : Z := if fst r =? -1 then 1 else 0.

 
Lemma gz_load_runLd2 : forall garb g len own,
  0 <= len -> GzReadRun.gz_msgok g -> GzPathS.gz_path_ok g -> Permutation (gz_blks g) own ->
  GzRunFacts.gz_runLd n_rc1 1 garb (fun hk => GzReadM.gz_load_m strerr gzerr hk g len) own (rload2 g len).
Proof.
  intros garb g len own L0 MO PO HP. unfold GzReadM.gz_load_m. cbv zeta.
  eapply gz_runLd_bind0 with (j1 := 0) (j2 := 1) (R1 := fun _ kept => kept = own);
    [lia | lia | apply GzRunFacts.gz_runL_set_errno; reflexivity |].
  intros u kept E. cbv beta in E. subst kept.
  eapply gz_runLd_bind0 with (j1 := 0) (j2 := 1) (R1 := fun r kept => kept = own /\ Z.of_nat (length (snd r)) <= len);
    [lia | lia | apply gz_load_loop_runL2; cbn; lia |].
  intros [ret bytes] kept E. cbv beta in E. destruct E as [-> HL]. cbn [snd] in HL. cbv beta iota.
  destruct (ret <? 0).
  - eapply gz_runLd_bind0 with (j1 := 0) (j2 := 1) (R1 := fun _ kept => kept = own);
      [lia | lia | apply GzRunFacts.gz_runL_errno; intros; reflexivity |].
    intros e kept E. cbv beta in E. subst kept.
    destruct (e =? SysState.EAGAIN); [destruct (negb (length bytes =? 0)%nat)|].
    + apply gz_runLd_ret; [unfold n_rc1; cbn; lia | lia |].
      split; [exact HP|]. split; [exact MO|]. split; [core_refl | exact HL].
    + eapply gz_runLd_bindL with (n1 := 1) (j1 := 1) (j2 := 0); [lia | lia | |].
      * apply GzErrorRun.gz_error_runL; [exact MO | exact HP |].
        intros s Es b. injection Es as <-. apply req_ok_msg; [exact PO | apply strerror_short].
      * intros g2 kept E. cbv beta in E. destruct E as (P & alloc & ->).
        apply gz_runLd_ret; [unfold n_rc1; cbn; lia | lia |]. unfold rload2. cbn [snd fst].
        split; [exact P|]. split; [apply msgok_error_m|]. split; [apply core_error_m; core_refl | exact HL].
    + eapply gz_runLd_bindL with (n1 := 1) (j1 := 1) (j2 := 0); [lia | lia | |].
      * apply GzErrorRun.gz_error_runL; [exact MO | exact HP |].
        intros s Es b. injection Es as <-. apply req_ok_msg; [exact PO | apply strerror_short].
      * intros g2 kept E. cbv beta in E. destruct E as (P & alloc & ->).
        apply gz_runLd_ret; [unfold n_rc1; cbn; lia | lia |]. unfold rload2. cbn [snd fst].
        split; [exact P|]. split; [apply msgok_error_m|]. split; [apply core_error_m; core_refl | exact HL].
  - destruct (ret =? 0); apply gz_runLd_ret; try (unfold n_rc1; cbn; lia); try lia;
      (split; [exact HP|]); (split; [exact MO|]); (split; [core_refl | exact HL]).
Qed.

 
Lemma gz_avail_runLd2 : forall garb g, ilt g ->
  GzRunFacts.gz_runLd n_rc 1 garb (fun hk => GzReadM.gz_avail_m strerr gzerr hk g) (gz_blks g) (ravail g).
Proof.
  intros garb g IL. pose proof IL as (MO & PO & AI & WN & Z0).
  assert (RF : ravail g (0, g) (gz_blks g) /\ ravail g (-1, g) (gz_blks g)).
  { split; (split; [apply Permutation_refl|]); (split; [exact IL|]); repeat (split; [reflexivity|]); reflexivity. }
  unfold GzReadM.gz_avail_m.
  destruct ((gz_err g =? Z_OK) || (gz_err g =? ZIface.Z_BUF_ERROR)); cbn [negb];
    [|apply gz_runLd_ret; [unfold n_rc; cbn; lia | lia | exact (proj2 RF)]].
  destruct (gz_eof g =? 0); cbn [negb]; [|apply gz_runLd_ret; [unfold n_rc; cbn; lia | lia | exact (proj1 RF)]].
  destruct (gz_in g) as [[bi ii]|] eqn:EI; [|apply gz_runLd_ret; [unfold n_rc; cbn; lia | lia | exact (proj1 RF)]].
  assert (S0 : gz_size g <> 0) by (intros S0; destruct (Z0 S0) as (I0 & _); congruence).
  cbv zeta.
  eapply (gz_runLd_bind2 n_rc1 (fun a _ => 0) n_rc 1 0 1); [lia | lia | |].
  - apply gz_load_runLd2; [lia | exact MO | exact PO |].
    rewrite (blks_cong g (gz_set_in _ g)); [apply Permutation_refl | reflexivity | reflexivity | | reflexivity
                                            | reflexivity | reflexivity].
    cbn [gz_in gz_set_in]. rewrite EI. reflexivity.
  - intros [[rc bytes] g1] kept E. unfold rload2 in E. cbn [snd fst] in E. destruct E as (P & M & C & L).
    destruct C as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15).
    cbn [gz_self gz_path_blk gz_path gz_size gz_want gz_in gz_out gz_strm gz_avail_in gz_next_in gz_have gz_next gz_how
         gz_direct gz_junk gz_set_in] in C1, C2, C3, C4, C5, C6, C7, C8, C9, C10, C11, C12, C13, C14, C15.
    cbv beta iota zeta.
    assert (PB : forall y, Permutation (gz_blks (gz_set_in (Some (bi, y)) g1)) kept).
    { intros y. rewrite (blks_cong g1); [exact P | reflexivity | reflexivity | cbn; rewrite C6; reflexivity
                                         | reflexivity | reflexivity | reflexivity]. }
    destruct (rc =? -1) eqn:RC; apply gz_runLd_ret; try (cbn; lia); unfold ravail; cbn [snd].
    + split; [split; [exact (PB _)|] |].
      2: { unfold n_rc1, n_rc. cbn [fst]. rewrite RC. cbn. lia. }
      split.
      { split; [exact M|]. split; [unfold GzPathS.gz_path_ok in *; cbn; rewrite C3; exact PO|].
        split; [cbn; rewrite C9, C4; exact AI|]. split; [cbn; rewrite C5; exact WN|].
        intros S1. cbn in S1. rewrite C4 in S1. exfalso. exact (S0 S1). }
      cbn. rewrite C1, C4, C7, C8, C11, C13, C14, C15, C2, EI. repeat (split; [reflexivity|]); reflexivity.
    + split; [split; [rewrite (blks_cong g1); [exact P | reflexivity | reflexivity | cbn; rewrite C6; reflexivity
                                          | reflexivity | reflexivity | reflexivity]|] |].
      2: { unfold n_rc1, n_rc. cbn [fst]. rewrite RC. cbn. lia. }
      split.
      { split; [exact M|]. split; [unfold GzPathS.gz_path_ok in *; cbn; rewrite C3; exact PO|].
        split; [cbn; rewrite C4; lia|]. split; [cbn; rewrite C5; exact WN|].
        intros S1. cbn in S1. rewrite C4 in S1. exfalso. exact (S0 S1). }
      cbn. rewrite C1, C4, C7, C8, C11, C13, C14, C15, C2, EI. repeat (split; [reflexivity|]); reflexivity.
Qed.




Lemma Forall_skipn_z : forall {A} (P : A -> Prop) n (l : list A), Forall P l -> Forall P (skipn n l).
Proof.
  intros A P n; induction n as [|n IH]; intros l H; [exact H|]. destruct H; [constructor | exact (IH _ H0)].
Qed.
Lemma Forall_firstn_z : forall {A} (P : A -> Prop) n (l : list A), Forall P l -> Forall P (firstn n l).
Proof.
  intros A P n; induction n as [|n IH]; intros l H; [constructor|]. destruct H; [constructor|].
  cbn. constructor; [exact H | exact (IH _ H0)].
Qed.
Lemma Forall_byte_repeat0 : forall k, Forall (fun b => 0 <= b < 256) (repeat 0 k).
Proof. intros k. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. subst x. lia. Qed.

Lemma sys_read_bytes : forall s e fd n bn, SysState.sys_wf s ->
  Forall (fun b => 0 <= b < 256) (snd (fst (SysState.sys_read s e fd n bn))).
Proof.
  intros s e fd n bn W. unfold SysState.sys_read.
  destruct (SysState.tick s SysState.K_READ) as [en s1] eqn:T.
  assert (B1 : Forall (fun b => 0 <= b < 256) (SysState.s_bytes s1)).
  { pose proof (GzReadFacts.tick_bytes s SysState.K_READ) as TB. rewrite T in TB. cbn [snd] in TB. rewrite TB.
    exact (proj1 (proj2 W)). }
  destruct (SysState.desc_of s1 fd) as [d|]; [|cbn; constructor].
  cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn [fst snd]; try constructor.
  all: unfold SysState.file_copy_out; cbv zeta; apply Forall_app; split;
    [unfold SysState.slice; apply Forall_firstn_z, Forall_skipn_z; exact B1 | apply Forall_byte_repeat0].
Qed.

 
Lemma gh_read_bytes : forall garb fd n gh r bs gh', SysState.sys_wf (ZHooksS.gs_sys gh) -> 0 <= n ->
  ZHooksS.gh_read (ZHooksS.hooksS garb) fd n gh = Prog.MRet ((r, bs), gh') ->
  Forall (fun b => 0 <= b < 256) bs /\ SysState.sys_wf (ZHooksS.gs_sys gh').
Proof.
  intros garb fd n gh r bs gh' W N0 E. unfold ZHooksS.hooksS in E. cbn [ZHooksS.gh_read] in E.
  unfold ZHooksS.sys_read_step in E.
  pose proof (sys_read_bytes (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd n false W) as B.
  pose proof (SysStateBody.sys_read_wf (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd n false W N0) as WF.
  destruct (SysState.sys_read (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd n false) as [[[r0 e'] bs0] s'] eqn:ER.
  cbn [fst snd] in B, WF. unfold ZIface.sret in E. cbn in E. injection E as E1 E2 E3. subst. split; [exact B|].
  cbn. exact WF.
Qed.




Definition byte_ok (b : Z) : Prop := 0 <= b < 256.

Lemma upd_at_Forall : forall (P : Z -> Prop) l i v, Forall P l -> P v -> Forall P (GzReadM.upd_at l i v).
Proof.
  intros P l; induction l as [|h t IH]; intros i v H Hv; [constructor|].
  inversion H as [|h' t' Hh Ht]; subst. destruct i as [|k]; cbn; constructor; auto.
Qed.
Lemma write_at_Forall : forall (P : Z -> Prop) bs l i, Forall P l -> Forall P bs -> Forall P (GzReadM.write_at l i bs).
Proof.
  intros P bs; induction bs as [|b r IH]; intros l i Hl Hb; [exact Hl|].
  inversion Hb as [|b' r' HB HR]; subst. cbn. apply IH; [apply upd_at_Forall; assumption | exact HR].
Qed.
Lemma nth_byte : forall l k, Forall byte_ok l -> byte_ok (nth k l 0).
Proof.
  intros l k H. destruct (Nat.lt_ge_cases k (length l)) as [Hk|Hk].
  - exact (proj1 (Forall_forall byte_ok l) H _ (nth_In l 0 Hk)).
  - rewrite nth_overflow by exact Hk. unfold byte_ok. lia.
Qed.
Lemma fwd_copy_byte : forall n l src dst, Forall byte_ok l -> Forall byte_ok (GzReadM.fwd_copy l src dst n).
Proof.
  intros n; induction n as [|n IH]; intros l src dst H; [exact H|].
  cbn. apply IH. apply upd_at_Forall; [exact H | apply nth_byte; exact H].
Qed.

 
Lemma load_loop_bytes : forall garb fuel fd len acc gh ret bytes gh',
  SysState.sys_wf (ZHooksS.gs_sys gh) -> Forall byte_ok acc -> Z.of_nat (length acc) <= len ->
  GzReadM.gz_load_loop (ZHooksS.hooksS garb) fuel fd len acc gh = Prog.MRet ((ret, bytes), gh') ->
  Forall byte_ok bytes.
Proof.
  intros garb fuel; induction fuel as [|f IH]; intros fd len acc gh ret bytes gh' W HA HL E.
  { cbn in E. injection E as _ <- _. exact HA. }
  cbn [GzReadM.gz_load_loop] in E. unfold ZIface.sbind in E. cbv zeta in E.
  set (get := Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) in E.
  assert (G0 : 0 <= get) by (unfold get, GzReadM.GZ_LOAD_MAX; lia).
  destruct (ZHooksS.gh_read (ZHooksS.hooksS garb) fd get gh) as [[[r bs] gh1]| | |] eqn:ER;
    cbn [Prog.mbind] in E; try discriminate E.
  cbn [fst snd] in E.
  destruct (gh_read_bytes garb fd get gh r bs gh1 W G0 ER) as [BS W1].
  assert (LB : Z.of_nat (length bs) <= get).
  { unfold ZHooksS.hooksS in ER. cbn [ZHooksS.gh_read] in ER. unfold ZHooksS.sys_read_step in ER.
    pose proof (GzReadFacts.sys_read_len (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd get false G0) as LN.
    destruct (SysState.sys_read (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd get false) as [[[r0 e'] bs0] s'].
    unfold ZIface.sret in ER. cbn in ER. injection ER as _ <- _. exact LN. }
  destruct (r <=? 0); [unfold ZIface.sret in E; cbv beta in E; injection E as _ <- _; exact HA|].
  assert (HAB : Forall byte_ok (acc ++ bs)) by (apply Forall_app; split; assumption).
  destruct (Z.of_nat (length acc) + r <? len).
  - apply (IH fd len (acc ++ bs) gh1 ret bytes gh' W1 HAB). rewrite length_app, Nat2Z.inj_add.
    unfold get in LB. lia. exact E.
  - unfold ZIface.sret in E. cbv beta in E. injection E as _ <- _. exact HAB.
Qed.

 
Lemma load_m_bytes : forall garb g len gh rc bytes g1 gh', SysState.sys_wf (ZHooksS.gs_sys gh) -> 0 <= len ->
  GzReadM.gz_load_m strerr gzerr (ZHooksS.hooksS garb) g len gh = Prog.MRet ((rc, bytes, g1), gh') ->
  Forall byte_ok bytes.
Proof.
  intros garb g len gh rc bytes g1 gh' W L0 E.
  destruct (GzReadFacts.gz_load_m_bytes strerr _ _ g len gh rc bytes g1 gh' E) as (gh0 & ret & gh2 & E0 & E1).
  assert (S0 : ZHooksS.gs_sys gh0 = ZHooksS.gs_sys gh).
  { unfold ZHooksS.hooksS in E0. cbn [ZHooksS.gh_set_errno] in E0. unfold ZIface.sret in E0. cbn in E0.
    injection E0 as <-. reflexivity. }
  apply (load_loop_bytes garb (S (Z.to_nat len)) (gz_fd g) len [] gh0 ret bytes gh2);
    [rewrite S0; exact W | constructor | cbn; lia | exact E1].
Qed.

Definition in_bytes (g : gzst) : Prop :=
  match gz_in g with Some (_, ii) => Forall byte_ok ii | None => True end.

 
Lemma avail_in_bytes : forall garb g gh rc g' gh', SysState.sys_wf (ZHooksS.gs_sys gh) -> in_bytes g ->
  gz_avail_in g <= gz_size g ->
  GzReadM.gz_avail_m strerr gzerr (ZHooksS.hooksS garb) g gh = Prog.MRet ((rc, g'), gh') -> in_bytes g'.
Proof.
  intros garb g gh rc g' gh' W IB AI E.
  destruct ((gz_err g =? Z_OK) || (gz_err g =? ZIface.Z_BUF_ERROR)) eqn:SER.
  2:{ rewrite (GzReadFacts.gz_avail_m_err strerr _ _ g gh) in E.
      - injection E as _ <- _. exact IB.
      - intros X. rewrite X in SER. cbn in SER. discriminate SER.
      - intros X. rewrite X in SER. cbn in SER. discriminate SER. }
  assert (OK : gz_err g = ZIface.Z_OK \/ gz_err g = ZIface.Z_BUF_ERROR).
  { apply orb_true_iff in SER. destruct SER as [X|X]; apply Z.eqb_eq in X; [left | right]; exact X. }
  destruct (gz_eof g =? 0) eqn:EOF.
  2:{ apply Z.eqb_neq in EOF. rewrite (GzReadFacts.gz_avail_m_eof strerr _ _ g gh OK EOF) in E.
      injection E as _ <- _. exact IB. }
  apply Z.eqb_eq in EOF.
  destruct (gz_in g) as [[bi ii]|] eqn:EI.
  2:{ unfold GzReadM.gz_avail_m in E. rewrite SER, EOF, EI in E. cbn in E. injection E as _ <- _. exact IB. }
  destruct (GzReadFacts.gz_avail_m_load strerr ZHooksS.zgS (ZHooksS.hooksS garb) g bi ii gh OK EOF EI) as (k & Ek & Hk).
  rewrite Ek in E.
  destruct (GzReadM.gz_load_m strerr gzerr (ZHooksS.hooksS garb) (gz_set_in (Some (bi, GzReadFacts.gz_avail_ii g ii)) g)
              (gz_size g - gz_avail_in g) gh) as [[[[rc0 bytes] g1] gh1]| | |] eqn:EL;
    cbn [Prog.mbind] in E; try discriminate E.
  rewrite Hk in E. injection E as E1 _.
  assert (BB : Forall byte_ok bytes).
  { apply (load_m_bytes garb (gz_set_in (Some (bi, GzReadFacts.gz_avail_ii g ii)) g) (gz_size g - gz_avail_in g)
             gh rc0 bytes g1 gh1 W); [lia | exact EL]. }
  unfold in_bytes in IB |- *. rewrite EI in IB.
  assert (II : Forall byte_ok (GzReadFacts.gz_avail_ii g ii)).
  { unfold GzReadFacts.gz_avail_ii.
    destruct (gz_avail_in g =? 0); [exact IB|]. destruct (gz_next_in g) as [q|q]; [|exact IB].
    destruct (q =? 0); [exact IB | apply fwd_copy_byte; exact IB]. }
  unfold GzReadFacts.gz_avail_tail in E1.
  destruct (rc0 =? -1); injection E1 as _ <-; cbn; apply write_at_Forall; assumption.
Qed.




Lemma gz_peak_le_ntick : forall es c, GzRunS.gz_peak c es <= c + Z.of_nat (GzRunS.gz_ntick es).
Proof.
  intros es; induction es as [|e es IH]; intros c; [cbn; lia|].
  destruct e; cbn [GzRunS.gz_peak GzRunS.gz_ntick]; pose proof (IH (c + 1)); pose proof (IH (c - 1)); pose proof (IH c); lia.
Qed.

Lemma gz_runLd_jtick : forall {A} (n : A -> Z) j j' garb (m : GH -> SMG A) own R,
  (forall a, n a <= j') -> GzRunFacts.gz_runLd n j garb m own R -> GzRunFacts.gz_runLd n j' garb m own R.
Proof.
  intros A n j j' garb m own R Hj H gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & K & Q & P & SW' & R0).
  exists a, gh', es.
  split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact EV|]. split; [exact T|].
  split; [exact K|]. split; [exact Q|].
  split; [pose proof (gz_peak_le_ntick es 0); specialize (Hj a); lia|]. split; [exact SW' | exact R0].
Qed.

Lemma gz_runLd_eqP : forall {A} (n : A -> Z) j garb (m : GH -> SMG A) own R (P : A -> Prop),
  GzRunFacts.gz_runLd n j garb m own R ->
  (forall gh a gh', SysState.sys_wf (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') -> P a) ->
  GzRunFacts.gz_runLd n j garb m own (fun a kept => R a kept /\ P a).
Proof.
  intros A n j garb m own R P H HP gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & K & Q & PK & SW' & R0).
  exists a, gh', es.
  split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact EV|]. split; [exact T|].
  split; [exact K|]. split; [exact Q|]. split; [exact PK|]. split; [exact SW'|]. split; [exact R0 | exact (HP gh a gh' SW E)].
Qed.

 
Lemma blks_strm_same : forall g z z' st st', gz_strm g = GzInf z st ->
  InflateState.is_self_blk st' = InflateState.is_self_blk st ->
  InflateState.is_window_blk st' = InflateState.is_window_blk st ->
  gz_blks (gz_set_strm (GzInf z' st') g) = gz_blks g.
Proof.
  intros g z z' st st' ES E1 E2. unfold gz_blks. destruct g. cbn in ES |- *. subst gz_strm.
  unfold gz_strm_blks, gz_inf_blks. rewrite E1, E2. reflexivity.
Qed.

 
Lemma blks_strm_new : forall g z z' st st' b, gz_strm g = GzInf z st ->
  InflateState.is_self_blk st' = InflateState.is_self_blk st ->
  InflateState.is_window_blk st = None -> InflateState.is_window_blk st' = Some b ->
  gz_blks (gz_set_strm (GzInf z' st') g) = gz_blks g ++ [b].
Proof.
  intros g z z' st st' b ES E1 W0 W1. unfold gz_blks. destruct g. cbn in ES |- *. subst gz_strm.
  unfold gz_strm_blks, gz_inf_blks, gz_oblk. rewrite E1, W0, W1. rewrite <- !app_assoc. reflexivity.
Qed.




Ltac rh_split2 H :=
  destruct H as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19).

Lemma rhinv_set_avail0 : forall g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (gz_set_avail_in 0 g).
Proof.
  intros g H. rh_split2 H.
  assert (N6 : 0 <= 0 <= gz_size g) by lia.
  assert (N7 : 0 < 0 -> exists q, gz_next_in g = GpBuf q /\ 0 <= q /\ q + 0 <= gz_size g) by lia.
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj N6 (conj N7 (conj R8 (conj R9 (conj R10 (conj R11
          (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 R19)))))))))))))))))).
Qed.

Lemma rhinv_set_junk : forall g v, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (gz_set_junk v g).
Proof.
  intros g v H. rh_split2 H.
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
          (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 R19)))))))))))))))))).
Qed.

Lemma rhinv_set_how_look : forall g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (gz_set_how LOOK g).
Proof.
  intros g H. rh_split2 H.
  assert (N2 : LOOK = LOOK \/ LOOK = COPY \/ LOOK = GZIP) by (left; reflexivity).
  assert (N12 : LOOK = GZIP -> exists z st, gz_strm g = GzInf z st) by (intros E; cbv in E; discriminate E).
  exact (conj R1 (conj N2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
          (conj N12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 R19)))))))))))))))))).
Qed.

 
Lemma rhinv_infl : forall g z st z' st' q k, GzReadM.gz_rhinv g -> gz_strm g = GzInf z st ->
  InflateCarDef.CAR st' /\ InflateCarReq.CARq st' /\ InflateCarReq.CARw st' /\ InflateState.is_head st' = 0 ->
  gz_next_in g = GpBuf q -> 0 <= q -> q + gz_avail_in g <= gz_size g -> 0 <= k <= gz_avail_in g ->
  GzReadM.gz_rhinv (gz_set_strm (GzInf z' st') (gz_set_avail_in (gz_avail_in g - k) (gz_set_next_in (GpBuf (q + k)) g))).
Proof.
  intros g z st z' st' q k H ES C4 NQ Q0 QA K. rh_split2 H.
  assert (N6 : 0 <= gz_avail_in g - k <= gz_size g) by lia.
  assert (N7 : 0 < gz_avail_in g - k ->
               exists q0, GpBuf (q + k) = GpBuf q0 /\ 0 <= q0 /\ q0 + (gz_avail_in g - k) <= gz_size g)
    by (intros _; exists (q + k); split; [reflexivity | lia]).
  assert (N12 : gz_how g = GZIP -> exists z0 st0, GzInf z' st' = GzInf z0 st0) by (intros _; exists z', st'; reflexivity).
  assert (N13 : 0 < gz_size g -> exists z0 st0, GzInf z' st' = GzInf z0 st0) by (intros _; exists z', st'; reflexivity).
  assert (N16 : gz_size g = 0 -> GzInf z' st' = GzNoStrm).
  { intros S0. rewrite (R16 S0) in ES. discriminate ES. }
  assert (N17 : forall z0 st0, GzInf z' st' = GzInf z0 st0 ->
                InflateCarDef.CAR st0 /\ InflateCarReq.CARq st0 /\ InflateCarReq.CARw st0 /\ InflateState.is_head st0 = 0).
  { intros z0 st0 E. injection E as _ <-. exact C4. }
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj N6 (conj N7 (conj R8 (conj R9 (conj R10 (conj R11
          (conj N12 (conj N13 (conj R14 (conj R15 (conj N16 (conj N17 (conj R18 R19)))))))))))))))))).
Qed.




Lemma wbits_range : forall st, GzReadCarS.car4 st -> GzReadCarS.wq st -> 8 <= InflateState.is_wbits st <= 15.
Proof.
  intros st (_ & Q & _ & _) (E & NZ). unfold InflateCarReq.CARq in Q. destruct Q as (WB & _ & LE & _).
  rewrite E. destruct WB as [Z0 | R8]; [exfalso; exact (NZ Z0) | lia].
Qed.

 
Lemma load_loop_pos : forall garb fuel fd len acc gh ret bytes gh',
  SysState.sys_wf (ZHooksS.gs_sys gh) -> Z.of_nat (length acc) <= len ->
  GzReadM.gz_load_loop (ZHooksS.hooksS garb) fuel fd len acc gh = Prog.MRet ((ret, bytes), gh') ->
  0 < ret -> (0 < length bytes)%nat.
Proof.
  intros garb fuel; induction fuel as [|f IH]; intros fd len acc gh ret bytes gh' W HL E P.
  { cbn in E. injection E as E1 _ _. lia. }
  cbn [GzReadM.gz_load_loop] in E. unfold ZIface.sbind in E. cbv zeta in E.
  set (get := Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) in E.
  assert (G0 : 0 <= get) by (unfold get, GzReadM.GZ_LOAD_MAX; lia).
  destruct (ZHooksS.gh_read (ZHooksS.hooksS garb) fd get gh) as [[[r bs] gh1]| | |] eqn:ER;
    cbn [Prog.mbind fst snd] in E; try discriminate E.
  destruct (gh_read_bytes garb fd get gh r bs gh1 W G0 ER) as [_ W1].
  assert (LB : 0 < r -> Z.of_nat (length bs) = r).
  { unfold ZHooksS.hooksS in ER. cbn [ZHooksS.gh_read] in ER. unfold ZHooksS.sys_read_step in ER.
    pose proof (GzReadFacts.sys_read_ret_len (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd get false W) as LN.
    destruct (SysState.sys_read (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd get false) as [[[r0 e'] bs0] s'].
    unfold ZIface.sret in ER. cbn in ER. injection ER as E1 E2 _. subst r0 bs0. exact LN. }
  destruct (r <=? 0) eqn:R0; try rewrite R0 in E; cbv beta iota in E.
  { unfold ZIface.sret in E. cbv beta in E. injection E as E1 _ _. apply Z.leb_le in R0. lia. }
  apply Z.leb_gt in R0.
  destruct (Z.of_nat (length acc) + r <? len) eqn:RL; try rewrite RL in E; cbv beta iota in E.
  - apply Z.ltb_lt in RL. specialize (LB R0).
    refine (IH fd len (acc ++ bs) gh1 ret bytes gh' W1 _ E P). rewrite length_app, Nat2Z.inj_add. lia.
  - unfold ZIface.sret in E. injection E as _ E2 _. subst bytes. rewrite length_app. specialize (LB R0). lia.
Qed.

 
Lemma load_m_eof : forall garb g len gh rc bytes g1 gh', SysState.sys_wf (ZHooksS.gs_sys gh) -> 0 <= len ->
  GzReadM.gz_load_m strerr gzerr (ZHooksS.hooksS garb) g len gh = Prog.MRet ((rc, bytes, g1), gh') ->
  rc <> -1 -> bytes = [] -> gz_again g1 = 0 -> gz_eof g1 <> 0.
Proof.
  intros garb g len gh rc bytes g1 gh' W L0 E RC B0 AG.
  unfold GzReadM.gz_load_m in E. cbv zeta in E. unfold ZIface.sbind in E.
  destruct (ZHooksS.gh_set_errno (ZHooksS.hooksS garb) 0 gh) as [[u gh0]| | |] eqn:E0;
    cbn [Prog.mbind fst snd] in E; try discriminate E.
  assert (S0 : ZHooksS.gs_sys gh0 = ZHooksS.gs_sys gh).
  { unfold ZHooksS.hooksS in E0. cbn [ZHooksS.gh_set_errno] in E0. unfold ZIface.sret in E0. cbn in E0.
    injection E0 as _ <-. reflexivity. }
  destruct (GzReadM.gz_load_loop (ZHooksS.hooksS garb) (S (Z.to_nat len)) (gz_fd g) len [] gh0)
    as [[[ret bs0] gh2]| | |] eqn:EL; cbn [Prog.mbind fst snd] in E; try discriminate E.
  cbv beta iota in E.
  destruct (ret <? 0) eqn:RN.
  - unfold ZIface.sbind in E.
    destruct (ZHooksS.gh_errno (ZHooksS.hooksS garb) gh2) as [[e gh3]| | |]; cbn [Prog.mbind fst snd] in E;
      try discriminate E.
    assert (ERR : forall g0 m, ZIface.sbind (GzErrorS.gz_error_h (ZHooksS.hooksS garb) g0 ZIface.Z_ERRNO m)
                                 (fun g2 => ZIface.sret (-1, bs0, g2)) gh3 <> Prog.MRet ((rc, bytes, g1), gh')).
    { intros g0 m X. unfold ZIface.sbind in X.
      destruct (GzErrorS.gz_error_h (ZHooksS.hooksS garb) g0 ZIface.Z_ERRNO m gh3) as [[g4 gh4]| | |];
        cbn [Prog.mbind fst snd] in X; try discriminate X.
      unfold ZIface.sret in X. injection X as X1 _ _ _. exact (RC (eq_sym X1)). }
    destruct (e =? SysState.EAGAIN).
    + destruct (negb (length bs0 =? 0)%nat).
      * unfold ZIface.sret in E. injection E as _ _ E3 _. subst g1. cbn in AG. discriminate AG.
      * exfalso. exact (ERR _ _ E).
    + exfalso. exact (ERR _ _ E).
  - destruct (ret =? 0) eqn:R0.
    + unfold ZIface.sret in E. injection E as _ _ E3 _. subst g1. cbn. lia.
    + unfold ZIface.sret in E. injection E as _ E2 _ _. subst bs0.
      apply Z.ltb_ge in RN. apply Z.eqb_neq in R0.
      assert (P : 0 < ret) by lia.
      assert (HL0 : Z.of_nat (length (@nil Z)) <= len) by (cbn; lia).
      assert (W0 : SysState.sys_wf (ZHooksS.gs_sys gh0)) by (rewrite S0; exact W).
      pose proof (load_loop_pos garb (S (Z.to_nat len)) (gz_fd g) len [] gh0 ret bytes gh2 W0 HL0 EL P) as LP.
      subst bytes. cbn in LP. lia.
Qed.

 
Lemma avail_eof : forall garb g gh rc g1 gh', SysState.sys_wf (ZHooksS.gs_sys gh) -> gz_in g <> None ->
  0 <= gz_avail_in g <= gz_size g ->
  GzReadM.gz_avail_m strerr gzerr (ZHooksS.hooksS garb) g gh = Prog.MRet ((rc, g1), gh') ->
  rc <> -1 -> gz_avail_in g1 = 0 -> gz_again g1 = 0 -> gz_eof g1 <> 0.
Proof.
  intros garb g gh rc g1 gh' W IN A0 E RC AI AG.
  destruct ((gz_err g =? Z_OK) || (gz_err g =? ZIface.Z_BUF_ERROR)) eqn:SER.
  2:{ rewrite (GzReadFacts.gz_avail_m_err strerr _ _ g gh) in E.
      - injection E as E1 _ _. exfalso. exact (RC (eq_sym E1)).
      - intros X. rewrite X in SER. cbn in SER. discriminate SER.
      - intros X. rewrite X in SER. cbn in SER. try rewrite orb_true_r in SER. discriminate SER. }
  assert (OK : gz_err g = ZIface.Z_OK \/ gz_err g = ZIface.Z_BUF_ERROR).
  { apply orb_true_iff in SER. destruct SER as [X|X]; apply Z.eqb_eq in X; [left | right]; exact X. }
  destruct (gz_eof g =? 0) eqn:EOF.
  2:{ apply Z.eqb_neq in EOF. rewrite (GzReadFacts.gz_avail_m_eof strerr _ _ g gh OK EOF) in E.
      injection E as _ <- _. exact EOF. }
  apply Z.eqb_eq in EOF.
  destruct (gz_in g) as [[bi ii]|] eqn:EI; [|exfalso; exact (IN eq_refl)].
  destruct (GzReadFacts.gz_avail_m_load strerr _ (ZHooksS.hooksS garb) g bi ii gh OK EOF EI) as (k & Ek & Hk).
  rewrite Ek in E.
  destruct (GzReadM.gz_load_m strerr gzerr (ZHooksS.hooksS garb) (gz_set_in (Some (bi, GzReadFacts.gz_avail_ii g ii)) g)
              (gz_size g - gz_avail_in g) gh) as [[[[rc0 bytes] g1'] gh1]| | |] eqn:EL;
    cbn [Prog.mbind] in E; try discriminate E.
  rewrite Hk in E. injection E as E1 _.
  unfold GzReadFacts.gz_avail_tail in E1.
  destruct (rc0 =? -1) eqn:R1; injection E1 as E2 E3; [exfalso; exact (RC (eq_sym E2))|].
  subst g1. cbn in AI, AG |- *.
  assert (L0 : 0 <= gz_size g - gz_avail_in g) by lia.
  apply (load_m_eof garb (gz_set_in (Some (bi, GzReadFacts.gz_avail_ii g ii)) g) (gz_size g - gz_avail_in g) gh rc0
           bytes g1' gh1 W L0 EL).
  - intros X. rewrite X in R1. discriminate R1.
  - destruct bytes as [|b bs]; [reflexivity | cbn in AI; lia].
  - exact AG.
Qed.




Lemma err_error_m : forall g e msg alloc,
  gz_err (gz_error_m g e msg alloc) = e \/ gz_err (gz_error_m g e msg alloc) = Z_MEM_ERROR.
Proof.
  intros g e [s|] alloc; cbn [gz_error_m]; [|left; reflexivity].
  destruct (e =? Z_MEM_ERROR); [left; reflexivity|]. destruct alloc; [left | right]; reflexivity.
Qed.

Lemma serious_error_m : forall g e msg alloc, GzReadM.gz_serious (gz_error_m g e msg alloc) = false ->
  gz_err (gz_error_m g e msg alloc) = e.
Proof.
  intros g e msg alloc S. destruct (err_error_m g e msg alloc) as [E|E]; [exact E|].
  unfold GzReadM.gz_serious in S. rewrite E in S. cbn in S. discriminate S.
Qed.

 
Lemma load_m_err : forall garb g len gh rc bytes g1 gh',
  GzReadM.gz_load_m strerr gzerr (ZHooksS.hooksS garb) g len gh = Prog.MRet ((rc, bytes, g1), gh') ->
  (rc = -1 -> GzReadM.gz_serious g1 = true) /\ (rc <> -1 -> gz_err g1 = gz_err g).
Proof.
  intros garb g len gh rc bytes g1 gh' E.
  unfold GzReadM.gz_load_m in E. cbv zeta in E. unfold ZIface.sbind in E.
  destruct (ZHooksS.gh_set_errno (ZHooksS.hooksS garb) 0 gh) as [[u gh0]| | |];
    cbn [Prog.mbind fst snd] in E; try discriminate E.
  destruct (GzReadM.gz_load_loop (ZHooksS.hooksS garb) (S (Z.to_nat len)) (gz_fd g) len [] gh0)
    as [[[ret bs0] gh2]| | |]; cbn [Prog.mbind fst snd] in E; try discriminate E.
  cbv beta iota in E.
  assert (SER : forall g0 m alloc, GzReadM.gz_serious (gz_error_m g0 ZIface.Z_ERRNO m alloc) = true).
  { intros g0 m alloc. destruct (GzReadM.gz_serious (gz_error_m g0 ZIface.Z_ERRNO m alloc)) eqn:S; [reflexivity|].
    pose proof (serious_error_m _ _ _ _ S) as E1. unfold GzReadM.gz_serious in S. rewrite E1 in S. cbn in S.
    discriminate S. }
  destruct (ret <? 0).
  - unfold ZIface.sbind in E.
    destruct (ZHooksS.gh_errno (ZHooksS.hooksS garb) gh2) as [[e gh3]| | |]; cbn [Prog.mbind fst snd] in E;
      try discriminate E.
    assert (ERR3 : forall g0 m, ZIface.sbind (GzErrorS.gz_error_h (ZHooksS.hooksS garb) g0 ZIface.Z_ERRNO m)
                                  (fun g2 => ZIface.sret (-1, bs0, g2)) gh3 = Prog.MRet ((rc, bytes, g1), gh') ->
                    rc = -1 /\ exists alloc, g1 = gz_error_m g0 ZIface.Z_ERRNO m alloc).
    { intros g0 m X. unfold ZIface.sbind in X.
      destruct (GzErrorS.gz_error_h (ZHooksS.hooksS garb) g0 ZIface.Z_ERRNO m gh3) as [[g4 gh4]| | |] eqn:EH;
        cbn [Prog.mbind fst snd] in X; try discriminate X.
      unfold ZIface.sret in X. injection X as X1 _ X3 _. split; [symmetry; exact X1|].
      subst g1. exact (GzReadFacts.gz_error_h_shape _ _ _ _ _ _ _ _ EH). }
    destruct (e =? SysState.EAGAIN); [destruct (negb (length bs0 =? 0)%nat)|].
    + unfold ZIface.sret in E. injection E as E1 _ E3 _. subst rc g1.
      split; [intros X; discriminate X | intros _; reflexivity].
    + destruct (ERR3 _ _ E) as (-> & alloc & ->). split; [intros _; apply SER | intros X; exfalso; exact (X eq_refl)].
    + destruct (ERR3 _ _ E) as (-> & alloc & ->). split; [intros _; apply SER | intros X; exfalso; exact (X eq_refl)].
  - destruct (ret =? 0); unfold ZIface.sret in E; injection E as E1 _ E3 _; subst rc g1;
      (split; [intros X; discriminate X | intros _; reflexivity]).
Qed.



Lemma avail_err : forall garb g gh rc g1 gh',
  GzReadM.gz_avail_m strerr gzerr (ZHooksS.hooksS garb) g gh = Prog.MRet ((rc, g1), gh') ->
  (rc = -1 -> GzReadM.gz_serious g1 = true) /\ (rc <> -1 -> gz_err g1 = gz_err g /\ GzReadM.gz_serious g = false).
Proof.
  intros garb g gh rc g1 gh' E.
  destruct ((gz_err g =? Z_OK) || (gz_err g =? ZIface.Z_BUF_ERROR)) eqn:SER.
  2:{ rewrite (GzReadFacts.gz_avail_m_err strerr _ _ g gh) in E.
      - injection E as E1 E2 _. subst rc g1. split; [intros _ | intros X; exfalso; exact (X eq_refl)].
        unfold GzReadM.gz_serious. rewrite SER. reflexivity.
      - intros X. rewrite X in SER. cbn in SER. discriminate SER.
      - intros X. rewrite X in SER. cbn in SER. try rewrite orb_true_r in SER. discriminate SER. }
  assert (NS : GzReadM.gz_serious g = false) by (unfold GzReadM.gz_serious; rewrite SER; reflexivity).
  assert (OK : gz_err g = ZIface.Z_OK \/ gz_err g = ZIface.Z_BUF_ERROR).
  { apply orb_true_iff in SER. destruct SER as [X|X]; apply Z.eqb_eq in X; [left | right]; exact X. }
  destruct (gz_eof g =? 0) eqn:EOF.
  2:{ apply Z.eqb_neq in EOF. rewrite (GzReadFacts.gz_avail_m_eof strerr _ _ g gh OK EOF) in E.
      injection E as E1 E2 _. subst rc g1. split; [intros X; discriminate X | intros _; split; [reflexivity | exact NS]]. }
  apply Z.eqb_eq in EOF.
  destruct (gz_in g) as [[bi ii]|] eqn:EI.
  2:{ unfold GzReadM.gz_avail_m in E. rewrite SER, EOF, EI in E. cbn in E. injection E as E1 E2 _. subst rc g1.
      split; [intros X; discriminate X | intros _; split; [reflexivity | exact NS]]. }
  destruct (GzReadFacts.gz_avail_m_load strerr _ (ZHooksS.hooksS garb) g bi ii gh OK EOF EI) as (k & Ek & Hk).
  rewrite Ek in E.
  destruct (GzReadM.gz_load_m strerr gzerr (ZHooksS.hooksS garb) (gz_set_in (Some (bi, GzReadFacts.gz_avail_ii g ii)) g)
              (gz_size g - gz_avail_in g) gh) as [[[[rc0 bytes] g1'] gh1]| | |] eqn:EL;
    cbn [Prog.mbind] in E; try discriminate E.
  rewrite Hk in E. injection E as E1 _.
  destruct (load_m_err garb _ _ gh rc0 bytes g1' gh1 EL) as (L1 & L2).
  unfold GzReadFacts.gz_avail_tail in E1.
  destruct (rc0 =? -1) eqn:R1; injection E1 as E2 E3; subst rc g1.
  - apply Z.eqb_eq in R1. split; [intros _ | intros X; exfalso; exact (X eq_refl)].
    specialize (L1 R1). unfold GzReadM.gz_serious in L1 |- *. cbn. exact L1.
  - apply Z.eqb_neq in R1. split; [intros X; discriminate X | intros _]. split; [|exact NS].
    cbn. rewrite (L2 R1). reflexivity.
Qed.




Definition dinv (g : gzst) : Prop := GzReadRun.gz_rhinvE g /\ 0 < gz_size g /\ GzReadRun.gz_rdW g.

 
Definition avail_facts (g : gzst) (a : Z * gzst) : Prop :=
  GzReadM.gz_rhinv (snd a) /\ in_bytes (snd a)
  /\ (fst a = -1 -> GzReadM.gz_serious (snd a) = true)
  /\ (fst a <> -1 -> gz_err (snd a) = gz_err g /\ GzReadM.gz_serious g = false)
  /\ (fst a <> -1 -> gz_avail_in (snd a) = 0 -> gz_again (snd a) = 0 -> gz_eof (snd a) <> 0).

Definition rrefill (g : gzst) (ra : Z * gzst) (kept : list N) : Prop :=
  dinv (snd ra) /\ Permutation (gz_blks (snd ra)) kept /\ gz_self (snd ra) = gz_self g
  /\ gz_have (snd ra) = gz_have g /\ gz_strm (snd ra) = gz_strm g /\ gz_size (snd ra) = gz_size g
  /\ (fst ra = -1 -> GzReadM.gz_serious (snd ra) = true)
  /\ (fst ra <> -1 -> gz_err (snd ra) = gz_err g)
  /\ (fst ra <> -1 -> gz_avail_in (snd ra) = 0 ->
        GzReadM.gz_serious g = false /\ (gz_again (snd ra) = 0 -> gz_eof (snd ra) <> 0)).

Lemma refill_run : forall garb g K, dinv g -> Permutation (gz_blks g) K ->
  GzRunFacts.gz_runLd n_rc 1 garb
    (fun hk => if gz_avail_in g =? 0 then GzReadM.gz_avail_m strerr gzerr hk g else ZIface.sret (0, g)) K
    (rrefill g).
Proof.
  intros garb g K D P. destruct (gz_avail_in g =? 0) eqn:A0; cbv beta iota.
  2:{ apply gz_runLd_ret; [unfold n_rc; cbn; lia | lia |].
      apply Z.eqb_neq in A0. unfold rrefill; cbn [fst snd].
      split; [exact D|]. split; [exact P|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [intros X; discriminate X|]. split; [intros _; reflexivity|].
      intros _ X. exfalso. exact (A0 X). }
  apply Z.eqb_eq in A0.
  pose proof D as ((RH & MO) & S0 & ((WB & IB) & WQ & UI)).
  pose proof (ilt_of_rhinvE g (conj RH MO)) as IL.
  pose proof RH as (_ & _ & R3 & _ & _ & R6 & _).
  assert (IN : gz_in g <> None).
  { destruct R3 as [(Z0 & _) | (_ & bi & ii & bo & oo & EI & _)]; [lia | rewrite EI; discriminate]. }
  apply (GzRunFacts.gz_runLd_weaken n_rc n_rc 1 1 garb _ K
           (fun a kept => ravail g a kept /\ avail_facts g a) (rrefill g)); [intros a; lia | lia | |].
  2:{ apply (GzRunFacts.gz_runLd_perm n_rc 1 garb _ (gz_blks g) K); [exact P | |].
      - intros a k k' Pk (R & F). split; [|exact F]. destruct R as (Pa & R'). exact (conj (perm_trans Pa Pk) R').
      - apply gz_runLd_eqP; [apply gz_avail_runLd2; exact IL|].
        intros gh [rc g1] gh' W E. unfold avail_facts. cbn [fst snd].
        destruct (GzReadFacts.gz_avail_m_rhinv strerr garb g gh rc g1 gh' RH S0 E) as [_ R1].
        destruct (avail_err garb g gh rc g1 gh' E) as (E1 & E2).
        split; [exact R1|]. split; [exact (avail_in_bytes garb g gh rc g1 gh' W IB (proj2 R6) E)|].
        split; [exact E1|]. split; [exact E2|].
        intros RC AI AG. exact (avail_eof garb g gh rc g1 gh' W IN R6 E RC AI AG). }
  intros [rc g1] kept (RA & F). unfold ravail in RA. cbn [fst snd] in RA |- *.
  destruct RA as (Pk & IL1 & S1 & Z1 & O1 & T1 & I1 & H1 & W1 & D1 & J1 & PB1).
  destruct F as (R1 & IB1 & F1 & F2 & F3). cbn [fst snd] in R1, IB1, F1, F2, F3.
  unfold rrefill. cbn [fst snd].
  split.
  { split; [exact (conj R1 (proj1 IL1))|]. split; [lia|].
    unfold GzReadRun.gz_rdW, GzReadRun.gz_rdWB, GzReadRun.gz_wq, GzReadRun.gz_ui. rewrite T1.
    split; [split; [exact WB | exact IB1] | split; [exact WQ | exact UI]]. }
  split; [exact Pk|]. split; [exact S1|]. split; [exact H1|]. split; [exact T1|]. split; [exact Z1|].
  split; [exact F1|]. split; [intros RC; exact (proj1 (F2 RC))|].
  intros RC AI. split; [exact (proj2 (F2 RC)) | intros AG; exact (F3 RC AI AG)].
Qed.

 
Lemma in_bytes_len : forall g bi ii q, gz_in g = Some (bi, ii) -> gz_next_in g = GpBuf q -> 0 <= q ->
  0 <= gz_avail_in g -> q + gz_avail_in g <= Z.of_nat (length ii) ->
  ZIface.zlength (GzReadM.gz_in_bytes g) = gz_avail_in g.
Proof.
  intros g bi ii q EI EQ Q0 A0 QA. unfold GzReadM.gz_in_bytes, ZIface.zlength. rewrite EI, EQ.
  rewrite length_firstn, length_skipn. lia.
Qed.

Lemma in_bytes_ok : forall g, in_bytes g -> Forall (fun b => 0 <= b < 256) (GzReadM.gz_in_bytes g).
Proof.
  intros g IB. unfold GzReadM.gz_in_bytes. unfold in_bytes in IB.
  destruct (gz_in g) as [[bi ii]|]; [|constructor]. destruct (gz_next_in g) as [q|q]; [|constructor].
  apply Forall_firstn_z, Forall_skipn_z. exact IB.
Qed.




Lemma zmsg_short : forall id, (length (ZApiMisc.zmsg id) <= 40)%nat.
Proof.
  intros id. unfold ZApiMisc.zmsg. destruct (id <? 0); [cbn; lia|].
  assert (H : Forall (fun s => (length (ZApiMisc.cbytes s) <= 40)%nat) (String.EmptyString :: ZApiMisc.zmsg_table)).
  { repeat constructor; apply Nat.leb_le; vm_compute; reflexivity. }
  rewrite Forall_forall in H. apply H.
  destruct (nth_in_or_default (Z.to_nat id) ZApiMisc.zmsg_table String.EmptyString) as [Hin | Hd];
    [right; exact Hin | rewrite Hd; left; reflexivity].
Qed.

Definition winb (st : InflateState.inflate_state) : Z :=
  match InflateState.is_window_blk st with Some _ => 0 | None => 1 end.

Lemma nhm_win : forall st own x kept, rhm st own x kept ->
  winb (fst (fst x)) <= winb st /\ n_hm st x <= winb st - winb (fst (fst x)) + 1
  /\ (ZIface.zr_rc (snd (fst x)) <> ZIface.Z_MEM_ERROR -> n_hm st x = winb st - winb (fst (fst x))).
Proof.
  intros st own [[st' zr] hd] kept (S & W). cbn [fst snd] in *. unfold n_hm, winb. cbn [fst snd].
  destruct W as [(W1 & _) | (W0 & b & W1 & _)].
  - rewrite W1. destruct (InflateState.is_window_blk st) as [w|]; [split; [lia|]; split; [lia | intros _; lia]|].
    destruct (ZIface.zr_rc zr =? ZIface.Z_MEM_ERROR) eqn:M.
    + apply Z.eqb_eq in M. split; [lia|]. split; [lia|]. intros X. exfalso. exact (X M).
    + split; [lia|]. split; [lia|]. intros _. lia.
  - rewrite W0, W1. split; [lia|]. split; [lia | intros _; lia].
Qed.

Definition ret_ok (x : Z) : bool := (x =? Z_OK) || (x =? ZIface.Z_STREAM_END).
Definition msgbit (g : gzst) (r : Z * list Z * gzst) : Z :=
  if ret_ok (fst (fst r)) then
    (if (GzReadRun.gz_atE (snd r) && negb (GzReadM.gz_serious (snd r)))
        || (GzReadM.gz_serious (snd r) && negb (GzReadM.gz_serious g) && GzReadRun.gz_atE (snd r)) then 1 else 0)
  else 1.
Definition n_dl (g : gzst) (r : Z * list Z * gzst) : Z :=
  GzReadRun.gz_nowin g - GzReadRun.gz_nowin (snd r) + msgbit g r.
Definition rdl (g : gzst) (had : Z) (r : Z * list Z * gzst) (kept : list N) : Prop :=
  dinv (snd r) /\ Permutation (gz_blks (snd r)) kept /\ gz_self (snd r) = gz_self g
  /\ Z.of_nat (length (snd (fst r))) <= had /\ gz_have (snd r) = gz_have g
  /\ GzReadRun.gz_nowin (snd r) <= GzReadRun.gz_nowin g /\ gz_size (snd r) = gz_size g.

Lemma msgbit_range : forall g r, 0 <= msgbit g r <= 1.
Proof. intros g r. unfold msgbit. destruct (ret_ok _); [destruct (_ || _)|]; lia. Qed.
Lemma nowin_range : forall g, 0 <= GzReadRun.gz_nowin g <= 1.
Proof.
  intros g. unfold GzReadRun.gz_nowin. destruct (gz_strm g); [lia | lia |].
  destruct (InflateState.is_window_blk _); lia.
Qed.

 
Lemma gz_runLd_bindS : forall {A B} (n1 : A -> Z) (N : B -> Z) j1 j2 j garb (m : GH -> SMG A)
    (k : A -> GH -> SMG B) own R1 R,
  0 <= j2 -> j1 + j2 <= j ->
  GzRunFacts.gz_runLd n1 j1 garb m own R1 ->
  (forall a kept, R1 a kept -> GzRunFacts.gz_runLd (fun b => N b - n1 a) j2 garb (k a) kept R) ->
  GzRunFacts.gz_runLd N j garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) own R.
Proof.
  intros A B n1 N j1 j2 j garb m k own R1 R J2 HJ H1 H2.
  apply (gz_runLd_bind2 n1 (fun a b => N b - n1 a) N j1 j2 j garb m k own R1 R J2 HJ H1).
  intros a kept HR. apply (GzRunFacts.gz_runLd_weaken (fun b => N b - n1 a) (fun b => N b - n1 a) j2 j2 garb (k a)
                             kept R); [intros b; lia | lia | | exact (H2 a kept HR)].
  intros b kept' Hb. split; [exact Hb | lia].
Qed.

 
Lemma error_m_keep : forall g e msg alloc,
  gz_self (gz_error_m g e msg alloc) = gz_self g /\ gz_have (gz_error_m g e msg alloc) = gz_have g
  /\ gz_strm (gz_error_m g e msg alloc) = gz_strm g /\ gz_size (gz_error_m g e msg alloc) = gz_size g
  /\ gz_in (gz_error_m g e msg alloc) = gz_in g /\ gz_eof (gz_error_m g e msg alloc) = gz_eof g
  /\ gz_avail_in (gz_error_m g e msg alloc) = gz_avail_in g.
Proof.
  intros g e msg alloc. destruct (GzErrorRun.gz_error_m_errmsg g e msg alloc) as (e' & m & E & _ & _). rewrite E.
  repeat split; reflexivity.
Qed.

 
Lemma dinv_error_m : forall g e msg alloc, dinv g ->
  In e [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR;
        ZIface.Z_MEM_ERROR] ->
  dinv (gz_error_m g e msg alloc).
Proof.
  intros g e msg alloc ((RH & MO) & S0 & ((WB & IB) & WQ & UI)) He.
  destruct (error_m_keep g e msg alloc) as (_ & _ & T & Z & I & _).
  split; [split; [apply GzReadFacts.rhinv_error_m; [exact RH | exact He] | apply msgok_error_m]|].
  split; [rewrite Z; exact S0|].
  unfold GzReadRun.gz_rdW, GzReadRun.gz_rdWB, GzReadRun.gz_wq, GzReadRun.gz_ui. rewrite T, I.
  exact (conj (conj WB IB) (conj WQ UI)).
Qed.




From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadCarPf.

Lemma msgbit_notok : forall g r, ret_ok (fst (fst r)) = false -> msgbit g r = 1.
Proof. intros g r E. unfold msgbit. rewrite E. reflexivity. Qed.
Lemma msgbit_atE : forall g r, GzReadRun.gz_atE (snd r) = true -> GzReadM.gz_serious (snd r) = false -> msgbit g r = 1.
Proof. intros g r A S. unfold msgbit. destruct (ret_ok _); [rewrite A, S; reflexivity | reflexivity]. Qed.
Lemma msgbit_newser : forall g r, GzReadM.gz_serious (snd r) = true -> GzReadM.gz_serious g = false ->
  GzReadRun.gz_atE (snd r) = true -> msgbit g r = 1.
Proof.
  intros g r S S0 A. unfold msgbit. destruct (ret_ok _); [rewrite S, S0, A; reflexivity|].
  reflexivity.
Qed.

Lemma serious_not_ok : forall g, GzReadM.gz_rhinv g -> GzReadM.gz_serious g = true -> ret_ok (gz_err g) = false.
Proof.
  intros g RH S. rh_split2 RH. unfold GzReadM.gz_serious in S. unfold ret_ok.
  destruct (gz_err g =? Z_OK) eqn:E0; [cbn in S; discriminate S|]. cbn [orb]. apply Z.eqb_neq. intros E1.
  rewrite E1 in R18. cbv in R18. repeat (destruct R18 as [R18|R18]; [discriminate R18|]). exact R18.
Qed.

Lemma decomp_loop_run : forall (UIH : GzReadCarS.gz_inflate_hm_ui_stmt) garb fuel had ret acc g K,
  dinv g -> Permutation (gz_blks g) K -> Z.of_nat (length acc) <= had -> had < 2 ^ 32 ->
  GzRunFacts.gz_runLd (n_dl g) (3 * Z.of_nat fuel) garb
    (fun hk => GzReadM.gz_decomp_loop strerr gzerr hk fuel had ret acc g) K (rdl g had).
Proof.
  intros UIH garb fuel. induction fuel as [|f IH]; intros had ret acc g K D P HA HH.
  { cbn [GzReadM.gz_decomp_loop]. apply gz_runLd_ret; [unfold n_dl; cbn [snd]; pose proof (msgbit_range g (ret, acc, g)); lia
                                                     | lia |].
    unfold rdl; cbn [fst snd]. split; [exact D|]. split; [exact P|]. split; [reflexivity|]. split; [exact HA|].
    split; [reflexivity|]. split; [lia | reflexivity]. }
  cbn [GzReadM.gz_decomp_loop]. cbv zeta.
  eapply (gz_runLd_bindS n_rc (n_dl g) 1 (3 * Z.of_nat f + 2) (3 * Z.of_nat (S f)) garb); [lia | lia |
    apply refill_run; [exact D | exact P] |].
  intros [rc g1] K1 RF. cbv beta iota.
  destruct RF as (D1 & P1 & S1 & H1 & T1 & Z1 & F1 & F2 & F3). cbn [fst snd] in D1, P1, S1, H1, T1, Z1, F1, F2, F3.
  pose proof D1 as ((RH1 & MO1) & SZ1 & ((WB1 & IB1) & WQ1 & UI1)).
  assert (NW1 : GzReadRun.gz_nowin g1 = GzReadRun.gz_nowin g) by (unfold GzReadRun.gz_nowin; rewrite T1; reflexivity).
  pose proof (nowin_range g) as NWR.
  destruct (rc =? -1) eqn:RC.
  { apply Z.eqb_eq in RC. specialize (F1 RC).
    apply gz_runLd_ret; [| lia |].
    - unfold n_dl, n_rc. cbn [fst snd]. rewrite (msgbit_notok g (gz_err g1, acc, g1) (serious_not_ok g1 RH1 F1)).
      rewrite RC, NW1. cbn. lia.
    - unfold rdl; cbn [fst snd]. split; [exact D1|]. split; [exact P1|]. split; [exact S1|]. split; [exact HA|].
      split; [exact H1|]. split; [lia | exact Z1]. }
  assert (NR : n_rc (rc, g1) = 0) by (unfold n_rc; cbn [fst]; rewrite RC; reflexivity).
  rewrite NR. apply Z.eqb_neq in RC.
  destruct (gz_avail_in g1 =? 0) eqn:AI1.
  {  
    apply Z.eqb_eq in AI1. destruct (F3 RC AI1) as (NSg & EOF).
    destruct (gz_again g1 =? 0) eqn:AG1.
    - apply Z.eqb_eq in AG1. specialize (EOF AG1).
      eapply (gz_runLd_bindS (fun _ => 1) (fun b => n_dl g b - 0) 1 0 (3 * Z.of_nat f + 2) garb); [lia | lia | |].
      + apply GzRunFacts.gz_runLd_of_runL. apply GzErrorRun.gz_error_runL; [exact MO1 | exact P1 |].
        intros s Es b. injection Es as <-. apply req_ok_msg; [exact (GzReadM.gz_rhinv_path g1 RH1)|].
        apply Nat.leb_le; vm_compute; reflexivity.
      + intros g2 K2 (P2 & alloc & ->). cbv beta.
        destruct (error_m_keep g1 ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc)
          as (Es & Eh & Et & Ez & Ei & Ee & Ea).
        assert (NW2 : GzReadRun.gz_nowin (gz_error_m g1 ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc)
                      = GzReadRun.gz_nowin g) by (unfold GzReadRun.gz_nowin; rewrite Et, T1; reflexivity).
        apply gz_runLd_ret; [| lia |].
        * assert (MB : msgbit g (ret, acc, gz_error_m g1 ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc) = 1).
          { destruct (err_error_m g1 ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc) as [E|E].
            - apply msgbit_atE; cbn [snd].
              + unfold GzReadRun.gz_atE. rewrite Ee, Ea, AI1. apply Z.eqb_neq in EOF. rewrite EOF. reflexivity.
              + unfold GzReadM.gz_serious. rewrite E. reflexivity.
            - apply msgbit_newser; [cbn [snd]; unfold GzReadM.gz_serious; rewrite E; reflexivity | exact NSg |].
              cbn [snd]. unfold GzReadRun.gz_atE. rewrite Ee, Ea, AI1. apply Z.eqb_neq in EOF. rewrite EOF. reflexivity. }
          unfold n_dl. cbn [snd]. rewrite MB, NW2. lia.
        * unfold rdl; cbn [fst snd]. split; [apply dinv_error_m; [exact D1 | cbn; tauto]|].
          split; [exact P2|]. split; [rewrite Es; exact S1|]. split; [exact HA|]. split; [rewrite Eh; exact H1|]. split; [lia | rewrite Ez; exact Z1].
    - eapply (gz_runLd_bindS (fun _ => 0) (fun b => n_dl g b - 0) 0 0 (3 * Z.of_nat f + 2) garb); [lia | lia | |].
      + apply gz_runLd_ret with (R := fun g2 kept => g2 = g1 /\ kept = K1); [lia | lia | split; reflexivity].
      + intros g2 K2 (-> & ->). apply gz_runLd_ret; [| lia |].
        * unfold n_dl. cbn [snd]. rewrite NW1. pose proof (msgbit_range g (ret, acc, g1)). lia.
        * unfold rdl; cbn [fst snd]. split; [exact D1|]. split; [exact P1|]. split; [exact S1|]. split; [exact HA|].
          split; [exact H1|]. split; [lia | exact Z1]. }
  apply Z.eqb_neq in AI1.
  pose proof RH1 as (_ & _ & R3 & _ & _ & R6 & R7 & _ & _ & _ & _ & _ & R13 & _ & R15 & _ & R17 & R18 & R19).
  destruct (R7 ltac:(lia)) as (q0 & EQ & Q0 & QA).
  destruct R3 as [(Z0 & _) | (_ & bi & ii & bo & oo & EI & LI & EO & LO)]; [lia|].
  destruct (gz_strm g1) as [|z ds|z st] eqn:ES.
  1,2: exfalso; destruct (R13 SZ1) as (z' & st' & X); try rewrite ES in X; discriminate X.
  pose proof (R17 z st ltac:(first [exact ES | reflexivity])) as C4.
  destruct (WB1 z st ltac:(first [exact ES | reflexivity])) as (WBst & ZRz).
  pose proof (WQ1 z st ltac:(first [exact ES | reflexivity])) as WQst.
  pose proof (UI1 z st ltac:(first [exact ES | reflexivity])) as UIst.
  assert (LEN : ZIface.zlength (GzReadM.gz_in_bytes g1) = gz_avail_in g1)
    by (apply (in_bytes_len g1 bi ii q0 EI EQ Q0); lia).
  assert (LEN' : Z.of_nat (length (GzReadM.gz_in_bytes g1)) <= 65536) by (unfold ZIface.zlength in LEN; lia).
  assert (ZC : InflateInvCall.zcall_ok (ZIface.mkZCall (GzReadM.gz_in_bytes g1) (had - Z.of_nat (length acc)) z)).
  { unfold InflateInvCall.zcall_ok. cbn [ZIface.zc_input ZIface.zc_avail_out ZIface.zc_strm].
    unfold GzReadCarS.zrng in ZRz. destruct ZRz as (Z1' & Z2' & Z3' & Z4').
    split; [apply in_bytes_ok; exact IB1|]. split; [rewrite LEN; lia|]. split; [lia|].
    exact (conj Z1' (conj Z2' (conj Z3' Z4'))). }
  assert (NWg : GzReadRun.gz_nowin g = winb st)
    by (rewrite <- NW1; unfold GzReadRun.gz_nowin, winb; rewrite ES; reflexivity).
  rewrite EQ. cbv beta iota.
  eapply (gz_runLd_bindS (n_hm st) (fun b => n_dl g b - 0) 1 (3 * Z.of_nat f + 1) (3 * Z.of_nat f + 2) garb);
    [lia | lia | |].
  { apply gz_runLd_eqP with
      (P := fun x => GzReadCarS.car4 (fst (fst x)) /\ GzReadCarS.wb (fst (fst x))
             /\ GzReadCarS.zrng (ZIface.zr_strm (snd (fst x))) /\ GzReadCarS.wq (fst (fst x))
             /\ InflateInvCall.UI (fst (fst x)) /\ 0 <= ZIface.zr_consumed (snd (fst x))
             /\ InflateResFacts.res_facts (ZIface.zlength (GzReadM.gz_in_bytes g1)) (had - Z.of_nat (length acc))
                  (snd (fst x))).
    - apply gz_runLd_hm. exact (wbits_range st C4 WQst).
    - intros gh [[st' zr] hd'] gh' W E. cbn [fst snd]. cbv beta in E.
      pose proof (GzReadCarPf.gz_inflate_hm_car_zc _ _ _ _ _ _ _ _ _ _ _ C4 LEN' ZC E) as C4'.
      destruct (GzReadCarPf.gz_inflate_hm_wb_zc _ _ _ _ _ _ _ _ _ _ _ WBst LEN' ZC E) as (_ & WB').
      pose proof (GzReadCarPf.gz_inflate_hm_zrng _ _ _ _ _ _ _ _ _ _ _ C4 LEN' ZC E) as ZR'.
      pose proof (gz_inflate_hm_wq _ _ _ _ _ _ _ _ _ _ _ WQst E) as WQ'.
      destruct (UIH _ _ _ _ _ _ _ _ _ _ _ C4 UIst LEN' ZC E) as (UI' & K0).
      pose proof (GzReadCarPf.hm_res _ _ _ _ _ _ _ _ _ _ _ C4 LEN' ZC E) as RES.
      exact (conj C4' (conj WB' (conj ZR' (conj WQ' (conj UI' (conj K0 RES)))))). }
  intros [[st' zr] hd'] K2 (RHM & C4' & WB' & ZR' & WQ' & UI' & K0 & RES). cbn [fst snd] in C4', WB', ZR', WQ', UI', K0, RES.
  cbv beta iota.
  destruct (nhm_win st K1 ((st', zr), hd') K2 RHM) as (NWle & NHle & NHeq). cbn [fst snd] in NWle, NHle, NHeq.
  destruct RES as (_ & _ & _ & _ & _ & (Km & Kp) & (O0 & O1) & _).
  assert (KZ : 0 <= ZIface.zr_consumed zr <= gz_avail_in g1) by (rewrite LEN in Kp; lia).
  assert (LACC : Z.of_nat (length (acc ++ ZIface.zr_output zr)) <= had).
  { rewrite length_app, Nat2Z.inj_add. unfold ZIface.zlength in O1. lia. }
  set (g2c := gz_set_strm (GzInf (ZIface.zr_strm zr) st')
                (gz_set_avail_in (gz_avail_in g1 - ZIface.zr_consumed zr)
                   (gz_set_next_in (GpBuf (q0 + ZIface.zr_consumed zr)) g1))).
  assert (RHc : GzReadM.gz_rhinv g2c)
    by exact (rhinv_infl g1 z st (ZIface.zr_strm zr) st' q0 (ZIface.zr_consumed zr) RH1 ES C4' EQ Q0 QA KZ).
  assert (Dc : dinv g2c).
  { split; [exact (conj RHc MO1)|]. split; [exact SZ1|].
    unfold GzReadRun.gz_rdW, GzReadRun.gz_rdWB, GzReadRun.gz_wq, GzReadRun.gz_ui.
    split; [split; [|exact IB1] | split].
    - intros z0 st0 E0. cbn in E0. injection E0 as <- <-. exact (conj WB' ZR').
    - intros z0 st0 E0. cbn in E0. injection E0 as <- <-. exact WQ'.
    - intros z0 st0 E0. cbn in E0. injection E0 as <- <-. exact UI'. }
  assert (Pc : Permutation (gz_blks g2c) K2).
  { destruct RHM as (SB & [(WW & ->) | (W0 & b & W1 & ->)]); cbn [fst snd] in SB.
    - unfold g2c. rewrite (blks_strm_same (gz_set_avail_in (gz_avail_in g1 - ZIface.zr_consumed zr)
                       (gz_set_next_in (GpBuf (q0 + ZIface.zr_consumed zr)) g1)) z (ZIface.zr_strm zr) st st');
        [exact P1 | exact ES | exact SB | exact WW].
    - unfold g2c. rewrite (blks_strm_new (gz_set_avail_in (gz_avail_in g1 - ZIface.zr_consumed zr)
                       (gz_set_next_in (GpBuf (q0 + ZIface.zr_consumed zr)) g1)) z (ZIface.zr_strm zr) st st' b);
        [apply Permutation_app_tail; exact P1 | exact ES | exact SB | exact W0 | exact W1]. }
  match goal with |- context [if 0 <? ?L then gz_set_junk 0 ?G else ?G] =>
    remember (if 0 <? L then gz_set_junk 0 G else G) as g2 eqn:EG2 end.
  assert (D2 : dinv g2).
  { rewrite EG2. destruct (0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr))); [|exact Dc].
    destruct Dc as ((RHx & MOx) & S0x & Wx). exact (conj (conj (rhinv_set_junk g2c 0 RHx) MOx) (conj S0x Wx)). }
  assert (P2 : Permutation (gz_blks g2) K2)
    by (rewrite EG2; destruct (0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr))); exact Pc).
  assert (S2 : gz_self g2 = gz_self g1)
    by (rewrite EG2; destruct (0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr))); reflexivity).
  assert (H2 : gz_have g2 = gz_have g1)
    by (rewrite EG2; destruct (0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr))); reflexivity).
  assert (E2 : gz_err g2 = gz_err g1)
    by (rewrite EG2; destruct (0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr))); reflexivity).
  assert (N2 : GzReadRun.gz_nowin g2 = winb st')
    by (rewrite EG2; destruct (0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr))); reflexivity).
  assert (Z2 : gz_size g2 = gz_size g1)
    by (rewrite EG2; destruct (0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr))); reflexivity).
  assert (MO2 : GzReadRun.gz_msgok g2) by exact (proj2 (proj1 D2)).
  assert (PO2 : GzPathS.gz_path_ok g2) by exact (GzReadM.gz_rhinv_path g2 (proj1 (proj1 D2))).
  assert (SER : GzReadM.gz_serious g2 = GzReadM.gz_serious g)
    by (unfold GzReadM.gz_serious; rewrite E2, (F2 RC); reflexivity).
  clear EG2.
  destruct ((ZIface.zr_rc zr =? ZIface.Z_STREAM_ERROR) || (ZIface.zr_rc zr =? ZIface.Z_NEED_DICT)) eqn:B1;
    cbv iota.
  { assert (NM : ZIface.zr_rc zr <> ZIface.Z_MEM_ERROR) by (intros X; rewrite X in B1; cbn in B1; discriminate B1).
    assert (NOK : ret_ok (ZIface.zr_rc zr) = false)
      by (apply orb_true_iff in B1; destruct B1 as [X|X]; apply Z.eqb_eq in X; rewrite X; reflexivity).
    eapply (gz_runLd_bindS (fun _ => 1) _ 1 0 (3 * Z.of_nat f + 1) garb); [lia | lia | |].
    - apply GzRunFacts.gz_runLd_of_runL. apply GzErrorRun.gz_error_runL; [exact MO2 | exact P2 |].
      intros s Es b. injection Es as <-. apply req_ok_msg; [exact PO2 | apply Nat.leb_le; vm_compute; reflexivity].
    - intros g3 K3 (P3 & alloc & ->). cbv beta.
      destruct (error_m_keep g2 ZIface.Z_STREAM_ERROR (Some GzReadM.msg_inflate_corrupt) alloc)
        as (Es & Eh & Et & Ez & _ & _ & _).
      apply gz_runLd_ret; [| lia |].
      + unfold n_dl. cbn [fst snd]. rewrite msgbit_notok by exact NOK.
        unfold GzReadRun.gz_nowin at 2. rewrite Et. fold (GzReadRun.gz_nowin g2). rewrite N2, NWg, (NHeq NM). lia.
      + unfold rdl. cbn [fst snd]. split; [apply dinv_error_m; [exact D2 | cbn; tauto]|].
        split; [exact P3|]. split; [rewrite Es, S2; exact S1|]. split; [exact LACC|].
        split; [rewrite Eh, H2; exact H1|].
        split; [unfold GzReadRun.gz_nowin at 1; rewrite Et; fold (GzReadRun.gz_nowin g2); rewrite N2, NWg; exact NWle
               | rewrite Ez, Z2; exact Z1]. }
  destruct (ZIface.zr_rc zr =? ZIface.Z_MEM_ERROR) eqn:B2; cbv iota.
  { apply Z.eqb_eq in B2.
    eapply (gz_runLd_bindS (fun _ => 0) _ 0 0 (3 * Z.of_nat f + 1) garb); [lia | lia | |].
    - apply GzRunFacts.gz_runLd_of_runL. apply GzWriteRunPf.gz_error_mem_runL; [exact MO2 | exact P2].
    - intros g3 K3 (P3 & ->). cbv beta.
      destruct (error_m_keep g2 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom) None) as (Es & Eh & Et & Ez & _ & _ & _).
      apply gz_runLd_ret; [| lia |].
      + unfold n_dl. cbn [fst snd]. rewrite msgbit_notok by (rewrite B2; reflexivity).
        unfold GzReadRun.gz_nowin at 2. rewrite Et. fold (GzReadRun.gz_nowin g2). rewrite N2, NWg. lia.
      + unfold rdl. cbn [fst snd]. split; [apply dinv_error_m; [exact D2 | cbn; tauto]|].
        split; [exact P3|]. split; [rewrite Es, S2; exact S1|]. split; [exact LACC|].
        split; [rewrite Eh, H2; exact H1|].
        split; [unfold GzReadRun.gz_nowin at 1; rewrite Et; fold (GzReadRun.gz_nowin g2); rewrite N2, NWg; exact NWle
               | rewrite Ez, Z2; exact Z1]. }
  assert (NM : ZIface.zr_rc zr <> ZIface.Z_MEM_ERROR) by (intros X; rewrite X in B2; cbn in B2; discriminate B2).
  destruct (ZIface.zr_rc zr =? ZIface.Z_DATA_ERROR) eqn:B3; cbv iota.
  { apply Z.eqb_eq in B3.
    destruct (gz_junk g2 =? 1) eqn:J1; cbv iota.
    - apply gz_runLd_ret; [| lia |].
      + unfold n_dl. cbn [fst snd]. pose proof (msgbit_range g (Z_OK, acc ++ ZIface.zr_output zr,
          gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g2)))).
        change (GzReadRun.gz_nowin (gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g2))))
          with (GzReadRun.gz_nowin g2).
        rewrite N2, NWg, (NHeq NM). lia.
      + unfold rdl. cbn [fst snd].
        split.
        { destruct D2 as ((RHx & MOx) & S0x & Wx).
          exact (conj (conj (rhinv_set_how_look _ (GzReadFacts.rhinv_set_eof1 _ (rhinv_set_avail0 _ RHx))) MOx)
                      (conj S0x Wx)). }
        split; [exact P2|]. split; [rewrite <- S1; exact S2|]. split; [exact LACC|].
        split; [rewrite <- H1; exact H2|].
        change (GzReadRun.gz_nowin (gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g2))))
          with (GzReadRun.gz_nowin g2).
        split; [rewrite N2, NWg; exact NWle | cbn [gz_size gz_set_how gz_set_eof gz_set_avail_in]; rewrite Z2; exact Z1].
    - eapply (gz_runLd_bindS (fun _ => 1) _ 1 0 (3 * Z.of_nat f + 1) garb); [lia | lia | |].
      + apply GzRunFacts.gz_runLd_of_runL. apply GzErrorRun.gz_error_runL; [exact MO2 | exact P2 |].
        intros s Es b. injection Es as Es. subst s. apply req_ok_msg; [exact PO2|].
        match goal with |- context [if ?c then _ else _] => destruct c end;
          [apply Nat.leb_le; vm_compute; reflexivity | apply zmsg_short].
      + intros g3 K3 (P3 & alloc & ->). cbv beta.
        match goal with |- context [gz_error_m g2 ZIface.Z_DATA_ERROR ?M alloc] =>
          destruct (error_m_keep g2 ZIface.Z_DATA_ERROR M alloc) as (Es & Eh & Et & Ez & _ & _ & _) end.
        apply gz_runLd_ret; [| lia |].
        * unfold n_dl. cbn [fst snd]. rewrite msgbit_notok by (rewrite B3; reflexivity).
          unfold GzReadRun.gz_nowin at 2. rewrite Et. fold (GzReadRun.gz_nowin g2). rewrite N2, NWg, (NHeq NM). lia.
        * unfold rdl. cbn [fst snd]. split; [apply dinv_error_m; [exact D2 | cbn; tauto]|].
          split; [exact P3|]. split; [rewrite Es, S2; exact S1|]. split; [exact LACC|].
          split; [rewrite Eh, H2; exact H1|].
          split; [unfold GzReadRun.gz_nowin at 1; rewrite Et; fold (GzReadRun.gz_nowin g2); rewrite N2, NWg; exact NWle
               | rewrite Ez, Z2; exact Z1]. }
  destruct ((had - Z.of_nat (length (acc ++ ZIface.zr_output zr)) =? 0) || (ZIface.zr_rc zr =? ZIface.Z_STREAM_END))
    eqn:B4; cbv iota.
  { apply gz_runLd_ret; [| lia |].
    - unfold n_dl. cbn [fst snd]. pose proof (msgbit_range g (ZIface.zr_rc zr, acc ++ ZIface.zr_output zr, g2)).
      rewrite N2, NWg, (NHeq NM). lia.
    - unfold rdl. cbn [fst snd]. split; [exact D2|]. split; [exact P2|]. split; [rewrite S2; exact S1|].
      split; [exact LACC|]. split; [rewrite H2; exact H1|].
      split; [rewrite N2, NWg; exact NWle | rewrite Z2; exact Z1]. }
  apply (GzRunFacts.gz_runLd_weaken (n_dl g2) _ (3 * Z.of_nat f) (3 * Z.of_nat f + 1) garb _ K2 (rdl g2 had)
           (rdl g had)).
  - intros b. unfold n_dl, msgbit. rewrite SER, N2, NWg, (NHeq NM). lia.
  - lia.
  - intros b kept (Db & Pb & Sb & Lb & Hb & Nb & Zb). unfold rdl. split; [exact Db|]. split; [exact Pb|].
    split; [rewrite Sb, S2; exact S1|]. split; [exact Lb|]. split; [rewrite Hb, H2; exact H1|].
    split; [rewrite N2 in Nb; rewrite NWg; clear - Nb NWle; lia | rewrite Zb, Z2; exact Z1].
  - apply IH; [exact D2 | exact P2 | exact LACC | exact HH].
Qed.




Lemma rhinv_set_have0 : forall g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (gz_set_have 0 g).
Proof.
  intros g H. rh_split2 H.
  assert (N4 : 0 <= 0) by lia.
  assert (N5 : 0 < 0 -> 0 <= gz_next g /\ gz_next g + 0 <= 2 * gz_size g) by lia.
  exact (conj R1 (conj R2 (conj R3 (conj N4 (conj N5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
          (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 R19)))))))))))))))))).
Qed.

Lemma rhinv_out_x : forall g bo oo bytes, GzReadM.gz_rhinv g -> 0 < gz_size g -> gz_out g = Some (bo, oo) ->
  Z.of_nat (length bytes) <= 2 * gz_size g ->
  GzReadM.gz_rhinv (gz_set_x (Z.of_nat (length bytes)) 0 (gz_pos g) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g)).
Proof.
  intros g bo oo bytes H S0 EO LB. rh_split2 H.
  assert (N3 : (gz_size g = 0 /\ gz_in g = None /\ Some (bo, GzReadM.write_at oo 0 bytes) = None)
               \/ (0 < gz_size g /\ exists bi ii bo' oo', gz_in g = Some (bi, ii) /\ Z.of_nat (length ii) = gz_size g
                   /\ Some (bo, GzReadM.write_at oo 0 bytes) = Some (bo', oo') /\ Z.of_nat (length oo') = 2 * gz_size g)).
  { right. split; [exact S0|]. destruct R3 as [(Z0 & _) | (_ & bi & ii & bo1 & oo1 & EI & LI & EO1 & LO)]; [lia|].
    rewrite EO in EO1. injection EO1 as <- <-. exists bi, ii, bo, (GzReadM.write_at oo 0 bytes).
    split; [exact EI|]. split; [exact LI|]. split; [reflexivity|]. rewrite GzReadFacts.write_at_length. exact LO. }
  assert (N4 : 0 <= Z.of_nat (length bytes)) by lia.
  assert (N5 : 0 < Z.of_nat (length bytes) -> 0 <= 0 /\ 0 + Z.of_nat (length bytes) <= 2 * gz_size g) by lia.
  exact (conj R1 (conj R2 (conj N3 (conj N4 (conj N5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
          (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 R19)))))))))))))))))).
Qed.

Lemma size_pos_gzip : forall g, GzReadM.gz_rhinv g -> gz_how g = GZIP -> 0 < gz_size g.
Proof.
  intros g H HG. rh_split2 H. destruct (R12 HG) as (z & st & ES).
  destruct R3 as [(Z0 & _) | (S0 & _)]; [|exact S0]. rewrite (R16 Z0) in ES. discriminate ES.
Qed.

 
Lemma decomp_loop_runL : forall (UIH : GzReadCarS.gz_inflate_hm_ui_stmt) garb fuel had g,
  dinv g -> had < 2 ^ 32 -> 0 <= had ->
  GzRunFacts.gz_runL 2 2 garb (fun hk => GzReadM.gz_decomp_loop strerr gzerr hk fuel had Z_OK [] g) (gz_blks g)
    (rdl g had).
Proof.
  intros UIH garb fuel had g D HH H0.
  assert (NB : forall r, n_dl g r <= 2).
  { intros r. unfold n_dl. pose proof (nowin_range g). pose proof (nowin_range (snd r)). pose proof (msgbit_range g r).
    lia. }
  apply (GzRunFacts.gz_runL_of_runLd (n_dl g) 2 2 garb); [exact NB|].
  apply (gz_runLd_jtick (n_dl g) (3 * Z.of_nat fuel) 2 garb); [exact NB|].
  apply decomp_loop_run; [exact UIH | exact D | apply Permutation_refl | cbn; lia | exact HH].
Qed.

Lemma gz_decomp_out_runW_ui : GzReadCarS.gz_inflate_hm_ui_stmt -> GzReadRun.gz_decomp_out_runW_stmt.
Proof.
  intros UIH g f ((RH & H0) & MO) RW HG.
  pose proof (size_pos_gzip g RH HG) as SZ.
  assert (D : dinv g) by exact (conj (conj RH MO) (conj SZ RW)).
  pose proof RH as (_ & _ & R3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R15 & _).
  unfold GzReadFuel.rd_decomp, GzReadM.gz_decomp_m.
  eapply gz_runL_bindN with (n1 := 2) (j1 := 2) (n2 := 0) (j2 := 0); [lia | lia | lia |
    apply decomp_loop_runL; [exact UIH | exact D | lia | lia] |].
  intros [[ret bytes] g1] kept (D1 & P1 & S1 & L1 & H1 & _ & Z1). cbn [fst snd] in D1, P1, S1, L1, H1, Z1.
  cbv beta iota zeta.
  pose proof D1 as ((RH1 & MO1) & SZ1 & RW1).
  pose proof RH1 as (_ & _ & R3' & _).
  destruct R3' as [(Z0 & _) | (_ & bi & ii & bo & oo & EI & LI & EO & LO)]; [lia|].
  rewrite EO. cbv iota.
  assert (RX : GzReadM.gz_rhinv (gz_set_x (Z.of_nat (length bytes)) 0 (gz_pos g1)
                 (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1)))
    by (apply rhinv_out_x; [exact RH1 | exact SZ1 | exact EO | lia]).
  assert (PB : Permutation (gz_blks (gz_set_x (Z.of_nat (length bytes)) 0 (gz_pos g1)
                 (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1))) kept).
  { rewrite (blks_cong g1); [exact P1 | reflexivity | reflexivity | reflexivity | cbn; rewrite EO; reflexivity
                             | reflexivity | reflexivity]. }
  destruct (ret =? ZIface.Z_STREAM_END); apply GzRunFacts.gz_runL_ret; try lia; unfold GzReadRun.rrelW, GzReadRun.rrel,
    GzReadRun.rrelI; cbn [snd].
  - split; [split; [split; [apply rhinv_set_how_look, rhinv_set_junk; exact RX | exact MO1]|] | exact RW1].
    split; [exact PB | exact S1].
  - split; [split; [split; [exact RX | exact MO1]|] | exact RW1]. split; [exact PB | exact S1].
Qed.




Lemma gz_decomp_user_runW_ui : GzReadCarS.gz_inflate_hm_ui_stmt -> GzReadRun.gz_decomp_user_runW_stmt.
Proof.
  intros UIH g f n N0 N1 ((RH & H0) & MO) RW HG.
  pose proof (size_pos_gzip g RH HG) as SZ.
  assert (D : dinv g) by exact (conj (conj RH MO) (conj SZ RW)).
  unfold GzReadFuel.rd_decomp, GzReadM.gz_decomp_m.
  eapply gz_runL_bindN with (n1 := 2) (j1 := 2) (n2 := 0) (j2 := 0); [lia | lia | lia |
    apply decomp_loop_runL; [exact UIH | exact D | lia | lia] |].
  intros [[ret bytes] g1] kept (D1 & P1 & S1 & L1 & H1 & _ & Z1). cbn [fst snd] in D1, P1, S1, L1, H1, Z1.
  cbv beta iota zeta.
  pose proof D1 as ((RH1 & MO1) & SZ1 & RW1).
  destruct (ret =? ZIface.Z_STREAM_END); apply GzRunFacts.gz_runL_ret; try lia; unfold GzReadRun.rrelUW,
    GzReadRun.rrelI; cbn [snd].
  - split; [|exact RW1]. split.
    + change (GzReadRun.gz_rhinvE (gz_set_how LOOK (gz_set_junk 0 (gz_set_have 0 g1)))).
      split; [apply rhinv_set_how_look, rhinv_set_junk, rhinv_set_have0; exact RH1 | exact MO1].
    + split; [exact P1 | exact S1].
  - split; [|exact RW1]. split.
    + change (GzReadRun.gz_rhinvE (gz_set_have 0 g1)). split; [apply rhinv_set_have0; exact RH1 | exact MO1].
    + split; [exact P1 | exact S1].
Qed.




Lemma land1_range : forall x, 0 <= Z.land x 1 < 2.
Proof. intros x. rewrite (Z.land_ones x 1) by lia. change (2 ^ 1) with 2. apply Z.mod_pos_bound. lia. Qed.

Lemma zrng_reset : forall iv s z, GzReadCarS.zrng z -> GzReadCarS.zrng (snd (fst (Inflate.inflateReset iv s z))).
Proof.
  intros iv s z ZR. unfold Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp.
  destruct (Inflate.inflateStateCheck s); [exact ZR|]. cbv zeta.
  match goal with |- context [if Inflate.inflateStateCheck ?t then _ else _] =>
    destruct (Inflate.inflateStateCheck t) end; [exact ZR|].
  unfold GzReadCarS.zrng in ZR |- *. destruct ZR as (Z1 & Z2 & Z3 & Z4).
  match goal with |- context [if ?c then ZIface.zs_set_adler _ _ else _] => destruct c end;
    cbn [fst snd ZIface.zs_total_in ZIface.zs_total_out ZIface.zs_adler ZIface.zs_data_type ZIface.zs_set_adler
         ZIface.zs_set_data_type ZIface.zs_set_msg ZIface.zs_set_total_in ZIface.zs_set_total_out];
    [match goal with |- context [Z.land ?w 1] => pose proof (land1_range w) end; lia | lia].
Qed.

Lemma zrng_reset_ok : forall iv s z s' z', Inflate.inflateReset iv s z = (s', z', ZIface.Z_OK) ->
  InflateState.is_wrap s <> 0 -> GzReadCarS.zrng z'.
Proof.
  intros iv s z s' z' E W. unfold Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp in E.
  destruct (Inflate.inflateStateCheck s); [injection E as _ _ X; discriminate X|]. cbv zeta in E.
  match type of E with context [if Inflate.inflateStateCheck ?t then _ else _] =>
    destruct (Inflate.inflateStateCheck t) end; [injection E as _ _ X; discriminate X|].
  match type of E with context [negb (InflateState.is_wrap ?t =? 0)] =>
    replace (InflateState.is_wrap t) with (InflateState.is_wrap s) in E by (destruct s; reflexivity) end.
  apply Z.eqb_neq in W. rewrite W in E. cbn [negb] in E.
  injection E as _ <-. unfold GzReadCarS.zrng.
  cbn [ZIface.zs_total_in ZIface.zs_total_out ZIface.zs_adler ZIface.zs_data_type ZIface.zs_set_adler
       ZIface.zs_set_data_type ZIface.zs_set_msg ZIface.zs_set_total_in ZIface.zs_set_total_out].
  pose proof (land1_range (InflateState.is_wrap s)). lia.
Qed.

 
Lemma init2_inv2 : forall St (hooks : ZIface.zhooks St) zc wb g st zr g',
  Inflate.inflateInit2_m InflateState.ivar_16 hooks zc wb g = Prog.MRet ((Some st, zr), g') ->
  exists b (gb : Z -> Z) g1 z2 g2,
    Inflate.inflateReset2 InflateState.ivar_16 hooks
      (InflateState.iset_mode (InflateState.iset_window (InflateState.iset_window_blk
         (InflateState.is_of_oracle (InflateState.iv_lay InflateState.ivar_16) (fun _ : Z => 0) b) None)
         (ZIface.arr_make 0 0)) InflateState.HEAD)
      (ZIface.zs_set_msg ZIface.MSG_NULL (ZIface.zc_strm zc)) wb g1 = Prog.MRet ((st, z2, ZIface.Z_OK), g2)
    /\ zr = ZIface.zret0 z2 ZIface.Z_OK.
Proof.
  intros St hooks zc wb g st zr g' H.
  unfold Inflate.inflateInit2_m in H. unfold ZIface.sbind in H.
  match type of H with context [ZIface.zalloc hooks ?a ?c g] =>
    destruct (ZIface.zalloc hooks a c g) as [[r g1]| | |] eqn:EZ end;
    cbn [Prog.mbind] in H; try discriminate H.
  destruct r as [[b gb]|].
  2: { unfold ZIface.sret in H. injection H as E1 _ _. discriminate E1. }
  cbv beta iota zeta delta [fst snd] in H.
  match type of H with context [Inflate.inflateReset2 ?iv hooks ?s ?zz wb g1] =>
    destruct (Inflate.inflateReset2 iv hooks s zz wb g1) as [[[[s2 z2] r2] g2]| | |] eqn:E2 end;
    cbn [Prog.mbind] in H; try discriminate H.
  cbv beta iota in H.
  destruct (negb (r2 =? ZIface.Z_OK)) eqn:R.
  - unfold ZIface.sbind, ZIface.sret in H.
    match type of H with context [ZIface.zfree hooks ?bb ?gg] =>
      destruct (ZIface.zfree hooks bb gg) as [[u g3]| | |] end; cbn [Prog.mbind] in H; discriminate H.
  - unfold ZIface.sret in H. injection H as Es Ez _. subst s2.
    apply negb_false_iff, Z.eqb_eq in R. subst r2.
    exists b, gb, g1, z2, g2. split; [exact E2 | symmetry; exact Ez].
Qed.

Lemma gz_init2_zrng : GzReadCarS.gz_init2_zrng_stmt.
Proof.
  unfold GzReadCarS.gz_init2_zrng_stmt.
  intros St hooks z g st zr g' H.
  destruct (init2_inv2 St hooks _ 31 g st zr g' H) as (b & gb & g1 & z2 & g2 & E2 & ->).
  set (s0 := InflateState.iset_mode (InflateState.iset_window (InflateState.iset_window_blk
         (InflateState.is_of_oracle (InflateState.iv_lay InflateState.ivar_16) (fun _ : Z => 0) b) None)
         (ZIface.arr_make 0 0)) InflateState.HEAD) in E2.
  assert (C0 : Inflate.inflateStateCheck s0 = false) by (unfold s0; reflexivity).
  assert (W0 : InflateState.is_window_blk s0 = None) by (unfold s0; reflexivity).
  clearbody s0.
  pose proof (reset2_31 St hooks s0 _ g1 _ g2 C0 W0 E2) as Ex.
  cbn [ZIface.zret0 ZIface.zr_strm].
  apply (zrng_reset_ok InflateState.ivar_16 _ _ st z2 (eq_sym Ex)). cbn. discriminate.
Qed.

Lemma gz_resetH_zrng : GzReadCarS.gz_resetH_zrng_stmt.
Proof.
  unfold GzReadCarS.gz_resetH_zrng_stmt.
  intros St hooks st z g st' z' rc g' ZR H.
  unfold InflateSync.inflateResetH_m, InflateSync.inflateResetH in H.
  destruct (Inflate.inflateStateCheck st).
  { unfold ZIface.sret in H. injection H as _ <- _ _. exact ZR. }
  unfold ZIface.sbind in H.
  match type of H with context [Prog.mbind (?m g) _] => destruct (m g) as [[s1 g1]| | |]; cbn [Prog.mbind] in H;
    try discriminate H end.
  cbv beta iota zeta in H. unfold ZIface.sret in H. injection H as E _.
  pose proof (zrng_reset InflateState.ivar_ref (InflateState.iset_wrap s1 (InflateState.is_reqwrap s1)) z ZR) as Z'.
  rewrite E in Z'. exact Z'.
Qed.




Lemma malloc_shape : forall garb n gh r gh', ZHooksS.gh_malloc (ZHooksS.hooksS garb) n gh = Prog.MRet (r, gh') ->
  (r = None \/ exists i, r = Some (Z.to_N i, garb i)) /\ ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh.
Proof.
  intros garb n gh r gh' H. unfold ZHooksS.hooksS in H. cbn [ZHooksS.gh_malloc] in H. unfold ZHooksS.tramp_alloc in H.
  match type of H with context [if ?c then _ else _] => destruct c end;
    injection H as <- <-; (split; [|reflexivity]); [left; reflexivity|].
  right. eexists. reflexivity.
Qed.

Lemma init_bytes_ok : forall (f : Z -> Z) n, (forall k, 0 <= f k < 256) ->
  Forall (fun b => 0 <= b < 256) (GzReadM.init_bytes f n).
Proof.
  intros f n H. unfold GzReadM.init_bytes. apply Forall_forall. intros x Hx. apply in_map_iff in Hx.
  destruct Hx as (k & <- & _). apply H.
Qed.

Lemma init_bytes_len : forall (f : Z -> Z) n, 0 <= n -> Z.of_nat (length (GzReadM.init_bytes f n)) = n.
Proof. intros f n H. unfold GzReadM.init_bytes. rewrite length_map, length_seq. lia. Qed.

 
Lemma rhinv_empty : forall g, GzReadM.gz_rhinv g -> gz_size g = 0 ->
  GzReadM.gz_rhinv (gz_set_size 0 (gz_set_out None (gz_set_in None (gz_set_avail_in 0 g)))).
Proof.
  intros g H S0. rh_split2 H.
  assert (N3 : (0 = 0 /\ (None : option (N * list Z)) = None /\ (None : option (N * list Z)) = None)
               \/ (0 < 0 /\ exists bi ii bo oo, (None : option (N * list Z)) = Some (bi, ii) /\ Z.of_nat (length ii) = 0
                   /\ (None : option (N * list Z)) = Some (bo, oo) /\ Z.of_nat (length oo) = 2 * 0)) by (left; auto).
  assert (N5 : 0 < gz_have g -> 0 <= gz_next g /\ gz_next g + gz_have g <= 2 * 0).
  { intros Hh. destruct (R5 Hh) as (A & B). rewrite S0 in B. lia. }
  assert (N6 : 0 <= 0 <= 0) by lia.
  assert (N7 : 0 < 0 -> exists q, gz_next_in g = GpBuf q /\ 0 <= q /\ q + 0 <= 0) by lia.
  assert (N13 : 0 < 0 -> exists z st, gz_strm g = GzInf z st) by lia.
  assert (N15 : 0 <= 65536) by lia.
  assert (N16 : 0 = 0 -> gz_strm g = GzNoStrm) by (intros _; exact (R16 S0)).
  exact (conj R1 (conj R2 (conj N3 (conj R4 (conj N5 (conj N6 (conj N7 (conj R8 (conj R9 (conj R10 (conj R11
          (conj R12 (conj N13 (conj R14 (conj N15 (conj N16 (conj R17 (conj R18 R19)))))))))))))))))).
Qed.

Lemma rdW_empty : forall g, gz_strm g = GzNoStrm ->
  GzReadRun.gz_rdW (gz_set_size 0 (gz_set_out None (gz_set_in None (gz_set_avail_in 0 g)))).
Proof.
  intros g N0. unfold GzReadRun.gz_rdW, GzReadRun.gz_rdWB, GzReadRun.gz_wq, GzReadRun.gz_ui. cbn. rewrite N0.
  split; [split; [intros z st E; discriminate E | exact I]|]. split; intros z st E; discriminate E.
Qed.




Lemma rhinv_fields : forall g g', GzReadM.gz_rhinv g ->
  gz_mode g' = gz_mode g -> gz_have g' = gz_have g -> gz_next g' = gz_next g -> gz_skip g' = gz_skip g ->
  gz_again g' = gz_again g -> gz_eof g' = gz_eof g -> gz_past g' = gz_past g -> gz_want g' = gz_want g ->
  gz_err g' = gz_err g -> gz_path g' = gz_path g -> gz_how g' = gz_how g ->
   
  ((gz_size g' = 0 /\ gz_in g' = None /\ gz_out g' = None)
   \/ (0 < gz_size g' /\ exists bi ii bo oo, gz_in g' = Some (bi, ii) /\ Z.of_nat (length ii) = gz_size g'
       /\ gz_out g' = Some (bo, oo) /\ Z.of_nat (length oo) = 2 * gz_size g')) ->
  (0 < gz_have g' -> 0 <= gz_next g' /\ gz_next g' + gz_have g' <= 2 * gz_size g') ->
  0 <= gz_avail_in g' <= gz_size g' ->
  (0 < gz_avail_in g' -> exists q, gz_next_in g' = GpBuf q /\ 0 <= q /\ q + gz_avail_in g' <= gz_size g') ->
  (gz_how g' = GZIP -> exists z st, gz_strm g' = GzInf z st) ->
  (0 < gz_size g' -> exists z st, gz_strm g' = GzInf z st) ->
  gz_size g' <= 65536 -> (gz_size g' = 0 -> gz_strm g' = GzNoStrm) ->
  (forall z st, gz_strm g' = GzInf z st ->
     InflateCarDef.CAR st /\ InflateCarReq.CARq st /\ InflateCarReq.CARw st /\ InflateState.is_head st = 0) ->
  GzReadM.gz_rhinv g'.
Proof.
  intros g g' H Mo Hv Nx Sk Ag Eo Pa Wa Er Pt Hw B3 B5 B6 B7 B12 B13 B15 B16 B17. rh_split2 H.
  unfold GzReadM.gz_rhinv. rewrite Mo, Hv, Sk, Ag, Eo, Pa, Wa, Er, Hw.
  split; [exact R1|]. split; [exact R2|]. split; [exact B3|]. split; [exact R4|]. split; [rewrite <- Hv; exact B5|].
  split; [exact B6|]. split; [exact B7|]. split; [exact R8|]. split; [exact R9|]. split; [exact R10|].
  split; [exact R11|]. split; [rewrite <- Hw; exact B12|]. split; [exact B13|]. split; [exact R14|].
  split; [exact B15|]. split; [exact B16|]. split; [exact B17|]. split; [exact R18|].
  unfold GzPathS.gz_path_ok in *. rewrite Pt. exact R19.
Qed.

 
Lemma alloc_ok_inv : forall g bi fi bo fo z st, GzReadM.gz_rhinv g -> gz_size g = 0 ->
  (forall k, 0 <= fi k < 256) ->
  GzReadCarS.car4 st -> GzReadCarS.wb st -> GzReadCarS.zrng z -> GzReadCarS.wq st -> InflateInvCall.UI st ->
  GzReadM.gz_rhinv (gz_set_strm (GzInf z st) (gz_set_avail_in 0 (gz_set_next_in (GpAt 0) (gz_set_size (gz_want g)
     (gz_set_out (Some (bo, GzReadM.init_bytes fo ((2 * gz_want g) mod 4294967296)))
        (gz_set_in (Some (bi, GzReadM.init_bytes fi (gz_want g))) g))))))
  /\ GzReadRun.gz_rdW (gz_set_strm (GzInf z st) (gz_set_avail_in 0 (gz_set_next_in (GpAt 0) (gz_set_size (gz_want g)
     (gz_set_out (Some (bo, GzReadM.init_bytes fo ((2 * gz_want g) mod 4294967296)))
        (gz_set_in (Some (bi, GzReadM.init_bytes fi (gz_want g))) g)))))).
Proof.
  intros g bi fi bo fo z st RH S0 FI C4 WBs ZRs WQs UIs.
  pose proof RH as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19).
  assert (HV0 : 0 < gz_have g -> False) by (intros Hh; destruct (R5 Hh); lia).
  split.
  - apply (rhinv_fields g); try exact RH; try reflexivity; cbn.
    + right. split; [lia|]. eexists _, _, _, _. split; [reflexivity|]. split; [apply init_bytes_len; lia|].
      split; [reflexivity|]. rewrite init_bytes_len by (apply Z.mod_pos_bound; lia). apply Z.mod_small. lia.
    + intros Hh. exfalso. exact (HV0 Hh).
    + lia.
    + lia.
    + intros _. eexists _, _. reflexivity.
    + intros _. eexists _, _. reflexivity.
    + lia.
    + lia.
    + intros z0 st0 X. injection X as _ <-. exact C4.
  - unfold GzReadRun.gz_rdW, GzReadRun.gz_rdWB, GzReadRun.gz_wq, GzReadRun.gz_ui. cbn.
    split; [split|split].
    + intros z0 st0 X. injection X as <- <-. exact (conj WBs ZRs).
    + apply init_bytes_ok. exact FI.
    + intros z0 st0 X. injection X as _ <-. exact WQs.
    + intros z0 st0 X. injection X as _ <-. exact UIs.
Qed.







Definition init_facts (r : option InflateState.inflate_state * ZIface.ZRet) : Prop :=
  match fst r with
  | Some st => GzReadCarS.car4 st /\ GzReadCarS.wb st /\ GzReadCarS.zrng (ZIface.zr_strm (snd r))
               /\ GzReadCarS.wq st /\ InflateInvCall.UI st
  | None => True
  end.

Lemma init_facts_31 : forall (UI2 : GzReadCarS.gz_init2_ui_stmt) garb gh r gh',
  Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) (ZIface.mkZCall [] 0 ZIface.zstrm0) 31 gh
    = Prog.MRet (r, gh') -> init_facts r.
Proof.
  intros UI2 garb gh [[st|] zr] gh' EI; [|exact I]. unfold init_facts. cbn [fst snd].
  exact (conj (GzReadCarPf.gz_init2_car _ _ _ _ _ _ _ EI) (conj (GzReadCarPf.gz_init2_wb _ _ _ _ _ _ _ EI)
          (conj (gz_init2_zrng _ _ _ _ _ _ _ EI) (conj (gz_init2_wq _ _ _ _ _ _ _ EI) (UI2 _ _ _ _ _ _ _ EI))))).
Qed.

Definition bytes_fn (r : option (Prog.blk * (Z -> Z))) : Prop :=
  match r with Some (_, f) => forall k, 0 <= f k < 256 | None => True end.

Lemma malloc_bytes : forall garb n gh r gh', (forall x y, 0 <= garb x y < 256) ->
  ZHooksS.gh_malloc (ZHooksS.hooksS garb) n gh = Prog.MRet (r, gh') -> bytes_fn r.
Proof.
  intros garb n gh r gh' GB E. destruct (malloc_shape garb n gh r gh' E) as ([-> | (i & ->)] & _); [exact I|].
  intros k. apply GB.
Qed.




Definition rlaW (g : gzst) (r : bool * gzst) (kept : list N) : Prop :=
  rla g r kept /\ GzReadM.gz_rhinv (snd r) /\ GzReadRun.gz_rdW (snd r).

 
Lemma rhinv_empty3 : forall g g0, GzReadM.gz_rhinv g -> gz_size g = 0 ->
  gz_mode g0 = gz_mode g -> gz_have g0 = gz_have g -> gz_next g0 = gz_next g -> gz_skip g0 = gz_skip g ->
  gz_again g0 = gz_again g -> gz_eof g0 = gz_eof g -> gz_past g0 = gz_past g -> gz_want g0 = gz_want g ->
  gz_err g0 = gz_err g -> gz_path g0 = gz_path g -> gz_how g0 = gz_how g ->
  gz_size g0 = 0 -> gz_in g0 = None -> gz_out g0 = None -> gz_avail_in g0 = 0 -> gz_strm g0 = gz_strm g ->
  GzReadM.gz_rhinv g0.
Proof.
  intros g g0 RH S0 Mo Hv Nx Sk Ag Eo Pa Wa Er Pt Hw Z0 I0 O0 A0 T0.
  pose proof RH as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19).
  assert (HV0 : 0 < gz_have g -> False) by (intros Hh; destruct (R5 Hh); lia).
  pose proof (R16 S0) as N0.
  refine (rhinv_fields g g0 RH Mo Hv Nx Sk Ag Eo Pa Wa Er Pt Hw _ _ _ _ _ _ _ _ _).
  - left. rewrite Z0. split; [reflexivity|]. split; [exact I0 | exact O0].
  - intros Hh. exfalso. apply HV0. rewrite <- Hv. exact Hh.
  - rewrite A0, Z0. lia.
  - rewrite A0. lia.
  - intros X. rewrite Hw in X. destruct (R12 X) as (z & st & Y). rewrite N0 in Y. discriminate Y.
  - rewrite Z0. lia.
  - rewrite Z0. lia.
  - intros _. rewrite T0. exact N0.
  - intros z st X. rewrite T0, N0 in X. discriminate X.
Qed.

 
Lemma look_fail_runW : forall garb g0 own,
  GzReadM.gz_rhinv g0 -> GzReadRun.gz_msgok g0 -> GzPathS.gz_path_ok g0 -> Permutation (gz_blks g0) own ->
  gz_size g0 = 0 -> gz_avail_in g0 = 0 -> 8 <= gz_want g0 <= 65536 -> gz_in g0 = None -> gz_out g0 = None ->
  gz_strm g0 = GzNoStrm ->
  GzRunFacts.gz_runL 0 0 garb
    (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g0 Z_MEM_ERROR (Some GzqS.gz_oom_bytes))
                 (fun g2 => ZIface.sret (false, g2))) own (rlaW g0).
Proof.
  intros garb g0 own RH0 MO PO HP S0 A0 WN I0 O0 N0.
  eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 0) (j2 := 0); [lia | lia | lia | |].
  - apply GzWriteRunPf.gz_error_mem_runL; [exact MO | exact HP].
  - intros g2 kept E. cbv beta in E. destruct E as (P & ->).
    apply GzRunFacts.gz_runL_ret; [lia | lia |].
    split.
    + destruct (GzErrorRun.gz_error_m_errmsg g0 Z_MEM_ERROR (Some GzqS.gz_oom_bytes) None) as (e & m & E2 & HM & _).
      pose proof (msgok_error_m g0 Z_MEM_ERROR (Some GzqS.gz_oom_bytes) None) as MO2.
      unfold rla. cbn [snd fst]. rewrite E2 in P, MO2 |- *.
      split; [exact P|]. split.
      { split; [exact MO2|]. split; [exact PO|]. cbn. rewrite S0, A0. split; [lia|]. split; [exact WN|].
        intros _. split; [exact I0|]. split; [exact O0 | exact N0]. }
      repeat (split; [reflexivity|]). intros H. discriminate H.
    + cbn [snd]. split; [apply GzReadFacts.rhinv_error_m; [exact RH0 | cbn; tauto]|].
      destruct (error_m_keep g0 Z_MEM_ERROR (Some GzqS.gz_oom_bytes) None) as (_ & _ & Et & _ & Ei & _ & _).
      unfold GzReadRun.gz_rdW, GzReadRun.gz_rdWB, GzReadRun.gz_wq, GzReadRun.gz_ui. rewrite Et, Ei, N0, I0.
      split; [split; [intros z st X; discriminate X | exact I]|]. split; intros z st X; discriminate X.
Qed.


Lemma gz_look_alloc_runW : forall (UI2 : GzReadCarS.gz_init2_ui_stmt) garb g, (forall x y, 0 <= garb x y < 256) ->
  ilt g -> GzReadM.gz_rhinv g -> GzReadRun.gz_rdW g ->
  GzRunFacts.gz_runL 3 3 garb (fun hk => GzReadM.gz_look_alloc gzerr hk g) (gz_blks g) (rlaW g).
Proof.
  intros UI2 garb g GB IL RH RW. pose proof IL as (MO & PO & AI & WN & Z0). unfold GzReadM.gz_look_alloc.
  destruct (gz_size g =? 0) eqn:ES; cbn [negb].
  2:{ apply GzRunFacts.gz_runL_ret; [lia | lia |]. apply Z.eqb_neq in ES.
      split; [|exact (conj RH RW)].
      split; [apply Permutation_refl|]. split; [exact IL|]. repeat (split; [reflexivity|]). intros _. cbn. lia. }
  apply Z.eqb_eq in ES. destruct (Z0 ES) as (I0 & O0 & N0).
  assert (A0 : gz_avail_in g = 0) by lia.
  cbv zeta.
  assert (W2 : (2 * gz_want g) mod 4294967296 = 2 * gz_want g) by (apply Z.mod_small; lia).
  eapply gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 2) (j2 := 2)
    (R1 := fun r kept => (match r with None => kept = gz_blks g | Some (bi, _) => kept = gz_blks g ++ [bi] end)
                         /\ bytes_fn r);
    [lia | lia | lia | |].
  { apply gz_runL_eqP; [apply GzRunFacts.gz_runL_malloc; [intros b; apply req_ok_le; lia | reflexivity | intros t; reflexivity]|].
    intros gh r gh' _ E. exact (malloc_bytes garb _ gh r gh' GB E). }
  intros ri K1 (E1 & B1).
  eapply gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 1) (j2 := 1)
    (R1 := fun r kept => match r with None => kept = K1 | Some (bo, _) => kept = K1 ++ [bo] end); [lia | lia | lia | |].
  { apply GzRunFacts.gz_runL_malloc; [intros b; apply req_ok_le; rewrite W2; lia | reflexivity | intros t; reflexivity]. }
  intros ro K2 E2.
  assert (RH0a : GzReadM.gz_rhinv (gz_set_out None (gz_set_in None g)))
    by (apply (rhinv_empty3 g); try exact RH; try exact ES; try exact A0; reflexivity).
  assert (FT : forall own, Permutation (gz_blks g) own ->
             GzRunFacts.gz_runL 1 1 garb
               (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk (gz_set_out None (gz_set_in None g)) Z_MEM_ERROR
                                           (Some GzqS.gz_oom_bytes)) (fun g2 => ZIface.sret (false, g2))) own (rlaW g)).
  { intros own HP. eapply GzRunFacts.gz_runL_weaken with (n := 0) (j := 0) (R := rlaW (gz_set_out None (gz_set_in None g)));
      [lia | lia | intros a kp H; exact H |].
    apply look_fail_runW; try exact RH0a; try exact MO; try exact PO; try exact WN; try exact ES; try exact A0;
      try reflexivity; try exact N0.
    rewrite (blks_cong g); [exact HP | reflexivity | reflexivity | cbn; rewrite I0; reflexivity | cbn; rewrite O0; reflexivity
                            | reflexivity | reflexivity]. }
  destruct ri as [[bi fi]|]; destruct ro as [[bo fo]|]; cbv beta iota in E1, E2, B1; subst K1 K2; cbv beta iota zeta.
  - eapply gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0); [lia | lia | lia |
      apply gz_runL_eqP; [apply init2_runL | intros gh r gh' _ EI; exact (init_facts_31 UI2 garb gh r gh' EI)] |].
    intros [ost zr] K3 (E3 & F3). cbv beta iota. destruct ost as [st|]; unfold rinit in E3; cbn [fst] in E3.
    + destruct E3 as (-> & W). unfold init_facts in F3. cbn [fst snd] in F3. destruct F3 as (C4 & WBs & ZRs & WQs & UIs).
      apply GzRunFacts.gz_runL_ret; [lia | lia |].
      split.
      { unfold rla. cbn [snd fst]. split.
        { apply (blks_add3 g _ bi bo (ZIface.zr_strm zr) st I0 O0 N0); try reflexivity; exact W. }
        split.
        { split; [exact MO|]. split; [exact PO|]. cbn. split; [lia|]. split; [exact WN|]. intros S1. lia. }
        repeat (split; [reflexivity|]). intros _. cbn. lia. }
      cbn [snd]. exact (alloc_ok_inv g bi fi bo fo (ZIface.zr_strm zr) st RH ES B1 C4 WBs ZRs WQs UIs).
    + eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 0) (j2 := 0)
        (R1 := fun _ kept => kept = GzRunS.gz_rem1 bo K3); [lia | lia | lia | |].
      { apply GzRunFacts.gz_runL_free; [| reflexivity]. apply (Permutation_in bo (Permutation_sym E3)).
        apply in_or_app; right; left; reflexivity. }
      intros u K4 E4. cbv beta in E4. subst K4.
      eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 0) (j2 := 0)
        (R1 := fun _ kept => kept = GzRunS.gz_rem1 bi (GzRunS.gz_rem1 bo K3)); [lia | lia | lia | |].
      { apply GzRunFacts.gz_runL_free; [| reflexivity].
        apply (Permutation_in bi (Permutation_sym (perm_trans (GzRunFacts.gz_rem1_perm_cong bo _ _ E3)
                                                  (rem1_app_perm bo _)))).
        apply in_or_app; right; left; reflexivity. }
      intros u2 K5 E5. cbv beta in E5. subst K5.
      eapply GzRunFacts.gz_runL_weaken with (n := 0) (j := 0)
        (R := rlaW (gz_set_size 0 (gz_set_out None (gz_set_in None (gz_set_avail_in 0 (gz_set_next_in (GpAt 0)
                 (gz_set_size (gz_want g) (gz_set_out (Some (bo, GzReadM.init_bytes fo ((2 * gz_want g) mod 4294967296)))
                   (gz_set_in (Some (bi, GzReadM.init_bytes fi (gz_want g))) g)))))))));
        [lia | lia | intros a kp H; exact H |].
      apply look_fail_runW; try exact MO; try exact PO; try exact WN; try reflexivity; try exact N0.
      * apply (rhinv_empty3 g); try exact RH; try exact ES; reflexivity.
      * rewrite (blks_cong g); [| reflexivity | reflexivity | cbn; rewrite I0; reflexivity | cbn; rewrite O0; reflexivity
                                 | reflexivity | reflexivity].
        apply Permutation_sym.
        eapply perm_trans; [apply GzRunFacts.gz_rem1_perm_cong;
                            eapply perm_trans; [apply GzRunFacts.gz_rem1_perm_cong; exact E3 | apply rem1_app_perm]|].
        apply rem1_app_perm.
  - eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 1) (j2 := 1) (R1 := fun _ kept => kept = gz_blks g ++ [bi]);
      [lia | lia | lia | cbn [option_map GzReadM.gz_free_opt]; apply GzRunFacts.gz_runL_ret; [lia | lia | reflexivity] |].
    intros u K4 E4. cbv beta in E4. subst K4.
    eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 1) (j2 := 1)
      (R1 := fun _ kept => kept = GzRunS.gz_rem1 bi (gz_blks g ++ [bi])); [lia | lia | lia | |].
    { cbn [option_map GzReadM.gz_free_opt]. apply GzRunFacts.gz_runL_free; [apply in_or_app; right; left; reflexivity | reflexivity]. }
    intros u2 K5 E5. cbv beta in E5. subst K5. apply FT. apply Permutation_sym, rem1_app_perm.
  - eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 1) (j2 := 1)
      (R1 := fun _ kept => kept = GzRunS.gz_rem1 bo (gz_blks g ++ [bo])); [lia | lia | lia | |].
    { cbn [option_map GzReadM.gz_free_opt]. apply GzRunFacts.gz_runL_free; [apply in_or_app; right; left; reflexivity | reflexivity]. }
    intros u K4 E4. cbv beta in E4. subst K4.
    eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 1) (j2 := 1)
      (R1 := fun _ kept => kept = GzRunS.gz_rem1 bo (gz_blks g ++ [bo])); [lia | lia | lia |
       cbn [option_map GzReadM.gz_free_opt]; apply GzRunFacts.gz_runL_ret; [lia | lia | reflexivity] |].
    intros u2 K5 E5. cbv beta in E5. subst K5. apply FT. apply Permutation_sym, rem1_app_perm.
  - eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 1) (j2 := 1) (R1 := fun _ kept => kept = gz_blks g);
      [lia | lia | lia | cbn [option_map GzReadM.gz_free_opt]; apply GzRunFacts.gz_runL_ret; [lia | lia | reflexivity] |].
    intros u K4 E4. cbv beta in E4. subst K4.
    eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 1) (j2 := 1) (R1 := fun _ kept => kept = gz_blks g);
      [lia | lia | lia | cbn [option_map GzReadM.gz_free_opt]; apply GzRunFacts.gz_runL_ret; [lia | lia | reflexivity] |].
    intros u2 K5 E5. cbv beta in E5. subst K5. apply FT. apply Permutation_refl.
Qed.




Lemma rhinv_set_strm_inf : forall g z' st', GzReadM.gz_rhinv g -> (exists z st, gz_strm g = GzInf z st) ->
  GzReadCarS.car4 st' -> GzReadM.gz_rhinv (gz_set_strm (GzInf z' st') g).
Proof.
  intros g z' st' H (z & st & ES) C4. rh_split2 H.
  assert (N12 : gz_how g = GZIP -> exists z0 st0, GzInf z' st' = GzInf z0 st0) by (intros _; exists z', st'; reflexivity).
  assert (N13 : 0 < gz_size g -> exists z0 st0, GzInf z' st' = GzInf z0 st0) by (intros _; exists z', st'; reflexivity).
  assert (N16 : gz_size g = 0 -> GzInf z' st' = GzNoStrm) by (intros S0; rewrite (R16 S0) in ES; discriminate ES).
  assert (N17 : forall z0 st0, GzInf z' st' = GzInf z0 st0 ->
                InflateCarDef.CAR st0 /\ InflateCarReq.CARq st0 /\ InflateCarReq.CARw st0 /\ InflateState.is_head st0 = 0)
    by (intros z0 st0 E; injection E as _ <-; exact C4).
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
          (conj N12 (conj N13 (conj R14 (conj R15 (conj N16 (conj N17 (conj R18 R19)))))))))))))))))).
Qed.

Lemma rhinv_set_how_gzip : forall g, GzReadM.gz_rhinv g -> (exists z st, gz_strm g = GzInf z st) ->
  GzReadM.gz_rhinv (gz_set_how GZIP g).
Proof.
  intros g H EX. rh_split2 H.
  assert (N2 : GZIP = LOOK \/ GZIP = COPY \/ GZIP = GZIP) by (right; right; reflexivity).
  assert (N12 : GZIP = GZIP -> exists z st, gz_strm g = GzInf z st) by (intros _; exact EX).
  exact (conj R1 (conj N2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
          (conj N12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 R19)))))))))))))))))).
Qed.

Lemma rhinv_set_how_copy : forall g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (gz_set_how COPY g).
Proof.
  intros g H. rh_split2 H.
  assert (N2 : COPY = LOOK \/ COPY = COPY \/ COPY = GZIP) by (right; left; reflexivity).
  assert (N12 : COPY = GZIP -> exists z st, gz_strm g = GzInf z st) by (intros E; cbv in E; discriminate E).
  exact (conj R1 (conj N2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
          (conj N12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 R19)))))))))))))))))).
Qed.

Lemma reset_facts : forall (UIR : GzReadCarS.gz_resetH_ui_stmt) garb g gh g3 gh',
  GzReadM.gz_rhinv g -> GzReadRun.gz_rdW g -> (exists z st, gz_strm g = GzInf z st) ->
  GzReadM.gz_inf_reset (ZHooksS.hooksS garb) g gh = Prog.MRet (g3, gh') ->
  GzReadM.gz_rhinv g3 /\ GzReadRun.gz_rdW g3 /\ (exists z st, gz_strm g3 = GzInf z st).
Proof.
  intros UIR garb g gh g3 gh' RH RW (z & st & ES) E. unfold GzReadM.gz_inf_reset in E. rewrite ES in E.
  cbv beta iota in E. unfold ZIface.sbind in E.
  destruct (InflateSync.inflateResetH_m (ZHooksS.gh_z (ZHooksS.hooksS garb)) st z gh) as [[[[st' z'] rc] gh1]| | |] eqn:EH;
    cbn [Prog.mbind fst snd] in E; try discriminate E.
  cbv beta iota in E. unfold ZIface.sret in E. injection E as <- _.
  pose proof RH as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R17 & _).
  destruct RW as ((WB & IB) & WQ & UI).
  pose proof (R17 z st ES) as C4. destruct (WB z st ES) as (WBs & ZR).
  pose proof (WQ z st ES) as WQs. pose proof (UI z st ES) as UIs.
  pose proof (GzReadCarPf.gz_resetH_car _ _ _ _ _ _ _ _ _ C4 EH) as C4'.
  pose proof (GzReadCarPf.gz_resetH_wb _ _ _ _ _ _ _ _ _ WBs EH) as WB'.
  pose proof (gz_resetH_zrng _ _ _ _ _ _ _ _ _ ZR EH) as ZR'.
  pose proof (gz_resetH_wq _ _ _ _ _ _ _ _ _ WQs EH) as WQ'.
  pose proof (UIR _ _ _ _ _ _ _ _ _ C4 EH) as UI'.
  split; [apply rhinv_set_strm_inf; [exact RH | exists z, st; exact ES | exact C4']|].
  split; [|exists z', st'; reflexivity].
  unfold GzReadRun.gz_rdW, GzReadRun.gz_rdWB, GzReadRun.gz_wq, GzReadRun.gz_ui. cbn.
  split; [split; [intros z0 st0 X; injection X as <- <-; exact (conj WB' ZR') | exact IB]|].
  split; intros z0 st0 X; injection X as _ <-; [exact WQ' | exact UI'].
Qed.

Definition rlookW (g : gzst) (r : Z * gzst) (kept : list N) : Prop :=
  rlook g r kept /\ GzReadM.gz_rhinv (snd r) /\ GzReadRun.gz_rdW (snd r).

Lemma look_commit_runW : forall (UIR : GzReadCarS.gz_resetH_ui_stmt) garb n (F : gzst -> gzst) g g2 K, 0 <= n ->
  (forall x, gz_blks (F x) = gz_blks x) -> (forall x, gz_self (F x) = gz_self x) -> (forall x, ilt x -> ilt (F x)) ->
  (forall x, GzReadM.gz_rhinv x -> (exists z st, gz_strm x = GzInf z st) -> GzReadM.gz_rhinv (F x)) ->
  (forall x, GzReadRun.gz_rdW x -> GzReadRun.gz_rdW (F x)) ->
  Permutation (gz_blks g2) K -> gz_self g2 = gz_self g -> ilt g2 -> 0 < gz_size g2 ->
  GzReadM.gz_rhinv g2 -> GzReadRun.gz_rdW g2 ->
  GzRunFacts.gz_runL n n garb (fun hk => ZIface.sbind (GzReadM.gz_inf_reset hk g2) (fun g3 => ZIface.sret (0, F g3))) K
    (rlookW g).
Proof.
  intros UIR garb n F g g2 K N0 FB FS FI FR FW P2 S2 IL2 SZ RH2 RW2.
  assert (EX : exists z st, gz_strm g2 = GzInf z st)
    by (pose proof RH2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R13 & _); exact (R13 SZ)).
  eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := n) (j2 := n); [lia | lia | lia | |].
  { apply gz_runL_eqP with (P := fun g3 => GzReadM.gz_rhinv g3 /\ GzReadRun.gz_rdW g3 /\ (exists z st, gz_strm g3 = GzInf z st)).
    - apply gz_inf_reset_runL; exact P2.
    - intros gh g3 gh' _ E. exact (reset_facts UIR garb g2 gh g3 gh' RH2 RW2 EX E). }
  intros g3 K3 ((P3 & s' & ->) & RH3 & RW3 & EX3). apply GzRunFacts.gz_runL_ret; [lia | lia |].
  unfold rlookW, rlook. cbn [snd].
  split; [|split; [exact (FR _ RH3 EX3) | exact (FW _ RW3)]].
  split; [rewrite FB; exact P3|]. split; [rewrite FS; exact S2|]. apply FI.
  destruct IL2 as (M & Pa & A & W & _). split; [exact M|]. split; [exact Pa|]. split; [exact A|]. split; [exact W|].
  intros S0. cbn in S0. lia.
Qed.




Lemma avail_runW : forall garb g K, ilt g -> GzReadM.gz_rhinv g -> GzReadRun.gz_rdW g -> 0 < gz_size g ->
  Permutation (gz_blks g) K ->
  GzRunFacts.gz_runL 1 1 garb (fun hk => GzReadM.gz_avail_m strerr gzerr hk g) K
    (fun r kept => ravail g r kept /\ GzReadM.gz_rhinv (snd r) /\ GzReadRun.gz_rdW (snd r)).
Proof.
  intros garb g K IL RH RW SZ P.
  eapply GzRunFacts.gz_runL_weaken with (n := 1) (j := 1)
    (R := fun r kept => ravail g r kept /\ (GzReadM.gz_rhinv (snd r) /\ in_bytes (snd r))); [lia | lia | |].
  - intros [rc g2] kept (RA & RH2 & IB2). split; [exact RA|]. split; [exact RH2|].
    destruct RA as (_ & _ & _ & _ & _ & T2 & _). cbn [snd] in *. destruct RW as ((WB & _) & WQ & UI).
    unfold GzReadRun.gz_rdW, GzReadRun.gz_rdWB, GzReadRun.gz_wq, GzReadRun.gz_ui. rewrite T2.
    exact (conj (conj WB IB2) (conj WQ UI)).
  - apply gz_runL_eqP; [apply gz_avail_runL2K; [exact IL | exact P]|].
    intros gh [rc g2] gh' W E. cbn [snd].
    destruct (GzReadFacts.gz_avail_m_rhinv strerr garb g gh rc g2 gh' RH SZ E) as [_ R2].
    split; [exact R2|]. destruct RW as ((_ & IB) & _). pose proof RH as (_ & _ & _ & _ & _ & R6 & _).
    exact (avail_in_bytes garb g gh rc g2 gh' W IB (proj2 R6) E).
Qed.

 
Lemma copy_inv : forall g2, GzReadM.gz_rhinv g2 -> 0 < gz_size g2 -> gz_avail_in g2 <> 0 ->
  GzReadM.gz_rhinv (gz_set_how COPY (gz_set_avail_in 0 (gz_set_x (gz_avail_in g2) 0 (gz_pos g2)
    (match gz_out g2 with
     | Some (bo, oo) => gz_set_out (Some (bo, GzReadM.write_at oo 0 (GzReadM.gz_in_bytes g2))) g2
     | None => g2
     end)))).
Proof.
  intros g2 RH SZ AI.
  pose proof RH as (_ & _ & R3 & _ & _ & R6 & R7 & _).
  destruct R3 as [(Z0 & _) | (_ & bi & ii & bo & oo & EI & LI & EO & LO)]; [lia|].
  destruct (R7 ltac:(lia)) as (q & EQ & Q0 & QA).
  rewrite EO.
  assert (L : Z.of_nat (length (GzReadM.gz_in_bytes g2)) = gz_avail_in g2).
  { assert (QL : q + gz_avail_in g2 <= Z.of_nat (length ii)) by lia.
    pose proof (in_bytes_len g2 bi ii q EI EQ Q0 (proj1 R6) QL) as X. unfold ZIface.zlength in X. exact X. }
  rewrite <- L.
  apply rhinv_set_how_copy, rhinv_set_avail0. apply rhinv_out_x; [exact RH | exact SZ | exact EO | rewrite L; lia].
Qed.

Lemma gz_look_runW2 : forall (UI2 : GzReadCarS.gz_init2_ui_stmt) (UIR : GzReadCarS.gz_resetH_ui_stmt) garb g,
  (forall x y, 0 <= garb x y < 256) -> ilt g -> GzReadM.gz_rhinv g -> GzReadRun.gz_rdW g ->
  GzRunFacts.gz_runL 4 4 garb (fun hk => GzReadM.gz_look_m strerr gzerr hk g) (gz_blks g) (rlookW g).
Proof.
  intros UI2 UIR garb g GB IL RH RW. unfold GzReadM.gz_look_m.
  eapply gz_runL_bindN with (n1 := 3) (j1 := 3) (n2 := 1) (j2 := 1);
    [lia | lia | lia | apply gz_look_alloc_runW; [exact UI2 | exact GB | exact IL | exact RH | exact RW] |].
  intros [ok g1] K1 E1. destruct E1 as ((P1 & IL1 & S1 & PB1 & H1 & HW1 & D1 & J1 & SZ1) & RH1 & RW1).
  cbn [fst snd] in P1, IL1, S1, PB1, H1, HW1, D1, J1, SZ1, RH1, RW1.
  cbv beta iota zeta.
  destruct ok; cbn [negb];
    [| apply GzRunFacts.gz_runL_ret; [lia | lia | exact (conj (conj P1 (conj S1 IL1)) (conj RH1 RW1))]].
  specialize (SZ1 eq_refl).
  assert (FI3 : forall (F : gzst -> gzst), (forall x, gz_msg (F x) = gz_msg x) -> (forall x, gz_err (F x) = gz_err x) ->
                (forall x, gz_path (F x) = gz_path x) -> (forall x, gz_avail_in (F x) = gz_avail_in x) ->
                (forall x, gz_size (F x) = gz_size x) -> (forall x, gz_want (F x) = gz_want x) ->
                (forall x, gz_in (F x) = gz_in x) -> (forall x, gz_out (F x) = gz_out x) -> (forall x, gz_strm (F x) = gz_strm x) ->
                forall x, ilt x -> ilt (F x)).
  { intros F Fm Fe Fp Fa Fs Fw Fi Fo Ft x (M & Pa & A & W & Z0). unfold ilt, GzReadRun.gz_msgok, GzPathS.gz_path_ok in *.
    rewrite Fm, Fe, Fp, Fa, Fs, Fw, Fi, Fo, Ft. exact (conj M (conj Pa (conj A (conj W Z0)))). }
  assert (FR3 : forall j x, GzReadM.gz_rhinv x -> (exists z st, gz_strm x = GzInf z st) ->
                GzReadM.gz_rhinv (gz_set_direct 0 (gz_set_junk j (gz_set_how GZIP x))))
    by (intros j x RX EX; exact (rhinv_set_junk _ j (rhinv_set_how_gzip x RX EX))).
  assert (FW3 : forall j x, GzReadRun.gz_rdW x -> GzReadRun.gz_rdW (gz_set_direct 0 (gz_set_junk j (gz_set_how GZIP x))))
    by (intros j x X; exact X).
  destruct ((gz_direct g1 =? -1) || (gz_junk g1 =? 0)).
  - destruct ((gz_junk g1 =? 0) && (gz_avail_in g1 =? 0)).
    + eapply gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0);
        [lia | lia | lia | apply avail_runW; [exact IL1 | exact RH1 | exact RW1 | exact SZ1 | exact P1] |].
      intros [rc g2] K2 E2. destruct E2 as ((P2 & IL2 & S2 & Z2 & _) & RH2 & RW2). cbn [fst snd] in *. cbv beta iota.
      destruct (rc =? -1);
        [apply GzRunFacts.gz_runL_ret; [lia | lia | exact (conj (conj P2 (conj (eq_trans S2 S1) IL2)) (conj RH2 RW2))]|].
      destruct (gz_avail_in g2 =? 0);
        [apply GzRunFacts.gz_runL_ret; [lia | lia | exact (conj (conj P2 (conj (eq_trans S2 S1) IL2)) (conj RH2 RW2))]|].
      apply (look_commit_runW UIR); try lia; try (intros x; reflexivity); try exact P2; try exact (eq_trans S2 S1);
        try exact IL2; try exact RH2; try exact RW2.
      all: first [apply FI3; intros x; reflexivity | intros x; apply FR3 | intros x; apply FW3].
    + apply (look_commit_runW UIR); try lia; try (intros x; reflexivity); try exact P1; try exact S1; try exact IL1;
        try exact RH1; try exact RW1.
      all: first [apply FI3; intros x; reflexivity | intros x; apply FR3 | intros x; apply FW3].
  - eapply gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0);
      [lia | lia | lia | apply avail_runW; [exact IL1 | exact RH1 | exact RW1 | exact SZ1 | exact P1] |].
    intros [rc g2] K2 E2. destruct E2 as ((P2 & IL2 & S2 & Z2 & O2 & _) & RH2 & RW2). cbn [fst snd] in *. cbv beta iota.
    destruct (rc =? -1);
      [apply GzRunFacts.gz_runL_ret; [lia | lia | exact (conj (conj P2 (conj (eq_trans S2 S1) IL2)) (conj RH2 RW2))]|].
    destruct ((gz_avail_in g2 =? 0) || (negb (gz_again g2 =? 0) && (gz_avail_in g2 <? 4))) eqn:B;
      [apply GzRunFacts.gz_runL_ret; [lia | lia | exact (conj (conj P2 (conj (eq_trans S2 S1) IL2)) (conj RH2 RW2))]|].
    destruct ((3 <? gz_avail_in g2) && GzReadM.gz_magic4 (GzReadM.gz_in_bytes g2)).
    + apply (look_commit_runW UIR); try lia; try (intros x; reflexivity); try exact P2; try exact (eq_trans S2 S1);
        try exact IL2; try exact RH2; try exact RW2.
      all: first [apply FI3; intros x; reflexivity | intros x; apply FR3 | intros x; apply FW3].
    + apply orb_false_iff in B. destruct B as [B _]. apply Z.eqb_neq in B.
      pose proof (copy_inv g2 RH2 ltac:(lia) B) as CI.
      apply GzRunFacts.gz_runL_ret; [lia | lia |]. unfold rlookW, rlook. cbn [snd].
      destruct (gz_out g2) as [[bo oo]|] eqn:EO.
      * split; [|split; [exact CI | exact RW2]].
        split; [rewrite (blks_cong g2); [exact P2 | reflexivity | reflexivity | reflexivity | cbn; rewrite EO; reflexivity
                                          | reflexivity | reflexivity]|].
        split; [exact (eq_trans S2 S1)|].
        destruct IL2 as (M & Pa & A & W & _). split; [exact M|]. split; [exact Pa|]. cbn. split; [lia|]. split; [exact W|].
        intros S0. lia.
      * split; [|split; [exact CI | exact RW2]].
        split; [rewrite (blks_cong g2); [exact P2 | reflexivity | reflexivity | reflexivity | cbn; rewrite EO; reflexivity
                                          | reflexivity | reflexivity]|].
        split; [exact (eq_trans S2 S1)|].
        destruct IL2 as (M & Pa & A & W & _). split; [exact M|]. split; [exact Pa|]. cbn. split; [lia|]. split; [exact W|].
        intros S0. lia.
Qed.

 
Lemma gz_look_runW_ui : GzReadCarS.gz_init2_ui_stmt -> GzReadCarS.gz_resetH_ui_stmt -> GzReadRun.gz_look_runW_stmt.
Proof.
  intros UI2 UIR g ((RH & H0) & MO) RW. unfold GzReadFuel.rd_look.
  eapply GzRunFacts.gz_runL_weaken with (n := 4) (j := 4) (R := rlookW g); [lia | lia | |].
  - intros r kept ((P & S & IL) & RH' & RW'). unfold GzReadRun.rrelW, GzReadRun.rrel, GzReadRun.rrelI.
    split; [|exact RW']. split; [exact (conj RH' (proj1 IL))|]. split; [exact P | exact S].
  - apply gz_look_runW2; [exact UI2 | exact UIR | intros x y; unfold ZHooksD.G0; lia | apply ilt_of_rhinvE; exact (conj RH MO)
                          | exact RH | exact RW].
Qed.




Lemma gz_avail_runW : GzReadRun.gz_avail_runW_stmt.
Proof.
  intros g (RH & MO) RW SZ.
  eapply GzRunFacts.gz_runL_weaken with (n := 1) (j := 1)
    (R := fun r kept => ravail g r kept /\ GzReadM.gz_rhinv (snd r) /\ GzReadRun.gz_rdW (snd r)); [lia | lia | |].
  - intros r kept ((P & IL & S & _) & RH' & RW'). unfold GzReadRun.rrelW, GzReadRun.rrel, GzReadRun.rrelI.
    split; [|exact RW']. split; [exact (conj RH' (proj1 IL))|]. split; [exact P | exact S].
  - apply avail_runW; [apply ilt_of_rhinvE; exact (conj RH MO) | exact RH | exact RW | exact SZ | apply Permutation_refl].
Qed.




Lemma window_inflateReset : forall iv s z,
  InflateState.is_window_blk (fst (fst (Inflate.inflateReset iv s z))) = InflateState.is_window_blk s.
Proof.
  intros iv s z. unfold Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp.
  destruct (Inflate.inflateStateCheck s); [reflexivity|]. cbv zeta.
  repeat (match goal with |- context [if ?b then _ else _] => destruct b end); destruct s; reflexivity.
Qed.

Lemma resetH_window : forall St (hooks : ZIface.zhooks St) st z g st' z' rc g', GzReadCarS.wq st ->
  InflateSync.inflateResetH_m hooks st z g = Prog.MRet ((st', z', rc), g') ->
  InflateState.is_window_blk st' = InflateState.is_window_blk st.
Proof.
  intros St hooks st z g st' z' rc g' (E & NZ) H. unfold InflateSync.inflateResetH_m in H.
  destruct (Inflate.inflateStateCheck st) eqn:C.
  - unfold InflateSync.inflateResetH in H. rewrite C in H. unfold ZIface.sret in H.
    injection H as Es _ _ _. subst st'. reflexivity.
  - rewrite (InflateSync.inflateResetH_noop InflateState.ivar_ref hooks st z C E) in H.
    unfold ZIface.sret in H. injection H as ER _.
    pose proof (window_inflateReset InflateState.ivar_ref (InflateState.iset_wrap st (InflateState.is_reqwrap st)) z) as W.
    rewrite ER in W. cbn [fst] in W. rewrite W. destruct st; reflexivity.
Qed.

Lemma inf_reset_nowin : forall garb g gh g3 gh', GzReadRun.gz_wq g ->
  GzReadM.gz_inf_reset (ZHooksS.hooksS garb) g gh = Prog.MRet (g3, gh') ->
  GzReadRun.gz_nowin g3 = GzReadRun.gz_nowin g.
Proof.
  intros garb g gh g3 gh' WQ E. unfold GzReadM.gz_inf_reset in E.
  destruct (gz_strm g) as [|z ds|z st] eqn:ES.
  1,2: unfold ZIface.sret in E; injection E as <- _; reflexivity.
  unfold ZIface.sbind in E.
  destruct (InflateSync.inflateResetH_m (ZHooksS.gh_z (ZHooksS.hooksS garb)) st z gh) as [[[[st' z'] rc] gh1]| | |] eqn:EH;
    cbn [Prog.mbind fst snd] in E; try discriminate E.
  cbv beta iota in E. unfold ZIface.sret in E. injection E as <- _.
  pose proof (resetH_window _ _ _ _ _ _ _ _ _ (WQ z st ES) EH) as W.
  unfold GzReadRun.gz_nowin. cbn [gz_strm gz_set_strm]. rewrite ES, W. reflexivity.
Qed.




Lemma gz_runLd_weakenR : forall {A} (n n' : A -> Z) j garb (m : GH -> SMG A) own R,
  (forall a kept, R a kept -> n a <= n' a) -> GzRunFacts.gz_runLd n j garb m own R -> GzRunFacts.gz_runLd n' j garb m own R.
Proof.
  intros A n n' j garb m own R Hn H gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & K & Q & P & SW' & R0).
  exists a, gh', es.
  split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact EV|]. split; [exact T|].
  split; [specialize (Hn a _ R0); lia|]. split; [exact Q|]. split; [exact P|]. split; [exact SW' | exact R0].
Qed.

Lemma phi_range : forall g, 0 <= GzReadRun.gz_phi g <= 4.
Proof.
  intros g. unfold GzReadRun.gz_phi. pose proof (nowin_range g). destruct (gz_size g =? 0); lia.
Qed.

Definition n_alloc (g : gzst) (r : bool * gzst) : Z :=
  if fst r then GzReadRun.gz_phi g - GzReadRun.gz_phi (snd r) else GzReadRun.gz_phi g + 1.
Definition n_look (g : gzst) (r : Z * gzst) : Z :=
  if fst r =? -1 then GzReadRun.gz_phi g + 1 else GzReadRun.gz_phi g - GzReadRun.gz_phi (snd r).

Lemma look_alloc_runLd : forall (UI2 : GzReadCarS.gz_init2_ui_stmt) garb g, (forall x y, 0 <= garb x y < 256) ->
  ilt g -> GzReadM.gz_rhinv g -> GzReadRun.gz_rdW g ->
  GzRunFacts.gz_runLd (n_alloc g) 3 garb (fun hk => GzReadM.gz_look_alloc gzerr hk g) (gz_blks g) (rlaW g).
Proof.
  intros UI2 garb g GB IL RH RW.
  destruct (gz_size g =? 0) eqn:ES.
  - apply Z.eqb_eq in ES. pose proof IL as (_ & _ & _ & _ & Z0). destruct (Z0 ES) as (_ & _ & N0).
    assert (PH : GzReadRun.gz_phi g = 4)
      by (unfold GzReadRun.gz_phi, GzReadRun.gz_nowin; rewrite ES, N0; reflexivity).
    apply (gz_runLd_weakenR (fun _ => 3)); [|apply GzRunFacts.gz_runLd_of_runL, gz_look_alloc_runW; assumption].
    intros [ok g1] kept ((_ & _ & _ & _ & _ & _ & _ & _ & SZ1) & _). unfold n_alloc. cbn [fst snd] in *.
    pose proof (phi_range g1) as R1. destruct ok; [|lia].
    specialize (SZ1 eq_refl). unfold GzReadRun.gz_phi in *. destruct (gz_size g1 =? 0) eqn:E1; [apply Z.eqb_eq in E1; lia|].
    pose proof (nowin_range g1). lia.
  - unfold GzReadM.gz_look_alloc. rewrite ES. cbn [negb].
    apply gz_runLd_ret; [unfold n_alloc; cbn [fst snd]; lia | lia |].
    apply Z.eqb_neq in ES. pose proof IL as (_ & _ & AI & _). split; [|exact (conj RH RW)].
    split; [apply Permutation_refl|]. split; [exact IL|]. repeat (split; [reflexivity|]). intros _. cbn. lia.
Qed.

Lemma avail_runLdW : forall garb g K, ilt g -> GzReadM.gz_rhinv g -> GzReadRun.gz_rdW g -> 0 < gz_size g ->
  Permutation (gz_blks g) K ->
  GzRunFacts.gz_runLd n_rc 1 garb (fun hk => GzReadM.gz_avail_m strerr gzerr hk g) K
    (fun r kept => ravail g r kept /\ GzReadM.gz_rhinv (snd r) /\ GzReadRun.gz_rdW (snd r)).
Proof.
  intros garb g K IL RH RW SZ P.
  apply (GzRunFacts.gz_runLd_weaken n_rc n_rc 1 1 garb _ K
           (fun r kept => ravail g r kept /\ (GzReadM.gz_rhinv (snd r) /\ in_bytes (snd r)))); [intros a; lia | lia | |].
  - intros [rc g2] kept (RA & RH2 & IB2). split; [exact RA|]. split; [exact RH2|].
    destruct RA as (_ & _ & _ & _ & _ & T2 & _). cbn [snd] in *. destruct RW as ((WB & _) & WQ & UI).
    unfold GzReadRun.gz_rdW, GzReadRun.gz_rdWB, GzReadRun.gz_wq, GzReadRun.gz_ui. rewrite T2.
    exact (conj (conj WB IB2) (conj WQ UI)).
  - apply (GzRunFacts.gz_runLd_perm n_rc 1 garb _ (gz_blks g) K); [exact P | |].
    + intros a k k' Pk (R & F). split; [|exact F]. destruct R as (Pa & R'). exact (conj (perm_trans Pa Pk) R').
    + apply gz_runLd_eqP; [apply gz_avail_runLd2; exact IL|].
      intros gh [rc g2] gh' W E. cbn [snd].
      destruct (GzReadFacts.gz_avail_m_rhinv strerr garb g gh rc g2 gh' RH SZ E) as [_ R2].
      split; [exact R2|]. destruct RW as ((_ & IB) & _). pose proof RH as (_ & _ & _ & _ & _ & R6 & _).
      exact (avail_in_bytes garb g gh rc g2 gh' W IB (proj2 R6) E).
Qed.

 
Lemma look_commit_runLdW : forall (UIR : GzReadCarS.gz_resetH_ui_stmt) garb (F : gzst -> gzst) g g2 K,
  (forall x, gz_blks (F x) = gz_blks x) -> (forall x, gz_self (F x) = gz_self x) -> (forall x, ilt x -> ilt (F x)) ->
  (forall x, GzReadM.gz_rhinv x -> (exists z st, gz_strm x = GzInf z st) -> GzReadM.gz_rhinv (F x)) ->
  (forall x, GzReadRun.gz_rdW x -> GzReadRun.gz_rdW (F x)) -> (forall x, GzReadRun.gz_phi (F x) = GzReadRun.gz_phi x) ->
  Permutation (gz_blks g2) K -> gz_self g2 = gz_self g -> ilt g2 -> 0 < gz_size g2 ->
  GzReadM.gz_rhinv g2 -> GzReadRun.gz_rdW g2 ->
  GzRunFacts.gz_runL 0 0 garb (fun hk => ZIface.sbind (GzReadM.gz_inf_reset hk g2) (fun g3 => ZIface.sret (0, F g3))) K
    (fun r kept => rlookW g r kept /\ GzReadRun.gz_phi (snd r) = GzReadRun.gz_phi g2 /\ fst r = 0).
Proof.
  intros UIR garb F g g2 K FB FS FI FR FW FP P2 S2 IL2 SZ RH2 RW2.
  assert (EX : exists z st, gz_strm g2 = GzInf z st)
    by (pose proof RH2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R13 & _); exact (R13 SZ)).
  assert (WQ2 : GzReadRun.gz_wq g2) by exact (proj1 (proj2 RW2)).
  eapply gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 0) (j2 := 0); [lia | lia | lia | |].
  { apply gz_runL_eqP with (P := fun g3 => (GzReadM.gz_rhinv g3 /\ GzReadRun.gz_rdW g3 /\ (exists z st, gz_strm g3 = GzInf z st))
                                            /\ GzReadRun.gz_nowin g3 = GzReadRun.gz_nowin g2).
    - apply gz_inf_reset_runL; exact P2.
    - intros gh g3 gh' _ E. split; [exact (reset_facts UIR garb g2 gh g3 gh' RH2 RW2 EX E)|].
      exact (inf_reset_nowin garb g2 gh g3 gh' WQ2 E). }
  intros g3 K3 ((P3 & s' & ->) & (RH3 & RW3 & EX3) & NW3). apply GzRunFacts.gz_runL_ret; [lia | lia |].
  unfold rlookW, rlook. cbn [snd].
  split; [split; [|split; [exact (FR _ RH3 EX3) | exact (FW _ RW3)]]|].
  - split; [rewrite FB; exact P3|]. split; [rewrite FS; exact S2|]. apply FI.
    destruct IL2 as (M & Pa & A & W & _). split; [exact M|]. split; [exact Pa|]. split; [exact A|]. split; [exact W|].
    intros S0. cbn in S0. lia.
  - cbn [fst]. split; [rewrite FP; unfold GzReadRun.gz_phi; rewrite NW3; reflexivity | reflexivity].
Qed.




Lemma gz_runLd_weakenRR : forall {A} (n n' : A -> Z) j garb (m : GH -> SMG A) own R R',
  (forall a kept, R a kept -> n a <= n' a /\ R' a kept) ->
  GzRunFacts.gz_runLd n j garb m own R -> GzRunFacts.gz_runLd n' j garb m own R'.
Proof.
  intros A n n' j garb m own R R' Hn H gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & K & Q & P & SW' & R0).
  destruct (Hn a _ R0) as (N1 & R1).
  exists a, gh', es.
  split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact EV|]. split; [exact T|].
  split; [lia|]. split; [exact Q|]. split; [exact P|]. split; [exact SW' | exact R1].
Qed.

Lemma n_look_m1 : forall g g', n_look g (-1, g') = GzReadRun.gz_phi g + 1.
Proof. reflexivity. Qed.
Lemma n_look_0 : forall g g', n_look g (0, g') = GzReadRun.gz_phi g - GzReadRun.gz_phi g'.
Proof. reflexivity. Qed.
Lemma n_alloc_t : forall g g', n_alloc g (true, g') = GzReadRun.gz_phi g - GzReadRun.gz_phi g'.
Proof. reflexivity. Qed.
Lemma n_alloc_f : forall g g', n_alloc g (false, g') = GzReadRun.gz_phi g + 1.
Proof. reflexivity. Qed.
Lemma n_rc_val : forall {Y} (r : Z) (y : Y), n_rc (r, y) = if r =? -1 then 1 else 0.
Proof. reflexivity. Qed.

Lemma gz_look_runLdW : forall (UI2 : GzReadCarS.gz_init2_ui_stmt) (UIR : GzReadCarS.gz_resetH_ui_stmt) garb g,
  (forall x y, 0 <= garb x y < 256) -> ilt g -> GzReadM.gz_rhinv g -> GzReadRun.gz_rdW g ->
  GzRunFacts.gz_runLd (n_look g) 4 garb (fun hk => GzReadM.gz_look_m strerr gzerr hk g) (gz_blks g) (rlookW g).
Proof.
  intros UI2 UIR garb g GB IL RH RW. unfold GzReadM.gz_look_m.
  eapply (gz_runLd_bindS (n_alloc g) (n_look g) 3 1 4 garb); [lia | lia | apply look_alloc_runLd; assumption |].
  intros [ok g1] K1 E1. destruct E1 as ((P1 & IL1 & S1 & PB1 & H1 & HW1 & D1 & J1 & SZ1) & RH1 & RW1).
  cbn [fst snd] in P1, IL1, S1, PB1, H1, HW1, D1, J1, SZ1, RH1, RW1.
  cbv beta iota zeta.
  pose proof (phi_range g) as PG. pose proof (phi_range g1) as PG1.
  destruct ok; cbn [negb].
  2:{ apply gz_runLd_ret; [rewrite n_look_m1, n_alloc_f; lia | lia |].
      exact (conj (conj P1 (conj S1 IL1)) (conj RH1 RW1)). }
  specialize (SZ1 eq_refl). rewrite n_alloc_t.
  assert (FI3 : forall (F : gzst -> gzst), (forall x, gz_msg (F x) = gz_msg x) -> (forall x, gz_err (F x) = gz_err x) ->
                (forall x, gz_path (F x) = gz_path x) -> (forall x, gz_avail_in (F x) = gz_avail_in x) ->
                (forall x, gz_size (F x) = gz_size x) -> (forall x, gz_want (F x) = gz_want x) ->
                (forall x, gz_in (F x) = gz_in x) -> (forall x, gz_out (F x) = gz_out x) -> (forall x, gz_strm (F x) = gz_strm x) ->
                forall x, ilt x -> ilt (F x)).
  { intros F Fm Fe Fp Fa Fs Fw Fi Fo Ft x (M & Pa & A & W & Z0). unfold ilt, GzReadRun.gz_msgok, GzPathS.gz_path_ok in *.
    rewrite Fm, Fe, Fp, Fa, Fs, Fw, Fi, Fo, Ft. exact (conj M (conj Pa (conj A (conj W Z0)))). }
  assert (FR3 : forall j x, GzReadM.gz_rhinv x -> (exists z st, gz_strm x = GzInf z st) ->
                GzReadM.gz_rhinv (gz_set_direct 0 (gz_set_junk j (gz_set_how GZIP x))))
    by (intros j x RX EX; exact (rhinv_set_junk _ j (rhinv_set_how_gzip x RX EX))).
  assert (FW3 : forall j x, GzReadRun.gz_rdW x -> GzReadRun.gz_rdW (gz_set_direct 0 (gz_set_junk j (gz_set_how GZIP x))))
    by (intros j x X; exact X).
   
  assert (CM : forall (j : Z) (NB : Z * gzst -> Z) (F : gzst -> gzst) g2 K, 0 <= j -> (forall x, gz_blks (F x) = gz_blks x) ->
            (forall x, gz_self (F x) = gz_self x) -> (forall x, ilt x -> ilt (F x)) ->
            (forall x, GzReadM.gz_rhinv x -> (exists z st, gz_strm x = GzInf z st) -> GzReadM.gz_rhinv (F x)) ->
            (forall x, GzReadRun.gz_rdW x -> GzReadRun.gz_rdW (F x)) ->
            (forall x, GzReadRun.gz_phi (F x) = GzReadRun.gz_phi x) ->
            Permutation (gz_blks g2) K -> gz_self g2 = gz_self g -> ilt g2 -> 0 < gz_size g2 ->
            GzReadM.gz_rhinv g2 -> GzReadRun.gz_rdW g2 -> GzReadRun.gz_phi g2 = GzReadRun.gz_phi g1 ->
            (forall b, fst b = 0 -> GzReadRun.gz_phi (snd b) = GzReadRun.gz_phi g1 -> 0 <= NB b) ->
            GzRunFacts.gz_runLd NB j garb
              (fun hk => ZIface.sbind (GzReadM.gz_inf_reset hk g2) (fun g3 => ZIface.sret (0, F g3))) K (rlookW g)).
  { intros j NB F g2 K J0 FB FS FI FR FW FP P2 S2 IL2 SZ2 RH2 RW2 PH2 HNB.
    apply (gz_runLd_weakenRR (fun _ => 0) NB j garb _ K
             (fun r kept => rlookW g r kept /\ GzReadRun.gz_phi (snd r) = GzReadRun.gz_phi g2 /\ fst r = 0)).
    - intros b kept (RL & PH & F0). split; [|exact RL]. apply HNB; [exact F0 | rewrite PH; exact PH2].
    - eapply GzRunFacts.gz_runLd_weaken with (n := fun _ => 0) (j := 0); [intros a; lia | lia | intros a k X; exact X |].
      apply GzRunFacts.gz_runLd_of_runL.
      apply (look_commit_runLdW UIR garb F g g2 K FB FS FI FR FW FP P2 S2 IL2 SZ2 RH2 RW2). }
  assert (NBc : forall c b, c = 0 -> fst b = 0 -> GzReadRun.gz_phi (snd b) = GzReadRun.gz_phi g1 ->
                0 <= n_look g b - n_alloc g (true, g1) - c).
  { intros c [r0 g4] -> F0 PH. cbn [fst snd] in F0, PH. subst r0. rewrite n_look_0, n_alloc_t. lia. }
  assert (NBd : forall b, fst b = 0 -> GzReadRun.gz_phi (snd b) = GzReadRun.gz_phi g1 ->
                0 <= n_look g b - n_alloc g (true, g1)).
  { intros [r0 g4] F0 PH. cbn [fst snd] in F0, PH. subst r0. rewrite n_look_0, n_alloc_t. lia. }
  destruct ((gz_direct g1 =? -1) || (gz_junk g1 =? 0)).
  - destruct ((gz_junk g1 =? 0) && (gz_avail_in g1 =? 0)).
    + eapply (gz_runLd_bindS n_rc _ 1 0 1 garb);
        [lia | lia | apply avail_runLdW; [exact IL1 | exact RH1 | exact RW1 | exact SZ1 | exact P1] |].
      intros [rc g2] K2 E2. destruct E2 as ((P2 & IL2 & S2 & Z2 & O2 & T2 & _) & RH2 & RW2). cbn [fst snd] in *.
      cbv beta iota.
      assert (PH2 : GzReadRun.gz_phi g2 = GzReadRun.gz_phi g1)
        by (unfold GzReadRun.gz_phi, GzReadRun.gz_nowin; rewrite Z2, T2; reflexivity).
      destruct (rc =? -1) eqn:RC.
      { apply gz_runLd_ret; [first [rewrite n_look_m1 | rewrite n_look_0]; rewrite n_rc_val, RC; cbv beta iota; lia | lia |].
        exact (conj (conj P2 (conj (eq_trans S2 S1) IL2)) (conj RH2 RW2)). }
      destruct (gz_avail_in g2 =? 0).
      { apply gz_runLd_ret; [first [rewrite n_look_m1 | rewrite n_look_0]; rewrite n_rc_val, RC; cbv beta iota; lia | lia |].
        exact (conj (conj P2 (conj (eq_trans S2 S1) IL2)) (conj RH2 RW2)). }
      assert (NR : n_rc (rc, g2) = 0) by (unfold n_rc; cbn [fst]; rewrite RC; reflexivity).
      apply CM; try (intros x; reflexivity); try exact P2; try exact (eq_trans S2 S1); try exact IL2; try exact RH2;
        try exact RW2; try exact PH2; try lia.
      * apply FI3; intros x; reflexivity.
      * intros x; apply FR3.
      * intros x; apply FW3.
      * intros b F0 PH. apply (NBc (n_rc (rc, g2)) b NR F0 PH).
    + apply CM; try (intros x; reflexivity); try exact P1; try exact S1; try exact IL1; try exact RH1; try exact RW1;
        try reflexivity; try lia.
      * apply FI3; intros x; reflexivity.
      * intros x; apply FR3.
      * intros x; apply FW3.
      * exact NBd.
  - eapply (gz_runLd_bindS n_rc _ 1 0 1 garb);
      [lia | lia | apply avail_runLdW; [exact IL1 | exact RH1 | exact RW1 | exact SZ1 | exact P1] |].
    intros [rc g2] K2 E2. destruct E2 as ((P2 & IL2 & S2 & Z2 & O2 & T2 & _) & RH2 & RW2). cbn [fst snd] in *.
    cbv beta iota.
    assert (PH2 : GzReadRun.gz_phi g2 = GzReadRun.gz_phi g1)
      by (unfold GzReadRun.gz_phi, GzReadRun.gz_nowin; rewrite Z2, T2; reflexivity).
    destruct (rc =? -1) eqn:RC.
    { apply gz_runLd_ret; [first [rewrite n_look_m1 | rewrite n_look_0]; rewrite n_rc_val, RC; cbv beta iota; lia | lia |].
      exact (conj (conj P2 (conj (eq_trans S2 S1) IL2)) (conj RH2 RW2)). }
    assert (NR : n_rc (rc, g2) = 0) by (unfold n_rc; cbn [fst]; rewrite RC; reflexivity).
    destruct ((gz_avail_in g2 =? 0) || (negb (gz_again g2 =? 0) && (gz_avail_in g2 <? 4))) eqn:B.
    { apply gz_runLd_ret; [first [rewrite n_look_m1 | rewrite n_look_0]; rewrite n_rc_val, RC; cbv beta iota; lia | lia |].
      exact (conj (conj P2 (conj (eq_trans S2 S1) IL2)) (conj RH2 RW2)). }
    destruct ((3 <? gz_avail_in g2) && GzReadM.gz_magic4 (GzReadM.gz_in_bytes g2)).
    + apply CM; try (intros x; reflexivity); try exact P2; try exact (eq_trans S2 S1); try exact IL2; try exact RH2;
        try exact RW2; try exact PH2; try lia.
      * apply FI3; intros x; reflexivity.
      * intros x; apply FR3.
      * intros x; apply FW3.
      * intros b F0 PH. apply (NBc (n_rc (rc, g2)) b NR F0 PH).
    + apply orb_false_iff in B. destruct B as [B _]. apply Z.eqb_neq in B.
      pose proof (copy_inv g2 RH2 ltac:(lia) B) as CI.
      apply gz_runLd_ret; [|lia|].
      * apply (NBc (n_rc (rc, g2))); [exact NR | reflexivity|]. cbn [snd].
        rewrite <- PH2. destruct (gz_out g2) as [[bo oo]|]; reflexivity.
      * unfold rlookW, rlook. cbn [snd].
        destruct (gz_out g2) as [[bo oo]|] eqn:EO.
        -- split; [|split; [exact CI | exact RW2]].
           split; [rewrite (blks_cong g2); [exact P2 | reflexivity | reflexivity | reflexivity | cbn; rewrite EO; reflexivity
                                             | reflexivity | reflexivity]|].
           split; [exact (eq_trans S2 S1)|].
           destruct IL2 as (M & Pa & A & W & _). split; [exact M|]. split; [exact Pa|]. cbn. split; [lia|].
           split; [exact W|]. intros S0. lia.
        -- split; [|split; [exact CI | exact RW2]].
           split; [rewrite (blks_cong g2); [exact P2 | reflexivity | reflexivity | reflexivity | cbn; rewrite EO; reflexivity
                                             | reflexivity | reflexivity]|].
           split; [exact (eq_trans S2 S1)|].
           destruct IL2 as (M & Pa & A & W & _). split; [exact M|]. split; [exact Pa|]. cbn. split; [lia|].
           split; [exact W|]. intros S0. lia.
Qed.




Definition n_dout (g : gzst) (r : Z * list Z * gzst) : Z :=
  GzReadRun.gz_phi g - GzReadRun.gz_phi (snd r)
  + (if (fst (fst r) =? -1) || GzReadRun.gz_atE (snd r) then 1 else 0).

Lemma decomp_out_runLd : forall (UIH : GzReadCarS.gz_inflate_hm_ui_stmt) garb f g, GzReadRun.gz_rhinvE g ->
  GzReadRun.gz_rdW g -> 0 < gz_size g ->
  GzRunFacts.gz_runLd (n_dout g) 2 garb
    (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToOut (2 * gz_size g)) (gz_blks g) (GzReadRun.rrelW g).
Proof.
  intros UIH garb f g (RH & MO) RW SZ.
  assert (D : dinv g) by exact (conj (conj RH MO) (conj SZ RW)).
  pose proof RH as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R15 & _).
  unfold GzReadFuel.rd_decomp, GzReadM.gz_decomp_m.
  assert (NB : forall r, n_dl g r <= 2).
  { intros r. unfold n_dl. pose proof (nowin_range g). pose proof (nowin_range (snd r)). pose proof (msgbit_range g r).
    lia. }
  eapply (gz_runLd_bindS (n_dl g) (n_dout g) 2 0 2 garb); [lia | lia | |].
  { apply (gz_runLd_jtick (n_dl g) (3 * Z.of_nat f) 2 garb); [exact NB|].
    apply decomp_loop_run; [exact UIH | exact D | apply Permutation_refl | cbn; lia | lia]. }
  intros [[ret bytes] g1] kept (D1 & P1 & S1 & L1 & H1 & NW1 & Z1). cbn [fst snd] in D1, P1, S1, L1, H1, NW1, Z1.
  cbv beta iota zeta.
  pose proof D1 as ((RH1 & MO1) & SZ1 & RW1).
  pose proof RH1 as (_ & _ & R3' & _).
  destruct R3' as [(Z0 & _) | (_ & bi & ii & bo & oo & EI & LI & EO & LO)]; [lia|].
  rewrite EO. cbv iota.
  set (g2 := gz_set_x (Z.of_nat (length bytes)) 0 (gz_pos g1) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1)).
  assert (RX : GzReadM.gz_rhinv g2) by (apply rhinv_out_x; [exact RH1 | exact SZ1 | exact EO | lia]).
  assert (PB : Permutation (gz_blks g2) kept).
  { unfold g2. rewrite (blks_cong g1); [exact P1 | reflexivity | reflexivity | reflexivity | cbn; rewrite EO; reflexivity
                                       | reflexivity | reflexivity]. }
  assert (PHI : GzReadRun.gz_phi g2 = GzReadRun.gz_phi g1) by reflexivity.
  assert (ATE : GzReadRun.gz_atE g2 = GzReadRun.gz_atE g1) by reflexivity.
  assert (PHg : GzReadRun.gz_phi g - GzReadRun.gz_phi g1 = GzReadRun.gz_nowin g - GzReadRun.gz_nowin g1)
    by (unfold GzReadRun.gz_phi; rewrite Z1; lia).
   
  assert (MB : forall res, (msgbit g (ret, bytes, g1) = 1 -> res = -1 \/ GzReadRun.gz_atE g1 = true) ->
             n_dl g (ret, bytes, g1) <= GzReadRun.gz_phi g - GzReadRun.gz_phi g1
                                         + (if (res =? -1) || GzReadRun.gz_atE g1 then 1 else 0)).
  { intros res HM. unfold n_dl. cbn [snd]. rewrite <- PHg. pose proof (msgbit_range g (ret, bytes, g1)) as MR.
    destruct (msgbit g (ret, bytes, g1) =? 1) eqn:M1.
    - apply Z.eqb_eq in M1. destruct (HM M1) as [-> | A]; [cbn; lia | rewrite A, orb_true_r; lia].
    - apply Z.eqb_neq in M1. destruct ((res =? -1) || GzReadRun.gz_atE g1); lia. }
  assert (MS : msgbit g (ret, bytes, g1) = 1 -> ret_ok ret = false \/ GzReadRun.gz_atE g1 = true).
  { unfold msgbit. cbn [fst snd]. destruct (ret_ok ret); [|intros _; left; reflexivity].
    destruct (GzReadRun.gz_atE g1); [intros _; right; reflexivity|].
    rewrite !andb_false_r. cbn. destruct (GzReadM.gz_serious g1 && negb (GzReadM.gz_serious g)); discriminate. }
  destruct (ret =? ZIface.Z_STREAM_END) eqn:RE.
  - apply gz_runLd_ret; [| lia |].
    + unfold n_dout. cbn [fst snd]. change (GzReadRun.gz_phi (gz_set_how LOOK (gz_set_junk 0 g2))) with (GzReadRun.gz_phi g2).
      change (GzReadRun.gz_atE (gz_set_how LOOK (gz_set_junk 0 g2))) with (GzReadRun.gz_atE g2).
      rewrite PHI, ATE. pose proof (MB 0) as X.
      assert (H0 : msgbit g (ret, bytes, g1) = 1 -> 0 = -1 \/ GzReadRun.gz_atE g1 = true).
      { intros M. destruct (MS M) as [K | A]; [|right; exact A]. exfalso. unfold ret_ok in K.
        apply Z.eqb_eq in RE. rewrite RE in K. cbn in K. discriminate K. }
      specialize (X H0). lia.
    + unfold GzReadRun.rrelW, GzReadRun.rrel, GzReadRun.rrelI. cbn [snd].
      split; [split; [split; [apply rhinv_set_how_look, rhinv_set_junk; exact RX | exact MO1]|] | exact RW1].
      split; [exact PB | exact S1].
  - apply gz_runLd_ret; [| lia |].
    + unfold n_dout. cbn [fst snd]. rewrite PHI, ATE.
      pose proof (MB (if ret =? ZIface.Z_OK then 0 else -1)) as X.
      assert (H0 : msgbit g (ret, bytes, g1) = 1 -> (if ret =? ZIface.Z_OK then 0 else -1) = -1
                                                    \/ GzReadRun.gz_atE g1 = true).
      { intros M. destruct (MS M) as [K | A]; [|right; exact A]. left. unfold ret_ok in K.
        apply orb_false_iff in K. destruct K as [K _]. rewrite K. reflexivity. }
      specialize (X H0). lia.
    + unfold GzReadRun.rrelW, GzReadRun.rrel, GzReadRun.rrelI. cbn [snd].
      split; [split; [split; [exact RX | exact MO1]|] | exact RW1]. split; [exact PB | exact S1].
Qed.




Lemma rhinv_xfer0 : forall g, GzReadM.gz_rhinv g ->
  GzReadM.gz_rhinv (GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g).
Proof.
  intros g H. rh_split2 H.
  assert (N5 : 0 < gz_have g -> 0 <= 0 /\ 0 + gz_have g <= 2 * gz_size g) by (intros Hh; destruct (R5 Hh); lia).
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj N5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
          (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 R19)))))))))))))))))).
Qed.

Lemma rhinv_out_have : forall g bo oo bytes, GzReadM.gz_rhinv g -> 0 < gz_size g -> gz_out g = Some (bo, oo) ->
  gz_next g = 0 -> Z.of_nat (length bytes) <= 2 * gz_size g ->
  GzReadM.gz_rhinv (gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g)).
Proof.
  intros g bo oo bytes H S0 EO N0 LB. rh_split2 H.
  assert (N3 : (gz_size g = 0 /\ gz_in g = None /\ Some (bo, GzReadM.write_at oo 0 bytes) = None)
               \/ (0 < gz_size g /\ exists bi ii bo' oo', gz_in g = Some (bi, ii) /\ Z.of_nat (length ii) = gz_size g
                   /\ Some (bo, GzReadM.write_at oo 0 bytes) = Some (bo', oo') /\ Z.of_nat (length oo') = 2 * gz_size g)).
  { right. split; [exact S0|]. destruct R3 as [(Z0 & _) | (_ & bi & ii & bo1 & oo1 & EI & LI & EO1 & LO)]; [lia|].
    rewrite EO in EO1. injection EO1 as <- <-. exists bi, ii, bo, (GzReadM.write_at oo 0 bytes).
    split; [exact EI|]. split; [exact LI|]. split; [reflexivity|]. rewrite GzReadFacts.write_at_length. exact LO. }
  assert (N4 : 0 <= Z.of_nat (length bytes)) by lia.
  assert (N5 : 0 < Z.of_nat (length bytes) -> 0 <= gz_next g /\ gz_next g + Z.of_nat (length bytes) <= 2 * gz_size g)
    by (rewrite N0; lia).
  exact (conj R1 (conj R2 (conj N3 (conj N4 (conj N5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
          (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 R19)))))))))))))))))).
Qed.

Definition n_fetch (g : gzst) (r : Z * gzst) : Z :=
  if fst r =? -1 then GzReadRun.gz_phi g + 1 else GzReadRun.gz_phi g - GzReadRun.gz_phi (snd r) + 1.
Lemma n_fetch_m1 : forall g g', n_fetch g (-1, g') = GzReadRun.gz_phi g + 1.
Proof. reflexivity. Qed.
Lemma n_fetch_0 : forall g g', n_fetch g (0, g') = GzReadRun.gz_phi g - GzReadRun.gz_phi g' + 1.
Proof. reflexivity. Qed.
Lemma n_fetch_ge : forall g r, 0 <= GzReadRun.gz_phi (snd r) <= 4 -> 0 <= GzReadRun.gz_phi g <= 4 ->
  fst r <> -1 -> GzReadRun.gz_phi (snd r) <= GzReadRun.gz_phi g -> 1 <= n_fetch g r.
Proof.
  intros g [r0 g'] R1 R0 N P. cbn [fst snd] in *. unfold n_fetch. cbn [fst snd].
  apply Z.eqb_neq in N. rewrite N. lia.
Qed.




Lemma n_look_val : forall g r g', n_look g (r, g') =
  if r =? -1 then GzReadRun.gz_phi g + 1 else GzReadRun.gz_phi g - GzReadRun.gz_phi g'.
Proof. reflexivity. Qed.
Lemma n_dout_val : forall g r (b : list Z) g', n_dout g (r, b, g') =
  GzReadRun.gz_phi g - GzReadRun.gz_phi g' + (if (r =? -1) || GzReadRun.gz_atE g' then 1 else 0).
Proof. reflexivity. Qed.
Lemma n_rc1_val : forall r (b : list Z) (g' : gzst), n_rc1 (r, b, g') = if r =? -1 then 1 else 0.
Proof. reflexivity. Qed.
Lemma n_fetch_val : forall g r g', n_fetch g (r, g') =
  if r =? -1 then GzReadRun.gz_phi g + 1 else GzReadRun.gz_phi g - GzReadRun.gz_phi g' + 1.
Proof. reflexivity. Qed.

Lemma rrelW_perm : forall {A} g (a : A * gzst) k k', Permutation k k' -> GzReadRun.rrelW g a k -> GzReadRun.rrelW g a k'.
Proof. intros A g a k k' Pk ((R1 & Pa & S) & W). exact (conj (conj R1 (conj (perm_trans Pa Pk) S)) W). Qed.

Lemma fetch_loop_run : forall (UI2 : GzReadCarS.gz_init2_ui_stmt) (UIR : GzReadCarS.gz_resetH_ui_stmt)
  (UIH : GzReadCarS.gz_inflate_hm_ui_stmt) garb f fuel g K, (forall x y, 0 <= garb x y < 256) ->
  GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> Permutation (gz_blks g) K ->
  GzRunFacts.gz_runLd (n_fetch g) (4 * Z.of_nat fuel) garb
    (fun hk => GzReadM.gz_fetch_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk fuel g)
    K (GzReadRun.rrelW g).
Proof.
  intros UI2 UIR UIH garb f fuel; induction fuel as [|fu IH]; intros g K GB (RH & MO) RW P.
  { cbn [GzReadM.gz_fetch_loop]. apply gz_runLd_ret; [rewrite n_fetch_m1; pose proof (phi_range g); lia | lia |].
    exact (conj (conj (conj RH MO) (conj P eq_refl)) RW). }
  cbn [GzReadM.gz_fetch_loop]. cbv zeta.
  pose proof (phi_range g) as PG.
   
  assert (GO : forall g1 K1 (c : Z), GzReadRun.gz_rhinvE g1 -> GzReadRun.gz_rdW g1 -> Permutation (gz_blks g1) K1 ->
             gz_self g1 = gz_self g -> c = GzReadRun.gz_phi g - GzReadRun.gz_phi g1 ->
             GzRunFacts.gz_runLd (fun b => n_fetch g b - c) (4 * Z.of_nat fu) garb
               (fun hk => GzReadM.gz_fetch_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                            hk fu g1) K1 (GzReadRun.rrelW g)).
  { intros g1 K1 c RE1 RW1 P1 S1 C1.
    apply (gz_runLd_weakenRR (n_fetch g1) _ _ garb _ K1 (GzReadRun.rrelW g1)); [|exact (IH g1 K1 GB RE1 RW1 P1)].
    intros [r0 g'] kept ((RHx & Px & Sx) & Wx). split.
    - rewrite !n_fetch_val. subst c. destruct (r0 =? -1); lia.
    - exact (conj (conj RHx (conj Px (eq_trans Sx S1))) Wx). }
  destruct (gz_how g =? LOOK) eqn:HL.
  - eapply (gz_runLd_bindS (n_look g) (n_fetch g) 4 (4 * Z.of_nat fu) (4 * Z.of_nat (S fu)) garb); [lia | lia | |].
    { apply (GzRunFacts.gz_runLd_perm (n_look g) 4 garb _ (gz_blks g) K (rlookW g)); [exact P | |].
      - intros a k k' Pk ((Pa & S & IL') & R2). exact (conj (conj (perm_trans Pa Pk) (conj S IL')) R2).
      - apply gz_look_runLdW; [exact UI2 | exact UIR | exact GB | apply ilt_of_rhinvE; exact (conj RH MO) | exact RH
                               | exact RW]. }
    intros [rc g1] K1 ((P1 & S1 & IL1) & RH1 & RW1). cbn [fst snd] in P1, S1, IL1, RH1, RW1. cbv beta iota.
    pose proof (phi_range g1) as PG1.
    assert (REL : forall r0 : Z, GzReadRun.rrelW g (r0, g1) K1)
      by (intros r0; exact (conj (conj (conj RH1 (proj1 IL1)) (conj P1 S1)) RW1)).
    destruct (rc =? -1) eqn:RC.
    { apply gz_runLd_ret; [rewrite n_fetch_m1, n_look_val, RC; cbv beta iota; lia | lia | apply REL]. }
    destruct (gz_how g1 =? LOOK).
    { apply gz_runLd_ret; [rewrite n_fetch_0, n_look_val, RC; cbv beta iota; lia | lia | apply REL]. }
    destruct ((gz_have g1 =? 0) && ((gz_eof g1 =? 0) || (0 <? gz_avail_in g1))).
    + rewrite n_look_val, RC. cbv beta iota.
      apply GO; [exact (conj RH1 (proj1 IL1)) | exact RW1 | exact P1 | exact S1 | reflexivity].
    + apply gz_runLd_ret; [rewrite n_fetch_0, n_look_val, RC; cbv beta iota; lia | lia | apply REL].
  - destruct (gz_how g =? COPY) eqn:HC.
    + destruct (gz_out g) as [[bo oo]|] eqn:EO.
      2:{ apply gz_runLd_ret; [rewrite n_fetch_m1; lia | lia |]. exact (conj (conj (conj RH MO) (conj P eq_refl)) RW). }
      pose proof RH as (_ & _ & R3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R15 & _ & _ & _ & R19).
      assert (SZ : 0 < gz_size g) by (destruct R3 as [(_ & _ & X) | (S0 & _)]; [rewrite EO in X; discriminate X | exact S0]).
      set (g0 := GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g).
      assert (RH0 : GzReadM.gz_rhinv g0) by exact (rhinv_xfer0 g RH).
      eapply (gz_runLd_bindS n_rc1 (n_fetch g) 1 0 (4 * Z.of_nat (S fu)) garb); [lia | lia | |].
      { apply gz_runLd_eqP with (P := fun r => GzReadM.gz_rhinv (snd r)).
        - apply gz_load_runLd2; [lia | exact MO | exact (GzReadM.gz_rhinv_path g0 RH0) | exact P].
        - intros gh [[rc bytes] g1] gh' _ E. cbn [snd].
          destruct (GzReadFacts.gz_load_m_keeps strerr _ _ g0 (2 * gz_size g) gh rc bytes g1 gh' E) as (_ & _ & _ & _ & _ & _ & K7).
          exact (K7 RH0). }
      intros [[rc bytes] g1] K1 ((P1 & M1 & C1 & L1) & RH1). cbn [fst snd] in P1, M1, C1, L1, RH1. cbv beta iota.
      destruct C1 as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15).
      cbn [gz_self gz_path_blk gz_path gz_size gz_want gz_in gz_out gz_strm gz_avail_in gz_next_in gz_have gz_next gz_how
           gz_direct gz_junk g0 GzReadM.gz_set_xfer] in C1, C2, C3, C4, C5, C6, C7, C8, C9, C10, C11, C12, C13, C14, C15.
      set (g2 := gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1)).
      assert (RH2 : GzReadM.gz_rhinv g2)
        by (apply rhinv_out_have; [exact RH1 | rewrite C4; exact SZ | rewrite C7; exact EO | exact C12 | rewrite C4; exact L1]).
      assert (RW2 : GzReadRun.gz_rdW g2).
      { unfold GzReadRun.gz_rdW, GzReadRun.gz_rdWB, GzReadRun.gz_wq, GzReadRun.gz_ui in *. cbn. rewrite C8, C6. exact RW. }
      assert (P2 : Permutation (gz_blks g2) K1).
      { unfold g2. rewrite (blks_cong g1); [exact P1 | reflexivity | reflexivity | reflexivity | cbn; rewrite C7; unfold g0; cbn; rewrite EO; reflexivity
                                           | reflexivity | reflexivity]. }
      assert (PH2 : GzReadRun.gz_phi g2 = GzReadRun.gz_phi g)
        by (unfold GzReadRun.gz_phi, GzReadRun.gz_nowin; cbn; rewrite C4, C8; reflexivity).
      assert (REL : forall r0 : Z, GzReadRun.rrelW g (r0, g2) K1)
        by (intros r0; exact (conj (conj (conj RH2 M1) (conj P2 C1)) RW2)).
      destruct (rc =? -1) eqn:RC.
      * apply gz_runLd_ret; [rewrite n_fetch_m1, n_rc1_val, RC; cbv beta iota; lia | lia | apply REL].
      * apply gz_runLd_ret; [rewrite n_fetch_0, n_rc1_val, RC, PH2; cbv beta iota; lia | lia | apply REL].
    + destruct (gz_how g =? GZIP) eqn:HG.
      * apply Z.eqb_eq in HG. pose proof (size_pos_gzip g RH HG) as SZ.
        eapply (gz_runLd_bindS (n_dout g) (n_fetch g) 2 (4 * Z.of_nat fu) (4 * Z.of_nat (S fu)) garb); [lia | lia | |].
        { apply (GzRunFacts.gz_runLd_perm (n_dout g) 2 garb _ (gz_blks g) K (GzReadRun.rrelW g));
            [exact P | intros a k k' Pk X; exact (rrelW_perm g a k k' Pk X) |].
          apply decomp_out_runLd; [exact UIH | exact (conj RH MO) | exact RW | exact SZ]. }
        intros [[rc bytes] g1] K1 ((RE1 & P1 & S1) & RW1). cbn [fst snd] in RE1, P1, S1, RW1. cbv beta iota.
        pose proof (phi_range g1) as PG1.
        assert (REL : forall r0 : Z, GzReadRun.rrelW g (r0, g1) K1) by (intros r0; exact (conj (conj RE1 (conj P1 S1)) RW1)).
        destruct (rc =? -1) eqn:RC.
        -- apply gz_runLd_ret; [rewrite n_fetch_m1, n_dout_val, RC; cbn [orb]; lia | lia | apply REL].
        -- destruct ((gz_have g1 =? 0) && ((gz_eof g1 =? 0) || (0 <? gz_avail_in g1))) eqn:AG.
           ++ assert (AE : GzReadRun.gz_atE g1 = false).
              { unfold GzReadRun.gz_atE. apply andb_true_iff in AG. destruct AG as [_ AG].
                apply orb_true_iff in AG. destruct AG as [AG | AG].
                - rewrite AG. reflexivity.
                - apply Z.ltb_lt in AG. destruct (negb (gz_eof g1 =? 0)); [|reflexivity]. cbn.
                  apply Z.eqb_neq. lia. }
              rewrite n_dout_val, RC, AE. cbn [orb]. rewrite Z.add_0_r.
              apply GO; [exact RE1 | exact RW1 | exact P1 | exact S1 | reflexivity].
           ++ apply gz_runLd_ret; [rewrite n_fetch_0, n_dout_val, RC; cbv beta iota;
                                   destruct (GzReadRun.gz_atE g1); cbn [orb]; lia | lia | apply REL].
      * eapply (gz_runLd_bindS (fun _ => 1) (n_fetch g) 1 0 (4 * Z.of_nat (S fu)) garb); [lia | lia | |].
        { apply GzRunFacts.gz_runLd_of_runL. apply GzErrorRun.gz_error_runL; [exact MO | exact P |].
          intros s Es b. injection Es as <-. apply req_ok_msg; [exact (GzReadM.gz_rhinv_path g RH)|].
          apply Nat.leb_le; vm_compute; reflexivity. }
        intros g1 K1 (P1 & alloc & ->). cbv beta.
        destruct (error_m_keep g GzReadM.Z_STREAM_ERROR (Some GzReadM.msg_state_corrupt) alloc)
          as (Es & Eh & Et & Ez & Ei & _ & _).
        apply gz_runLd_ret; [rewrite n_fetch_m1; lia | lia |].
        split; [split; [split; [apply GzReadFacts.rhinv_error_m; [exact RH | cbn; tauto] | apply msgok_error_m]|]|].
        { split; [exact P1 | exact Es]. }
        unfold GzReadRun.gz_rdW, GzReadRun.gz_rdWB, GzReadRun.gz_wq, GzReadRun.gz_ui in *. cbn [snd]. rewrite Et, Ei.
        exact RW.
Qed.

 
Lemma gz_fetch_runW_ui : GzReadCarS.gz_init2_ui_stmt -> GzReadCarS.gz_resetH_ui_stmt -> GzReadCarS.gz_inflate_hm_ui_stmt ->
  GzReadRun.gz_fetch_runW_stmt.
Proof.
  intros UI2 UIR UIH g f ((RH & H0) & MO) RW. unfold GzReadM.gz_fetch_m.
  destruct (GzReadM.gz_serious g && (gz_again g =? 0)).
  - apply GzRunFacts.gz_runL_ret; [lia | lia |]. exact (conj (conj (conj RH MO) (conj (Permutation_refl _) eq_refl)) RW).
  - assert (NB : forall r, n_fetch g r <= 5).
    { intros [r0 g']. rewrite n_fetch_val. pose proof (phi_range g). pose proof (phi_range g'). destruct (r0 =? -1); lia. }
    apply (GzRunFacts.gz_runL_of_runLd (n_fetch g) 5 5 ZHooksD.G0); [exact NB|].
    apply (gz_runLd_jtick (n_fetch g) (4 * Z.of_nat f) 5 ZHooksD.G0); [exact NB|].
    apply fetch_loop_run; [exact UI2 | exact UIR | exact UIH | intros x y; unfold ZHooksD.G0; lia | exact (conj RH MO)
                           | exact RW | apply Permutation_refl].
Qed.




From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadDeadS GzReadDeadPf.

Lemma gz_runLd_ext : forall {A} (n : A -> Z) j garb (m m' : GH -> SMG A) own R,
  (forall gh, m (ZHooksS.hooksS garb) gh = m' (ZHooksS.hooksS garb) gh) ->
  GzRunFacts.gz_runLd n j garb m' own R -> GzRunFacts.gz_runLd n j garb m own R.
Proof. intros A n j garb m m' own R E H gh SW. rewrite E. exact (H gh SW). Qed.

Lemma error_m_again : forall g e msg alloc, gz_again (gz_error_m g e msg alloc) = gz_again g.
Proof.
  intros g e [s|] alloc; cbn [gz_error_m]; [|reflexivity].
  destruct (e =? Z_MEM_ERROR); [reflexivity|]. destruct alloc; reflexivity.
Qed.

 
Lemma avail_m1_avail : forall garb g gh g1 gh',
  GzReadM.gz_avail_m strerr gzerr (ZHooksS.hooksS garb) g gh = Prog.MRet ((-1, g1), gh') ->
  gz_avail_in g1 = gz_avail_in g.
Proof.
  intros garb g gh g1 gh' E.
  destruct ((gz_err g =? Z_OK) || (gz_err g =? ZIface.Z_BUF_ERROR)) eqn:SER.
  2:{ rewrite (GzReadFacts.gz_avail_m_err strerr _ _ g gh) in E.
      - injection E as E2 _. subst g1. reflexivity.
      - intros X. rewrite X in SER. cbn in SER. discriminate SER.
      - intros X. rewrite X in SER. cbn in SER. try rewrite orb_true_r in SER. discriminate SER. }
  assert (OK : gz_err g = ZIface.Z_OK \/ gz_err g = ZIface.Z_BUF_ERROR).
  { apply orb_true_iff in SER. destruct SER as [X|X]; apply Z.eqb_eq in X; [left | right]; exact X. }
  destruct (gz_eof g =? 0) eqn:EOF.
  2:{ apply Z.eqb_neq in EOF. rewrite (GzReadFacts.gz_avail_m_eof strerr _ _ g gh OK EOF) in E. discriminate E. }
  apply Z.eqb_eq in EOF.
  destruct (gz_in g) as [[bi ii]|] eqn:EI.
  2:{ unfold GzReadM.gz_avail_m in E. rewrite SER, EOF, EI in E. cbn in E. discriminate E. }
  destruct (GzReadFacts.gz_avail_m_load strerr _ (ZHooksS.hooksS garb) g bi ii gh OK EOF EI) as (k & Ek & Hk).
  rewrite Ek in E.
  destruct (GzReadM.gz_load_m strerr gzerr (ZHooksS.hooksS garb) (gz_set_in (Some (bi, GzReadFacts.gz_avail_ii g ii)) g)
              (gz_size g - gz_avail_in g) gh) as [[[[rc0 bytes] g1'] gh1]| | |] eqn:EL;
    cbn [Prog.mbind] in E; try discriminate E.
  rewrite Hk in E. injection E as E1 _.
  destruct (GzReadFacts.gz_load_m_keeps strerr _ _ _ _ _ _ _ _ _ EL) as (_ & _ & _ & _ & AV & _).
  unfold GzReadFacts.gz_avail_tail in E1.
  destruct (rc0 =? -1) eqn:R1.
  - injection E1 as E2. subst g1. transitivity (gz_avail_in g1'); [reflexivity|]. rewrite AV. reflexivity.
  - discriminate E1.
Qed.

Definition rrefillP (g : gzst) (ra : Z * gzst) (kept : list N) : Prop :=
  rrefill g ra kept /\ (gz_avail_in g <> 0 -> ra = (0, g))
  /\ (fst ra <> -1 -> gz_avail_in g = 0 -> GzReadM.gz_serious g = false)
  /\ (fst ra = -1 -> gz_avail_in (snd ra) = 0).

Lemma refill_runP : forall garb g K, dinv g -> Permutation (gz_blks g) K ->
  GzRunFacts.gz_runLd n_rc 1 garb
    (fun hk => if gz_avail_in g =? 0 then GzReadM.gz_avail_m strerr gzerr hk g else ZIface.sret (0, g)) K
    (rrefillP g).
Proof.
  intros garb g K D P.
  apply (GzRunFacts.gz_runLd_weaken n_rc n_rc 1 1 garb _ K
           (fun a kept => rrefill g a kept /\ ((gz_avail_in g <> 0 -> a = (0, g))
              /\ (fst a <> -1 -> gz_avail_in g = 0 -> GzReadM.gz_serious g = false)
              /\ (fst a = -1 -> gz_avail_in (snd a) = 0))) (rrefillP g)); [intros a; lia | lia | |].
  { intros a kept (R & X). exact (conj R X). }
  apply gz_runLd_eqP; [exact (refill_run garb g K D P)|].
  intros gh [rc g1] gh' W E. cbn [fst snd].
  destruct (gz_avail_in g =? 0) eqn:A0; cbv beta iota in E.
  - apply Z.eqb_eq in A0. split; [intros X; exfalso; exact (X A0)|].
    split.
    + intros RC _. destruct (avail_err garb g gh rc g1 gh' E) as (_ & E2). exact (proj2 (E2 RC)).
    + intros RC. subst rc. rewrite (avail_m1_avail garb g gh g1 gh' E). exact A0.
  - unfold ZIface.sret in E. injection E as E1 E2 _. subst rc g1. apply Z.eqb_neq in A0.
    split; [intros _; reflexivity|]. split; [intros _ X; exfalso; exact (A0 X)|]. intros X; discriminate X.
Qed.

 
Definition inflerr (x : Z) : bool :=
  (x =? ZIface.Z_STREAM_ERROR) || (x =? ZIface.Z_NEED_DICT) || (x =? ZIface.Z_MEM_ERROR) || (x =? ZIface.Z_DATA_ERROR).


Definition msgR (g : gzst) (r : Z * list Z * gzst) : Z :=
  if ret_ok (fst (fst r)) then
    (if (GzReadRun.gz_atE (snd r) && negb (GzReadM.gz_serious (snd r)))
        || (GzReadM.gz_serious (snd r) && negb (GzReadM.gz_serious g) && GzReadRun.gz_atE (snd r)) then 1 else 0)
  else if (GzReadM.gz_serious (snd r) && (negb (GzReadM.gz_serious g) || inflerr (fst (fst r))))
          || GzReadRun.gz_atE (snd r) then 1 else 0.
Definition n_dlR (g : gzst) (r : Z * list Z * gzst) : Z :=
  GzReadRun.gz_nowin g - GzReadRun.gz_nowin (snd r) + msgR g r.
 
Definition rdlX (g : gzst) (r : Z * list Z * gzst) : Prop :=
  (ret_ok (fst (fst r)) = true ->
     GzReadM.gz_serious (snd r) = GzReadM.gz_serious g
     \/ (GzReadM.gz_serious (snd r) = true /\ GzReadM.gz_serious g = false /\ GzReadRun.gz_atE (snd r) = true
         /\ gz_err (snd r) = Z_MEM_ERROR))
  /\ (ret_ok (fst (fst r)) = true -> GzReadM.gz_serious g = true -> GzReadRun.gz_mp (snd r) <= GzReadRun.gz_mp g)
  /\ (ret_ok (fst (fst r)) = false -> GzReadM.gz_serious (snd r) = true ->
        GzReadM.gz_serious g = false \/ inflerr (fst (fst r)) = true ->
        gz_again (snd r) = 0 \/ GzReadRun.gz_dead (snd r) = true \/ gz_avail_in (snd r) = 0)
  /\ (GzReadM.gz_serious g = true -> GzReadM.gz_serious (snd r) = true).
Definition rdlP (g : gzst) (had : Z) (r : Z * list Z * gzst) (kept : list N) : Prop :=
  rdl g had r kept /\ rdlX g r.

Lemma msgR_range : forall g r, 0 <= msgR g r <= 1.
Proof. intros g r. unfold msgR. destruct (ret_ok _); [destruct (_ || _) | destruct (_ || _)]; lia. Qed.

Lemma mp_le_avail0 : forall g g', GzReadM.gz_serious g = true -> GzReadM.gz_serious g' = true ->
  gz_again g' = gz_again g -> gz_avail_in g' = 0 -> GzReadRun.gz_mp g' <= GzReadRun.gz_mp g.
Proof.
  intros g g' S S' A Z0. unfold GzReadRun.gz_mp. rewrite S, S', A, Z0. change (0 =? 0) with true.
  rewrite orb_true_r. destruct (gz_again g =? 0); cbv iota; [lia|].
  destruct (GzReadRun.gz_dead g || (gz_avail_in g =? 0)); cbv iota; lia.
Qed.

Lemma mp_le_live : forall g g', GzReadM.gz_serious g = true -> GzReadM.gz_serious g' = true ->
  gz_again g' = gz_again g -> GzReadRun.gz_dead g = false -> gz_avail_in g <> 0 ->
  GzReadRun.gz_mp g' <= GzReadRun.gz_mp g.
Proof.
  intros g g' S S' A D N0. unfold GzReadRun.gz_mp. rewrite S, S', A, D.
  apply Z.eqb_neq in N0. rewrite N0. cbn [orb].
  destruct (gz_again g =? 0); cbv iota; [lia|].
  destruct (GzReadRun.gz_dead g' || (gz_avail_in g' =? 0)); cbv iota; lia.
Qed.

Lemma in_errs_b : forall x,
  In x [ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR; ZIface.Z_STREAM_ERROR; ZIface.Z_NEED_DICT] ->
  ((x =? ZIface.Z_STREAM_ERROR) || (x =? ZIface.Z_NEED_DICT)) = false -> (x =? ZIface.Z_MEM_ERROR) = false ->
  (x =? ZIface.Z_DATA_ERROR) = false -> False.
Proof. intros x H B1 B2 B3. destruct H as [<-|[<-|[<-|[<-|[]]]]]; cbn in *; discriminate. Qed.

Lemma serious_of_err : forall g, gz_err g = ZIface.Z_STREAM_ERROR \/ gz_err g = Z_MEM_ERROR
  \/ gz_err g = ZIface.Z_DATA_ERROR -> GzReadM.gz_serious g = true.
Proof. intros g [E|[E|E]]; unfold GzReadM.gz_serious; rewrite E; reflexivity. Qed.

Lemma decomp_loop_runP : forall (UIH : GzReadCarS.gz_inflate_hm_ui_stmt) (D2 : GzReadCarS.gz_inflate_hm_errdead_stmt)
    garb fuel had ret acc g K,
  dinv g -> Permutation (gz_blks g) K -> Z.of_nat (length acc) <= had -> had < 2 ^ 32 -> inflerr ret = false ->
  GzRunFacts.gz_runLd (n_dlR g) (3 * Z.of_nat fuel) garb
    (fun hk => GzReadM.gz_decomp_loop strerr gzerr hk fuel had ret acc g) K (rdlP g had).
Proof.
  intros UIH D2 garb fuel. induction fuel as [|f IH]; intros had ret acc g K D P HA HH HR.
  { cbn [GzReadM.gz_decomp_loop].
    apply gz_runLd_ret; [unfold n_dlR; cbn [snd]; pose proof (msgR_range g (ret, acc, g)); lia | lia |].
    split.
    { unfold rdl; cbn [fst snd]. split; [exact D|]. split; [exact P|]. split; [reflexivity|]. split; [exact HA|].
      split; [reflexivity|]. split; [lia | reflexivity]. }
    unfold rdlX; cbn [fst snd]. split; [intros _; left; reflexivity|]. split; [intros _ _; lia|].
    split; [intros _ S [NS|IE]; [rewrite S in NS; discriminate NS | rewrite HR in IE; discriminate IE]|].
    intros S; exact S. }
  cbn [GzReadM.gz_decomp_loop]. cbv zeta.
  pose proof D as ((RH & MO) & S0 & _).
   
  destruct (GzReadM.gz_serious g && (gz_avail_in g =? 0)) eqn:SA.
  { apply andb_true_iff in SA. destruct SA as (SG & A0). apply Z.eqb_eq in A0.
    assert (ES : gz_err g <> ZIface.Z_OK /\ gz_err g <> ZIface.Z_BUF_ERROR).
    { unfold GzReadM.gz_serious in SG. split; intros X; rewrite X in SG; cbn in SG; discriminate SG. }
    apply (gz_runLd_ext (n_dlR g) _ garb _ (fun hk => ZIface.sret (gz_err g, acc, g))).
    { intros gh. cbv beta. rewrite A0. change (0 =? 0) with true. cbv iota. unfold ZIface.sbind. cbv beta.
      rewrite (GzReadFacts.gz_avail_m_err strerr _ _ g gh (proj1 ES) (proj2 ES)). reflexivity. }
    pose proof (serious_not_ok g RH SG) as NOK.
    apply gz_runLd_ret; [unfold n_dlR; cbn [snd]; pose proof (msgR_range g (gz_err g, acc, g)); lia | lia |].
    split.
    { unfold rdl; cbn [fst snd]. split; [exact D|]. split; [exact P|]. split; [reflexivity|]. split; [exact HA|].
      split; [reflexivity|]. split; [lia | reflexivity]. }
    unfold rdlX; cbn [fst snd]. rewrite NOK.
    split; [intros X; discriminate X|]. split; [intros X; discriminate X|].
    split; [intros _ _ _; right; right; exact A0|]. intros _; exact SG. }
  eapply (gz_runLd_bindS n_rc (n_dlR g) 1 (3 * Z.of_nat f + 2) (3 * Z.of_nat (S f)) garb); [lia | lia |
    apply refill_runP; [exact D | exact P] |].
  intros [rc g1] K1 (RF & RP1 & RP2 & RP3). cbv beta iota.
  destruct RF as (D1 & P1 & S1 & H1 & T1 & Z1 & F1 & F2 & F3).
  cbn [fst snd] in D1, P1, S1, H1, T1, Z1, F1, F2, F3, RP1, RP2, RP3.
  pose proof D1 as ((RH1 & MO1) & SZ1 & ((WB1 & IB1) & WQ1 & UI1)).
  assert (NW1 : GzReadRun.gz_nowin g1 = GzReadRun.gz_nowin g) by (unfold GzReadRun.gz_nowin; rewrite T1; reflexivity).
  pose proof (nowin_range g) as NWR.
  destruct (rc =? -1) eqn:RC.
  { apply Z.eqb_eq in RC. specialize (F1 RC).
    assert (NSg : GzReadM.gz_serious g = false).
    { destruct (GzReadM.gz_serious g) eqn:SG; [|reflexivity]. exfalso.
      apply andb_false_iff in SA. destruct SA as [X|X]; [rewrite ?SG in X; discriminate X|].
      apply Z.eqb_neq in X. pose proof (f_equal fst (RP1 X)) as E0. cbn [fst] in E0. rewrite E0 in RC. discriminate RC. }
    apply gz_runLd_ret; [| lia |].
    - assert (MR : msgR g (gz_err g1, acc, g1) = 1).
      { unfold msgR. cbn [fst snd]. rewrite (serious_not_ok g1 RH1 F1), F1, NSg. reflexivity. }
      unfold n_dlR, n_rc. cbn [fst snd]. rewrite MR, RC, NW1. cbn. lia.
    - split.
      { unfold rdl; cbn [fst snd]. split; [exact D1|]. split; [exact P1|]. split; [exact S1|]. split; [exact HA|].
        split; [exact H1|]. split; [lia | exact Z1]. }
      unfold rdlX; cbn [fst snd]. rewrite (serious_not_ok g1 RH1 F1).
      split; [intros X; discriminate X|]. split; [intros X; discriminate X|].
      split; [intros _ _ _; right; right; exact (RP3 RC)|]. intros _; exact F1. }
  assert (NR : n_rc (rc, g1) = 0) by (unfold n_rc; cbn [fst]; rewrite RC; reflexivity).
  rewrite NR. apply Z.eqb_neq in RC.
   
  assert (G1 : GzReadM.gz_serious g = true -> g1 = g).
  { intros SG. apply andb_false_iff in SA. destruct SA as [X|X]; [rewrite SG in X; discriminate X|].
    apply Z.eqb_neq in X. pose proof (f_equal snd (RP1 X)) as E0. cbn [snd] in E0. exact E0. }
  destruct (gz_avail_in g1 =? 0) eqn:AI1.
  {  
    apply Z.eqb_eq in AI1. destruct (F3 RC AI1) as (NSg & EOF).
    destruct (gz_again g1 =? 0) eqn:AG1.
    - apply Z.eqb_eq in AG1. specialize (EOF AG1).
      eapply (gz_runLd_bindS (fun _ => 1) (fun b => n_dlR g b - 0) 1 0 (3 * Z.of_nat f + 2) garb); [lia | lia | |].
      + apply GzRunFacts.gz_runLd_of_runL. apply GzErrorRun.gz_error_runL; [exact MO1 | exact P1 |].
        intros s Es b. injection Es as <-. apply req_ok_msg; [exact (GzReadM.gz_rhinv_path g1 RH1)|].
        apply Nat.leb_le; vm_compute; reflexivity.
      + intros g2 K2 (P2 & alloc & ->). cbv beta.
        destruct (error_m_keep g1 ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc)
          as (Es & Eh & Et & Ez & Ei & Ee & Ea).
        assert (NW2 : GzReadRun.gz_nowin (gz_error_m g1 ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc)
                      = GzReadRun.gz_nowin g) by (unfold GzReadRun.gz_nowin; rewrite Et, T1; reflexivity).
        assert (AT2 : GzReadRun.gz_atE (gz_error_m g1 ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc)
                      = true).
        { unfold GzReadRun.gz_atE. rewrite Ee, Ea, AI1. apply Z.eqb_neq in EOF. rewrite EOF. reflexivity. }
        apply gz_runLd_ret; [| lia |].
        * assert (MB : msgR g (ret, acc, gz_error_m g1 ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc) = 1).
          { unfold msgR. cbn [fst snd]. rewrite AT2, NSg. destruct (ret_ok ret); [|rewrite orb_true_r; reflexivity].
            destruct (err_error_m g1 ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc) as [E|E];
              unfold GzReadM.gz_serious; rewrite E; reflexivity. }
          unfold n_dlR. cbn [snd]. rewrite MB, NW2. lia.
        * split.
          { unfold rdl; cbn [fst snd]. split; [apply dinv_error_m; [exact D1 | cbn; tauto]|].
            split; [exact P2|]. split; [rewrite Es; exact S1|]. split; [exact HA|]. split; [rewrite Eh; exact H1|].
            split; [lia | rewrite Ez; exact Z1]. }
          unfold rdlX; cbn [fst snd].
          split.
          { intros _. destruct (err_error_m g1 ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc) as [E|E].
            - left. rewrite NSg. unfold GzReadM.gz_serious. rewrite E. reflexivity.
            - right. split; [unfold GzReadM.gz_serious; rewrite E; reflexivity|]. split; [exact NSg|].
              split; [exact AT2 | exact E]. }
          split; [intros _ X; rewrite NSg in X; discriminate X|].
          split; [intros _ _ _; right; right; rewrite Ea; exact AI1|]. intros X; rewrite NSg in X; discriminate X.
    - eapply (gz_runLd_bindS (fun _ => 0) (fun b => n_dlR g b - 0) 0 0 (3 * Z.of_nat f + 2) garb); [lia | lia | |].
      + apply gz_runLd_ret with (R := fun g2 kept => g2 = g1 /\ kept = K1); [lia | lia | split; reflexivity].
      + intros g2 K2 (-> & ->). apply gz_runLd_ret; [| lia |].
        * unfold n_dlR. cbn [snd]. rewrite NW1. pose proof (msgR_range g (ret, acc, g1)). lia.
        * split.
          { unfold rdl; cbn [fst snd]. split; [exact D1|]. split; [exact P1|]. split; [exact S1|]. split; [exact HA|].
            split; [exact H1|]. split; [lia | exact Z1]. }
          unfold rdlX; cbn [fst snd].
          assert (SE : GzReadM.gz_serious g1 = GzReadM.gz_serious g)
            by (unfold GzReadM.gz_serious; rewrite (F2 RC); reflexivity).
          split; [intros _; left; exact SE|]. split; [intros _ X; rewrite NSg in X; discriminate X|].
          split; [intros _ _ _; right; right; exact AI1|]. intros X; rewrite NSg in X; discriminate X. }
  apply Z.eqb_neq in AI1.
  pose proof RH1 as (_ & _ & R3 & _ & _ & R6 & R7 & _ & _ & _ & _ & _ & R13 & _ & R15 & _ & R17 & R18 & R19).
  destruct (R7 ltac:(lia)) as (q0 & EQ & Q0 & QA).
  destruct R3 as [(Z0 & _) | (_ & bi & ii & bo & oo & EI & LI & EO & LO)]; [lia|].
  destruct (gz_strm g1) as [|z ds|z st] eqn:ES.
  1,2: exfalso; destruct (R13 SZ1) as (z' & st' & X); try rewrite ES in X; discriminate X.
  pose proof (R17 z st ltac:(first [exact ES | reflexivity])) as C4.
  destruct (WB1 z st ltac:(first [exact ES | reflexivity])) as (WBst & ZRz).
  pose proof (WQ1 z st ltac:(first [exact ES | reflexivity])) as WQst.
  pose proof (UI1 z st ltac:(first [exact ES | reflexivity])) as UIst.
  assert (LEN : ZIface.zlength (GzReadM.gz_in_bytes g1) = gz_avail_in g1)
    by (apply (in_bytes_len g1 bi ii q0 EI EQ Q0); lia).
  assert (LEN' : Z.of_nat (length (GzReadM.gz_in_bytes g1)) <= 65536) by (unfold ZIface.zlength in LEN; lia).
  assert (ZC : InflateInvCall.zcall_ok (ZIface.mkZCall (GzReadM.gz_in_bytes g1) (had - Z.of_nat (length acc)) z)).
  { unfold InflateInvCall.zcall_ok. cbn [ZIface.zc_input ZIface.zc_avail_out ZIface.zc_strm].
    unfold GzReadCarS.zrng in ZRz. destruct ZRz as (Z1' & Z2' & Z3' & Z4').
    split; [apply in_bytes_ok; exact IB1|]. split; [rewrite LEN; lia|]. split; [lia|].
    exact (conj Z1' (conj Z2' (conj Z3' Z4'))). }
  assert (ROOM : 0 <= ZIface.zc_avail_out (ZIface.mkZCall (GzReadM.gz_in_bytes g1) (had - Z.of_nat (length acc)) z))
    by (cbn [ZIface.zc_avail_out]; lia).
  assert (NWg : GzReadRun.gz_nowin g = winb st)
    by (rewrite <- NW1; unfold GzReadRun.gz_nowin, winb; rewrite ES; reflexivity).
   
  assert (DG : GzReadM.gz_serious g = true -> GzReadRun.gz_dead g = GzReadCarS.deadst st).
  { intros SG. rewrite <- (G1 SG). unfold GzReadRun.gz_dead. rewrite ES. reflexivity. }
  assert (AGg : GzReadM.gz_serious g = true -> gz_again g1 = gz_again g) by (intros SG; rewrite (G1 SG); reflexivity).
  assert (AVg : GzReadM.gz_serious g = true -> gz_avail_in g <> 0) by (intros SG; rewrite <- (G1 SG); exact AI1).
  rewrite EQ. cbv beta iota.
  eapply (gz_runLd_bindS (n_hm st) (fun b => n_dlR g b - 0) 1 (3 * Z.of_nat f + 1) (3 * Z.of_nat f + 2) garb);
    [lia | lia | |].
  { apply gz_runLd_eqP with
      (P := fun x => GzReadCarS.car4 (fst (fst x)) /\ GzReadCarS.wb (fst (fst x))
             /\ GzReadCarS.zrng (ZIface.zr_strm (snd (fst x))) /\ GzReadCarS.wq (fst (fst x))
             /\ InflateInvCall.UI (fst (fst x)) /\ 0 <= ZIface.zr_consumed (snd (fst x))
             /\ InflateResFacts.res_facts (ZIface.zlength (GzReadM.gz_in_bytes g1)) (had - Z.of_nat (length acc))
                  (snd (fst x))
             /\ (In (ZIface.zr_rc (snd (fst x)))
                   [ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR; ZIface.Z_STREAM_ERROR; ZIface.Z_NEED_DICT] ->
                 GzReadCarS.deadst (fst (fst x)) = true)
             /\ (GzReadCarS.deadst st = true ->
                 In (ZIface.zr_rc (snd (fst x)))
                   [ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR; ZIface.Z_STREAM_ERROR; ZIface.Z_NEED_DICT])).
    - apply gz_runLd_hm. exact (wbits_range st C4 WQst).
    - intros gh [[st' zr] hd'] gh' W E. cbn [fst snd]. cbv beta in E.
      pose proof (GzReadCarPf.gz_inflate_hm_car_zc _ _ _ _ _ _ _ _ _ _ _ C4 LEN' ZC E) as C4'.
      destruct (GzReadCarPf.gz_inflate_hm_wb_zc _ _ _ _ _ _ _ _ _ _ _ WBst LEN' ZC E) as (_ & WB').
      pose proof (GzReadCarPf.gz_inflate_hm_zrng _ _ _ _ _ _ _ _ _ _ _ C4 LEN' ZC E) as ZR'.
      pose proof (gz_inflate_hm_wq _ _ _ _ _ _ _ _ _ _ _ WQst E) as WQ'.
      destruct (UIH _ _ _ _ _ _ _ _ _ _ _ C4 UIst LEN' ZC E) as (UI' & K0).
      pose proof (GzReadCarPf.hm_res _ _ _ _ _ _ _ _ _ _ _ C4 LEN' ZC E) as RES.
      pose proof (D2 _ _ _ _ _ _ _ _ _ _ _ E) as D2f.
      assert (D1f : GzReadCarS.deadst st = true ->
                    In (ZIface.zr_rc zr) [ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR; ZIface.Z_STREAM_ERROR; ZIface.Z_NEED_DICT])
        by (intros DS; exact (proj2 (proj2 (GzReadDeadPf.gz_inflate_hm_deadR _ _ _ _ _ _ _ _ _ _ _ DS ROOM E)))).
      exact (conj C4' (conj WB' (conj ZR' (conj WQ' (conj UI' (conj K0 (conj RES (conj D2f D1f)))))))). }
  intros [[st' zr] hd'] K2 (RHM & C4' & WB' & ZR' & WQ' & UI' & K0 & RES & D2f & D1f).
  cbn [fst snd] in C4', WB', ZR', WQ', UI', K0, RES, D2f, D1f.
  cbv beta iota.
  destruct (nhm_win st K1 ((st', zr), hd') K2 RHM) as (NWle & NHle & NHeq). cbn [fst snd] in NWle, NHle, NHeq.
  destruct RES as (_ & _ & _ & _ & _ & (Km & Kp) & (O0 & O1) & _).
  assert (KZ : 0 <= ZIface.zr_consumed zr <= gz_avail_in g1) by (rewrite LEN in Kp; lia).
  assert (LACC : Z.of_nat (length (acc ++ ZIface.zr_output zr)) <= had).
  { rewrite length_app, Nat2Z.inj_add. unfold ZIface.zlength in O1. lia. }
  set (g2c := gz_set_strm (GzInf (ZIface.zr_strm zr) st')
                (gz_set_avail_in (gz_avail_in g1 - ZIface.zr_consumed zr)
                   (gz_set_next_in (GpBuf (q0 + ZIface.zr_consumed zr)) g1))).
  assert (RHc : GzReadM.gz_rhinv g2c)
    by exact (rhinv_infl g1 z st (ZIface.zr_strm zr) st' q0 (ZIface.zr_consumed zr) RH1 ES C4' EQ Q0 QA KZ).
  assert (Dc : dinv g2c).
  { split; [exact (conj RHc MO1)|]. split; [exact SZ1|].
    unfold GzReadRun.gz_rdW, GzReadRun.gz_rdWB, GzReadRun.gz_wq, GzReadRun.gz_ui.
    split; [split; [|exact IB1] | split].
    - intros z0 st0 E0. cbn in E0. injection E0 as <- <-. exact (conj WB' ZR').
    - intros z0 st0 E0. cbn in E0. injection E0 as <- <-. exact WQ'.
    - intros z0 st0 E0. cbn in E0. injection E0 as <- <-. exact UI'. }
  assert (Pc : Permutation (gz_blks g2c) K2).
  { destruct RHM as (SB & [(WW & ->) | (W0 & b & W1 & ->)]); cbn [fst snd] in SB.
    - unfold g2c. rewrite (blks_strm_same (gz_set_avail_in (gz_avail_in g1 - ZIface.zr_consumed zr)
                       (gz_set_next_in (GpBuf (q0 + ZIface.zr_consumed zr)) g1)) z (ZIface.zr_strm zr) st st');
        [exact P1 | exact ES | exact SB | exact WW].
    - unfold g2c. rewrite (blks_strm_new (gz_set_avail_in (gz_avail_in g1 - ZIface.zr_consumed zr)
                       (gz_set_next_in (GpBuf (q0 + ZIface.zr_consumed zr)) g1)) z (ZIface.zr_strm zr) st st' b);
        [apply Permutation_app_tail; exact P1 | exact ES | exact SB | exact W0 | exact W1]. }
  match goal with |- context [if 0 <? ?L then gz_set_junk 0 ?G else ?G] =>
    remember (if 0 <? L then gz_set_junk 0 G else G) as g2 eqn:EG2 end.
  assert (D2' : dinv g2).
  { rewrite EG2. destruct (0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr))); [|exact Dc].
    destruct Dc as ((RHx & MOx) & S0x & Wx). exact (conj (conj (rhinv_set_junk g2c 0 RHx) MOx) (conj S0x Wx)). }
  assert (P2 : Permutation (gz_blks g2) K2)
    by (rewrite EG2; destruct (0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr))); exact Pc).
  assert (S2 : gz_self g2 = gz_self g1)
    by (rewrite EG2; destruct (0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr))); reflexivity).
  assert (H2 : gz_have g2 = gz_have g1)
    by (rewrite EG2; destruct (0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr))); reflexivity).
  assert (E2 : gz_err g2 = gz_err g1)
    by (rewrite EG2; destruct (0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr))); reflexivity).
  assert (N2 : GzReadRun.gz_nowin g2 = winb st')
    by (rewrite EG2; destruct (0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr))); reflexivity).
  assert (Z2 : gz_size g2 = gz_size g1)
    by (rewrite EG2; destruct (0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr))); reflexivity).
  assert (A2 : gz_again g2 = gz_again g1)
    by (rewrite EG2; destruct (0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr))); reflexivity).
  assert (T2 : gz_strm g2 = GzInf (ZIface.zr_strm zr) st')
    by (rewrite EG2; destruct (0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr))); reflexivity).
  assert (MO2 : GzReadRun.gz_msgok g2) by exact (proj2 (proj1 D2')).
  assert (PO2 : GzPathS.gz_path_ok g2) by exact (GzReadM.gz_rhinv_path g2 (proj1 (proj1 D2'))).
  assert (SER : GzReadM.gz_serious g2 = GzReadM.gz_serious g)
    by (unfold GzReadM.gz_serious; rewrite E2, (F2 RC); reflexivity).
  clear EG2.
   
  assert (ERRX : forall e m a, In (ZIface.zr_rc zr)
                   [ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR; ZIface.Z_STREAM_ERROR; ZIface.Z_NEED_DICT] ->
            GzReadRun.gz_dead (gz_error_m g2 e m a) = true).
  { intros e m a IN. destruct (error_m_keep g2 e m a) as (_ & _ & Et & _ & _ & _ & _).
    unfold GzReadRun.gz_dead. rewrite Et, T2. exact (D2f IN). }
  destruct ((ZIface.zr_rc zr =? ZIface.Z_STREAM_ERROR) || (ZIface.zr_rc zr =? ZIface.Z_NEED_DICT)) eqn:B1;
    cbv iota.
  { assert (NM : ZIface.zr_rc zr <> ZIface.Z_MEM_ERROR) by (intros X; rewrite X in B1; cbn in B1; discriminate B1).
    assert (NOK : ret_ok (ZIface.zr_rc zr) = false)
      by (apply orb_true_iff in B1; destruct B1 as [X|X]; apply Z.eqb_eq in X; rewrite X; reflexivity).
    assert (IE : inflerr (ZIface.zr_rc zr) = true) by (unfold inflerr; rewrite B1; reflexivity).
    assert (IN : In (ZIface.zr_rc zr) [ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR; ZIface.Z_STREAM_ERROR; ZIface.Z_NEED_DICT])
      by (apply orb_true_iff in B1; destruct B1 as [X|X]; apply Z.eqb_eq in X; rewrite X; cbn; tauto).
    eapply (gz_runLd_bindS (fun _ => 1) _ 1 0 (3 * Z.of_nat f + 1) garb); [lia | lia | |].
    - apply GzRunFacts.gz_runLd_of_runL. apply GzErrorRun.gz_error_runL; [exact MO2 | exact P2 |].
      intros s Es b. injection Es as <-. apply req_ok_msg; [exact PO2 | apply Nat.leb_le; vm_compute; reflexivity].
    - intros g3 K3 (P3 & alloc & ->). cbv beta.
      destruct (error_m_keep g2 ZIface.Z_STREAM_ERROR (Some GzReadM.msg_inflate_corrupt) alloc)
        as (Es & Eh & Et & Ez & _ & _ & _).
      assert (SG3 : GzReadM.gz_serious (gz_error_m g2 ZIface.Z_STREAM_ERROR (Some GzReadM.msg_inflate_corrupt) alloc)
                    = true).
      { apply serious_of_err. destruct (err_error_m g2 ZIface.Z_STREAM_ERROR (Some GzReadM.msg_inflate_corrupt) alloc)
          as [E|E]; [left | right; left]; exact E. }
      apply gz_runLd_ret; [| lia |].
      + assert (MR : msgR g (ZIface.zr_rc zr, acc ++ ZIface.zr_output zr,
                             gz_error_m g2 ZIface.Z_STREAM_ERROR (Some GzReadM.msg_inflate_corrupt) alloc) = 1).
        { unfold msgR. cbn [fst snd]. rewrite NOK, SG3, IE, orb_true_r. reflexivity. }
        unfold n_dlR. cbn [fst snd]. rewrite MR.
        unfold GzReadRun.gz_nowin at 2. rewrite Et. fold (GzReadRun.gz_nowin g2). rewrite N2, NWg, (NHeq NM). lia.
      + split.
        { unfold rdl. cbn [fst snd]. split; [apply dinv_error_m; [exact D2' | cbn; tauto]|].
          split; [exact P3|]. split; [rewrite Es, S2; exact S1|]. split; [exact LACC|].
          split; [rewrite Eh, H2; exact H1|].
          split; [unfold GzReadRun.gz_nowin at 1; rewrite Et; fold (GzReadRun.gz_nowin g2); rewrite N2, NWg; exact NWle
                 | rewrite Ez, Z2; exact Z1]. }
        unfold rdlX; cbn [fst snd]. rewrite NOK.
        split; [intros X; discriminate X|]. split; [intros X; discriminate X|].
        split; [intros _ _ _; right; left; exact (ERRX _ _ _ IN)|]. intros _; exact SG3. }
  destruct (ZIface.zr_rc zr =? ZIface.Z_MEM_ERROR) eqn:B2; cbv iota.
  { apply Z.eqb_eq in B2.
    assert (IN : In (ZIface.zr_rc zr) [ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR; ZIface.Z_STREAM_ERROR; ZIface.Z_NEED_DICT])
      by (rewrite B2; cbn; tauto).
    assert (NOK : ret_ok (ZIface.zr_rc zr) = false) by (rewrite B2; reflexivity).
    assert (IE : inflerr (ZIface.zr_rc zr) = true) by (unfold inflerr; rewrite B2; reflexivity).
    eapply (gz_runLd_bindS (fun _ => 0) _ 0 0 (3 * Z.of_nat f + 1) garb); [lia | lia | |].
    - apply GzRunFacts.gz_runLd_of_runL. apply GzWriteRunPf.gz_error_mem_runL; [exact MO2 | exact P2].
    - intros g3 K3 (P3 & ->). cbv beta.
      destruct (error_m_keep g2 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom) None) as (Es & Eh & Et & Ez & _ & _ & _).
      assert (SG3 : GzReadM.gz_serious (gz_error_m g2 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom) None) = true).
      { apply serious_of_err. right; left.
        destruct (err_error_m g2 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom) None) as [E|E]; exact E. }
      assert (MR : msgR g (ZIface.zr_rc zr, acc ++ ZIface.zr_output zr,
                           gz_error_m g2 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom) None) = 1)
        by (unfold msgR; cbn [fst snd]; rewrite NOK, SG3, IE, orb_true_r; reflexivity).
      apply gz_runLd_ret; [| lia |].
      + unfold n_dlR. cbn [fst snd]. rewrite MR.
        unfold GzReadRun.gz_nowin at 2. rewrite Et. fold (GzReadRun.gz_nowin g2). rewrite N2, NWg. lia.
      + split.
        { unfold rdl. cbn [fst snd].
          split; [exact (dinv_error_m g2 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom) None D2'
                           ltac:(do 5 right; left; reflexivity))|].
          split; [exact P3|]. split; [rewrite Es, S2; exact S1|]. split; [exact LACC|].
          split; [rewrite Eh, H2; exact H1|].
          split; [unfold GzReadRun.gz_nowin at 1; rewrite Et; fold (GzReadRun.gz_nowin g2); rewrite N2, NWg; exact NWle
                 | rewrite Ez, Z2; exact Z1]. }
        unfold rdlX; cbn [fst snd]. rewrite NOK.
        split; [intros X; discriminate X|]. split; [intros X; discriminate X|].
        split; [intros _ _ _; right; left; exact (ERRX _ _ _ IN)|]. intros _; exact SG3. }
  assert (NM : ZIface.zr_rc zr <> ZIface.Z_MEM_ERROR) by (intros X; rewrite X in B2; cbn in B2; discriminate B2).
  destruct (ZIface.zr_rc zr =? ZIface.Z_DATA_ERROR) eqn:B3; cbv iota.
  { apply Z.eqb_eq in B3.
    assert (IN : In (ZIface.zr_rc zr) [ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR; ZIface.Z_STREAM_ERROR; ZIface.Z_NEED_DICT])
      by (rewrite B3; cbn; tauto).
    destruct (gz_junk g2 =? 1) eqn:J1; cbv iota.
    - apply gz_runLd_ret; [| lia |].
      + unfold n_dlR. cbn [fst snd]. pose proof (msgR_range g (Z_OK, acc ++ ZIface.zr_output zr,
          gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g2)))).
        change (GzReadRun.gz_nowin (gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g2))))
          with (GzReadRun.gz_nowin g2).
        rewrite N2, NWg, (NHeq NM). lia.
      + split.
        { unfold rdl. cbn [fst snd].
          split.
          { destruct D2' as ((RHx & MOx) & S0x & Wx).
            exact (conj (conj (rhinv_set_how_look _ (GzReadFacts.rhinv_set_eof1 _ (rhinv_set_avail0 _ RHx))) MOx)
                        (conj S0x Wx)). }
          split; [exact P2|]. split; [rewrite <- S1; exact S2|]. split; [exact LACC|].
          split; [rewrite <- H1; exact H2|].
          change (GzReadRun.gz_nowin (gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g2))))
            with (GzReadRun.gz_nowin g2).
          split; [rewrite N2, NWg; exact NWle | cbn [gz_size gz_set_how gz_set_eof gz_set_avail_in]; rewrite Z2; exact Z1]. }
        unfold rdlX; cbn [fst snd].
        split; [intros _; left; exact SER|].
        split; [intros _ SG; apply (mp_le_avail0 g _ SG);
                [exact (eq_trans SER SG) | exact (eq_trans A2 (AGg SG)) | reflexivity]|].
        split; [intros X; cbn in X; discriminate X|]. intros SG; exact (eq_trans SER SG).
    - assert (IE : inflerr (ZIface.zr_rc zr) = true) by (unfold inflerr; rewrite B3; reflexivity).
      assert (NOK : ret_ok (ZIface.zr_rc zr) = false) by (rewrite B3; reflexivity).
      eapply (gz_runLd_bindS (fun _ => 1) _ 1 0 (3 * Z.of_nat f + 1) garb); [lia | lia | |].
      + apply GzRunFacts.gz_runLd_of_runL. apply GzErrorRun.gz_error_runL; [exact MO2 | exact P2 |].
        intros s Es b. injection Es as Es. subst s. apply req_ok_msg; [exact PO2|].
        match goal with |- context [if ?c then _ else _] => destruct c end;
          [apply Nat.leb_le; vm_compute; reflexivity | apply zmsg_short].
      + intros g3 K3 (P3 & alloc & ->). cbv beta.
        match goal with |- context [gz_error_m g2 ZIface.Z_DATA_ERROR ?M alloc] =>
          destruct (error_m_keep g2 ZIface.Z_DATA_ERROR M alloc) as (Es & Eh & Et & Ez & _ & _ & _);
          assert (SG3 : GzReadM.gz_serious (gz_error_m g2 ZIface.Z_DATA_ERROR M alloc) = true)
            by (apply serious_of_err; destruct (err_error_m g2 ZIface.Z_DATA_ERROR M alloc) as [E|E];
                [right; right | right; left]; exact E);
          assert (MR : msgR g (ZIface.zr_rc zr, acc ++ ZIface.zr_output zr, gz_error_m g2 ZIface.Z_DATA_ERROR M alloc) = 1)
            by (unfold msgR; cbn [fst snd]; rewrite NOK, SG3, IE, orb_true_r; reflexivity)
        end.
        apply gz_runLd_ret; [| lia |].
        * unfold n_dlR. cbn [fst snd]. rewrite MR.
          unfold GzReadRun.gz_nowin at 2. rewrite Et. fold (GzReadRun.gz_nowin g2). rewrite N2, NWg, (NHeq NM). lia.
        * split.
          { unfold rdl. cbn [fst snd]. split; [apply dinv_error_m; [exact D2' | cbn; tauto]|].
            split; [exact P3|]. split; [rewrite Es, S2; exact S1|]. split; [exact LACC|].
            split; [rewrite Eh, H2; exact H1|].
            split; [unfold GzReadRun.gz_nowin at 1; rewrite Et; fold (GzReadRun.gz_nowin g2); rewrite N2, NWg; exact NWle
                   | rewrite Ez, Z2; exact Z1]. }
          unfold rdlX; cbn [fst snd]. rewrite NOK.
          split; [intros X; discriminate X|]. split; [intros X; discriminate X|].
          split; [intros _ _ _; right; left; exact (ERRX _ _ _ IN)|]. intros _; exact SG3. }
   
  assert (IEf : inflerr (ZIface.zr_rc zr) = false) by (unfold inflerr; rewrite B1, B2, B3; reflexivity).
  assert (NDg : GzReadM.gz_serious g = true -> GzReadRun.gz_dead g = false).
  { intros SG. rewrite (DG SG). destruct (GzReadCarS.deadst st) eqn:DS; [|reflexivity].
    exfalso. exact (in_errs_b _ (D1f ltac:(first [exact DS | reflexivity])) B1 B2 B3). }
  assert (MPg : GzReadM.gz_serious g = true -> GzReadRun.gz_mp g2 <= GzReadRun.gz_mp g).
  { intros SG. apply (mp_le_live g g2 SG); [rewrite SER; exact SG | rewrite A2; exact (AGg SG) | exact (NDg SG)
                                           | exact (AVg SG)]. }
  destruct ((had - Z.of_nat (length (acc ++ ZIface.zr_output zr)) =? 0) || (ZIface.zr_rc zr =? ZIface.Z_STREAM_END))
    eqn:B4; cbv iota.
  { apply gz_runLd_ret; [| lia |].
    - unfold n_dlR. cbn [fst snd]. pose proof (msgR_range g (ZIface.zr_rc zr, acc ++ ZIface.zr_output zr, g2)).
      rewrite N2, NWg, (NHeq NM). lia.
    - split.
      { unfold rdl. cbn [fst snd]. split; [exact D2'|]. split; [exact P2|]. split; [rewrite S2; exact S1|].
        split; [exact LACC|]. split; [rewrite H2; exact H1|].
        split; [rewrite N2, NWg; exact NWle | rewrite Z2; exact Z1]. }
      unfold rdlX; cbn [fst snd].
      split; [intros _; left; exact SER|]. split; [intros _ SG; exact (MPg SG)|].
      split; [intros _ S [NS|IE]; [rewrite SER in S; rewrite S in NS; discriminate NS
                                 | rewrite IEf in IE; discriminate IE]|].
      intros SG; exact (eq_trans SER SG). }
  apply (GzRunFacts.gz_runLd_weaken (n_dlR g2) _ (3 * Z.of_nat f) (3 * Z.of_nat f + 1) garb _ K2 (rdlP g2 had)
           (rdlP g had)).
  - intros b. unfold n_dlR, msgR. rewrite SER, N2, NWg, (NHeq NM). lia.
  - lia.
  - intros b kept ((Db & Pb & Sb & Lb & Hb & Nb & Zb) & (X2 & X3 & Y1 & X4)). split.
    { unfold rdl. split; [exact Db|]. split; [exact Pb|].
      split; [rewrite Sb, S2; exact S1|]. split; [exact Lb|]. split; [rewrite Hb, H2; exact H1|].
      split; [rewrite N2 in Nb; rewrite NWg; clear - Nb NWle; lia | rewrite Zb, Z2; exact Z1]. }
    rewrite SER in X2, X3, Y1, X4. split; [exact X2|]. split; [|split; [exact Y1 | exact X4]].
    intros OK SG. exact (Z.le_trans _ _ _ (X3 OK SG) (MPg SG)).
  - apply IH; [exact D2' | exact P2 | exact LACC | exact HH | exact IEf].
Qed.




Lemma decomp_loop_runLP : forall (UIH : GzReadCarS.gz_inflate_hm_ui_stmt) (D2 : GzReadCarS.gz_inflate_hm_errdead_stmt)
    garb fuel had g,
  dinv g -> had < 2 ^ 32 -> 0 <= had ->
  GzRunFacts.gz_runLd (n_dlR g) 2 garb (fun hk => GzReadM.gz_decomp_loop strerr gzerr hk fuel had Z_OK [] g)
    (gz_blks g) (rdlP g had).
Proof.
  intros UIH D2 garb fuel had g D HH H0.
  assert (NB : forall r, n_dlR g r <= 2).
  { intros r. unfold n_dlR. pose proof (nowin_range g). pose proof (nowin_range (snd r)). pose proof (msgR_range g r).
    lia. }
  apply (gz_runLd_jtick (n_dlR g) (3 * Z.of_nat fuel) 2 garb); [exact NB|].
  apply decomp_loop_runP; [exact UIH | exact D2 | exact D | apply Permutation_refl | cbn; lia | exact HH | reflexivity].
Qed.

Lemma psi_set_have : forall h g, GzReadRun.gz_psi (gz_set_have h g) = GzReadRun.gz_psi g.
Proof. reflexivity. Qed.
Lemma psi_set_how : forall h g, GzReadRun.gz_psi (gz_set_how h g) = GzReadRun.gz_psi g.
Proof. reflexivity. Qed.
Lemma psi_set_junk : forall h g, GzReadRun.gz_psi (gz_set_junk h g) = GzReadRun.gz_psi g.
Proof. reflexivity. Qed.

Lemma mp_range : forall g, 0 <= GzReadRun.gz_mp g <= 2.
Proof.
  intros g. unfold GzReadRun.gz_mp.
  destruct (GzReadM.gz_serious g); [destruct (gz_again g =? 0); [|destruct (_ || _)] | destruct (GzReadRun.gz_atE g)];
    lia.
Qed.

Lemma phi_nowin : forall g, GzReadRun.gz_nowin g <= GzReadRun.gz_phi g.
Proof. intros g. unfold GzReadRun.gz_phi. destruct (gz_size g =? 0); lia. Qed.

 
Lemma okf_le_mp : forall g r, GzReadRun.gz_atE g = false -> ret_ok (fst (fst r)) = true -> rdlX g r ->
  msgR g r <= GzReadRun.gz_mp g - GzReadRun.gz_mp (snd r).
Proof.
  intros g r AE OK (X2 & X3 & _). specialize (X2 OK). specialize (X3 OK).
  assert (MR1 : GzReadM.gz_serious (snd r) = true -> GzReadRun.gz_atE (snd r) = true -> GzReadRun.gz_mp (snd r) <= 1).
  { intros S A. unfold GzReadRun.gz_atE in A. apply andb_true_iff in A. destruct A as (_ & A).
    unfold GzReadRun.gz_mp. rewrite S, A, orb_true_r. destruct (gz_again (snd r) =? 0); cbv iota; lia. }
  assert (MR2 : GzReadM.gz_serious (snd r) = false ->
                GzReadRun.gz_mp (snd r) = if GzReadRun.gz_atE (snd r) then 1 else 2)
    by (intros S; unfold GzReadRun.gz_mp; rewrite S; reflexivity).
  unfold msgR. rewrite OK.
  destruct (GzReadM.gz_serious g) eqn:SG; rewrite ?SG in X2, X3.
  - assert (S1 : GzReadM.gz_serious (snd r) = true)
      by (destruct X2 as [E|(_ & E & _)]; [exact E | discriminate E]).
    pose proof (X3 eq_refl) as M. rewrite S1. destruct (GzReadRun.gz_atE (snd r)); cbn; lia.
  - assert (MG : GzReadRun.gz_mp g = 2) by (unfold GzReadRun.gz_mp; rewrite SG, AE; reflexivity).
    rewrite MG. destruct X2 as [E|(S1 & _ & A1 & _)].
    + rewrite E, (MR2 E). destruct (GzReadRun.gz_atE (snd r)); cbn; lia.
    + rewrite S1, A1. pose proof (MR1 S1 A1). cbn. lia.
Qed.

Lemma gz_decomp_user_runPd_of : GzReadCarS.gz_inflate_hm_ui_stmt -> GzReadCarS.gz_inflate_hm_errdead_stmt ->
  GzReadRun.gz_decomp_user_runPd_stmt.
Proof.
  intros UIH D2 g f n N0 N1 ((RH & H0) & MO) RW HG AE.
  pose proof (size_pos_gzip g RH HG) as SZ.
  assert (D : dinv g) by exact (conj (conj RH MO) (conj SZ RW)).
  unfold GzReadFuel.rd_decomp, GzReadM.gz_decomp_m.
  eapply (gz_runLd_bindS (n_dlR g) (GzReadRun.gz_decomp_user_n g) 2 0 2 ZHooksD.G0); [lia | lia |
    apply decomp_loop_runLP; [exact UIH | exact D2 | exact D | lia | lia] |].
  intros [[ret bytes] g1] kept ((D1 & P1 & S1 & L1 & H1 & NW & Z1) & XX).
  cbn [fst snd] in D1, P1, S1, L1, H1, NW, Z1.
  cbv beta iota zeta.
  pose proof D1 as ((RH1 & MO1) & SZ1 & RW1).
  pose proof (nowin_range g) as NR0. pose proof (nowin_range g1) as NR1.
  pose proof (msgR_range g (ret, bytes, g1)) as MRr. pose proof (mp_range g) as MP0. pose proof (mp_range g1) as MP1.
  pose proof (phi_nowin g) as PH0.
  assert (PSI1 : GzReadRun.gz_phi g1 = GzReadRun.gz_phi g - GzReadRun.gz_nowin g + GzReadRun.gz_nowin g1)
    by (unfold GzReadRun.gz_phi; rewrite Z1; lia).
  assert (GOOD : ret_ok ret = true ->
                 n_dlR g (ret, bytes, g1) <= GzReadRun.gz_psi g - GzReadRun.gz_psi g1
                 /\ GzReadRun.gz_psi g1 <= GzReadRun.gz_psi g).
  { intros OKr. pose proof (okf_le_mp g (ret, bytes, g1) AE OKr XX) as OKF. cbn [snd] in OKF.
    unfold n_dlR, GzReadRun.gz_psi. cbn [snd]. split; lia. }
  assert (BAD : n_dlR g (ret, bytes, g1) <= GzReadRun.gz_psi g + 1)
    by (unfold n_dlR, GzReadRun.gz_psi; cbn [snd]; lia).
  destruct (ret =? ZIface.Z_STREAM_END) eqn:RS.
  { assert (OKr : ret_ok ret = true) by (unfold ret_ok; rewrite RS, orb_true_r; reflexivity).
    destruct (GOOD OKr) as (G1 & G2).
    apply gz_runLd_ret; [| lia |].
    - unfold GzReadRun.gz_decomp_user_n. cbn [fst snd]. rewrite psi_set_how, psi_set_junk, psi_set_have.
      cbn [Z.eqb Pos.eqb]. lia.
    - unfold GzReadRun.rrelUW, GzReadRun.rrelI; cbn [fst snd].
      split.
      + split; [|exact RW1]. split.
        * change (GzReadRun.gz_rhinvE (gz_set_how LOOK (gz_set_junk 0 (gz_set_have 0 g1)))).
          split; [apply rhinv_set_how_look, rhinv_set_junk, rhinv_set_have0; exact RH1 | exact MO1].
        * split; [exact P1 | exact S1].
      + intros _. rewrite psi_set_how, psi_set_junk, psi_set_have. exact G2. }
  match goal with |- context [if ret =? ?K then 0 else -1] => destruct (ret =? K) eqn:RO end.
  { assert (OKr : ret_ok ret = true).
    { apply Z.eqb_eq in RO. unfold ret_ok. apply orb_true_iff. left. apply Z.eqb_eq. exact RO. }
    destruct (GOOD OKr) as (G1 & G2).
    apply gz_runLd_ret; [| lia |].
    - unfold GzReadRun.gz_decomp_user_n. cbn [fst snd]. rewrite psi_set_have. cbn [Z.eqb Pos.eqb]. lia.
    - unfold GzReadRun.rrelUW, GzReadRun.rrelI; cbn [fst snd].
      split.
      + split; [|exact RW1]. split.
        * change (GzReadRun.gz_rhinvE (gz_set_have 0 g1)). split; [apply rhinv_set_have0; exact RH1 | exact MO1].
        * split; [exact P1 | exact S1].
      + intros _. rewrite psi_set_have. exact G2. }
  apply gz_runLd_ret; [| lia |].
  - unfold GzReadRun.gz_decomp_user_n. cbn [fst snd]. cbn [Z.eqb Pos.eqb]. lia.
  - unfold GzReadRun.rrelUW, GzReadRun.rrelI; cbn [fst snd].
    split.
    + split; [|exact RW1]. split.
      * change (GzReadRun.gz_rhinvE (gz_set_have 0 g1)). split; [apply rhinv_set_have0; exact RH1 | exact MO1].
      * split; [exact P1 | exact S1].
    + intros X. cbn in X. discriminate X.
Qed.


 
Lemma okf_serious : forall g r, GzReadM.gz_serious g = true -> ret_ok (fst (fst r)) = true -> rdlX g r ->
  msgR g r = 0.
Proof.
  intros g r SG OK (_ & _ & _ & X4). unfold msgR. rewrite OK, (X4 SG), SG.
  destruct (GzReadRun.gz_atE (snd r)); reflexivity.
Qed.

Lemma phi_set_have : forall h g, GzReadRun.gz_phi (gz_set_have h g) = GzReadRun.gz_phi g.
Proof. reflexivity. Qed.
Lemma phi_set_how : forall h g, GzReadRun.gz_phi (gz_set_how h g) = GzReadRun.gz_phi g.
Proof. reflexivity. Qed.
Lemma phi_set_junk : forall h g, GzReadRun.gz_phi (gz_set_junk h g) = GzReadRun.gz_phi g.
Proof. reflexivity. Qed.

Lemma gz_decomp_user_runPdS_of : GzReadCarS.gz_inflate_hm_ui_stmt -> GzReadCarS.gz_inflate_hm_errdead_stmt ->
  GzReadRun.gz_decomp_user_runPdS_stmt.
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
      + split; [intros _; rewrite phi_set_how, phi_set_junk, phi_set_have; lia | exact SG1]. }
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
      + split; [intros _; rewrite phi_set_have; lia | exact SG1]. }
  apply gz_runLd_ret; [| lia |].
  - unfold GzReadRun.gz_decomp_user_nS. cbn [fst snd]. cbn [Z.eqb Pos.eqb]. lia.
  - unfold GzReadRun.rrelUW, GzReadRun.rrelI; cbn [fst snd].
    split.
    + split; [|exact RW1]. split.
      * change (GzReadRun.gz_rhinvE (gz_set_have 0 g1)). split; [apply rhinv_set_have0; exact RH1 | exact MO1].
      * split; [exact P1 | exact S1].
    + split; [intros X; cbn in X; discriminate X | exact SG1].
Qed.

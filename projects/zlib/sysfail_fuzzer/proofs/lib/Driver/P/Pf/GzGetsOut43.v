(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState StrError GzErrorS GzReadM GzReadFuel GzGetsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRun GzReadRunPd GzBytesS GzBytesL GzBytesLC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGrowS GzGrowS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A40_bytes.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation UB43 := (fun c : Z => 0 <= c < 256).
#[local] Abbreviation HK43 := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation RB43 := (GzBytesL.RB GzBytesLC.WBc).
#[local] Abbreviation LK43 := (fun G => @GzReadFuel.rd_look StrError.strerror_m G).

Lemma Forall_firstn43 : forall (P : Z -> Prop) (n : nat) (l : list Z), Forall P l -> Forall P (firstn n l).
Proof.
  intros P n. induction n as [|n IH]; intros l H; [constructor|].
  destruct l as [|x l]; [constructor|]. cbn [firstn].
  constructor; [exact (Forall_inv H) | apply IH; exact (Forall_inv_tail H)].
Qed.

Lemma Forall_skipn43 : forall (P : Z -> Prop) (n : nat) (l : list Z), Forall P l -> Forall P (skipn n l).
Proof.
  intros P n. induction n as [|n IH]; intros l H; [exact H|].
  destruct l as [|x l]; [constructor|]. cbn [skipn]. apply IH. exact (Forall_inv_tail H).
Qed.

 
Lemma rb_entry43 : forall g, gz_bytes_ok g -> GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> RB43 g.
Proof.
  intros g GB [RH _] [[WB _] _].
  pose proof (GzReadM.gz_rhinv_want g RH) as [[W1 W2] S2].
  split; [exact GB|]. split; [intros z st E; exact (WB z st E)|].
  destruct RH as (_ & _ & B & _).
  destruct B as [(S0 & I0 & _)|(Hp & bi & ii & bo & oo & Hi & Li & _)].
  - refine (conj _ (conj _ _)); [lia| lia|]. unfold GzBytesL.inlen_ok. rewrite I0. exact Logic.I.
  - refine (conj _ (conj _ _)); [lia| lia|]. unfold GzBytesL.inlen_ok. rewrite Hi. lia.
Qed.

Lemma rb_consume43 : forall n g, RB43 g -> RB43 (GzGetsM.gz_x_consume n g).
Proof.
  intros n g [H HS]. unfold GzGetsM.gz_x_consume.
  split; [apply GzBytesS.gz_bytes_ok_set_x; exact H|].
  refine (GzBytesL.sb_eq _ _ _ _ _ _ _ HS); reflexivity.
Qed.

Lemma ub_avail43 : forall g, gz_bytes_ok g -> Forall UB43 (GzGetsM.gz_x_avail g).
Proof.
  intros g (_ & _ & _ & HO). unfold GzGetsM.gz_x_avail.
  destruct (gz_out g) as [[b oo]|]; [|constructor].
  apply Forall_firstn43, Forall_skipn43. exact HO.
Qed.

 
Lemma rh_err_or_ret43 : forall (c : bool) g e msg gh g1 s1,
  GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> SysState.sys_wf (ZHooksS.gs_sys gh) -> GzGrowS_proof.InE e ->
  (if c then GzErrorS.gz_error_h HK43 g e msg else ZIface.sret g) gh = Prog.MRet (g1, s1) ->
  GzReadRun.gz_rhinvE g1 /\ GzReadRun.gz_rdW g1 /\ SysState.sys_wf (ZHooksS.gs_sys s1).
Proof.
  intros c g e msg gh g1 s1 RE WD SW IE E. destruct c.
  - destruct (GzGrowS_proof.error_h_rh _ _ g e msg RE WD IE gh g1 s1 E) as (R1 & W1 & _ & _).
    exact (conj R1 (conj W1 (GzGrowS_proof.error_h_sys g e msg gh g1 s1 SW E))).
  - apply GzGrowS_proof.sret_inv in E as (-> & ->). exact (conj RE (conj WD SW)).
Qed.

Lemma rb_err_or_ret43 : forall (c : bool) g e gh g1 s1, RB43 g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  (if c then GzErrorS.gz_error_h HK43 g e None else ZIface.sret g) gh = Prog.MRet (g1, s1) -> RB43 g1.
Proof.
  intros c g e gh g1 s1 H SW E. destruct c.
  - assert (HM : forall s, (None : option (list Z)) = Some s -> Forall (fun c => 0 < c < 256) s)
      by (intros s X; discriminate X).
    destruct (S_A40_bytes.herr40 g e None H HM gh g1 s1 (GzBytesL.sys_wf_s_bytes _ SW) E) as [R _]. exact R.
  - apply GzGrowS_proof.sret_inv in E as (-> & _). exact H.
Qed.

 
Lemma skip_loop_keep43 : forall df fuel g gh r gh',
  GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  GzReadM.gz_skip_loop StrError.strerror_m (@GzErrorS.gz_error_h) LK43 (@GzReadFuel.rd_decomp StrError.strerror_m df)
    HK43 fuel df g gh = Prog.MRet (r, gh') ->
  GzReadRun.gz_rhinvE (snd r) /\ GzReadRun.gz_rdW (snd r) /\ SysState.sys_wf (ZHooksS.gs_sys gh').
Proof.
  intros df fuel. induction fuel as [|f IH]; intros g gh r gh' RE WD SW E;
    cbn [GzReadM.gz_skip_loop] in E;
    pose proof (GzGrowS_proof.rhinv_parts g (proj1 RE)) as (HA & HN & HS).
  { apply GzGrowS_proof.sret_inv in E as (-> & ->). cbn [snd]. exact (conj RE (conj WD SW)). }
  cbv zeta in E. destruct (negb (gz_have g =? 0)) eqn:HZ.
  - apply negb_true_iff, Z.eqb_neq in HZ. cbv beta in E. unfold GzReadM.gz_skip_have_m in E. cbv zeta in E.
    set (n := Z.min (gz_have g) (gz_skip g)) in E.
    set (g1 := GzReadM.gz_set_xfer (gz_have g - n) (gz_next g + n) (SysState.s64 (gz_pos g + n)) (gz_skip g - n) g) in E.
    assert (N0 : 0 <= n <= gz_have g /\ n <= gz_skip g) by (unfold n; lia).
    assert (RE1 : GzReadRun.gz_rhinvE g1).
    { unfold g1. apply GzGrowS_proof.rhinvE_xfer; [exact RE | lia | | lia]. intros P. destruct (HN ltac:(lia)). lia. }
    assert (WD1 : GzReadRun.gz_rdW g1) by (unfold g1; apply GzGrowS_proof.rdW_xfer; exact WD).
    destruct (gz_skip g1 =? 0).
    + apply GzGrowS_proof.sret_inv in E as (-> & ->). cbn [snd]. exact (conj RE1 (conj WD1 SW)).
    + exact (IH g1 gh r gh' RE1 WD1 SW E).
  - apply negb_false_iff, Z.eqb_eq in HZ. destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)).
    + apply GzGrowS_proof.sbind_inv in E as (g1 & s1 & E1 & E2). apply GzGrowS_proof.sret_inv in E2 as (-> & ->).
      destruct (rh_err_or_ret43 _ g ZIface.Z_BUF_ERROR _ gh g1 s1 RE WD SW
                  ltac:(unfold GzGrowS_proof.InE; cbn [In]; right; left; reflexivity) E1) as (R1 & W1 & SW1).
      pose proof (GzGrowS_proof.rhinv_parts g1 (proj1 R1)) as (HA1 & HN1 & _).
      cbn [snd]. split; [|split; [exact W1 | exact SW1]].
      apply GzGrowS_proof.rhinvE_past; [| right; reflexivity].
      apply GzGrowS_proof.rhinvE_xfer; [exact R1 | exact HA1 | exact HN1 | lia].
    + apply GzGrowS_proof.sbind_inv in E as ([rc g1] & s1 & E1 & E2). cbv beta iota in E2.
      assert (RI : GzReadRun.gz_rinvE g) by (destruct RE as [RH MO]; split; [split; [exact RH | exact HZ] | exact MO]).
      destruct (GzGrowS_proof.runL_res _ _ _ _ _ gh (rc, g1) s1 (GzReadRunPd.gz_fetch_runW g df RI WD) SW E1)
        as (SW1 & kept & (RE1 & _ & _) & WD1).
      cbn [snd] in RE1, WD1.
      destruct ((rc =? -1) && (gz_have g1 =? 0)).
      * apply GzGrowS_proof.sret_inv in E2 as (-> & ->). cbn [snd]. exact (conj RE1 (conj WD1 SW1)).
      * cbv beta in E2. destruct (gz_skip g1 =? 0).
        -- apply GzGrowS_proof.sret_inv in E2 as (-> & ->). cbn [snd]. exact (conj RE1 (conj WD1 SW1)).
        -- exact (IH g1 s1 r gh' RE1 WD1 SW1 E2).
Qed.

 
Lemma gets_loop43 : forall df fuel left acc g gh r gh',
  GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> SysState.sys_wf (ZHooksS.gs_sys gh) -> RB43 g ->
  0 <= left -> Forall UB43 acc ->
  GzGetsM.gzgets_loop StrError.strerror_m (@GzErrorS.gz_error_h) LK43 (@GzReadFuel.rd_decomp StrError.strerror_m df)
    HK43 fuel df left acc g gh = Prog.MRet (r, gh') ->
  Forall UB43 (fst r) /\ Z.of_nat (length (fst r)) <= Z.of_nat (length acc) + left.
Proof.
  intros df fuel. induction fuel as [|f IH]; intros left acc g gh r gh' RE WD SW RBg L0 UA E;
    cbn [GzGetsM.gzgets_loop] in E.
  { apply GzGrowS_proof.sret_inv in E as (-> & _). cbn [fst]. split; [exact UA | lia]. }
  apply GzGrowS_proof.sbind_inv in E as ([rc g1] & s1 & E1 & E2). cbv beta iota in E2.
  assert (K : GzReadRun.gz_rhinvE g1 /\ GzReadRun.gz_rdW g1 /\ SysState.sys_wf (ZHooksS.gs_sys s1) /\ RB43 g1).
  { destruct (gz_have g =? 0) eqn:HZ.
    - apply Z.eqb_eq in HZ.
      assert (RI : GzReadRun.gz_rinvE g) by (destruct RE as [RH MO]; split; [split; [exact RH | exact HZ] | exact MO]).
      destruct (GzGrowS_proof.runL_res _ _ _ _ _ gh (rc, g1) s1 (GzReadRunPd.gz_fetch_runW g df RI WD) SW E1)
        as (SW1 & kept & (RE1 & _ & _) & WD1).
      destruct (S_A40_bytes.fetch40 df df g RBg gh (rc, g1) s1 (GzBytesL.sys_wf_s_bytes _ SW) E1) as [RB1 _].
      cbn [snd] in RE1, WD1, RB1. exact (conj RE1 (conj WD1 (conj SW1 RB1))).
    - apply GzGrowS_proof.sret_inv in E1 as (EQ & ->). injection EQ as _ ->. exact (conj RE (conj WD (conj SW RBg))). }
  destruct K as (RE1 & WD1 & SW1 & RB1).
  pose proof (GzGrowS_proof.rhinv_have g1 (proj1 RE1)) as HV1.
  destruct ((gz_have g =? 0) && (rc =? -1) && (gz_have g1 =? 0)).
  { apply GzGrowS_proof.sret_inv in E2 as (-> & _). cbn [fst]. split; [exact UA | lia]. }
  destruct (gz_have g1 =? 0) eqn:H10.
  { apply GzGrowS_proof.sret_inv in E2 as (-> & _). cbn [fst]. split; [exact UA | lia]. }
  apply Z.eqb_neq in H10. cbv zeta in E2.
  set (n0 := Z.min (gz_have g1) left) in E2.
  set (ch := firstn (Z.to_nat n0) (GzGetsM.gz_x_avail g1)) in E2.
  assert (CL : Z.of_nat (length ch) <= n0) by (unfold ch, n0; rewrite length_firstn; lia).
  assert (UC : Forall UB43 ch) by (unfold ch; apply Forall_firstn43, ub_avail43; exact (proj1 RB1)).
  assert (ST : forall n b, 0 <= n <= n0 ->
     (if (left - n =? 0) || b then ZIface.sret (acc ++ firstn (Z.to_nat n) ch, GzGetsM.gz_x_consume n g1)
      else GzGetsM.gzgets_loop StrError.strerror_m (@GzErrorS.gz_error_h) LK43
             (@GzReadFuel.rd_decomp StrError.strerror_m df) HK43 f df
             (left - n) (acc ++ firstn (Z.to_nat n) ch) (GzGetsM.gz_x_consume n g1)) s1 = Prog.MRet (r, gh') ->
     Forall UB43 (fst r) /\ Z.of_nat (length (fst r)) <= Z.of_nat (length acc) + left).
  { intros n b N E3. unfold n0 in N.
    assert (UA2 : Forall UB43 (acc ++ firstn (Z.to_nat n) ch))
      by (apply Forall_app; split; [exact UA | apply Forall_firstn43; exact UC]).
    assert (LA2 : Z.of_nat (length (acc ++ firstn (Z.to_nat n) ch)) <= Z.of_nat (length acc) + n)
      by (rewrite length_app, length_firstn; lia).
    destruct ((left - n =? 0) || b).
    - apply GzGrowS_proof.sret_inv in E3 as (-> & _). cbn [fst]. split; [exact UA2 | lia].
    - set (g2 := GzGetsM.gz_x_consume n g1) in E3.
      pose proof (GzGrowS_proof.rhinv_parts g1 (proj1 RE1)) as (_ & HN1 & _).
      assert (RE2 : GzReadRun.gz_rhinvE g2).
      { unfold g2, GzGetsM.gz_x_consume. apply GzGrowS_proof.rhinvE_setx; [exact RE1 | lia |].
        intros P. destruct (HN1 ltac:(lia)). lia. }
      assert (WD2 : GzReadRun.gz_rdW g2) by exact WD1.
      assert (RB2 : RB43 g2) by (unfold g2; apply rb_consume43; exact RB1).
      destruct (IH (left - n) (acc ++ firstn (Z.to_nat n) ch) g2 s1 r gh' RE2 WD2 SW1 RB2 ltac:(lia) UA2 E3)
        as [U3 L3].
      split; [exact U3 | lia]. }
  destruct (GzGetsM.eol_index ch 0) as [i|] eqn:EOL; cbv beta iota in E2.
  - pose proof (GzGrowS_proof.eol_index_range ch 0 i EOL) as RI. apply (ST (i + 1) true); [lia | exact E2].
  - apply (ST n0 false); [unfold n0; lia | exact E2].
Qed.

 
Lemma gzgets_out43 : forall (g : gzst) (f sf : nat) (len : Z) (gh : ZHooksS.zgS) a gh',
  GzGrowS.gz_entry g -> gz_bytes_ok g -> SysState.sys_wf (ZHooksS.gs_sys gh) -> 0 <= len ->
  GzGetsM.gzgets_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS ZHooksD.G0) sf f len g gh = Prog.MRet (a, gh') ->
  forall l, fst a = Some l -> Forall (fun b => 0 <= b < 256) l /\ In 0 l /\ Z.of_nat (length l) <= len.
Proof.
  intros g f sf len gh a gh' EN GB SW LN E l EL. unfold GzGetsM.gzgets_m in E.
  destruct (len <? 1) eqn:LT1. { apply GzGrowS_proof.sret_inv in E as (-> & _). discriminate EL. }
  apply Z.ltb_ge in LT1.
  destruct (negb (gz_mode g =? GZ_READ)) eqn:MD. { apply GzGrowS_proof.sret_inv in E as (-> & _). discriminate EL. }
  apply negb_false_iff, Z.eqb_eq in MD. destruct (GzGrowS_proof.rdW_of_entry g MD EN) as [RE WD].
  assert (RB0 : RB43 g) by (apply rb_entry43; [exact GB | exact RE | exact WD]).
  destruct (negb (gz_err g =? ZIface.Z_OK) && negb (gz_err g =? ZIface.Z_BUF_ERROR) && (gz_again g =? 0)
            && (gz_have g =? 0)).
  { apply GzGrowS_proof.sret_inv in E as (-> & _). discriminate EL. }
  apply GzGrowS_proof.sbind_inv in E as (g0 & s0 & E1 & E2).
  destruct (GzGrowS_proof.again_clear_inv g gh g0 s0 RE WD SW E1) as (RE0 & WD0 & _ & _ & SW0).
  assert (RB0' : RB43 g0) by exact (rb_err_or_ret43 _ g ZIface.Z_OK gh g0 s0 RB0 SW E1).
  apply GzGrowS_proof.sbind_inv in E2 as ([rs g1] & s1 & E3 & E4). cbv beta iota zeta in E4.
  assert (K : GzReadRun.gz_rhinvE g1 /\ GzReadRun.gz_rdW g1 /\ SysState.sys_wf (ZHooksS.gs_sys s1) /\ RB43 g1).
  { destruct (negb (gz_skip g0 =? 0)).
    - unfold GzReadM.gz_skip_m in E3.
      destruct (skip_loop_keep43 f sf g0 s0 (rs, g1) s1 RE0 WD0 SW0 E3) as (RE1 & WD1 & SW1).
      destruct (S_A40_bytes.skip40 f sf f g0 RB0' s0 (rs, g1) s1 (GzBytesL.sys_wf_s_bytes _ SW0) E3) as [RB1 _].
      cbn [snd] in RE1, WD1, RB1. exact (conj RE1 (conj WD1 (conj SW1 RB1))).
    - apply GzGrowS_proof.sret_inv in E3 as (EQ & ->). injection EQ as _ ->.
      exact (conj RE0 (conj WD0 (conj SW0 RB0'))). }
  destruct K as (RE1 & WD1 & SW1 & RB1).
  destruct (rs =? -1). { apply GzGrowS_proof.sret_inv in E4 as (-> & _). discriminate EL. }
  apply GzGrowS_proof.sbind_inv in E4 as ([bytes g2] & s2 & E5 & E6). cbv beta iota in E6.
  assert (KB : Forall UB43 bytes /\ Z.of_nat (length bytes) <= len - 1).
  { destruct (len - 1 =? 0) eqn:L1.
    - apply GzGrowS_proof.sret_inv in E5 as (EQ & _). injection EQ as -> _. split; [constructor | cbn [length]; lia].
    - destruct (gets_loop43 f (Z.to_nat (len - 1)) (len - 1) [] g1 s1 (bytes, g2) s2 RE1 WD1 SW1 RB1
                  ltac:(lia) ltac:(constructor) E5) as [U2 L2].
      cbn [fst length] in U2, L2. split; [exact U2 | lia]. }
  destruct KB as [UB2 LB2].
  destruct ((length bytes =? 0)%nat && (1 <? len)); apply GzGrowS_proof.sret_inv in E6 as (-> & _);
    cbn [fst] in EL; [discriminate EL|].
  injection EL as <-.
  split; [apply Forall_app; split; [exact UB2 | constructor; [lia | constructor]]|].
  split; [apply in_or_app; right; left; reflexivity | rewrite length_app; cbn [length]; lia].
Qed.

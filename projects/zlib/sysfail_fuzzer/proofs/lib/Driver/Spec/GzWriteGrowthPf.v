(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState GzBoundS GzErrorS StrError GzWrite_m GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPut_m GzPutRun GzRunS GzRunFacts GzWriteRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunPf GzWritePf GzPutcAddr GzWriteGrowth.
Import ListNotations.
Open Scope Z_scope.

 
Lemma err_h_ok : forall g gh g1 gh1,
  GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g Z_OK None gh = MRet (g1, gh1) ->
  g1 = gz_error_m g Z_OK None None /\ ZHooksS.gs_sys gh1 = ZHooksS.gs_sys gh.
Proof.
  intros g gh g1 gh1 H. unfold GzErrorS.gz_error_h in H.
  apply GzPutcAddr.sbind_inv_pa in H as (u & gh0 & E0 & H). cbv beta iota in H.
  unfold sret in H. injection H as <- <-. split; [reflexivity|].
  unfold GzErrorS.gz_msg_free_h in E0. destruct (gz_msg_freed g) as [b|].
  - cbn in E0. injection E0 as _ <-. reflexivity.
  - unfold sret in E0. injection E0 as _ <-. reflexivity.
Qed.

 
Lemma wokw_err_ok : forall g, GzWriteRun.gz_wokw g -> GzWriteRun.gz_wokw (gz_error_m g Z_OK None None).
Proof.
  intros g [W X]. split; [exact W|].
  destruct X as (X1 & X2 & X3). split; [intros E; cbv in E; discriminate E|]. split; [exact X2| exact X3].
Qed.

 
Lemma err_h_some : forall g err s gh g1 gh1,
  GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g err (Some s) gh = MRet (g1, gh1) ->
  gz_pos g1 = gz_pos g /\ gz_skip g1 = gz_skip g /\ gz_have g1 = gz_have g /\ gz_mode g1 = gz_mode g.
Proof.
  intros g err s gh g1 gh1 H. unfold GzErrorS.gz_error_h in H.
  apply GzPutcAddr.sbind_inv_pa in H as (u & gh0 & E0 & H). cbv beta iota in H.
  assert (K : forall al, let g2 := gz_error_m g err (Some s) al in
            gz_pos g2 = gz_pos g /\ gz_skip g2 = gz_skip g /\ gz_have g2 = gz_have g /\ gz_mode g2 = gz_mode g).
  { intros al. cbv zeta. unfold gz_error_m. destruct (err =? Z_MEM_ERROR); [| destruct al]; cbn; repeat split. }
  destruct (err =? Z_MEM_ERROR).
  - unfold sret in H. injection H as <- _. exact (K None).
  - apply GzPutcAddr.sbind_inv_pa in H as (ro & gh2 & E2 & H). cbv beta in H.
    unfold sret in H. injection H as <- _. exact (K _).
Qed.

 
Lemma off_max_eq : GzStateS.GZ_OFF_MAX = GzBoundS.GZ_OFF_MAX.
Proof. reflexivity. Qed.

 
Lemma write_step : forall g1 a src len gh1 r g' gh',
  GzWriteRun.gz_wokw g1 -> 0 < len < 2^31 -> len <= GzWrite_m.zlen src -> GzWrite_m.byte_list src ->
  gz_posbound g1 -> gz_u32 (gz_have g1) -> GzBoundS.gz_sum g1 + len <= GzBoundS.GZ_OFF_MAX ->
  SysState.sys_wf (ZHooksS.gs_sys gh1) ->
  GzWrite_m.gz_write_m (ZHooksS.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0)) StrError.strerror_m
    g1 a src len gh1 = MRet ((r, g'), gh') ->
  GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g' <= GzBoundS.gz_sum g1 + len /\ gz_mode g' = GZ_WRITE.
Proof.
  intros g1 a src len gh1 r g' gh' WW1 LR LS BL PB1 HU1 RM SW1 H.
  pose proof (GzRunFacts.gz_runL_of_runS_lfr _ _ _ _ _ _ (GzWritePf.gz_write_run_pb g1 a src len WW1 LR LS BL)
                (GzWriteRunPf.lfr_write _ _ _ _ _)) as RUNW.
  destruct (RUNW gh1 SW1) as (a3 & gh3' & es3 & EQ3 & _ & _ & _ & _ & _ & _ & _ & _ & SW3 & RR3).
  rewrite H in EQ3. injection EQ3 as <- <-.
  destruct RR3 as ((WK3 & _ & _) & _ & PBI3 & SMI3). cbn [snd] in WK3, PBI3, SMI3.
  destruct (PBI3 PB1 HU1 ltac:(unfold GzBoundS.gz_sum in RM; rewrite off_max_eq; lia)) as (LOW3 & _).
  split; [exact LOW3|]. split; [exact (SMI3 PB1 HU1)| exact (proj1 (proj1 WK3))].
Qed.

Theorem gzputc_growth : GzWriteGrowth.gzputc_growth_stmt.
Proof.
  unfold GzWriteGrowth.gzputc_growth_stmt.
  intros g a c gh gh' r g' WOK HU LOW SUM SW H.
  unfold GzPut_m.gzputc_m in H.
  destruct (negb (GzPut_m.gz_guard_w g)) eqn:GD.
  { unfold sret in H. injection H as <- <- _. split; [exact LOW| split; [lia| reflexivity]]. }
  assert (MW : gz_mode g = GZ_WRITE).
  { unfold GzPut_m.gz_guard_w in GD. apply negb_false_iff, andb_true_iff in GD. destruct GD as [GM _].
    apply Z.eqb_eq. exact GM. }
  pose proof (WOK MW) as WW.
  apply GzPutcAddr.sbind_inv_pa in H as (g1 & gh1 & E1 & H). cbv beta in H.
  destruct (err_h_ok _ _ _ _ E1) as [EG1 SY1]. subst g1.
  set (g1 := gz_error_m g Z_OK None None) in *.
  assert (F1 : gz_pos g1 = gz_pos g /\ gz_skip g1 = gz_skip g /\ gz_have g1 = gz_have g) by (subst g1; cbn; repeat split).
  destruct F1 as (P1 & S1 & H1).
  assert (WW1 : GzWriteRun.gz_wokw g1) by (subst g1; apply wokw_err_ok; exact WW).
  assert (SW1 : SysState.sys_wf (ZHooksS.gs_sys gh1)) by (rewrite SY1; exact SW).
  assert (PB1 : gz_posbound g1)
    by (unfold gz_posbound, GzBoundS.gz_lowU, GzBoundS.gz_sum in *; rewrite P1, S1, H1, off_max_eq; lia).
  assert (SM1 : GzBoundS.gz_sum g1 = GzBoundS.gz_sum g) by (unfold GzBoundS.gz_sum; rewrite P1, S1, H1; reflexivity).
  assert (HU1 : gz_u32 (gz_have g1)) by (rewrite H1; exact HU).
  apply GzPutcAddr.sbind_inv_pa in H as ([z g2] & gh2 & E2 & H). cbv beta iota in H.
  assert (Z2 : gz_posbound g2 /\ GzBoundS.gz_sum g2 <= GzBoundS.gz_sum g1 /\ gz_have g2 = gz_have g1
               /\ GzWriteRun.gz_wokw g2 /\ SysState.sys_wf (ZHooksS.gs_sys gh2)).
  { destruct (gz_skip g1 =? 0) eqn:SK.
    - unfold sret in E2. injection E2 as _ <- <-. split; [exact PB1|]. split; [lia|]. split; [reflexivity|].
      split; [exact WW1| exact SW1].
    - apply Z.eqb_neq in SK.
      destruct (GzCompRunPf.gz_zero_run_fine_pb g1 WW1 ltac:(destruct PB1 as ((PS & _) & _); lia) gh1 SW1)
        as (a2 & gh2' & es & EQ & _ & _ & _ & _ & _ & _ & _ & _ & SW2 & RR).
      rewrite E2 in EQ. injection EQ as <- <-.
      destruct RR as ((WK2 & _ & _) & PBI & SMI & HV). cbn [snd] in WK2, PBI, SMI, HV.
      split; [exact (PBI PB1 HU1)|]. split; [exact (SMI PB1 HU1)|]. split; [exact HV|].
      split; [exact WK2| exact SW2]. }
  destruct Z2 as (PB2 & SM2 & HV2 & WW2 & SW2).
  assert (MW2 : gz_mode g2 = GZ_WRITE) by exact (proj1 (proj1 WW2)).
  destruct (z =? -1).
  { unfold sret in H. injection H as <- <- _. destruct PB2 as (LOW2 & _).
    split; [exact LOW2| split; [lia| rewrite MW2, MW; reflexivity]]. }
  apply GzPutcAddr.sbind_inv_pa in H as ([put g3] & gh3 & E3 & H). cbv beta iota in H.
  assert (BL : GzWrite_m.byte_list [c mod 256]) by (constructor; [apply Z.mod_pos_bound; lia| constructor]).
  unfold sret in H. injection H as <- <- _.
  destruct (write_step g2 a [c mod 256] 1 gh2 put g3 gh3 WW2 ltac:(lia) ltac:(unfold GzWrite_m.zlen; cbn; lia) BL PB2
              ltac:(rewrite HV2; exact HU1) ltac:(lia) SW2 E3) as (LOW3 & SM3 & MW3).
  split; [exact LOW3| split; [lia| rewrite MW3, MW; reflexivity]].
Qed.

Theorem gzwrite_growth : GzWriteGrowth.gzwrite_growth_stmt.
Proof.
  unfold GzWriteGrowth.gzwrite_growth_stmt.
  intros g a src len gh gh' r g' WOK L0 SRC HU LOW SUM SW H.
  assert (INC0 : 0 <= GzWriteGrowth.gzwrite_inc len) by (unfold GzWriteGrowth.gzwrite_inc; destruct (len <? 2^31); lia).
  unfold GzWrite_m.gzwrite_m in H.
  destruct (negb (gz_mode g =? GZ_WRITE) || negb (gz_err g =? Z_OK) && (gz_again g =? 0)) eqn:GD.
  { unfold sret in H. injection H as <- <- _. split; [exact LOW| split; [lia| reflexivity]]. }
  assert (MW : gz_mode g = GZ_WRITE).
  { apply orb_false_iff in GD. destruct GD as [GM _]. apply negb_false_iff, Z.eqb_eq in GM. exact GM. }
  pose proof (WOK MW) as WW.
  apply GzPutcAddr.sbind_inv_pa in H as (g1 & gh1 & E1 & H). cbv beta in H.
  destruct (err_h_ok _ _ _ _ E1) as [EG1 SY1]. subst g1.
  set (g1 := gz_error_m g Z_OK None None) in *.
  assert (F1 : gz_pos g1 = gz_pos g /\ gz_skip g1 = gz_skip g /\ gz_have g1 = gz_have g /\ gz_mode g1 = gz_mode g)
    by (subst g1; cbn; repeat split).
  destruct F1 as (P1 & S1 & H1 & M1).
  assert (SM1 : GzBoundS.gz_sum g1 = GzBoundS.gz_sum g) by (unfold GzBoundS.gz_sum; rewrite P1, S1, H1; reflexivity).
  destruct (2147483648 <=? len) eqn:LB.
  - apply GzPutcAddr.sbind_inv_pa in H as (g2 & gh2 & E2 & H). cbv beta in H.
    unfold sret in H. injection H as <- <- _.
    destruct (err_h_some _ _ _ _ _ _ E2) as (P2 & S2 & H2 & M2).
    unfold GzBoundS.gz_lowU, GzBoundS.gz_sum in *. rewrite P2, S2, H2, M2, P1, S1, H1, M1.
    split; [exact LOW| split; [lia| reflexivity]].
  - apply Z.leb_gt in LB.
    destruct (Z.eq_dec len 0) as [LZ|LZ].
    + subst len. unfold GzWrite_m.gz_write_m in H. change (0 =? 0) with true in H. cbv iota in H.
      unfold sret in H. injection H as <- <- _.
      unfold GzBoundS.gz_lowU, GzBoundS.gz_sum in *. rewrite P1, S1, H1, M1.
      split; [exact LOW| split; [lia| reflexivity]].
    + destruct (SRC ltac:(lia)) as [LS BL].
      assert (IL : GzWriteGrowth.gzwrite_inc len = len)
        by (unfold GzWriteGrowth.gzwrite_inc; rewrite (proj2 (Z.ltb_lt len (2^31))) by lia; reflexivity).
      assert (PB1 : gz_posbound g1)
        by (unfold gz_posbound, GzBoundS.gz_lowU, GzBoundS.gz_sum in *; rewrite P1, S1, H1, off_max_eq; lia).
      destruct (write_step g1 a src len gh1 r g' gh' ltac:(subst g1; apply wokw_err_ok; exact WW) ltac:(lia) LS BL PB1
                  ltac:(rewrite H1; exact HU) ltac:(rewrite SM1; lia) ltac:(rewrite SY1; exact SW) H) as (LOW' & SM' & MW').
      split; [exact LOW'| split; [rewrite IL; lia| rewrite MW', MW; reflexivity]].
Qed.

Theorem gzfwrite_growth : GzWriteGrowth.gzfwrite_growth_stmt.
Proof.
  unfold GzWriteGrowth.gzfwrite_growth_stmt.
  intros g a src size nitems gh gh' r g' WOK SZ NI DJ SRC HU LOW SUM SW H.
  assert (INC0 : 0 <= GzPutRun.gzfwrite_inc size nitems).
  { unfold GzPutRun.gzfwrite_inc. destruct (negb (size =? 0) && (GzPut_m.SIZE_T_MOD <=? size * nitems)); nia. }
  unfold GzPut_m.gzfwrite_m in H.
  destruct (negb (GzPut_m.gz_guard_w g)) eqn:GD.
  { unfold sret in H. injection H as <- <- _. split; [exact LOW| split; [lia| reflexivity]]. }
  assert (MW : gz_mode g = GZ_WRITE).
  { unfold GzPut_m.gz_guard_w in GD. apply negb_false_iff, andb_true_iff in GD. destruct GD as [GM _].
    apply Z.eqb_eq. exact GM. }
  pose proof (WOK MW) as WW.
  apply GzPutcAddr.sbind_inv_pa in H as (g1 & gh1 & E1 & H). cbv beta in H.
  destruct (err_h_ok _ _ _ _ E1) as [EG1 SY1]. subst g1.
  set (g1 := gz_error_m g Z_OK None None) in *.
  assert (F1 : gz_pos g1 = gz_pos g /\ gz_skip g1 = gz_skip g /\ gz_have g1 = gz_have g /\ gz_mode g1 = gz_mode g)
    by (subst g1; cbn; repeat split).
  destruct F1 as (P1 & S1 & H1 & M1).
  assert (SM1 : GzBoundS.gz_sum g1 = GzBoundS.gz_sum g) by (unfold GzBoundS.gz_sum; rewrite P1, S1, H1; reflexivity).
  unfold GzPutRun.gzfwrite_inc in *.
  destruct (negb (size =? 0) && (GzPut_m.SIZE_T_MOD <=? size * nitems)) eqn:OV.
  - apply GzPutcAddr.sbind_inv_pa in H as (g2 & gh2 & E2 & H). cbv beta in H.
    unfold sret in H. injection H as <- <- _.
    destruct (err_h_some _ _ _ _ _ _ E2) as (P2 & S2 & H2 & M2).
    unfold GzBoundS.gz_lowU, GzBoundS.gz_sum in *. rewrite P2, S2, H2, M2, P1, S1, H1, M1.
    split; [exact LOW| split; [lia| reflexivity]].
  - cbv zeta in H. destruct (size * nitems =? 0) eqn:LZ.
    + unfold sret in H. injection H as <- <- _.
      unfold GzBoundS.gz_lowU, GzBoundS.gz_sum in *. rewrite P1, S1, H1, M1.
      split; [exact LOW| split; [lia| reflexivity]].
    + apply Z.eqb_neq in LZ.
      assert (LR : 0 < size * nitems < 2^31).
      { apply andb_false_iff in OV. unfold GzPut_m.SIZE_T_MOD in OV.
        destruct OV as [OV|OV]; [apply negb_false_iff, Z.eqb_eq in OV; subst size; lia|].
        apply Z.leb_gt in OV. destruct DJ as [DJ|[DJ|DJ]]; [subst size; lia| lia| nia]. }
      destruct (SRC LR) as [LS BL].
      assert (PB1 : gz_posbound g1)
        by (unfold gz_posbound, GzBoundS.gz_lowU, GzBoundS.gz_sum in *; rewrite P1, S1, H1, off_max_eq; lia).
      apply GzPutcAddr.sbind_inv_pa in H as ([put g2] & gh2 & E2 & H). cbv beta iota in H.
      unfold sret in H. injection H as <- <- _.
      destruct (write_step g1 a src (size * nitems) gh1 put g2 gh2 ltac:(subst g1; apply wokw_err_ok; exact WW) LR LS BL
                  PB1 ltac:(rewrite H1; exact HU) ltac:(rewrite SM1; lia) ltac:(rewrite SY1; exact SW) E2)
        as (LOW' & SM' & MW').
      split; [exact LOW'| split; [lia| rewrite MW', MW; reflexivity]].
Qed.

Theorem gzputs_growth : GzWriteGrowth.gzputs_growth_stmt.
Proof.
  unfold GzWriteGrowth.gzputs_growth_stmt.
  intros g a str gh gh' r g' WOK BL HU LOW SUM SW H.
  assert (L0 : 0 <= GzWrite_m.zlen str) by (unfold GzWrite_m.zlen; lia).
  assert (INC0 : 0 <= GzWriteGrowth.gzwrite_inc (GzWrite_m.zlen str))
    by (unfold GzWriteGrowth.gzwrite_inc; destruct (GzWrite_m.zlen str <? 2^31); lia).
  unfold GzPut_m.gzputs_m in H.
  destruct (negb (GzPut_m.gz_guard_w g)) eqn:GD.
  { unfold sret in H. injection H as <- <- _. split; [exact LOW| split; [lia| reflexivity]]. }
  assert (MW : gz_mode g = GZ_WRITE).
  { unfold GzPut_m.gz_guard_w in GD. apply negb_false_iff, andb_true_iff in GD. destruct GD as [GM _].
    apply Z.eqb_eq. exact GM. }
  pose proof (WOK MW) as WW.
  apply GzPutcAddr.sbind_inv_pa in H as (g1 & gh1 & E1 & H). cbv beta in H.
  destruct (err_h_ok _ _ _ _ E1) as [EG1 SY1]. subst g1.
  set (g1 := gz_error_m g Z_OK None None) in *.
  assert (F1 : gz_pos g1 = gz_pos g /\ gz_skip g1 = gz_skip g /\ gz_have g1 = gz_have g /\ gz_mode g1 = gz_mode g)
    by (subst g1; cbn; repeat split).
  destruct F1 as (P1 & S1 & H1 & M1).
  assert (SM1 : GzBoundS.gz_sum g1 = GzBoundS.gz_sum g) by (unfold GzBoundS.gz_sum; rewrite P1, S1, H1; reflexivity).
  cbv zeta in H.
  set (len := GzWrite_m.zlen str) in *.
  destruct (2147483648 <=? len) eqn:LB.
  - apply GzPutcAddr.sbind_inv_pa in H as (g2 & gh2 & E2 & H). cbv beta in H.
    unfold sret in H. injection H as <- <- _.
    destruct (err_h_some _ _ _ _ _ _ E2) as (P2 & S2 & H2 & M2).
    unfold GzBoundS.gz_lowU, GzBoundS.gz_sum in *. rewrite P2, S2, H2, M2, P1, S1, H1, M1.
    split; [exact LOW| split; [lia| reflexivity]].
  - apply Z.leb_gt in LB.
    apply GzPutcAddr.sbind_inv_pa in H as ([put g2] & gh2 & E2 & H). cbv beta iota in H.
    unfold sret in H. injection H as <- <- _.
    destruct (Z.eq_dec len 0) as [LZ|LZ].
    + rewrite LZ in E2. unfold GzWrite_m.gz_write_m in E2. change (0 =? 0) with true in E2. cbv iota in E2.
      unfold sret in E2. injection E2 as _ <- _.
      unfold GzBoundS.gz_lowU, GzBoundS.gz_sum in *. rewrite P1, S1, H1, M1.
      split; [exact LOW| split; [lia| reflexivity]].
    + assert (IL : GzWriteGrowth.gzwrite_inc len = len)
        by (unfold GzWriteGrowth.gzwrite_inc; rewrite (proj2 (Z.ltb_lt len (2^31))) by lia; reflexivity).
      assert (PB1 : gz_posbound g1)
        by (unfold gz_posbound, GzBoundS.gz_lowU, GzBoundS.gz_sum in *; rewrite P1, S1, H1, off_max_eq; lia).
      destruct (write_step g1 a str len gh1 put g2 gh2 ltac:(subst g1; apply wokw_err_ok; exact WW) ltac:(lia)
                  ltac:(unfold len; lia) BL PB1 ltac:(rewrite H1; exact HU) ltac:(rewrite SM1; lia)
                  ltac:(rewrite SY1; exact SW) E2) as (LOW' & SM' & MW').
      split; [exact LOW'| split; [rewrite IL; lia| rewrite MW', MW; reflexivity]].
Qed.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState StrError GzErrorS GzErrorRun GzBoundS GzRunS
  GzRunFacts GzWrite_m GzWriteRun GzCompRunPf GzWritePf GzWriteRunPf GzFlushM GzCloseRunS GzPut_m GzPutcAddr GzGrowS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
 
 
Lemma grow_refl : forall g, GzGrowS.grow 0 g g.
Proof. intros g L. split; [exact L| lia]. Qed.

Lemma grow_trans : forall b1 b2 g1 g2 g3, GzGrowS.grow b1 g1 g2 -> GzGrowS.grow b2 g2 g3 -> GzGrowS.grow (b1 + b2) g1 g3.
Proof. intros b1 b2 g1 g2 g3 H1 H2 L. destruct (H1 L) as [L2 S2]. destruct (H2 L2) as [L3 S3]. split; [exact L3| lia]. Qed.

Lemma grow_mono : forall b b' g g', b <= b' -> GzGrowS.grow b g g' -> GzGrowS.grow b' g g'.
Proof. intros b b' g g' Hb H L. destruct (H L) as [L' S']. split; [exact L'| lia]. Qed.

Lemma grow_eq : forall g g', gz_pos g' = gz_pos g -> gz_skip g' = gz_skip g -> gz_have g' = gz_have g -> GzGrowS.grow 0 g g'.
Proof.
  intros g g' P K Hv L. unfold GzBoundS.gz_lowU, GzBoundS.gz_sum in *. rewrite P, K, Hv. split; [exact L| lia].
Qed.

Lemma bndU_eq : forall g g', gz_pos g' = gz_pos g -> gz_skip g' = gz_skip g -> gz_have g' = gz_have g ->
  GzBoundS.gz_bndU g -> GzBoundS.gz_bndU g'.
Proof. intros g g' P K Hv B. unfold GzBoundS.gz_bndU, GzBoundS.gz_lowU, GzBoundS.gz_sum in *. rewrite P, K, Hv. exact B. Qed.

 
 
 
Lemma runL_at : forall {A} n j garb (m : GH -> SMG A) own R gh a gh',
  GzRunFacts.gz_runL n j garb m own R -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  m (ZHooksS.hooksS garb) gh = MRet (a, gh') ->
  SysState.sys_wf (ZHooksS.gs_sys gh') /\ exists kept, R a kept.
Proof.
  intros A n j garb m own R gh a gh' H SW E.
  destruct (H gh SW) as (a2 & gh2 & es & E2 & _ & _ & _ & _ & _ & _ & _ & _ & SW2 & HR).
  rewrite E in E2. injection E2 as <- <-. split; [exact SW2| exists (GzRunS.gz_kept own es); exact HR].
Qed.

Lemma runLd_at : forall {A} (n : A -> Z) j garb (m : GH -> SMG A) own R gh a gh',
  GzRunFacts.gz_runLd n j garb m own R -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  m (ZHooksS.hooksS garb) gh = MRet (a, gh') ->
  SysState.sys_wf (ZHooksS.gs_sys gh') /\ exists kept, R a kept.
Proof.
  intros A n j garb m own R gh a gh' H SW E.
  destruct (H gh SW) as (a2 & gh2 & es & E2 & _ & _ & _ & _ & _ & _ & _ & _ & SW2 & HR).
  rewrite E in E2. injection E2 as <- <-. split; [exact SW2| exists (GzRunS.gz_kept own es); exact HR].
Qed.

 
 
 
Lemma entry_wokw : forall g, GzGrowS.gz_entry g -> gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g.
Proof.
  intros g ((ND & MW & S0 & EM) & _) Mw. destruct MW as [[MR _]|[_ W]]; [| exact W].
  exfalso. rewrite Mw in MR. unfold GZ_READ, GZ_WRITE in MR. lia.
Qed.

 
Lemma err_none_step : forall g gh g1 gh1, GzWriteRun.gz_wokw g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  GzErrorS.gz_error_h HK g Z_OK None gh = MRet (g1, gh1) ->
  GzWriteRun.gz_wokw g1 /\ SysState.sys_wf (ZHooksS.gs_sys gh1)
  /\ gz_pos g1 = gz_pos g /\ gz_skip g1 = gz_skip g /\ gz_have g1 = gz_have g.
Proof.
  intros g gh g1 gh1 W SW E.
  destruct (runL_at _ _ _ _ _ _ gh g1 gh1
              (GzErrorRun.gz_error_none_runL ZHooksD.G0 g Z_OK (gz_blks g) (proj1 (proj2 W)) (Permutation_refl _)) SW E)
    as [SW1 [kept [_ E1]]].
  subst g1. split; [apply GzErrorRun.gz_error_m_wokw; exact W|]. split; [exact SW1|].
  split; [reflexivity| split; reflexivity].
Qed.

 
Lemma errm_psh : forall g e m al,
  gz_pos (gz_error_m g e m al) = gz_pos g /\ gz_skip (gz_error_m g e m al) = gz_skip g /\ gz_have (gz_error_m g e m al) = gz_have g.
Proof.
  intros g e m al. unfold gz_error_m.
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x end.
  all: split; [reflexivity| split; reflexivity].
Qed.

Lemma err_grow : forall (G : Type) (hk : ZHooksS.gzhooks G) g e m s g' s',
  GzErrorS.gz_error_h hk g e m s = MRet (g', s') -> GzGrowS.grow 0 g g'.
Proof.
  intros G hk g e m s g' s' H. unfold GzErrorS.gz_error_h in H.
  apply GzPutcAddr.sbind_inv_pa in H as (u & s1 & _ & H). cbv beta in H.
  destruct m as [l|]; [destruct (e =? Z_MEM_ERROR)|].
  - unfold sret in H. injection H as <- _.
    repeat match goal with |- context [match ?x with _ => _ end] => destruct x end.
    all: apply grow_eq; reflexivity.
  - apply GzPutcAddr.sbind_inv_pa in H as (r & s2 & _ & H). cbv beta in H. unfold sret in H. injection H as <- _.
    repeat match goal with |- context [match ?x with _ => _ end] => destruct x end.
    all: apply grow_eq; reflexivity.
  - unfold sret in H. injection H as <- _. apply grow_eq; reflexivity.
Qed.

 
Lemma comp_grow : forall g fl gh r gh', GzWriteRun.gz_wokw g -> 0 <= fl <= 5 -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  GzWrite_m.gz_comp_m HK (GzErrorS.gz_error_h HK) StrError.strerror_m g fl gh = MRet (r, gh') ->
  GzGrowS.grow 0 g (snd r) /\ GzWriteRun.gz_wokw (snd r) /\ SysState.sys_wf (ZHooksS.gs_sys gh').
Proof.
  intros g fl gh r gh' W F SW E.
  destruct (runL_at _ _ _ _ _ _ gh r gh' (GzCompRunPf.gz_comp_run_L_b g fl W F) SW E) as [SW' [kept ((W' & _) & L & S)]].
  split; [intros Lg; split; [exact (L Lg)| lia]| split; [exact W'| exact SW']].
Qed.

 
Lemma zero_grow : forall g gh r gh', GzWriteRun.gz_wokw g -> 0 < gz_skip g -> GzBoundS.gz_bndU g -> gz_u32 (gz_have g) ->
  SysState.sys_wf (ZHooksS.gs_sys gh) ->
  GzWrite_m.gz_zero_m HK (GzErrorS.gz_error_h HK) StrError.strerror_m g gh = MRet (r, gh') ->
  GzGrowS.grow 0 g (snd r) /\ GzWriteRun.gz_wokw (snd r) /\ SysState.sys_wf (ZHooksS.gs_sys gh')
  /\ GzBoundS.gz_bndU (snd r) /\ gz_u32 (gz_have (snd r)).
Proof.
  intros g gh r gh' W K B U SW E.
  destruct (runLd_at _ _ _ _ _ _ gh r gh' (GzCompRunPf.zero_fine_gen g W K) SW E) as [SW' [kept ((W' & _) & HB)]].
  destruct (HB B U) as (B' & U' & S).
  split; [intros _; split; [exact (proj1 B')| lia]| split; [exact W'| split; [exact SW'| split; [exact B'| exact U']]]].
Qed.

 
Lemma write_grow : forall g a src len gh r gh', GzWriteRun.gz_wokw g -> GzBoundS.gz_bndU g -> gz_u32 (gz_have g) ->
  0 <= len < 2 ^ 31 -> (0 < len -> len <= GzWrite_m.zlen src /\ GzWrite_m.byte_list src) ->
  SysState.sys_wf (ZHooksS.gs_sys gh) ->
  GzWrite_m.gz_write_m HK (GzErrorS.gz_error_h HK) StrError.strerror_m g a src len gh = MRet (r, gh') ->
  GzGrowS.grow len g (snd r).
Proof.
  intros g a src len gh r gh' W B U Hl SRC SW E.
  destruct (Z.eq_dec len 0) as [L0|L0].
  - subst len. unfold GzWrite_m.gz_write_m in E. cbn [Z.eqb] in E. unfold sret in E. injection E as <- _. apply grow_refl.
  - destruct (SRC ltac:(lia)) as [SL SB].
    pose proof (GzWritePf.gz_write_run_pb g a src len W ltac:(lia) SL SB) as RS.
    pose proof (proj1 (proj2 (proj2 (proj2 (GzWriteRunPf.gz_write_lfr ZHooksD.G0 g 0 a src len))))) as LF.
    pose proof (GzRunFacts.gz_runL_of_runS_lfr _ _ _ _ _ _ RS LF) as RL.
    destruct (runL_at _ _ _ _ _ _ gh r gh' RL SW E) as [_ [kept (_ & _ & PB & SUM)]].
    destruct B as [Lg Sg].
    assert (PBg : gz_posbound g).
    { unfold gz_posbound, GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_BND, GZ_OFF_MAX in *. split; [exact Lg| lia]. }
    unfold GzBoundS.gz_sum, GzBoundS.GZ_BND in Sg.
    intros _. split.
    + pose proof (PB PBg U ltac:(unfold GZ_OFF_MAX; lia)) as PB'. exact (proj1 PB').
    + pose proof (SUM PBg U) as S'. exact S'.
Qed.

 
 
 
Ltac guard_mode G :=
  first [ apply Bool.orb_false_iff in G as [G _]; apply Bool.negb_false_iff in G; apply Z.eqb_eq in G; exact G
        | apply Bool.negb_false_iff in G; unfold GzPut_m.gz_guard_w in G; apply andb_prop in G as [G _];
          apply Z.eqb_eq in G; exact G ].

Theorem gzflush_grow : GzGrowS.gzflush_grow_stmt.
Proof.
  intros g fl gh r gh' EN B H0 SW E. unfold GzFlushM.gzflush_m in E.
  destruct (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0))) eqn:G.
  - unfold sret in E. injection E as <- _. apply grow_refl.
  - assert (MW : gz_mode g = GZ_WRITE) by guard_mode G.
    pose proof (entry_wokw g EN MW) as W0.
    assert (U0 : gz_u32 (gz_have g)) by (rewrite (H0 MW); unfold gz_u32; lia).
    apply GzPutcAddr.sbind_inv_pa in E as (g1 & gh1 & E1 & E).
    destruct (err_none_step g gh g1 gh1 W0 SW E1) as (W1 & SW1 & P1 & K1 & V1).
    pose proof (grow_eq g g1 P1 K1 V1) as G01.
    assert (B1 : GzBoundS.gz_bndU g1) by exact (bndU_eq g g1 P1 K1 V1 B).
    assert (U1 : gz_u32 (gz_have g1)) by (rewrite V1; exact U0).
    destruct ((fl <? 0) || (GzWrite_m.ZW_FINISH <? fl)) eqn:F.
    + unfold sret in E. injection E as <- _. exact G01.
    + assert (HF : 0 <= fl <= 5).
      { apply Bool.orb_false_iff in F as [F1 F2]. apply Z.ltb_ge in F1. apply Z.ltb_ge in F2.
        unfold GzWrite_m.ZW_FINISH in F2. lia. }
      apply GzPutcAddr.sbind_inv_pa in E as (p & gh2 & E2 & E3).
      destruct (gz_skip g1 =? 0) eqn:SK.
      * unfold sret in E2. injection E2 as <- <-. cbv beta iota in E3. cbn [negb andb] in E3.
        apply GzPutcAddr.sbind_inv_pa in E3 as ([c g3] & gh3 & E4 & E5). unfold sret in E5. injection E5 as <- _.
        destruct (comp_grow g1 fl gh1 (c, g3) gh3 W1 HF SW1 E4) as [G13 _].
        exact (grow_trans 0 0 g g1 g3 G01 G13).
      * assert (KP : 0 < gz_skip g1).
        { destruct W1 as ((_ & _ & _ & _ & S1 & _) & _). apply Z.eqb_neq in SK. lia. }
        destruct (zero_grow g1 gh1 p gh2 W1 KP B1 U1 SW1 E2) as (G12 & W2 & SW2 & _ & _).
        destruct p as [r0 g2]. cbv beta iota in E3. cbn [negb andb] in E3. cbn [snd] in G12, W2.
        destruct (r0 =? -1).
        -- unfold sret in E3. injection E3 as <- _. exact (grow_trans 0 0 g g1 g2 G01 G12).
        -- apply GzPutcAddr.sbind_inv_pa in E3 as ([c g3] & gh3 & E4 & E5). unfold sret in E5. injection E5 as <- _.
           destruct (comp_grow g2 fl gh2 (c, g3) gh3 W2 HF SW2 E4) as [G23 _].
           exact (grow_trans 0 0 g g1 g3 G01 (grow_trans 0 0 g1 g2 g3 G12 G23)).
Qed.

Theorem gzwrite_grow : GzGrowS.gzwrite_grow_stmt.
Proof.
  intros g a src len gh r gh' EN B H0 SW L0 SRC E. unfold GzWrite_m.gzwrite_m in E.
  assert (BD : 0 <= GzGrowS.gzwrite_bound len) by (unfold GzGrowS.gzwrite_bound; destruct (2 ^ 31 <=? len); lia).
  destruct (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0))) eqn:G.
  - unfold sret in E. injection E as <- _. exact (grow_mono 0 _ g g BD (grow_refl g)).
  - assert (MW : gz_mode g = GZ_WRITE) by guard_mode G.
    pose proof (entry_wokw g EN MW) as W0.
    assert (U0 : gz_u32 (gz_have g)) by (rewrite (H0 MW); unfold gz_u32; lia).
    apply GzPutcAddr.sbind_inv_pa in E as (g1 & gh1 & E1 & E).
    destruct (err_none_step g gh g1 gh1 W0 SW E1) as (W1 & SW1 & P1 & K1 & V1).
    pose proof (grow_eq g g1 P1 K1 V1) as G01.
    destruct (2147483648 <=? len) eqn:BIG.
    + apply GzPutcAddr.sbind_inv_pa in E as (g2 & gh2 & E2 & E3). unfold sret in E3. injection E3 as <- _.
      exact (grow_mono 0 _ g g2 BD (grow_trans 0 0 g g1 g2 G01 (err_grow _ _ _ _ _ _ _ _ E2))).
    + apply Z.leb_gt in BIG.
      assert (BL : GzGrowS.gzwrite_bound len = len)
        by (unfold GzGrowS.gzwrite_bound; destruct (Z.leb_spec (2 ^ 31) len); lia).
      rewrite BL. replace len with (0 + len) by lia.
      apply (grow_trans 0 len g g1 (snd r) G01).
      apply (write_grow g1 a src len gh1 r gh' W1 (bndU_eq g g1 P1 K1 V1 B) ltac:(rewrite V1; exact U0) ltac:(lia)); [| exact SW1| exact E].
      intros _. apply SRC. lia.
Qed.

Theorem gzfwrite_grow : GzGrowS.gzfwrite_grow_stmt.
Proof.
  intros g a src size nitems gh r gh' EN B H0 SW Hs Hn DIS SRC E. unfold GzPut_m.gzfwrite_m in E.
  assert (BD : 0 <= GzGrowS.gzfwrite_bound size nitems)
    by (unfold GzGrowS.gzfwrite_bound; destruct (_ || _); nia).
  destruct (negb (GzPut_m.gz_guard_w g)) eqn:G.
  - unfold sret in E. injection E as <- _. exact (grow_mono 0 _ g g BD (grow_refl g)).
  - assert (MW : gz_mode g = GZ_WRITE) by guard_mode G.
    pose proof (entry_wokw g EN MW) as W0.
    assert (U0 : gz_u32 (gz_have g)) by (rewrite (H0 MW); unfold gz_u32; lia).
    apply GzPutcAddr.sbind_inv_pa in E as (g1 & gh1 & E1 & E).
    destruct (err_none_step g gh g1 gh1 W0 SW E1) as (W1 & SW1 & P1 & K1 & V1).
    pose proof (grow_eq g g1 P1 K1 V1) as G01.
    destruct (negb (size =? 0) && (GzPut_m.SIZE_T_MOD <=? size * nitems)) eqn:OV.
    + apply GzPutcAddr.sbind_inv_pa in E as (g2 & gh2 & E2 & E3). unfold sret in E3. injection E3 as <- _.
      exact (grow_mono 0 _ g g2 BD (grow_trans 0 0 g g1 g2 G01 (err_grow _ _ _ _ _ _ _ _ E2))).
    + cbv zeta in E. destruct (size * nitems =? 0) eqn:Z0.
      * unfold sret in E. injection E as <- _. exact (grow_mono 0 _ g g1 BD G01).
      * apply GzPutcAddr.sbind_inv_pa in E as ([put g2] & gh2 & E2 & E3). unfold sret in E3. injection E3 as <- _.
        apply Z.eqb_neq in Z0. apply Bool.andb_false_iff in OV.
        assert (SZ : size <> 0) by (intros S0; subst size; lia).
        assert (LT : size * nitems < 2 ^ 31).
        { destruct OV as [OV|OV]; [apply Bool.negb_false_iff, Z.eqb_eq in OV; contradiction|].
          apply Z.leb_gt in OV. unfold GzPut_m.SIZE_T_MOD in OV. destruct DIS as [D|[D|D]]; [contradiction| lia| exact D]. }
        assert (BL : GzGrowS.gzfwrite_bound size nitems = size * nitems).
        { unfold GzGrowS.gzfwrite_bound. destruct (Z.eqb_spec size 0); [contradiction|]. destruct (Z.leb_spec (2 ^ 64) (size * nitems)); [lia|].
          reflexivity. }
        rewrite BL. replace (size * nitems) with (0 + size * nitems) by lia.
        apply (grow_trans 0 (size * nitems) g g1 g2 G01).
        apply (write_grow g1 a src (size * nitems) gh1 (put, g2) gh2 W1 (bndU_eq g g1 P1 K1 V1 B) ltac:(rewrite V1; exact U0) ltac:(nia));
          [| exact SW1| exact E2].
        intros Hp. apply SRC. lia.
Qed.

Theorem gzputs_grow : GzGrowS.gzputs_grow_stmt.
Proof.
  intros g a str gh r gh' EN B H0 SW BY E. unfold GzPut_m.gzputs_m in E.
  assert (BD : 0 <= Z.of_nat (length str)) by lia.
  destruct (negb (GzPut_m.gz_guard_w g)) eqn:G.
  - unfold sret in E. injection E as <- _. exact (grow_mono 0 _ g g BD (grow_refl g)).
  - assert (MW : gz_mode g = GZ_WRITE) by guard_mode G.
    pose proof (entry_wokw g EN MW) as W0.
    assert (U0 : gz_u32 (gz_have g)) by (rewrite (H0 MW); unfold gz_u32; lia).
    apply GzPutcAddr.sbind_inv_pa in E as (g1 & gh1 & E1 & E).
    destruct (err_none_step g gh g1 gh1 W0 SW E1) as (W1 & SW1 & P1 & K1 & V1).
    pose proof (grow_eq g g1 P1 K1 V1) as G01.
    cbv zeta in E. destruct (2147483648 <=? GzWrite_m.zlen str) eqn:BIG.
    + apply GzPutcAddr.sbind_inv_pa in E as (g2 & gh2 & E2 & E3). unfold sret in E3. injection E3 as <- _.
      exact (grow_mono 0 _ g g2 BD (grow_trans 0 0 g g1 g2 G01 (err_grow _ _ _ _ _ _ _ _ E2))).
    + apply Z.leb_gt in BIG.
      apply GzPutcAddr.sbind_inv_pa in E as ([put g2] & gh2 & E2 & E3). unfold sret in E3. injection E3 as <- _.
      assert (ZL : GzWrite_m.zlen str = Z.of_nat (length str)) by reflexivity.
      rewrite <- ZL. replace (GzWrite_m.zlen str) with (0 + GzWrite_m.zlen str) by lia.
      apply (grow_trans 0 _ g g1 g2 G01).
      apply (write_grow g1 a str (GzWrite_m.zlen str) gh1 (put, g2) gh2 W1 (bndU_eq g g1 P1 K1 V1 B)
               ltac:(rewrite V1; exact U0) ltac:(unfold GzWrite_m.zlen in *; lia)); [| exact SW1| exact E2].
      intros _. split; [lia| exact BY].
Qed.

Theorem gzputc_grow : GzGrowS.gzputc_grow_stmt.
Proof.
  intros g a c gh r gh' EN B H0 SW E. unfold GzPut_m.gzputc_m in E.
  destruct (negb (GzPut_m.gz_guard_w g)) eqn:G.
  - unfold sret in E. injection E as <- _. exact (grow_mono 0 1 g g ltac:(lia) (grow_refl g)).
  - assert (MW : gz_mode g = GZ_WRITE) by guard_mode G.
    pose proof (entry_wokw g EN MW) as W0.
    assert (U0 : gz_u32 (gz_have g)) by (rewrite (H0 MW); unfold gz_u32; lia).
    apply GzPutcAddr.sbind_inv_pa in E as (g1 & gh1 & E1 & E).
    destruct (err_none_step g gh g1 gh1 W0 SW E1) as (W1 & SW1 & P1 & K1 & V1).
    pose proof (grow_eq g g1 P1 K1 V1) as G01.
    assert (B1 : GzBoundS.gz_bndU g1) by exact (bndU_eq g g1 P1 K1 V1 B).
    assert (U1 : gz_u32 (gz_have g1)) by (rewrite V1; exact U0).
    apply GzPutcAddr.sbind_inv_pa in E as ([z g2] & gh2 & E2 & E).
    assert (ST : GzGrowS.grow 0 g1 g2 /\ GzWriteRun.gz_wokw g2 /\ SysState.sys_wf (ZHooksS.gs_sys gh2)
                 /\ GzBoundS.gz_bndU g2 /\ gz_u32 (gz_have g2)).
    { destruct (gz_skip g1 =? 0) eqn:SK.
      - unfold sret in E2. injection E2 as <- <- <-. split; [apply grow_refl|]. split; [exact W1|]. split; [exact SW1|].
        split; [exact B1| exact U1].
      - assert (KP : 0 < gz_skip g1).
        { destruct W1 as ((_ & _ & _ & _ & S1 & _) & _). apply Z.eqb_neq in SK. lia. }
        exact (zero_grow g1 gh1 (z, g2) gh2 W1 KP B1 U1 SW1 E2). }
    destruct ST as (G12 & W2 & SW2 & B2 & U2).
    cbv beta iota in E. destruct (z =? -1).
    + unfold sret in E. injection E as <- _. exact (grow_mono 0 1 g g2 ltac:(lia) (grow_trans 0 0 g g1 g2 G01 G12)).
    + apply GzPutcAddr.sbind_inv_pa in E as ([put g3] & gh3 & E3 & E4). unfold sret in E4. injection E4 as <- _.
      replace 1 with (0 + (0 + 1)) by lia.
      apply (grow_trans 0 (0 + 1) g g1 g3 G01). apply (grow_trans 0 1 g1 g2 g3 G12).
      apply (write_grow g2 a [c mod 256] 1 gh2 (put, g3) gh3 W2 B2 U2 ltac:(lia)); [| exact SW2| exact E3].
      intros _. split; [unfold GzWrite_m.zlen; cbn [length]; lia|]. unfold GzWrite_m.byte_list. constructor; [| constructor].
      pose proof (Z.mod_pos_bound c 256 ltac:(lia)). lia.
Qed.

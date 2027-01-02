(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState StrError GzErrorS GzErrorRun GzRdOpsM GzReadFuel
  GzReadRun GzReadRunPf GzReadRunPd GzReadCP0 GzRdSFuel GzReadSzPf GzReadFuelSPf GzEAKeepLoad GzOpenRunNoWf GzPathS
  GzBytesS GzBytesL GzBytesLC GzBytesLI GzBoundS GzReadCarPf GzReadSysPf GzReadFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A40_bytes.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation hk0 := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation SZ0 := GzReadSzPf.SZ0.
#[local] Abbreviation fj := GzReadFuelSPf.fj.

 
Definition runs {A : Type} (P : A -> ZHooksS.zgS -> Prop) (x : SMG A) (gh : ZHooksS.zgS) : Prop :=
  exists a gh', x gh = MRet (a, gh') /\ P a gh'.

Lemma runs_ret : forall {A} (P : A -> ZHooksS.zgS -> Prop) (a : A) gh, P a gh -> runs P (ZIface.sret a) gh.
Proof. intros A P a gh H. exists a, gh. split; [reflexivity | exact H]. Qed.

Lemma runs_bind : forall {A B} (P1 : A -> ZHooksS.zgS -> Prop) (P : B -> ZHooksS.zgS -> Prop) (m : SMG A) (k : A -> SMG B) gh,
  runs P1 m gh -> (forall a gh1, P1 a gh1 -> runs P (k a) gh1) -> runs P (ZIface.sbind m k) gh.
Proof.
  intros A B P1 P m k gh (a & gh1 & E1 & H1) H2. destruct (H2 a gh1 H1) as (b & gh2 & E2 & H3).
  exists b, gh2. split; [rewrite (GzReadFuelSPf.sbind_ret m k gh a gh1 E1); exact E2 | exact H3].
Qed.

 
 
Definition rd_sys_ok (g : gzst) (gh : ZHooksS.zgS) : Prop :=
  (SysState.desc_of (ZHooksS.gs_sys gh) (gz_fd g) <> None -> SysState.s_size (ZHooksS.gs_sys gh) <= GzReadM.GZ_RD_FILE_MAX)
  /\ SysState.sys_wf (ZHooksS.gs_sys gh).

 
Definition ungetc_hpre (g : gzst) : Prop :=
  GzReadM.gz_rhinv g /\ GzReadRun.gz_rdW g /\ GzReadRun.gz_msgok g /\ (gz_how g = COPY -> gz_avail_in g = 0)
  /\ (gz_how g <> COPY -> gz_eof g <> 0 -> gz_again g = 0 \/ gz_avail_in g = 0)
  /\ (gz_size g = 0 -> gz_how g = LOOK /\ gz_again g = 0).

 
Definition ungetc_post (g' : gzst) : Prop :=
  GzReadM.gz_rhinv g' /\ GzReadRun.gz_rdW g' /\ (gz_how g' = COPY -> gz_avail_in g' = 0)
  /\ (gz_size g' = 0 -> gz_how g' = LOOK /\ gz_again g' = 0).

 
Lemma pp_rhinv_setx : forall g h x p, GzReadM.gz_rhinv g -> 0 <= h ->
  (0 < h -> 0 <= x /\ x + h <= 2 * gz_size g) -> GzReadM.gz_rhinv (gz_set_x h x p g).
Proof.
  intros g h x p H A4 A5.
  destruct H as (H1 & H2 & H3 & _ & _ & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19).
  exact (conj H1 (conj H2 (conj H3 (conj A4 (conj A5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12
           (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 H19)))))))))))))))))).
Qed.

Lemma pp_rhinv_map_out : forall f g, GzReadM.gz_rhinv g ->
  (forall o, Z.of_nat (length o) = 2 * gz_size g -> Z.of_nat (length (f o)) = 2 * gz_size g) ->
  GzReadM.gz_rhinv (GzRdOpsM.gz_map_out f g).
Proof.
  intros f g H HF.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19).
  assert (A3 : (gz_size g = 0 /\ gz_in g = None /\ gz_out (GzRdOpsM.gz_map_out f g) = None)
               \/ (0 < gz_size g /\ exists bi ii bo oo, gz_in g = Some (bi, ii) /\ Z.of_nat (length ii) = gz_size g
                     /\ gz_out (GzRdOpsM.gz_map_out f g) = Some (bo, oo) /\ Z.of_nat (length oo) = 2 * gz_size g)).
  { unfold GzRdOpsM.gz_map_out. cbn [gz_out gz_set_out].
    destruct H3 as [(S0 & I0 & O0) | (SP & bi & ii & bo & oo & I1 & L1 & O1 & L2)].
    - left. rewrite O0. exact (conj S0 (conj I0 eq_refl)).
    - right. split; [exact SP|]. exists bi, ii, bo, (f oo). rewrite O1.
      exact (conj I1 (conj L1 (conj eq_refl (HF oo L2)))). }
  exact (conj H1 (conj H2 (conj A3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12
           (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 H19)))))))))))))))))).
Qed.

Lemma pp_rhinv_past0 : forall g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (gz_set_past 0 g).
Proof.
  intros g R.
  destruct R as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & _ & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19).
  assert (A11 : 0 = 0 \/ 0 = 1) by (left; reflexivity).
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj A11 (conj H12
           (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 H19)))))))))))))))))).
Qed.

Lemma pp_put_len : forall (o : list Z) i c, (i < length o)%nat -> length (firstn i o ++ [c] ++ skipn (S i) o) = length o.
Proof. intros o i c Hi. rewrite !length_app, length_firstn, length_skipn. cbn [length]. lia. Qed.

Lemma pp_rhinv_push_empty : forall g c, GzReadM.gz_rhinv g -> 0 < gz_size g -> GzReadM.gz_rhinv (GzRdOpsM.gz_push_empty c g).
Proof.
  intros g c R SP. unfold GzRdOpsM.gz_push_empty, GzRdOpsM.gz_put_out.
  apply pp_rhinv_past0. apply pp_rhinv_setx; [| lia | cbn; intros _; lia].
  apply pp_rhinv_map_out; [exact R|]. intros o Lo. rewrite pp_put_len; [exact Lo | lia].
Qed.

Lemma pp_rhinv_push : forall g c, GzReadM.gz_rhinv g -> 0 < gz_have g -> 0 < gz_next g ->
  GzReadM.gz_rhinv (GzRdOpsM.gz_push c g).
Proof.
  intros g c R H0 N0. pose proof R as (_ & _ & _ & _ & H5 & _). destruct (H5 H0) as [N1 N2].
  unfold GzRdOpsM.gz_push, GzRdOpsM.gz_put_out.
  apply pp_rhinv_past0. apply pp_rhinv_setx; [| cbn; lia | cbn; intros _; lia].
  apply pp_rhinv_map_out; [exact R|]. intros o Lo. rewrite pp_put_len; [exact Lo | lia].
Qed.

Lemma pp_rhinv_slide : forall g, GzReadM.gz_rhinv g -> 0 < gz_have g < 2 * gz_size g ->
  GzReadM.gz_rhinv (GzRdOpsM.gz_slide g) /\ 0 < gz_next (GzRdOpsM.gz_slide g) /\ 0 < gz_have (GzRdOpsM.gz_slide g).
Proof.
  intros g R Hh. unfold GzRdOpsM.gz_slide. cbv zeta.
  split; [| unfold GzRdOpsM.gz_map_out; cbn; split; lia].
  apply pp_rhinv_setx; [| lia | unfold GzRdOpsM.gz_map_out; cbn; intros _; lia].
  apply pp_rhinv_map_out; [exact R|]. intros o Lo.
  rewrite length_app, !length_firstn. lia.
Qed.

 
Lemma pp_fj_same : forall g g' gh, fj g gh -> GzReadM.gz_rhinv g' ->
  gz_err g' = gz_err g -> gz_msg g' = gz_msg g -> gz_in g' = gz_in g -> gz_strm g' = gz_strm g ->
  gz_how g' = gz_how g -> gz_avail_in g' = gz_avail_in g -> gz_fd g' = gz_fd g -> fj g' gh.
Proof.
  intros g g' gh ((RH & MO) & (WB & WQ & UI) & W & CP & QB) RH' Ee Em Ei Es Eh Ea Ef.
  split; [split; [exact RH' | unfold GzReadRun.gz_msgok; rewrite Ee, Em; exact MO]|].
  split; [unfold GzReadRun.gz_rdW, GzReadRun.gz_rdWB, GzReadRun.gz_wq, GzReadRun.gz_ui in *; rewrite Es, Ei;
          exact (conj WB (conj WQ UI))|].
  split; [exact W|]. split; [unfold GzReadCP0.gz_cp0 in *; rewrite Eh, Ea; exact CP|].
  unfold GzReadFuelSPf.qm in *. rewrite Ef, Ea. exact QB.
Qed.

Lemma pp_sz0_same : forall g g', SZ0 g -> gz_size g' = gz_size g -> gz_how g' = gz_how g -> gz_again g' = gz_again g ->
  SZ0 g'.
Proof. intros g g' S Es Eh Ea Z0. rewrite Es in Z0. rewrite Eh, Ea. exact (S Z0). Qed.



Lemma pp_rhinv_past1 : forall g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (gz_set_past 1 g).
Proof.
  intros g R.
  destruct R as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & _ & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19).
  assert (A11 : 1 = 0 \/ 1 = 1) by (right; reflexivity).
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj A11 (conj H12
           (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 H19)))))))))))))))))).
Qed.

Lemma pp_fj_past1 : forall g gh, fj g gh -> fj (gz_set_past 1 g) gh.
Proof.
  intros g gh J. pose proof J as ((RH & _) & _).
  exact (pp_fj_same g _ gh J (pp_rhinv_past1 g RH) eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
Qed.

Lemma rd1_loop : forall a f acc g gh, fj g gh -> (GzReadM.GZ_RD_FUEL <= f)%nat ->
  runs (fun r gh' => fj (snd r) gh')
    (gz_read_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 a f 1 acc g) gh.
Proof.
  induction a as [|a IH]; intros f acc g gh J LF; cbn [gz_read_loop]; [apply runs_ret; exact J|].
  cbv beta iota zeta.
  pose proof J as ((RH & MO) & RW & W & CP & QB).
  change (Z.min 1 4294967295) with 1.
  destruct (negb (gz_have g =? 0)) eqn:HV.
  -  
    apply negb_true_iff, Z.eqb_neq in HV. pose proof RH as (_ & _ & _ & H4 & _).
    assert (K : Z.min 1 (gz_have g) = 1) by lia. rewrite K.
    change (1 - 1 =? 0) with true. cbn [orb]. apply runs_ret. cbn [snd].
    apply GzReadFuelSPf.xfer_pos_fj. apply GzReadFuelSPf.xfer_fj; [exact J | lia].
  - apply negb_false_iff, Z.eqb_eq in HV.
    destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)) eqn:EE.
    +  
      apply runs_bind with (P1 := fun g1 gh1 => fj g1 gh1); [| intros g1 gh1 J1; apply runs_ret; exact J1].
      destruct ((gz_how g =? GZIP) && (gz_err g =? Z_OK)); [| apply runs_ret; exact J].
      pose proof (GzReadFuelSPf.rhinv_path g RH) as PO.
      pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) (gz_blks g)
                    MO (Permutation.Permutation_refl _)) as RL.
      specialize (RL ltac:(intros s Hs b; injection Hs as <-; apply GzReadRunPf.req_ok_msg;
                             [exact PO | unfold GzReadM.msg_unexpected_eof; cbn; lia])).
      destruct (RL gh W) as (g1 & gh1 & es & E1 & _).
      exists g1, gh1. split; [exact E1|].
      exact (GzReadFuelSPf.gz_error_h_fj g gh ZIface.Z_BUF_ERROR _ g1 gh1 J ltac:(right; left; reflexivity) E1).
    + destruct ((gz_how g =? LOOK) || (1 <? 2 * gz_size g)) eqn:FB.
      *  
        apply runs_bind with (P1 := fun r gh1 => fj (snd r) gh1).
        { destruct (GzReadFuelSPf.fetch_exists f g gh J HV LF) as (r & gh1 & E1).
          exists r, gh1. split; [exact E1 | exact (GzReadFuelSPf.fetch_fj f g gh r gh1 J HV LF E1)]. }
        intros [rc g1] gh1 J1. cbn [snd] in J1. cbv beta iota zeta.
        destruct ((1 =? 0) || ((rc =? -1) && (gz_have g1 =? 0))); [apply runs_ret; exact J1 | exact (IH f acc g1 gh1 J1 LF)].
      * destruct (gz_how g =? COPY) eqn:HC.
        --  
           apply Z.eqb_eq in HC. pose proof (CP HC) as A0.
           pose proof (GzReadFuelSPf.rhinv_path g RH) as PO.
           destruct (GzReadRunPf.gz_load_runL2 ZHooksD.G0 g 1 (gz_blks g) ltac:(lia) MO PO
                       (Permutation.Permutation_refl _) gh W)
             as ([[rc bytes] g1] & gh1 & es & EL & _ & _ & _ & _ & _ & _ & _ & _ & W1 & (_ & MO1 & CE & LB)).
           cbn [fst snd] in MO1, CE, LB.
           destruct (GzReadFuelSPf.gz_load_fl ZHooksD.G0 strerr g 1 gh ((rc, bytes), g1) gh1
                       (GzReadFuelSPf.sysok_of_wf _ W) ltac:(lia) EL) as (_ & _ & LF1 & LB2 & LD).
           cbn [fst snd] in LF1, LB2, LD.
           pose proof (GzReadFacts.gz_load_m_keeps strerr _ _ _ 1 gh rc bytes g1 gh1 EL) as KP.
           assert (RH1 : GzReadM.gz_rhinv g1) by (destruct KP as (_ & _ & _ & _ & _ & _ & K7); exact (K7 RH)).
           pose proof CE as CE0.
           destruct CE as (_ & _ & _ & _ & _ & _ & _ & _ & CA & _ & CH & _ & CW & _).
           assert (QG : GzReadFuelSPf.qm g1 gh1 = GzReadFuelSPf.qm g gh - 2 * Z.of_nat (length bytes))
             by (unfold GzReadFuelSPf.qm; rewrite LD, CA; lia).
           assert (J1 : fj g1 gh1).
           { split; [exact (conj RH1 MO1)|]. split; [exact (GzReadFuelSPf.rdW_core g1 g CE0 RW)|].
             split; [exact W1|]. split; [intros _; rewrite CA; exact A0|].
             pose proof (GzReadFuelSPf.qm_nonneg g gh RH). lia. }
           apply runs_bind with (P1 := fun r gh2 => r = ((rc, bytes), g1) /\ gh2 = gh1).
           { exists ((rc, bytes), g1), gh1. split; [exact EL | split; reflexivity]. }
           intros r gh2 (-> & ->). cbv beta iota zeta.
           destruct ((1 - Z.of_nat (length bytes) =? 0) || (rc =? -1)) eqn:X.
           ++ apply runs_ret. cbn [snd]. exact (GzReadFuelSPf.xfer_pos_fj g1 gh1 _ J1).
           ++ apply orb_false_iff in X as (X1 & _). apply Z.eqb_neq in X1.
              destruct bytes as [|b bs]; [| cbn [length] in LB, X1; lia].
              exact (IH f (acc ++ []) _ gh1 (GzReadFuelSPf.xfer_pos_fj g1 gh1 _ J1) LF).
        --  
           exfalso. apply Z.eqb_neq in HC.
           apply orb_false_iff in FB as (FB1 & FB2). apply Z.eqb_neq in FB1. apply Z.ltb_ge in FB2.
           pose proof RH as (_ & R2 & R3 & _ & _ & _ & _ & _ & _ & _ & _ & R12 & _ & _ & _ & R16 & _).
           assert (S0 : gz_size g = 0) by (destruct R3 as [(S0 & _) | (S1 & _)]; lia).
           destruct R2 as [R2|[R2|R2]]; [contradiction | contradiction |].
           destruct (R12 R2) as (z & st & ES). rewrite (R16 S0) in ES. discriminate ES.
Qed.

 
Lemma rd1_read : forall f sf g gh, fj g gh -> (GzReadM.GZ_RD_FUEL <= f)%nat ->
  runs (fun r gh' => fj (snd r) gh')
    (gz_read_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 f sf f 1 g) gh.
Proof.
  intros f sf g gh J LF. unfold gz_read_m. change (1 =? 0) with false. cbv beta iota zeta.
  apply runs_bind with (P1 := fun r gh0 => fj (snd r) gh0).
  { destruct (gz_skip g =? 0); [apply runs_ret; exact J|].
    unfold gz_skip_m.
    destruct (GzReadFuelSPf.skip_exists sf f g gh J LF) as (r & gh0 & ES).
    exists r, gh0. split; [exact ES | exact (GzReadFuelSPf.skip_post_fj sf f g gh r gh0 J LF ES)]. }
  intros [rc0 g0] gh0 J0. cbn [snd] in J0. cbv beta iota zeta.
  destruct (rc0 =? -1); [apply runs_ret; exact J0|].
  apply runs_bind with (P1 := fun r gh1 => fj (snd r) gh1); [exact (rd1_loop f f [] g0 gh0 J0 LF)|].
  intros [bytes g1] gh1 J1. cbn [snd] in J1. cbv beta iota zeta. apply runs_ret. cbn [snd].
  destruct (negb (1 - Z.of_nat (length bytes) =? 0) && negb (gz_eof g1 =? 0)); [exact (pp_fj_past1 g1 gh1 J1) | exact J1].
Qed.

 
 
Definition getc_hpre (g : gzst) : Prop :=
  GzReadM.gz_rhinv g /\ GzReadRun.gz_rdW g /\ GzReadRun.gz_msgok g /\ (gz_how g = COPY -> gz_avail_in g = 0)
  /\ (gz_how g <> COPY -> gz_eof g <> 0 -> gz_again g = 0 \/ gz_avail_in g = 0).

 
Definition getc_post (g' : gzst) : Prop :=
  GzReadM.gz_rhinv g' /\ GzReadRun.gz_rdW g' /\ (gz_how g' = COPY -> gz_avail_in g' = 0).

 
Lemma pp_out_at_byte : forall g i, GzBytesS.buf_bytes_ok (gz_out g) -> 0 <= GzRdOpsM.gz_out_at g i < 256.
Proof.
  intros g i B. unfold GzRdOpsM.gz_out_at. unfold GzBytesS.buf_bytes_ok in B.
  destruct (gz_out g) as [[b o]|]; [| lia].
  destruct (Nat.lt_ge_cases (Z.to_nat i) (length o)) as [L|L].
  - rewrite Forall_forall in B. apply B. apply nth_In. exact L.
  - rewrite nth_overflow; [lia | exact L].
Qed.

 
Lemma getc_run : forall g f sf gh, (GzReadM.GZ_RD_FUEL <= f)%nat -> getc_hpre g -> rd_sys_ok g gh ->
  runs (fun r gh' => fj (snd r) gh')
    (GzRdOpsM.gzgetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 f sf f g) gh.
Proof.
  intros g f sf gh LF (RH & RW & MO & CP & EA) (F2 & W).
  assert (J : fj g gh) by exact (GzReadFuelSPf.fj_intro g gh (conj RH MO) RW W CP F2).
  unfold GzRdOpsM.gzgetc_m.
  destruct (negb (gz_mode g =? GZ_READ)); [apply runs_ret; exact J|].
  destruct (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)); [apply runs_ret; exact J|].
   
  apply runs_bind with (P1 := fun g1 gh1 => fj g1 gh1).
  { unfold GzRdOpsM.gz_again_clear. destruct (negb (gz_again g =? 0)).
    - destruct (GzReadFuelSPf.err_none_exists g gh ZIface.Z_OK J) as (g1 & gh1 & E1).
      exists g1, gh1. split; [exact E1|].
      exact (GzReadFuelSPf.gz_error_h_fj g gh ZIface.Z_OK None g1 gh1 J ltac:(left; reflexivity) E1).
    - apply runs_ret. exact J. }
  intros g1 gh1 J1.
  pose proof J1 as ((RH1 & _) & _ & _ & _ & _).
  destruct (negb (gz_have g1 =? 0)) eqn:EH.
  -  
    apply negb_true_iff, Z.eqb_neq in EH. pose proof RH1 as (_ & _ & _ & H4 & H5 & _).
    destruct (H5 ltac:(lia)) as [N0 N1].
    apply runs_ret. cbn [snd].
    apply (pp_fj_same g1 _ gh1 J1); [| reflexivity ..].
    unfold GzRdOpsM.gz_take1. apply pp_rhinv_setx; [exact RH1 | lia | intros _; lia].
  -  
    apply runs_bind with (P1 := fun r gh2 => fj (snd r) gh2); [exact (rd1_read f sf g1 gh1 J1 LF)|].
    intros [bytes g2] gh2 J2. cbn [fst snd] in *.
    destruct bytes as [|b t]; apply runs_ret; cbn [snd]; exact J2.
Qed.



Theorem gzgetc_pre : forall g f sf gh, (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
  getc_hpre g -> rd_sys_ok g gh ->
  exists r gh',
    GzRdOpsM.gzgetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 f sf f g gh
      = MRet (r, gh')
    /\ GzRdOpsM.gzgetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr GzReadM.GZ_RD_FUEL) hk0
         GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL g gh = MRet (r, gh')
    /\ getc_post (snd r) /\ SysState.sys_wf (ZHooksS.gs_sys gh').
Proof.
  intros g f sf gh LF LS HP SO.
  pose proof HP as (RH & RW & MO & CP & _). pose proof SO as (F2 & W).
  assert (J : fj g gh) by exact (GzReadFuelSPf.fj_intro g gh (conj RH MO) RW W CP F2).
  destruct (getc_run g f sf gh LF HP SO) as (r & gh' & E & Jr).
  pose proof Jr as ((RHr & _) & RWr & Wr & CPr & _).
  exists r, gh'. split; [exact E|].
  split; [rewrite <- (GzReadFuelSPf.rd_getc_stable f sf g gh J LF LS); exact E|].
  exact (conj (conj RHr (conj RWr CPr)) Wr).
Qed.



Definition QPS (p0 s0 : Z) (g : gzst) : Prop := gz_pos g = p0 /\ gz_skip g = s0.

Lemma qps_error_m : forall p0 s0 g e m a, QPS p0 s0 g -> QPS p0 s0 (gz_error_m g e m a).
Proof. intros p0 s0 g e m a H. unfold gz_error_m. destruct m; [destruct (e =? Z_MEM_ERROR); [|destruct a]|]; exact H. Qed.

Lemma qps_error_h : forall p0 s0 {G} (hk : ZHooksS.gzhooks G) g e m s g' s',
  QPS p0 s0 g -> GzErrorS.gz_error_h hk g e m s = MRet (g', s') -> QPS p0 s0 g'.
Proof.
  intros p0 s0 G hk g e m s g' s' E H. unfold GzErrorS.gz_error_h in H.
  apply GzReadCP0.sbind_mret in H as (u & s1 & _ & H).
  destruct m as [str|].
  - destruct (e =? Z_MEM_ERROR).
    + apply GzReadCP0.sret_mret in H as (-> & _). apply qps_error_m. exact E.
    + apply GzReadCP0.sbind_mret in H as (r & s2 & _ & H). apply GzReadCP0.sret_mret in H as (-> & _).
      apply qps_error_m. exact E.
  - apply GzReadCP0.sret_mret in H as (-> & _). apply qps_error_m. exact E.
Qed.

Section PosFrame.
  Variable strerror_m : Z -> list Z.
  Variables p0 s0 : Z.
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).
  #[local] Abbreviation Q := (QPS p0 s0).

  Lemma qps_load : forall {G} (hk : ZHooksS.gzhooks G) g len s r s',
    Q g -> gz_load_m strerror_m err hk g len s = MRet (r, s') -> Q (snd r).
  Proof.
    intros G hk g len s r s' E H. unfold gz_load_m in H.
    apply GzReadCP0.sbind_mret in H as (u & s1 & _ & H).
    apply GzReadCP0.sbind_mret in H as ([ret bytes] & s2 & _ & H).
    destruct (ret <? 0).
    - apply GzReadCP0.sbind_mret in H as (e & s3 & _ & H).
      destruct (e =? EAGAIN).
      + destruct (negb (length bytes =? 0)%nat).
        * apply GzReadCP0.sret_mret in H as (-> & _). exact E.
        * apply GzReadCP0.sbind_mret in H as (g2 & s4 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & _).
          refine (qps_error_h p0 s0 hk _ _ _ s3 g2 s4 _ E2). exact E.
      + apply GzReadCP0.sbind_mret in H as (g2 & s4 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        refine (qps_error_h p0 s0 hk _ _ _ s3 g2 s4 _ E2). exact E.
    - destruct (ret =? 0); apply GzReadCP0.sret_mret in H as (-> & _); exact E.
  Qed.

  Lemma qps_avail : forall {G} (hk : ZHooksS.gzhooks G) g s r s',
    Q g -> gz_avail_m strerror_m err hk g s = MRet (r, s') -> Q (snd r).
  Proof.
    intros G hk g s r s' E H. unfold gz_avail_m in H.
    destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR))).
    { apply GzReadCP0.sret_mret in H as (-> & _). exact E. }
    destruct (negb (gz_eof g =? 0)).
    { apply GzReadCP0.sret_mret in H as (-> & _). exact E. }
    destruct (gz_in g) as [[bi ii]|].
    2: { apply GzReadCP0.sret_mret in H as (-> & _). exact E. }
    apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & s1 & E1 & H).
    assert (A1 : Q g1).
    { refine (qps_load hk _ _ s _ s1 _ E1). exact E. }
    destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & _); exact A1.
  Qed.

  Lemma qps_inf_reset : forall {G} (hk : ZHooksS.gzhooks G) g s g' s',
    Q g -> gz_inf_reset hk g s = MRet (g', s') -> Q g'.
  Proof.
    intros G hk g s g' s' E H. unfold gz_inf_reset in H.
    destruct (gz_strm g) as [| |z st].
    - apply GzReadCP0.sret_mret in H as (-> & _). exact E.
    - apply GzReadCP0.sret_mret in H as (-> & _). exact E.
    - apply GzReadCP0.sbind_mret in H as ([[st' z'] x] & s1 & _ & H). apply GzReadCP0.sret_mret in H as (-> & _).
      exact E.
  Qed.

  Lemma qps_look_alloc : forall {G} (hk : ZHooksS.gzhooks G) g s r s',
    Q g -> gz_look_alloc err hk g s = MRet (r, s') -> Q (snd r).
  Proof.
    intros G hk g s r s' E H. unfold gz_look_alloc in H.
    destruct (negb (gz_size g =? 0)).
    { apply GzReadCP0.sret_mret in H as (-> & _). exact E. }
    apply GzReadCP0.sbind_mret in H as (ri & s1 & _ & H).
    apply GzReadCP0.sbind_mret in H as (ro & s2 & _ & H).
    destruct ri as [[bi fi]|], ro as [[bo fo]|].
    - apply GzReadCP0.sbind_mret in H as ([ost zr] & s3 & _ & H).
      destruct ost as [st|].
      + apply GzReadCP0.sret_mret in H as (-> & _). exact E.
      + apply GzReadCP0.sbind_mret in H as (u1 & s4 & _ & H). apply GzReadCP0.sbind_mret in H as (u2 & s5 & _ & H).
        apply GzReadCP0.sbind_mret in H as (g2 & s6 & E6 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        refine (qps_error_h p0 s0 hk _ _ _ s5 g2 s6 _ E6). exact E.
    - apply GzReadCP0.sbind_mret in H as (u1 & s4 & _ & H). apply GzReadCP0.sbind_mret in H as (u2 & s5 & _ & H).
      apply GzReadCP0.sbind_mret in H as (g2 & s6 & E6 & H). apply GzReadCP0.sret_mret in H as (-> & _).
      refine (qps_error_h p0 s0 hk _ _ _ s5 g2 s6 _ E6). exact E.
    - apply GzReadCP0.sbind_mret in H as (u1 & s4 & _ & H). apply GzReadCP0.sbind_mret in H as (u2 & s5 & _ & H).
      apply GzReadCP0.sbind_mret in H as (g2 & s6 & E6 & H). apply GzReadCP0.sret_mret in H as (-> & _).
      refine (qps_error_h p0 s0 hk _ _ _ s5 g2 s6 _ E6). exact E.
    - apply GzReadCP0.sbind_mret in H as (u1 & s4 & _ & H). apply GzReadCP0.sbind_mret in H as (u2 & s5 & _ & H).
      apply GzReadCP0.sbind_mret in H as (g2 & s6 & E6 & H). apply GzReadCP0.sret_mret in H as (-> & _).
      refine (qps_error_h p0 s0 hk _ _ _ s5 g2 s6 _ E6). exact E.
  Qed.

  Lemma qps_look : forall {G} (hk : ZHooksS.gzhooks G) g s r s',
    Q g -> gz_look_m strerror_m err hk g s = MRet (r, s') -> Q (snd r).
  Proof.
    intros G hk g s r s' E H. unfold gz_look_m in H.
    apply GzReadCP0.sbind_mret in H as ([ok g1] & s1 & E1 & H).
    pose proof (qps_look_alloc hk g s (ok, g1) s1 E E1) as A1. cbn [snd] in A1.
    destruct (negb ok).
    { apply GzReadCP0.sret_mret in H as (-> & _). exact A1. }
    cbv beta zeta in H.
    destruct ((gz_direct g1 =? -1) || (gz_junk g1 =? 0)).
    - destruct ((gz_junk g1 =? 0) && (gz_avail_in g1 =? 0)).
      + apply GzReadCP0.sbind_mret in H as ([rc g2] & s2 & E2 & H).
        pose proof (qps_avail hk g1 s1 (rc, g2) s2 A1 E2) as A2. cbn [snd] in A2.
        destruct (rc =? -1).
        { apply GzReadCP0.sret_mret in H as (-> & _). exact A2. }
        destruct (gz_avail_in g2 =? 0).
        { apply GzReadCP0.sret_mret in H as (-> & _). exact A2. }
        apply GzReadCP0.sbind_mret in H as (g3 & s3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        exact (qps_inf_reset hk g2 s2 g3 s3 A2 E3).
      + apply GzReadCP0.sbind_mret in H as (g3 & s3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        exact (qps_inf_reset hk g1 s1 g3 s3 A1 E3).
    - apply GzReadCP0.sbind_mret in H as ([rc g2] & s2 & E2 & H).
      pose proof (qps_avail hk g1 s1 (rc, g2) s2 A1 E2) as A2. cbn [snd] in A2.
      destruct (rc =? -1).
      { apply GzReadCP0.sret_mret in H as (-> & _). exact A2. }
      destruct ((gz_avail_in g2 =? 0) || (negb (gz_again g2 =? 0) && (gz_avail_in g2 <? 4))).
      { apply GzReadCP0.sret_mret in H as (-> & _). exact A2. }
      destruct ((3 <? gz_avail_in g2) && gz_magic4 (gz_in_bytes g2)).
      + apply GzReadCP0.sbind_mret in H as (g3 & s3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        exact (qps_inf_reset hk g2 s2 g3 s3 A2 E3).
      + apply GzReadCP0.sret_mret in H as (-> & _). cbn [snd]. destruct (gz_out g2) as [[bo oo]|]; exact A2.
  Qed.

  Lemma qps_decomp_loop : forall {G} (hk : ZHooksS.gzhooks G) fuel had ret acc g s r s',
    Q g -> gz_decomp_loop strerror_m err hk fuel had ret acc g s = MRet (r, s') -> Q (snd r).
  Proof.
    intros G hk fuel. induction fuel as [|f IH]; intros had ret acc g s r s' E H; cbn [gz_decomp_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & _). exact E. }
    apply GzReadCP0.sbind_mret in H as ([rc g1] & s1 & E1 & H).
    assert (A1 : Q g1).
    { destruct (gz_avail_in g =? 0).
      - exact (qps_avail hk g s (rc, g1) s1 E E1).
      - apply GzReadCP0.sret_mret in E1 as (E1 & _). injection E1 as _ ->. exact E. }
    destruct (rc =? -1).
    { apply GzReadCP0.sret_mret in H as (-> & _). exact A1. }
    destruct (gz_avail_in g1 =? 0).
    { apply GzReadCP0.sbind_mret in H as (g2 & s2 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & _).
      destruct (gz_again g1 =? 0).
      - exact (qps_error_h p0 s0 hk g1 _ _ s1 g2 s2 A1 E2).
      - apply GzReadCP0.sret_mret in E2 as (-> & _). exact A1. }
    destruct (gz_strm g1) as [| |z st].
    1, 2: apply GzReadCP0.sret_mret in H as (-> & _); exact A1.
    apply GzReadCP0.sbind_mret in H as ([[[st' zr] hd'] ] & s2 & _ & H).
    cbv zeta in H.
    repeat match goal with
    | H : context [if ?c then _ else _] |- _ => destruct c
    end.
    all: first
      [ apply GzReadCP0.sbind_mret in H as (g3 & s3 & E3 & H); apply GzReadCP0.sret_mret in H as (-> & _);
        refine (qps_error_h p0 s0 hk _ _ _ _ g3 s3 _ E3); exact A1
      | apply GzReadCP0.sret_mret in H as (-> & _); exact A1
      | refine (IH _ _ _ _ s2 _ _ _ H); exact A1 ].
  Qed.

  Lemma qps_decomp : forall {G} (hk : ZHooksS.gzhooks G) fuel g tgt n s r s',
    Q g -> gz_decomp_m strerror_m err hk fuel g tgt n s = MRet (r, s') -> Q (snd r).
  Proof.
    intros G hk fuel g tgt n s r s' E H. unfold gz_decomp_m in H.
    apply GzReadCP0.sbind_mret in H as ([[ret bytes] g1] & s1 & E1 & H).
    pose proof (qps_decomp_loop hk fuel n Z_OK [] g s _ s1 E E1) as A1. cbn [snd] in A1.
    cbv zeta in H.
    destruct (ret =? ZIface.Z_STREAM_END); apply GzReadCP0.sret_mret in H as (-> & _); cbn [snd];
      destruct tgt; try destruct (gz_out g1) as [[bo oo]|]; exact A1.
  Qed.

  Lemma qps_fetch_loop : forall {G} (hk : ZHooksS.gzhooks G) df fuel g s r s',
    Q g -> gz_fetch_loop strerror_m err (@GzReadFuel.rd_look strerror_m) (@GzReadFuel.rd_decomp strerror_m df) hk fuel g s
           = MRet (r, s') -> Q (snd r).
  Proof.
    intros G hk df fuel. induction fuel as [|f IH]; intros g s r s' E H; cbn [gz_fetch_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & _). exact E. }
    destruct (gz_how g =? LOOK).
    - apply GzReadCP0.sbind_mret in H as ([rc g1] & s1 & E1 & H).
      pose proof (qps_look hk g s (rc, g1) s1 E E1) as A1. cbn [snd] in A1.
      destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact A1|].
      destruct (gz_how g1 =? LOOK); [apply GzReadCP0.sret_mret in H as (-> & _); exact A1|].
      destruct ((gz_have g1 =? 0) && ((gz_eof g1 =? 0) || (0 <? gz_avail_in g1))).
      + exact (IH g1 s1 r s' A1 H).
      + apply GzReadCP0.sret_mret in H as (-> & _); exact A1.
    - destruct (gz_how g =? COPY).
      + destruct (gz_out g) as [[bo oo]|].
        * apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & s1 & E1 & H).
          assert (A1 : Q g1) by (refine (qps_load hk _ _ s _ s1 _ E1); exact E).
          destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & _); exact A1.
        * apply GzReadCP0.sret_mret in H as (-> & _). exact E.
      + destruct (gz_how g =? GZIP).
        * apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & s1 & E1 & H).
          pose proof (qps_decomp hk df g GzToOut (2 * gz_size g) s _ s1 E E1) as A1. cbn [snd] in A1.
          destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact A1|].
          destruct ((gz_have g1 =? 0) && ((gz_eof g1 =? 0) || (0 <? gz_avail_in g1))).
          -- exact (IH g1 s1 r s' A1 H).
          -- apply GzReadCP0.sret_mret in H as (-> & _); exact A1.
        * apply GzReadCP0.sbind_mret in H as (g1 & s1 & E1 & H). apply GzReadCP0.sret_mret in H as (-> & _).
          exact (qps_error_h p0 s0 hk g _ _ s g1 s1 E E1).
  Qed.

  Lemma qps_fetch_m : forall {G} (hk : ZHooksS.gzhooks G) df fuel g s r s',
    Q g -> gz_fetch_m strerror_m err (@GzReadFuel.rd_look strerror_m) (@GzReadFuel.rd_decomp strerror_m df) hk fuel g s
           = MRet (r, s') -> Q (snd r).
  Proof.
    intros G hk df fuel g s r s' E H. unfold gz_fetch_m in H.
    destruct (gz_serious g && (gz_again g =? 0)).
    - apply GzReadCP0.sret_mret in H as (-> & _). exact E.
    - exact (qps_fetch_loop hk df fuel g s r s' E H).
  Qed.
End PosFrame.

 
Lemma pp_s64_id : forall x, - 2 ^ 63 <= x < 2 ^ 63 -> SysState.s64 x = x.
Proof.
  intros x R. unfold SysState.s64, SysState.m64. cbv zeta.
  destruct (Z_le_gt_dec 0 x) as [P|N].
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec x (2 ^ 63)); lia.
  - rewrite <- (Z.mod_unique_pos x (2 ^ 64) (-1) (x + 2 ^ 64)) by lia.
    destruct (Z.ltb_spec (x + 2 ^ 64) (2 ^ 63)); lia.
Qed.

Definition PT (B : Z) (g : gzst) : Prop := 0 <= gz_skip g /\ 0 <= gz_pos g + gz_have g /\ gz_pos g + gz_skip g <= B.

 
Lemma pp_have_le : forall g, GzReadM.gz_rhinv g -> 0 <= gz_have g <= 2 * 65536.
Proof.
  intros g R. pose proof R as (_ & _ & _ & H4 & H5 & _ & _ & _ & _ & _ & _ & _ & _ & _ & H15 & _).
  destruct (Z.eq_dec (gz_have g) 0) as [E|E]; [lia|]. destruct (H5 ltac:(lia)) as [N0 N1]. lia.
Qed.

Lemma ps_skip_loop : forall B a f g gh r gh', B <= 2 ^ 62 -> fj g gh -> (GzReadM.GZ_RD_FUEL <= f)%nat -> PT B g ->
  gz_skip_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 a f g gh = MRet (r, gh') ->
  PT B (snd r).
Proof.
  intros B a. induction a as [|a IH]; intros f g gh r gh' HB J LF P H; cbn [gz_skip_loop] in H.
  { apply GzReadCP0.sret_mret in H as (-> & _). exact P. }
  cbv beta iota zeta in H.
  pose proof J as ((RH & _) & _ & _ & _ & _). pose proof (pp_have_le g RH) as HL.
  destruct (negb (gz_have g =? 0)) eqn:HV.
  - apply negb_true_iff, Z.eqb_neq in HV. assert (HP : 0 < gz_have g) by lia.
    pose proof (GzReadFuelSPf.skip_have_fj g gh J HP) as J1.
    assert (P1 : PT B (GzReadM.gz_skip_have_m g)).
    { destruct P as (S0 & L0 & B0).
      unfold PT, GzReadM.gz_skip_have_m, GzReadM.gz_set_xfer. cbn.
      rewrite pp_s64_id; [lia|]. split; lia. }
    destruct (gz_skip (GzReadM.gz_skip_have_m g) =? 0);
      [apply GzReadCP0.sret_mret in H as (-> & _); exact P1 | exact (IH f _ gh r gh' HB J1 LF P1 H)].
  - apply negb_false_iff, Z.eqb_eq in HV.
    destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)).
    + apply GzReadCP0.sbind_mret in H as (g1 & gh1 & E1 & H). apply GzReadCP0.sret_mret in H as (-> & _).
      assert (F : gz_pos g1 = gz_pos g /\ gz_skip g1 = gz_skip g /\ gz_have g1 = gz_have g).
      { destruct ((gz_how g =? GZIP) && (gz_err g =? Z_OK)).
        - destruct (GzReadFuelSPf.gz_error_h_shape _ g _ _ gh g1 gh1 E1) as (a0 & ->).
          destruct a0; (split; [reflexivity | split; reflexivity]).
        - apply GzReadCP0.sret_mret in E1 as (-> & _). split; [reflexivity | split; reflexivity]. }
      destruct F as (Fp & Fs & Fh). destruct P as (S0 & L0 & B0).
      unfold PT. cbn. rewrite Fp, Fh. split; [lia | split; lia].
    + apply GzReadCP0.sbind_mret in H as ([rc g1] & gh1 & E1 & H). cbv beta iota in H.
      pose proof (GzReadFuelSPf.fetch_fj f g gh (rc, g1) gh1 J HV LF E1) as J1. cbn [snd] in J1.
      destruct (qps_fetch_m strerr (gz_pos g) (gz_skip g) hk0 f f g gh (rc, g1) gh1 (conj eq_refl eq_refl) E1)
        as (Fp & Fs). cbn [snd] in Fp, Fs.
      pose proof J1 as ((RH1 & _) & _ & _ & _ & _). pose proof (pp_have_le g1 RH1) as HL1.
      assert (P1 : PT B g1).
      { destruct P as (S0 & L0 & B0). unfold PT. rewrite Fp, Fs. split; [lia | split; lia]. }
      destruct ((rc =? -1) && (gz_have g1 =? 0)); [apply GzReadCP0.sret_mret in H as (-> & _); exact P1|].
      destruct (gz_skip g1 =? 0); [apply GzReadCP0.sret_mret in H as (-> & _); exact P1 | exact (IH f g1 gh1 r gh' HB J1 LF P1 H)].
Qed.
Lemma ungetc_run : forall g c f sf gh, (GzReadM.GZ_RD_FUEL <= f)%nat -> ungetc_hpre g -> rd_sys_ok g gh ->
  runs (fun r gh' => fj (snd r) gh' /\ SZ0 (snd r) /\ (0 <= fst r -> 0 < gz_have (snd r))
                     /\ (GzBoundS.gz_bndU g -> PT (gz_pos g + gz_skip g) (snd r)))
    (GzRdOpsM.gzungetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 sf f c g) gh.
Proof.
  intros g c f sf gh LF (RH & RW & MO & CP & EA & SZ) (F2 & W).
  assert (J : fj g gh) by exact (GzReadFuelSPf.fj_intro g gh (conj RH MO) RW W CP F2).
  set (B0 := gz_pos g + gz_skip g).
  assert (PT0 : GzBoundS.gz_bndU g -> PT B0 g).
  { intros ((S0 & L0) & _). unfold PT, B0. split; [exact S0 | split; [exact L0 | lia]]. }
  assert (HB0 : GzBoundS.gz_bndU g -> B0 <= 2 ^ 62).
  { intros ((S0 & L0) & SU). unfold GzBoundS.gz_sum, GzBoundS.GZ_BND in SU. pose proof (pp_have_le g RH). unfold B0. lia. }
  unfold GzRdOpsM.gzungetc_m.
  destruct (negb (gz_mode g =? GZ_READ)).
  { apply runs_ret. cbn [fst snd]. split; [exact J|]. split; [exact SZ | split; [lia | exact PT0]]. }
   
  apply runs_bind with (P1 := fun g1 gh1 => fj g1 gh1 /\ SZ0 g1 /\ (gz_size g1 = 0 -> GzReadM.gz_serious g1 = true)
                                            /\ (GzBoundS.gz_bndU g -> PT B0 g1)).
  { destruct ((gz_how g =? LOOK) && (gz_have g =? 0)) eqn:LH.
    - apply andb_prop in LH as (HL & H0). apply Z.eqb_eq in HL, H0.
      destruct (GzReadRunPd.gz_look_runW g (conj (conj RH H0) MO) RW gh W)
        as ([rc g1] & gh1 & es & E1 & _ & _ & _ & _ & _ & _ & _ & _ & W1 & ((RHE1 & _ & _) & RW1)).
      pose proof (eq_trans (eq_refl (GzReadFuel.rd_look strerr hk0 g gh)) E1) as E.
      exists g1, gh1. split; [rewrite (GzReadFuelSPf.sbind_ret _ _ gh _ _ E); reflexivity|].
      assert (NC : gz_how g <> COPY) by (rewrite HL; exact (fun X => GzReadCP0.copy_not_look (eq_sym X))).
      pose proof (GzReadCP0.gz_look_cp0 strerr hk0 g gh (rc, g1) gh1 NC E) as CP1. cbn [snd] in CP1.
      destruct (GzReadFuelSPf.look_exit ZHooksD.G0 g gh (rc, g1) gh1 RH W E) as (LQ & _). cbn [snd] in LQ.
      pose proof J as (_ & _ & _ & _ & QB).
      destruct (GzReadSzPf.look_sz ZHooksD.G0 g SZ (GzReadSzPf.rhinv_want g RH) gh (rc, g1) gh1 E) as ((SZ1 & _) & SE1).
      cbn [snd] in SZ1, SE1.
      destruct (qps_look strerr (gz_pos g) (gz_skip g) hk0 g gh (rc, g1) gh1 (conj eq_refl eq_refl) E) as (Fp & Fs).
      cbn [snd] in Fp, Fs.
      pose proof RHE1 as (RH1' & _). pose proof (pp_have_le g1 RH1') as HL1.
      split; [| split; [exact SZ1 | split; [exact SE1|]]].
      + split; [exact RHE1|]. split; [exact RW1|]. split; [exact W1|]. split; [exact CP1 | lia].
      + intros BU. destruct (PT0 BU) as (S0 & L0 & B1). unfold PT. rewrite Fp, Fs. split; [lia | split; lia].
    - exists g, gh. split; [reflexivity|]. split; [exact J|]. split; [exact SZ|].
      split; [| exact PT0].
      intros S0. exfalso. destruct (SZ S0) as [HL _].
      pose proof RH as (_ & _ & _ & H4 & H5 & _).
      apply andb_false_iff in LH as [LH|LH].
      + rewrite HL, Z.eqb_refl in LH. discriminate LH.
      + apply Z.eqb_neq in LH. destruct (H5 ltac:(lia)) as [N0 N1]. lia. }
  intros g1 gh1 (J1 & SZ1 & SE1 & PT1).
  pose proof J1 as ((RH1 & MO1) & RW1 & W1 & CP1 & _).
  destruct (GzReadM.gz_serious g1 && (gz_again g1 =? 0) && (gz_size g1 =? 0)) eqn:EC.
  { apply runs_ret. cbn [fst snd]. split; [exact J1|]. split; [exact SZ1 | split; [lia | exact PT1]]. }
  assert (SP1 : 0 < gz_size g1).
  { pose proof RH1 as (_ & _ & H3 & _). destruct H3 as [(S0 & _) | (SP & _)]; [| exact SP].
    exfalso. destruct (SZ1 S0) as [_ A0]. rewrite (SE1 S0), A0, S0 in EC. cbn in EC. discriminate EC. }
   
  apply runs_bind with (P1 := fun g2 gh2 => fj g2 gh2 /\ SZ0 g2 /\ 0 < gz_size g2 /\ (GzBoundS.gz_bndU g -> PT B0 g2)).
  { unfold GzRdOpsM.gz_again_clear. destruct (negb (gz_again g1 =? 0)).
    - destruct (GzReadFuelSPf.err_none_exists g1 gh1 ZIface.Z_OK J1) as (g2 & gh2 & E2).
      exists g2, gh2. split; [exact E2|].
      pose proof (GzReadFuelSPf.gz_error_h_fj g1 gh1 ZIface.Z_OK None g2 gh2 J1 ltac:(left; reflexivity) E2) as J2.
      destruct (GzReadFuelSPf.gz_error_h_shape _ g1 ZIface.Z_OK None gh1 g2 gh2 E2) as (a & ->).
      split; [exact J2|]. split; [exact SZ1 | split; [exact SP1 | exact PT1]].
    - exists g1, gh1. split; [reflexivity|]. exact (conj J1 (conj SZ1 (conj SP1 PT1))). }
  intros g2 gh2 (J2 & SZ2 & SP2 & PT2).
  pose proof J2 as ((RH2 & _) & _ & _ & _ & _).
   
  apply runs_bind with (P1 := fun r gh3 => fj (snd r) gh3 /\ SZ0 (snd r) /\ 0 < gz_size (snd r)
                                           /\ (GzBoundS.gz_bndU g -> PT B0 (snd r))).
  { destruct (negb (gz_skip g2 =? 0)).
    - destruct (GzReadFuelSPf.skip_exists sf f g2 gh2 J2 LF) as (r & gh3 & E3).
      exists r, gh3. split; [exact E3|].
      pose proof (GzReadFuelSPf.skip_post_fj sf f g2 gh2 r gh3 J2 LF E3) as J3.
      destruct (GzReadSzPf.skip_sz ZHooksD.G0 f sf f g2 SZ2 (GzReadSzPf.rhinv_want g2 RH2) gh2 r gh3 E3)
        as (SZ3 & _ & P3).
      split; [exact J3|]. split; [exact SZ3|]. split; [exact (P3 SP2)|].
      intros BU. exact (ps_skip_loop B0 sf f g2 gh2 r gh3 (HB0 BU) J2 LF (PT2 BU) E3).
    - exists (0, g2), gh2. split; [reflexivity|]. exact (conj J2 (conj SZ2 (conj SP2 PT2))). }
  intros [rs g3] gh3 (J3 & SZ3 & SP3 & PT3). cbn [fst snd] in *. cbv beta iota zeta.
  pose proof J3 as ((RH3 & MO3) & RW3 & W3 & CP3 & _).
  pose proof (pp_have_le g3 RH3) as HL3.
  destruct (rs =? -1).
  { apply runs_ret. cbn [fst snd]. split; [exact J3|]. split; [exact SZ3 | split; [lia | exact PT3]]. }
  destruct (c <? 0) eqn:CN.
  { apply runs_ret. cbn [fst snd]. split; [exact J3|]. split; [exact SZ3 | split; [lia | exact PT3]]. }
  pose proof RH3 as (_ & _ & _ & H43 & H53 & _).
  destruct (gz_have g3 =? 0) eqn:EH.
  { apply Z.eqb_eq in EH. apply runs_ret. cbn [fst snd].
    split; [apply (pp_fj_same g3 _ gh3 J3 (pp_rhinv_push_empty g3 c RH3 SP3)); reflexivity|].
    split; [apply (pp_sz0_same g3); [exact SZ3 | reflexivity ..]|].
    split; [intros _; cbn; lia|].
    intros BU. destruct (PT3 BU) as (S3 & L3 & B3). pose proof (HB0 BU) as HB.
    unfold PT, GzRdOpsM.gz_push_empty. cbn. rewrite pp_s64_id; [lia|]. split; lia. }
  apply Z.eqb_neq in EH.
  destruct (gz_have g3 =? 2 * gz_size g3) eqn:EF.
  - destruct (GzReadM.gz_serious g3).
    { apply runs_ret. cbn [fst snd]. split; [exact J3|]. split; [exact SZ3 | split; [lia | exact PT3]]. }
     
    pose proof (GzReadFuelSPf.rhinv_path g3 RH3) as PO.
    pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g3 ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room) (gz_blks g3)
                  MO3 (Permutation.Permutation_refl _)) as RL.
    specialize (RL ltac:(intros s Hs b; injection Hs as <-; apply GzReadRunPf.req_ok_msg;
                           [exact PO | unfold GzRdOpsM.msg_ungetc_room; cbn; lia])).
    destruct (RL gh3 W3) as (g4 & gh4 & es & E4 & _).
    apply runs_bind with (P1 := fun g4 gh4 => fj g4 gh4 /\ SZ0 g4 /\ (GzBoundS.gz_bndU g -> PT B0 g4)).
    + exists g4, gh4. split; [exact E4|].
      split; [exact (GzReadFuelSPf.gz_error_h_fj g3 gh3 ZIface.Z_DATA_ERROR _ g4 gh4 J3 ltac:(right; right; right; right; left; reflexivity) E4)|].
      destruct (GzReadFuelSPf.gz_error_h_shape _ g3 ZIface.Z_DATA_ERROR _ gh3 g4 gh4 E4) as (a & ->).
      destruct a; (split; [exact SZ3 | exact PT3]).
    + intros g5 gh5 (J5 & SZ5 & PT5). apply runs_ret. cbn [fst snd].
      split; [exact J5|]. split; [exact SZ5 | split; [lia | exact PT5]].
  - apply Z.eqb_neq in EF. destruct (H53 ltac:(lia)) as [N0 N1].
    apply runs_ret. cbn [fst snd].
    destruct (gz_next g3 =? 0) eqn:EN.
    + apply Z.eqb_eq in EN.
      destruct (pp_rhinv_slide g3 RH3 ltac:(lia)) as (RHs & Ns & Hs).
      split; [apply (pp_fj_same g3 _ gh3 J3 (pp_rhinv_push _ c RHs Hs Ns)); reflexivity|].
      split; [apply (pp_sz0_same g3); [exact SZ3 | reflexivity ..]|].
      split; [intros _; cbn; lia|].
      intros BU. destruct (PT3 BU) as (S3 & L3 & B3). pose proof (HB0 BU) as HB.
      unfold PT, GzRdOpsM.gz_push, GzRdOpsM.gz_slide. cbn. rewrite pp_s64_id; [lia|]. split; lia.
    + apply Z.eqb_neq in EN.
      split; [apply (pp_fj_same g3 _ gh3 J3 (pp_rhinv_push g3 c RH3 ltac:(lia) ltac:(lia))); reflexivity|].
      split; [apply (pp_sz0_same g3); [exact SZ3 | reflexivity ..]|].
      split; [intros _; cbn; lia|].
      intros BU. destruct (PT3 BU) as (S3 & L3 & B3). pose proof (HB0 BU) as HB.
      unfold PT, GzRdOpsM.gz_push. cbn. rewrite pp_s64_id; [lia|]. split; lia.
Qed.

 
Theorem gzungetc_posbound : forall g c f sf gh r gh', (GzReadM.GZ_RD_FUEL <= f)%nat -> ungetc_hpre g -> rd_sys_ok g gh ->
  GzBoundS.gz_bndU g ->
  GzRdOpsM.gzungetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 sf f c g gh
    = MRet (r, gh') ->
  gz_posbound (snd r).
Proof.
  intros g c f sf gh r gh' LF HP SO BU E.
  destruct (ungetc_run g c f sf gh LF HP SO) as (r0 & gh0 & E0 & (Jr & _ & _ & PTr)).
  rewrite E in E0. injection E0 as <- <-.
  pose proof Jr as ((RHr & _) & _ & _ & _ & _). pose proof (pp_have_le (snd r) RHr) as HL.
  destruct (PTr BU) as (S1 & L1 & B1).
  destruct BU as ((S0 & L0) & SU). unfold GzBoundS.gz_sum, GzBoundS.GZ_BND in SU.
  pose proof HP as (RH & _). pose proof (pp_have_le g RH) as HL0.
  unfold gz_posbound, GZ_OFF_MAX. split; [split; lia | lia].
Qed.

 
Theorem gzungetc_pre : forall g c f sf gh, -2147483648 <= c < 2147483648 ->
  (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat -> ungetc_hpre g -> rd_sys_ok g gh ->
  exists r gh',
    GzRdOpsM.gzungetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 sf f c g gh
      = MRet (r, gh')
    /\ GzRdOpsM.gzungetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr GzReadM.GZ_RD_FUEL) hk0
         (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL c g gh = MRet (r, gh')
    /\ ungetc_post (snd r) /\ SysState.sys_wf (ZHooksS.gs_sys gh').
Proof.
  intros g c f sf gh _ LF LS HP SO.
  pose proof HP as (RH & RW & MO & CP & _). pose proof SO as (F2 & W).
  assert (J : fj g gh) by exact (GzReadFuelSPf.fj_intro g gh (conj RH MO) RW W CP F2).
  destruct (ungetc_run g c f sf gh LF HP SO) as (r & gh' & E & (Jr & SZr & _)).
  pose proof Jr as ((RHr & _) & RWr & Wr & CPr & _).
  exists r, gh'. split; [exact E|]. split; [| exact (conj (conj RHr (conj RWr (conj CPr SZr))) Wr)].
  rewrite <- (GzReadFuelSPf.rd_ungetc_stable f sf c g gh J LF LS). exact E.
Qed.

 
 
Lemma ungetc_hpre_opened : forall mode gm self pblk path fd st,
  gz_mode_of mode = Some gm -> gm_mode gm = GZ_READ -> Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
  ungetc_hpre (gz_opened self pblk path gm fd st).
Proof.
  intros mode gm self pblk path fd st E R HP.
  assert (M : gz_mode (gz_opened self pblk path gm fd st) = GZ_READ).
  { unfold gz_opened. cbv zeta. rewrite R, Z.eqb_refl. reflexivity. }
  destruct (GzOpenRunNoWf.gz_opened_ok mode gm self pblk path fd st E HP) as ([(_ & RH) | (WM & _)] & _ & _).
  2: { rewrite M in WM. unfold GZ_READ, GZ_WRITE in WM. discriminate WM. }
  split; [exact RH|].
  split.
  { unfold GzReadRun.gz_rdW, GzReadRun.gz_rdWB, GzReadRun.gz_wq, GzReadRun.gz_ui, gz_opened. cbn.
    split; [split; [intros z st0 Hs; discriminate Hs | exact I]|]. split; intros z st0 Hs; discriminate Hs. }
  split; [unfold GzReadRun.gz_msgok, gz_opened; cbn; intros _; reflexivity|].
  split; [exact (GzReadCP0.gz_opened_cp0 self pblk path gm fd st)|].
  split; [unfold gz_opened; cbn; intros _ F; exfalso; apply F; reflexivity|].
  unfold gz_opened. cbv zeta. rewrite R, Z.eqb_refl. cbn. intros _. split; reflexivity.
Qed.



Lemma ungetc_keeps_hpre : forall g c f sf gh r gh', (GzReadM.GZ_RD_FUEL <= f)%nat -> ungetc_hpre g -> rd_sys_ok g gh ->
  GzRdOpsM.gzungetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 sf f c g gh
    = MRet (r, gh') ->
  ungetc_hpre (snd r) /\ (0 <= fst r -> 0 < gz_have (snd r)).
Proof.
  intros g c f sf gh r gh' LF HP SO E.
  pose proof HP as (_ & _ & _ & _ & EA & _).
  destruct (ungetc_run g c f sf gh LF HP SO) as (r0 & gh0 & E0 & (Jr & SZr & HV & _)).
  rewrite E in E0. injection E0 as <- <-.
  pose proof Jr as ((RHr & MOr) & RWr & _ & CPr & _).
  pose proof (GzEAKeepLoad.gzungetc_m_ear (gz_mode (snd r)) strerr f hk0 sf f c g gh r gh' (fun _ => EA) E eq_refl) as EAr.
  split; [| exact HV].
  exact (conj RHr (conj RWr (conj MOr (conj CPr (conj EAr SZr))))).
Qed.



#[local] Abbreviation RBc := (GzBytesL.RB GzBytesLC.WBc).

Lemma pp_cb_ungetc_room : Forall (fun c => 0 < c < 256) GzRdOpsM.msg_ungetc_room.
Proof. unfold GzRdOpsM.msg_ungetc_room. repeat constructor; lia. Qed.

Lemma pp_gbo_look : forall g, RBc g ->
  GzBytesL.sm_postI GzBytesLC.Ib (fun r => RBc (snd r)) (GzReadM.gz_look_m strerr gzerr hk0 g).
Proof.
  exact (GzBytesLC.gbo_gz_look_m_hooksS GzReadCarPf.gz_init2_wb GzReadRunPf.gz_init2_zrng GzReadSysPf.gz_init2_sys
           GzReadCarPf.gz_resetH_wb GzReadRunPf.gz_resetH_zrng GzReadSysPf.gz_resetH_sys GzReadCarPf.gz_inflate_hm_wb_zc
           GzReadCarPf.gz_inflate_hm_olen GzReadCarPf.gz_inflate_hm_zrng GzReadSysPf.gz_inflate_hm_sys ZHooksD.G0
           GzBytesL.G0_bytes).
Qed.

Lemma pp_gbo_fetch : forall f fuel g, RBc g ->
  GzBytesL.sm_postI GzBytesLC.Ib (fun r => RBc (snd r))
    (gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 fuel g).
Proof.
  intros f fuel g H.
  exact (GzBytesLI.gbo_gz_fetch_m_hooksS GzReadCarPf.gz_init2_wb GzReadRunPf.gz_init2_zrng GzReadSysPf.gz_init2_sys
           GzReadCarPf.gz_resetH_wb GzReadRunPf.gz_resetH_zrng GzReadSysPf.gz_resetH_sys GzReadCarPf.gz_inflate_hm_wb_zc
           GzReadCarPf.gz_inflate_hm_olen GzReadCarPf.gz_inflate_hm_zrng GzReadSysPf.gz_inflate_hm_sys ZHooksD.G0
           GzBytesL.G0_bytes f fuel g H).
Qed.

Lemma pp_gbo_error : forall g err msg, RBc g -> (forall s, msg = Some s -> Forall (fun c => 0 < c < 256) s) ->
  GzBytesL.sm_postI GzBytesLC.Ib RBc (GzErrorS.gz_error_h hk0 g err msg).
Proof.
  intros g err msg H HM. apply GzBytesL.rb_gz_error_h;
    [ intros ?; apply (GzBytesL.hooksS_free_keep (fun s => Forall (fun c => 0 <= c < 256) (SysState.s_bytes s)))
    | intros ?; apply (GzBytesL.hooksS_malloc_keep (fun s => Forall (fun c => 0 <= c < 256) (SysState.s_bytes s)))
    | exact H | exact HM ].
Qed.

Lemma pp_gbo_skip_loop : forall fuel f g, RBc g ->
  GzBytesL.sm_postI GzBytesLC.Ib (fun r => RBc (snd r))
    (gz_skip_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 fuel f g).
Proof.
  induction fuel as [|a IH]; intros f g H; cbn [gz_skip_loop]; [apply GzBytesL.sm_postI_ret; exact H|].
  cbv zeta.
  destruct (negb (gz_have g =? 0)).
  - assert (H1 : RBc (GzReadM.gz_skip_have_m g)) by exact H.
    destruct (gz_skip (GzReadM.gz_skip_have_m g) =? 0); [apply GzBytesL.sm_postI_ret; exact H1 | exact (IH f _ H1)].
  - destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)).
    + eapply GzBytesL.sm_postI_bindQ with (Q := RBc).
      { destruct ((gz_how g =? GZIP) && (gz_err g =? Z_OK)).
        - apply pp_gbo_error; [exact H | intros s E; injection E as <-; exact GzBytesL.cb_msg_unexpected_eof].
        - apply GzBytesL.sm_postI_ret. exact H. }
      intros g1 H1. apply GzBytesL.sm_postI_ret. cbn [snd]. exact H1.
    + eapply GzBytesL.sm_postI_bindQ with (Q := fun r => RBc (snd r)); [apply pp_gbo_fetch; exact H|].
      intros [rc g1] H1. cbn [snd] in H1. cbv beta iota.
      destruct ((rc =? -1) && (gz_have g1 =? 0)); [apply GzBytesL.sm_postI_ret; exact H1|].
      destruct (gz_skip g1 =? 0); [apply GzBytesL.sm_postI_ret; exact H1 | exact (IH f g1 H1)].
Qed.

Lemma pp_gbo_ungetc : forall c f sf g, RBc g ->
  GzBytesL.sm_postI GzBytesLC.Ib (fun r => RBc (snd r))
    (GzRdOpsM.gzungetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 sf f c g).
Proof.
  intros c f sf g H. unfold GzRdOpsM.gzungetc_m.
  destruct (negb (gz_mode g =? GZ_READ)); [apply GzBytesL.sm_postI_ret; exact H|].
  eapply GzBytesL.sm_postI_bindQ with (Q := RBc).
  { destruct ((gz_how g =? LOOK) && (gz_have g =? 0)).
    - eapply GzBytesL.sm_postI_bindQ; [apply pp_gbo_look; exact H|]. intros r Hr. apply GzBytesL.sm_postI_ret. exact Hr.
    - apply GzBytesL.sm_postI_ret. exact H. }
  intros g1 H1.
  destruct (GzReadM.gz_serious g1 && (gz_again g1 =? 0) && (gz_size g1 =? 0)); [apply GzBytesL.sm_postI_ret; exact H1|].
  eapply GzBytesL.sm_postI_bindQ with (Q := RBc).
  { unfold GzRdOpsM.gz_again_clear. destruct (negb (gz_again g1 =? 0)).
    - apply pp_gbo_error; [exact H1 | intros s E; discriminate E].
    - apply GzBytesL.sm_postI_ret. exact H1. }
  intros g2 H2.
  eapply GzBytesL.sm_postI_bindQ with (Q := fun r => RBc (snd r)).
  { destruct (negb (gz_skip g2 =? 0)); [apply pp_gbo_skip_loop; exact H2 | apply GzBytesL.sm_postI_ret; exact H2]. }
  intros [rs g3] H3. cbn [snd] in H3. cbv beta iota zeta. cbn [fst snd].
  destruct (rs =? -1); [apply GzBytesL.sm_postI_ret; exact H3|].
  destruct (c <? 0); [apply GzBytesL.sm_postI_ret; exact H3|].
  destruct H3 as [B3 S3].
  destruct (gz_have g3 =? 0).
  { apply GzBytesL.sm_postI_ret. cbn [snd]. split; [exact (GzBytesL.gbo_gz_push_empty c g3 B3)|].
    refine (GzBytesL.sb_eq _ _ _ _ _ _ _ S3); reflexivity. }
  destruct (gz_have g3 =? 2 * gz_size g3).
  - destruct (GzReadM.gz_serious g3); [apply GzBytesL.sm_postI_ret; exact (conj B3 S3)|].
    eapply GzBytesL.sm_postI_bindQ with (Q := RBc).
    + apply pp_gbo_error; [exact (conj B3 S3) | intros s E; injection E as <-; exact pp_cb_ungetc_room].
    + intros g4 H4. apply GzBytesL.sm_postI_ret. exact H4.
  - apply GzBytesL.sm_postI_ret. cbn [snd].
    destruct (gz_next g3 =? 0).
    + split; [exact (GzBytesL.gbo_gz_push c _ (GzBytesL.gbo_gz_slide g3 B3))|].
      refine (GzBytesL.sb_eq _ _ _ _ _ _ _ S3); reflexivity.
    + split; [exact (GzBytesL.gbo_gz_push c g3 B3)|].
      refine (GzBytesL.sb_eq _ _ _ _ _ _ _ S3); reflexivity.
Qed.



Theorem gzungetc_bytes : forall g c f sf gh r gh', ungetc_hpre g -> rd_sys_ok g gh -> gz_bytes_ok g ->
  GzRdOpsM.gzungetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 sf f c g gh
    = MRet (r, gh') ->
  gz_bytes_ok (snd r).
Proof.
  intros g c f sf gh r gh' (RH & (WB & _ & _) & _) (_ & W) BO E.
  assert (H : RBc g).
  { split; [exact BO|]. split.
    - intros z st Es. exact (proj1 WB z st Es).
    - pose proof RH as (_ & _ & H3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HW & HS & _).
      unfold GzBytesL.BND, GzBytesL.inlen_ok. split; [pose proof (pp_have_le g RH); lia|]. split; [lia|].
      destruct H3 as [(_ & I0 & _) | (_ & bi & ii & bo & oo & I1 & L1 & _)]; [rewrite I0; exact I | rewrite I1; lia]. }
  destruct (pp_gbo_ungetc c f sf g H gh r gh' (GzBytesL.sys_wf_s_bytes _ W) E) as ((Br & _) & _). exact Br.
Qed.



Lemma pp_rbc_entry : forall g, GzReadM.gz_rhinv g -> GzReadRun.gz_rdW g -> gz_bytes_ok g -> RBc g.
Proof.
  intros g RH (WB & _ & _) BO.
  split; [exact BO|]. split.
  - intros z st Es. exact (proj1 WB z st Es).
  - pose proof RH as (_ & _ & H3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HW & HS & _).
    unfold GzBytesL.BND, GzBytesL.inlen_ok. split; [pose proof (pp_have_le g RH); lia|]. split; [lia|].
    destruct H3 as [(_ & I0 & _) | (_ & bi & ii & bo & oo & I1 & L1 & _)]; [rewrite I0; exact I | rewrite I1; lia].
Qed.

Lemma pp_gbo_getc : forall f sf g, RBc g ->
  GzBytesL.sm_postI GzBytesLC.Ib (fun r => -1 <= fst r <= 255 /\ RBc (snd r))
    (GzRdOpsM.gzgetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 f sf f g).
Proof.
  intros f sf g H. unfold GzRdOpsM.gzgetc_m.
  destruct (negb (gz_mode g =? GZ_READ)); [apply GzBytesL.sm_postI_ret; split; [cbn; lia | exact H]|].
  destruct (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0));
    [apply GzBytesL.sm_postI_ret; split; [cbn; lia | exact H]|].
  eapply GzBytesL.sm_postI_bindQ with (Q := RBc).
  { unfold GzRdOpsM.gz_again_clear. destruct (negb (gz_again g =? 0)).
    - apply pp_gbo_error; [exact H | intros s E; discriminate E].
    - apply GzBytesL.sm_postI_ret. exact H. }
  intros g1 [B1 S1].
  destruct (negb (gz_have g1 =? 0)).
  - apply GzBytesL.sm_postI_ret. cbn [fst snd]. split.
    + pose proof (pp_out_at_byte g1 (gz_next g1) (GzBytesS.gz_bytes_ok_out g1 B1)). lia.
    + split; [exact (GzBytesL.gbo_gz_take1 g1 B1)|].
      refine (GzBytesL.sb_eq _ _ _ _ _ _ _ S1); reflexivity.
  - eapply GzBytesL.sm_postI_bindQ; [exact (S_A40_bytes.read40 f f sf f 1 g1 (conj B1 S1))|].
    intros [bytes g2] [HB H2]. cbn [fst snd] in HB, H2.
    destruct bytes as [|b t]; apply GzBytesL.sm_postI_ret; cbn [fst snd]; (split; [| exact H2]); [lia|].
    inversion HB as [|x l Hb _]; subst. lia.
Qed.



Theorem gzgetc_bytes : forall g f sf gh r gh', getc_hpre g -> rd_sys_ok g gh -> gz_bytes_ok g ->
  GzRdOpsM.gzgetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 f sf f g gh
    = MRet (r, gh') ->
  -1 <= fst r <= 255 /\ gz_bytes_ok (snd r).
Proof.
  intros g f sf gh r gh' (RH & RW & _) (_ & W) BO E.
  destruct (pp_gbo_getc f sf g (pp_rbc_entry g RH RW BO) gh r gh' (GzBytesL.sys_wf_s_bytes _ W) E) as ((B & Br & _) & _).
  exact (conj B Br).
Qed.

 
 
Lemma getc_hpre_opened : forall mode gm self pblk path fd st,
  gz_mode_of mode = Some gm -> gm_mode gm = GZ_READ -> Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
  getc_hpre (gz_opened self pblk path gm fd st).
Proof.
  intros mode gm self pblk path fd st E R HP.
  destruct (ungetc_hpre_opened mode gm self pblk path fd st E R HP) as (RH & RW & MO & CP & EA & _).
  exact (conj RH (conj RW (conj MO (conj CP EA)))).
Qed.

 
Lemma getc_keeps_hpre : forall g f sf gh r gh', (GzReadM.GZ_RD_FUEL <= f)%nat -> getc_hpre g -> rd_sys_ok g gh ->
  GzRdOpsM.gzgetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 f sf f g gh
    = MRet (r, gh') ->
  getc_hpre (snd r).
Proof.
  intros g f sf gh r gh' LF HP SO E.
  pose proof HP as (_ & _ & _ & _ & EA).
  destruct (getc_run g f sf gh LF HP SO) as (r0 & gh0 & E0 & Jr).
  rewrite E in E0. injection E0 as <- <-.
  pose proof Jr as ((RHr & MOr) & RWr & _ & CPr & _).
  pose proof (GzEAKeepLoad.gzgetc_m_ear (gz_mode (snd r)) strerr f hk0 f sf f g gh r gh' (fun _ => EA) E eq_refl) as EAr.
  exact (conj RHr (conj RWr (conj MOr (conj CPr EAr)))).
Qed.

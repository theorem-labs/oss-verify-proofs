(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState DeflateGz GzHeader RefDeflateRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzRunFacts GzErrorRun StrError GzWriteRun
  GzWriteRunPf GzWokC GzDeflDrain GzCompRunPf GzWritePf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DeflMuL2C DeflMuFuelC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzCompRunCPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunCDr GzDeflDrainBlk.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
Ltac code_nz := let H := fresh in intro H; vm_compute in H; discriminate H.

Lemma fl_blk : 0 <= Z_BLOCK <= 5.
Proof. cbv [Z_BLOCK]. lia. Qed.

 
 

Definition eqna (a b : gzst) : Prop := gz_set_next 0 (gz_set_again 0 a) = gz_set_next 0 (gz_set_again 0 b).

Lemma eqna_trans : forall a b c, eqna a b -> eqna b c -> eqna a c.
Proof. unfold eqna. intros a b c E1 E2. rewrite E1. exact E2. Qed.

Lemma ao_comm_na : forall s x,
  gz_set_next 0 (gz_set_again 0 (gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out s x))))
  = gz_set_next_out (GpBuf 0) (gz_set_avail_out s (gz_set_next 0 (gz_set_again 0 x))).
Proof. intros s x. destruct x. reflexivity. Qed.

Lemma eqna_ao : forall a b, eqna a b -> eqna (ao_fix a) (ao_fix b).
Proof.
  unfold eqna. intros a b E.
  assert (AO : gz_avail_out a = gz_avail_out b).
  { change (gz_avail_out (gz_set_next 0 (gz_set_again 0 a)) = gz_avail_out (gz_set_next 0 (gz_set_again 0 b))).
    rewrite E. reflexivity. }
  assert (SZ : gz_size a = gz_size b).
  { change (gz_size (gz_set_next 0 (gz_set_again 0 a)) = gz_size (gz_set_next 0 (gz_set_again 0 b))).
    rewrite E. reflexivity. }
  unfold ao_fix. rewrite AO. destruct (gz_avail_out b =? 0); [|exact E].
  rewrite SZ, !ao_comm_na, E. reflexivity.
Qed.

 
Lemma wo_ao_eqna : forall g g1, wo_rel g g1 -> eqna (ao_fix g1) (ao_fix g).
Proof.
  intros g g1 [->|(nx & -> & _)]; [exact eq_refl|].
  unfold eqna, ao_fix.
  change (gz_avail_out (gz_set_next nx (gz_set_again 0 g))) with (gz_avail_out g).
  change (gz_size (gz_set_next nx (gz_set_again 0 g))) with (gz_size g).
  destruct (gz_avail_out g =? 0); destruct g; reflexivity.
Qed.

 
Lemma defl_step_next : forall h ext fl g' e rc made, defl_step h ext fl = (g', e, rc, made) ->
  defl_step (gz_set_next 0 h) ext fl = (gz_set_next 0 g', e, rc, made).
Proof.
  intros h ext fl g' e rc made ED. unfold defl_step in *.
  change (gz_strm (gz_set_next 0 h)) with (gz_strm h).
  change (in_src (gz_set_next 0 h) ext) with (in_src h ext).
  change (gz_avail_out (gz_set_next 0 h)) with (gz_avail_out h).
  destruct (gz_strm h) as [|z ds|z st].
  1,3: injection ED as <- <- <- <-; reflexivity.
  destruct (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src h ext) (gz_avail_out h) z) fl) as [ds' zr].
  unfold in_adv in *. cbv beta iota zeta in ED |- *.
  injection ED as <- <- <- <-.
  destruct h. reflexivity.
Qed.

 
Lemma eqna_step_x : forall a b ext fl ga ea rca ma gb eb rcb mb, eqna a b ->
  defl_step a ext fl = (ga, ea, rca, ma) -> defl_step b ext fl = (gb, eb, rcb, mb) ->
  eqna ga gb /\ ea = eb /\ rca = rcb /\ ma = mb.
Proof.
  intros a b ext fl ga ea rca ma gb eb rcb mb E EA EB.
  apply GzCompRunPf.defl_step_again in EA. apply defl_step_next in EA.
  apply GzCompRunPf.defl_step_again in EB. apply defl_step_next in EB.
  unfold eqna in E.
  assert (H : (gz_set_next 0 (gz_set_again 0 ga), ea, rca, ma) = (gz_set_next 0 (gz_set_again 0 gb), eb, rcb, mb))
    by (rewrite <- EA, <- EB, E; reflexivity).
  split; [exact (f_equal (fun t => fst (fst (fst t))) H)|].
  split; [exact (f_equal (fun t => snd (fst (fst t))) H)|].
  split; [exact (f_equal (fun t => snd (fst t)) H) | exact (f_equal snd H)].
Qed.

 
 

 
Lemma ds_drain_b : forall g g' ext' rc made, wokBw g -> gz_size g <> 0 -> 0 < gz_avail_out g ->
  defl_step g [] Z_BLOCK = (g', ext', rc, made) -> rc <> ZW_STREAM_ERROR -> made = 0 -> gz_avail_in g' = 0.
Proof.
  intros g g' ext' rc made WW NZ AO ED RC MD.
  pose proof WW as (W & XA & XB & XC).
  unfold defl_step in ED. destruct (gz_strm g) as [|z ds|z st] eqn:ES.
  1,3: injection ED as _ _ E3 _; exfalso; exact (RC (eq_sym E3)).
  destruct (XB z ds eq_refl) as (CK & DV).
  pose proof W as (MD0 & W1 & W2 & DR & SK & AG & RS & FN & Z0 & ZN).
  destruct (ZN NZ) as (SZ & (bi & bs & EI & LI & BI) & INC & D1 & D0).
  assert (DZ : gz_direct g = 0)
    by (destruct DR as [DR|DR]; [exact DR | destruct (D1 DR) as (_ & E2); try rewrite ES in E2; discriminate E2]).
  destruct (D0 DZ) as (bo & os & z0 & ds0 & q & EO & LO & BO & ES0 & GH0 & EW & EL & HD & ENO & N0 & NQ & QS & AOq).
  try rewrite ES in ES0. injection ES0 as E1 E2. subst z0 ds0.
  assert (ZC : RefDeflateRel.zcall_ok (mkZCall (in_src g []) (gz_avail_out g) z)) by exact (gz_dinv_call_B g z ds W ES DV).
  assert (LIN : ZIface.zlength (in_src g []) = gz_avail_in g).
  { destruct (wok_in g W) as (I1 & _).
    destruct (I1 NZ) as [(A0 & _)|(q' & ENI & Q0 & AP & QA)].
    - unfold in_src, zfirst. rewrite A0. destruct (gz_next_in g); reflexivity.
    - unfold in_src. rewrite ENI, EI. cbn [buf_bytes]. unfold zfirst, zskip, ZIface.zlength.
      rewrite length_firstn, length_skipn. unfold zlen in LI. clear - LI Q0 AP QA. lia. }
  assert (DRN : zr_rc (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g []) (gz_avail_out g) z)
                              Z_BLOCK)) <> ZW_STREAM_ERROR ->
                ZIface.zlength (zr_output (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds
                                                 (mkZCall (in_src g []) (gz_avail_out g) z) Z_BLOCK))) = 0 ->
                zr_consumed (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g []) (gz_avail_out g) z)
                                    Z_BLOCK)) = ZIface.zlength (in_src g []))
    by exact (GzDeflDrainBlk.deflate_gm_blk_drain z ds (in_src g []) (gz_avail_out g) DV GH0 ZC AO).
  destruct (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g []) (gz_avail_out g) z) Z_BLOCK)
    as [ds' zr] eqn:EG.
  cbn [snd] in DRN.
  unfold in_adv in ED. cbv beta iota zeta in ED.
  injection ED as Eg _ Erc Emd.
  assert (Eai : gz_avail_in g' = gz_avail_in g - zr_consumed zr) by (rewrite <- Eg; reflexivity).
  rewrite Eai. rewrite DRN; [rewrite LIN; lia | |].
  - intros E. apply RC. rewrite <- Erc. exact E.
  - change (zlen (zr_output zr) = 0). rewrite Emd. exact MD.
Qed.



Lemma dloop_drain_b : forall fuel g gn ret own, wokBw g -> gz_size g <> 0 -> gz_direct g = 0 ->
  eqna g gn -> DeflMuL2C.fl_endsx Z_BLOCK fuel gn [] = true ->
  GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => dloop hk fuel g [] Z_BLOCK ret) own
    (fun r kept => kept = own /\ snd r = [] /\ dl_rel g (snd (fst r))
                   /\ (fst (fst r) = CoOk -> gz_avail_in (snd (fst r)) = 0)).
Proof.
  intros fuel. induction fuel as [|f IH]; intros g gn ret own WW NZ DZ EQ NF.
  - discriminate NF.
  - cbn [dloop].
    assert (BL : byte_list (buf_bytes (gz_out g))).
    { pose proof (proj1 WW) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZN).
      destruct (ZN NZ) as (_ & _ & _ & _ & D0). destruct (D0 DZ) as (bo & os & _ & _ & _ & EO & _ & BO & _).
      rewrite EO. exact BO. }
    assert (WO : GzRunFacts.gz_runL 0 0 ZHooksD.G0
                   (fun hk => wr_out hk (S (Z.to_nat (ptr_off (gz_next_out g) - gz_next g))) g) own
                   (fun og kept => kept = own /\ wo_rel g (snd og) /\ eqna (ao_fix (snd og)) (ao_fix g))).
    { eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | | apply wr_out_runL; exact BL].
      intros og kept (-> & WR). split; [reflexivity|]. split; [exact WR | apply wo_ao_eqna; exact WR]. }
    eapply bind00 with (R1 := fun og kept => kept = own /\ wo_rel g (snd og) /\ eqna (ao_fix (snd og)) (ao_fix g)).
    { destruct (gz_avail_out g =? 0); cbn [orb]; [exact WO|].
      replace (Z_BLOCK =? ZW_NO_FLUSH) with false by reflexivity.
      replace (Z_BLOCK =? ZW_FINISH) with false by reflexivity.
      cbn [negb andb orb]. exact WO. }
    intros [ok g1] kept (-> & WR & EA). cbn [snd] in WR, EA. cbv beta iota.
    pose proof (wo_keep g g1 WW WR) as D1.
    destruct ok; cbn [negb].
    2: { apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity|]. split; [reflexivity|].
         split; [exact D1 | intros E; discriminate E]. }
    change (if gz_avail_out g1 =? 0 then gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size g1) g1))
            else g1) with (ao_fix g1).
    pose proof (dl_trans _ _ _ D1 (ao_keep g1 (proj1 D1))) as D2.
    destruct (GzCompRunCDr.dl_size_dir g (ao_fix g1) D2) as (S2 & R2).
    assert (NZ2 : gz_size (ao_fix g1) <> 0) by (rewrite S2; exact NZ).
    assert (AO2 : 0 < gz_avail_out (ao_fix g1)).
    { destruct (GzCompRunCDr.dl_size_dir g g1 D1) as (S1 & R1).
      apply GzCompRunCDr.ao_fix_pos; [exact (proj1 (proj1 D1)) | rewrite S1; exact NZ | rewrite R1; exact DZ]. }
    destruct (defl_step (ao_fix g1) [] Z_BLOCK) as [[[g3 ext3] rc] made] eqn:ED.
    destruct (ds_keep (ao_fix g1) Z_BLOCK g3 ext3 rc made (proj1 D2) fl_blk ED) as (D3 & ->).
    pose proof (dl_trans _ _ _ D2 D3) as D4.
    assert (EA2 : eqna (ao_fix g1) (DeflMuL2C.rs_out gn)) by exact (eqna_trans _ _ _ EA (eqna_ao g gn EQ)).
    rewrite DeflMuL2C.fl_endsx_S in NF.
    destruct (defl_step (DeflMuL2C.rs_out gn) [] Z_BLOCK) as [[[gn3 en3] rcn] maden] eqn:EDn.
    destruct (eqna_step_x _ _ _ _ _ _ _ _ _ _ _ _ EA2 ED EDn) as (EQ3 & <- & <- & <-).
    cbv beta iota in NF.
    destruct (rc =? ZW_STREAM_ERROR) eqn:RC.
    { apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact D4 | intros E; discriminate E]. }
    destruct (made =? 0) eqn:MD.
    { apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact D4|]. intros _. cbn [fst snd].
      apply (ds_drain_b (ao_fix g1) g3 [] rc made (proj1 D2) NZ2 AO2 ED); [apply Z.eqb_neq; exact RC | apply Z.eqb_eq; exact MD]. }
    cbn [orb] in NF.
    destruct (GzCompRunCDr.dl_size_dir g g3 D4) as (S4 & R4).
    eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | |
      apply (IH g3 gn3 rc own (proj1 D4)); [rewrite S4; exact NZ | rewrite R4; exact DZ | exact EQ3 | exact NF]].
    intros a k (E1 & E2 & D5 & DR). split; [exact E1|]. split; [exact E2|]. split; [exact (dl_trans _ _ _ D4 D5) | exact DR].
Qed.

 
Lemma fuelB_b : DeflMuFuelC.DLOOP_FUEL_C -> forall g, wokBw g -> 8 <= gz_size g -> gz_direct g = 0 ->
  DeflMuL2C.fl_endsx Z_BLOCK (dfuel g) g [] = true.
Proof.
  intros FU g (W & X) S8 DZ.
  assert (NZ : gz_size g <> 0) by lia.
  pose proof W as (_ & W1 & W2 & _ & _ & _ & _ & _ & _ & ZN).
  destruct (ZN NZ) as (SZ & (bi & bs & EI & LI & BI) & HP & _ & _).
  assert (HQ : exists q, gz_next_in g = GpBuf q /\ 0 <= q /\ q + gz_avail_in g <= 2 * gz_want g).
  { destruct HP as [(A0 & q & EN & Q)|(q & EN & Q0 & AP & QA)].
    - exists q. rewrite A0. split; [exact EN | lia].
    - exists q. split; [exact EN | lia]. }
  destruct HQ as (q & EN & Q0 & QA).
  pose proof (wok_avail_nn g W) as AN.
  apply (FU g [] Z_BLOCK).
  - split; [exact (wokc_of_wokB g W) | exact X].
  - exact S8.
  - exact DZ.
  - exact fl_blk.
  - lia.
  - unfold in_src. rewrite EN, EI. cbn [buf_bytes]. unfold zfirst, zskip.
    rewrite length_firstn, length_skipn. unfold zlen in LI. lia.
  - unfold in_src. rewrite EN, EI. cbn [buf_bytes]. unfold zfirst, zskip.
    apply Forall_firstn_c, Forall_skipn_c. exact BI.
Qed.

 
Lemma tail_drain_b : DeflMuFuelC.DLOOP_FUEL_C -> forall g own, wokBw g -> 8 <= gz_size g -> gz_direct g = 0 ->
  Permutation (gz_blks g) own ->
  GzRunFacts.gz_runLd ntk 1 ZHooksD.G0
    (fun hk => gz_comp_tail hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] Z_BLOCK) own (GzCompRunCDr.dre g own).
Proof.
  intros FU g own WW S8 DZ P. pose proof (fuelB_b FU) as NFF. unfold gz_comp_tail.
  destruct (negb (gz_reset g =? 0) && (gz_avail_in g =? 0) && (Z_BLOCK =? ZW_NO_FLUSH)) eqn:EB.
  { exfalso. apply andb_prop in EB as (_ & EB). vm_compute in EB. discriminate EB. }
  cbv zeta.
  assert (D0 : dl_rel g (if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g))).
  { destruct (gz_reset g =? 0); [apply dl_refl; exact WW|].
    pose proof (rs_keep g WW) as R1. exact (dl_trans _ _ _ R1 (dl_reset 0 _ (or_introl eq_refl) (proj1 R1))). }
  revert D0. generalize (if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g)). intros g0 D0.
  destruct (GzCompRunCDr.dl_size_dir g g0 D0) as (S0 & R0).
  assert (S80 : 8 <= gz_size g0) by (rewrite S0; exact S8).
  assert (NZ0 : gz_size g0 <> 0) by lia.
  assert (DZ0 : gz_direct g0 = 0) by (rewrite R0; exact DZ).
  eapply (runLd_bind_gen (fun _ => 0) 0 (fun _ b => ntk b) (fun _ => 1) (fun _ => 0) ntk 1);
    [intros; cbv beta; lia | lia | intros; cbv beta; lia
    | apply GzRunFacts.gz_runLd_of_runL;
      apply (dloop_drain_b (dfuel g0) g0 g0 Z_OK own (proj1 D0) NZ0 DZ0 eq_refl (NFF g0 (proj1 D0) S80 DZ0)) |].
  intros [[co g1] ext1] kept (-> & E1 & D1 & DR). cbn [snd fst] in E1, D1, DR. subst ext1.
  split; [cbv beta; lia|].
  pose proof (dl_trans _ _ _ D0 D1) as D2.
  cbv beta iota.
  destruct co as [|rt|].
  - apply runLd_ret; [apply ntk_nn | lia |].
    replace (Z_BLOCK =? ZW_FINISH) with false by reflexivity.
    destruct D2 as (W3 & B3 & C3). cbn [fst snd].
    split; [|split; [intros _; exact (DR eq_refl) | intros E; discriminate E]].
    split; [exact W3|]. split; [rewrite B3; exact P|]. split; [exact C3|]. split; [reflexivity|]. left; split; reflexivity.
  - eapply runLd_weaken_rel with (n := fun _ => 1) (j := 1); [lia | | ].
    2: { apply GzRunFacts.gz_runLd_of_runL.
         eapply (GzWriteRunPf.gz_runL_bindN 0 0 1 1) with (R1 := fun _ kept => kept = own);
           [lia | lia | lia | apply GzRunFacts.gz_runL_errno; intros; reflexivity |].
         intros e kept ->. cbv zeta.
         apply (GzCompRunCDr.err_ret_runL_e g);
           [apply dl_if_fin, dl_if_again; exact D2 | exact P | apply strerror_len | s32_const | code_nz]. }
    intros r k' H. apply GzCompRunCDr.dre_of_err. exact H.
  - eapply runLd_weaken_rel with (n := fun _ => 1) (j := 1); [lia | | ].
    2: { apply GzRunFacts.gz_runLd_of_runL.
         apply (GzCompRunCDr.err_ret_runL_e g); [exact D2 | exact P | exact msg_corrupt_len | s32_const | code_nz]. }
    intros r k' H. apply GzCompRunCDr.dre_of_err. exact H.
Qed.

Lemma comp_k_drain_b : DeflMuFuelC.DLOOP_FUEL_C -> forall g own, wokBw g -> 8 <= gz_size g ->
  Permutation (gz_blks g) own ->
  GzRunFacts.gz_runLd ntk 1 ZHooksD.G0
    (fun hk => comp_k hk (GzErrorS.gz_error_h hk) StrError.strerror_m [] Z_BLOCK (0, g)) own (GzCompRunCDr.dre g own).
Proof.
  intros NFF g own WW S8 P. assert (NZ : gz_size g <> 0) by lia. unfold comp_k. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv iota.
  destruct (negb (gz_direct g =? 0)) eqn:DN.
  - eapply (runLd_bind_gen (fun _ => 0) 0 (fun _ b => ntk b) (fun _ => 1) (fun _ => 0) ntk 1);
      [intros; cbv beta; lia | lia | intros; cbv beta; lia
      | apply GzRunFacts.gz_runLd_of_runL; apply GzCompRunCDr.wr_direct_drain;
        [exact WW | pose proof (wok_avail_nn g (proj1 WW)); lia] |].
    intros [[ok g1] ext1] kept (-> & E1 & D1 & DR). cbn [fst snd] in E1, D1, DR. subst ext1. split; [cbv beta; lia|].
    cbv beta iota. destruct ok.
    + apply runLd_ret; [apply ntk_nn | lia |]. destruct D1 as (W1 & B1 & C1). cbn [fst snd].
      split; [|split; [intros _; exact (DR eq_refl) | intros E; discriminate E]].
      split; [exact W1|]. split; [rewrite B1; exact P|]. split; [exact C1|]. split; [reflexivity|]. left; split; reflexivity.
    + eapply runLd_weaken_rel with (n := fun _ => 1) (j := 1); [lia | | ].
      2: { apply GzRunFacts.gz_runLd_of_runL.
           eapply (GzWriteRunPf.gz_runL_bindN 1 1 0 0); [lia | lia | lia | apply (GzCompRunCDr.werr_runL_e g g1 own D1 P) |].
           intros g2 kept2 H. apply GzCompRunCDr.ret_err_e. exact H. }
      intros r k' H. apply GzCompRunCDr.dre_of_err. exact H.
  - apply negb_false_iff, Z.eqb_eq in DN.
    destruct (gz_finish g =? 0).
    + apply tail_drain_b; assumption.
    + cbv zeta.
      pose proof (dl_finish 0 g (or_introl eq_refl) WW) as (WF & BF & CF).
      assert (PF : Permutation (gz_blks (gz_set_finish 0 g)) own) by (rewrite BF; exact P).
      destruct ((gz_avail_in (gz_set_finish 0 g) =? 0) && (Z_BLOCK =? ZW_FINISH)).
      * eapply runLd_weaken_rel; [apply Z.le_refl | | apply tail_drain_b; [exact NFF | exact WF | exact S8 | exact DN | exact PF]].
        intros r k' H. split; [lia | exact (GzCompRunCDr.dre_shift _ _ _ _ _ CF H)].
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
            + intros NZF. change (in_okv (gz_next_in gf) 0 (gz_want gf) (2 * gz_want gf)).
              destruct (ZNF NZF) as (SZF & _).
              destruct (I1 NZF) as [(_ & H)|(q & E & Q0 & _ & QA)]; [left; split; [reflexivity | exact H]|].
              left. split; [reflexivity|]. exists q. split; [exact E | lia].
            + exact WokF.
          - apply (wokx_frame gf); try reflexivity. exact (proj2 WF).
          - split; [reflexivity|].
            split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
            split; [reflexivity|].
            split; [change (0 <= 0 <= gz_avail_in gf); lia|]. split; [intros _; reflexivity|].
            split; [exact (fun H => H)|]. split; reflexivity. }
        eapply (runLd_bind_gen ntk 1 (fun a b => ntk b - ntk a) (fun a => if fst (fst a) =? -1 then 0 else 1)
                  (fun a => if fst (fst a) =? -1 then 1 else 0) ntk 1);
          [intros; cbv beta; lia | lia | intros a; cbv beta; destruct (fst (fst a) =? -1); lia
          | apply GzCompRunCDr.tail_runLd_e; [exact (proj1 DA) | unfold ZW_FINISH; lia | rewrite (proj1 (proj2 DA)); exact PF] |].
        intros [[r1 g1] ext1] kept ((W1 & P1 & C1 & E1 & RR) & NE1). cbn [fst snd] in W1, P1, C1, E1, RR, NE1. subst ext1.
        pose proof C1 as (Es & Ez & Ew & Ei & Ek & Ed & Av & Nx & Er & Ep & Eh).
        assert (WR : wokBw (gz_set_avail_in (gz_avail_in gf) g1) /\ cr gf (gz_set_avail_in (gz_avail_in gf) g1)).
        { pose proof W1 as (Wk1 & Wx1). pose proof Wk1 as (_ & _ & _ & _ & _ & A1 & R1' & F1 & _).
          split; [split|].
          - apply (wok_frame g1); try reflexivity.
            + intros q _ H; exact H.
            + exact A1.
            + exact R1'.
            + exact F1.
            + intros NZ1. change (in_okv (gz_next_in g1) (gz_avail_in gf) (gz_want g1) (2 * gz_want g1)).
              change (gz_size g1 <> 0) in NZ1. rewrite Ez in NZ1.
              rewrite (Nx eq_refl), Ew. apply I1. exact NZ1.
            + intros E0. change (gz_size g1 = 0) in E0. rewrite Ez in E0. exact (I0 E0).
            + exact Wk1.
          - apply (wokx_frame g1); try reflexivity. exact Wx1.
          - split; [exact Es|]. split; [exact Ez|]. split; [exact Ew|]. split; [exact Ei|]. split; [exact Ek|].
            split; [exact Ed|].
            split; [change (0 <= gz_avail_in gf <= gz_avail_in gf); lia|].
            split; [intros _; exact (Nx eq_refl)|]. split; [exact Er|]. split; [exact Ep | exact Eh]. }
        destruct WR as (WR & CR).
        assert (S81 : 8 <= gz_size (gz_set_avail_in (gz_avail_in gf) g1)) by (change (8 <= gz_size g1); rewrite Ez; exact S8).
        assert (DZ1 : gz_direct (gz_set_avail_in (gz_avail_in gf) g1) = 0) by (change (gz_direct g1 = 0); rewrite Ed; exact DN).
        destruct RR as [(R0 & ->)|(R0 & L1)]; subst r1.
        -- split; [cbv beta; cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
           cbv beta iota zeta. cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv iota.
           eapply runLd_weaken_rel; [apply Z.le_refl | | apply tail_drain_b; [exact NFF | exact WR | exact S81 | exact DZ1 | exact P1]].
           intros r k' H. split.
           ++ assert (N0 : ntk ((0, g1), []) = 0) by reflexivity. rewrite N0. lia.
           ++ exact (GzCompRunCDr.dre_shift _ _ _ _ _ (cr_trans _ _ _ CF CR) H).
        -- split; [cbv beta; cbn [fst]; rewrite Z.eqb_refl; lia|].
           cbv beta iota zeta. cbn [fst]. rewrite Z.eqb_refl. cbv iota.
           apply runLd_ret; [unfold ntk; cbn [fst]; rewrite Z.eqb_refl; lia | lia |].
           split; [|split; [cbn [fst]; intros E; discriminate E | intros _; exact (NE1 eq_refl)]].
           split; [exact WR|]. split; [exact P1|]. split; [exact (cr_trans _ _ _ CF CR)|]. split; [reflexivity|].
           right. split; [reflexivity | exact L1].
Qed.

Lemma comp_x_drain_b : DeflMuFuelC.DLOOP_FUEL_C -> forall g own, wokBw g -> 8 <= gz_size g ->
  Permutation (gz_blks g) own ->
  GzRunFacts.gz_runLd ntk 1 ZHooksD.G0
    (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] Z_BLOCK) own (GzCompRunCDr.dre g own).
Proof.
  intros NFF g own WW S8 P.
  assert (E : (gz_size g =? 0) = false) by (apply Z.eqb_neq; lia).
  unfold gz_comp_x. rewrite E.
  exact (comp_k_drain_b NFF g own WW S8 P).
Qed.

 
 

Definition gz_comp_blk_drain_stmt : Prop :=
  forall g, GzWriteRun.gz_wokw g -> gz_size g <> 0 ->
    GzRunFacts.gz_runL 1 1 ZHooksD.G0
      (fun hk => gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ZIface.Z_BLOCK) (gz_blks g)
      (fun r kept => GzWriteRun.wrel g r kept /\ (fst r <> -1 -> gz_avail_in (snd r) = 0)).

Theorem gz_comp_blk_drain : gz_comp_blk_drain_stmt.
Proof.
  intros g WW NZ.
  pose proof (GzWriteRun.gz_wokw_wokwc g WW) as WC.
  assert (AT0 : forall a, gz_next_in g = GpAt a -> gz_avail_in g = 0).
  { intros a EN. pose proof (proj1 WW) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZN). destruct (ZN NZ) as (_ & _ & HP & _).
    destruct HP as [(A0 & _)|(q & Eq & _)]; [exact A0 | rewrite EN in Eq; discriminate Eq]. }
  assert (E31 : 2 ^ 31 = 2147483648) by reflexivity.
  assert (HA : forall a, gz_next_in g = GpAt a ->
                 0 <= gz_avail_in g < 2 ^ 31 /\ gz_avail_in g <= zlen (@nil Z) /\ byte_list (@nil Z)).
  { intros a EN. rewrite (AT0 a EN). split; [lia|]. split; [change (0 <= 0); lia | constructor]. }
  assert (HE : (forall a, gz_next_in g <> GpAt a) \/ gz_avail_in g = 0 -> @nil Z = []) by (intros _; reflexivity).
  pose proof (gz_comp_run_bufs_c g [] Z_BLOCK WC fl_blk NZ HA HE) as RB.
  assert (DR : GzRunFacts.gz_runL 1 1 ZHooksD.G0
                 (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] Z_BLOCK) (gz_blks g)
                 (fun r kept => fst (fst r) <> -1 -> gz_avail_in (snd (fst r)) = 0)).
  { destruct (gz_next_in g) as [q|a] eqn:EN.
    -  
      assert (WB : wokBw g).
      { split; [apply wokB_of_wokc; [exact (proj1 WC) | intros a E; rewrite EN in E; discriminate E] | exact (proj2 WC)]. }
      assert (S8 : 8 <= gz_size g).
      { pose proof (proj1 WB) as (_ & W1 & _ & _ & _ & _ & _ & _ & _ & ZN). destruct (ZN NZ) as (SZ & _). lia. }
      eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | |
        apply (GzRunFacts.gz_runL_of_runLd ntk 1 1); [intros r; pose proof (ntk_le1 r); lia|];
        apply (comp_x_drain_b DeflMuFuelC.dloop_fuel_c g (gz_blks g) WB S8 (Permutation_refl _))].
      intros r kept ((_ & _ & _ & _ & RR) & D0 & _) NE1.
      destruct RR as [(R0 & _)|(R1 & _)]; [exact (D0 R0) | exfalso; exact (NE1 R1)].
    -  
      pose proof (AT0 a eq_refl) as A0.
      eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | | exact RB].
      intros r kept (_ & WR & AI & _) _.
      pose proof (GzCompRunPf.wok_avail_nn _ (proj1 (proj1 (WR WW)))) as N1. lia. }
  pose proof (runL_conj_imp 1 1 ZHooksD.G0 _ (gz_blks g) _ _ True RB (fun _ => DR)) as RX.
  unfold gz_comp_m.
  eapply (GzWriteRunPf.gz_runL_bindN 1 1 0 0); [lia | lia | lia | exact RX |].
  intros [[r g1] e1] kept ((_ & WR & _) & DN). cbn [fst snd] in WR, DN. cbv beta iota.
  apply GzRunFacts.gz_runL_ret; [lia | lia |]. cbn [fst snd]. split; [exact (WR WW) | exact (DN I)].
Qed.

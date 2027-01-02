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
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
Ltac code_nz := let H := fresh in intro H; vm_compute in H; discriminate H.

 
 

 
Lemma wr_direct_drain : forall fuel g own, wokBw g -> gz_avail_in g < Z.of_nat fuel ->
  GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => wr_direct hk fuel g []) own
    (fun r kept => kept = own /\ snd r = [] /\ dl_rel g (snd (fst r))
                   /\ (fst (fst r) = true -> gz_avail_in (snd (fst r)) = 0)).
Proof.
  intros fuel. induction fuel as [|f IH]; intros g own WW FU.
  - exfalso. pose proof (wok_avail_nn g (proj1 WW)). lia.
  - cbn [wr_direct]. destruct (gz_avail_in g =? 0) eqn:A0.
    { apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity|]. split; [reflexivity|].
      split; [apply dl_refl; exact WW | intros _; apply Z.eqb_eq; exact A0]. }
    apply Z.eqb_neq in A0. pose proof WW as (W & X).
    destruct (wok_in g W) as (I1 & I0).
    assert (NZ : gz_size g <> 0) by (intros E; exact (A0 (I0 E))).
    pose proof W as (_ & W1 & _ & _ & _ & _ & R & F & _ & ZN).
    destruct (ZN NZ) as (SZ & (bi & bs & EI & LI & BI) & _ & _ & _).
    destruct (I1 NZ) as [(A1 & _)|(q & ENI & Q0 & AP & QA)]; [contradiction|].
    set (bs1 := zfirst (Z.min (gz_avail_in g) WMAX) (in_src g [])).
    assert (BS : Forall (fun b => 0 <= b < 256) bs1).
    { unfold bs1, in_src. rewrite ENI, EI. cbn [buf_bytes]. unfold zfirst, zskip.
      apply Forall_firstn_c, Forall_firstn_c, Forall_skipn_c. exact BI. }
    assert (LB : ZIface.zlength bs1 <= gz_avail_in g).
    { unfold bs1, zfirst, ZIface.zlength. rewrite length_firstn. pose proof (wok_avail_nn g W). lia. }
    assert (L1 : 1 <= ZIface.zlength bs1).
    { unfold bs1, in_src. rewrite ENI, EI. cbn [buf_bytes]. unfold zfirst, zskip, ZIface.zlength.
      rewrite !length_firstn, length_skipn. unfold zlen in LI. unfold WMAX. lia. }
    unfold write0.
    eapply bind00 with (R1 := fun rg kept => kept = own /\ (fst rg = -1 \/ 1 <= fst rg <= ZIface.zlength bs1)
                                            /\ snd rg = gz_set_again 0 g).
    + eapply bind00 with (R1 := fun _ kept => kept = own); [apply GzRunFacts.gz_runL_set_errno; reflexivity|].
      intros [] kept ->.
      eapply bind00 with (R1 := fun r kept => kept = own /\ (r = -1 \/ 1 <= r <= ZIface.zlength bs1)).
      * apply GzCompRunPf.gz_runL_write_pos; [exact BS | exact L1 | intros r Hr; split; [reflexivity | exact Hr]].
      * intros r kept (-> & Hr). apply GzRunFacts.gz_runL_ret; [lia | lia |].
        split; [reflexivity|]. split; [exact Hr | reflexivity].
    + intros [r g1] kept (-> & Hr & E1). cbn [fst snd] in Hr, E1. subst g1.
      pose proof (dl_again 0 g (or_introl eq_refl) WW) as DA.
      destruct (r <? 0) eqn:RN.
      * apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity|]. split; [reflexivity|].
        split; [exact DA | intros E; discriminate E].
      * apply Z.ltb_ge in RN.
        assert (R0 : 1 <= r <= gz_avail_in g) by lia.
        unfold in_adv. change (gz_next_in (gz_set_again 0 g)) with (gz_next_in g). rewrite ENI. cbv beta iota zeta.
        set (g2 := gz_set_avail_in (gz_avail_in (gz_set_again 0 g) - r)
                     (gz_set_next_in (ptr_add (GpBuf q) r) (gz_set_again 0 g))).
        pose proof (proj1 DA) as (WA & XA').
        assert (D2 : dl_rel (gz_set_again 0 g) g2).
        { split; [split|].
          - apply (wok_frame (gz_set_again 0 g)); try reflexivity.
            + intros q' _ H; exact H.
            + left; reflexivity.
            + exact R.
            + exact F.
            + intros _. change (in_okv (ptr_add (GpBuf q) r) (gz_avail_in g - r) (gz_want g) (2 * gz_want g)).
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
        assert (FU2 : gz_avail_in g2 < Z.of_nat f) by (change (gz_avail_in g - r < Z.of_nat f); lia).
        eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | | apply (IH g2 own (proj1 D2) FU2)].
        intros a k (E1 & E2 & D3 & DR). split; [exact E1|]. split; [exact E2|].
        split; [exact (dl_trans _ _ _ (dl_trans _ _ _ DA D2) D3) | exact DR].
Qed.

 
Definition eqa (a b : gzst) : Prop := gz_set_again 0 a = gz_set_again 0 b.

Lemma eqa_trans : forall a b c, eqa a b -> eqa b c -> eqa a c.
Proof. unfold eqa. intros a b c E1 E2. rewrite E1. exact E2. Qed.

Lemma again_ao_comm : forall s x,
  gz_set_again 0 (gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out s x)))
  = gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out s (gz_set_again 0 x))).
Proof. intros s x. destruct x. reflexivity. Qed.

Lemma eqa_ao : forall a b, eqa a b -> eqa (ao_fix a) (ao_fix b).
Proof.
  unfold eqa. intros a b E.
  assert (AO : gz_avail_out a = gz_avail_out b)
    by (change (gz_avail_out (gz_set_again 0 a) = gz_avail_out (gz_set_again 0 b)); rewrite E; reflexivity).
  assert (SZ : gz_size a = gz_size b)
    by (change (gz_size (gz_set_again 0 a) = gz_size (gz_set_again 0 b)); rewrite E; reflexivity).
  unfold ao_fix. rewrite AO. destruct (gz_avail_out b =? 0); [|exact E].
  rewrite !again_ao_comm, E, SZ. reflexivity.
Qed.

Lemma wo_ao_eqa : forall g g1, gz_avail_out g = 0 -> wo_rel g g1 -> eqa (ao_fix g1) (ao_fix g).
Proof.
  intros g g1 A [->|(nx & -> & _)]; [exact eq_refl|].
  unfold eqa, ao_fix. change (gz_avail_out (gz_set_next nx (gz_set_again 0 g))) with (gz_avail_out g).
  rewrite A. destruct g. reflexivity.
Qed.

 
Lemma eqa_step_x : forall a b ext fl ga ea rca ma gb eb rcb mb, eqa a b ->
  defl_step a ext fl = (ga, ea, rca, ma) -> defl_step b ext fl = (gb, eb, rcb, mb) ->
  eqa ga gb /\ ea = eb /\ rca = rcb /\ ma = mb.
Proof.
  intros a b ext fl ga ea rca ma gb eb rcb mb E EA EB.
  apply GzCompRunPf.defl_step_again in EA, EB. unfold eqa in E.
  assert (H : (gz_set_again 0 ga, ea, rca, ma) = (gz_set_again 0 gb, eb, rcb, mb)) by (rewrite <- EA, <- EB, E; reflexivity).
  split; [exact (f_equal (fun t => fst (fst (fst t))) H)|].
  split; [exact (f_equal (fun t => snd (fst (fst t))) H)|].
  split; [exact (f_equal (fun t => snd (fst t)) H) | exact (f_equal snd H)].
Qed.

Lemma dl_size_dir : forall g g', dl_rel g g' -> gz_size g' = gz_size g /\ gz_direct g' = gz_direct g.
Proof. intros g g' (_ & _ & (_ & Ez & _ & _ & _ & Ed & _)). split; [exact Ez | exact Ed]. Qed.

Lemma ao_fix_pos : forall g, wokB g -> gz_size g <> 0 -> gz_direct g = 0 -> 0 < gz_avail_out (ao_fix g).
Proof.
  intros g W NZ DZ. pose proof W as (_ & W1 & _ & _ & _ & _ & _ & _ & _ & ZN).
  destruct (ZN NZ) as (SZ & _ & _ & _ & D0).
  destruct (D0 DZ) as (bo & os & z & ds & q & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & QS & AO).
  unfold ao_fix. destruct (gz_avail_out g =? 0) eqn:A.
  - change (0 < gz_size g). lia.
  - apply Z.eqb_neq in A. lia.
Qed.

 
Lemma ds_drain : forall g g' ext' rc made, wokBw g -> gz_size g <> 0 -> 0 < gz_avail_out g ->
  defl_step g [] ZW_NO_FLUSH = (g', ext', rc, made) -> rc <> ZW_STREAM_ERROR -> made = 0 -> gz_avail_in g' = 0.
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
                              ZW_NO_FLUSH)) <> ZW_STREAM_ERROR ->
                ZIface.zlength (zr_output (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds
                                                 (mkZCall (in_src g []) (gz_avail_out g) z) ZW_NO_FLUSH))) = 0 ->
                zr_consumed (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g []) (gz_avail_out g) z)
                                    ZW_NO_FLUSH)) = ZIface.zlength (in_src g []))
    by exact (GzDeflDrain.deflate_gm_nf_drain z ds (in_src g []) (gz_avail_out g) DV GH0 ZC AO).
  destruct (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g []) (gz_avail_out g) z) ZW_NO_FLUSH)
    as [ds' zr] eqn:EG.
  cbn [snd] in DRN.
  unfold in_adv in ED. cbv beta iota zeta in ED.
  injection ED as Eg _ Erc Emd.
  assert (Eai : gz_avail_in g' = gz_avail_in g - zr_consumed zr) by (rewrite <- Eg; reflexivity).
  rewrite Eai. rewrite DRN; [rewrite LIN; lia | |].
  - intros E. apply RC. rewrite <- Erc. exact E.
  - change (zlen (zr_output zr) = 0). rewrite Emd. exact MD.
Qed.



Lemma dloop_drain : forall fuel g gn ret own, wokBw g -> gz_size g <> 0 -> gz_direct g = 0 ->
  eqa g gn -> DeflMuL2C.fl_endsx ZW_NO_FLUSH fuel gn [] = true ->
  GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => dloop hk fuel g [] ZW_NO_FLUSH ret) own
    (fun r kept => kept = own /\ snd r = [] /\ dl_rel g (snd (fst r))
                   /\ (fst (fst r) = CoOk -> gz_avail_in (snd (fst r)) = 0)).
Proof.
  intros fuel. induction fuel as [|f IH]; intros g gn ret own WW NZ DZ EQ NF.
  - discriminate NF.
  - cbn [dloop].
    eapply bind00 with (R1 := fun og kept => kept = own /\ wo_rel g (snd og) /\ eqa (ao_fix (snd og)) (ao_fix g)).
    { destruct (gz_avail_out g =? 0) eqn:AO0; cbn [orb].
      - eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | | apply wr_out_runL].
        + intros og kept (-> & WR). split; [reflexivity|]. split; [exact WR|].
          apply wo_ao_eqa; [apply Z.eqb_eq; exact AO0 | exact WR].
        + pose proof (proj1 WW) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZN).
          destruct (ZN NZ) as (_ & _ & _ & _ & D0). destruct (D0 DZ) as (bo & os & _ & _ & _ & EO & _ & BO & _).
          rewrite EO. exact BO.
      - replace (ZW_NO_FLUSH =? ZW_NO_FLUSH) with true by reflexivity. cbn [negb andb].
        apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity|]. split; [left; reflexivity | exact eq_refl]. }
    intros [ok g1] kept (-> & WR & EA). cbn [snd] in WR, EA. cbv beta iota.
    pose proof (wo_keep g g1 WW WR) as D1.
    destruct ok; cbn [negb].
    2: { apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity|]. split; [reflexivity|].
         split; [exact D1 | intros E; discriminate E]. }
    change (if gz_avail_out g1 =? 0 then gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size g1) g1))
            else g1) with (ao_fix g1).
    pose proof (dl_trans _ _ _ D1 (ao_keep g1 (proj1 D1))) as D2.
    destruct (dl_size_dir g (ao_fix g1) D2) as (S2 & R2).
    assert (NZ2 : gz_size (ao_fix g1) <> 0) by (rewrite S2; exact NZ).
    assert (AO2 : 0 < gz_avail_out (ao_fix g1)).
    { destruct (dl_size_dir g g1 D1) as (S1 & R1).
      apply ao_fix_pos; [exact (proj1 (proj1 D1)) | rewrite S1; exact NZ | rewrite R1; exact DZ]. }
    destruct (defl_step (ao_fix g1) [] ZW_NO_FLUSH) as [[[g3 ext3] rc] made] eqn:ED.
    destruct (ds_keep (ao_fix g1) ZW_NO_FLUSH g3 ext3 rc made (proj1 D2) GzCompRunPf.fl_nf ED) as (D3 & ->).
    pose proof (dl_trans _ _ _ D2 D3) as D4.
    assert (EA2 : eqa (ao_fix g1) (DeflMuL2C.rs_out gn)) by exact (eqa_trans _ _ _ EA (eqa_ao g gn EQ)).
    rewrite DeflMuL2C.fl_endsx_S in NF.
    destruct (defl_step (DeflMuL2C.rs_out gn) [] ZW_NO_FLUSH) as [[[gn3 en3] rcn] maden] eqn:EDn.
    destruct (eqa_step_x _ _ _ _ _ _ _ _ _ _ _ _ EA2 ED EDn) as (EQ3 & <- & <- & <-).
    cbv beta iota in NF.
    destruct (rc =? ZW_STREAM_ERROR) eqn:RC.
    { apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact D4 | intros E; discriminate E]. }
    destruct (made =? 0) eqn:MD.
    { apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact D4|]. intros _. cbn [fst snd].
      apply (ds_drain (ao_fix g1) g3 [] rc made (proj1 D2) NZ2 AO2 ED); [apply Z.eqb_neq; exact RC | apply Z.eqb_eq; exact MD]. }
    cbn [orb] in NF.
    destruct (dl_size_dir g g3 D4) as (S4 & R4).
    eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | |
      apply (IH g3 gn3 rc own (proj1 D4)); [rewrite S4; exact NZ | rewrite R4; exact DZ | exact EQ3 | exact NF]].
    intros a k (E1 & E2 & D5 & DR). split; [exact E1|]. split; [exact E2|]. split; [exact (dl_trans _ _ _ D4 D5) | exact DR].
Qed.

 
Lemma fuelB : DeflMuFuelC.DLOOP_FUEL_C -> forall g, wokBw g -> 8 <= gz_size g -> gz_direct g = 0 ->
  DeflMuL2C.fl_endsx ZW_NO_FLUSH (dfuel g) g [] = true.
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
  apply (FU g [] ZW_NO_FLUSH).
  - split; [exact (wokc_of_wokB g W) | exact X].
  - exact S8.
  - exact DZ.
  - exact GzCompRunPf.fl_nf.
  - lia.
  - unfold in_src. rewrite EN, EI. cbn [buf_bytes]. unfold zfirst, zskip.
    rewrite length_firstn, length_skipn. unfold zlen in LI. lia.
  - unfold in_src. rewrite EN, EI. cbn [buf_bytes]. unfold zfirst, zskip.
    apply Forall_firstn_c, Forall_skipn_c. exact BI.
Qed.

 
Lemma gzerr_runL_e : forall g0 g err s own, dl_rel g0 g -> Permutation (gz_blks g0) own -> (length s <= 40)%nat ->
  gz_s32 err -> err <> Z_OK ->
  GzRunFacts.gz_runL 1 1 ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g err (Some s)) own
    (fun g1 kept => (wokBw g1 /\ Permutation (gz_blks g1) kept /\ cr g0 g1
                     /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1) /\ (True -> gz_err g1 <> Z_OK)).
Proof.
  intros g0 g err s own D P LS SE NE.
  apply (runL_conj_imp 1 1 ZHooksD.G0 _ own _ _ True (gzerr_runL g0 g err s own D P LS SE)). intros _.
  destruct D as (WW & BL & _).
  assert (P' : Permutation (gz_blks g) own) by (rewrite BL; exact P).
  eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | | apply GzErrorRun.gz_error_runL].
  - intros g1 kept (_ & alloc & E1). subst g1.
    destruct (gz_error_m_err g err (Some s) alloc) as [-> | ->]; [exact NE | code_nz].
  - exact (proj1 (proj2 WW)).
  - exact P'.
  - intros s' E b. injection E as <-. apply msg_req_ok; [exact (proj2 (proj2 (proj2 WW))) | exact LS].
Qed.

Lemma werr_runL_e : forall g0 g own, dl_rel g0 g -> Permutation (gz_blks g0) own ->
  GzRunFacts.gz_runL 1 1 ZHooksD.G0 (fun hk => werr hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) own
    (fun g1 kept => (wokBw g1 /\ Permutation (gz_blks g1) kept /\ cr g0 g1
                     /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1) /\ (True -> gz_err g1 <> Z_OK)).
Proof.
  intros g0 g own D P. unfold werr.
  eapply (GzWriteRunPf.gz_runL_bindN 0 0 1 1) with (R1 := fun _ kept => kept = own);
    [lia | lia | lia | apply GzRunFacts.gz_runL_errno; intros; reflexivity |].
  intros e kept ->. apply gzerr_runL_e; [apply dl_if_again; exact D | exact P | apply strerror_len | s32_const | code_nz].
Qed.

 
Definition err_rel_e (g0 : gzst) (own : list N) (r : Z * gzst * list Z) (kept : list N) : Prop :=
  err_rel g0 own [] r kept /\ gz_err (snd (fst r)) <> Z_OK.

Lemma ret_err_e : forall g0 own g1 kept,
  (wokBw g1 /\ Permutation (gz_blks g1) kept /\ cr g0 g1 /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1)
  /\ (True -> gz_err g1 <> Z_OK) ->
  GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun _ => ZIface.sret (-1, g1, @nil Z)) kept (err_rel_e g0 own).
Proof.
  intros g0 own g1 kept ((W & P & C & L) & NE). apply GzRunFacts.gz_runL_ret; [lia | lia |].
  split; [|exact (NE I)]. unfold err_rel. cbn [fst snd].
  split; [exact W|]. split; [exact P|]. split; [exact C|]. split; [reflexivity|]. split; [reflexivity | exact L].
Qed.

Lemma err_ret_runL_e : forall g0 g err s own, dl_rel g0 g -> Permutation (gz_blks g0) own ->
  (length s <= 40)%nat -> gz_s32 err -> err <> Z_OK ->
  GzRunFacts.gz_runL 1 1 ZHooksD.G0
    (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g err (Some s)) (fun g1 => ZIface.sret (-1, g1, @nil Z))) own
    (err_rel_e g0 own).
Proof.
  intros g0 g err s own D P LS SE NE.
  eapply (GzWriteRunPf.gz_runL_bindN 1 1 0 0); [lia | lia | lia | apply (gzerr_runL_e g0 g err s own D P LS SE NE) |].
  intros g1 kept H. apply ret_err_e. exact H.
Qed.

 
Definition rce (g : gzst) (own : list N) (r : Z * gzst * list Z) (kept : list N) : Prop :=
  rc_rel g own r kept /\ (fst (fst r) = -1 -> gz_err (snd (fst r)) <> Z_OK).

Definition dre (g : gzst) (own : list N) (r : Z * gzst * list Z) (kept : list N) : Prop :=
  rc_rel g own r kept /\ (fst (fst r) = 0 -> gz_avail_in (snd (fst r)) = 0)
  /\ (fst (fst r) = -1 -> gz_err (snd (fst r)) <> Z_OK).

Lemma rce_of_err : forall g own r kept, err_rel_e g own r kept -> 1 <= ntk r /\ rce g own r kept.
Proof.
  intros g own r kept (H & NE). destruct (err_to_rc g own r kept H) as (N1 & RC).
  split; [exact N1|]. split; [exact RC | intros _; exact NE].
Qed.

Lemma dre_of_err : forall g own r kept, err_rel_e g own r kept -> 1 <= ntk r /\ dre g own r kept.
Proof.
  intros g own r kept (H & NE). pose proof H as (_ & _ & _ & _ & ER & _).
  destruct (err_to_rc g own r kept H) as (N1 & RC). split; [exact N1|]. split; [exact RC|].
  split; [intros E; rewrite ER in E; discriminate E | intros _; exact NE].
Qed.

Lemma dre_shift : forall g g' own r kept, cr g g' -> dre g' own r kept -> dre g own r kept.
Proof. intros g g' own r kept C (RC & DR & DE). split; [exact (rc_shift _ _ _ _ _ C RC)|]. split; [exact DR | exact DE]. Qed.

 
Lemma tail_runLd_e : forall g flush own, wokBw g -> 0 <= flush <= 5 -> Permutation (gz_blks g) own ->
  GzRunFacts.gz_runLd ntk 1 ZHooksD.G0
    (fun hk => gz_comp_tail hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] flush) own (rce g own).
Proof.
  intros g flush own WW FL P. unfold gz_comp_tail.
  destruct (negb (gz_reset g =? 0) && (gz_avail_in g =? 0) && (flush =? ZW_NO_FLUSH)).
  { apply runLd_ret; [apply ntk_nn | lia |]. split; [|intros E; cbn [fst] in E; discriminate E].
    split; [exact WW|]. split; [exact P|]. split; [exact (proj2 (proj2 (dl_refl g WW)))|]. split; [reflexivity|].
    left. split; reflexivity. }
  cbv zeta.
  assert (D0 : dl_rel g (if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g))).
  { destruct (gz_reset g =? 0); [apply dl_refl; exact WW|].
    pose proof (rs_keep g WW) as R1. exact (dl_trans _ _ _ R1 (dl_reset 0 _ (or_introl eq_refl) (proj1 R1))). }
  revert D0. generalize (if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g)). intros g0 D0.
  eapply (runLd_bind_gen (fun _ => 0) 0 (fun _ b => ntk b) (fun _ => 1) (fun _ => 0) ntk 1);
    [intros; cbv beta; lia | lia | intros; cbv beta; lia
    | apply GzRunFacts.gz_runLd_of_runL; apply dloop_runL; [exact (proj1 D0) | exact FL] |].
  intros [[co g1] ext1] kept (-> & E1 & D1). cbn [snd fst] in E1, D1. subst ext1.
  split; [cbv beta; lia|].
  pose proof (dl_trans _ _ _ D0 D1) as D2.
  cbv beta iota.
  destruct co as [|rt|].
  - apply runLd_ret; [apply ntk_nn | lia |].
    assert (D3 : dl_rel g (if flush =? ZW_FINISH then gz_set_reset 1 g1 else g1)).
    { destruct (flush =? ZW_FINISH); [exact (dl_trans _ _ _ D2 (dl_reset 1 g1 (or_intror eq_refl) (proj1 D2))) | exact D2]. }
    destruct D3 as (W3 & B3 & C3). cbn [fst snd].
    split; [|intros E; discriminate E].
    split; [exact W3|]. split; [rewrite B3; exact P|]. split; [exact C3|]. split; [reflexivity|]. left; split; reflexivity.
  - eapply runLd_weaken_rel with (n := fun _ => 1) (j := 1); [lia | | ].
    2: { apply GzRunFacts.gz_runLd_of_runL.
         eapply (GzWriteRunPf.gz_runL_bindN 0 0 1 1) with (R1 := fun _ kept => kept = own);
           [lia | lia | lia | apply GzRunFacts.gz_runL_errno; intros; reflexivity |].
         intros e kept ->. cbv zeta.
         apply (err_ret_runL_e g); [apply dl_if_fin, dl_if_again; exact D2 | exact P | apply strerror_len | s32_const | code_nz]. }
    intros r k' H. apply rce_of_err. exact H.
  - eapply runLd_weaken_rel with (n := fun _ => 1) (j := 1); [lia | | ].
    2: { apply GzRunFacts.gz_runLd_of_runL.
         apply (err_ret_runL_e g); [exact D2 | exact P | exact msg_corrupt_len | s32_const | code_nz]. }
    intros r k' H. apply rce_of_err. exact H.
Qed.

 
Lemma tail_drain : DeflMuFuelC.DLOOP_FUEL_C -> forall g own, wokBw g -> 8 <= gz_size g -> gz_direct g = 0 ->
  Permutation (gz_blks g) own ->
  GzRunFacts.gz_runLd ntk 1 ZHooksD.G0
    (fun hk => gz_comp_tail hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] ZW_NO_FLUSH) own (dre g own).
Proof.
  intros FU g own WW S8 DZ P. pose proof (fuelB FU) as NFF. unfold gz_comp_tail.
  destruct (negb (gz_reset g =? 0) && (gz_avail_in g =? 0) && (ZW_NO_FLUSH =? ZW_NO_FLUSH)) eqn:EB.
  { apply runLd_ret; [apply ntk_nn | lia |]. split; [|split].
    - split; [exact WW|]. split; [exact P|]. split; [exact (proj2 (proj2 (dl_refl g WW)))|]. split; [reflexivity|].
      left. split; reflexivity.
    - intros _. cbn [fst snd]. apply andb_prop in EB as (EB & _). apply andb_prop in EB as (_ & EB).
      apply Z.eqb_eq. exact EB.
    - intros E; cbn [fst] in E; discriminate E. }
  cbv zeta.
  assert (D0 : dl_rel g (if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g))).
  { destruct (gz_reset g =? 0); [apply dl_refl; exact WW|].
    pose proof (rs_keep g WW) as R1. exact (dl_trans _ _ _ R1 (dl_reset 0 _ (or_introl eq_refl) (proj1 R1))). }
  revert D0. generalize (if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g)). intros g0 D0.
  destruct (dl_size_dir g g0 D0) as (S0 & R0).
  assert (S80 : 8 <= gz_size g0) by (rewrite S0; exact S8).
  assert (NZ0 : gz_size g0 <> 0) by lia.
  assert (DZ0 : gz_direct g0 = 0) by (rewrite R0; exact DZ).
  eapply (runLd_bind_gen (fun _ => 0) 0 (fun _ b => ntk b) (fun _ => 1) (fun _ => 0) ntk 1);
    [intros; cbv beta; lia | lia | intros; cbv beta; lia
    | apply GzRunFacts.gz_runLd_of_runL;
      apply (dloop_drain (dfuel g0) g0 g0 Z_OK own (proj1 D0) NZ0 DZ0 eq_refl (NFF g0 (proj1 D0) S80 DZ0)) |].
  intros [[co g1] ext1] kept (-> & E1 & D1 & DR). cbn [snd fst] in E1, D1, DR. subst ext1.
  split; [cbv beta; lia|].
  pose proof (dl_trans _ _ _ D0 D1) as D2.
  cbv beta iota.
  destruct co as [|rt|].
  - apply runLd_ret; [apply ntk_nn | lia |].
    replace (ZW_NO_FLUSH =? ZW_FINISH) with false by reflexivity.
    destruct D2 as (W3 & B3 & C3). cbn [fst snd].
    split; [|split; [intros _; exact (DR eq_refl) | intros E; discriminate E]].
    split; [exact W3|]. split; [rewrite B3; exact P|]. split; [exact C3|]. split; [reflexivity|]. left; split; reflexivity.
  - eapply runLd_weaken_rel with (n := fun _ => 1) (j := 1); [lia | | ].
    2: { apply GzRunFacts.gz_runLd_of_runL.
         eapply (GzWriteRunPf.gz_runL_bindN 0 0 1 1) with (R1 := fun _ kept => kept = own);
           [lia | lia | lia | apply GzRunFacts.gz_runL_errno; intros; reflexivity |].
         intros e kept ->. cbv zeta.
         apply (err_ret_runL_e g); [apply dl_if_fin, dl_if_again; exact D2 | exact P | apply strerror_len | s32_const | code_nz]. }
    intros r k' H. apply dre_of_err. exact H.
  - eapply runLd_weaken_rel with (n := fun _ => 1) (j := 1); [lia | | ].
    2: { apply GzRunFacts.gz_runLd_of_runL.
         apply (err_ret_runL_e g); [exact D2 | exact P | exact msg_corrupt_len | s32_const | code_nz]. }
    intros r k' H. apply dre_of_err. exact H.
Qed.

Lemma comp_k_drain : DeflMuFuelC.DLOOP_FUEL_C -> forall g own, wokBw g -> 8 <= gz_size g ->
  Permutation (gz_blks g) own ->
  GzRunFacts.gz_runLd ntk 1 ZHooksD.G0
    (fun hk => comp_k hk (GzErrorS.gz_error_h hk) StrError.strerror_m [] ZW_NO_FLUSH (0, g)) own (dre g own).
Proof.
  intros NFF g own WW S8 P. assert (NZ : gz_size g <> 0) by lia. unfold comp_k. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv iota.
  destruct (negb (gz_direct g =? 0)) eqn:DN.
  - eapply (runLd_bind_gen (fun _ => 0) 0 (fun _ b => ntk b) (fun _ => 1) (fun _ => 0) ntk 1);
      [intros; cbv beta; lia | lia | intros; cbv beta; lia
      | apply GzRunFacts.gz_runLd_of_runL; apply wr_direct_drain;
        [exact WW | pose proof (wok_avail_nn g (proj1 WW)); lia] |].
    intros [[ok g1] ext1] kept (-> & E1 & D1 & DR). cbn [fst snd] in E1, D1, DR. subst ext1. split; [cbv beta; lia|].
    cbv beta iota. destruct ok.
    + apply runLd_ret; [apply ntk_nn | lia |]. destruct D1 as (W1 & B1 & C1). cbn [fst snd].
      split; [|split; [intros _; exact (DR eq_refl) | intros E; discriminate E]].
      split; [exact W1|]. split; [rewrite B1; exact P|]. split; [exact C1|]. split; [reflexivity|]. left; split; reflexivity.
    + eapply runLd_weaken_rel with (n := fun _ => 1) (j := 1); [lia | | ].
      2: { apply GzRunFacts.gz_runLd_of_runL.
           eapply (GzWriteRunPf.gz_runL_bindN 1 1 0 0); [lia | lia | lia | apply (werr_runL_e g g1 own D1 P) |].
           intros g2 kept2 H. apply ret_err_e. exact H. }
      intros r k' H. apply dre_of_err. exact H.
  - apply negb_false_iff, Z.eqb_eq in DN.
    destruct (gz_finish g =? 0).
    + apply tail_drain; assumption.
    + cbv zeta.
      pose proof (dl_finish 0 g (or_introl eq_refl) WW) as (WF & BF & CF).
      assert (PF : Permutation (gz_blks (gz_set_finish 0 g)) own) by (rewrite BF; exact P).
      destruct ((gz_avail_in (gz_set_finish 0 g) =? 0) && (ZW_NO_FLUSH =? ZW_FINISH)).
      * eapply runLd_weaken_rel; [apply Z.le_refl | | apply tail_drain; [exact NFF | exact WF | exact S8 | exact DN | exact PF]].
        intros r k' H. split; [lia | exact (dre_shift _ _ _ _ _ CF H)].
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
          | apply tail_runLd_e; [exact (proj1 DA) | unfold ZW_FINISH; lia | rewrite (proj1 (proj2 DA)); exact PF] |].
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
           eapply runLd_weaken_rel; [apply Z.le_refl | | apply tail_drain; [exact NFF | exact WR | exact S81 | exact DZ1 | exact P1]].
           intros r k' H. split.
           ++ assert (N0 : ntk ((0, g1), []) = 0) by reflexivity. rewrite N0. lia.
           ++ exact (dre_shift _ _ _ _ _ (cr_trans _ _ _ CF CR) H).
        -- split; [cbv beta; cbn [fst]; rewrite Z.eqb_refl; lia|].
           cbv beta iota zeta. cbn [fst]. rewrite Z.eqb_refl. cbv iota.
           apply runLd_ret; [unfold ntk; cbn [fst]; rewrite Z.eqb_refl; lia | lia |].
           split; [|split; [cbn [fst]; intros E; discriminate E | intros _; exact (NE1 eq_refl)]].
           split; [exact WR|]. split; [exact P1|]. split; [exact (cr_trans _ _ _ CF CR)|]. split; [reflexivity|].
           right. split; [reflexivity | exact L1].
Qed.

Lemma comp_x_drain : DeflMuFuelC.DLOOP_FUEL_C -> forall g own, wokBw g -> 8 <= gz_size g ->
  Permutation (gz_blks g) own ->
  GzRunFacts.gz_runLd ntk 1 ZHooksD.G0
    (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] ZW_NO_FLUSH) own (dre g own).
Proof.
  intros NFF g own WW S8 P.
  assert (E : (gz_size g =? 0) = false) by (apply Z.eqb_neq; lia).
  unfold gz_comp_x. rewrite E.
  exact (comp_k_drain NFF g own WW S8 P).
Qed.

 
 

Lemma ddr_size_dir : forall g e g' e', GD.ddr g e g' e' -> gz_size g' = gz_size g /\ gz_direct g' = gz_direct g.
Proof. intros g e g' e' (_ & _ & (_ & Ez & _ & _ & _ & Ed & _) & _). split; [exact Ez | exact Ed]. Qed.

Lemma ao_fix_pos_d : forall g, GD.wokr g -> gz_size g <> 0 -> gz_direct g = 0 -> 0 < gz_avail_out (GzCompRunPf.ao_fix g).
Proof.
  intros g W NZ DZ. pose proof W as (_ & W1 & _ & _ & _ & _ & _ & _ & _ & ZN).
  destruct (ZN NZ) as (SZ & _ & _ & D0).
  destruct (D0 DZ) as (bo & os & z & ds & q & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & QS & AO).
  unfold GzCompRunPf.ao_fix. destruct (gz_avail_out g =? 0) eqn:A.
  - change (0 < gz_size g). lia.
  - apply Z.eqb_neq in A. lia.
Qed.

Lemma eqa_step_xd : forall a b ext fl ga ea rca ma gb eb rcb mb, GzCompRunPf.eqa a b ->
  defl_step a ext fl = (ga, ea, rca, ma) -> defl_step b ext fl = (gb, eb, rcb, mb) ->
  GzCompRunPf.eqa ga gb /\ ea = eb /\ rca = rcb /\ ma = mb.
Proof.
  intros a b ext fl ga ea rca ma gb eb rcb mb E EA EB.
  apply GzCompRunPf.defl_step_again in EA, EB. unfold GzCompRunPf.eqa in E.
  assert (H : (gz_set_again 0 ga, ea, rca, ma) = (gz_set_again 0 gb, eb, rcb, mb)) by (rewrite <- EA, <- EB, E; reflexivity).
  split; [exact (f_equal (fun t => fst (fst (fst t))) H)|].
  split; [exact (f_equal (fun t => snd (fst (fst t))) H)|].
  split; [exact (f_equal (fun t => snd (fst t)) H) | exact (f_equal snd H)].
Qed.



Lemma ds_drain_d : forall g ext g' ext' rc made, GD.dwok g ext -> gz_size g <> 0 -> 0 < gz_avail_out g ->
  defl_step g ext ZW_NO_FLUSH = (g', ext', rc, made) -> rc <> ZW_STREAM_ERROR -> made = 0 -> gz_avail_in g' = 0.
Proof.
  intros g ext g' ext' rc made DW NZ AO ED RC MD.
  pose proof DW as (WR & WX & (a & EN) & (AN & AL) & AX & BX).
  pose proof WX as (XA & XB & XC).
  unfold defl_step in ED. destruct (gz_strm g) as [|z ds|z st] eqn:ES.
  1,3: injection ED as _ _ E3 _; exfalso; exact (RC (eq_sym E3)).
  destruct (XB z ds eq_refl) as (CK & DV).
  pose proof WR as (MD0 & W1 & W2 & DR & SK & AG & RS & FN & Z0 & ZN).
  destruct (ZN NZ) as (SZ & (bi & bs & EI & LI & BI) & D1 & D0).
  assert (DZ : gz_direct g = 0)
    by (destruct DR as [DR|DR]; [exact DR | destruct (D1 DR) as (_ & E2); try rewrite ES in E2; discriminate E2]).
  destruct (D0 DZ) as (bo & os & z0 & ds0 & q & EO & LO & BO & ES0 & GH0 & EW & EL & HD & ENO & N0 & NQ & QS & AOq).
  try rewrite ES in ES0. injection ES0 as E1 E2. subst z0 ds0.
  assert (ZC : RefDeflateRel.zcall_ok (mkZCall (in_src g ext) (gz_avail_out g) z)).
  { apply (GD.gz_dinv_call_d2 g ext z ds); [| exact ES | exact DV | exact BX | lia].
    split; [apply GD.reset_of_wokr; exact WR|]. split; [exists a; exact EN | exact AN]. }
  assert (LIN : ZIface.zlength (in_src g ext) = gz_avail_in g).
  { pose proof (GD.zlen_in_src_d g ext a EN AN) as L. unfold zlen in L, AX. unfold ZIface.zlength. lia. }
  assert (DRN : zr_rc (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g ext) (gz_avail_out g) z)
                              ZW_NO_FLUSH)) <> ZW_STREAM_ERROR ->
                ZIface.zlength (zr_output (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds
                                                 (mkZCall (in_src g ext) (gz_avail_out g) z) ZW_NO_FLUSH))) = 0 ->
                zr_consumed (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g ext) (gz_avail_out g) z)
                                    ZW_NO_FLUSH)) = ZIface.zlength (in_src g ext))
    by exact (GzDeflDrain.deflate_gm_nf_drain z ds (in_src g ext) (gz_avail_out g) DV GH0 ZC AO).
  destruct (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g ext) (gz_avail_out g) z) ZW_NO_FLUSH)
    as [ds' zr] eqn:EG.
  cbn [snd] in DRN.
  unfold in_adv in ED. cbv beta iota zeta in ED. rewrite EN in ED. cbv iota in ED.
  injection ED as Eg _ Erc Emd.
  assert (Eai : gz_avail_in g' = gz_avail_in g - zr_consumed zr) by (rewrite <- Eg; reflexivity).
  rewrite Eai. rewrite DRN; [rewrite LIN; lia | |].
  - intros E. apply RC. rewrite <- Erc. exact E.
  - change (zlen (zr_output zr) = 0). rewrite Emd. exact MD.
Qed.

Lemma dloop_drain_d : forall fuel g ext gn ret own, GD.dwok g ext -> gz_size g <> 0 -> gz_direct g = 0 ->
  GzCompRunPf.eqa g gn -> DeflMuL2C.fl_endsx ZW_NO_FLUSH fuel gn ext = true ->
  GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => dloop hk fuel g ext ZW_NO_FLUSH ret) own
    (fun r kept => kept = own /\ GD.ddr g ext (snd (fst r)) (snd r)
                   /\ (fst (fst r) = CoOk -> gz_avail_in (snd (fst r)) = 0)).
Proof.
  intros fuel. induction fuel as [|f IH]; intros g ext gn ret own DW NZ DZ EQ NF.
  - discriminate NF.
  - cbn [dloop].
    eapply GzCompRunPf.bind00 with (R1 := fun og kept => kept = own /\ GzCompRunPf.wo_rel g (snd og)
                                         /\ GzCompRunPf.eqa (GzCompRunPf.ao_fix (snd og)) (GzCompRunPf.ao_fix g)).
    { destruct (gz_avail_out g =? 0) eqn:AO0; cbn [orb].
      - eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | | apply GzCompRunPf.wr_out_runL].
        + intros og kept (-> & WR). split; [reflexivity|]. split; [exact WR|].
          apply GzCompRunPf.wo_ao_eqa; [apply Z.eqb_eq; exact AO0 | exact WR].
        + pose proof (proj1 DW) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZN).
          destruct (ZN NZ) as (_ & _ & _ & D0). destruct (D0 DZ) as (bo & os & _ & _ & _ & EO & _ & BO & _).
          rewrite EO. exact BO.
      - replace (ZW_NO_FLUSH =? ZW_NO_FLUSH) with true by reflexivity. cbn [negb andb].
        apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity|]. split; [left; reflexivity | exact eq_refl]. }
    intros [ok g1] kept (-> & WR & EA). cbn [snd] in WR, EA. cbv beta iota.
    pose proof (GD.wo_keep_d g g1 ext DW WR) as D1.
    destruct ok; cbn [negb].
    2: { apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity|]. split; [exact D1 | intros E; discriminate E]. }
    change (if gz_avail_out g1 =? 0 then gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size g1) g1))
            else g1) with (GzCompRunPf.ao_fix g1).
    pose proof (GD.ddr_trans _ _ _ _ _ _ D1 (GD.ao_keep_d g1 ext (proj1 D1))) as D2.
    destruct (ddr_size_dir _ _ _ _ D2) as (S2 & R2).
    assert (NZ2 : gz_size (GzCompRunPf.ao_fix g1) <> 0) by (rewrite S2; exact NZ).
    assert (AO2 : 0 < gz_avail_out (GzCompRunPf.ao_fix g1)).
    { destruct (ddr_size_dir _ _ _ _ D1) as (S1 & R1).
      apply ao_fix_pos_d; [exact (proj1 (proj1 D1)) | rewrite S1; exact NZ | rewrite R1; exact DZ]. }
    destruct (defl_step (GzCompRunPf.ao_fix g1) ext ZW_NO_FLUSH) as [[[g3 ext3] rc] made] eqn:ED.
    pose proof (GD.ds_keep_d (GzCompRunPf.ao_fix g1) ext ZW_NO_FLUSH g3 ext3 rc made (proj1 D2) GzCompRunPf.fl_nf ED) as D3.
    pose proof (GD.ddr_trans _ _ _ _ _ _ D2 D3) as D4.
    assert (EA2 : GzCompRunPf.eqa (GzCompRunPf.ao_fix g1) (DeflMuL2C.rs_out gn))
      by exact (GzCompRunPf.eqa_trans _ _ _ EA (GzCompRunPf.eqa_ao g gn EQ)).
    rewrite DeflMuL2C.fl_endsx_S in NF.
    destruct (defl_step (DeflMuL2C.rs_out gn) ext ZW_NO_FLUSH) as [[[gn3 en3] rcn] maden] eqn:EDn.
    destruct (eqa_step_xd _ _ _ _ _ _ _ _ _ _ _ _ EA2 ED EDn) as (EQ3 & <- & <- & <-).
    cbv beta iota in NF.
    destruct (rc =? ZW_STREAM_ERROR) eqn:RC.
    { apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity|]. split; [exact D4 | intros E; discriminate E]. }
    destruct (made =? 0) eqn:MD.
    { apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity|]. split; [exact D4|]. intros _. cbn [fst snd].
      apply (ds_drain_d (GzCompRunPf.ao_fix g1) ext g3 ext3 rc made (proj1 D2) NZ2 AO2 ED);
        [apply Z.eqb_neq; exact RC | apply Z.eqb_eq; exact MD]. }
    cbn [orb] in NF.
    destruct (ddr_size_dir _ _ _ _ D4) as (S4 & R4).
    eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | |
      apply (IH g3 ext3 gn3 rc own (proj1 D4)); [rewrite S4; exact NZ | rewrite R4; exact DZ | exact EQ3 | exact NF]].
    intros a k (E1 & D5 & DR). split; [exact E1|]. split; [exact (GD.ddr_trans _ _ _ _ _ _ D4 D5) | exact DR].
Qed.

 
Lemma fuelD : DeflMuFuelC.DLOOP_FUEL_C -> forall g ext, GD.dwok g ext -> 8 <= gz_size g -> gz_direct g = 0 ->
  DeflMuL2C.fl_endsx ZW_NO_FLUSH (dfuel g) g ext = true.
Proof.
  intros FU g ext (WR & WX & (a & EN) & (AN & AL) & AX & BX) S8 DZ.
  assert (NZ : gz_size g <> 0) by lia.
  apply (FU g ext ZW_NO_FLUSH).
  - split; [exact (wokc_of_wokr_at g WR NZ (ex_intro _ a EN)) | exact WX].
  - exact S8.
  - exact DZ.
  - exact GzCompRunPf.fl_nf.
  - lia.
  - pose proof (GD.zlen_in_src_d g ext a EN AN) as L. unfold zlen in L, AX. lia.
  - unfold in_src. rewrite EN. cbv iota beta. unfold zfirst. apply Forall_firstn_c. exact BX.
Qed.

Lemma wr_direct_drain_d : forall fuel g ext own, GD.dwok g ext -> gz_avail_in g < Z.of_nat fuel ->
  GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => wr_direct hk fuel g ext) own
    (fun r kept => kept = own /\ GD.ddr g ext (snd (fst r)) (snd r)
                   /\ (fst (fst r) = true -> gz_avail_in (snd (fst r)) = 0)).
Proof.
  intros fuel. induction fuel as [|f IH]; intros g ext own DW FU.
  - exfalso. pose proof DW as (_ & _ & _ & (AN & _) & _). lia.
  - cbn [wr_direct]. destruct (gz_avail_in g =? 0) eqn:A0.
    { apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity|].
      split; [apply GD.ddr_refl; exact DW | intros _; apply Z.eqb_eq; exact A0]. }
    apply Z.eqb_neq in A0. pose proof DW as (WR & WX & (a & EN) & (AN & AL) & AX & BX).
    pose proof WR as (_ & _ & _ & _ & _ & _ & R & F & _).
    set (bs1 := zfirst (Z.min (gz_avail_in g) WMAX) (in_src g ext)).
    assert (BS : Forall (fun b => 0 <= b < 256) bs1).
    { unfold bs1, in_src. rewrite EN. cbv iota beta. unfold zfirst.
      apply GzCompRunPf.Forall_firstn_c, GzCompRunPf.Forall_firstn_c. exact BX. }
    assert (LB : ZIface.zlength bs1 <= gz_avail_in g).
    { unfold bs1, zfirst, ZIface.zlength. rewrite length_firstn. lia. }
    assert (L1 : 1 <= ZIface.zlength bs1).
    { unfold bs1, in_src. rewrite EN. cbv iota beta. unfold zfirst, ZIface.zlength.
      rewrite !length_firstn. unfold zlen in AX. unfold WMAX. lia. }
    unfold write0.
    eapply GzCompRunPf.bind00 with (R1 := fun rg kept => kept = own /\ (fst rg = -1 \/ 1 <= fst rg <= ZIface.zlength bs1)
                                            /\ snd rg = gz_set_again 0 g).
    + eapply GzCompRunPf.bind00 with (R1 := fun _ kept => kept = own); [apply GzRunFacts.gz_runL_set_errno; reflexivity|].
      intros [] kept ->.
      eapply GzCompRunPf.bind00 with (R1 := fun r kept => kept = own /\ (r = -1 \/ 1 <= r <= ZIface.zlength bs1)).
      * apply GzCompRunPf.gz_runL_write_pos; [exact BS | exact L1 | intros r Hr; split; [reflexivity | exact Hr]].
      * intros r kept (-> & Hr). apply GzRunFacts.gz_runL_ret; [lia | lia |].
        split; [reflexivity|]. split; [exact Hr | reflexivity].
    + intros [r g1] kept (-> & Hr & E1). cbn [fst snd] in Hr, E1. subst g1.
      pose proof (GD.ddr_again 0 g ext (or_introl eq_refl) DW) as DA.
      destruct (r <? 0) eqn:RN.
      * apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [reflexivity|]. split; [exact DA | intros E; discriminate E].
      * apply Z.ltb_ge in RN.
        assert (R0 : 1 <= r <= gz_avail_in g) by lia.
        unfold in_adv. change (gz_next_in (gz_set_again 0 g)) with (gz_next_in g). rewrite EN. cbv beta iota zeta.
        set (g2 := gz_set_avail_in (gz_avail_in (gz_set_again 0 g) - r)
                     (gz_set_next_in (ptr_add (GpAt a) r) (gz_set_again 0 g))).
        assert (D2 : GD.ddr (gz_set_again 0 g) ext g2 (zskip r ext)).
        { pose proof (proj1 DA) as (WA & XA' & _).
          split; [split|split; [|split]].
          - apply (GD.wokr_frame (gz_set_again 0 g)); try reflexivity;
              [intros q _ H; exact H | left; reflexivity | exact R | exact F | exact WA].
          - split; [apply (GzCompRunPf.wokx_frame (gz_set_again 0 g)); try reflexivity; exact XA'|].
            split; [exists (a + r); reflexivity|].
            split; [change (0 <= gz_avail_in g - r < 2 ^ 31); lia|].
            split; [change (gz_avail_in g - r <= zlen (zskip r ext)); rewrite GD.zlen_zskip_d by lia; lia|].
            apply GD.byte_list_zskip. exact BX.
          - reflexivity.
          - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
            split; [reflexivity|]. split; [reflexivity|].
            split; [change (0 <= gz_avail_in g - r <= gz_avail_in g); lia|].
            split; [intros E; exfalso; exact (A0 E) | split; [exact (fun H => H) | split; reflexivity]].
          - change (zskip r ext = zskip (gz_avail_in g - (gz_avail_in g - r)) ext). f_equal. lia. }
        assert (FU2 : gz_avail_in g2 < Z.of_nat f) by (change (gz_avail_in g - r < Z.of_nat f); lia).
        eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | | apply (IH g2 (zskip r ext) own (proj1 D2) FU2)].
        intros x k (E1 & D3 & DR). split; [exact E1|].
        split; [exact (GD.ddr_trans _ _ _ _ _ _ (GD.ddr_trans _ _ _ _ _ _ DA D2) D3) | exact DR].
Qed.

 
Lemma gzerr_runL_de : forall g0 ext0 g ext err s own, GD.ddr g0 ext0 g ext -> Permutation (gz_blks g0) own ->
  (length s <= 40)%nat -> gz_s32 err -> err <> Z_OK ->
  GzRunFacts.gz_runL 1 1 ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g err (Some s)) own
    (fun g1 kept => (GD.dwok g1 ext /\ Permutation (gz_blks g1) kept /\ GzCompRunPf.cr g0 g1
                     /\ ext = zskip (gz_avail_in g0 - gz_avail_in g1) ext0
                     /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1) /\ (True -> gz_err g1 <> Z_OK)).
Proof.
  intros g0 ext0 g ext err s own D P LS SE NE.
  apply (runL_conj_imp 1 1 ZHooksD.G0 _ own _ _ True (GD.gzerr_runL_d g0 ext0 g ext err s own D P LS SE)). intros _.
  destruct D as (DW & BL & _ & _).
  pose proof DW as (_ & (XA & _ & XC) & _).
  assert (P' : Permutation (gz_blks g) own) by (rewrite BL; exact P).
  eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | | apply GzErrorRun.gz_error_runL].
  - intros g1 kept (_ & alloc & E1). subst g1.
    destruct (GzCompRunPf.gz_error_m_err g err (Some s) alloc) as [-> | ->]; [exact NE | code_nz].
  - exact XA.
  - exact P'.
  - intros s' E b. injection E as <-. apply GzCompRunPf.msg_req_ok; [exact XC | exact LS].
Qed.

Lemma werr_runL_de : forall g0 ext0 g ext own, GD.ddr g0 ext0 g ext -> Permutation (gz_blks g0) own ->
  GzRunFacts.gz_runL 1 1 ZHooksD.G0 (fun hk => werr hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) own
    (fun g1 kept => (GD.dwok g1 ext /\ Permutation (gz_blks g1) kept /\ GzCompRunPf.cr g0 g1
                     /\ ext = zskip (gz_avail_in g0 - gz_avail_in g1) ext0
                     /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1) /\ (True -> gz_err g1 <> Z_OK)).
Proof.
  intros g0 ext0 g ext own D P. unfold werr.
  eapply (GzWriteRunPf.gz_runL_bindN 0 0 1 1) with (R1 := fun _ kept => kept = own);
    [lia | lia | lia | apply GzRunFacts.gz_runL_errno; intros; reflexivity |].
  intros e kept ->. apply gzerr_runL_de;
    [apply GD.ddr_if_again; exact D | exact P | apply GzCompRunPf.strerror_len | s32_const | code_nz].
Qed.

Definition err_rel_de (g0 : gzst) (ext0 : list Z) (own : list N) (r : Z * gzst * list Z) (kept : list N) : Prop :=
  GD.err_rel_d g0 ext0 own r kept /\ gz_err (snd (fst r)) <> Z_OK.

Lemma ret_err_de : forall g0 ext0 own (ext : list Z) g1 kept,
  (GD.dwok g1 ext /\ Permutation (gz_blks g1) kept /\ GzCompRunPf.cr g0 g1 /\ ext = zskip (gz_avail_in g0 - gz_avail_in g1) ext0
   /\ Z.of_nat (length kept) <= Z.of_nat (length own) + 1) /\ (True -> gz_err g1 <> Z_OK) ->
  GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun _ => ZIface.sret (-1, g1, ext)) kept (err_rel_de g0 ext0 own).
Proof.
  intros g0 ext0 own ext g1 kept ((W & P & C & E & L) & NE). apply GzRunFacts.gz_runL_ret; [lia | lia |].
  split; [|exact (NE I)]. unfold GD.err_rel_d. cbn [fst snd].
  split; [exact W|]. split; [exact P|]. split; [exact C|]. split; [exact E|]. split; [reflexivity | exact L].
Qed.

Lemma err_ret_runL_de : forall g0 ext0 g ext err s own, GD.ddr g0 ext0 g ext -> Permutation (gz_blks g0) own ->
  (length s <= 40)%nat -> gz_s32 err -> err <> Z_OK ->
  GzRunFacts.gz_runL 1 1 ZHooksD.G0
    (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g err (Some s)) (fun g1 => ZIface.sret (-1, g1, ext))) own
    (err_rel_de g0 ext0 own).
Proof.
  intros g0 ext0 g ext err s own D P LS SE NE.
  eapply (GzWriteRunPf.gz_runL_bindN 1 1 0 0);
    [lia | lia | lia | apply (gzerr_runL_de g0 ext0 g ext err s own D P LS SE NE) |].
  intros g1 kept H. apply ret_err_de. exact H.
Qed.

Definition rce_d (g : gzst) (ext : list Z) (own : list N) (r : Z * gzst * list Z) (kept : list N) : Prop :=
  GD.rc_rel_d g ext own r kept /\ (fst (fst r) = -1 -> gz_err (snd (fst r)) <> Z_OK).

Definition dre_d (g : gzst) (ext : list Z) (own : list N) (r : Z * gzst * list Z) (kept : list N) : Prop :=
  GD.rc_rel_d g ext own r kept /\ (fst (fst r) = 0 -> gz_avail_in (snd (fst r)) = 0)
  /\ (fst (fst r) = -1 -> gz_err (snd (fst r)) <> Z_OK).

Lemma rce_d_of_err : forall g ext own r kept, err_rel_de g ext own r kept -> 1 <= GzCompRunPf.ntk r /\ rce_d g ext own r kept.
Proof.
  intros g ext own r kept (H & NE). destruct (GD.err_to_rc_d g ext own r kept H) as (N1 & RC).
  split; [exact N1|]. split; [exact RC | intros _; exact NE].
Qed.

Lemma dre_d_of_err : forall g ext own r kept, err_rel_de g ext own r kept -> 1 <= GzCompRunPf.ntk r /\ dre_d g ext own r kept.
Proof.
  intros g ext own r kept (H & NE). pose proof H as (_ & _ & _ & _ & ER & _).
  destruct (GD.err_to_rc_d g ext own r kept H) as (N1 & RC). split; [exact N1|]. split; [exact RC|].
  split; [intros E; rewrite ER in E; discriminate E | intros _; exact NE].
Qed.

Lemma dre_d_shift : forall g g' ext own r kept, GzCompRunPf.cr g g' -> gz_avail_in g' = gz_avail_in g ->
  dre_d g' ext own r kept -> dre_d g ext own r kept.
Proof.
  intros g g' ext own r kept C A (RC & DR & DE). split; [exact (GD.rc_shift_d g g' ext own r kept C A RC)|].
  split; [exact DR | exact DE].
Qed.

Lemma tail_runLd_de : forall g ext flush own, GD.dwok g ext -> 0 <= flush <= 5 -> Permutation (gz_blks g) own ->
  GzRunFacts.gz_runLd GzCompRunPf.ntk 1 ZHooksD.G0
    (fun hk => gz_comp_tail hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush) own (rce_d g ext own).
Proof.
  intros g ext flush own DW FL P. unfold gz_comp_tail.
  destruct (negb (gz_reset g =? 0) && (gz_avail_in g =? 0) && (flush =? ZW_NO_FLUSH)).
  { apply GzCompRunPf.runLd_ret; [apply GzCompRunPf.ntk_nn | lia |].
    pose proof (GD.ddr_refl g ext DW) as (W & B & C & E).
    split; [|intros E0; cbn [fst] in E0; discriminate E0].
    split; [exact DW|]. split; [exact P|]. split; [exact C|]. split; [exact E|]. left. split; reflexivity. }
  cbv zeta.
  assert (D0 : GD.ddr g ext (if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g)) ext).
  { destruct (gz_reset g =? 0); [apply GD.ddr_refl; exact DW|].
    pose proof (GD.rs_keep_d g ext DW) as R1.
    exact (GD.ddr_trans _ _ _ _ _ _ R1 (GD.ddr_reset 0 _ _ (or_introl eq_refl) (proj1 R1))). }
  revert D0. generalize (if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g)). intros g0 D0.
  eapply (GzCompRunPf.runLd_bind_gen (fun _ => 0) 0 (fun _ b => GzCompRunPf.ntk b) (fun _ => 1) (fun _ => 0)
            GzCompRunPf.ntk 1);
    [intros; cbv beta; lia | lia | intros; cbv beta; lia
    | apply GzRunFacts.gz_runLd_of_runL; apply GD.dloop_runL_d; [exact (proj1 D0) | exact FL] |].
  intros [[co g1] ext1] kept (-> & D1). cbn [snd fst] in D1.
  split; [cbv beta; lia|].
  pose proof (GD.ddr_trans _ _ _ _ _ _ D0 D1) as D2.
  cbv beta iota.
  destruct co as [|rt|].
  - apply GzCompRunPf.runLd_ret; [apply GzCompRunPf.ntk_nn | lia |].
    assert (D3 : GD.ddr g ext (if flush =? ZW_FINISH then gz_set_reset 1 g1 else g1) ext1).
    { destruct (flush =? ZW_FINISH); [|exact D2].
      exact (GD.ddr_trans _ _ _ _ _ _ D2 (GD.ddr_reset 1 g1 ext1 (or_intror eq_refl) (proj1 D2))). }
    destruct D3 as (W3 & B3 & C3 & E3). cbn [fst snd].
    split; [|intros E0; discriminate E0].
    split; [exact W3|]. split; [rewrite B3; exact P|]. split; [exact C3|]. split; [exact E3|]. left; split; reflexivity.
  - eapply GzCompRunPf.runLd_weaken_rel with (n := fun _ => 1) (j := 1); [lia | | ].
    2: { apply GzRunFacts.gz_runLd_of_runL.
         eapply (GzWriteRunPf.gz_runL_bindN 0 0 1 1) with (R1 := fun _ kept => kept = own);
           [lia | lia | lia | apply GzRunFacts.gz_runL_errno; intros; reflexivity |].
         intros e kept ->. cbv zeta.
         apply (err_ret_runL_de g ext);
           [apply GD.ddr_if_fin, GD.ddr_if_again; exact D2 | exact P | apply GzCompRunPf.strerror_len | s32_const | code_nz]. }
    intros r k' H. apply rce_d_of_err. exact H.
  - eapply GzCompRunPf.runLd_weaken_rel with (n := fun _ => 1) (j := 1); [lia | | ].
    2: { apply GzRunFacts.gz_runLd_of_runL.
         apply (err_ret_runL_de g ext); [exact D2 | exact P | exact GzCompRunPf.msg_corrupt_len | s32_const | code_nz]. }
    intros r k' H. apply rce_d_of_err. exact H.
Qed.

Lemma tail_drain_d : DeflMuFuelC.DLOOP_FUEL_C -> forall g ext own, GD.dwok g ext -> 8 <= gz_size g -> gz_direct g = 0 ->
  Permutation (gz_blks g) own ->
  GzRunFacts.gz_runLd GzCompRunPf.ntk 1 ZHooksD.G0
    (fun hk => gz_comp_tail hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext ZW_NO_FLUSH) own (dre_d g ext own).
Proof.
  intros FU g ext own DW S8 DZ P. unfold gz_comp_tail.
  destruct (negb (gz_reset g =? 0) && (gz_avail_in g =? 0) && (ZW_NO_FLUSH =? ZW_NO_FLUSH)) eqn:EB.
  { apply GzCompRunPf.runLd_ret; [apply GzCompRunPf.ntk_nn | lia |].
    pose proof (GD.ddr_refl g ext DW) as (W & B & C & E).
    split; [|split].
    - split; [exact DW|]. split; [exact P|]. split; [exact C|]. split; [exact E|]. left. split; reflexivity.
    - intros _. cbn [fst snd]. apply andb_prop in EB as (EB & _). apply andb_prop in EB as (_ & EB).
      apply Z.eqb_eq. exact EB.
    - intros E0; cbn [fst] in E0; discriminate E0. }
  cbv zeta.
  assert (D0 : GD.ddr g ext (if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g)) ext).
  { destruct (gz_reset g =? 0); [apply GD.ddr_refl; exact DW|].
    pose proof (GD.rs_keep_d g ext DW) as R1.
    exact (GD.ddr_trans _ _ _ _ _ _ R1 (GD.ddr_reset 0 _ _ (or_introl eq_refl) (proj1 R1))). }
  revert D0. generalize (if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g)). intros g0 D0.
  destruct (ddr_size_dir _ _ _ _ D0) as (S0 & R0).
  assert (S80 : 8 <= gz_size g0) by (rewrite S0; exact S8).
  assert (NZ0 : gz_size g0 <> 0) by lia.
  assert (DZ0 : gz_direct g0 = 0) by (rewrite R0; exact DZ).
  eapply (GzCompRunPf.runLd_bind_gen (fun _ => 0) 0 (fun _ b => GzCompRunPf.ntk b) (fun _ => 1) (fun _ => 0)
            GzCompRunPf.ntk 1);
    [intros; cbv beta; lia | lia | intros; cbv beta; lia
    | apply GzRunFacts.gz_runLd_of_runL;
      apply (dloop_drain_d (dfuel g0) g0 ext g0 Z_OK own (proj1 D0) NZ0 DZ0 eq_refl (fuelD FU g0 ext (proj1 D0) S80 DZ0)) |].
  intros [[co g1] ext1] kept (-> & D1 & DR). cbn [snd fst] in D1, DR.
  split; [cbv beta; lia|].
  pose proof (GD.ddr_trans _ _ _ _ _ _ D0 D1) as D2.
  cbv beta iota.
  destruct co as [|rt|].
  - apply GzCompRunPf.runLd_ret; [apply GzCompRunPf.ntk_nn | lia |].
    replace (ZW_NO_FLUSH =? ZW_FINISH) with false by reflexivity.
    destruct D2 as (W3 & B3 & C3 & E3). cbn [fst snd].
    split; [|split; [intros _; exact (DR eq_refl) | intros E0; discriminate E0]].
    split; [exact W3|]. split; [rewrite B3; exact P|]. split; [exact C3|]. split; [exact E3|]. left; split; reflexivity.
  - eapply GzCompRunPf.runLd_weaken_rel with (n := fun _ => 1) (j := 1); [lia | | ].
    2: { apply GzRunFacts.gz_runLd_of_runL.
         eapply (GzWriteRunPf.gz_runL_bindN 0 0 1 1) with (R1 := fun _ kept => kept = own);
           [lia | lia | lia | apply GzRunFacts.gz_runL_errno; intros; reflexivity |].
         intros e kept ->. cbv zeta.
         apply (err_ret_runL_de g ext);
           [apply GD.ddr_if_fin, GD.ddr_if_again; exact D2 | exact P | apply GzCompRunPf.strerror_len | s32_const | code_nz]. }
    intros r k' H. apply dre_d_of_err. exact H.
  - eapply GzCompRunPf.runLd_weaken_rel with (n := fun _ => 1) (j := 1); [lia | | ].
    2: { apply GzRunFacts.gz_runLd_of_runL.
         apply (err_ret_runL_de g ext); [exact D2 | exact P | exact GzCompRunPf.msg_corrupt_len | s32_const | code_nz]. }
    intros r k' H. apply dre_d_of_err. exact H.
Qed.

Lemma comp_k_drain_d : DeflMuFuelC.DLOOP_FUEL_C -> forall g ext own, GD.dwok g ext -> 8 <= gz_size g ->
  Permutation (gz_blks g) own ->
  GzRunFacts.gz_runLd GzCompRunPf.ntk 1 ZHooksD.G0
    (fun hk => GzCompRunPf.comp_k hk (GzErrorS.gz_error_h hk) StrError.strerror_m ext ZW_NO_FLUSH (0, g)) own
    (dre_d g ext own).
Proof.
  intros FU g ext own DW S8 P. unfold GzCompRunPf.comp_k. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv iota.
  destruct (negb (gz_direct g =? 0)) eqn:DN.
  - eapply (GzCompRunPf.runLd_bind_gen (fun _ => 0) 0 (fun _ b => GzCompRunPf.ntk b) (fun _ => 1) (fun _ => 0)
              GzCompRunPf.ntk 1);
      [intros; cbv beta; lia | lia | intros; cbv beta; lia
      | apply GzRunFacts.gz_runLd_of_runL; apply wr_direct_drain_d;
        [exact DW | pose proof DW as (_ & _ & _ & (AN & _) & _); lia] |].
    intros [[ok g1] ext1] kept (-> & D1 & DR). cbn [fst snd] in D1, DR. split; [cbv beta; lia|].
    cbv beta iota. destruct ok.
    + apply GzCompRunPf.runLd_ret; [apply GzCompRunPf.ntk_nn | lia |]. destruct D1 as (W1 & B1 & C1 & E1). cbn [fst snd].
      split; [|split; [intros _; exact (DR eq_refl) | intros E; discriminate E]].
      split; [exact W1|]. split; [rewrite B1; exact P|]. split; [exact C1|]. split; [exact E1|]. left; split; reflexivity.
    + eapply GzCompRunPf.runLd_weaken_rel with (n := fun _ => 1) (j := 1); [lia | | ].
      2: { apply GzRunFacts.gz_runLd_of_runL.
           eapply (GzWriteRunPf.gz_runL_bindN 1 1 0 0); [lia | lia | lia | apply (werr_runL_de g ext g1 ext1 own D1 P) |].
           intros g2 kept2 H. apply ret_err_de. exact H. }
      intros r k' H. apply dre_d_of_err. exact H.
  - apply negb_false_iff, Z.eqb_eq in DN.
    destruct (gz_finish g =? 0).
    + apply tail_drain_d; assumption.
    + cbv zeta.
      pose proof (GD.ddr_finish 0 g ext (or_introl eq_refl) DW) as (WF & BF & CF & EF).
      set (gf := gz_set_finish 0 g) in *.
      assert (PF : Permutation (gz_blks gf) own) by (rewrite BF; exact P).
      assert (AFG : gz_avail_in gf = gz_avail_in g) by reflexivity.
      assert (S8F : 8 <= gz_size gf) by exact S8.
      destruct ((gz_avail_in gf =? 0) && (ZW_NO_FLUSH =? ZW_FINISH)).
      * eapply GzCompRunPf.runLd_weaken_rel;
          [apply Z.le_refl | | apply tail_drain_d; [exact FU | exact WF | exact S8F | exact DN | exact PF]].
        intros r k' H. split; [lia | exact (dre_d_shift g gf ext own r k' CF AFG H)].
      * pose proof WF as (WrF & WxF & INF & (AF0 & AF1) & AFX & BXF).
        pose proof WrF as (_ & _ & _ & _ & _ & AgF & RsF & FnF & _).
        assert (DA0 : GD.dwok (gz_set_avail_in 0 gf) []).
        { split; [apply (GD.wokr_frame gf); try reflexivity;
                  [intros q _ H; exact H | exact AgF | exact RsF | exact FnF | exact WrF]|].
          split; [apply (GzCompRunPf.wokx_frame gf); try reflexivity; exact WxF|].
          split; [exact INF|]. split; [change (0 <= 0 < 2 ^ 31); lia|].
          split; [change (0 <= zlen (@nil Z)); unfold zlen; cbn; lia | apply Forall_nil]. }
        eapply (GzCompRunPf.runLd_bind_gen GzCompRunPf.ntk 1 (fun a b => GzCompRunPf.ntk b - GzCompRunPf.ntk a)
                  (fun a => if fst (fst a) =? -1 then 0 else 1) (fun a => if fst (fst a) =? -1 then 1 else 0)
                  GzCompRunPf.ntk 1);
          [intros; cbv beta; lia | lia | intros a; cbv beta; destruct (fst (fst a) =? -1); lia
          | apply tail_runLd_de; [exact DA0 | unfold ZW_FINISH; lia | exact PF] |].
        intros [[r1 g1] ext1] kept ((W1 & P1 & C1 & E1 & RR) & NE1). cbn [fst snd] in W1, P1, C1, E1, RR, NE1.
        assert (WR : GD.dwok (gz_set_avail_in (gz_avail_in gf) g1) ext
                     /\ GzCompRunPf.cr gf (gz_set_avail_in (gz_avail_in gf) g1)).
        { destruct C1 as (Es & Ez & Ew & Ei & Ek & Ed & Av & Nx & Er & Ep & Eh).
          pose proof W1 as (Wr1 & Wx1 & IN1 & _).
          pose proof Wr1 as (_ & _ & _ & _ & _ & Ag1 & Rs1 & Fn1 & _).
          split; [split|].
          - apply (GD.wokr_frame g1); try reflexivity; [intros q _ H; exact H | exact Ag1 | exact Rs1 | exact Fn1 | exact Wr1].
          - split; [apply (GzCompRunPf.wokx_frame g1); try reflexivity; exact Wx1|].
            split; [exact IN1|]. split; [change (0 <= gz_avail_in gf < 2 ^ 31); lia|].
            split; [change (gz_avail_in gf <= zlen ext); exact AFX | exact BXF].
          - split; [exact Es|]. split; [exact Ez|]. split; [exact Ew|]. split; [exact Ei|]. split; [exact Ek|].
            split; [exact Ed|].
            split; [change (0 <= gz_avail_in gf <= gz_avail_in gf); lia|].
            split; [intros _; exact (Nx eq_refl) | split; [exact Er | split; [exact Ep | exact Eh]]]. }
        destruct WR as (WR & CR).
        assert (S81 : 8 <= gz_size (gz_set_avail_in (gz_avail_in gf) g1)).
        { pose proof C1 as (_ & Ez & _). change (8 <= gz_size g1). rewrite Ez. exact S8F. }
        assert (DZ1 : gz_direct (gz_set_avail_in (gz_avail_in gf) g1) = 0).
        { pose proof C1 as (_ & _ & _ & _ & _ & Ed & _). change (gz_direct g1 = 0). rewrite Ed. exact DN. }
        destruct RR as [(R0 & ->)|(R0 & L1)]; subst r1.
        -- split; [cbv beta; cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
           cbv beta iota zeta. cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv iota.
           eapply GzCompRunPf.runLd_weaken_rel;
             [apply Z.le_refl | | apply tail_drain_d; [exact FU | exact WR | exact S81 | exact DZ1 | exact P1]].
           intros r k' H. split.
           ++ assert (N0 : GzCompRunPf.ntk ((0, g1), ext1) = 0) by reflexivity. rewrite N0. lia.
           ++ exact (dre_d_shift g _ ext own r k' (GzCompRunPf.cr_trans _ _ _ CF CR) AFG H).
        -- split; [cbv beta; cbn [fst]; rewrite Z.eqb_refl; lia|].
           cbv beta iota zeta. cbn [fst]. rewrite Z.eqb_refl. cbv iota.
           apply GzCompRunPf.runLd_ret; [unfold GzCompRunPf.ntk; cbn [fst]; rewrite Z.eqb_refl; lia | lia |].
           split; [|split; [cbn [fst]; intros E; discriminate E | intros _; exact (NE1 eq_refl)]].
           split; [exact WR|]. split; [exact P1|]. split; [exact (GzCompRunPf.cr_trans _ _ _ CF CR)|].
           split; [cbn [fst snd]; rewrite AFG, Z.sub_diag; reflexivity|].
           right. split; [reflexivity | exact L1].
Qed.

Lemma comp_x_drain_d : DeflMuFuelC.DLOOP_FUEL_C -> forall g ext own, GD.dwok g ext -> 8 <= gz_size g ->
  Permutation (gz_blks g) own ->
  GzRunFacts.gz_runLd GzCompRunPf.ntk 1 ZHooksD.G0
    (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext ZW_NO_FLUSH) own (dre_d g ext own).
Proof.
  intros FU g ext own DW S8 P.
  assert (E : (gz_size g =? 0) = false) by (apply Z.eqb_neq; lia).
  unfold gz_comp_x. rewrite E.
  exact (comp_k_drain_d FU g ext own DW S8 P).
Qed.

 
 

Definition gz_comp_run_bufs_cd_stmt : Prop :=
  forall g ext flush, GzWriteRun.gz_wokwc g -> 0 <= flush <= 5 -> gz_size g <> 0 ->
    (forall a, gz_next_in g = GpAt a -> 0 <= gz_avail_in g < 2 ^ 31 /\ gz_avail_in g <= zlen ext /\ byte_list ext) ->
    ((forall a, gz_next_in g <> GpAt a) \/ gz_avail_in g = 0 -> ext = []) ->
    GzRunFacts.gz_runL 1 1 ZHooksD.G0
      (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush) (gz_blks g)
      (fun r kept => GzWriteRun.wrelc g (fst r) kept /\ (GzWriteRun.gz_wokw g -> GzWriteRun.wrel g (fst r) kept)
                     /\ gz_avail_in (snd (fst r)) <= gz_avail_in g
                     /\ (forall q, gz_next_in g = GpBuf q -> gz_size g <> 0 -> exists q1, gz_next_in (snd (fst r)) = GpBuf q1)
                     /\ gz_size (snd (fst r)) = gz_size g
                     /\ (gz_pos (snd (fst r)) = gz_pos g /\ gz_skip (snd (fst r)) = gz_skip g
                         /\ gz_have (snd (fst r)) = gz_have g)
                     /\ (flush = 0 -> gz_err (snd (fst r)) = Z_OK -> gz_avail_in (snd (fst r)) = 0)).

Theorem gz_comp_run_bufs_cd : DeflMuFuelC.DLOOP_FUEL_C -> gz_comp_run_bufs_cd_stmt.
Proof.
  intros FU g ext flush WC FL NZ HA HE.
  eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | |
    apply (runL_conj_imp 1 1 ZHooksD.G0 _ (gz_blks g) _
             (fun r kept => gz_err (snd (fst r)) = Z_OK -> gz_avail_in (snd (fst r)) = 0) (flush = 0)
             (gz_comp_run_bufs_c g ext flush WC FL NZ HA HE))].
  - intros r kept ((W & S & A & B & Z & F) & DR).
    split; [exact W|]. split; [exact S|]. split; [exact A|]. split; [exact B|]. split; [exact Z|].
    split; [exact F | exact DR].
  - intros F0. assert (EF : flush = ZW_NO_FLUSH) by (rewrite F0; reflexivity). rewrite EF.
    destruct WC as (WC & WX).
    destruct (gz_next_in g) as [q|a] eqn:EN.
    +  
      assert (E0 : ext = []) by (apply HE; left; intros a E; first [discriminate E | rewrite EN in E; discriminate E]).
      subst ext.
      assert (WB : wokBw g).
      { split; [apply wokB_of_wokc; [exact WC | intros a E; first [discriminate E | rewrite EN in E; discriminate E]]
               | exact WX]. }
      assert (S8 : 8 <= gz_size g).
      { pose proof (proj1 WB) as (_ & W1 & _ & _ & _ & _ & _ & _ & _ & ZN). destruct (ZN NZ) as (SZ & _). lia. }
      eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | |
        apply (GzRunFacts.gz_runL_of_runLd ntk 1 1); [intros r; pose proof (ntk_le1 r); lia|];
        apply (comp_x_drain FU g (gz_blks g) WB S8 (Permutation_refl _))].
      intros r kept ((_ & _ & _ & _ & RR) & D0 & DE) OK.
      destruct RR as [(R0 & _)|(R1 & _)]; [exact (D0 R0) | exfalso; exact (DE R1 OK)].
    +  
      assert (DW : GD.dwok g ext).
      { split; [exact (wokr_of_wokc g WC)|]. split; [exact WX|]. split; [exists a; exact EN|].
        destruct (HA a ltac:(first [exact (eq_refl (GpAt a)) | exact EN])) as (A0 & AL & BX).
        split; [exact A0|]. split; [exact AL | exact BX]. }
      assert (S8 : 8 <= gz_size g).
      { pose proof (wokr_of_wokc g WC) as (_ & W1 & _ & _ & _ & _ & _ & _ & _ & ZN). destruct (ZN NZ) as (SZ & _). lia. }
      eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | |
        apply (GzRunFacts.gz_runL_of_runLd GzCompRunPf.ntk 1 1); [intros r; pose proof (GzCompRunPf.ntk_le1 r); lia|];
        apply (comp_x_drain_d FU g ext (gz_blks g) DW S8 (Permutation_refl _))].
      intros r kept ((_ & _ & _ & _ & RR) & D0 & DE) OK.
      destruct RR as [(R0 & _)|(R1 & _)]; [exact (D0 R0) | exfalso; exact (DE R1 OK)].
Qed.

 
Theorem gz_comp_run_bufs_c7 : gz_comp_run_bufs_cd_stmt.
Proof. exact (gz_comp_run_bufs_cd DeflMuFuelC.dloop_fuel_c). Qed.

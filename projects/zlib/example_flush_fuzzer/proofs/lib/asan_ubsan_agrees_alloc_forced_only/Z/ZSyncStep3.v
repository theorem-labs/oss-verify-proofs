(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inflate InflateSync ZApiInst ZSyncInst ZSyncStep ZSyncStep2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeD RefInflateSafeS2 RefInflateEqD RefInflateEqS RefInflateEqU RefInflateSafeTY ZSyncRel AdlerModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Ltac setters := cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize
       is_whave is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode
       is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes
       is_sane is_back is_was is_self_blk is_reqwrap is_reqbits
       iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits
       iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset
       iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have
       iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was iset_self_blk iset_reqwrap iset_reqbits
       fst snd zr_rc] in *.

Ltac sync_open s NS :=
  unfold sync_pure; rewrite (sync_enter_form s NS).

Theorem sync_pure_rel : forall s1 s2 zc,
  IEQ s1 s2 -> is_reqwrap s2 = is_reqwrap s1 -> is_mode s1 <> SYNC ->
  snd (sync_pure s1 zc) = snd (sync_pure s2 zc)
  /\ (zr_rc (snd (sync_pure s1 zc)) = Z_OK -> IEQ (fst (sync_pure s1 zc)) (fst (sync_pure s2 zc))).
Proof.
  intros s1 s2 zc HQ ER NS1.
  pose proof HQ as HQ0. unfold IEQ in HQ. cbv zeta in HQ.
  destruct HQ as ((Qmode & Qlast & Qwrap & Qhavedict & Qflags & Qdmax & Qtotal & Qhead & Qwbits & Qwsize & Qwhave & Qwnext
                   & Qwblk & Qhold & Qbits & Qlencode & Qdistcode & Qnext & Qsane & Qback & Qself & QLwin & QLlens & QLwork & QLcodes)
                  & Qcheck & Qrest).
  assert (NS2 : is_mode s2 <> SYNC) by (rewrite Qmode; exact NS1).
  unfold sync_pure. rewrite (sync_enter_form s1 NS1), (sync_enter_form s2 NS2). rewrite Qhold, Qbits.
  destruct (enter_hb (is_hold s1) (is_bits s1)) as [[h b] g].
  setters.
  destruct (Z.eqb (zlength (zc_input zc)) 0 && Z.ltb (is_bits s1) 8).
  { split; [reflexivity| intros H; discriminate]. }
  destruct (syncsearch g (zc_input zc)) as [got len]. setters.
  destruct (negb (got =? 4)).
  { split; [reflexivity| intros H; discriminate]. }
  unfold inflateReset_tail, inflateResetKeep, auxp, inflateStateCheck. setters.
  change ((SYNC <? HEAD) || (SYNC <? SYNC)) with false.
  rewrite ER, Qflags.
  destruct (iv_aux ivar_ref); destruct (is_flags s1 =? -1); setters;
    (split; [reflexivity|]); intros _; unfold IEQ; cbv zeta; setters;
    repeat split; try reflexivity; try assumption;
      try (intros; unfold TYPE, LENLENS, CODELENS in *; lia);
      try (intros H; cbv [LIVE_length LIVE_offset LIVE_extra LIVE_lenbits LIVE_codes LIVE_nlen TYPE COPY_ COPY LENEXT DIST DISTEXT MATCH LIT CODELENS LENLENS LEN_ LEN Z.eqb Pos.eqb orb] in H; discriminate);
      try (intros H; apply Qcheck; exact H);
      try (exfalso; match goal with
                    | H : LIVE_nlen TYPE = true |- _ => cbv [LIVE_nlen TYPE CODELENS LENLENS Z.eqb Pos.eqb orb] in H; discriminate
                    | H : LIVE_codes TYPE = true |- _ => cbv [LIVE_codes TYPE LEN_ LEN LENEXT DIST DISTEXT MATCH LIT Z.eqb Pos.eqb orb] in H; discriminate
                    end).
Qed.

Lemma sync_pure_ok_post : forall s zc, is_mode s <> SYNC -> zr_rc (snd (sync_pure s zc)) = Z_OK ->
  let s' := fst (sync_pure s zc) in
  is_mode s' = TYPE /\ is_wrap s' = (if is_flags s =? -1 then 0 else Z.land (is_reqwrap s) (Z.lnot 4))
  /\ is_flags s' = is_flags s /\ is_last s' = 0 /\ is_havedict s' = 0 /\ is_head s' = 0
  /\ is_wbits s' = is_wbits s /\ is_wsize s' = 0 /\ is_whave s' = 0 /\ is_wnext s' = 0
  /\ is_window s' = is_window s /\ is_window_blk s' = is_window_blk s
  /\ is_hold s' = 0 /\ is_bits s' = 0 /\ is_check s' = is_check s
  /\ is_lens s' = is_lens s /\ is_work s' = is_work s /\ is_codes s' = is_codes s
  /\ (is_sane s' = 1 \/ is_sane s' = is_sane s) /\ is_length s' = is_length s
  /\ is_reqwrap s' = is_reqwrap s /\ is_reqbits s' = is_reqbits s.
Proof.
  intros s zc NS. unfold sync_pure. rewrite (sync_enter_form s NS).
  destruct (enter_hb (is_hold s) (is_bits s)) as [[h b] g]. setters.
  destruct (Z.eqb (zlength (zc_input zc)) 0 && Z.ltb (is_bits s) 8); [intros H; discriminate|].
  destruct (syncsearch g (zc_input zc)) as [got len]. setters.
  destruct (negb (got =? 4)); [intros H; discriminate|].
  unfold inflateReset_tail, inflateResetKeep, auxp, inflateStateCheck. setters.
  change ((SYNC <? HEAD) || (SYNC <? SYNC)) with false.
  intros _. cbv zeta.
  destruct (iv_aux ivar_ref); destruct (is_flags s =? -1); setters;
    repeat split; try reflexivity; (left; reflexivity) || (right; reflexivity) || idtac.
Qed.

Lemma CORE_sync_post : forall s s',
  CORE s -> is_wbits s <> 0 ->
  is_wbits s' = is_wbits s -> is_wsize s' = 0 -> is_whave s' = 0 -> is_wnext s' = 0 ->
  is_window s' = is_window s -> is_window_blk s' = is_window_blk s ->
  is_lens s' = is_lens s -> is_work s' = is_work s -> is_codes s' = is_codes s ->
  (is_sane s' = 1 \/ is_sane s' = is_sane s) -> is_length s' = is_length s -> CORE s'.
Proof.
  intros s s' (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14)
         NW Ew Es Eh En Ewi Eb El Ewo Ec Esa Ele.
  unfold CORE. rewrite Ew, Es, Eh, En, Ewi, Eb, El, Ewo, Ec, Ele.
  repeat split; try lia; try (intros H; exfalso; lia); try (intros; apply C2; assumption);
    try (intros H; contradiction); try assumption.
Qed.

Theorem sync_rel_step : forall sa x c ain,
  ICALLF sa (iz_s x) -> PATIqF sa -> ATY sa ->
  is_flags (iz_s x) = 0 -> is_mode (iz_s x) <> DICT -> is_mode (iz_s x) <> MEM ->
  let zc := zi_zcall c x ain 0 in
  snd (inflateSync_p sa zc) = snd (inflateSync_p (iz_s x) zc)
  /\ (zr_rc (snd (inflateSync_p (iz_s x) zc)) = Z_OK ->
      ICALLF (fst (inflateSync_p sa zc)) (fst (inflateSync_p (iz_s x) zc))
      /\ PATIqF (fst (inflateSync_p sa zc)) /\ ATY (fst (inflateSync_p sa zc))).
Proof.
  intros sa x c ain (HQ & HU & I1 & I2 & ERW & ERB) PT TY F0 ND NM zc.
  set (sm := iz_s x) in *.
  pose proof HQ as HQ1. unfold IEQ in HQ1. cbv zeta in HQ1.
  destruct HQ1 as ((Qmode & Qlast & Qwrap & Qhavedict & Qflags & Qdmax & Qtotal & Qhead & Qwbits & Qwsize & Qwhave & Qwnext
                   & Qwblk & Qhold & Qbits & Qlencode & Qdistcode & Qnext & Qsane & Qback & Qself & QLwin & QLlens & QLwork & QLcodes)
                  & _).
  destruct PT as (PW & PB & PH & PF & PG & PL & PD & PWin & PRW & PRB).
  assert (Fa : is_flags sa = 0) by (rewrite <- Qflags; exact F0).
  assert (C1 : inflateStateCheck sa = false) by (apply INV_check; exact I1).
  assert (C2 : inflateStateCheck sm = false) by (apply INV_check; exact I2).
  assert (W1 : is_wbits sa = is_reqbits sa) by lia.
  assert (W2 : is_wbits sm = is_reqbits sm) by (rewrite Qwbits, ERB; exact W1).
  assert (N1 : is_wbits sa <> 0) by lia.
  assert (N2 : is_wbits sm <> 0) by (rewrite Qwbits; exact N1).
  assert (NS1 : is_mode sa <> SYNC).
  { destruct I1 as (_ & _ & HM). apply MF_mode_range in HM. unfold SYNC, MEM, HEAD in *. lia. }
  assert (NS2 : is_mode sm <> SYNC) by (rewrite Qmode; exact NS1).
  rewrite (inflateSync_p_pure sa zc C1 W1 N1), (inflateSync_p_pure sm zc C2 W2 N2).
  destruct (sync_pure_rel sa sm zc HQ ERW NS1) as [RZ RQ].
  split; [exact RZ|]. intros OK2.
  assert (OK1 : zr_rc (snd (sync_pure sa zc)) = Z_OK) by (rewrite RZ; exact OK2).
  specialize (RQ OK1).
  destruct (sync_pure_ok_post sa zc NS1 OK1) as
    (Am & Aw & Af & Al & Ahd & Ahe & Awb & Aws & Awh & Awn & Awi & Abk & Aho & Abi & Ack & Ale & Awo & Aco & Asa & Alg & Arw & Arb).
  destruct (sync_pure_ok_post sm zc NS2 OK2) as
    (Bm & Bw & Bf & Bl & Bhd & Bhe & Bwb & Bws & Bwh & Bwn & Bwi & Bbk & Bho & Bbi & Bck & Ble & Bwo & Bco & Bsa & Blg & Brw & Brb).
  set (sa' := fst (sync_pure sa zc)) in *. set (sm' := fst (sync_pure sm zc)) in *.
  assert (Ma : is_mode sa <> DICT /\ is_mode sa <> MEM) by (rewrite <- Qmode; split; assumption).
  assert (CKa : adler_canon (is_check sa)).
  { destruct I1 as (_ & _ & HM). exact (MF_canon _ _ _ _ HM (proj1 Ma) (proj2 Ma) Fa). }
  assert (CKm : adler_canon (is_check sm)).
  { destruct I2 as (_ & _ & HM). exact (MF_canon _ _ _ _ HM ND NM F0). }
  assert (Wa : is_wrap sa' = 1).
  { rewrite Aw, Fa. cbn [Z.eqb]. rewrite PRW. reflexivity. }
  assert (INVsa : INV sa').
  { destruct I1 as (CO & _ & _). split; [|split].
    - exact (CORE_sync_post sa sa' CO N1 Awb Aws Awh Awn Awi Abk Ale Awo Aco Asa Alg).
    - rewrite Aho, Abi. unfold HB. cbn. lia.
    - unfold MF. rewrite Am, Aho, Abi. cbn. unfold common. rewrite Awb, Af, Ack. split; [split; [exact N1| intros; exact CKa]| lia]. }
  assert (INVsm : INV sm').
  { destruct I2 as (CO & _ & _). split; [|split].
    - exact (CORE_sync_post sm sm' CO N2 Bwb Bws Bwh Bwn Bwi Bbk Ble Bwo Bco Bsa Blg).
    - rewrite Bho, Bbi. unfold HB. cbn. lia.
    - unfold MF. rewrite Bm, Bho, Bbi. cbn. unfold common. rewrite Bwb, Bf, Bck. split; [split; [exact N2| intros; exact CKm]| lia]. }
  split; [|split].
  - unfold ICALLF. split; [exact RQ|]. split; [|split; [exact INVsa|split; [exact INVsm|split]]].
    + unfold UWSF. rewrite Wa, Am, Af, Fa. split; [right; reflexivity| split; [reflexivity| left; reflexivity]].
    + rewrite Brw, Arw. exact ERW.
    + rewrite Brb, Arb. exact ERB.
  - unfold PATIqF. rewrite Wa, Awb, Ahe, Af, Fa, Am, Al, Ahd, Awi, Arw, Arb.
    split; [right; reflexivity|]. split; [exact PB|]. split; [reflexivity|]. split; [left; reflexivity|].
    split; [unfold FLAGS, TYPE, HCRC; lia|]. split; [left; reflexivity|]. split; [left; reflexivity|].
    split; [exact PWin|]. split; [exact PRW| exact PRB].
  - unfold ATY in *. rewrite Ale, Awo, Aco. exact TY.
Qed.

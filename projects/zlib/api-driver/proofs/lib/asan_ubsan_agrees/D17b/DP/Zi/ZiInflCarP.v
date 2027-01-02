(*         (P3, the DP lift):       's DU/Zi/ZiInflCarU.v ported to the plain build by renames (               ), then the P patches. *)
(*        (Part D, the inflate DU lift,           , fit finding 5): the carrier on srep's twin. inflate_stmtP gives
   CAR ist, but memory holds the twin sT (SEQ ist sT), and J6U runs on the state memory holds. SEQ pins the live
   fields; srep's isk_ranges bounds the rest (the dead scalars and every lens / work / codes / window entry), and the
   code tables are read below is_next only, where SEQ pins the codes. So CAR crosses to the twin. *)
(*                                (      G10;              unchanged r2a texts are the group's      work):     speed only,
   SUPERSEDES r2a          (zr10: 90.45 s u, l.185 lia 52.1 s, l.187 lia 27.1 s, l.156 3.9 s): the index-range lias of the
   codes / lens / dists table ties run over Hi (and the table bounds G1-G4) first, full lia as the fallback. Statements
   unchanged *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateGarbBase InflateInv InflateInvW InflateCarDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiRepP.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Ltac hsimpl := cbn [iset_head
                    is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize
                    is_whave is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode
                    is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes
                    is_sane is_back is_was is_self_blk is_reqwrap is_reqbits].
Ltac hsimpl_in H := cbn [iset_head
                    is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize
                    is_whave is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode
                    is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes
                    is_sane is_back is_was is_self_blk is_reqwrap is_reqbits] in H.

(** ** the code tables read below their extent only *)
Lemma forallb_ext_zupto : forall (f g : Z -> bool) n, (forall i, 0 <= i < n -> f i = g i) ->
  forallb f (zupto n) = forallb g (zupto n).
Proof.
  intros f g n H. apply Bool.eq_iff_eq_true. rewrite !forallb_forall.
  split; intros K x Hx; pose proof (proj1 (zupto_spec n x) Hx) as R.
  - rewrite <- (H x R). apply K. exact Hx.
  - rewrite (H x R). apply K. exact Hx.
Qed.

Lemma root_ok_ext : forall ty rd1 rd2 root ext e, (forall i, 0 <= i < ext -> rd1 i = rd2 i) ->
  root_ok ty rd1 root ext e = root_ok ty rd2 root ext e.
Proof.
  intros ty rd1 rd2 root ext e H. unfold root_ok. cbv zeta.
  destruct (is_linkop (code_op e)); [| reflexivity].
  destruct ((code_bits e =? root) && (code_op e <=? 15 - root) && (Z.shiftl 1 root <=? code_val e)
            && (code_val e + Z.shiftl 1 (code_op e) <=? ext)) eqn:G; cbn [andb]; [| reflexivity].
  rewrite !Bool.andb_true_iff, !Z.leb_le in G. destruct G as (((_ & G2) & G3) & G4).
  rewrite !Z.shiftl_1_l in G3, G4.
  assert (P0 : 0 <= 2 ^ root) by (destruct (Z_lt_le_dec root 0); [rewrite Z.pow_neg_r by lia; lia| apply Z.pow_nonneg; lia]).
  apply forallb_ext_zupto. intros j Hj. rewrite Z.shiftl_1_l in Hj.
  rewrite (H (code_val e + j)) by lia. reflexivity.
Qed.

Lemma tab_ok_ext : forall ty rd1 rd2 root ext, (forall i, 0 <= i < ext -> rd1 i = rd2 i) ->
  tab_ok ty rd1 root ext = tab_ok ty rd2 root ext.
Proof.
  intros ty rd1 rd2 root ext H. unfold tab_ok.
  destruct ((1 <=? root) && (root <=? 15) && (Z.shiftl 1 root <=? ext)) eqn:G; cbn [andb]; [| reflexivity].
  rewrite !Bool.andb_true_iff, !Z.leb_le in G. destruct G as ((G1 & _) & G3). rewrite Z.shiftl_1_l in G3.
  apply forallb_ext_zupto. intros i Hi. rewrite Z.shiftl_1_l in Hi.
  rewrite (H i) by lia. apply root_ok_ext. exact H.
Qed.

Lemma tables_okf_ext : forall lc dc lb db nx c1 c2, (forall i, 0 <= i < nx -> arr_get c1 i = arr_get c2 i) ->
  tables_okf lc dc lb db nx c1 = tables_okf lc dc lb db nx c2.
Proof.
  intros lc dc lb db nx c1 c2 H. unfold tables_okf.
  destruct lc as [o1| |], dc as [o2| |]; try reflexivity.
  destruct ((o1 =? 0) && (0 <=? o2) && (o2 <=? nx) && (nx <=? 1444)) eqn:G; cbn [andb]; [| reflexivity].
  rewrite !Bool.andb_true_iff, !Z.leb_le, Z.eqb_eq in G. destruct G as (((G1 & G2) & G3) & G4).
  f_equal; apply tab_ok_ext; intros i Hi; cbn [cat]; apply H; lia.
Qed.

Lemma ctab_okf_ext : forall lc lb nx c1 c2, (forall i, 0 <= i < nx -> arr_get c1 i = arr_get c2 i) ->
  ctab_okf lc lb nx c1 = ctab_okf lc lb nx c2.
Proof.
  intros lc lb nx c1 c2 H. unfold ctab_okf.
  destruct lc as [o| |]; try reflexivity. destruct o; try reflexivity.
  f_equal. apply tab_ok_ext. intros i Hi. cbn [cat]. apply H. lia.
Qed.

(** a table that tab_ok checks reads its sub-tables inside its extent too, so rep_ok crosses an agreement below it *)
Lemma rep_ok_ext : forall ty rd1 rd2 root ext, tab_ok ty rd1 root ext = true ->
  (forall i, 0 <= i < ext -> rd1 i = rd2 i) -> rep_ok rd1 root -> rep_ok rd2 root.
Proof.
  intros ty rd1 rd2 root ext T H (R1 & R2). unfold tab_ok in T.
  rewrite !Bool.andb_true_iff, !Z.leb_le in T. destruct T as (((T1 & _) & T3) & F). rewrite Z.shiftl_1_l in T3, F.
  pose proof (Z.pow_pos_nonneg 2 root ltac:(lia)) as P.
  assert (HX : forall x, 0 <= x < 2 ^ root -> rd2 x = rd1 x) by (intros x Hx; symmetry; apply H; lia).
  split.
  - intros x x' Hx Hx' L E. rewrite (HX x Hx), (HX x' Hx') in *. exact (R1 x x' Hx Hx' L E).
  - intros x Hx L i i' Hi Hi' E. rewrite (HX x Hx) in L, Hi, Hi', E |- *.
    pose proof (forallb_zupto _ _ F x Hx) as RO. unfold root_ok in RO. cbv zeta in RO. rewrite L in RO.
    rewrite !Bool.andb_true_iff, !Z.leb_le in RO. destruct RO as ((((_ & _) & V1) & V2) & _).
    rewrite !Z.shiftl_1_l in V1, V2.
    rewrite <- (H (code_val (rd1 x) + i)) in E |- * by lia. rewrite <- (H (code_val (rd1 x) + i')) by lia.
    exact (R2 x Hx L i i' Hi Hi' E).
Qed.

(** ** the liveness facts of the modes the invariant names *)
Lemma codes_live_codes : forall m, codes_live m = true -> InflateIeq.live_codes m = true.
Proof.
  intros m H. unfold codes_live in H. rewrite !Bool.orb_true_iff, !Z.eqb_eq in H.
  destruct H as [[[[[[H|H]|H]|H]|H]|H]|H]; subst m; vm_compute; reflexivity.
Qed.
Lemma codes_live_lenbits : forall m, codes_live m = true -> InflateIeq.live_lenbits m = true.
Proof. intros m H. unfold InflateIeq.live_lenbits. rewrite H. reflexivity. Qed.

(** ** the representation-free part of the carrier *)
Lemma SRNGq_SEQ : forall s1 s2, SRNGq (iset_head s1 0) -> InflateIeq.icoreq s2 = InflateIeq.icoreq s1 ->
  arr_len (is_window s2) = arr_len (is_window s1) -> ZiRepP.isk_ranges s2 -> SRNGq (iset_head s2 0).
Proof.
  intros s1 s2 SR EC AWN RG. unfold InflateIeq.icoreq in EC.
  injection EC as Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits
                  Elc Edc Enext Esane Eback Eself.
  unfold SRNGq, ARRB in *. hsimpl. hsimpl_in SR. unfold ZiRepP.isk_ranges in RG.
  rewrite ?Emode, ?Elast, ?Ewrap, ?Ehd, ?Eflags, ?Edmax, ?Etotal, ?Ewbits, ?Ewsize, ?Ewhave, ?Ewnext, ?Ewblk, ?Ehold,
          ?Ebits, ?Elc, ?Edc, ?Enext, ?Esane, ?Eback.
  destruct SR as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18
                  & A19 & A20 & A21 & A22 & A23 & A24 & A25 & A26 & A27 & A28 & A29 & A30 & A31 & A32 & A33 & A34 & A35).
  destruct RG as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18
                  & B19 & B20 & B21 & B22 & B23 & B24 & B25 & B26 & B27 & B28 & B29 & B30 & B31 & B32 & B33 & B34 & B35).
  refine (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj B7 (conj A8 (conj A9 (conj A10 (conj A11
          (conj A12 (conj A13 (conj A14 (conj B15 (conj B16 (conj B17 (conj A18 (conj A19 (conj B20 (conj B21
          (conj B22 (conj B23 (conj B24 (conj B25 (conj A26 (conj (conj B30 (conj B31 B32)) (conj A28 (conj A29
          (conj B29 (conj eq_refl (conj B33 (conj A33 (conj A34 _)))))))))))))))))))))))))))))))))).
  rewrite AWN. exact A35.
Qed.

Lemma sinv_SEQ : forall s1 s2, sinv (iset_head s1 0) -> InflateIeq.SEQ s1 s2 -> sinv (iset_head s2 0).
Proof.
  intros s1 s2 SI SQ. unfold InflateIeq.SEQ, InflateIeq.SEQX in SQ.
  destruct SQ as (EC & ECK & ELN & EOF & EWS & EEX & ELB & EDB & EDY & ALL & AWK & ACD & AWN & ELL & ECL & ECO & EWD
                  & WDW & ESY).
  unfold InflateIeq.icoreq in EC.
  injection EC as Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits
                  Elc Edc Enext Esane Eback Eself.
  unfold sinv, tables_ok, ctab_ok, tables_rep, ctab_rep in *. cbv zeta in *. hsimpl. hsimpl_in SI.
  rewrite ?Emode, ?Ewsize, ?Ewhave, ?Ewnext, ?Elc, ?Edc, ?Enext, ?ALL, ?AWK, ?ACD.
  destruct SI as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & S13).
  split; [exact S1|]. split; [exact S2|]. split; [exact S3|].
  split.
  { intros HC. pose proof (codes_live_codes _ HC) as LC.
    rewrite (ELB (codes_live_lenbits _ HC)), (EDB HC).
    rewrite (tables_okf_ext _ _ _ _ _ (is_codes s2) (is_codes s1)) by exact (ECO LC).
    exact (S4 HC). }
  split.
  { intros HM. assert (LD : InflateIeq.live_dyn (is_mode s1) = true) by (rewrite HM; reflexivity).
    destruct (EDY LD) as (E1 & E2 & E3 & E4). rewrite ?E1, ?E2, ?E3, ?E4.
    destruct (S5 HM) as (X1 & X2 & X3 & X4 & X5).
    split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [exact X4|].
    intros i Hi. rewrite (ELL HM i Hi). exact (X5 i Hi). }
  split.
  { intros HM. assert (LD : InflateIeq.live_dyn (is_mode s1) = true) by (rewrite HM; reflexivity).
    assert (LC : InflateIeq.live_codes (is_mode s1) = true) by (rewrite HM; reflexivity).
    assert (LB : InflateIeq.live_lenbits (is_mode s1) = true) by (rewrite HM; reflexivity).
    destruct (EDY LD) as (E1 & E2 & E3 & E4). rewrite ?E1, ?E2, ?E3, ?E4, (ELB LB).
    destruct (S6 HM) as (X1 & X2 & X3 & X4 & X5).
    split; [exact X1|]. split; [exact X2|]. split; [exact X3|].
    split; [rewrite (ctab_okf_ext _ _ _ (is_codes s2) (is_codes s1)) by exact (ECO LC); exact X4|].
    intros i Hi. rewrite (ECL HM i ltac:(first [solve [clear - Hi; lia]| lia]) (or_intror (proj2 Hi))). exact (X5 i Hi). }
  split.
  { intros HM. assert (L1 : InflateIeq.live_length s1 = true) by (unfold InflateIeq.live_length; rewrite HM; reflexivity).
    assert (L2 : InflateIeq.live_extra (is_mode s1) = true) by (rewrite HM; reflexivity).
    rewrite (ELN (or_introl L1)), (EEX L2). exact (S7 HM). }
  split.
  { intros HM. assert (L1 : InflateIeq.live_length s1 = true) by (unfold InflateIeq.live_length; rewrite HM; reflexivity).
    rewrite (ELN (or_introl L1)). exact (S8 HM). }
  split.
  { intros HM. assert (L1 : InflateIeq.live_length s1 = true) by (unfold InflateIeq.live_length; rewrite HM; reflexivity).
    assert (L2 : InflateIeq.live_extra (is_mode s1) = true) by (rewrite HM; reflexivity).
    assert (L3 : InflateIeq.live_offset (is_mode s1) = true) by (rewrite HM; reflexivity).
    rewrite (ELN (or_introl L1)), (EEX L2), (EOF L3). exact (S9 HM). }
  split.
  { intros HM. assert (L1 : InflateIeq.live_length s1 = true) by (unfold InflateIeq.live_length; rewrite HM; reflexivity).
    assert (L3 : InflateIeq.live_offset (is_mode s1) = true) by (rewrite HM; reflexivity).
    rewrite (ELN (or_introl L1)), (EOF L3). exact (S10 HM). }
  split.
  { intros HM. assert (L1 : InflateIeq.live_length s1 = true)
      by (unfold InflateIeq.live_length; destruct HM as [HM|HM]; rewrite HM; reflexivity).
    rewrite (ELN (or_introl L1)). exact (S11 HM). }
  split.
  { intros HC. pose proof (codes_live_codes _ HC) as LC. pose proof (S4 HC) as T. pose proof (S12 HC) as (R1 & R2).
    rewrite (ELB (codes_live_lenbits _ HC)), (EDB HC).
    unfold tables_okf in T.
    destruct (is_lencode s1) as [o1| |] eqn:ELC1, (is_distcode s1) as [o2| |] eqn:EDC1;
      cbv beta iota in T; try discriminate T.
    - rewrite !Bool.andb_true_iff, !Z.leb_le, Z.eqb_eq in T. destruct T as (((((G1 & G2) & G3) & G4) & TL) & TD).
      split.
      + eapply (rep_ok_ext LENS _ _ _ o2 TL); [| exact R1]. intros i Hi. cbn [cat]. symmetry. apply (ECO LC).
        first [solve [clear - Hi G1 G2 G3 G4; lia]| lia].
      + eapply (rep_ok_ext DISTS _ _ _ (is_next s1 - o2) TD); [| exact R2].
        intros i Hi. cbn [cat]. symmetry. apply (ECO LC). first [solve [clear - Hi G1 G2 G3 G4; lia]| lia].
    - split; [exact R1| exact R2]. }
  { intros HM. assert (LC : InflateIeq.live_codes (is_mode s1) = true) by (rewrite HM; reflexivity).
    assert (LB : InflateIeq.live_lenbits (is_mode s1) = true) by (rewrite HM; reflexivity).
    rewrite (ELB LB). destruct (S6 HM) as (_ & _ & _ & T & _). pose proof (S13 HM) as R.
    unfold ctab_okf in T. destruct (is_lencode s1) as [o| |] eqn:ELC1; cbv beta iota in T; try discriminate T.
    destruct o; cbv beta iota in T; try discriminate T.
    rewrite Bool.andb_true_iff, Z.leb_le in T. destruct T as (TL & _).
    eapply (rep_ok_ext CODES _ _ _ (is_next s1) TL); [| exact R]. intros i Hi. cbn [cat]. symmetry. apply (ECO LC).
    first [solve [clear - Hi; lia]| lia]. }
Qed.

(** THE CARRIER ON THE TWIN *)
Lemma CAR_SEQ : forall s1 s2, CAR s1 -> InflateIeq.SEQ s1 s2 -> ZiRepP.isk_ranges s2 -> CAR s2.
Proof.
  intros s1 s2 (((SR & BH & WN) & SI & B39 & CK) & WC & WB15 & WL & LX) SQ RG.
  pose proof SQ as SQ'. unfold InflateIeq.SEQ, InflateIeq.SEQX in SQ'.
  destruct SQ' as (EC & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AWN & _).
  pose proof EC as EC'. unfold InflateIeq.icoreq in EC'.
  injection EC' as Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits
                   Elc Edc Enext Esane Eback Eself.
  split; [| split; [| split; [| split]]].
  - split; [| split; [| split]].
    + split; [| split].
      * exact (SRNGq_SEQ s1 s2 SR EC AWN RG).
      * hsimpl. hsimpl_in BH. rewrite Ebits, Ehold. exact BH.
      * hsimpl. hsimpl_in WN. rewrite Ewblk, AWN, Ewbits, Ewsize. exact WN.
    + exact (sinv_SEQ s1 s2 SI SQ).
    + hsimpl. hsimpl_in B39. rewrite Ebits. exact B39.
    + unfold cks, ck_adl. intros; exact I.
  - unfold WCL in *. rewrite Ewbits, Ewrap, Emode, Ewblk. exact WC.
  - rewrite Ewbits. exact WB15.
  - unfold WLOW in *. rewrite Ewrap. exact WL.
  - unfold LXSw in *. rewrite Emode, Ewrap, Ewbits, Eflags, Ehd, Eback. exact LX.
Qed.

(** ** the representation's state facts from the carrier (J6U's exit state: CAR by InflateCarInflate.car_p) *)
Lemma isk_ranges_of_car : forall s, CAR s -> ZiRepP.isk_ranges s.
Proof.
  intros s (((SR & BH & _) & _) & _). unfold SRNGq, ARRB in SR. hsimpl_in SR. hsimpl_in BH.
  destruct SR as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18
                  & A19 & A20 & A21 & A22 & A23 & A24 & A25 & A26 & (R1 & R2 & R3) & A28 & A29 & A30 & A31 & A32 & _).
  unfold ZiRepP.isk_ranges.
  repeat match goal with |- _ /\ _ => split end.
  all: first [assumption | lia].
Qed.

Lemma isk_inv_of_car : forall s s0 S W, CAR s -> ZiRepP.isk_inv s0 S W ->
  is_window_blk s = is_window_blk s0 -> arr_len (is_window s) = arr_len (is_window s0) -> ZiRepP.isk_inv s S W.
Proof.
  intros s s0 S W (((SR & _ & WN) & SI & _) & _) IV EWB EWL.
  unfold SRNGq in SR. unfold sinv in SI. cbv zeta in SI. hsimpl_in SR. hsimpl_in WN. hsimpl_in SI.
  destruct SR as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A34 & _).
  destruct SI as (S1 & S2 & _).
  unfold ZiRepP.isk_inv in *. destruct IV as (V1 & V2 & V3 & V4 & V5 & V6 & V7 & V8).
  assert (NB : W <> 0 -> is_window_blk s <> None) by (intros HW E; apply HW; apply (proj2 V4); rewrite <- EWB; exact E).
  split; [exact V1|]. split; [exact V2|]. split; [exact V3|].
  split; [rewrite EWB; exact V4|].
  split.
  { intros HW. destruct (V5 HW) as (_ & _ & P1 & P2). pose proof (NB HW) as NB'.
    destruct (is_window_blk s) as [b|]; [| exfalso; apply NB'; reflexivity]. destruct WN as (WL & _).
    split; [lia|]. split; [exact WL|]. rewrite EWL. split; [exact P1| exact P2]. }
  split.
  { destruct (is_window_blk s) as [b|] eqn:EB.
    - destruct WN as (WL & [WS|WS]); [left; exact WS| right].
      split; [intros W0; apply (proj1 V4) in W0; rewrite <- EWB in W0; discriminate W0| rewrite WL; exact WS].
    - left. exact (proj2 WN). }
  split; [intros _; lia| exact A34].
Qed.

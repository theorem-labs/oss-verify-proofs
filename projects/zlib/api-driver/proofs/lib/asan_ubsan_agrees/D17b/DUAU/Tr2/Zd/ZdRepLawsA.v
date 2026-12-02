(*                      (                    ;            's YES          , the     's word           /          ; api r2         ,
   ASAN+UBSAN pin             82286177, lps         ):                              , the AU twin of the 11-15 Both text below, by the shared
                  (                               +                , then               ).
   RETARGET r1: none.                wrote a .rt identical to the port: the text names no image value. SPEED (    , as         's ASan twin                           ):
   srep_defA_at_keep's nine array conjuncts are one sentence each (Local Ltac ck_arrA); the 11-15 `repeat (split; ..)`
   took 3.66 s as one sentence. No statement changes.
   PROVISIONAL (    ): built over my published, unplaced Zi/ZiRepLawsA           *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* pc-inflate (the ASan librep instance, ZdRepA's laws r0,           ,          ): LibRepA's named laws for the
   concrete srep_defA (DUA/Zd/ZdRepA): SREP_DEF_FRAME_A, SREP_DEF_MAP_A, SREP_DEF_CUR_A, SREP_DEF_CUR_FRAME_A,
   SREP_DEF_HA_A. The transport kit is ZiRepLawsA's. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState TreeModel DeflateDeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import ZiRepLawsA.   (* the kit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.

(** DEQs keeps the block ids and the header id *)
Lemma DEQs_ids : forall s s', ZdDeqU.DEQs s s' ->
  ds_self_blk s' = ds_self_blk s /\ ds_window_blk s' = ds_window_blk s /\ ds_prev_blk s' = ds_prev_blk s
  /\ ds_head_blk s' = ds_head_blk s /\ ds_pending_buf_blk s' = ds_pending_buf_blk s /\ ds_gzhead s' = ds_gzhead s.
Proof.
  intros s s' (DR & _). unfold DREL, DRELh in DR. destruct DR as (CQ & _). unfold dcoreq in CQ.
  injection CQ. intros. repeat split; assumption.
Qed.

(** the z_stream part, under agreement on its 112 bytes *)
Lemma zsrepA_keep : forall mok za zf (m m' : mem) pv S z, ZRepA.zsrepA mok za zf m pv S z ->
  agree_on m m' pv (pv + 112) -> ZRepA.zsrepA mok za zf m' pv S z.
Proof.
  intros mok za zf m m' pv S z ZS AZ.
  destruct ZS as (Zst & Zza & Zzf & Zop & Zti & Zto & Zdt & Zad & (ma & MOK & Zmsg)
                  & (ni & ai & no & ao & rs & C1 & C2 & C3 & C4 & C5) & R1 & R2 & R3 & R4 & P0 & P8 & P256).
  split; [rwkA AZ|]. split; [rwkA AZ|]. split; [rwkA AZ|]. split; [rwkA AZ|]. split; [rwkA AZ|].
  split; [rwkA AZ|]. split; [rwkA AZ|]. split; [rwkA AZ|].
  split; [exists ma; split; [exact MOK| rwkA AZ]|].
  split; [exists ni, ai, no, ao, rs; split; [rwkA AZ| split; [rwkA AZ| split; [rwkA AZ| split; [rwkA AZ| rwkA AZ]]]]|].
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj P0 (conj P8 P256)))))).
Qed.

(** the five ranges lie in the blocks the state's ids name *)
Lemma grant_fp : forall L ids b S n, ZRepA.grant_atA 32 L b S n -> In b ids ->
  forall a, S <= a < S + n -> fp_blksA L ids a.
Proof.
  intros L ids b S n (blk & HL & ES & RS) Hin a Ha. exists b, blk. split; [exact Hin|]. split; [exact HL|].
  unfold ArmStmtA.ab3_addr, ArmStmtA.ab3_size. lia.
Qed.
Lemma sgrant_fp : forall L ids ob S n, sgrant_atA 32 L ob S n -> (forall b, ob = Some b -> In b ids) ->
  forall a, S <= a < S + n -> fp_blksA L ids a.
Proof. intros L ids ob S n (b & Eb & G) HI. apply (grant_fp L ids b S n G). apply HI. exact Eb. Qed.

Lemma in_def_blks : forall st,
  In (ds_self_blk st) (def_blksA st)
  /\ (forall b, ds_window_blk st = Some b -> In b (def_blksA st))
  /\ (forall b, ds_prev_blk st = Some b -> In b (def_blksA st))
  /\ (forall b, ds_head_blk st = Some b -> In b (def_blksA st))
  /\ (forall b, ds_pending_buf_blk st = Some b -> In b (def_blksA st)).
Proof.
  intros st. unfold def_blksA, oblkA. split; [left; reflexivity|].
  split; [intros b E; rewrite E; right; apply in_or_app; left; left; reflexivity|].
  split; [intros b E; rewrite E; right; apply in_or_app; right; apply in_or_app; left; left; reflexivity|].
  split; [intros b E; rewrite E; right; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; left; reflexivity|].
  intros b E; rewrite E; right; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; left; reflexivity.
Qed.

(** one scalar-array cell group kept under agreement on the struct (     split of srep_defA_at_keep's array conjuncts) *)
Local Ltac ck_arrA AS := eapply cells_keepK; [lia| lia| cbn; lia| eapply agree_on_sub; [exact AS| lia| lia]| eassumption].

(** the representation at its witnesses, given the z_stream part and its writability at m', and agreement on the struct,
    the four arrays and the shadow of all six ranges *)
Lemma srep_defA_at_keep : forall m m' L HA pv z ds S p gh,
  srep_defA_at_hz (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) 32 m L HA pv z ds S p gh ->
  ZRepA.zsrepA zmsg_defA (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) m' pv S z ->
  Mem.wr_at psegs m' pv 112 ->
  (forall P n, (P, n) = (S, DS_SIZE_A) \/ (P, n) = (DSLayout.p_window p, arr_len (ds_window ds))
               \/ (P, n) = (DSLayout.p_prev p, 2 * arr_len (ds_prev ds))
               \/ (P, n) = (DSLayout.p_head p, 2 * arr_len (ds_head ds))
               \/ (P, n) = (DSLayout.p_pending_buf p, arr_len (ds_pending_buf ds)) -> agree_on m m' P (P + n)) ->
  (forall P n, (P, n) = (pv, 112) \/ (P, n) = (S, DS_SIZE_A) \/ (P, n) = (DSLayout.p_window p, arr_len (ds_window ds))
               \/ (P, n) = (DSLayout.p_prev p, 2 * arr_len (ds_prev ds))
               \/ (P, n) = (DSLayout.p_head p, 2 * arr_len (ds_head ds))
               \/ (P, n) = (DSLayout.p_pending_buf p, arr_len (ds_pending_buf ds)) ->
     forall a, P <= a < P + n -> m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))) ->
  srep_defA_at_hz (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) 32 m' L HA pv z ds S p gh.
Proof.
  intros m m' L HA pv z ds S p gh
         (ZS & EP & S0 & S8 & SB & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HA' & PB & BL & WR & AP & IV & SH)
         ZS' WP' AG XS.
  pose proof IV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & S16 & SH0 & SHT & SAM & W16 & WH0 & WT & WAM & P16 & PH0 & PT & PAM
                    & H16 & HH0 & HT & HAM & B16 & BH0 & BT & BAM & _).
  pose proof DZ as (WB1 & HB1 & WS & _ & HS & _ & _ & LB & _ & WL & PL & HL & BL' & _).
  assert (AS : agree_on m m' S (S + DS_SIZE_A)) by (apply AG; left; reflexivity).
  assert (AW : agree_on m m' (DSLayout.p_window p) (DSLayout.p_window p + arr_len (ds_window ds)))
    by (apply AG; right; left; reflexivity).
  assert (AP' : agree_on m m' (DSLayout.p_prev p) (DSLayout.p_prev p + 2 * arr_len (ds_prev ds)))
    by (apply AG; right; right; left; reflexivity).
  assert (AH : agree_on m m' (DSLayout.p_head p) (DSLayout.p_head p + 2 * arr_len (ds_head ds)))
    by (apply AG; right; right; right; left; reflexivity).
  assert (AB : agree_on m m' (DSLayout.p_pending_buf p) (DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds)))
    by (apply AG; right; right; right; right; reflexivity).
  assert (P2W : 0 < 2 ^ ds_w_bits ds) by (apply Z.pow_pos_nonneg; lia).
  assert (P2H : 0 < 2 ^ ds_hash_bits ds) by (apply Z.pow_pos_nonneg; lia).
  assert (P2L : 0 < 2 ^ (ds_hash_bits ds - 1)) by (apply Z.pow_pos_nonneg; lia).
  unfold DS_SIZE_A, DS6a.ds6a_SIZE in *.
  split; [exact ZS'|]. split; [exact EP|]. split; [exact S0|]. split; [exact S8|]. split; [exact SB|]. split; [exact GZ|].
  split; [unfold DS6a.ds6a_scalars in *; eapply fields_keepK;
          [exact SC| exact DSLayout.dsl_layout_within| lia| unfold DSLayout.dsl_SIZE; lia| exact AS]|].
  split.
  { unfold DS6a.ds6a_arrays, DSLayout.dsl_arrays in *.
    destruct AR as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
    (*      (as         's ASan twin                           ): one sentence per array; the `repeat (split; ..)` took
       3.66 s as one sentence here *)
    split; [ck_arrA AS|]. split; [ck_arrA AS|]. split; [ck_arrA AS|]. split; [ck_arrA AS|].
    split; [ck_arrA AS|]. split; [ck_arrA AS|]. split; [ck_arrA AS|]. split; [ck_arrA AS|].
    ck_arrA AS. }
  split; [exact TL|]. split; [exact RG|]. split; [exact DZ|]. split; [exact BY|].
  split; [unfold DS6a.ds6a_windowA in *; eapply cells_keepK; [lia| lia| cbn; lia| | exact WA];
          replace (DSLayout.p_window p + 1 * arr_len (ds_window ds)) with (DSLayout.p_window p + arr_len (ds_window ds)) by lia;
          exact AW|].
  split; [unfold DS6a.ds6a_prevA in *; eapply cells_keepK; [lia| lia| cbn; lia| exact AP'| exact PA]|].
  split; [unfold DS6a.ds6a_headA in *; eapply cells_keepK; [lia| lia| cbn; lia| exact AH| exact HA']|].
  split; [unfold DS6a.ds6a_pendA in *; eapply cells_keepK; [lia| lia| cbn; lia| | exact PB];
          replace (DSLayout.p_pending_buf p + 1 * arr_len (ds_pending_buf ds))
            with (DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds)) by lia; exact AB|].
  split; [exact BL|].
  split.
  { destruct WR as (W1 & W2 & W3 & W4 & W5 & W6).
    split; [eapply wr_at_keepK; [exact W1| exact AS]|]. split; [eapply wr_at_keepK; [exact W2| exact AW]|].
    split; [eapply wr_at_keepK; [exact W3| exact AP']|]. split; [eapply wr_at_keepK; [exact W4| exact AH]|].
    split; [eapply wr_at_keepK; [exact W5| exact AB]|]. rewrite EP. exact WP'. }
  split; [exact AP|]. split; [exact IV|].
  destruct SH as (X1 & X2 & X3 & X4 & X5 & X6).
  assert (M8 : forall q, q mod 16 = 0 -> q mod 8 = 0) by (intros q Hq; clear - Hq; Z.div_mod_to_equations; lia).
  pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZP0 & ZP8 & ZP256).
  split; [rewrite EP in *; eapply shz0_keepK; [lia| exact ZP8| lia| exact X1| apply XS; left; reflexivity]|].
  split; [eapply shz0_keepK; [lia| apply M8; exact S16| unfold DS_SIZE_A, DS6a.ds6a_SIZE; lia| exact X2
                             | apply XS; right; left; reflexivity]|].
  split; [eapply shz0_keepK; [lia| apply M8; exact W16| lia| exact X3| apply XS; right; right; left; reflexivity]|].
  split; [eapply shz0_keepK; [lia| apply M8; exact P16| lia| exact X4| apply XS; right; right; right; left; reflexivity]|].
  split; [eapply shz0_keepK; [lia| apply M8; exact H16| lia| exact X5| apply XS; right; right; right; right; left; reflexivity]|].
  eapply shz0_keepK; [lia| apply M8; exact B16| lia| exact X6| apply XS; right; right; right; right; right; reflexivity].
Qed.

(** the five ranges of a represented state, inside its footprint *)
Lemma srep_defA_ranges : forall L s st S p, dsk_blocksA 32 L s S p ->
  ds_self_blk s = ds_self_blk st -> ds_window_blk s = ds_window_blk st -> ds_prev_blk s = ds_prev_blk st ->
  ds_head_blk s = ds_head_blk st -> ds_pending_buf_blk s = ds_pending_buf_blk st ->
  forall P n, (P, n) = (S, DS_SIZE_A) \/ (P, n) = (DSLayout.p_window p, arr_len (ds_window s))
              \/ (P, n) = (DSLayout.p_prev p, 2 * arr_len (ds_prev s))
              \/ (P, n) = (DSLayout.p_head p, 2 * arr_len (ds_head s))
              \/ (P, n) = (DSLayout.p_pending_buf p, arr_len (ds_pending_buf s)) ->
  forall a, P <= a < P + n -> fp_blksA L (def_blksA st) a.
Proof.
  intros L s st S p (G1 & G2 & G3 & G4 & G5 & _) E1 E2 E3 E4 E5 P n HPn.
  destruct (in_def_blks st) as (I1 & I2 & I3 & I4 & I5).
  destruct HPn as [E|[E|[E|[E|E]]]]; injection E as -> ->.
  - apply (grant_fp L _ (ds_self_blk s) S _ G1). rewrite E1. exact I1.
  - apply (sgrant_fp L _ (ds_window_blk s) _ _ G2). intros b Eb. apply I2. rewrite <- E2. exact Eb.
  - apply (sgrant_fp L _ (ds_prev_blk s) _ _ G3). intros b Eb. apply I3. rewrite <- E3. exact Eb.
  - apply (sgrant_fp L _ (ds_head_blk s) _ _ G4). intros b Eb. apply I4. rewrite <- E4. exact Eb.
  - apply (sgrant_fp L _ (ds_pending_buf_blk s) _ _ G5). intros b Eb. apply I5. rewrite <- E5. exact Eb.
Qed.

(** each of the five ranges and the z_stream lie below 2^47 / 2^64 *)
Lemma srep_defA_bounds : forall ds S p, dsk_invA ds S p -> dsizesA ds ->
  forall P n, (P, n) = (S, DS_SIZE_A) \/ (P, n) = (DSLayout.p_window p, arr_len (ds_window ds))
              \/ (P, n) = (DSLayout.p_prev p, 2 * arr_len (ds_prev ds))
              \/ (P, n) = (DSLayout.p_head p, 2 * arr_len (ds_head ds))
              \/ (P, n) = (DSLayout.p_pending_buf p, arr_len (ds_pending_buf ds)) ->
  0 <= P /\ P + n <= 2^47.
Proof.
  intros ds S p IV DZ P n HPn.
  pose proof IV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & S16 & SH0 & SHT & SAM & W16 & WH0 & WT & WAM & P16 & PH0 & PT & PAM
                    & H16 & HH0 & HT & HAM & B16 & BH0 & BT & BAM & _).
  unfold DS_SIZE_A, DS6a.ds6a_SIZE in *.
  destruct HPn as [E|[E|[E|[E|E]]]]; injection E as -> ->; lia.
Qed.

Theorem srep_defA_frame : SREP_DEF_FRAME_A srep_defA.
Proof.
  intros m m' L HA pv z st (s & DQ & (S & p & gh & AT) & R4 & LG & SY) AG.
  destruct (DEQs_ids _ _ DQ) as (E1 & E2 & E3 & E4 & E5 & E6).
  pose proof AT as (ZS & EP & _ & _ & _ & _ & _ & _ & _ & _ & DZ & _ & _ & _ & _ & _ & BL & WR & _ & IV & _).
  pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZP0 & ZP8 & ZP256).
  pose proof (srep_defA_ranges L s st S p BL E1 E2 E3 E4 E5) as FR.
  pose proof (srep_defA_bounds s S p IV DZ) as BD.
  assert (KP : forall a, 0 <= a < 2^64 -> (fp_strmA pv a \/ fp_blksA L (def_blksA st) a) -> m' (Mem.wa a) = m (Mem.wa a)).
  { intros a Ha R. apply (proj1 (AG a Ha ltac:(left; exact R))). }
  assert (KX : forall a', 0 <= a' < 2^64 -> (fp_strmA pv a' \/ fp_blksA L (def_blksA st) a') ->
                 m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))).
  { intros a' Ha R. apply (proj1 (AG (shadow_of a') (shadow_of_range a' Ha) ltac:(right; exists a'; split; [exact R| reflexivity]))). }
  assert (AZ : agree_on m m' pv (pv + 112)) by (intros x Hx; apply KP; [lia| left; unfold fp_strmA; lia]).
  exists s. split; [exact DQ|]. split; [| exact (conj R4 (conj LG SY))]. exists S, p, gh.
  apply (srep_defA_at_keep m m' L HA pv z s S p gh AT).
  - exact (zsrepA_keep _ _ _ m m' pv S z ZS AZ).
  - destruct WR as (_ & _ & _ & _ & _ & W6). rewrite EP in W6. exact (wr_at_keepK _ m m' pv 112 W6 AZ).
  - intros P n HPn x Hx. destruct (BD P n HPn) as [B0 B1]. apply KP; [lia| right; exact (FR P n HPn x Hx)].
  - intros P n HPn a Ha. destruct HPn as [E|HPn].
    + injection E as -> ->. apply KX; [lia| left; unfold fp_strmA; lia].
    + destruct (BD P n HPn) as [B0 B1]. apply KX; [lia| right; exact (FR P n HPn a Ha)].
Qed.

(** the block map: only the ids the state names *)
Theorem srep_defA_map : SREP_DEF_MAP_A srep_defA.
Proof.
  intros m L L' HA pv z st (s & DQ & (S & p & gh & AT) & R4 & LG & SY) HL.
  destruct (DEQs_ids _ _ DQ) as (E1 & E2 & E3 & E4 & E5 & E6).
  destruct (in_def_blks st) as (I1 & I2 & I3 & I4 & I5).
  assert (ED : def_blksA s = def_blksA st) by (unfold def_blksA; rewrite E1, E2, E3, E4, E5; reflexivity).
  exists s. split; [exact DQ|]. split; [| exact (conj R4 (conj LG SY))]. exists S, p, gh.
  destruct AT as (ZS & EP & S0 & S8 & SB & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HA' & PB & BL & WR & AP & IV & SH).
  refine (conj ZS (conj EP (conj S0 (conj S8 (conj SB (conj GZ (conj SC (conj AR (conj TL (conj RG (conj DZ (conj BY
          (conj WA (conj PA (conj HA' (conj PB (conj _ (conj WR (conj AP (conj IV SH)))))))))))))))))))).
  destruct BL as (G1 & G2 & G3 & G4 & G5 & BO).
  assert (GR : forall b P n, In b (def_blksA st) -> ZRepA.grant_atA 32 L b P n -> ZRepA.grant_atA 32 L' b P n).
  { intros b P n Hb (blk & HB & EP' & RP). exists blk. rewrite (HL b Hb). exact (conj HB (conj EP' RP)). }
  assert (SG : forall ob P n, (forall b, ob = Some b -> In b (def_blksA st)) -> sgrant_atA 32 L ob P n -> sgrant_atA 32 L' ob P n).
  { intros ob P n HI (b & Eb & G). exists b. split; [exact Eb| apply GR; [apply HI; exact Eb| exact G]]. }
  split; [apply GR; [rewrite E1; exact I1| exact G1]|].
  split; [apply SG; [intros b Eb; apply I2; rewrite <- E2; exact Eb| exact G2]|].
  split; [apply SG; [intros b Eb; apply I3; rewrite <- E3; exact Eb| exact G3]|].
  split; [apply SG; [intros b Eb; apply I4; rewrite <- E4; exact Eb| exact G4]|].
  split; [apply SG; [intros b Eb; apply I5; rewrite <- E5; exact Eb| exact G5]|].
  intros b blk Hb HB. apply (BO b blk Hb). rewrite ED in Hb. rewrite <- (HL b Hb). exact HB.
Qed.

(** the cursor cells are words *)
Theorem srep_defA_cur : SREP_DEF_CUR_A srep_defA.
Proof.
  intros m L HA pv z st (s & DQ & (S & p & gh & ZS & _) & _).
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (ni & ai & no & ao & rs & C1 & C2 & C3 & C4 & C5) & _).
  exists ni, ai, no, ao. unfold zs_curwA. exact (conj C1 (conj C2 (conj C3 C4))).
Qed.

(** the header map: read only at the state's gzhead id *)
Theorem srep_defA_ha : SREP_DEF_HA_A srep_defA.
Proof.
  intros m L HA HA' pv z st (s & DQ & (S & p & gh & AT) & R4 & LG & SY) EH.
  destruct (DEQs_ids _ _ DQ) as (E1 & E2 & E3 & E4 & E5 & E6).
  exists s. split; [exact DQ|]. split; [| exact (conj R4 (conj LG SY))]. exists S, p, gh.
  destruct AT as (ZS & EP & S0 & S8 & SB & GZ & REST).
  refine (conj ZS (conj EP (conj S0 (conj S8 (conj SB (conj _ REST)))))).
  unfold ZRepA.gzh_addrA in *. rewrite E6 in *.
  case_eq (ds_gzhead st =? 0); intros E0; rewrite E0 in GZ; [exact GZ|].
  destruct GZ as (P & HAa & R). rewrite EH. exact (conj P (conj HAa R)).
Qed.

(** rewriting only the cursor cells *)
Theorem srep_defA_cur_frame : SREP_DEF_CUR_FRAME_A srep_defA.
Proof.
  intros m m' L HA pv z st (s & DQ & (S & p & gh & AT) & R4 & LG & SY) AG (ni' & ai' & no' & ao' & CUR').
  destruct (DEQs_ids _ _ DQ) as (E1 & E2 & E3 & E4 & E5 & E6).
  pose proof AT as (ZS & EP & _ & _ & _ & _ & _ & _ & _ & _ & DZ & _ & _ & _ & _ & _ & BL & WR & _ & IV & _).
  pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZP0 & ZP8 & ZP256).
  pose proof (srep_defA_ranges L s st S p BL E1 E2 E3 E4 E5) as FR.
  pose proof (srep_defA_bounds s S p IV DZ) as BD.
  assert (KN : forall x, pv <= x < pv + 112 -> ~ cur_ivlA pv x -> m' (Mem.wa x) = m (Mem.wa x)).
  { intros x Hx N. apply (proj1 (AG x ltac:(lia) ltac:(left; split; [unfold fp_strmA; lia| exact N]))). }
  assert (KB : forall a, 0 <= a < 2^64 -> fp_blksA L (def_blksA st) a -> m' (Mem.wa a) = m (Mem.wa a)).
  { intros a Ha R. apply (proj1 (AG a Ha ltac:(right; left; exact R))). }
  assert (KX : forall a', 0 <= a' < 2^64 -> (fp_strmA pv a' \/ fp_blksA L (def_blksA st) a') ->
                 m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))).
  { intros a' Ha R. apply (proj1 (AG (shadow_of a') (shadow_of_range a' Ha) ltac:(right; right; exists a'; split; [exact R| reflexivity]))). }
  exists s. split; [exact DQ|]. split; [| exact (conj R4 (conj LG SY))]. exists S, p, gh.
  apply (srep_defA_at_keep m m' L HA pv z s S p gh AT).
  - exact (zsrepA_keep_cur _ _ _ m m' pv S z ni' ai' no' ao' ZS KN CUR').
  - destruct WR as (_ & _ & _ & _ & _ & W6). rewrite EP in W6. exact (wr_at_strm_cur m m' pv _ _ _ _ W6 KN CUR').
  - intros P n HPn x Hx. destruct (BD P n HPn) as [B0 B1]. apply KB; [lia| exact (FR P n HPn x Hx)].
  - intros P n HPn a Ha. destruct HPn as [E|HPn].
    + injection E as -> ->. apply KX; [lia| left; unfold fp_strmA; lia].
    + destruct (BD P n HPn) as [B0 B1]. apply KX; [lia| right; exact (FR P n HPn a Ha)].
Qed.

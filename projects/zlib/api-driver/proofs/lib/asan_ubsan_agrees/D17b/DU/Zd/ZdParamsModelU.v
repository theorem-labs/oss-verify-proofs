(*        (          ; s3's ask on TEAM-BOARD       ): a WALK-FREE home for the MODEL-level items of
   DU/Zd/ZdParamsU (       's deflateParams text), so that the A lifts (DUA/Zd/ZdParamsA9 / A13 / A14) need not wait
   for U's walks: ZdParamsU imports ZdParamsRawU and ZdReset2U.
   This text imports no walk: spec/zmodel, DslSpec/ZArmsD (the guard's two tests), ZdRepU (the model triple's names),
   ZdDeqU / ZdDeqBaseU / ZdDeqParamsU / ZdTwinU (the twin relation). NEW.

   THESE ARE COPIES, word for word, of ZdParamsU's items of the same names (twin16, twin16_len, twin16_range,
   deqs_twin16, head16, deqs_set_strm, dp_switch_eq, dpm_bad, dpm_noflush, dpm_flush, pflush_true, sw_R, d2_window,
   zs_call_oc) and of what they stand on (norm16, prev_agree16, dp_row, sw_eqs). ZdParamsU keeps its own for now: 20
   texts cite them as `ZdParamsU.x`. The table-row functions cfg_good / cfg_lazy / cfg_nice / cfg_chain and
   cfg_row_range are copies too (the originals sit in the raw walks ZdReset2RawU / ZdParamsRawU); the bodies are the
   same, so every item here is convertible with ZdParamsU's. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateInvHash DeflateParams DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeqBaseU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeqParamsU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU.
Import ListNotations.
Open Scope Z_scope.

(* ===================================================================== *)
(** ** the configuration table's row (ZdReset2RawU's four functions, ZdParamsRawU's range) *)

Definition cfg_good (l : Z) : Z := fst (fst (fst (DeflateLz.configuration_table l))).
Definition cfg_lazy (l : Z) : Z := snd (fst (fst (DeflateLz.configuration_table l))).
Definition cfg_nice (l : Z) : Z := snd (fst (DeflateLz.configuration_table l)).
Definition cfg_chain (l : Z) : Z := snd (DeflateLz.configuration_table l).

(** the row's fields are u16 *)
Lemma cfg_row_range : forall l, 0 <= l <= 9 ->
  0 <= cfg_good l < 2^16 /\ 0 <= cfg_lazy l < 2^16 /\ 0 <= cfg_nice l < 2^16 /\ 0 <= cfg_chain l < 2^16.
Proof.
  intros l Hl.
  assert (D : l = 0 \/ l = 1 \/ l = 2 \/ l = 3 \/ l = 4 \/ l = 5 \/ l = 6 \/ l = 7 \/ l = 8 \/ l = 9) by lia.
  destruct D as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]; vm_compute; repeat split; discriminate.
Qed.

(** the table row the switch stores (deflateParams_switch's level branch, without the slide / clear) *)
Definition dp_row (X : deflate_state) (nl : Z) : deflate_state :=
  set_max_chain_length (set_nice_match (set_good_match (set_max_lazy_match (set_level X nl) (cfg_lazy nl)) (cfg_good nl))
                                       (cfg_nice nl)) (cfg_chain nl).

(* ===================================================================== *)
(** ** the twin's prev[] as u16 values (the walk slides the 16-bit cells; srep_def's twin may hold any Z there) *)

Definition norm16 (a : arr) : arr := arr_init (arr_len a) (fun i => arr_get a i mod 65536).
Definition twin16 (X : deflate_state) : deflate_state := set_prev X (norm16 (ds_prev X)).

Lemma twin16_range : forall X i, 0 <= arr_get (ds_prev (twin16 X)) i < 65536.
Proof. intros X i. unfold twin16, norm16. cbn [ds_prev set_prev]. rewrite arr_get_init. apply Z.mod_pos_bound. lia. Qed.

(** the normalised twin keeps prev's length *)
Lemma twin16_len : forall X, arr_len (ds_prev (twin16 X)) = arr_len (ds_prev X).
Proof. intros X. unfold twin16, norm16. cbn [ds_prev set_prev]. apply arr_len_init. Qed.

Lemma prev_agree16 : forall Ins str ws p1 p2, prev_agree Ins str ws p1 p2 -> 0 < ws ->
  (forall i, 0 <= i < ws -> 0 <= arr_get p1 i < 65536) -> prev_agree Ins str ws p1 (norm16 p2).
Proof.
  intros Ins str ws p1 p2 H Hws R q Hq Hs. unfold norm16. rewrite arr_get_init. rewrite (H q Hq Hs).
  apply Z.mod_small. apply R. apply Z.mod_pos_bound. lia.
Qed.

(** the model state's DEQs to the normalised twin: prev agrees where it agreed (the model's values are u16: dcells) *)
Lemma deqs_twin16 : forall Y X, DEQs Y X -> 0 < ds_w_size Y -> DEQs Y (twin16 X).
Proof.
  intros Y X (DR & HZ0 & P0 & BS & LA & DC & SH) Wp.
  pose proof DC as (_ & DCP & _).
  split; [| split; [| exact (conj P0 (conj BS (conj LA (conj DC SH))))]].
  - unfold DREL, DRELh in *. destruct DR as (CORE & MS & PM & LENS & HD & WIN & PB & SB & FL & FD & FB & PRV).
    refine (conj CORE (conj MS (conj PM (conj LENS (conj HD (conj WIN (conj PB (conj SB (conj FL (conj FD (conj FB _))))))))))).
    intros L0. destruct (PRV L0) as (Ins & HC & PA). exists Ins. split; [exact HC|].
    unfold twin16. cbn [ds_prev set_prev]. apply prev_agree16; [exact PA | exact Wp | exact DCP].
  - (* zlib 1.4 (the HZ restatement): the pair reads the twin only through its prev, in the raw agreement *)
    destruct HZ0 as [HN HR]. split; [| exact HR].
    intros L0 M2. destruct (HN L0 M2) as (Ins & HC & HB & HE & PA).
    exists Ins. split; [exact HC | split; [exact HB | split; [exact HE |]]].
    unfold twin16. cbn [ds_prev set_prev]. apply prev_agree16; [exact PA | exact Wp | exact DCP].
Qed.

(** the twin's head is u16 where the model's is (DREL's head agreement) *)
Lemma head16 : forall X Y, DEQs X Y -> forall i, 0 <= i < ds_hash_size Y -> 0 <= arr_get (ds_head Y) i < 65536.
Proof.
  intros X Y DQ i Hi. pose proof DQ as (DR & _ & _ & _ & _ & (_ & _ & DCH) & _).
  assert (EH : ds_hash_size Y = ds_hash_size X) by ZdTwinU.deq_eq DQ. rewrite EH in Hi.
  destruct DR as (_ & _ & _ & _ & AG & _). rewrite (AG i Hi). exact (DCH i Hi).
Qed.

Lemma deqs_set_strm : forall X Y c, DEQs X Y -> DEQs (set_strm X c) (set_strm Y c).
Proof.
  intros X Y c DQ. pose proof DQ as (DR & _).
  apply (DEQs_by X Y (set_strm X c) (set_strm Y c) DQ); [apply set_strm_relh; exact DR | reflexivity | reflexivity |].
  pose proof DQ as (_ & _ & _ & _ & _ & _ & _ & GZ0). apply (deq_gze_keep _ _ _ _ GZ0); destruct X, Y; reflexivity.
Qed.

(* ===================================================================== *)
(** ** the model's switch, as the code runs it *)

Lemma dp_switch_eq : forall X nl st,
  DeflateParams.deflateParams_switch X nl st =
  if ds_level X =? nl then set_strategy X st
  else set_strategy (dp_row (if (ds_level X =? 0) && negb (ds_matches X =? 0)
                             then set_matches (if ds_matches X =? 1 then slide_hash X else clear_hash X) 0 else X) nl) st.
Proof.
  intros X nl st. unfold DeflateParams.deflateParams_switch, dp_row.
  destruct (Z.eqb (ds_level X) nl); cbn [negb]; [reflexivity|].
  unfold cfg_good, cfg_lazy, cfg_nice, cfg_chain.
  destruct (DeflateLz.configuration_table nl) as [[[g l] n] c]. reflexivity.
Qed.

(* ===================================================================== *)
(** ** the model's three paths (DeflateGz.deflateParams_pm), the switch's scalars *)

Lemma zs_call_oc : forall oc z, zstrm_of_cs (cstrm_of_call (mkZCall [] oc z)) = z.
Proof. intros oc z. destruct z. reflexivity. Qed.

(** bad arguments: Z_STREAM_ERROR, the state as the call left it *)
Lemma dpm_bad : forall gzh ds zc level st nl, deflateStateCheck ds = false -> nl = (if level =? -1 then 6 else level) ->
  (nl < 0 \/ 9 < nl \/ st < 0 \/ 4 < st) ->
  DeflateGz.deflateParams_pm gzh ds zc level st
  = (set_strm ds (cstrm_of_call zc), zret_of_cs (cstrm_of_call zc) Z_STREAM_ERROR).
Proof.
  intros gzh ds zc level st nl CHK Enl BAD. unfold DeflateGz.deflateParams_pm, DeflateGz.deflateParams_pcore. cbv zeta.
  remember (cstrm_of_call zc) as cs eqn:Ecs. clear Ecs.
  replace (deflateStateCheck (set_strm ds cs)) with false by (rewrite <- CHK; reflexivity).
  unfold Z_DEFAULT_COMPRESSION, Z_FIXED. rewrite <- Enl.
  replace ((nl <? 0) || (9 <? nl) || (st <? 0) || (4 <? st)) with true; [reflexivity|].
  symmetry. destruct (Z.ltb_spec nl 0), (Z.ltb_spec 9 nl), (Z.ltb_spec st 0), (Z.ltb_spec 4 st); try reflexivity; lia.
Qed.

(** the switch's scalars: what it keeps, what it sets *)
Lemma sw_eqs : forall s nl st,
  let d := DeflateParams.deflateParams_switch s nl st in
  ds_strm d = ds_strm s /\ ds_status d = ds_status s /\ ds_last_flush d = ds_last_flush s
  /\ ds_block_start d = ds_block_start s /\ ds_bi_valid d = ds_bi_valid s /\ ds_sym_next d = ds_sym_next s
  /\ ds_lit_bufsize d = ds_lit_bufsize s /\ ds_pending_buf_size d = ds_pending_buf_size s
  /\ ds_match_available d = ds_match_available s /\ ds_strategy d = st /\ ds_gzhead d = ds_gzhead s
  /\ (ds_matches d = 0 \/ ds_matches d = ds_matches s)
  /\ (ds_nice_match d = ds_nice_match s \/ ds_nice_match d = cfg_nice nl).
Proof.
  intros s nl st. cbv zeta. rewrite dp_switch_eq. unfold dp_row.
  destruct (ds_level s =? nl).
  - repeat split; first [reflexivity | left; reflexivity | right; reflexivity].
  - destruct ((ds_level s =? 0) && negb (ds_matches s =? 0));
      [destruct (ds_matches s =? 1); [rewrite slide_hash_eq | unfold clear_hash] |];
      repeat split; first [reflexivity | left; reflexivity | right; reflexivity].
Qed.

(** no flush: the switch on the call's state, Z_OK *)
Lemma dpm_noflush : forall gzh ds zc level st nl, deflateStateCheck ds = false -> nl = (if level =? -1 then 6 else level) ->
  0 <= nl <= 9 -> 0 <= st <= 4 ->
  ((st = ds_strategy ds /\ DeflateParams.cfg_func (ds_level ds) = DeflateParams.cfg_func nl) \/ ds_last_flush ds = -2) ->
  DeflateGz.deflateParams_pm gzh ds zc level st
  = (DeflateParams.deflateParams_switch (set_strm ds (cstrm_of_call zc)) nl st, zret_of_cs (cstrm_of_call zc) Z_OK).
Proof.
  intros gzh ds zc level st nl CHK Enl NLR STR NF. unfold DeflateGz.deflateParams_pm, DeflateGz.deflateParams_pcore. cbv zeta.
  remember (cstrm_of_call zc) as cs eqn:Ecs. clear Ecs.
  replace (deflateStateCheck (set_strm ds cs)) with false by (rewrite <- CHK; reflexivity).
  unfold Z_DEFAULT_COMPRESSION, Z_FIXED. rewrite <- Enl.
  replace ((nl <? 0) || (9 <? nl) || (st <? 0) || (4 <? st)) with false
    by (symmetry; destruct (Z.ltb_spec nl 0), (Z.ltb_spec 9 nl), (Z.ltb_spec st 0), (Z.ltb_spec 4 st); try reflexivity; lia).
  change (ds_strategy (set_strm ds cs)) with (ds_strategy ds). change (ds_level (set_strm ds cs)) with (ds_level ds).
  change (ds_last_flush (set_strm ds cs)) with (ds_last_flush ds).
  replace ((negb (st =? ds_strategy ds) || negb (DeflateParams.cfg_func (ds_level ds) =? DeflateParams.cfg_func nl))
           && negb (ds_last_flush ds =? -2)) with false.
  - cbv beta iota. destruct (sw_eqs (set_strm ds cs) nl st) as (E1 & _). cbv zeta in E1. rewrite E1. reflexivity.
  - symmetry. apply andb_false_iff. destruct NF as [(E1 & E2) | E3].
    + left. apply orb_false_intro; apply negb_false_iff, Z.eqb_eq; [exact E1 | exact E2].
    + right. apply negb_false_iff, Z.eqb_eq. exact E3.
Qed.

(** the flush: deflate(strm, Z_BLOCK), then its error, the buffer test, or the switch *)
Lemma dpm_flush : forall gzh ds zc level st nl, deflateStateCheck ds = false -> nl = (if level =? -1 then 6 else level) ->
  0 <= nl <= 9 -> 0 <= st <= 4 ->
  (st <> ds_strategy ds \/ DeflateParams.cfg_func (ds_level ds) <> DeflateParams.cfg_func nl) -> ds_last_flush ds <> -2 ->
  DeflateGz.deflateParams_pm gzh ds zc level st
  = let '(y, zr) := DeflateGz.deflate_gm gzh ds zc Z_BLOCK in
    if zr_rc zr =? Z_STREAM_ERROR then (y, zr)
    else if negb (cs_avail_in (ds_strm y) =? 0) || negb (ds_strstart y - ds_block_start y + ds_lookahead y =? 0)
    then (y, zret_of_cs (ds_strm y) Z_BUF_ERROR)
    else (DeflateParams.deflateParams_switch y nl st, zret_of_cs (ds_strm y) Z_OK).
Proof.
  intros gzh ds zc level st nl CHK Enl NLR STR FL LF. rewrite ZdDeqParamsU.deflate_gm_eq.
  unfold DeflateGz.deflateParams_pm, DeflateGz.deflateParams_pcore. cbv zeta.
  remember (cstrm_of_call zc) as cs eqn:Ecs. clear Ecs.
  replace (deflateStateCheck (set_strm ds cs)) with false by (rewrite <- CHK; reflexivity).
  unfold Z_DEFAULT_COMPRESSION, Z_FIXED. rewrite <- Enl.
  replace ((nl <? 0) || (9 <? nl) || (st <? 0) || (4 <? st)) with false
    by (symmetry; destruct (Z.ltb_spec nl 0), (Z.ltb_spec 9 nl), (Z.ltb_spec st 0), (Z.ltb_spec 4 st); try reflexivity; lia).
  change (ds_strategy (set_strm ds cs)) with (ds_strategy ds). change (ds_level (set_strm ds cs)) with (ds_level ds).
  change (ds_last_flush (set_strm ds cs)) with (ds_last_flush ds).
  replace ((negb (st =? ds_strategy ds) || negb (DeflateParams.cfg_func (ds_level ds) =? DeflateParams.cfg_func nl))
           && negb (ds_last_flush ds =? -2)) with true.
  2: { symmetry. apply andb_true_intro. split.
       - apply orb_true_intro. destruct FL as [N|N]; [left | right]; apply negb_true_iff, Z.eqb_neq; exact N.
       - apply negb_true_iff, Z.eqb_neq. exact LF. }
  cbv beta iota.
  destruct (DeflateGz.deflate_core_g gzh (set_strm ds cs) Z_BLOCK) as [y e]. cbn [fst snd zr_rc zret_of_cs].
  destruct (e =? Z_STREAM_ERROR); [reflexivity|].
  destruct (negb (cs_avail_in (ds_strm y) =? 0) || negb (ds_strstart y - ds_block_start y + ds_lookahead y =? 0));
    [reflexivity|].
  destruct (sw_eqs y nl st) as (E1 & _). cbv zeta in E1. rewrite E1. reflexivity.
Qed.

(** the patch-14x guard's flush test agrees with the code's on the flushing path *)
Lemma pflush_true : forall ds level st nl, nl = (if level =? -1 then 6 else level) -> 0 <= nl <= 9 -> 0 <= st <= 4 ->
  (st <> ds_strategy ds \/ DeflateParams.cfg_func (ds_level ds) <> DeflateParams.cfg_func nl) -> ds_last_flush ds <> -2 ->
  ZArmsD.dslp_params_flush ds level st = true.
Proof.
  intros ds level st nl Enl NLR STR FL LF. unfold ZArmsD.dslp_params_flush. cbv zeta.
  unfold Z_DEFAULT_COMPRESSION, Z_FIXED. rewrite <- Enl.
  rewrite (proj2 (Z.eqb_neq _ _) LF), orb_false_r.
  replace ((nl <? 0) || (9 <? nl) || (st <? 0) || (4 <? st)) with false
    by (symmetry; destruct (Z.ltb_spec nl 0), (Z.ltb_spec 9 nl), (Z.ltb_spec st 0), (Z.ltb_spec 4 st); try reflexivity; lia).
  cbv beta iota. apply orb_true_intro. destruct FL as [N|N]; [left | right]; apply negb_true_iff, Z.eqb_neq; exact N.
Qed.

(** the switch keeps srep_def's model-side facts *)
Lemma sw_R : forall s nl st, dsk_ranges4 s /\ dsk_legal s /\ dsk_sym s -> 0 <= nl <= 9 -> 0 <= st <= 4 ->
  dsk_ranges4 (DeflateParams.deflateParams_switch s nl st) /\ dsk_legal (DeflateParams.deflateParams_switch s nl st)
  /\ dsk_sym (DeflateParams.deflateParams_switch s nl st).
Proof.
  intros s nl st ((R1 & R2 & R3 & R5) & (L1 & L2 & L3 & L8 & L9) & (Y1 & Y2)) NLR STR.
  destruct (sw_eqs s nl st) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13). cbv zeta in *.
  pose proof (cfg_row_range nl NLR) as (_ & _ & CN & _).
  unfold dsk_ranges4, dsk_legal, dsk_sym, Deflate.deflateStateCheck in *.
  rewrite E2, E3, E4, E5, E6, E7, E8, E9, E10.
  repeat split; first [ assumption | lia | (destruct E12 as [E|E]; rewrite E; lia) | (destruct E13 as [E|E]; rewrite E; lia) ].
Qed.

(** driver patch D2 said no: a strategy or func-class change without a flush meets an empty window *)
Lemma d2_window : forall ds level st, ZArmsD.dslp_params_d2 ds level st = false ->
  0 <= (if level =? -1 then 6 else level) <= 9 -> 0 <= st <= 4 ->
  ((st = ds_strategy ds /\ DeflateParams.cfg_func (ds_level ds) = DeflateParams.cfg_func (if level =? -1 then 6 else level))
   \/ ds_last_flush ds = -2) ->
  (negb (st =? ds_strategy ds)
   || negb (DeflateParams.cfg_func (if level =? -1 then 6 else level) =? DeflateParams.cfg_func (ds_level ds))) = true ->
  ds_strstart ds = ds_block_start ds /\ ds_lookahead ds = 0.
Proof.
  intros ds level st D2 NLR STR NF CH.
  set (nl := if level =? -1 then 6 else level) in *.
  assert (CF : forall l, ZArmsD.dslp_func_class l = DeflateParams.cfg_func l) by reflexivity.
  unfold ZArmsD.dslp_params_d2 in D2. unfold Z_DEFAULT_COMPRESSION, Z_FIXED in D2. fold nl in D2. rewrite !CF in D2.
  replace ((nl <? 0) || (9 <? nl) || (st <? 0) || (4 <? st)) with false in D2
    by (symmetry; destruct (Z.ltb_spec nl 0), (Z.ltb_spec 9 nl), (Z.ltb_spec st 0), (Z.ltb_spec 4 st); try reflexivity; lia).
  cbn [orb] in D2.
  destruct NF as [(E1 & E2) | LF].
  - exfalso. rewrite E1, E2, !Z.eqb_refl in CH. discriminate CH.
  - rewrite LF in D2. cbn [Z.eqb negb] in D2.
    replace ((st =? ds_strategy ds) && (DeflateParams.cfg_func (ds_level ds) =? DeflateParams.cfg_func nl)) with false in D2.
    + apply orb_false_iff in D2 as [A B]. apply negb_false_iff, Z.eqb_eq in A. apply negb_false_iff, Z.eqb_eq in B.
      split; [exact A | exact B].
    + symmetry. apply andb_false_iff. apply orb_true_iff in CH as [C|C]; apply negb_true_iff in C; [left; exact C|].
      right. rewrite Z.eqb_sym. exact C.
Qed.

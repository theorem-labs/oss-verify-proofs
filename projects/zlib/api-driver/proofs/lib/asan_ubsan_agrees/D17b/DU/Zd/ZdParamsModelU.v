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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdParamsModelU () := KReplay.lz_vm "##fsI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z!sD/4Init5Logic3and00C;!tmZ4D17b2DU2Zd6ZdRepU;dsk_ranges4!s}n9dsk_legal!s{n7dsk_symC56Stdlib6ZArith6BinInt1Z2leK!vr?1!sD@2!sD=8positive!si?!sK,!spH3C!y{k=!y{&ParamsDd!s4/_switch!vQ<3opp!sC=powC!{qx;ds_strategy!x=>t!tLy=ds_last_flush!t2}nice_matc!t2zBds!t,%_available!#3<72eq!#3V39Datatypes4bool00!tql7!tq&Ad!ty-CheckK!tQA2!vDy:!vD'es!~^@3!tMy>ds_block_start!wg9or!wGn!tM09!|x$atus!v|zINIT_STATE!t/zGZIP!t/~e;EXTRA!u9~e:NAME!t/~e=COMMEN!wN~te:HCRC!wN~e;ds_bi_valid!#9l}ym_next!#;;<add!~h}lit_bufsize!t3yCds_pending_buf_!t8$!#Bbe>Zd!#?8$ModelU6sw_eqs!#GOx5cstrm!#5hz7!#?b$m!#6n|gzhead!w<v8cfg_nic!x@w=cfg_row!#J+$!u3{goo!v7|lazy!t&v9cfg_chainC!#=R68eq_ind_rC!#@l;negb!sD<3orb!#4;<eqb!#7uyBUSY!#7u~<FINISH!t1%K!#R';1!ur<>pow_pos_nonneg!#Ao74True00!sj<:pow!sf&K!#G@:1!#G@;:comparison!t2>7!sL%e!#F\<list01I4!sg&9micromega:ZM!s1';!s|%!wE$!#H{>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!uvG3!sj<6option02!tWE6!sIE7!#MU=N02!xw<8B!tx&!sH6!{h-CZ!sT$Checker_sound!#P@A1!sxA=!sx0!sR6!{|&4find!xAI5!~DB!w07!~D;2!tAD5Psatz!wb8!sO84!x3>3Pol!zwF!sp&!zV=3nat!sEC1!u|N!sR7!#4\+3!sD@!|+G6!xGI1".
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
  ltac2:(KReplay.run1z (kr_t_ZdParamsModelU ()) [] "#&02p%1p%2p%3p%4p%5p'2g0000g001VS10Q10g0024S11g002OS12f2O1Q!s5$3fS13f2O1g005;S14f2O1O2O2Q11Q12f3!sO$Q13!s0%4f3O1!sC$g006NS15g006jS16f3O2S17Q15f3g007HS18g007fS19g008KS1:Q1:g0090S1;O1O1S1<!s,%=!t?+!sf%Q18Q1<O1S1>!tY,g009US1?f6f5f4O3S1@!tj'Q!s1%4!s-$O2O2pB1000!s+%f0Q12f5!sR&1Q!u%$;AS1Ag00;^S1B!t=$:Q!tc'C!s6$9!s%-!s?$O1S1DO1S1EO1S1FO2S1GO1S1Hg00<;S1If6O1O2g00=]S1JQ!s7%Q1G!u9+1Q15Q!sV$>9S1K!sV%Q1JQ!s2%!sQ9?]S1L!sQ-L!sQ3!sN&AAS1M!sN-M!sN-!sR+3f7!x4%7!x4&!se$6f7O2S1NQ15f7Q!wT-!s8'!wL-Q1?f:f9f8O3S1O!wG,O!wG&O!wG5!wM,!t|&Q1If8!tw+!s2$!ur6Q1Kf9!v@-9!sL:L!sL-L!sL3!sI%M!sI-M!sI-!tA7:!tA-:!tA<!sL,L!sL3!tA'!sI,M!sI-!sK&3f;!wO%;!wO1;O2S1PQ15f;!wO/!s8'!wO2>f=f<O3S1Q!wO,Q!wO&Q!wOHKf<!uf-<!uf<=!uf-=!uf9!sI,M!sI-!sq5>!sq->!sq9!sI,M!sI33f?!vW%?!vW1?O2S1RQ15f?!vW/!s8'!vW2BfAf@O3S1S!vW,S!vW&S!vWHLf@!u>-@!u>9A!u>-A!u>3B!u>%B!u>+3fC!s9%CO!vP+6fCO2S1TQ15fC!uO/!s8'!uO2FfEfDO3S1U!uO,U!uO&UO!#5r73fE!sR$g00BjS1Vg00CDS1Wg00CdS1XfFO1g00EGS1YO3!x<-6g00EgS1ZfF!u:%5Q!s2%Q1C!xg0g00GHS1[!#6c-\Q1K!s^-!s2$!#6v&:!#6p,]!vs/AQ1BQ!#7F+E!sI%^O2S1_O1S1`g00GfS1a!t$%g00IKS1bQ1V!#;J$IeS1c!uF&KES1dO3Q!sE'Q!s@+LfS1e!s@8NGS1f!s@8OiS1g!s@8QJS1hO3!s=3RnS1iO3!|1%!uZ%Jg00TOS1jfG!v&&:!#;L%kO1S1l!x%'!sV'4!sN%!y?'GO2S1mQ15fG!y?/!s8'!y?2JfIfHO3S1n!y?,n!y?&n!{h?VQ1WQ1XfHO1Q!y#3Q1ZfI!xz-I!xz5Q!xh%!sL,!s2$Q!xV1`Q1a!sI'!vo-!sO$!wz3!s;$e!s;7f!s;7g!s;7!wf0!s8$!wa3Q1jfJO1Q!wL5!ut1J!ut-J!ut<!sL,!s2$!ut7J!ut4J!ut7J!ut7J!ut7J!ut7J!ut4J!ut;K!ut4Q14!s<%!z@'KO2S1oQ15fK!z@/!s8'!z@2NfMfLO3S1pO!z@+!s1$4!s-$O!#7&A!w5$L!w5-L!w5<M!w5-M!w59M!w54M!w57M!w57M!w57M!w57M!w54M!w5;N!w56!uL1N!uL-N!uL9N!uL4N!uL7N!uL7N!uL7N!uL7N!uL4N!uL;O!uL2Q14f!#Ds&!yY$OO2S1qQ15fO!yY/!s8'!yY2RfQfPO3S1rO!yY+!s1$4!s-$!yYC!ve$P!ve-P!ve9Q!ve4Q!ve7Q!ve7Q!ve7Q!ve7Q!ve4Q!ve;R!ve4!t|-R!t|4R!t|7R!t|7R!t|7R!t|7R!t|4R!t|;S!t|0Q14f!#BT&!xa$SO2S1sQ15fS!xa/!s8'!xa2VfUfTO3S1tO!xa+!s1$4!s-$!xa=!v='T!v=4U!v=7U!v=7U!v=7U!v=7U!v=4U!v=;V!v=4VO!#BB/V1S1ufW!zf&g00WSS1vg00X0S1wfWO1Q!sF'g00YUS1x!sT'!w&'WO2S1yQ15fW!w&/!s8'!w&2ZfYfXO3S1z!w&,z!w&&zO!#Ds7!#77$ufY!|\+vQ1wfZ!tj%Z!s<%x!s/'!te'ZO2S1{Q15fZ!te/!s8'!te$g00[?f]f\f[O!#?S$Vg00\YS1|g00^7S1}Q1!sG+S1~O1Q1}f]O1!sU'!wG%Q!s@%c!s@4K!s@&K!s@4a!s@&a!s@4j!s@&j!s@4u!s@&u!s@4w!s@&w!s@4x!s@&x!s@4M!s@&M!s@4I!s@$!v2,!#F_$_US20!sZ%20!sZ-!zX+Z!sC$S21Q16!z\+21Q1Z!sT%!|%0L!sS&2Q1L!ss'!sW%2g00a5S23f\!s\%!s$;!tk'|Q!wm%^f]f\O3S24!wm%^!wm4!s@%c!s@4K!s@&K!s@4a!s@&a!s@4j!s@&j!s@4u!s@&u!s@4w!s@&w!s@4x!s@&x!s@4M!s@&M!s@4I!s@$f\!s;/20!sU%20!sU-!wh-24O1S25!wh05Q1Z!sT%!wh2!sS%6Q1L!ss'!sW%6Q23!xA'!wa>!~N$_f^f]O3S27O!~N'!s1%4!s-$O2O2!#Ip%!x5'`f_f^O3!x2%`!x241?faf`f_O3S28!x=%a!x=5!s@$K!s@4a!s@&a!s@4j!s@&j!s@4u!s@&u!s@4w!s@&w!s@4x!s@&x!s@4M!s@&M!s@4I!s@$f_!x=38!x=%a!x=88O1S29!x=09Q1Z!sT%!x=3!sS$:Q1L!ss'!sW%:Q23!w/%!x=@!wG-bfaf`O3S2;!wG%b!wG5!s@$K!s@4a!s@&a!s@4j!s@&j!s@4u!s@&u!s@4w!s@&w!s@4x!s@&x!s@4M!s@&M!s@4I!s@$f`!wG3;!wG%b!wG8;O1S2<!wG0<Q1Z!sT%!wG3!sS$=Q1L!ss'!sW%=Q23!wx'!wE<!|\$cfbfaO3S2>O!|\+!s1$4!s-$O!|\,!wq'dfcfb!|\%cfd!wn41?fefdfcO3S2?!wy%e!wy5!s@$a!s@4j!s@&j!s@4u!s@&u!s@4w!s@&w!s@4x!s@&x!s@4M!s@&M!s@4I!s@$fc!wy3?!wy%e!wy8?O1S2@!wy0@Q1Z!sT%!wy3!sS$AQ1L!ss'!sW%AQ23!vm%!wy>!w'-ffefdO3S2B!w'%f!w'5!s@$a!s@4j!s@&j!s@4u!s@&u!s@4w!s@&w!s@4x!s@&x!s@4M!s@&M!s@4I!s@$fd!w'3B!w'%f!w'8BO1S2C!w'0CQ1Z!sT%!w'3!sS$DQ1L!ss'!sW%DQ23!w\'!w%:!{|$gfffeO3S2!#bK$!{|$!s1$4!s-$O!{|0!wU$hfgff!{|%Kfh!wR41?fifhfgO3S2F!w]%i!w]5!s@$j!s@4u!s@&u!s@4w!s@&w!s@4x!s@&x!s@4M!s@&M!s@4I!s@$fg!w]3F!w]%i!w]8FO1S2G!w]0GQ1Z!sT%!w]3!sS$HQ1L!ss'!sW%HQ23!vS%O!{`A!vg$jfifhO3S2I!vg%j!vg5!s@$j!s@4u!s@&u!s@4w!s@&w!s@4x!s@&x!s@4M!s@&M!s@4I!s@$fh!vg3I!vg%j!vg8IO1S2J!vg0JQ1Z!sT%!vg3!sS$KQ1L!ss'!sW%KQ23!w@'O!{D<kfjfiO3S2L!{D,L!{D&L!{D3!w9$lfkfj!{D%afl!w641?fmflfkO3S2M!wA%m!wA5!s@$u!s@4w!s@&w!s@4x!s@&x!s@4M!s@&M!s@4I!s@$fk!wA3M!wA%m!wA8MO1S2N!wA0NQ1Z!sT%!wA3!sS$OQ1L!ss'!sW%OQ23!v9%O!{$?!vK$nfmflO3S2P!vK%n!vK5!s@$u!s@4w!s@&w!s@4x!s@&x!s@4M!s@&M!s@4I!s@$fl!vK3P!vK%n!vK8PO1S2Q!vK0QQ1Z!sT%!vK3!sS$RQ1L!ss'!sW%RQ23!v|'!zd;ofnfmO3S2!#uL+!s1%4!s-$!zd1!vu$pfofn!zd%jfp!vr41?fqfpfoO3S2T!v}%q!v}5!s@$w!s@4x!s@&x!s@4M!s@&M!s@4I!s@$fo!v}3T!v}%q!v}8TO1S2U!v}0UQ1Z!sT%!v}3!sS$VQ1L!ss'!sW%VQ23!uw%!zH>!v/$rfqfpO3S2!#Z6%r!v/5!s@$w!s@4x!s@&x!s@4M!s@&M!s@4I!s@$fp!v/3W!v/%r!v/8WO1S2X!v/0XQ1Z!sT%!v/3!sS$YQ1L!ss'!sW%YQ23!v`'!z+9sfrfqO3S2Z!z+,Z!z+&Z!z+3!vY$tfsfr!z+%uft!vV41?fuftfsO3S2[!va%u!va5!s@$x!s@4M!s@&M!s@4I!s@$fs!va3[!va%u!va8[O1S2\!va0\Q1Z!sT%!va3!sS$]Q1L!ss'!sW%]Q23!u]%!yh<!uk$vfuftO3S2^!uk%v!uk5!s@$x!s@4M!s@&M!s@4I!s@$ft!uk3^!uk%v!uk8^O1S2_!uk0_Q1Z!sT%!uk3!sS$`Q1L!ss'!sW%`Q23!vD'!yL7wfvfuO3S2a!yL,a!yL&a!yL3!v=$xfwfv!yL%wfx!v:41?fyfxfwO3S2b!vE%y!vE5!s@$M!s@4I!s@$fw!vE3b!vE%y!vE8bO1S2c!vE0cQ1Z!sT%!vE3!sS$dQ1L!ss'!sW%dQ23!uC%!y0:!uO$zfyfxO3S2e!uO%z!uO5!s@$M!s@4I!s@$fx!uO3e!uO%z!uO8eO1S2f!uO0fQ1Z!sT%!uO3!sS$gQ1L!ss'!sW%gQ23!v$'!xl5{fzfyO3S2h!xl,h!xl&h!xl3!uy$|f{fz!xl%xf|!uv41?f}f|f{O3S2i!v%%}!v%5iO1f{!v%3i!v%%}!v%8iO1S2j!v%0jQ1Z!sT%!v%3!sS$kQ1L!ss'!sW%kQ23!u%%!xP8!u3$~f}f|O3S2l!u3%~!u35lO1f|!u33l!u3%~!u38lO1S2m!u30mQ1Z!sT%!u33!sS$nQ1L!ss'!sW%nQ23!ud'!x42p+01@f~f}O3S2o!x7,o!x7&o!x73M!s[&A!s`&!x=%M!s9$!uf4!sQ%B!sV,O3S2pO1!s2&!u}1p!u}$!sW$!v$8pO1S2q!v$0qQ1Z!sW+!v'3!sV$rQ1L!sy-!s]%rQ23!u#+!x<6!u/'C!u4,O3S2s!u/%A!u/3s!u/+C!u/8sO1S2t!u/0t!u/&C!u/7!sV$u!u/&C!u//u!u/&B!u/,!x80D!u+,O3S2v!x>,v!x>&v!x>3!ub'E!sf,O3!u_%C!u_2!sO%F!sT,O3S2w!us+F!us8wO1S2x!us0x!us&F!us7!sV$y!us&F!us/y!us&E!us2!tm1G!tr,O3S2z!tm+G!tm8zO1S2{!tm0{!tm&G!tm7!sV$|!tm&G!tm/|!tm&!uL&!w`2H!tj,O3S2}!w`,}!w`&}!w`2!uH+I!sf,!|{$!uE%I!uE7!sW%J!s\,O3S2~O1S30!uY/30!uY&J!uY7!sV$1!uY&J!uY-31!uY&I!uY0!tN4K!tS,O3S32O1S33!tN03!tN&K!tN6!sV%4!tN&K!tN/4!tN&!u,+!w#-L!tH,O3S3!$Oi&3Q!s1%4!s-$!w#'!u%4M!si,O3O1S36!t~06!t~&M!t~6!sg%N!sl,!sg%7!u7&N!u7/7!u7&!sn&g00bQ!sK$fb!uE&!$#0+d2S38!sh'2Q1JQ!s5+!$AP,:Q1kO1S39O1S3:O2S3;!w_+!sr,eNS3<!sr1!s5'Q!sW5!ts&!sR+!s5+!sR/!t$&fjS3=!t$1=!sT1!}`-!t-'!u?%O!uN1O!tZ9!tw%O!u-1O!u-?O!u-1O!u-5!tr&O!u%1O!u%0!ys0!wk$P!sK%3S3!#mC+!s1%4!s-$!ys'!u\1Q!u\1Q!u\?R!u\1R!u\?R!u\1R!u\<R!u\1R!u\5!tS1S!tS1S!tS?S!tS1S!tS<S!tS1!sO,!w/2Up+01T!sI%3S3?!w/,!$Op$!s-$!w/4!tw$U!u-1U!u-?V!u-1V!u-<V!u-1V!u-3!s}1W!s}1W!s}<W!s}1!sO2!v''Yp+01X!sG%3S3!$^@+!s1%4!s-$!v'3!tI%Y!tX1Y!tX<Z!tX1Z!sO+g00hGS3AQ10Q1cp+01\O1!s3$1!up-H!#?#+]!sJ$p+01[O3S3BO1S3C!t&&C!$Rl%S3D!sc1KQ!sO%E!sO&E!$W98!sL&F!sL&F!su+G!sL-M!sL&H!sL&H!$W<'S3I!s{/VQ1Wg00heS3Jg00iCS3KQ!s%4g00i`S3Lf0Q1dO2Q!s0%e!so$!s2%f!s2-g!s2-h!s2-i!s2+g00j=S3M!s7/k^S3N!tr$!$Mv7!uG&OO2Q15Q3O!$Fq%S3P!sO-\Q!v\%5!v\$!$@_3!sj$O2S3Q!#:T'!uH%3!s60e!s62f!s62g!s62!$;5'!u[%!#M+/J!#bo$p+01^!y0,!#JG$lO2S3R!$Fg+!t}/6Q1u!ui&SO!$9O+!s9&TQ!s<%x!s6&U!v%%VO2O2i201zpB0120Q!zq&K!zq4!z:1f0O2S3WQ1Jf0!y?$S3XO2S3YQ!yC5Q3JQ!y97Q3L!|&&]O1!y<'!s8/!yD'!s:/f!s:6g!s:6h!s:6i!s:5!yg+!s:/!yj/S3Z!ut$!yJ0!ut%[Q15f0!yK$S3\!uj%!y>-!uR13!s>8e!s>:f!s>:g!s>:!$Au-!ue-!yn-S3]Q!yP'S3^!s='Q!xp%!xk1a!xkB!y5&]!#5S&!s5+!#3_'_!xu&S3`!sh'!ve6!sn15!sn/!}?$S3a!sR'`f0O2Q!u-Bj!u-1!tJ8!sy-!u_&!tM$S3bQ3]Q1Jf!$W_4!t<:u!t<L!t&'!tp&^O!t27S3c!th'6!yv%d!}z&3T!us%U!sQ'!tV1w!tV7!ss-!tx&!u]&e!s{%f0!s=/!t&<x!t&=!sp'!tO&!w|$!t7/ff0!sz9M!yt:3_!s+$GQ3Y!w<&!t:23f!t_&!t0$!vR%g!t+1p+01Z!t#-Y!t#0!z~,Mp!z~0!s5'!#;9'!tM$!t',g00mAS3hQ!{k-!t9$O2S3iQ!#Nl$Z!#5^%jO2S3kQ!|>5\!v7%l!|A,\!tA&S3mO2S3n!s[1!#M3&!#>T$!t>%3S3oO1S3pO2S3qQ1JQ3p!si&rO2S3s!u[3!tC&t!u^,!tC,uO2S3vO2S3wO2S3x!#7]R!sp$!#7]/!s8$!#7]1!s:$f!s:6g!s:6h!s:6i!s:5!#7]2\!#7]4y!vk-!#>L$!vW$zO2S3{!ye$zQ1CO2S3|O2S3}!sU-\!ww1~Q!#4J'!t^$]O2S40O2S4!sX+`!#63+O2S42!#7K2!vH&3!s>8e!s>:f!s>:g!s>:!#8S2!v[&!#?C3p!{S'!#42'S43O2S44O2S45O2S46O2S47!v]-u!uT-8!~W0!t4$!sE,!#3:+O2S49O2S4:O2Q3hQ3kQ3x!s/$iQ3jg00m\S4;Q1CQ1^O2S4<!tl$6!w[%4=!tH'^!u,&6Q1_!t~,>!s/'?!sN'!s\$@g00nDS4Ag00n`S4!#U?$^f1O3pB0000i212Ha!~4$1S4CQ4@Q4A!si'_!$T[,!sF$DQ!to&FO2S4EQ!td,F!td,G!td,F!s/'G!t#&!tO&F!tO,!tI'H!tI1G!tI3I!tI&3:O2S4J!tI,3:!tI+3;!tI,K!s/'L!tI03:!tI5M!tI0!sk,!tI'Nf1g00oDS4Og00o^g010D!w&'O2Q4=eS4PO1S4QQ4Kf4Q!s3%RQ4Ff7!s3&SQ4>p-!%/v$10eS4Tg011ES4UO1g!tU%VQ!s3'QS4WQ10f!yI$Xg012oS4YQ10!sE$3MS4Zg0141S4[!s;'4\S4\g015;S4]Q4]g015[S4^g016;S4_Q!sQ&Q4\Q!sG$Q!sB%_S4`!sB:7CS4a!u#%7nS4b!|W$!{o$cg018QS4dg0198S4e!sA$;O2S4fO4g019[S4gO7S4hg01:;S4i!t27f3O6S4jO7g01:_S4kQ4]O1Q!t_9Q!tZ';A!s-&dS4lQ10Q!th&!{V$mg01<GS4n!$x0$3S4oO2S4pQ4dQ4fO4Q!te%qO8g01<e!t7,!}$$rg01=Gf0f2Q4OQ1Wg01>9S4sO2!#8P$g01>Yf0f!xc$sO3dg01?E!v6%f1O3O4S4ti224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!zK$5i264__p!s4%6!yG%Q11Q3df!#DB&H!y,%u!zb-5!s+$6f0Q15p+01dQ1>O2!s0$fxO3i277__arith!tB$7i287__sat19!s7$8i29!s7&7!s7$9i2:!s7&5!s7$:i2;!s7&4!s7$;!s='<!s=&6!s7$<!se'=!s=&8!s7$=!t5%Q4<Q4?Q4CQ4DQ4EQ4GQ4HQ4IQ4JQ4LQ4MQ4NQ!|S$Q!|L$Q!|E-Q4T!|-$Q!|6&Q4XQ!{z&Q4Z!yH9!{\8Q4j!yy@Q4f!yD$!yl%>O2!yL&O7Q!z`GQ4fg01?dS4vQ4o!z0+wO8Q4rQ4!xd%2!xy%!xp%!xh%!x`2f1!#Mc%!$e6%Jf!#@3%4x!xg:Q16!x`$!xg-!x\%!wB%!w_%!w|%!x0/!w}/!wr/O4Q3hQ3nQ3w!s/$lQ3m!x-~!x-OqQ4j!wT/q!vzIS4y!|_-W!|_$!|U7S4zf0!#Ej+fO!w@%!s5,p+01Y!v|a!{p~!{pRw!vh/!zdJS4{!zg/3XO2Q!zV7S4|!zY&H!v\,!vhr!zf&sQ3v!s/$qQ3r!v|\!uL'!#=>%@KS4}Q4Ug01@kS4~g01AWS5!sD&B@!s-&i!sW$[!%3@$2g01CJS51!sC%D3S52Q52g01DRS53O1O1S54O2S55O3S56Q!su$Q!sV$Q52Q!sI$2!s6'3O2S57O3S58O3g01E1S59O2S5:Q!th$Q4~!sg44O1O2S5;!s?'6Q!sh%<O3Q59O2!yV'O3O3Q!#?\+E]S5=!sW$!s+$!#?h$2O2S5>f3g01F;S5?!yZ$O4f1!sL&!s8&f3Q!sb/!sh/3O2f3Q!s`,!s2:O4O4S5@!{/[!#77?cQ4dQ!#@3%!%G{$kO1!vC%A!#7G%Q!#@095O6S5B!|1/Z!#Ad9FYS5C!tkVfg01G=S5D!tp'<O2S5E!tf+!#:HA5DQ!u;+O7S5F!txB!v`YpQ4dQ!tc-!vK96O6S5G!#7@1O8!#3ZBi2>4__x!#VY$>i2?4__x3!s4$?!#3v$i2@4__p!sH%@!}^2!#NS'!zk%Hf!|B$I!#h,+1f2!#h+'1f3O!sF$J!#Un'!sV%Kf6O2Q5K!#4s'!s+/!#5#&>!s+$?!#53$!s+$@!#8x%L!#8x0!#p7&e!#of%!s5-!sQ-!#Wv&f!sB$!#=S$3S5LO1S5Mf;fGp+01UO8!#5u^!#5ag!#3r35Q58!#3T%S5N!sE4;!sN-7O3!#3~=Q!~Q\5B!zrA5AQ4vQ!#J@%mQ4nQ39!tJ$!#CT4!tF9!|Y\5G!thBEQ!#DJ-!#<n1!|>E!|6%!|-/!{~;f3Q1Jf2!#wR&!{[$f6Q1Jf3!#D{$5OO2Q5O!{[W!#_y%!#=k,5Q!#x~'e!s8$!{[7!{?l!#>6%tQ3u!{JYQ4yQ!#Cp'M!}v1M!#@-,T!#Cp~!#Cp:Q4{Q!#As-M!w--!tkn!#<f$!vi%47Q4:!vr$yQ46p+01C!s4$}Q45!s/${Q3|!uD1!u8/!uP/Q!u>$R!uJ$!#F6,!#3O'!#@L/<!~{>!#?J/!s632!s65>!#?/&P!#3\B!#=BXQ5DQ4c!#=2M!#=j%DO2S5Q!#==,R!#==wcQ4dQ!t6+!#==:4O6S5S!#3}-h!#3{O6!#3l,!#}Y,!$:>'f0f1!#<S$TQ5IQ5H!#3_?!#Qs&Z!}8+CO2!s5/ZQ!#;X$UfHp+01IO5!{X_!{#jN!zn,!zl,!z3E!xe[5S!#9IAQQ4dQ4m!#WQS!s]1!xtZ5T!#9b%5f2!#_n$5VO2Q5V!xgH6!x[,!xg0!x_j!#53%1Q4!#9#$~Q40!xs`!#T+l!wa@!#\m$\O2!#cA05W!#XK05W!#\GQQ3[!#b%'\f1!#ib/!#\=0!#XL+]!#Tb2E!#;Zn!wF~!wFA!#a>N]!#a>'S5X!wF/X!#`gT!$/B$5f!vx%!wF<\!#Y&<E!#Y&f42Q43fvfu!#>D/8Q49fqfp!s9&1IQ3oO1fFO6Q1M!s2%JO6Q1x!s2%NO6Q1w!s2%RO!$61$oO1fVO6Q1j!s2%ZO6Q1a!s2%^O6Q1K!s2%bO6Q1c!s2%fO6Q11Q12!s5$!s1$3!s1&4!s-$O2O2ei2A3_H!#j<$Ai2B2CN!s2$Bf1f0O2n20010!s#$12!s/&i2C1H!sK$Ci2D3_H!#rU$D!sX+1!sX3!sS'E2_!s_%E!sR?212C!u0&!#O4$Op!$N>'O3S5Y!uD+!s1%4!s-$!uD&F3E1!#RH$Fi2G3E1!#RA$G!uE=!tk'H3E1!u~%H!sSEI3E1!s3%I!umEJ2E9!s2$J!sREK2E8!s2$K!sREL2E7!s2$L!sREM2E!#LC$M!sREN2E!|r%N!sREO2E!}L%O!sREP2E!wa%P!sREQ2E!x$%Q!sRER2E!x#%R!sR=i2S1a!yr$Si2T3STR!sX$Ti2U3NL!s3%Ui2V2Y!tE%Vi2W2Y!s}%W!x~EX2L!xQ%Xi2Y2L!x1%Y!t]21!s^5Z2L!v1%Z!sRE[2L!tj%[!sRE\2L!u2%\!sRC!uRE]2R!x}%]i2^2R!t~%^!s^2!tR6_2R!t~%_!t~E`2R!t~%`!t~ea2st!s2$ai2b2nl!s2$bi2c1s!s1$co").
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

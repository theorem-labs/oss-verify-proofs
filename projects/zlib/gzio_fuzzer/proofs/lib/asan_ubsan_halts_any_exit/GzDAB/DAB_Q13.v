(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_slow_kit Z_slow_frame Zg_slow_frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_defl_model Z_defl_path Zg_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel
  FlushBlockModel DeflateSafe RefDeflSafeW RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefDeflSafeL0 DeflateTaintStored.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs Zlib_iface ZA_kit ZA_env Z_dimgA Z_trees_iface Z_defl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_slowA_ledger Zg_defl_ifaceA Zg_defl_iface2A Zg_slowA_ledger Zg_deflA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzWB Require Import WA_GzHdr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAA Require Import DAA_Model DAA_HfModel DAA_RlModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAB Require Import DAB_BdAlign DAB_Run4 DAB_Run4r DAB_Stmt4 DAB_Top4 DAB_Q2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_DAB_Q13 () := KReplay.lz_vm "##KmI99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!tMd5GzDAB7DAB_Q133SLQC!t@+4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbK!t{?1I!t#<bool!uCg!vj2?set_block_start!u2=leb!tLt9ds_w_size!t%t:set_insert!t&t<set_str!vP%!u0xwindow!t&t;set_matches!zH@2!sD=8positive!sKI3!u;g6ZIface7arr_upd!zGy!w9l!t|&9arr_slic!{Du8cs_inpu!z<u7ds_strm!~g=su!~gu:cs_next_in!{Zu!uH%!}cy>!yO+!#4u$!#6=<t!vTvds!~''!zun8arr_bli!#8Z=ad!}9y!#7Vl:!t%&Blk3MIN!v=n6wrap32!sxe!#?=06SLQ_upK!#>?05Logic2eq!#>Y>prod!#@vuGLQ!}Bucs_avail!~Gj>RefDeflStored67st_wupd!zx<2le!#CB<andb!#3#w!#B>,I!xN73and00!tg<3fstK!xlA1!sc=sndK!tC<!s^3!sA%5proj1!vc>!~y>p!#<1o<!|{%_range!yGv9st_slide3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** dquiet: no symbols, no lookahead, and no held literal when the state takes the
    slow walk *)
Definition dquiet (x : deflate_state) : bool :=
  (ds_sym_next x =? 0) && (ds_lookahead x =? 0) && ((ds_match_available x =? 0) || negb (slow_walk x)).

(** ** the fields deflate_core's non-strategy steps keep *)
Definition KS (x : deflate_state) : Z * (Z * Z * Z) * (Z * Z) * Z := (QF x, LSF x, ds_status x).

Lemma KS_status : forall x y, KS x = KS y -> ds_status x = ds_status y.
Proof. intros x y E. unfold KS in E. congruence. Qed.
Lemma KS_la : forall x y, KS x = KS y -> ds_lookahead x = ds_lookahead y.
Proof. intros x y E. unfold KS, QF, LMA in E. congruence. Qed.

Lemma KS_slf : forall s v, KS (set_last_flush s v) = KS s.
Proof. reflexivity. Qed.
Lemma KS_fp : forall s, KS (flush_pending s) = KS s.
Proof. intros s. unfold KS. rewrite QF_flush_pending. destruct (LSF_flush_pending s) as [E1 E2]. rewrite E1, E2. reflexivity. Qed.

(** dc_pend's state, whatever its exit *)
Lemma KS_pend : forall s flush, KS (fst (dc_pend s flush)) = KS s.
Proof.
  intros s flush. unfold dc_pend, err_return. cbv zeta.
  destruct (negb (ds_pending (set_last_flush s flush) =? 0)).
  - destruct (cs_avail_out (ds_strm (flush_pending (set_last_flush s flush))) =? 0); cbn [fst];
      [rewrite KS_slf|]; rewrite KS_fp; reflexivity.
  - match goal with |- context [if ?c then _ else _] => destruct c end; cbn [fst]; reflexivity.
Qed.

(** ** (c) FINISH_STATE with no lookahead, at Z_FINISH *)
Theorem defl_qc : forall inp d flush,
  defl_pathgA4 inp flush (deflate_core d flush) d -> flush = Z_FINISH -> ds_status d = FINISH_STATE ->
  ds_lookahead d = 0 ->
  defl_forced_core d flush = 0 /\ ds_status (fst (deflate_core d flush)) = FINISH_STATE
  /\ ds_lookahead (fst (deflate_core d flush)) = 0.
Proof.
  intros inp d flush _ HF ST LA. subst flush.
  rewrite deflate_core_eq. unfold defl_forced_core.
  destruct (deflateStateCheck d || Z.ltb Z_BLOCK Z_FINISH || Z.ltb Z_FINISH 0).
  { cbn [fst]. split; [reflexivity| split; [exact ST| exact LA]]. }
  replace ((ds_status d =? FINISH_STATE) && negb (Z_FINISH =? Z_FINISH)) with false
    by (rewrite Z.eqb_refl, Bool.andb_false_r; reflexivity).
  cbv beta iota zeta.
  destruct (cs_avail_out (ds_strm d) =? 0).
  { unfold err_return. cbn [fst]. split; [reflexivity| split; [exact ST| exact LA]]. }
  pose proof (KS_pend d Z_FINISH) as K2. revert K2.
  destruct (dc_pend d Z_FINISH) as [s2 r]. intros K2. cbn [fst] in K2.
  pose proof (KS_status _ _ K2) as ST2. pose proof (KS_la _ _ K2) as LA2. rewrite ST in ST2. rewrite LA in LA2.
  destruct r as [rc|]; cbv beta iota zeta.
  { cbn [fst]. split; [reflexivity| split; [exact ST2| exact LA2]]. }
  destruct (Z.eq_dec (cs_avail_in (ds_strm s2)) 0) as [A0|AN].
  - rewrite (fcb_666 s2 Z_FINISH ST2 A0), (dcb_666 s2 Z_FINISH ST2 A0).
    assert (HC : blk_cond s2 Z_FINISH = false) by (unfold blk_cond; rewrite A0, LA2, ST2; reflexivity).
    unfold fc_blocks, dc_blocks. rewrite deflate_blocks_eq, HC. cbv beta iota zeta.
    unfold dc_fin. rewrite Z.eqb_refl. cbn [negb].
    destruct (ds_wrap s2 <=? 0).
    + cbn [fst]. split; [reflexivity| split; [exact ST2| exact LA2]].
    + destruct (QF_trailer s2) as [EQ ST3]. unfold QF, LMA in EQ.
      split; [reflexivity|]. split; [rewrite ST3; exact ST2| congruence].
  - assert (EB : dc_body s2 Z_FINISH = err_return s2 Z_BUF_ERROR).
    { unfold dc_body. replace (ds_status s2 =? FINISH_STATE) with true by (rewrite ST2; reflexivity).
      replace (cs_avail_in (ds_strm s2) =? 0) with false by (symmetry; apply Z.eqb_neq; exact AN). reflexivity. }
    rewrite (fcb_666_an s2 Z_FINISH ST2 AN), EB. unfold err_return. cbn [fst].
    split; [reflexivity| split; [exact ST2| exact LA2]].
Qed.

(** ** (b) a quiet state with no input, below Z_FINISH *)

(** the fields (b) reads: [QF] (symbols, lookahead, held literal, input) and [LSF] (level, strategy) *)
Definition KQ (x : deflate_state) : Z * (Z * Z * Z) * (Z * Z) := (QF x, LSF x).

Lemma KQ_sn : forall x y, KQ x = KQ y -> ds_sym_next x = ds_sym_next y.
Proof. intros x y E. unfold KQ, QF, LMA, LSF in E. congruence. Qed.
Lemma KQ_la : forall x y, KQ x = KQ y -> ds_lookahead x = ds_lookahead y.
Proof. intros x y E. unfold KQ, QF, LMA, LSF in E. congruence. Qed.
Lemma KQ_ma : forall x y, KQ x = KQ y -> ds_match_available x = ds_match_available y.
Proof. intros x y E. unfold KQ, QF, LMA, LSF in E. congruence. Qed.
Lemma KQ_ai : forall x y, KQ x = KQ y -> cs_avail_in (ds_strm x) = cs_avail_in (ds_strm y).
Proof. intros x y E. unfold KQ, QF, LMA, LSF in E. congruence. Qed.
Lemma KQ_lv : forall x y, KQ x = KQ y -> ds_level x = ds_level y.
Proof. intros x y E. unfold KQ, QF, LMA, LSF in E. congruence. Qed.
Lemma KQ_sg : forall x y, KQ x = KQ y -> ds_strategy x = ds_strategy y.
Proof. intros x y E. unfold KQ, QF, LMA, LSF in E. congruence. Qed.
Lemma KQ_sw : forall x y, KQ x = KQ y -> slow_walk x = slow_walk y.
Proof. intros x y E. unfold slow_walk. rewrite (KQ_lv _ _ E), (KQ_sg _ _ E). reflexivity. Qed.
Lemma dquiet_KQ : forall x y, KQ x = KQ y -> dquiet x = dquiet y.
Proof. intros x y E. unfold dquiet. rewrite (KQ_sn _ _ E), (KQ_la _ _ E), (KQ_ma _ _ E), (KQ_sw _ _ E). reflexivity. Qed.
Lemma KQ_of_KS : forall x y, KS x = KS y -> KQ x = KQ y.
Proof. intros x y E. unfold KS in E. unfold KQ. congruence. Qed.

(** a quiet state with no input, as facts *)
Definition qfacts (x : deflate_state) : Prop :=
  ds_lookahead x = 0 /\ cs_avail_in (ds_strm x) = 0 /\ ds_sym_next x = 0
  /\ (ds_match_available x = 0 \/ slow_walk x = false).

Lemma qfacts_KQ : forall x y, KQ x = KQ y -> qfacts y -> qfacts x.
Proof.
  intros x y E (L & A & S & M). unfold qfacts.
  rewrite (KQ_la _ _ E), (KQ_ai _ _ E), (KQ_sn _ _ E), (KQ_ma _ _ E), (KQ_sw _ _ E). tauto.
Qed.

(** *** deflate_core's other steps keep KQ *)
Lemma KQ_slf : forall s v, KQ (set_last_flush s v) = KQ s.
Proof. reflexivity. Qed.
Lemma KQ_err : forall s e, KQ (fst (err_return s e)) = KQ s.
Proof. reflexivity. Qed.
Lemma KQ_fp : forall s, KQ (flush_pending s) = KQ s.
Proof. intros s. unfold KQ. rewrite QF_flush_pending, (proj1 (LSF_flush_pending s)). reflexivity. Qed.
Lemma KQ_zhdr : forall X, KQ (zhdr_st X) = KQ X.
Proof.
  intros X. unfold zhdr_st. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.
Lemma KQ_gzhdr : forall X, KQ (gzhdr_st X) = KQ X.
Proof. reflexivity. Qed.

(** field lemmas on a state variable, so that no step compares a field of a big state with another *)
Lemma LSF_clear_hash : forall s, LSF (clear_hash s) = LSF s.
Proof. reflexivity. Qed.
Lemma LSF_bd_reset : forall s, LSF (set_insert (set_block_start (set_strstart s 0) 0) 0) = LSF s.
Proof. reflexivity. Qed.
Lemma KQ_tail_st : forall s, KQ (tail_st s) = KQ s.
Proof. reflexivity. Qed.
Lemma KQ_si : forall s v, KQ (set_insert s v) = KQ s.
Proof. reflexivity. Qed.
Lemma SN_tail_st : forall s, ds_sym_next (tail_st s) = ds_sym_next s.
Proof. reflexivity. Qed.
Lemma SN_si : forall s v, ds_sym_next (set_insert s v) = ds_sym_next s.
Proof. reflexivity. Qed.

Lemma keeps_LSF : keeps LSF true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.

Lemma LSF_bdone : forall X flush, LSF (bdone_st X flush) = LSF X.
Proof.
  intros X flush. unfold bdone_st.
  assert (TA : forall s, LSF (tr_align s) = LSF s).
  { intros s. unfold tr_align, send_code. rewrite (k_bi_flush _ _ _ keeps_LSF eq_refl), !(k_send_bits _ _ _ keeps_LSF eq_refl).
    reflexivity. }
  assert (TS : forall s, LSF (tr_stored_block s None 0 0) = LSF s).
  { intros s. exact (k_tr_stored_block LSF true true keeps_LSF eq_refl s None 0 0). }
  destruct (flush =? Z_PARTIAL_FLUSH); [apply TA|].
  destruct (negb (flush =? Z_BLOCK)); [| reflexivity].
  cbv zeta. destruct (flush =? Z_FULL_FLUSH); [| apply TS].
  destruct (ds_lookahead (clear_hash (tr_stored_block X None 0 0)) =? 0).
  - rewrite LSF_bd_reset, LSF_clear_hash. apply TS.
  - rewrite LSF_clear_hash. apply TS.
Qed.

Lemma KQ_bdone : forall X flush, KQ (bdone_st X flush) = KQ X.
Proof. intros X flush. unfold KQ. rewrite QF_bdone, LSF_bdone. reflexivity. Qed.

(** the header exits (DAA_Q2's fcb_42_pn / fcb_57_pn for the state) *)
Lemma dcb_42_pn : forall X flush, ds_status X = 42 -> ds_wrap X = 1 -> ds_pending (flush_pending (zhdr_st X)) <> 0 ->
  dc_body X flush = (set_last_flush (flush_pending (zhdr_st X)) (-1), Z_OK).
Proof.
  intros X flush ST W1 PN.
  assert (E1 : (ds_status X =? FINISH_STATE) = false) by (rewrite ST; reflexivity).
  assert (E2 : (ds_status X =? INIT_STATE) = true) by (rewrite ST; reflexivity).
  assert (E3 : (ds_wrap X =? 0) = false) by (rewrite W1; reflexivity).
  assert (E4 : (ds_pending (flush_pending (zhdr_st X)) =? 0) = false) by (apply Z.eqb_neq; exact PN).
  unfold dc_body. rewrite E1, E2, E3. cbn [andb]. unfold dc_hdr. rewrite E2. cbv beta iota.
  rewrite dzh_eq. cbv zeta. rewrite E4. cbn [negb]. cbv beta iota. reflexivity.
Qed.

Lemma dcb_57_pn : forall X flush, ds_status X = 57 -> ds_pending (flush_pending (gzhdr_st X)) <> 0 ->
  dc_body X flush = (set_last_flush (flush_pending (gzhdr_st X)) (-1), Z_OK).
Proof.
  intros X flush ST PN.
  assert (E1 : (ds_status X =? FINISH_STATE) = false) by (rewrite ST; reflexivity).
  assert (E2 : (ds_status X =? INIT_STATE) = false) by (rewrite ST; reflexivity).
  assert (E3 : (ds_status X =? GZIP_STATE) = true) by (rewrite ST; reflexivity).
  assert (E4 : (ds_pending (flush_pending (gzhdr_st X)) =? 0) = false) by (apply Z.eqb_neq; exact PN).
  unfold dc_body. rewrite E1, E2. cbn [andb]. unfold dc_hdr. rewrite E2. cbv beta iota.
  unfold dc_gz. rewrite E3. rewrite gzip_header_eq. cbv zeta. rewrite E4. cbn [negb]. cbv beta iota. reflexivity.
Qed.

(** *** the strategies at a quiet state with no input: one fill with nothing to read, then the break *)
Lemma fw_quiet : forall X, fw_wf 32768 32768 X -> ds_lookahead X = 0 -> cs_avail_in (ds_strm X) = 0 ->
  ds_lookahead (fill_window X) = 0 /\ cs_avail_in (ds_strm (fill_window X)) = 0 /\ KQ (fill_window X) = KQ X.
Proof.
  intros X FW LA AI.
  pose proof (fill_window_facts 32768 32768 X FW ltac:(rewrite LA; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia)) as F.
  cbv zeta in F. destruct F as (FW' & _ & K & _ & _ & _).
  destruct K as (_ & _ & _ & _ & _ & _ & _ & SN & _ & LV & SG & _ & _ & MA & _ & _ & _ & _ & _ & _ & LAI).
  pose proof (wf_ai _ _ _ FW') as A'. pose proof (wf_look _ _ _ FW') as L'.
  assert (L0 : ds_lookahead (fill_window X) = 0) by lia.
  assert (A0 : cs_avail_in (ds_strm (fill_window X)) = 0) by lia.
  split; [exact L0| split; [exact A0|]].
  unfold KQ, QF, LMA, LSF. rewrite SN, LV, SG, MA, L0, A0, LA, AI. reflexivity.
Qed.

Lemma sloop_quiet : forall f Y flush, sloop_ok 32768 32768 f Y flush -> ds_lookahead Y = 0 -> cs_avail_in (ds_strm Y) = 0 ->
  flush <> Z_NO_FLUSH -> deflate_slow_loop f Y flush = (fill_window Y, None) /\ KQ (fill_window Y) = KQ Y.
Proof.
  intros [|f] Y flush LOK LA AI NN; [destruct LOK|].
  rewrite sloop_ok_S in LOK. destruct LOK as [(_ & FW & _) _].
  assert (FWY : fw_wf 32768 32768 Y) by (apply FW; rewrite LA; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia).
  destruct (fw_quiet Y FWY LA AI) as (L1 & _ & K1).
  assert (NN' : (flush =? Z_NO_FLUSH) = false) by (apply Z.eqb_neq; exact NN).
  assert (EF : st_fill Y flush = (fill_window Y, Some LBreak)).
  { unfold st_fill. rewrite LA. cbv zeta. rewrite L1, NN', Bool.andb_false_r. reflexivity. }
  split; [| exact K1].
  rewrite sloop_step'. unfold st_sbody. rewrite EF. reflexivity.
Qed.

Lemma floop_quiet : forall f Y flush, loop_ok 32768 32768 f Y flush -> ds_lookahead Y = 0 -> cs_avail_in (ds_strm Y) = 0 ->
  flush <> Z_NO_FLUSH -> deflate_fast_loop f Y flush = (fill_window Y, None) /\ KQ (fill_window Y) = KQ Y.
Proof.
  intros [|f] Y flush LOK LA AI NN; [destruct LOK|].
  rewrite loop_ok_S in LOK. destruct LOK as [(_ & FW & _) _].
  assert (FWY : fw_wf 32768 32768 Y) by (apply FW; rewrite LA; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia).
  destruct (fw_quiet Y FWY LA AI) as (L1 & _ & K1).
  assert (NN' : (flush =? Z_NO_FLUSH) = false) by (apply Z.eqb_neq; exact NN).
  assert (EF : st_fill Y flush = (fill_window Y, Some LBreak)).
  { unfold st_fill. rewrite LA. cbv zeta. rewrite L1, NN', Bool.andb_false_r. reflexivity. }
  split; [| exact K1].
  rewrite loop_step, st_body_eq2, EF. reflexivity.
Qed.

Lemma hloop_quiet : forall f Y flush, huff_loop_ok 32768 32768 f Y flush -> ds_lookahead Y = 0 -> cs_avail_in (ds_strm Y) = 0 ->
  flush <> Z_NO_FLUSH -> deflate_huff_loop f Y flush = (fill_window Y, None) /\ KQ (fill_window Y) = KQ Y.
Proof.
  intros [|f] Y flush LOK LA AI NN; [destruct LOK|].
  rewrite huff_loop_ok_S in LOK. destruct LOK as [(_ & FW & _) _].
  destruct (fw_quiet Y (FW LA) LA AI) as (L1 & _ & K1).
  assert (NN' : (flush =? Z_NO_FLUSH) = false) by (apply Z.eqb_neq; exact NN).
  assert (EF : hu_fill Y flush = (fill_window Y, Some LBreak)).
  { unfold hu_fill. rewrite LA. cbv zeta. rewrite L1, NN'. reflexivity. }
  split; [| exact K1].
  rewrite hf_loop_step, huff_body_eq, EF. reflexivity.
Qed.

Lemma rloop_quiet : forall f Y flush, rle_loop_ok 32768 32768 f Y flush -> ds_lookahead Y = 0 -> cs_avail_in (ds_strm Y) = 0 ->
  flush <> Z_NO_FLUSH -> deflate_rle_loop f Y flush = (fill_window Y, None) /\ KQ (fill_window Y) = KQ Y.
Proof.
  intros [|f] Y flush LOK LA AI NN; [destruct LOK|].
  rewrite rle_loop_ok_S in LOK. destruct LOK as [(_ & FW & _) _].
  assert (FWY : fw_wf 32768 32768 Y) by (apply FW; rewrite LA; unfold MAX_MATCH; lia).
  destruct (fw_quiet Y FWY LA AI) as (L1 & _ & K1).
  assert (NN' : (flush =? Z_NO_FLUSH) = false) by (apply Z.eqb_neq; exact NN).
  assert (EF : rl_fill Y flush = (fill_window Y, Some LBreak)).
  { unfold rl_fill. rewrite LA. cbv zeta. rewrite L1, NN', Bool.andb_false_r. reflexivity. }
  split; [| exact K1].
  rewrite rl_loop_step, rle_body_eq, EF. reflexivity.
Qed.

(** the tail after the break: no symbols, so no block *)
Lemma tail_quiet : forall t flush, flush <> Z_FINISH -> ds_sym_next t = 0 ->
  tail_forced t flush = 0 /\ deflate_tail t flush = (t, block_done).
Proof.
  intros t flush NF SN. split.
  - unfold tail_forced. replace (flush =? Z_FINISH) with false by (symmetry; apply Z.eqb_neq; exact NF). rewrite SN. reflexivity.
  - rewrite (deflate_tail_nf_eq t flush NF), SN. reflexivity.
Qed.

Lemma slow_quiet : forall Y flush, slow_safe Y flush -> ds_w_size Y = 32768 -> ds_hash_size Y = 32768 ->
  qfacts Y -> slow_walk Y = true -> flush <> Z_NO_FLUSH -> flush <> Z_FINISH ->
  slow_forced Y flush = 0 /\ KQ (fst (deflate_slow Y flush)) = KQ Y.
Proof.
  intros Y flush (_ & LOK & _) WS HS (LA & AI & SN & MW) SW NN NF. rewrite WS, HS in LOK.
  assert (MA : ds_match_available Y = 0) by (destruct MW as [M|M]; [exact M| rewrite SW in M; discriminate M]).
  destruct (sloop_quiet _ Y flush LOK LA AI NN) as (EL & K1).
  assert (MA1 : ds_match_available (fill_window Y) = 0) by (rewrite (KQ_ma _ _ K1); exact MA).
  assert (SN1 : ds_sym_next (tail_st (fill_window Y)) = 0) by (rewrite SN_tail_st, (KQ_sn _ _ K1); exact SN).
  destruct (tail_quiet _ flush NF SN1) as [TF TE].
  unfold slow_forced, loop_forced, slow_pre. rewrite deflate_slow_eq, EL. cbn [fst snd]. cbv zeta. rewrite MA1.
  change (negb (0 =? 0)) with false. cbv beta iota zeta.
  rewrite TE. cbn [fst]. rewrite KQ_tail_st. split; [exact TF| exact K1].
Qed.

Lemma fast_quiet : forall Y flush, fast_safe Y flush -> ds_w_size Y = 32768 -> ds_hash_size Y = 32768 ->
  qfacts Y -> flush <> Z_NO_FLUSH -> flush <> Z_FINISH ->
  fast_forced Y flush = 0 /\ KQ (fst (deflate_fast Y flush)) = KQ Y.
Proof.
  intros Y flush (_ & LOK & _) WS HS (LA & AI & SN & _) NN NF. rewrite WS, HS in LOK.
  destruct (floop_quiet _ Y flush LOK LA AI NN) as (EL & K1).
  assert (SN1 : ds_sym_next (tail_st (fill_window Y)) = 0) by (rewrite SN_tail_st, (KQ_sn _ _ K1); exact SN).
  destruct (tail_quiet _ flush NF SN1) as [TF TE].
  unfold fast_forced, loop_forced. rewrite deflate_fast_eq, EL. cbn [fst snd].
  rewrite TE. cbn [fst]. rewrite KQ_tail_st. split; [exact TF| exact K1].
Qed.

Lemma huff_quiet : forall Y flush, huff_safe Y flush -> ds_w_size Y = 32768 -> ds_hash_size Y = 32768 ->
  qfacts Y -> flush <> Z_NO_FLUSH -> flush <> Z_FINISH ->
  huff_forced Y flush = 0 /\ KQ (fst (deflate_huff Y flush)) = KQ Y.
Proof.
  intros Y flush SAFE WS HS (LA & AI & SN & _) NN NF. destruct (huff_safe_open Y flush SAFE WS HS) as (_ & LOK & _).
  destruct (hloop_quiet _ Y flush LOK LA AI NN) as (EL & K1).
  assert (SN1 : ds_sym_next (set_insert (fill_window Y) 0) = 0) by (rewrite SN_si, (KQ_sn _ _ K1); exact SN).
  destruct (tail_quiet _ flush NF SN1) as [TF TE].
  unfold huff_forced, loop_forced. rewrite deflate_huff_res. unfold huff_res, huff_tailres. rewrite EL. cbn [fst snd].
  rewrite TE. cbn [fst]. rewrite KQ_si. split; [exact TF| exact K1].
Qed.

Lemma rle_quiet : forall Y flush, rle_safe Y flush -> ds_w_size Y = 32768 -> ds_hash_size Y = 32768 ->
  qfacts Y -> flush <> Z_NO_FLUSH -> flush <> Z_FINISH ->
  rle_forced Y flush = 0 /\ KQ (fst (deflate_rle Y flush)) = KQ Y.
Proof.
  intros Y flush SAFE WS HS (LA & AI & SN & _) NN NF. destruct (rle_safe_open Y flush SAFE WS HS) as (_ & LOK & _).
  destruct (rloop_quiet _ Y flush LOK LA AI NN) as (EL & K1).
  assert (SN1 : ds_sym_next (set_insert (fill_window Y) 0) = 0) by (rewrite SN_si, (KQ_sn _ _ K1); exact SN).
  destruct (tail_quiet _ flush NF SN1) as [TF TE].
  unfold rle_forced, loop_forced. rewrite deflate_rle_res. unfold rle_res, huff_tailres. rewrite EL. cbn [fst snd].
  rewrite TE. cbn [fst]. rewrite KQ_si. split; [exact TF| exact K1].
Qed.

(** *** deflate_stored keeps the lookahead, the symbols, the held literal, the level and the strategy, and only reads
    input (Zg_slowA_ledger's SLE chain, with the level and the strategy) *)
Definition GLQ (s : deflate_state) : Z * Z * Z * (Z * Z) := (GS s, LSF s).

Lemma keeps_GLQ : keeps GLQ true false.
Proof. constructor; intros; try discriminate; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.

Definition SLQ (a X : deflate_state) : Prop := GLQ X = GLQ a /\ 0 <= cs_avail_in (ds_strm X) <= cs_avail_in (ds_strm a).

Lemma SLQ_refl : forall s, 0 <= cs_avail_in (ds_strm s) -> SLQ s s.
Proof. intros s A. split; [reflexivity| lia]. Qed.
Lemma SLQ_ai : forall a X, SLQ a X -> 0 <= cs_avail_in (ds_strm X).
Proof. intros a X (_ & A & _). exact A. Qed.
Lemma SLQ_trans : forall a b c, SLQ a b -> SLQ b c -> SLQ a c.
Proof. intros a b c (E1 & A1 & B1) (E2 & A2 & B2). split; [congruence| lia]. Qed.
Lemma SLQ_up : forall a X Y, SLQ a X -> GLQ Y = GLQ X -> cs_avail_in (ds_strm Y) = cs_avail_in (ds_strm X) -> SLQ a Y.
Proof. intros a X Y (E1 & A1 & B1) E2 E3. split; [congruence| lia]. Qed.

Lemma SLQ_tsb : forall a X buf len last, SLQ a X -> SLQ a (tr_stored_block X buf len last).
Proof.
  intros a X buf len last H. apply (SLQ_up a X _ H); [exact (k_tr_stored_block GLQ true false keeps_GLQ eq_refl X buf len last)|].
  rewrite (k_tr_stored_block ds_strm true true keeps_strm eq_refl X buf len last). reflexivity.
Qed.

Lemma SLQ_fp : forall a X, SLQ a X -> SLQ a (flush_pending X).
Proof.
  intros a X H. pose proof (LMA_flush_pending X) as E. pose proof (SN_flush_pending X) as E4. unfold LMA in E. unfold SN in E4.
  injection E as E1 E2 E3. pose proof (proj1 (LSF_flush_pending X)) as E5.
  apply (SLQ_up a X _ H); [unfold GLQ, GS; rewrite E1, E2, E4, E5; reflexivity| exact E3].
Qed.

Lemma SLQ_bs : forall a X v, SLQ a X -> SLQ a (set_block_start X v).
Proof. intros a X v H. apply (SLQ_up a X _ H); reflexivity. Qed.

Lemma SLQ_patch : forall a X len, SLQ a X -> SLQ a (RefDeflStored2.sb_patch X len).
Proof. intros a X len H. apply (SLQ_up a X _ H); reflexivity. Qed.

Lemma SLQ_lcopy : forall a X len, SLQ a X -> SLQ a (RefDeflStored4.st_lcopy X len).
Proof. intros a X len H. apply (SLQ_up a X _ H); reflexivity. Qed.

Lemma SLQ_hw : forall a X, SLQ a X -> SLQ a (RefDeflStored5.hw_st X).
Proof. intros a X H. unfold RefDeflStored5.hw_st. destruct (_ <? _); [apply (SLQ_up a X _ H); reflexivity| exact H]. Qed.

Lemma SLQ_rb0 : forall X dst n, 0 <= n -> 0 <= cs_avail_in (ds_strm X) -> SLQ X (fst (read_buf X dst n)).
Proof.
  intros X dst n N A. unfold read_buf. cbv zeta.
  destruct (Z.ltb_spec n (cs_avail_in (ds_strm X))) as [E1|E1]; cbv beta iota.
  - destruct (Z.eqb_spec n 0) as [E2|E2]; cbv beta iota; [apply SLQ_refl; exact A|].
    destruct dst; cbn [fst]; repeat match goal with |- context [if ?c then _ else _] => destruct c end;
      (split; [reflexivity| cbn; lia]).
  - destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0) as [E2|E2]; cbv beta iota; [apply SLQ_refl; exact A|].
    destruct dst; cbn [fst]; repeat match goal with |- context [if ?c then _ else _] => destruct c end;
      (split; [reflexivity| cbn; lia]).
Qed.

Lemma SLQ_rb : forall a X dst n, SLQ a X -> 0 <= n -> SLQ a (fst (read_buf X dst n)).
Proof. intros a X dst n H N. exact (SLQ_trans a X _ H (SLQ_rb0 X dst n N (SLQ_ai _ _ H))). Qed.

Lemma SLQ_rdo : forall a X n, SLQ a X -> 0 <= n -> SLQ a (RefDeflStored6.st_rdo X n).
Proof.
  intros a X n H N. unfold RefDeflStored6.st_rdo. destruct (negb (n =? 0)); [| exact H]. cbv zeta.
  destruct (read_buf X RB_next_out n) as [Y m] eqn:ER. cbv beta iota.
  assert (SY : SLQ a Y) by (replace Y with (fst (read_buf X RB_next_out n)) by (rewrite ER; reflexivity); apply SLQ_rb; assumption).
  apply (SLQ_up a Y _ SY); reflexivity.
Qed.

Lemma SLQ_fillw : forall a X have, SLQ a X -> 0 <= have -> SLQ a (RefDeflStored6.st_fillw X have).
Proof.
  intros a X have H N. unfold RefDeflStored6.st_fillw. destruct (negb (have =? 0)); [| exact H]. cbv zeta.
  destruct (read_buf X (RB_window (ds_strstart X)) have) as [Y m] eqn:ER. cbv beta iota.
  assert (SY : SLQ a Y)
    by (replace Y with (fst (read_buf X (RB_window (ds_strstart X)) have)) by (rewrite ER; reflexivity); apply SLQ_rb; assumption).
  apply (SLQ_up a Y _ SY); reflexivity.
Qed.

Lemma SLQ_emit1 : forall a X flush, SLQ a X -> SLQ a (RefDeflStored6.st_emit1 X flush).
Proof. intros a X flush H. unfold RefDeflStored6.st_emit1. apply SLQ_fp. apply SLQ_patch. apply SLQ_tsb. exact H. Qed.

Lemma SLQ_copy : forall a X left len, SLQ a X -> 0 <= len ->
  SLQ a (fst (RefDeflStored6.st_copy X left len)) /\ 0 <= snd (RefDeflStored6.st_copy X left len).
Proof.
  intros a X left len H N. unfold RefDeflStored6.st_copy. destruct (negb (left =? 0)); cbn [fst snd].
  - split; [apply SLQ_lcopy; exact H|]. unfold RefDeflStored2.lc_len. destruct (Z.ltb_spec len left); cbv beta iota; lia.
  - split; [exact H| exact N].
Qed.

Lemma SLQ_body : forall s flush mb, 0 <= cs_avail_in (ds_strm s) -> SLQ s (fst (fst (deflate_stored_body s flush mb))).
Proof.
  intros s flush mb A. rewrite RefDeflStored6.deflate_stored_body_eq.
  destruct (cs_avail_out (ds_strm s) <? RefDeflStored2.sb_hdr s) eqn:E1; [cbn [fst]; apply SLQ_refl; exact A|].
  destruct (RefDeflStored2.sb_brk s flush mb); [cbn [fst]; apply SLQ_refl; exact A|].
  apply Z.ltb_ge in E1.
  assert (L0 : 0 <= RefDeflStored2.sb_len s).
  { unfold RefDeflStored2.sb_len, RefDeflStored2.sb_len1. cbv zeta.
    pose proof (wrap32_range (RefDeflStored2.sb_left s + cs_avail_in (ds_strm s))) as WR.
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; lia. }
  pose proof (SLQ_emit1 s s flush (SLQ_refl s A)) as S3.
  destruct (SLQ_copy s _ (RefDeflStored2.sb_left s) _ S3 L0) as [S4 L4]. cbv zeta.
  destruct (RefDeflStored6.st_copy (RefDeflStored6.st_emit1 s flush) (RefDeflStored2.sb_left s) (RefDeflStored2.sb_len s)) as [s4 len'] eqn:EC.
  cbn [fst snd] in S4, L4 |- *. apply SLQ_rdo; assumption.
Qed.

Lemma SLQ_loop : forall fuel s flush mb, 0 <= cs_avail_in (ds_strm s) -> SLQ s (fst (deflate_stored_loop fuel s flush mb)).
Proof.
  induction fuel as [|f IH]; intros s flush mb A; [apply SLQ_refl; exact A|].
  rewrite RefDeflStored6.sloop_S. pose proof (SLQ_body s flush mb A) as SB.
  destruct (deflate_stored_body s flush mb) as [[s1 last] broke] eqn:EB. cbn [fst] in SB |- *.
  destruct broke; [exact SB|]. destruct (last =? 0); [| exact SB].
  apply (SLQ_trans s s1 _ SB). apply IH. exact (SLQ_ai _ _ SB).
Qed.

Lemma SLQ_wupd : forall a X used, SLQ a X -> SLQ a (RefDeflStored6.st_wupd X used).
Proof.
  ltac2:(KReplay.run1z (kr_t_DAB_Q13 ()) [] "##[jp%1p%2p%3p'2g0000S10Q10g001QS11g001oS12f2f1O2g003Cg003af1g004>S13O2O1S14g004\S15Q15Q12f!s-%0f0g005<S16!s6%g006]S17g007:S18f4O1f3!t#$8US19g00:1S1:g00;OS1;g00<kS1<f4g00>HS1=g00>fg00?KS1>O1O1S1?O2S1@g00@0S1AQ!u'$ACS1BQ1@O1Q13g00B^S1C!sA%D3S1Dg00EMS1E!sI$S1FO1g00FfS1Gg00GCS1HQ1FO1Q18!sH&IO2Q1IO4O4O2S1J!s?$JO1O2S1Kg00H_S1LQ1K!s8%MQ19Q1:Q1;!um%Q17Q!t$$J<S1Nf4O1Q1Lf4O1O2f3O2S1O!v=+K\S1PQ1L!s_'Pg00L9S1Q!ss$:f4Q1G!sc&Q!v^%O2O2S1Rg00MUS1SQ11Q1BQ1RO1S1TQ13Q1T!t|$R!tD$!s-$O6O2S1UO1S1VQ1?O2Q1<Q1Ug00NiS1WQ1VQ1=Q!v~$2O2Q1Un010!s#$20101S1XO1S1Yg00OFS1ZQ1XO1O2!uk$XQ1YO2Q1X!sY1f4!s600S1[Q!wr$!tz$[!ti&!s-$C!s<$DQ1E!s7$S1\O1!uk$HQ1\!yE%f3!wO']Q1W!sa$]!s@%O2S1^!s:$ZQ1^O1S1_g00PaS1`f3g00R4S1a!st$8!sF$Q1_O2!u]%O2!u\3b!t$$b!wm$!u62O2f!xD%8f3O1f!vD$!{b'6Q!{U'f0!xw-<f5!w2$S1c!uq-c!z`$!ul1cO1S1d!ul,d!zG&!s>$eO2Q1e!uv'f!s?$f!z5%g!t~$g!wR+!z?3Q1Nf5!z:%5!uK%!u,&0Q!z21Q!z,+5!z,&!s]$8!s]%O2S1hQ!z$,hO1S1i!u<$i!t]$h!x=&h!z$'jO1S1k!z$,j!wh$k!y{1j!wE3lO1S1m!x8$l!uW%n!uM$lQ1mO2Q1l!yy25!yy3o!w--o!tb&o!yy3oO1S1p!w3,pO1f4!v:$!w%&q!yy'q!s@%O2S1r!yy'rO1S1sQ1`f4Q!yo,rO1Q1s!yo=t!sv$t!sE%f0g00SFS1uf5f4!yR$M!sF$M!wj$2g00T]S1vg00U7S1wQ!s%&1Q1!v3$x!s-$Q1xO2S1yg00UWS1z!~x%Q1v!#5K$VkS1{Q1E!s=$1O2O6Q!#3{%!zq$7!tE$!yI0f0!y1B6!y1&6!y1%6!y1'|!y1-|O1S1}!y1$}!v8$|!wM&|!y1'~O1S20!|#%21!y4$~Q1WQ20!y41~!vb222O1S23Q1ZQ22!{X'22Q23O2Q2!w82f6!y1224!y1,2!#75$!s-&!y1-24O1S25!y1+25O1f5O2f5!y1&26!y1&26!s@%O2S27!y1&27O1S28Q1`f5!y1,27O1Q28!y1,S29!sh$9!x{'Q1n!w^,8!w^99!wU6!~?%Lf7!wU%7!wU&2:!wU,2:O1S2;Q13Q2;!t\$:!uq&:!wU&2<O1S2=!}`+2<!wR$=!wR/S2>Q2<!wU3?!sn$?!wP$2?!sD3@!w5-@!tB&@!w53@O1S2A!w5,AO1f6O2f6!w5'B!w5'B!s@%O2S2C!w5'CO1S2DQ1`f6!w5-CO1Q2D!w5/E!sh$E!w5+21!w5,9!w519!w8,<!w+&8!w+&8!w+%8!v1'F!w+-FO1S2G!w+$!tS%F!uh&F!w+'H!u'$QQ2HO1!{M02H!vX3I!s`$IO1S2JO2S2K!vh-K!s~&K!vh3KO1S2L!vh,LO1f7O2f7!vh'M!vh'M!s@%O2S2N!vh'NO1S2OQ1`f7!vh-NO1Q2O!vh/!~v$2P!zw,uf8!#3P29Q2>!sM$>O1S2QO2S2R!u8-!#?z%!s-%!u8/RO1S2S!u8,S!xz3T!u8'T!xz,U!u8'UO1S2V!xz3UO1Q2V!u8/!sh%WO1O2f5Q1vQ1yQ1z!|J%S2X!#6<$Q!#67$7!#67$S2YO6!ua;<!sv$!|R$ZO2S2!#@r,2!#@r%2!#@r22[O1S2!#@r+2\!ua3!#@r&2]!ua,!#@r&2^O1S2_!ua3^O1Q2!#@h,S2`!sh$`!ua&2XQ2YO6i201bn0112001!z0%pB212!{|?2I!uK-IO1Q2J!uF1!zj$a!uF,a!z;3b!uF'b!z;,c!uF'cO1S2d!z;3cO1Q2d!uF/e!sh$e!z;?2>!tx->O1Q2Q!tx1!zR$f!tx,f!w@3g!tx'g!w@,h!tx'hO1S2i!w@3hO1Q2i!tx/j!sh$j!w@1!t~8<!t~-<O1Q2Z!t~1!yo$k!t~,k!t~3l!t~'l!t~,m!t~'mO1S2n!t~3mO1Q2n!t~/o!sh$o!t~1!y;7!yO81uf6f5!uN/f5!uM+!#ET,!uP/f5O1!uL+!s5'!#Bc/2p!uP'p!#Bc'2q!uP'qO1S2r!#Bc12qO1Q2r!uP/s!sh$s!uP$3!~M,5O!#A`'!~J&5!#A[&!umO4f3f3f1!s~,3!s~43!s~80!sj'!td$!#=o$4!#Jb'!#K+%2O1f!#IN0<f2!#Am%t!yN-tO!#Jn32tO1S2u!yN,!s1$8!s>&vO2Q2v!w-'w!s?$w!#5@$x!vN$xO!#Jn>2!x@%!w+$!to%!#Dc?2!s]$!sV$!uL&!wa%y!#<-,yO1S2zQ13Q2z!t]$y!#69%y!#<-&{O1S2|!#@4+{Q1WQ2|!#<90{!#<92}O1S2~!yH$}!uJ'2}Q2~O2Q2}!#D`1!#Dp00S30!w',30!t_%!s-%!w0-30O1S3!{2,31!w|%f1!v~&32!{-&3!x>&O2S33!{-&33O1S34Q1`f1!{-,33O1Q34!#Jk;35!sv$!#O7$!u+2O2e!yl$g00XH!#Za$O2ei211HpB0121i224used!s4$2i231X!s1$3i241a!s1$4o").
Qed.

Lemma SLQ_slide3 : forall a X have, SLQ a X -> 0 <= have ->
  SLQ a (fst (RefDeflStored6.st_slide3 X have)) /\ 0 <= snd (RefDeflStored6.st_slide3 X have).
Proof.
  ltac2:(KReplay.run1z (kr_t_DAB_Q13 ()) [] "##=Rp%1p'2g0000S10Q10g001QS11g001oS12f2f1O2g00YcS13g004>S14!s:&Z?g00K\S15f2g00VkS16g00EMS17f3O1O!sM%6]g007:S18f3O1g00Z]S19!sG$2!sG$4\S1:Q1:g00\=S1;Q12f6g00\XS1<Q10Q11!sD%U7S1=!s7%O2f0g00]5S1>!sI+!s/$5g00H_S1?!s7/L9S1@g00;OS1Ag00:1S1Bg005<S1Cf5g00FfS1DQ19f5O1Q18f5!tm%S1EQ1DQ1?Q1E!s?$!s-$!s@%Fg00MUS1GQ!vO$ACS1HQ1FO1S1IQ14Q1I!sV$FO1!sf$FO1O6O2S1JO1S1Kg00>HS1Lg00>fS1Mg00?KS1NO1O1S1OO2S1Pg00<kS1QQ1Jg00NiS1RQ1KQ1LQ!sN$2O2Q1Jn010!s#$20101S1SO1S1Tg00OFS1UQ1S!wN&8US1VQ1SQ1TO2Q1S!s^1g00R4S1WQ1Rf4!u-$!s^$O1O4Q!w%'f5f4O4!s^00S1XO3O2Q13Q14g00]US1Y!wX'!sA$!wq&^2S1ZQ12f5!w_+Q!wk-Q1@Q1AQ1BQ1Cf4!w:$9f4!wR%4!w8'[!wR'[!wR&[!s@'\Q!wM$Q1HQ1\O1S1]!wH$]!sL$\!wH&\!wH'^O1S1_Q1OO2Q1QQ1^Q1RQ1_!vw1^!vw3`O1S1aQ1UQ1`O1O2S1bQ1VQ1`Q1aO2Q1`!sW3c!v6'Q!vv%3!t\$!sb&dO1S1eO2S1fQ1b!u~$:Q12f7!v1%f0!t&$!v<76!v<&6!v<%6!uz'g!v<'g!v<&g!s@'h!v<-hO1S1i!tc$i!sL$h!v<&h!v<'jO1S1k!v<,j!v<$k!v</S1lQ1j!uf3m!sn$mO1O2Q1m!sD1O2f0Q1P!u^,8!uV+f0!t5$!uU'7!uU&7!uU%7!t@'n!uU'n!uU&n!s@'o!uU-oO1S1p!uU$p!sL$o!uU&o!uU'q!uE$@Q1qO1!x`1q!uG3r!s`$r!sF%!{+$SFS1sf7f6!u4$l!sF$lO1O2f4g00T]S1tQ1=!s%'1Q1!xZ$u!s-$Q1u!}?$UW!wz%S1vQ1t!sL$6Q17!s;$!s=$wO6Q!t4-j!t4$j!t4%Q1vQ1wO6i201bn0112001!t~%pB212!w'4r!w@%!su&l!sh,!s:+j!s:,!sw7!s:7g00^MQ1fg00^hQ1eg00_DQ1O!vn$M!s%1N!uM$!s$'!#8A$_aQ1dO1O3O4Q!#8?$5Q!#8:+!#7x'cQ1eO4S1x!#3i+Q!#3d+!s<$O2S1yeQ!s&$!#3e$f4!sR'f3O!#:`$!t3>f4f3O4S1z!t18z!t1'{eQ1{e!w69!t%$4!t%+g00a9f3f!s^$|!s}8!s<$O2ei211NpB0121i221H!s1$2i234have!s4$3i241X!s1$4i251a!s1$5o").
Qed.

Lemma SLQ_final : forall a X flush, SLQ a X -> SLQ a (fst (RefDeflStored6.st_final X flush)).
Proof.
  intros a X flush H. unfold RefDeflStored6.st_final. cbv zeta.
  destruct (_ || _); cbn [fst]; [apply SLQ_fp; apply SLQ_bs; apply SLQ_tsb; exact H| exact H].
Qed.

Lemma SLQ_post_hw : forall a X last flush, SLQ a X -> SLQ a (fst (RefDeflStored6.post_hw X last flush)).
Proof.
  intros a X last flush H. rewrite RefDeflStored6.post_hw_eq.
  destruct (negb (last =? 0)); [exact H|].
  destruct (_ && _); [exact H|].
  destruct (SLQ_slide3 a X (wrap32 (ds_window_size X - ds_strstart X)) H (proj1 (wrap32_range _))) as [S4 N4].
  destruct (RefDeflStored6.st_slide3 X (wrap32 (ds_window_size X - ds_strstart X))) as [s4 have] eqn:ES.
  cbn [fst snd] in S4, N4. cbv beta iota.
  rewrite RefDeflStored6.post_slide_eq. apply SLQ_final. apply SLQ_hw. apply SLQ_fillw; [exact S4|].
  unfold RefDeflStored5.fmin. destruct (_ <? _); cbv beta iota; [exact (SLQ_ai _ _ S4)| exact N4].
Qed.

Lemma SLQ_stored : forall s flush, 0 <= cs_avail_in (ds_strm s) -> SLQ s (fst (deflate_stored s flush)).
Proof.
  intros s flush A. rewrite RefDeflStored6.deflate_stored_eq1.
  pose proof (SLQ_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))) A) as S1.
  destruct (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))))
    as [s1 last] eqn:EL.
  cbn [fst] in S1. rewrite RefDeflStored6.post_loop_eq. apply SLQ_post_hw. apply SLQ_hw. apply SLQ_wupd. exact S1.
Qed.

Lemma stored_quiet : forall Y flush, cs_avail_in (ds_strm Y) = 0 -> KQ (fst (deflate_stored Y flush)) = KQ Y.
Proof.
  intros Y flush AI. destruct (SLQ_stored Y flush ltac:(lia)) as (E & A1 & A2). rewrite AI in A2.
  assert (A0 : cs_avail_in (ds_strm (fst (deflate_stored Y flush))) = 0) by lia.
  unfold GLQ, GS, LSF in E. unfold KQ, QF, LMA, LSF. injection E as E1 E2 E3 E4 E5.
  rewrite E1, E2, E3, E4, E5, A0, AI. reflexivity.
Qed.

(** *** run_compress_func at a quiet state with no input *)
Lemma strat_qb : forall Y flush, strat_ok Y flush -> qfacts Y -> flush <> Z_NO_FLUSH -> flush <> Z_FINISH ->
  strat_forced Y flush = 0 /\ KQ (fst (run_compress_func Y flush)) = KQ Y.
Proof.
  intros Y flush (WS & HS & SH & SR & SFa & SS & LV) QY NN NF. unfold strat_forced, run_compress_func.
  destruct (Z.eqb_spec (ds_level Y) 0) as [L0|L0].
  { split; [reflexivity| exact (stored_quiet Y flush (proj1 (proj2 QY)))]. }
  destruct (Z.eqb_spec (ds_strategy Y) Z_HUFFMAN_ONLY) as [S2|S2].
  { exact (huff_quiet Y flush (SH ltac:(lia) S2) WS HS QY NN NF). }
  destruct (Z.eqb_spec (ds_strategy Y) Z_RLE) as [S3|S3].
  { exact (rle_quiet Y flush (SR ltac:(lia) S3) WS HS QY NN NF). }
  destruct (Z.leb_spec (ds_level Y) 3) as [L3|L3].
  { exact (fast_quiet Y flush (SFa ltac:(lia) S2 S3) WS HS QY NN NF). }
  cbv beta iota.
  apply (slow_quiet Y flush (SS ltac:(lia) S2 S3) WS HS QY); [| exact NN| exact NF].
  unfold slow_walk.
  replace (ds_level Y =? 0) with false by (symmetry; apply Z.eqb_neq; exact L0).
  replace (ds_strategy Y =? Z_HUFFMAN_ONLY) with false by (symmetry; apply Z.eqb_neq; exact S2).
  replace (ds_strategy Y =? Z_RLE) with false by (symmetry; apply Z.eqb_neq; exact S3).
  replace (ds_level Y <=? 3) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
Qed.

(** deflate_blocks' later steps (the block_done arm, flush_pending, last_flush, the finish arms) keep KQ *)
Lemma blocks_arms_qb : forall Y flush, blk_cond Y flush = true -> flush <> Z_FINISH ->
  KQ (fst (dc_blocks Y flush)) = KQ (fst (run_compress_func Y flush)).
Proof.
  intros Y flush HC NF.
  assert (NF' : negb (flush =? Z_FINISH) = true) by (apply Bool.negb_true_iff, Z.eqb_neq; exact NF).
  unfold dc_blocks. rewrite deflate_blocks_eq, HC.
  destruct (run_compress_func Y flush) as [Y1 bs]. cbn [fst].
  destruct bs; cbn [block_state_eqb orb]; cbv beta iota zeta.
  - (* need_more *) destruct (cs_avail_out (ds_strm Y1) =? 0); cbn [fst]; reflexivity.
  - (* block_done *) destruct (cs_avail_out (ds_strm (flush_pending (bdone_st Y1 flush))) =? 0); cbn [fst].
    + rewrite KQ_slf, KQ_fp. apply KQ_bdone.
    + unfold dc_fin. rewrite NF'. cbn [fst]. rewrite KQ_fp. apply KQ_bdone.
  - (* finish_started *) destruct (cs_avail_out (ds_strm (set_status Y1 FINISH_STATE)) =? 0); cbn [fst]; reflexivity.
  - (* finish_done *) unfold dc_fin. rewrite NF'. cbn [fst]. reflexivity.
Qed.

Lemma blocks_qb : forall inp flush R finp Y d, blocks_pathgA4 inp flush R finp Y -> KQ Y = KQ d -> qfacts d ->
  flush <> Z_FINISH -> fc_blocks Y flush = 0 /\ KQ (fst (dc_blocks Y flush)) = KQ d.
Proof.
  intros inp flush R finp Y d BP KY QD NF.
  assert (QY : qfacts Y) by exact (qfacts_KQ Y d KY QD).
  pose proof QY as (LA & AI & SN & MW).
  assert (NF' : negb (flush =? Z_FINISH) = true) by (apply Bool.negb_true_iff, Z.eqb_neq; exact NF).
  unfold fc_blocks. destruct (blk_cond Y flush) eqn:HC.
  - assert (NN : flush <> Z_NO_FLUSH).
    { intros E. subst flush. unfold blk_cond in HC. rewrite AI, LA in HC. cbn in HC. discriminate HC. }
    destruct (strat_qb Y flush (bp_strat_ok inp flush R finp Y BP HC) QY NN NF) as [F K].
    split; [exact F| rewrite (blocks_arms_qb Y flush HC NF), K; exact KY].
  - split; [reflexivity|]. unfold dc_blocks. rewrite deflate_blocks_eq, HC. cbv beta iota zeta.
    unfold dc_fin. rewrite NF'. cbv beta iota. cbn [fst]. exact KY.
Qed.

Lemma body_qb : forall inp flush R d X, body_pathgA4 inp flush R X -> KQ X = KQ d -> qfacts d -> flush <> Z_FINISH ->
  fc_body X flush = 0 /\ KQ (fst (dc_body X flush)) = KQ d.
Proof.
  intros inp flush R d X (OL & HST & RAI & EERR & B98 & B90 & HDR & GZH) KX QD NF.
  assert (QX : qfacts X) by exact (qfacts_KQ X d KX QD).
  destruct HST as [E42|[E57|[E113|E666]]].
  - pose proof (HDR E42) as HH. cbv zeta in HH.
    destruct HH as (W1 & WB & LV & SG & RSS & RP0 & RP6 & LBS & RAD & RAO & FPOK & ST5 & RP5 & OL5 & E5 & B5).
    assert (KY : KQ (flush_pending (zhdr_st X)) = KQ d) by (rewrite KQ_fp, KQ_zhdr; exact KX).
    destruct (Z.eq_dec (ds_pending (flush_pending (zhdr_st X))) 0) as [P0|PN].
    + rewrite (fcb_42 X flush E42 W1 P0 ST5), (dcb_42 X flush E42 W1 P0 ST5).
      exact (blocks_qb inp flush R _ _ d (B5 P0) KY QD NF).
    + rewrite (fcb_42_pn X flush E42 W1 PN), (dcb_42_pn X flush E42 W1 PN). cbn [fst].
      split; [reflexivity| rewrite KQ_slf; exact KY].
  - pose proof (GZH E57) as HG. cbv zeta in HG.
    destruct HG as (GZ0 & LV & SG & RP0 & RP10 & LBS & RAO & FPOK & ST5 & RP5 & OL5 & E5 & B5).
    assert (KY : KQ (flush_pending (gzhdr_st X)) = KQ d) by (rewrite KQ_fp, KQ_gzhdr; exact KX).
    destruct (Z.eq_dec (ds_pending (flush_pending (gzhdr_st X))) 0) as [P0|PN].
    + rewrite (fcb_57 X flush E57 P0), (dcb_57 X flush E57 P0).
      exact (blocks_qb inp flush R _ _ d (B5 P0) KY QD NF).
    + rewrite (fcb_57_pn X flush E57 PN), (dcb_57_pn X flush E57 PN). cbn [fst].
      split; [reflexivity| rewrite KQ_slf; exact KY].
  - rewrite (fcb_113 X flush E113), (dcb_113 X flush E113).
    exact (blocks_qb inp flush R _ X d (B90 E113) KX QD NF).
  - destruct QX as (_ & A0 & _).
    rewrite (fcb_666 X flush E666 A0), (dcb_666 X flush E666 A0).
    exact (blocks_qb inp flush R _ X d (B98 E666 A0) KX QD NF).
Qed.

Theorem defl_qb : forall inp d flush,
  defl_pathgA4 inp flush (deflate_core d flush) d -> flush <> Z_FINISH -> dquiet d = true ->
  cs_avail_in (ds_strm d) = 0 ->
  defl_forced_core d flush = 0 /\ dquiet (fst (deflate_core d flush)) = true.
Proof.
  intros inp d flush PATH NF Q AI.
  assert (QD : qfacts d).
  { unfold dquiet in Q. rewrite !Bool.andb_true_iff, Bool.orb_true_iff, !Z.eqb_eq, Bool.negb_true_iff in Q.
    unfold qfacts. tauto. }
  enough (H : defl_forced_core d flush = 0 /\ KQ (fst (deflate_core d flush)) = KQ d).
  { destruct H as [H1 H2]. split; [exact H1| rewrite (dquiet_KQ _ _ H2); exact Q]. }
  rewrite deflate_core_eq. unfold defl_forced_core.
  destruct (deflateStateCheck d || Z.ltb Z_BLOCK flush || Z.ltb flush 0) eqn:E0.
  { cbn [fst]. split; reflexivity. }
  destruct (Z.eqb (ds_status d) FINISH_STATE && negb (Z.eqb flush Z_FINISH)) eqn:E1.
  { cbn [fst]. split; [reflexivity| exact (KQ_err d Z_STREAM_ERROR)]. }
  destruct (Z.eqb (cs_avail_out (ds_strm d)) 0) eqn:E2.
  { cbn [fst]. split; [reflexivity| exact (KQ_err d Z_BUF_ERROR)]. }
  rewrite !Bool.orb_false_iff in E0. destruct E0 as [[DS B5] B0].
  assert (NE : ~ (ds_status d = 666 /\ flush <> 4)).
  { intros (S & F). rewrite S in E1. unfold FINISH_STATE, Z_FINISH in E1.
    replace (flush =? 4) with false in E1 by (symmetry; apply Z.eqb_neq; exact F). discriminate E1. }
  assert (AN : cs_avail_out (ds_strm d) <> 0) by (apply Z.eqb_neq; exact E2).
  cbv beta iota zeta.
  pose proof (KS_pend d flush) as KP. revert KP.
  destruct (dc_pend d flush) as [s2 r] eqn:EP. intros KP. cbn [fst] in KP.
  pose proof (KQ_of_KS _ _ KP) as K2.
  destruct r as [rc|]; cbv beta iota zeta.
  { cbn [fst]. split; [reflexivity| exact K2]. }
  cbv zeta in PATH. destruct PATH as (OL & HST & RAI & RNI & PERR & POK).
  destruct (POK NE) as (RAO & RLF & RP & LBS & EBUF & PGO).
  assert (BP : body_pathgA4 inp flush (deflate_core d flush) s2).
  { destruct (Z.eq_dec (ds_pending d) 0) as [P0|PN].
    - assert (NRK : ~ rank_err d flush).
      { intros RK. pose proof (dc_pend_rk d flush P0 RK) as C. rewrite EP in C. apply C. reflexivity. }
      rewrite (dc_pend_s1 d flush P0 NRK) in EP. injection EP as <-. exact (proj2 (proj2 (PGO AN) P0) NRK).
    - destruct (proj1 (PGO AN) PN) as (FPOK & RST & OL2 & E2' & B2).
      destruct (Z.eq_dec (cs_avail_out (ds_strm (flush_pending (set_last_flush d flush)))) 0) as [A0|AO2].
      + exfalso. pose proof (dc_pend_s2z d flush PN A0) as C. rewrite EP in C. cbn [snd] in C. discriminate C.
      + rewrite (dc_pend_s2 d flush PN AO2) in EP. injection EP as <-. exact (B2 AO2). }
  exact (body_qb inp flush (deflate_core d flush) d s2 BP K2 QD NF).
Qed.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Api14.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS F_memset.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require DS6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS.  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RDriver_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck Require CkStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_zmisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdModelU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRawU.    
Import ZdRawU(land3_mod4, dstatus_ok, dbound_fixed, dbound_store, dbound_res, dbound_res_tight, dbound_res_store,
  dbound_res_fixed, gz_strl, dwrap_hdr, sx32_add2_lo32, hcrc2, dwrap_nohdr, dwrap, dbound_bad).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import ZdRawP ZdRepP ZdFrameP ZdSmallP ZdUpdP ZdCellsP ZdResetRawP ZdReset2RawP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdResetP.
Import ListNotations.
 
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
#[local] Abbreviation mem := (word -> option byte).



Lemma dfrom_sub_r2 : forall W a n a' n', disjoint_from W a n -> a <= a' -> a' + n' <= a + n -> disjoint_from W a' n'.
Proof.
  induction W as [|[lo hi] W IH]; cbn [disjoint_from]; intros a n a' n' D H1 H2; [exact I|].
  destruct D as [D1 D2]. split; [lia| exact (IH _ _ _ _ D2 H1 H2)].
Qed.
Lemma cell_munch_gap_r2 : forall W (m m' : mem) S g1 g2 o w v,
  munch W m m' -> disjoint_from W (S + g1) (g2 - g1) -> 0 <= S -> S + 5968 <= 2^64 ->
  ((0 <=? g1) && (g2 <=? 5968) && (g1 <=? o) && (o + Z.of_nat w <=? g2))%bool = true ->
  MemRel.cell psegsS m (S + o) w v -> MemRel.cell psegsS m' (S + o) w v.
Proof.
  intros W m m' S g1 g2 o w v MU D SG0 SGH B C.
  rewrite !Bool.andb_true_iff, !Z.leb_le in B. destruct B as (((B1 & B2) & B3) & B4).
  eapply cell_munch; [exact C | exact MU | lia | lia |]. eapply dfrom_sub_r2; [exact D | lia | lia].
Qed.
Fixpoint fupd_all_r2 (m m' : mem) (A : Z) (L : list (Z * nat)) (vs vs' : list Z) : Prop :=
  match L, vs, vs' with
  | [], [], [] => True
  | (o, w) :: L', v :: vs1, v' :: vs1' =>
      (MemRel.cell psegsS m (A + o) w v -> MemRel.cell psegsS m' (A + o) w v') /\ fupd_all_r2 m m' A L' vs1 vs1'
  | _, _, _ => False
  end.
Lemma fields_upd_all_r2 : forall (m m' : mem) A L vs vs',
  MemRel.fields psegsS m A L vs -> fupd_all_r2 m m' A L vs vs' -> MemRel.fields psegsS m' A L vs'.
Proof.
  intros m m' A L. induction L as [|[o w] L IH]; intros [|v vs] [|v' vs'] HF HU;
    cbn [MemRel.fields fupd_all_r2] in HF, HU |- *; try contradiction; try exact I.
  destruct HF as (C & HF). destruct HU as (U & HU). split; [exact (U C)| exact (IH vs vs' HF HU)].
Qed.
Local Ltac gapd MU Sv g1 g2 prover :=
  lazymatch type of MU with munch ?W _ _ =>
    let G := fresh "GAP" in assert (G : disjoint_from W (Sv + g1) (g2 - g1)) by prover end.
Local Ltac gap_cell MU SG0 SGH C :=
  match goal with G : disjoint_from _ (_ + ?g1) (?g2 - _) |- _ =>
    apply (cell_munch_gap_r2 _ _ _ _ g1 g2 _ _ _ MU G SG0 SGH); [reflexivity | exact C] end.
 
Local Ltac subo H := decompose [and] H; repeat match goal with |- _ /\ _ => split end; first [assumption | exact I].

 
 

Lemma drk_raw : forall ds z, deflateStateCheck ds = false ->
  deflateResetKeep (set_strm ds (cstrm_of_call (mkZCall [] 0 z))) = (tr_init (ZdResetP.rk_mid ds z), Z_OK).
Proof.
  intros ds z CHK. unfold deflateResetKeep.
  replace (deflateStateCheck (set_strm ds (cstrm_of_call (mkZCall [] 0 z)))) with false by (rewrite <- CHK; reflexivity).
  cbv zeta. unfold ZdResetP.rk_mid, rk_wrap, ZdResetP.rk_cs. rewrite !ZdResetP.wrap_s2.
  destruct (ds_wrap ds <? 0); reflexivity.
Qed.

Lemma dr_ok : forall ds z, deflateStateCheck ds = false ->
  deflateReset_m ds (mkZCall [] 0 z)
  = (lm_init (tr_init (ZdResetP.rk_mid ds z)), zret_of_cs (ds_strm (lm_init (tr_init (ZdResetP.rk_mid ds z)))) Z_OK).
Proof. intros ds z CHK. unfold deflateReset_m, deflateReset. rewrite (drk_raw ds z CHK). reflexivity. Qed.

Lemma dr_bad : forall ds z, deflateStateCheck ds = true ->
  deflateReset_m ds (mkZCall [] 0 z)
  = (set_strm ds (cstrm_of_call (mkZCall [] 0 z)), zret_of_cs (cstrm_of_call (mkZCall [] 0 z)) Z_STREAM_ERROR).
Proof.
  intros ds z CHK. unfold deflateReset_m, deflateReset, deflateResetKeep.
  replace (deflateStateCheck (set_strm ds (cstrm_of_call (mkZCall [] 0 z)))) with true by (rewrite <- CHK; reflexivity).
  reflexivity.
Qed.

 
Lemma lm_fin : forall s,
  let d := lm_init s in
  ds_window_size d = 2 * ds_w_size s
  /\ ds_head d = arr_fill (arr_set (ds_head s) (ds_hash_size s - 1) NIL) 0 (ds_hash_size s - 1) 0
  /\ ds_max_lazy_match d = cfg_lazy (ds_level s) /\ ds_good_match d = cfg_good (ds_level s)
  /\ ds_nice_match d = cfg_nice (ds_level s) /\ ds_max_chain_length d = cfg_chain (ds_level s)
  /\ ds_strstart d = 0 /\ ds_block_start d = 0 /\ ds_lookahead d = 0 /\ ds_insert d = 0
  /\ ds_prev_length d = 2 /\ ds_match_length d = 2 /\ ds_match_available d = 0 /\ ds_ins_h d = 0
  /\ ds_status d = ds_status s /\ ds_pending d = ds_pending s /\ ds_pending_out d = ds_pending_out s
  /\ ds_wrap d = ds_wrap s /\ ds_bi_valid d = ds_bi_valid s /\ ds_bi_buf d = ds_bi_buf s
  /\ ds_w_bits d = ds_w_bits s /\ ds_hash_bits d = ds_hash_bits s /\ ds_level d = ds_level s
  /\ ds_w_size d = ds_w_size s /\ ds_w_mask d = ds_w_mask s /\ ds_hash_size d = ds_hash_size s
  /\ ds_hash_mask d = ds_hash_mask s /\ ds_hash_shift d = ds_hash_shift s /\ ds_lit_bufsize d = ds_lit_bufsize s
  /\ ds_pending_buf_size d = ds_pending_buf_size s /\ ds_window d = ds_window s /\ ds_prev d = ds_prev s
  /\ ds_pending_buf d = ds_pending_buf s /\ ds_gzhead d = ds_gzhead s /\ ds_self_blk d = ds_self_blk s
  /\ ds_window_blk d = ds_window_blk s /\ ds_prev_blk d = ds_prev_blk s /\ ds_head_blk d = ds_head_blk s
  /\ ds_pending_buf_blk d = ds_pending_buf_blk s /\ ds_strm d = ds_strm s /\ ds_high_water d = ds_high_water s.
Proof.
  intros s. cbv zeta. unfold lm_init. rewrite cfg_eta.
  repeat match goal with |- _ /\ _ => split end; reflexivity.
Qed.

Lemma tree_lens_lm : forall s, tree_lens s -> tree_lens (lm_init s).
Proof. intros s H. unfold lm_init. rewrite cfg_eta. exact H. Qed.

 
Lemma clear_head_get : forall h n i, n = arr_len h -> 1 <= n -> 0 <= i < n ->
  arr_get (arr_fill (arr_set h (n - 1) NIL) 0 (n - 1) 0) i = 0.
Proof.
  intros h n i En Hn Hi. rewrite arr_get_fill.
  unfold arr_inb. rewrite arr_len_set.
  destruct (Z.ltb_spec i (n - 1)) as [Hl|Hl].
  - replace ((0 <=? i) && (i <? 0 + Z.max 0 (n - 1)) && ((0 <=? i) && (i <? arr_len h)))%bool with true; [reflexivity|].
    symmetry. repeat (apply andb_true_intro; split); apply Z.leb_le || apply Z.ltb_lt; lia.
  - replace ((0 <=? i) && (i <? 0 + Z.max 0 (n - 1)) && ((0 <=? i) && (i <? arr_len h)))%bool with false.
    + replace i with (n - 1) by lia. rewrite arr_get_set_same by lia. reflexivity.
    + symmetry. apply andb_false_intro1. apply andb_false_intro2. apply Z.ltb_ge. lia.
Qed.

 
Lemma cfg_tab_cells : forall (m : mem), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0 m ->
  ro_cells psegsS m AddrPS.d_configuration_table [CB 160 cfg_tab_bytes].
Proof.
  intros m URO. apply (P_zmisc.ro_CB_pristine m AddrPS.d_configuration_table 160 cfg_tab_bytes URO).
  - vm_compute. reflexivity.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RDriver_iface.PRELRO_LO. lia.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RDriver_iface.PRELRO_HI. lia.
Qed.

 
Definition lm_set (s : deflate_state) : deflate_state :=
  set_ins_h (set_match_available (set_match_length (set_prev_length (set_insert (set_lookahead (set_block_start
    (set_strstart (set_max_chain_length (set_nice_match (set_good_match (set_max_lazy_match
      (clear_hash (set_window_size s (2 * ds_w_size s))) (cfg_lazy (ds_level s))) (cfg_good (ds_level s)))
      (cfg_nice (ds_level s))) (cfg_chain (ds_level s))) 0) 0) 0) 0) (MIN_MATCH - 1)) (MIN_MATCH - 1)) 0) 0.

Lemma lm_init_set : forall s, lm_init s = lm_set s.
Proof. intros s. unfold lm_init, lm_set. cbv zeta. rewrite cfg_eta. reflexivity. Qed.

Lemma lm_strm : forall s, ds_strm (lm_init s) = ds_strm s.
Proof. intros s. rewrite lm_init_set. reflexivity. Qed.

 



Definition lm_set14 (s : deflate_state) : deflate_state :=
  set_ins_h (set_match_available (set_match_length (set_prev_length (set_insert (set_lookahead (set_block_start
    (set_strstart (set_max_chain_length (set_nice_match (set_good_match (set_max_lazy_match
      (set_matches (clear_hash (set_window_size s (2 * ds_w_size s))) 0)
      (cfg_lazy (ds_level s))) (cfg_good (ds_level s)))
      (cfg_nice (ds_level s))) (cfg_chain (ds_level s))) 0) 0) 0) 0) (MIN_MATCH - 1)) (MIN_MATCH - 1)) 0) 0.

Lemma lm_init14_set : forall s, lm_init14 s = lm_set14 s.
Proof. intros s. unfold lm_init14, lm_init14_c, lm_set14. cbv zeta. rewrite cfg_eta. reflexivity. Qed.

Lemma lm14_strm : forall s, ds_strm (lm_init14 s) = ds_strm s.
Proof. intros s. rewrite lm_init14_set. reflexivity. Qed.

Lemma tree_lens_lm14 : forall s, tree_lens s -> tree_lens (lm_set14 s).
Proof. intros s H. exact H. Qed.

 
Lemma drk14_raw : forall ds z, deflateStateCheck ds = false ->
  deflateResetKeep14 (set_strm ds (cstrm_of_call (mkZCall [] 0 z))) = (ZdResetP.rk_end ds z, Z_OK).
Proof.
  intros ds z CHK. unfold deflateResetKeep14.
  replace (deflateStateCheck (set_strm ds (cstrm_of_call (mkZCall [] 0 z)))) with false by (rewrite <- CHK; reflexivity).
  rewrite ZdResetP.rk_prefix_mid. cbv zeta.
  change (if ds_level (set_gzhead (ZdResetP.rk_mid ds z) 0) =? 0 then ds_matches (set_gzhead (ZdResetP.rk_mid ds z) 0) else 0)
    with (ZdResetP.rk_mt ds).
  unfold ZdResetP.rk_end, ZdResetP.rk_post. cbv zeta.
  reflexivity.
Qed.

Lemma dr14_ok : forall ds z, deflateStateCheck ds = false ->
  deflateReset14_m ds (mkZCall [] 0 z)
  = (lm_init14 (ZdResetP.rk_end ds z), zret_of_cs (ds_strm (lm_init14 (ZdResetP.rk_end ds z))) Z_OK).
Proof. intros ds z CHK. unfold deflateReset14_m, deflateReset14. rewrite (drk14_raw ds z CHK). reflexivity. Qed.

Lemma dr14_bad : forall ds z, deflateStateCheck ds = true ->
  deflateReset14_m ds (mkZCall [] 0 z)
  = (set_strm ds (cstrm_of_call (mkZCall [] 0 z)), zret_of_cs (cstrm_of_call (mkZCall [] 0 z)) Z_STREAM_ERROR).
Proof.
  intros ds z CHK. unfold deflateReset14_m, deflateReset14, deflateResetKeep14.
  replace (deflateStateCheck (set_strm ds (cstrm_of_call (mkZCall [] 0 z)))) with true by (rewrite <- CHK; reflexivity).
  reflexivity.
Qed.



Lemma lm14_of_rk : forall T mt, ds_matches T = 0 -> lm_set14 (ZdResetP.rk_post T mt) = lm_set T.
Proof. intros T mt HM. destruct T. simpl in HM. subst. reflexivity. Qed.

Lemma set_gzhead_same : forall X, set_gzhead X (ds_gzhead X) = X.
Proof. intros X. destruct X. reflexivity. Qed.

Lemma dr14_eq : forall ds z, ds_gzhead ds = 0 ->
  deflateReset14_m ds (mkZCall [] 0 z) = deflateReset_m ds (mkZCall [] 0 z).
Proof.
  intros ds z GZ. destruct (deflateStateCheck ds) eqn:CHK.
  - rewrite (dr14_bad ds z CHK), (dr_bad ds z CHK). reflexivity.
  - rewrite (dr14_ok ds z CHK), (dr_ok ds z CHK).
    assert (E : lm_init14 (ZdResetP.rk_end ds z) = lm_init (tr_init (ZdResetP.rk_mid ds z))).
    { assert (EG : set_gzhead (ZdResetP.rk_mid ds z) 0 = ZdResetP.rk_mid ds z)
        by (rewrite <- GZ; exact (set_gzhead_same (ZdResetP.rk_mid ds z))).
      rewrite lm_init14_set, lm_init_set. unfold ZdResetP.rk_end. rewrite EG.
      apply lm14_of_rk. reflexivity. }
    rewrite E. reflexivity.
Qed.

 
 

 
Lemma cell_rw_C2_in : forall (m : mem) a v A n, MemRel.cell psegsS m a 2 v -> wr_at psegsS m A n ->
  A <= a -> a + 2 <= A + n -> 0 <= a -> rw_cells psegsS m a [C2 (Z_to_bv 64 v)].
Proof.
  intros m a v A n C W H1 H2 H3. pose proof W as (WB0 & WB1 & _).
  split; [apply (CellBridge.cell_ro_cells_C2 psegsS m a v C); lia|].
  cbn [cells_size csize]. apply (wr_at_sub m A n); first [exact W | lia].
Qed.



Lemma out_byte_rd : forall (m : mem) x, 0 <= x < 2^64 -> (x < AddrPS.img_lo \/ AddrPS.img_hi <= x) ->
  wview psegsS m (wa x) <> None -> mrd psegsS m (wa x) <> None.
Proof.
  intros m x RX HX W. unfold mrd. destruct (m (wa x)) as [b|] eqn:E; [discriminate|].
  exfalso. apply W. unfold wview. rewrite E. rewrite (wa_unsigned x) by lia.
  rewrite p_find_segment_1 by lia.
  destruct (Z.leb_spec0 AddrPS.img_lo x); destruct (Z.leb_spec0 (x + 1) AddrPS.seg1_lo);
  destruct (Z.leb_spec0 AddrPS.seg1_lo x); destruct (Z.leb_spec0 (x + 1) AddrPS.seg2_lo);
  destruct (Z.leb_spec0 AddrPS.seg2_lo x); destruct (Z.leb_spec0 (x + 1) AddrPS.seg3_lo);
  destruct (Z.leb_spec0 AddrPS.seg3_lo x); destruct (Z.leb_spec0 (x + 1) AddrPS.img_hi);
    cbn [andb]; first [lia| reflexivity].
Qed.

Lemma junk_CB4 : forall (m : mem) a, wr_at psegsS m a 4 -> (a + 4 <= AddrPS.img_lo \/ AddrPS.img_hi <= a) ->
  exists bs : list byte, rw_cells psegsS m a [CB 4 bs].
Proof.
  intros m a W OUT. pose proof W as (A0 & AN & WV).
  assert (G : forall i, 0 <= i < 4 -> exists b, mrd psegsS m (wa (a + i)) = Some b).
  { intros i Hi. pose proof (out_byte_rd m (a + i) ltac:(lia) ltac:(lia) (WV i Hi)) as R.
    destruct (mrd psegsS m (wa (a + i))) as [b|]; [exists b; reflexivity | contradiction]. }
  destruct (G 0 ltac:(lia)) as (b0 & E0). destruct (G 1 ltac:(lia)) as (b1 & E1).
  destruct (G 2 ltac:(lia)) as (b2 & E2). destruct (G 3 ltac:(lia)) as (b3 & E3).
  exists [b0; b1; b2; b3].
  split; [|exact W].
  split; [cbn [cells_wf cell_wf length]; split; [reflexivity | exact I]|].
  cbn [cells_bytes cbytes app].
  split; [exact A0|]. split; [cbn [length]; lia|].
  intros i Hi. cbn [length] in Hi.
  destruct i as [|[|[|[|i]]]]; [exact E0 | exact E1 | exact E2 | exact E3 | lia].
Qed.

 
Lemma dr_apart_disj : forall L pv ds lo (sp : word) a n, ZdStmt2DP.stk_apart L pv ds lo sp ->
  lo <= a -> a + n <= bv_unsigned sp -> disjoint_from (ZdStmt2DP.strm_ivls L pv ds) a n.
Proof.
  intros L pv ds lo sp a n SA H1 H2. unfold ZdStmt2DP.stk_apart in SA.
  induction SA as [|[x y] W Hxy _ IH]; cbn [disjoint_from]; [exact I|]. cbn [fst snd] in Hxy. split; [lia | exact IH].
Qed.

Lemma disj_app : forall W1 W2 a n, disjoint_from W1 a n -> disjoint_from W2 a n -> disjoint_from (W1 ++ W2) a n.
Proof.
  intros W1 W2 a n. induction W1 as [|[x y] W1 IH]; cbn [app disjoint_from]; [tauto|].
  intros [H1 H2] H3. split; [exact H1 | exact (IH H2 H3)].
Qed.

 
Lemma strm_ivls_blks : forall L pv ds ds', ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds ->
  ds_prev_blk ds' = ds_prev_blk ds -> ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  ZdStmt2DP.strm_ivls L pv ds' = ZdStmt2DP.strm_ivls L pv ds.
Proof.
  intros L pv ds ds' E1 E2 E3 E4 E5. unfold ZdStmt2DP.strm_ivls, LibInvD.def_blks. rewrite E1, E2, E3, E4, E5. reflexivity.
Qed.

 
 



Definition dr_hide (P : Prop) : Prop := P.
 
Local Ltac hide_disj :=
  repeat match goal with H : (0 < ?X /\ ?A) \/ ?B |- _ =>
           let P := fresh "POS" in
           assert (P : 0 < X /\ dr_hide ((0 < X /\ A) \/ B)) by (split; [clear - H; lia| exact H]);
           clear H; rename P into H end;
  repeat match goal with H : ?A \/ ?B |- _ => change (dr_hide (A \/ B)) in H end.
Local Ltac dlia := try unfold dr_hide in *; lia.

 
Local Ltac rw4 F WS S := apply cell_rw_C4 with (S := S) in F; [|exact WS|lia|unfold DS6p.ds6p_SIZE; lia|lia].

Section Reset2.
  Context {rc : runConstT}.
  Hypothesis CK : forall (F : bvmap 5 word) (fc : bv 32), @CkStmtDP.ck_libDP (OP.mkFP F fc).

   
  Lemma dr_lm_part : forall (L : N -> option block) (HA : Z -> option Z) (m1 : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' : word)
      (lo pv : Z) (z1 : zstrm) (ds1 : deflate_state),
    srep_def0 m1 L HA pv z1 ds1 -> mem_inv psegsS m1 -> stk psegsS m1 lo (bv_unsigned sp + -32) -> lo + 32 <= bv_unsigned sp ->
    rw_cells psegsS m1 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] -> frm0 fc ->
    ZdStmt2DP.stk_apart L pv ds1 lo sp ->
    ro_cells psegsS m1 AddrPS.d_configuration_table [CB 160 cfg_tab_bytes] ->
    

    evt psegsS (ZdStmt2DP.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmt2DP.strm_ivls L pv ds1) m1 0
                 (fun m' => srep_def0 m' L HA pv z1 (lm_init14 ds1)))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 pv) s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrPS.f_deflateReset + 0x1c))) fc None m1 (seg_rom psegsS)).
  Proof.
    intros until ds1. intros SR MI1 ST1 LOSP FR1 FRM SA CT1.
    destruct SR as (S & p & gh & SAt). pose proof SAt as SAt0.
    destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
    pose proof ZS as ZS0. unfold zsrep, zsrep_hz in ZS.
    destruct ZS as (ZST & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
    pose proof (proj1 ST1) as LO0.
    pose proof (stk_apart_ranges L pv ds1 S p lo sp BLK SA) as (PVS & SS & WS0 & PS0 & HS0 & BS0).
    destruct (strm_ivls_explicit L pv ds1 S p BLK)
      as (bs & bw & bp & bh & bb & ER & ES & ES' & EWp & EW' & EPp & EP' & EHp & EH' & EBp & EB').
    pose proof (dsk_apart_all pv S p ds1 APt) as AP. cbv zeta in AP.
    destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
    pose proof DIv as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU
                       & IB & BU & HWR).
    pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
    destruct WRb as (WS1 & WW1 & WP1 & WH1 & WB1 & WZ1).
    unfold DS6p.ds6p_SIZE in *. hide_disj.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    assert (WSR : 2^9 <= ds_w_size ds1 <= 2^15) by (rewrite EWS; split; apply Z.pow_le_mono_r; lia).
    assert (HSR : 2^8 <= ds_hash_size ds1 <= 2^16) by (rewrite EHS; split; apply Z.pow_le_mono_r; lia).
     
    pose proof (DS6p.ds6p_w_size _ _ _ _ SC) as CW. pose proof (DS6p.ds6p_hash_size _ _ _ _ SC) as CH.
    pose proof (DS6p.ds6p_head _ _ _ _ SC) as CHD. pose proof (DS6p.ds6p_level _ _ _ _ SC) as CLV.
    pose proof (DSLayout.dsl_window_size DPSImg.psegsS AddrPS.d_static_l_desc AddrPS.d_static_d_desc AddrPS.d_static_bl_desc
                  _ _ _ _ SC) as CWS.
    cbn [ds_w_size ds_hash_size ds_window_size ds_level set_gzhead] in CW, CH, CWS, CLV.
    unfold DPSImg.psegsS in CW, CH, CHD, CWS, CLV.
    apply CellBridge.cell_ro_cells_C4 in CW; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CH; [|lia|lia].
    apply CellBridge.cell_ro_cells_C8 in CHD; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CLV; [|lia|lia].
    apply cell_rw_C8 with (S := S) in CWS; [|exact WS1|lia|unfold DS6p.ds6p_SIZE; lia|lia].
    unfold DS6p.ds6p_headA, MemRel.cells, DPSImg.psegsS in HD.
    assert (CHL : rw_cells psegsS m1 (DSLayout.p_head p + 2 * (ds_hash_size ds1 - 1))
                    [C2 (Z_to_bv 64 (arr_get (ds_head ds1) (ds_hash_size ds1 - 1)))]).
    { eapply cell_rw_C2_in; [apply HD; lia | exact WH1 | lia | lia | lia]. }
     
    eapply (dr_lm1 _ m1 F fc gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra'
              (bv_unsigned sp + -32) pv S (ds_w_size ds1) (ds_hash_size ds1) (DSLayout.p_head p)
              _ _ MI1 PV0 PVH PV8 S0 SH S8 ltac:(lia) ltac:(lia) ltac:(lia) HM2 ltac:(lia)
              ltac:(clear - A_sh EHL; dlia) (proj1 ZST) CW CH CHD CWS CHL).
    intros m2 a3' a4' a5' MI2 MU2 WM2 CWS2 CHL2.
     
    assert (HDP : MemRel.cells psegsS m2 (DSLayout.p_head p) 2 2 (ds_hash_size ds1 - 1) (arr_get (ds_head ds1))).
    { intros i Hi. eapply cell_munch; [apply HD; clear - Hi EHL; lia | exact MU2 | clear - IH Hi; lia | clear - HU Hi EHL; lia |].
      cbn [disjoint_from]. clear - Hi A_sh EHL IH HU HSR. repeat split; dlia. }
    assert (HCB : rw_cells psegsS m2 (bv_unsigned (Z_to_bv 64 (DSLayout.p_head p)))
                    [CB (Z.to_nat (bv_unsigned (Z_to_bv 64 (2 * (ds_hash_size ds1 - 1)))))
                        (u16_bytes (arr_get (ds_head ds1)) (Z.to_nat (ds_hash_size ds1 - 1)))]).
    { rewrite !unsigned_lit by lia. apply cells2_CB; [exact HDP | lia | lia | lia |].
      eapply wr_at_sub; [eapply wr_at_transport; [exact WH1 | exact WM2] | lia ..]. }
    eapply evt_cut; [eapply F_memset.memset_spec; [exact HCB | exact MI2] |].
    intros ms3 (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & m3 & E3 & MU3 & WM3 & MI3 & CB3).
    subst ms3. rewrite !unsigned_lit in MU3, CB3 by lia. change (0 mod 256) with 0 in CB3.
    rewrite ret_pc_even by (first [lia | reflexivity]).
     
    assert (MU13 : munch [(S + 104, S + 112);
                          (DSLayout.p_head p + 2 * (ds_hash_size ds1 - 1), DSLayout.p_head p + 2 * ds_hash_size ds1);
                          (DSLayout.p_head p, DSLayout.p_head p + 2 * (ds_hash_size ds1 - 1))] m1 m3).
    { apply (munch_trans _ m1 m2 m3).
      - eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *. tauto.
      - eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. tauto. }
    pose proof (wmono_trans psegsS m1 m2 m3 WM2 WM3) as WM13.
    pose proof (rw_cells_transport psegsS _ m1 m3 _ _ FR1 MU13 WM13
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - SS HS0 EHL LOSP SPR HSR; repeat split; dlia)) as FR3.
    assert (ST3 : stk psegsS m3 lo (bv_unsigned sp + -32)).
    { eapply stk_transport_disjoint; [exact ST1 | exact MU13 | exact WM13 |].
      cbn [disjoint_from]. clear - SS HS0 EHL LOSP HSR. repeat split; dlia. }
    pose proof (ro_cells_transport psegsS _ m1 m3 _ _ CLV MU13
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - A_sh EHL S0 SH HSR; repeat split; dlia)) as CLV3.
    pose proof (ro_cells_transport psegsS _ m1 m3 _ _ CT1 MU13
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - IS IH HSR EHL; repeat split; dlia)) as CT3.
    pose proof (wr_at_transport psegsS m1 m3 _ _ WS1 WM13) as WS3.
     
    pose proof (DS6p.ds6p_insert _ _ _ _ SC) as F1. pose proof (DS6p.ds6p_lookahead _ _ _ _ SC) as F2.
    pose proof (DS6p.ds6p_prev_length _ _ _ _ SC) as F3. pose proof (DS6p.ds6p_max_chain_length _ _ _ _ SC) as F4.
    pose proof (DS6p.ds6p_max_lazy_match _ _ _ _ SC) as F5. pose proof (DS6p.ds6p_good_match _ _ _ _ SC) as F6.
    pose proof (DS6p.ds6p_nice_match _ _ _ _ SC) as F7. pose proof (DS6p.ds6p_ins_h _ _ _ _ SC) as F8.
    pose proof (DS6p.ds6p_block_start _ _ _ _ SC) as F9. pose proof (DS6p.ds6p_match_length _ _ _ _ SC) as F10.
    pose proof (DS6p.ds6p_match_available _ _ _ _ SC) as F11. pose proof (DS6p.ds6p_strstart _ _ _ _ SC) as F12.
     
    pose proof (MemRel.fields_nth DPSImg.psegsS m1 S _ _ 54 5928 4%nat _ SC eq_refl eq_refl) as F13.
    cbn [ds_matches set_gzhead] in F13.
    unfold DPSImg.psegsS in F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12, F13.
    assert (FS : forall o w v, MemRel.cell psegsS m1 (S + o) w v -> 128 <= o -> o + Z.of_nat w <= 5968 ->
                   MemRel.cell psegsS m3 (S + o) w v).
    { intros o w v C Ho Hw. eapply cell_munch; [exact C | exact MU13 | clear - S0 Ho; lia | clear - SH Hw Ho; lia |].
      cbn [disjoint_from]. clear - A_sh EHL S0 SH HSR Ho Hw. repeat split; dlia. }
    apply FS in F1; [|lia|lia]. apply FS in F2; [|lia|lia]. apply FS in F3; [|lia|lia]. apply FS in F4; [|lia|lia].
    apply FS in F5; [|lia|lia]. apply FS in F6; [|lia|lia]. apply FS in F7; [|lia|lia]. apply FS in F8; [|lia|lia].
    apply FS in F9; [|lia|lia]. apply FS in F10; [|lia|lia]. apply FS in F11; [|lia|lia]. apply FS in F12; [|lia|lia].
    apply FS in F13; [|lia|lia].
    rw4 F2 WS3 S. rw4 F3 WS3 S. rw4 F4 WS3 S. rw4 F5 WS3 S. rw4 F6 WS3 S. rw4 F7 WS3 S. rw4 F8 WS3 S.
    rw4 F10 WS3 S.
     
    replace (S + 5932) with (S + 5928 + 4) in F1 by lia.
    pose proof (two_C4_CB8 m3 (S + 5928) _ _ F13 F1 ltac:(eapply wr_at_sub; [exact WS3 | lia ..]) ltac:(lia) ltac:(lia))
      as F131.
     
    assert (WSL : wr_at psegsS m3 (S + 5960) 4) by (eapply wr_at_sub; [exact WS3 | lia ..]).
    destruct (junk_CB4 m3 (S + 5960) WSL ltac:(clear - IS; dlia)) as (jsl & HSL).
    apply cell_rw_C8 with (S := S) in F9; [|exact WS3|lia|unfold DS6p.ds6p_SIZE; lia|lia].
    replace (S + 172) with (S + 168 + 4) in F12 by lia.
    pose proof (two_C4_CB8 m3 (S + 168) _ _ F11 F12 ltac:(eapply wr_at_sub; [exact WS3 | lia ..]) ltac:(lia) ltac:(lia))
      as F1112.
     
    eapply evt_mono.
    { eapply (dr_lm2 m3 F fc ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (DSLayout.p_head p)) b1 b2 b3 b4 b5 b6 b7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' lo S (ds_level ds1)
                _ _ _ _ _ _ _ _ _ _ jsl _ MI3 ST3 LOSP FR3 S0 SH S8 ltac:(clear - SS; dlia)
                ltac:(clear - IS; dlia) CLV3 ltac:(lia) CT3
                F131 HSL F2 F3 F4 F5 F6 F7 F8 F9 F10 F1112). }
    intros ms' P4. unfold dr_lm2_post in P4.
    destruct P4 as (c1 & c2 & c3 & c4 & c5 & c6 & c7 & m4 & E4 & MU4 & WM4 & MI4 & ST4
                    & GMI & GSL & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11).
     
    assert (MU14 : munch [(S + 104, S + 112);
                          (DSLayout.p_head p + 2 * (ds_hash_size ds1 - 1), DSLayout.p_head p + 2 * ds_hash_size ds1);
                          (DSLayout.p_head p, DSLayout.p_head p + 2 * (ds_hash_size ds1 - 1));
                          (S + 128, S + 132); (S + 152, S + 156); (S + 152, S + 164); (S + 168, S + 176);
                          (S + 180, S + 196); (S + 204, S + 212); (S + 5928, S + 5936); (S + 5960, S + 5964)] m1 m4).
    { apply (munch_trans _ m1 m3 m4).
      - eapply munch_weaken; [|exact MU13]. intros x Hx. cbn [outside] in Hx |- *. first [subo Hx | tauto].
      - eapply munch_weaken; [|exact MU4]. intros x Hx. cbn [outside] in Hx |- *. first [subo Hx | tauto]. }
    pose proof (wmono_trans psegsS m1 m3 m4 WM13 WM4) as WM14.
    unfold ZdStmt2DP.zd_ret. exists t0', t1', t2', c1, c2, c3, c4, c5, c6, c7, t3', t4', t5', t6', fc, m4.
    split; [exact E4|]. split; [exact FRM|]. split; [lia|].
    split.
    { eapply munch_weaken; [|exact MU14]. rewrite ER. intros xa Hx. cbn [app outside] in Hx |- *.
      destruct Hx as (_ & H2 & _ & _ & H5 & _ & _ & _).
      clear - H2 H5 ES ES' EHp EH' EHL HSR. unfold HOOK_HDR in *. repeat split; dlia. }
    split; [exact WM14|]. split; [exact MI4|]. split; [exact ST4|].
     
     
    pose proof (rw_cells_transport psegsS _ m2 m3 _ _ CWS2 MU3 WM3
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - A_sh EHL S0 SH HSR; repeat split; dlia)) as CWS3.
    pose proof (rw_cells_transport psegsS _ m3 m4 _ _ CWS3 MU4 WM4
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - S0; repeat split; dlia)) as CWS4.
    apply rw_C8_cell in CWS4. apply rw_C4_cell in GSL, G2, G3, G4, G5, G6, G7, G8, G10. apply rw_C8_cell in G9.
    apply C8z_two_cells in GMI. destruct GMI as (GMT & G1). replace (S + 5928 + 4) with (S + 5932) in G1 by lia.
    apply C8z_two_cells in G11. destruct G11 as (G11 & G12). replace (S + 168 + 4) with (S + 172) in G12 by lia.
    pose proof (rw_cells_transport psegsS _ m2 m3 _ _ CHL2 MU3 WM3
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - HSR; repeat split; dlia)) as CHL3.
    pose proof (rw_cells_transport psegsS _ m3 m4 _ _ CHL3 MU4 WM4
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - A_sh EHL S0 SH HSR; repeat split; dlia)) as CHL4.
    pose proof (CB0_cells2 m3 (DSLayout.p_head p) (ds_hash_size ds1 - 1) CB3 ltac:(lia)) as Z3.
    rewrite lm_init14_set. exists S, p, gh.
    eapply (srep_at_upd2 m1 m4 L HA pv z1 z1 ds1 (lm_set14 ds1) S p gh _ SAt0 MU14 WM14).
    - cbn [disjoint_from]. clear - A_sw A_wh EHL HSR. repeat split; dlia.
    - cbn [disjoint_from]. clear - A_sp A_ph EHL HSR. repeat split; dlia.
    - eapply zsrep_munch; [exact ZS0 | exact MU14 | exact WM14 |]. cbn [disjoint_from]. clear - A_zs A_zh EHL HSR.
      repeat split; dlia.
    -  
      clear - SC MU14 CWS4 GMT GSL G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 A_sh EHL S0 SH HSR.
      

      assert (SG0 : 0 <= S) by (clear - S0; lia). assert (SGH : S + 5968 <= 2^64) by (clear - SH; lia).
       
      gapd MU14 S 5964 5968 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 164 168 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 176 180 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 196 204 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 112 128 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 5936 5960 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 132 152 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 212 5928 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 0 104 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      eapply fields_upd_all_r2; [exact SC |].
      cbn -[MemRel.cell psegsS]. repeat match goal with |- _ /\ _ => split end.
      all: first [ exact I | intros C; first [ gap_cell MU14 SG0 SGH C | eapply cell_mod; [eassumption | reflexivity] ] ].
    - change (DS6p.ds6p_arrays m4 S ds1).
      eapply ds6u_arrays_munch; [exact AR | exact MU14 | | lia | lia]. cbn [disjoint_from]. clear - A_sh EHL S0 SH HSR.
      repeat split; dlia.
    - change (DS6p.ds6p_pendA m4 p ds1). unfold DS6p.ds6p_pendA in *.
      eapply arr_munch; [exact PB | exact MU14 | | lia | right; lia | reflexivity].
      rewrite Z.mul_1_l. cbn [disjoint_from]. clear - A_sb A_hb EHL HSR. repeat split; dlia.
    - unfold DS6p.ds6p_headA, MemRel.cells, DPSImg.psegsS.
      change (ds_head (lm_set14 ds1)) with (arr_fill (arr_set (ds_head ds1) (ds_hash_size ds1 - 1) NIL) 0 (ds_hash_size ds1 - 1) 0).
      rewrite arr_len_fill, arr_len_set. intros i Hi.
      rewrite (clear_head_get (ds_head ds1) (ds_hash_size ds1) i ltac:(lia) ltac:(lia) ltac:(lia)).
      destruct (Z.lt_ge_cases i (ds_hash_size ds1 - 1)) as [Hl|Hg].
      + eapply cell_munch; [apply Z3; lia | exact MU4 | lia | lia |].
        cbn [disjoint_from]. clear - Hi Hl A_sh EHL S0 SH HSR IH HU. repeat split; dlia.
      + replace i with (ds_hash_size ds1 - 1) by lia. exact (rw_C2z_cell m4 _ CHL4).
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - change (ds_head (lm_set14 ds1)) with (arr_fill (arr_set (ds_head ds1) (ds_hash_size ds1 - 1) NIL) 0 (ds_hash_size ds1 - 1) 0).
      rewrite arr_len_fill, arr_len_set. reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - exact (tree_lens_lm14 ds1 TL).
    - unfold dsk_ranges in RG |- *. cbn -[arr_fill arr_set Z.pow]. lia.
    - unfold dsizesP. cbn -[arr_fill arr_set Z.pow]. rewrite arr_len_fill, arr_len_set.
      repeat match goal with |- _ /\ _ => split end; first [assumption | lia].
    - unfold dsk_bytes in DB8 |- *. cbn -[arr_fill arr_set Z.pow]. exact DB8.
    - unfold dsk_inv. cbn -[arr_fill arr_set Z.pow]. rewrite arr_len_fill, arr_len_set.
      repeat match goal with |- _ /\ _ => split end;
        first [assumption | lia | match goal with H : _ /\ dr_hide ?D |- ?D => exact (proj2 H) end].
  Qed.

  Theorem deflateReset_stmtP0_ok : ZdStmt2DP.deflateReset_stmtP srep_def0.
  Proof.
    unfold ZdStmt2DP.deflateReset_stmtP, ZdStmt2DP.zd_pre, ZdStmt2DP.P_DEFLATERESET.
    intros L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv z ds SR (MI & ST & LOSP & SP16 & RA2 & FRM) SA URO ATL PVI.
    unfold ZdStmtDP.ZD_STACK_P in LOSP.
    pose proof SR as SR0. destruct SR as (S & p & gh & SAt). pose proof SAt as SAt0.
    destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
    pose proof DIv as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU
                       & IB & BU & HWR).
    pose proof (stk_apart_ranges L pv ds S p lo sp BLK SA) as (PVS & SS & WS0 & PS0 & HS0 & BS0).
    destruct (strm_ivls_explicit L pv ds S p BLK)
      as (bs & bw & bp & bh & bb & ER & ES & ES' & EWp & EW' & EPp & EP' & EHp & EH' & EBp & EB').
    pose proof (proj1 ST) as LO0. pose proof (@ATOP_lo rc) as AL.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    unfold DS6p.ds6p_SIZE in *. hide_disj.
     
    pose proof (cfg_tab_cells m URO) as CT.
    assert (DT : forall hi, disjoint_from (ZdStmt2DP.strm_ivls L pv ds ++ [(lo, hi)]) AddrPS.d_configuration_table
                              (Z.of_nat (cells_size [CB 160 cfg_tab_bytes]))).
    {  
      intros hi. unfold ZdStmt2DP.strm_ivls. cbn [app disjoint_from]. simpl_sizes.
      split; [unfold ZdStmtDP.ZSTRM_SIZE; clear - PVI; dlia|].
      apply disjoint_out_img; [exact (blk_ivls_out L ds S p BLK)| lia| lia|].
      cbn [disjoint_from]. clear - ATL AL. split; [dlia| exact I]. }
     
    eapply (dr_entry _ m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv
              MI ST ltac:(lia)).
    intros m0 MI0 ST0 FR0 MU0 WM0.
    assert (SRm0 : srep_def0 m0 L HA pv z ds).
    { exists S, p, gh. eapply srep_at_munch_off; [exact SAt0 | exact MU0 | exact WM0 | ..].
      all: cbn [disjoint_from]; unfold DS6p.ds6p_SIZE; clear - PVS SS WS0 PS0 HS0 BS0 LOSP; repeat split; dlia. }
    assert (SA0 : ZdStmt2DP.stk_apart L pv ds lo (Z_to_bv 64 (bv_unsigned sp + -32))).
    { eapply stk_apart_mono; [exact SA | rewrite unsigned_lit by lia; lia]. }
    eapply evt_cut.
    { exact (ZdResetP.deflateResetKeep_gen CK L HA m0 F fc (Z_to_bv 64 (addr! (AddrPS.f_deflateReset + 0x1c)))
               (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 pv) s1 a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv z ds SRm0 MI0
               ltac:(rewrite unsigned_lit by lia; exact ST0) ltac:(rewrite unsigned_lit by lia; lia)
               ltac:(rewrite unsigned_lit by lia; clear - SP16; Z.div_mod_to_equations; lia)
               ltac:(rewrite unsigned_lit by lia; reflexivity) FRM SA0). }
    intros ms1 POST1.
     
    assert (CHKd : deflateStateCheck ds = true \/ deflateStateCheck ds = false) by (destruct (deflateStateCheck ds); auto).
    destruct CHKd as [CHK|CHK].
    -  
      rewrite (ZdResetP.drk_bad ds z CHK) in POST1. rewrite (dr14_bad ds z CHK). cbv beta iota in POST1 |- *.
      destruct POST1 as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & fc' & m1
                         & E1 & FRM1 & RCR & MU1 & WM1 & MI1 & ST1 & SR1).
      subst ms1. rewrite ret_pc_even by (first [lia | reflexivity]).
      rewrite unsigned_lit in MU1, ST1 by lia.
      pose proof (rw_cells_transport psegsS _ m0 m1 _ _ FR0 MU1 WM1
                    ltac:(apply disj_app; [eapply dr_apart_disj; [exact SA | lia | simpl_sizes; lia]
                                          | cbn [disjoint_from]; simpl_sizes; split; [lia | exact I]])) as FR1.
      eapply evt_mono.
      { eapply (dr_ret_bad m1 F fc' ra sp gp tp t0' t1' t2' s0 s1 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6' _ _ _ lo _ ST1 ltac:(lia) FR1 RCR); cbn; try unfold Z_STREAM_ERROR; lia. }
      intros ms' (E & ST').
      unfold ZdStmt2DP.zd_ret. exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', fc', m1.
      split; [exact E|]. split; [exact FRM1|]. split; [exact RCR|].
      split.
      { apply (munch_trans _ m m0 m1).
        - eapply munch_weaken; [|exact MU0]. rewrite ER. intros x Hx. cbn [app outside] in Hx |- *.
          destruct Hx as (_ & _ & _ & _ & _ & _ & Hl & _). clear - Hl LOSP. split; [lia | exact I].
        - eapply munch_weaken; [|exact MU1]. rewrite ER. intros x Hx. cbn [app outside] in Hx |- *.
          destruct Hx as (H1 & H2 & H3 & H4 & H5 & H6 & Hl & _). clear - H1 H2 H3 H4 H5 H6 Hl LOSP.
          repeat split; first [assumption | lia]. }
      split; [exact (wmono_trans psegsS m m0 m1 WM0 WM1)|]. split; [exact MI1|]. split; [exact ST'|].
      exact SR1.
    -  
      rewrite (ZdResetP.drk_ok ds z CHK) in POST1. rewrite (dr14_ok ds z CHK). cbv beta iota in POST1 |- *.
      destruct POST1 as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & fc' & m1
                         & E1 & FRM1 & RCR & MU1 & WM1 & MI1 & ST1 & SR1).
      subst ms1. rewrite ret_pc_even by (first [lia | reflexivity]).
      rewrite unsigned_lit in MU1, ST1 by lia.
      destruct (ZdResetP.rk_fin ds z) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                          & _ & _ & _ & _ & _ & F27 & F28 & F29 & F30 & F31 & _).
      cbv zeta in F27, F28, F29, F30, F31.
      pose proof (strm_ivls_blks L pv ds (ZdResetP.rk_end ds z) F27 F28 F29 F30 F31) as EIV.
      pose proof (rw_cells_transport psegsS _ m0 m1 _ _ FR0 MU1 WM1
                    ltac:(apply disj_app; [eapply dr_apart_disj; [exact SA | lia | simpl_sizes; lia]
                                          | cbn [disjoint_from]; simpl_sizes; split; [lia | exact I]])) as FR1.
      pose proof (ro_cells_transport psegsS _ m m0 _ _ CT MU0
                    ltac:(cbn [disjoint_from]; simpl_sizes; clear - ATL AL LOSP; split; [lia | exact I])) as CT0.
      pose proof (ro_cells_transport psegsS _ m0 m1 _ _ CT0 MU1 (DT _)) as CT1.
      rewrite (lm14_strm (ZdResetP.rk_end ds z)).
      replace (zr_rc (zret_of_cs (ds_strm (ZdResetP.rk_end ds z)) Z_OK)) with 0 by reflexivity.
      remember (ZdResetP.rk_end ds z) as ds1 eqn:Eds1.
      eapply evt_mono.
      { exact (dr_lm_part L HA m1 F fc' ra sp gp tp t0' t1' t2' s0 s1 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3' t4' t5' t6' _ lo pv _ ds1 SR1 MI1 ST1 ltac:(lia) FR1 FRM1
                 ltac:(unfold ZdStmt2DP.stk_apart; rewrite EIV; exact SA) CT1). }
      intros ms' (u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & fc'' & m4
                  & E4 & FRM4 & RC4 & MU4 & WM4 & MI4 & ST4 & SR4).
      unfold ZdStmt2DP.zd_ret. exists u0, u1, u2, d1, d2, d3, d4, d5, d6, d7, u3, u4, u5, u6, fc'', m4.
      split; [exact E4|]. split; [exact FRM4|]. split; [exact RC4|].
      split.
      { rewrite EIV in MU4. apply (munch_trans _ m m1 m4); [| exact MU4].
        apply (munch_trans _ m m0 m1).
        - eapply munch_weaken; [|exact MU0]. rewrite ER. intros x Hx. cbn [app outside] in Hx |- *.
          destruct Hx as (_ & _ & _ & _ & _ & _ & Hl & _). clear - Hl LOSP. split; [lia | exact I].
        - eapply munch_weaken; [|exact MU1]. rewrite ER. intros x Hx. cbn [app outside] in Hx |- *.
          destruct Hx as (H1 & H2 & H3 & H4 & H5 & H6 & Hl & _). clear - H1 H2 H3 H4 H5 H6 Hl LOSP.
          repeat split; first [assumption | lia]. }
      split; [exact (wmono_trans psegsS m m1 m4 (wmono_trans psegsS m m0 m1 WM0 WM1) WM4)|].
      split; [exact MI4|]. split; [exact ST4|]. exact SR4.
  Qed.
End Reset2.

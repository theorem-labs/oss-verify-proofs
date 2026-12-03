(*                        (              ; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/Zd/ZdReset2A1.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/DUA/Zd/ZdReset2A1.v (0 replay lines;
   BYTECMP: the zlib functions of api-driver.asan are RELOC-UB, same size as 11-15), then            's            and
             ; the 11-15 AddrA sums are kept as written; declines_a1: no rows. One proof is new: cfg_rowA's 11-15 proof
   read configuration_table through Zd/A_drStmt's literal cfg_tab_bytesA, which r2's A_drStmt edition dropped (it listed
   the 11-15 image's compress_func pointers); its r2 proof reads each row's first 8 bytes from the r2 image, as
              's ZdParamsA2.cfg_funcA_ro reads the func cell, through         's A_tr_IA.ro_CB_relroA (page
   AddrA.seg2_lo / AddrA.seg2_hi, the names of r2's ABase.ARELRO_LO / ARELRO_HI). Statement unchanged.      (proof
   only): lm_fin_invA's range lias get their facts by `clear -`, with the plain lia as fallback. Same names. *)
(*              (ASan deflate, deflateReset's whole call, part 1): the kit. deq_reset_okA:        's
   ZdDeqResetU.deq_reset_core with ds1's shape read from the twin's dsizesA / dsk_invA / tree_lens through DREL;
   lm_fin_invA: srep_defA's model facts after lm_init (in U's setter form ZdReset2U.lm_set); cfg_rowA: one level's
   configuration_table row read through the unwritten RELRO page (DeflPremA.relro_noneA; A_tr_IA.ro_CB_relroA, the table's
   bytes A_drStmt.cfg_tab_bytesA by vm_compute); strm_apart_disjA: the stream's intervals miss the free stack (U's
   dr_apart_disj); drA_ms_rwA / drA_ms_cellsA: the match block S + 152 .. S + 212 as adrA_lm's cells, from the DS6a
   scalars before and back to E1 cells after.
   zlib 1.4 (                 ): the model row is Api14.deflateReset14_m, whose lm_init is Api14.lm_init14 (1.3.1's
   plus matches := 0). Its setter form lm_set14 and its facts (lm_init14_set, lm14_strm, lm14_fin, tree_lens_lm14,
   clear_head_getA, disj_appA) are HERE, so this lift no longer imports U's ZdReset2U / ZdReset2RawU (1.3.1 forms
   behind U's own walk). deq_reset_okA (the 1.3.1 DEQ row) is gone: ZdReset2A4 takes the 1.4 row as a Section
   hypothesis until the model-level 1.4 DEQ lemma exists. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a DS6a DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_tr_IA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdDeflRepA ZdStmtA A_ckitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_drStmt.
(*         this text's cut imports (U's ZdDeqResetU / ZdReset2U) loaded spec/zmodel/HuffGen2, whose
   `Zify.zify_post_hook ::= Z.div_mod_to_equations` the texts that load this one were written under *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require HuffGen2.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

(** ** the model: Api14.lm_init14 in setter form (the row through cfg_eta), so a projection of it reduces (U's
       ZdReset2U.lm_set at 1.3.1; 1.4 adds matches := 0 after CLEAR_HASH) *)

Definition lm_set14 (s : deflate_state) : deflate_state :=
  set_ins_h (set_match_available (set_match_length (set_prev_length (set_insert (set_lookahead (set_block_start
    (set_strstart (set_max_chain_length (set_nice_match (set_good_match (set_max_lazy_match
      (set_matches (clear_hash (set_window_size s (2 * ds_w_size s))) 0)
      (cfgA_lazy (ds_level s))) (cfgA_good (ds_level s)))
      (cfgA_nice (ds_level s))) (cfgA_chain (ds_level s))) 0) 0) 0) 0) (MIN_MATCH - 1)) (MIN_MATCH - 1)) 0) 0.

Lemma lm_init14_set : forall s, Api14.lm_init14 s = lm_set14 s.
Proof. intros s. unfold Api14.lm_init14, Api14.lm_init14_c, lm_set14. cbv zeta. rewrite cfg_eta. reflexivity. Qed.

Lemma lm14_strm : forall s, ds_strm (Api14.lm_init14 s) = ds_strm s.
Proof. intros s. rewrite lm_init14_set. reflexivity. Qed.

(** lm_init14's fields (U's ZdReset2U.lm_fin, with matches) *)
Lemma lm14_fin : forall s,
  let d := lm_set14 s in
  ds_window_size d = 2 * ds_w_size s
  /\ ds_head d = arr_fill (arr_set (ds_head s) (ds_hash_size s - 1) NIL) 0 (ds_hash_size s - 1) 0
  /\ ds_max_lazy_match d = cfgA_lazy (ds_level s) /\ ds_good_match d = cfgA_good (ds_level s)
  /\ ds_nice_match d = cfgA_nice (ds_level s) /\ ds_max_chain_length d = cfgA_chain (ds_level s)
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
  /\ ds_pending_buf_blk d = ds_pending_buf_blk s /\ ds_strm d = ds_strm s /\ ds_high_water d = ds_high_water s
  /\ ds_matches d = 0.
Proof. intros s. cbv zeta. repeat match goal with |- _ /\ _ => split end; reflexivity. Qed.

Lemma tree_lens_lm14 : forall s, tree_lens s -> tree_lens (lm_set14 s).
Proof. intros s H. exact H. Qed.

(** the cleared head: all NIL (U's ZdReset2U.clear_head_get, word for word) *)
Lemma clear_head_getA : forall h n i, n = arr_len h -> 1 <= n -> 0 <= i < n ->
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

(** U's ZdReset2U.disj_app, word for word *)
Lemma disj_appA : forall W1 W2 a n, disjoint_from W1 a n -> disjoint_from W2 a n -> disjoint_from (W1 ++ W2) a n.
Proof.
  intros W1 W2 a n. induction W1 as [|[x y] W1 IH]; cbn [app disjoint_from]; [tauto|].
  intros [H1 H2] H3. split; [exact H1 | exact (IH H2 H3)].
Qed.

(** ** a mapped word has a 4-byte cell, whatever it holds (1.4: adrA_lm zeroes the word at S + 5960, which no scalar
       of the representation names) *)

(** DUA/Zi/A_hookF.rw_cells_C4_of_bytesA, word for word (that text is a walk of another function) *)
Lemma rw_C4_of_bytesA : forall (m : mem) (a : Z) (b0 b1 b2 b3 : byte),
  0 <= a -> a + 4 <= 2^64 ->
  mrd psegs m (Mem.wa a) = Some b0 -> mrd psegs m (Mem.wa (a + 1)) = Some b1 ->
  mrd psegs m (Mem.wa (a + 2)) = Some b2 -> mrd psegs m (Mem.wa (a + 3)) = Some b3 ->
  wr_at psegs m a 4 ->
  rw_cells psegs m a [C4 (le_bytes_to_word [b0; b1; b2; b3])].
Proof.
  intros m a b0 b1 b2 b3 A0 A4 R0 R1 R2 R3 W. split; [| exact W].
  split; [cbn; tauto|]. cbn [cells_bytes cbytes]. rewrite app_nil_r.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.F_fmt_fp_lib.le4_of_bytes by reflexivity.
  split; [exact A0|]. split; [cbn [length]; lia|].
  intros i Hi. cbn [length] in Hi.
  destruct i as [|[|[|[|i]]]]; cbn [nth_error Z.of_nat];
    [rewrite Z.add_0_r; exact R0| | | | lia].
  - replace (a + Z.pos 1) with (a + 1) by lia. exact R1.
  - replace (a + Z.pos 2) with (a + 2) by lia. exact R2.
  - replace (a + Z.pos 3) with (a + 3) by lia. exact R3.
Qed.

Lemma c4_of_mappedA : forall (m : mem) a, MemRel.mapped m a 4 -> 0 <= a -> a + 4 <= 2 ^ 64 ->
  exists v, rw_cells psegs m a [C4 v].
Proof.
  intros m a M A0 A4.
  assert (RD : forall i, 0 <= i < 4 -> exists b, mrd psegs m (Mem.wa (a + i)) = Some b).
  { intros i Hi. assert (Hm : m (Mem.wa (a + i)) <> None) by (apply M; rewrite Mem.wa_unsigned by lia; lia).
    unfold mrd. destruct (m (Mem.wa (a + i))) as [b|]; [eauto | contradiction]. }
  destruct (RD 0 ltac:(lia)) as [b0 B0]. rewrite Z.add_0_r in B0.
  destruct (RD 1 ltac:(lia)) as [b1 B1]. destruct (RD 2 ltac:(lia)) as [b2 B2]. destruct (RD 3 ltac:(lia)) as [b3 B3].
  exists (le_bytes_to_word [b0; b1; b2; b3]).
  apply rw_C4_of_bytesA; try assumption. apply A_ckitF.wr_at_of_mapped; assumption.
Qed.

(** ** srep_defA's model facts after lm_init *)

Lemma lm_fin_invA : forall s S p,
  ZdRepA.dsk_rangesA s -> ZdRepA.dsizesA s -> ZdRepA.dsk_bytesA s -> ZdRepA.dsk_invA s S p ->
  let d := lm_set14 s in
  ZdRepA.dsk_rangesA d /\ ZdRepA.dsizesA d /\ ZdRepA.dsk_bytesA d /\ ZdRepA.dsk_invA d S p.
Proof.
  intros s S p RG DZ DB DI. cbv zeta.
  pose proof (lm14_fin s) as LF. cbv zeta in LF.
  destruct LF as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19
                  & E20 & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E28 & E29 & E30 & E31 & E32 & E33 & _ & _ & _ & _ & _
                  & _ & _ & E41 & _).
  unfold ZdRepA.dsk_rangesA, ZdRepA.dsizesA, ZdRepA.dsk_bytesA, ZdRepA.dsk_invA in *.
  rewrite E1, E2, E7, E9, E10, E15, E16, E17, E18, E19, E20, E21, E22, E23, E24, E25, E26, E27, E28, E29, E30, E31, E32,
    E33, E41.
  rewrite arr_len_fill, arr_len_set.
  destruct RG as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8).
  destruct DZ as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & Z13 & Z14).
  destruct DI as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12 & I13 & I14 & I15 & I16 & I17 & I18 & I19
                  & I20 & I21 & I22 & I23 & I24 & I25 & I26 & I27 & I28 & I29 & I30 & I31 & I32 & I33).
  assert (WP : 0 < ds_w_size s) by (rewrite Z3; apply Z.pow_pos_nonneg; lia).
  (*             (    , proof only): the range goals' lias get the range and size facts only, the safe form
     first [ (clear - ..; lia) | lia ] (3.1 s u in one sentence at load 134 over the whole context) *)
  split; [repeat split; first [ (clear - R1 R2 R3 R4 R5 R6 R7 R8 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 Z14 WP; lia)
                              | lia ]|].
  split; [repeat split; first [assumption | lia]|].
  split; [exact DB|].
  (*             (    , proof only): the invariant goals' lias without the 34 rewrite equations E*, safe form *)
  repeat split; first [ assumption
                      | (clear - I1 I2 I3 I4 I5 I6 I7 I8 I9 I10 I11 I12 I13 I14 I15 I16 I17 I18 I19 I20 I21 I22 I23 I24
                                 I25 I26 I27 I28 I29 I30 I31 I32 I33 R1 R2 R3 R4 R5 R6 R7 R8 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8
                                 Z9 Z10 Z11 Z12 Z13 Z14 WP; lia)
                      | lia ].
Qed.

(** ** one level's row of configuration_table, through the unwritten RELRO page *)

Lemma cfg_rowA : forall (m : mem) lv, DeflPremA.relro_noneA m -> 0 <= lv <= 9 ->
  ro_cells psegs m (AddrA.d_configuration_table + 16 * lv) (cfgA_row lv).
Proof.
  (*             r2 port, as            's ZdParamsA2.cfg_funcA_ro: the 11-15 proof read the whole table through
     Zd/A_drStmt's literal cfg_tab_bytesA, which r2's A_drStmt edition dropped (it listed the 11-15 image's three
     compress_func pointers). Here each row's first 8 bytes, its four u16 fields, are read from the r2 image itself. *)
  intros m lv HR Hl.
  assert (IB : image_bytes psegs (AddrA.d_configuration_table + 16 * lv) 8 = Some (cells_bytes (cfgA_row lv))).
  { assert (HIN : lv = 0 \/ lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8 \/ lv = 9)
      by lia.
    destruct HIN as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]; vm_compute;
      repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]. }
  pose proof (A_tr_IA.ro_CB_relroA m _ 8 _
                ltac:(intros i Hi; apply HR; unfold ABase.ARELRO_LO, ABase.ARELRO_HI; lia) IB
                ltac:(lia) ltac:(lia)) as RT.
  destruct RT as (_ & B). cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  split; [cbn; tauto | exact B].
Qed.

(** ** the stream's intervals miss any range inside the free stack *)

Lemma strm_apart_disjA : forall L pv ds lo hi a n,
  Forall (fun iv => fst iv >= hi \/ snd iv <= lo) (ZdStmtA.strm_ivlsA L pv ds) ->
  lo <= a -> a + n <= hi -> disjoint_from (ZdStmtA.strm_ivlsA L pv ds) a n.
Proof.
  intros L pv ds lo hi a n SA H1 H2.
  induction SA as [|[x y] W Hxy _ IH]; cbn [disjoint_from]; [exact I|]. cbn [fst snd] in Hxy. split; [lia | exact IH].
Qed.

(** ** the match block S + 152 .. S + 212 *)

Local Ltac c4A C MS :=
  eapply A_ckitF.rw_at_eq;
  [| apply A_ckitF.rw_of_cell4; [exact C | eapply A_ckitF.mapped_sub'; [exact MS | lia | lia] | lia | lia]]; lia.

Lemma drA_ms_rwA : forall (m : mem) S p Y gh, DS6a.ds6a_scalars m S p (set_gzhead Y gh) -> MemRel.mapped m S 5968 ->
  0 <= S -> S + 5968 <= 2 ^ 64 ->
  rw_cells psegs m (S + 152)
    (drA_ms (Z_to_bv 64 (ds_block_start Y)) (Z_to_bv 64 (ds_match_length Y)) (Z_to_bv 64 (ds_prev_match Y))
            (Z_to_bv 64 (ds_match_available Y)) (Z_to_bv 64 (ds_strstart Y)) (Z_to_bv 64 (ds_match_start Y))
            (Z_to_bv 64 (ds_lookahead Y)) (Z_to_bv 64 (ds_prev_length Y)) (Z_to_bv 64 (ds_max_chain_length Y))
            (Z_to_bv 64 (ds_max_lazy_match Y)) (Z_to_bv 64 (ds_level Y)) (Z_to_bv 64 (ds_strategy Y))
            (Z_to_bv 64 (ds_good_match Y)) (Z_to_bv 64 (ds_nice_match Y))).
Proof.
  intros m S p Y gh SC MS S0 SH. unfold drA_ms.
  pose proof (DS6a.ds6a_block_start _ _ _ _ SC) as C1. pose proof (DS6a.ds6a_match_length _ _ _ _ SC) as C2.
  pose proof (DS6a.ds6a_prev_match _ _ _ _ SC) as C3. pose proof (DS6a.ds6a_match_available _ _ _ _ SC) as C4.
  pose proof (DS6a.ds6a_strstart _ _ _ _ SC) as C5. pose proof (DS6a.ds6a_match_start _ _ _ _ SC) as C6.
  pose proof (DS6a.ds6a_lookahead _ _ _ _ SC) as C7. pose proof (DS6a.ds6a_prev_length _ _ _ _ SC) as C8.
  pose proof (DS6a.ds6a_max_chain_length _ _ _ _ SC) as C9. pose proof (DS6a.ds6a_max_lazy_match _ _ _ _ SC) as C10.
  pose proof (DS6a.ds6a_level _ _ _ _ SC) as C11. pose proof (DS6a.ds6a_strategy _ _ _ _ SC) as C12.
  pose proof (DS6a.ds6a_good_match _ _ _ _ SC) as C13. pose proof (DS6a.ds6a_nice_match _ _ _ _ SC) as C14.
  apply A_ckitF.rw_cons.
  { apply A_ckitF.rw_of_cell8; [exact C1 | eapply A_ckitF.mapped_sub'; [exact MS | lia | lia] | lia | lia]. }
  cbn [csize]. apply A_ckitF.rw_cons; [c4A C2 MS|].
  cbn [csize]. apply A_ckitF.rw_cons; [c4A C3 MS|].
  cbn [csize]. apply A_ckitF.rw_cons; [c4A C4 MS|].
  cbn [csize]. apply A_ckitF.rw_cons; [c4A C5 MS|].
  cbn [csize]. apply A_ckitF.rw_cons; [c4A C6 MS|].
  cbn [csize]. apply A_ckitF.rw_cons; [c4A C7 MS|].
  cbn [csize]. apply A_ckitF.rw_cons; [c4A C8 MS|].
  cbn [csize]. apply A_ckitF.rw_cons; [c4A C9 MS|].
  cbn [csize]. apply A_ckitF.rw_cons; [c4A C10 MS|].
  cbn [csize]. apply A_ckitF.rw_cons; [c4A C11 MS|].
  cbn [csize]. apply A_ckitF.rw_cons; [c4A C12 MS|].
  cbn [csize]. apply A_ckitF.rw_cons; [c4A C13 MS|].
  cbn [csize]. c4A C14 MS.
Qed.

Local Ltac e4A H := apply ZdDeflRepA.rw4_cellA; eapply A_ckitF.rw_at_eq; [| exact H]; lia.

Lemma drA_ms_cellsA : forall (m : mem) S (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Z),
  rw_cells psegs m (S + 152)
    (drA_ms (Z_to_bv 64 a1) (Z_to_bv 64 a2) (Z_to_bv 64 a3) (Z_to_bv 64 a4) (Z_to_bv 64 a5) (Z_to_bv 64 a6)
            (Z_to_bv 64 a7) (Z_to_bv 64 a8) (Z_to_bv 64 a9) (Z_to_bv 64 a10) (Z_to_bv 64 a11) (Z_to_bv 64 a12)
            (Z_to_bv 64 a13) (Z_to_bv 64 a14)) ->
  MemRel.cell Segs6a.s6a_segs m (S + 152) 8 a1 /\ MemRel.cell Segs6a.s6a_segs m (S + 160) 4 a2
  /\ MemRel.cell Segs6a.s6a_segs m (S + 164) 4 a3 /\ MemRel.cell Segs6a.s6a_segs m (S + 168) 4 a4
  /\ MemRel.cell Segs6a.s6a_segs m (S + 172) 4 a5 /\ MemRel.cell Segs6a.s6a_segs m (S + 176) 4 a6
  /\ MemRel.cell Segs6a.s6a_segs m (S + 180) 4 a7 /\ MemRel.cell Segs6a.s6a_segs m (S + 184) 4 a8
  /\ MemRel.cell Segs6a.s6a_segs m (S + 188) 4 a9 /\ MemRel.cell Segs6a.s6a_segs m (S + 192) 4 a10
  /\ MemRel.cell Segs6a.s6a_segs m (S + 196) 4 a11 /\ MemRel.cell Segs6a.s6a_segs m (S + 200) 4 a12
  /\ MemRel.cell Segs6a.s6a_segs m (S + 204) 4 a13 /\ MemRel.cell Segs6a.s6a_segs m (S + 208) 4 a14.
Proof.
  intros m S a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 H. unfold drA_ms in H.
  apply A_ckitF.rw_split1 in H as [H1 H]. cbn [csize] in H.
  apply A_ckitF.rw_split1 in H as [H2 H]. cbn [csize] in H.
  apply A_ckitF.rw_split1 in H as [H3 H]. cbn [csize] in H.
  apply A_ckitF.rw_split1 in H as [H4 H]. cbn [csize] in H.
  apply A_ckitF.rw_split1 in H as [H5 H]. cbn [csize] in H.
  apply A_ckitF.rw_split1 in H as [H6 H]. cbn [csize] in H.
  apply A_ckitF.rw_split1 in H as [H7 H]. cbn [csize] in H.
  apply A_ckitF.rw_split1 in H as [H8 H]. cbn [csize] in H.
  apply A_ckitF.rw_split1 in H as [H9 H]. cbn [csize] in H.
  apply A_ckitF.rw_split1 in H as [H10 H]. cbn [csize] in H.
  apply A_ckitF.rw_split1 in H as [H11 H]. cbn [csize] in H.
  apply A_ckitF.rw_split1 in H as [H12 H]. cbn [csize] in H.
  apply A_ckitF.rw_split1 in H as [H13 H14]. cbn [csize] in H14.
  split; [exact (ZdDeflRepA.rw8_cellA m _ _ H1)|].
  split; [e4A H2|]. split; [e4A H3|]. split; [e4A H4|]. split; [e4A H5|]. split; [e4A H6|]. split; [e4A H7|].
  split; [e4A H8|]. split; [e4A H9|]. split; [e4A H10|]. split; [e4A H11|]. split; [e4A H12|]. split; [e4A H13|].
  e4A H14.
Qed.

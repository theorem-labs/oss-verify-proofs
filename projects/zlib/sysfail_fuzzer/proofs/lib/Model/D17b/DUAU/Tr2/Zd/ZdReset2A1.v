(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateLz Trees
  TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require A_ckitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require Import A_drStmt.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require HuffGen2.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).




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

 
Lemma disj_appA : forall W1 W2 a n, disjoint_from W1 a n -> disjoint_from W2 a n -> disjoint_from (W1 ++ W2) a n.
Proof.
  intros W1 W2 a n. induction W1 as [|[x y] W1 IH]; cbn [app disjoint_from]; [tauto|].
  intros [H1 H2] H3. split; [exact H1 | exact (IH H2 H3)].
Qed.




 
Lemma rw_C4_of_bytesA : forall (m : mem) (a : Z) (b0 b1 b2 b3 : byte),
  0 <= a -> a + 4 <= 2^64 ->
  mrd psegs m (Mem.wa a) = Some b0 -> mrd psegs m (Mem.wa (a + 1)) = Some b1 ->
  mrd psegs m (Mem.wa (a + 2)) = Some b2 -> mrd psegs m (Mem.wa (a + 3)) = Some b3 ->
  wr_at psegs m a 4 ->
  rw_cells psegs m a [C4 (le_bytes_to_word [b0; b1; b2; b3])].
Proof.
  intros m a b0 b1 b2 b3 A0 A4 R0 R1 R2 R3 W. split; [| exact W].
  split; [cbn; tauto|]. cbn [cells_bytes cbytes]. rewrite app_nil_r.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.le4_of_bytes by reflexivity.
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
  

  split; [repeat split; first [ assumption
                              | (clear - R1 R2 R3 R4 R5 R6 R7 R8 WP; lia)
                              | (clear - R1 R2 R3 R4 R5 R6 R7 R8 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 Z14 WP; lia)
                              | lia ]|].
  split; [repeat split; first [ assumption
                              | (clear - R1 R2 R3 R4 R5 R6 R7 R8 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 Z14 WP; lia)
                              | lia ]|].
  split; [exact DB|].
  

  repeat split.
  27-39: first [ assumption
               | (clear - R1 R2 R3 R4 R5 R6 R7 R8 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 Z14 WP; lia)
               | (clear - R1 R2 R3 R4 R5 R6 R7 R8 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 Z14 I1 I2 I3 I4 I5 I6 I7 I8 I9 I10
                    I11 I12 I13 I14 I15 I16 I17 I18 I19 I20 I21 I22 I23 I24 I25 I26 I27 I28 I29 I30 I31 I32 I33 WP; lia)
               | lia ].
  14-26: first [ assumption
               | (clear - R1 R2 R3 R4 R5 R6 R7 R8 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 Z14 WP; lia)
               | (clear - R1 R2 R3 R4 R5 R6 R7 R8 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 Z14 I1 I2 I3 I4 I5 I6 I7 I8 I9 I10
                    I11 I12 I13 I14 I15 I16 I17 I18 I19 I20 I21 I22 I23 I24 I25 I26 I27 I28 I29 I30 I31 I32 I33 WP; lia)
               | lia ].
  1-13: first [ assumption
              | (clear - R1 R2 R3 R4 R5 R6 R7 R8 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 Z14 WP; lia)
              | (clear - R1 R2 R3 R4 R5 R6 R7 R8 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 Z14 I1 I2 I3 I4 I5 I6 I7 I8 I9 I10
                   I11 I12 I13 I14 I15 I16 I17 I18 I19 I20 I21 I22 I23 I24 I25 I26 I27 I28 I29 I30 I31 I32 I33 WP; lia)
              | lia ].
Qed.



Module RelroR15.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.
  Local Open Scope Z_scope.    

   
  Lemma bytes_at_pristineA : forall (M : word -> option byte) a n bs,
    (forall x : word, a <= bv_unsigned x < a + Z.of_nat n -> M x = None) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Image.image_bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs a n = Some bs -> 0 <= a -> a + Z.of_nat n <= 2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs M a bs.
  Proof.
    intros M a n. revert a. induction n as [|n IH]; intros a bs HP HI Ha Hn; cbn [image_bytes] in HI.
    - injection HI as <-. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
    - destruct (seg_rom psegs (wa a)) as [b|] eqn:E; [|discriminate].
      destruct (image_bytes psegs (a + 1) n) as [r|] eqn:E2; [|discriminate]. injection HI as <-.
      pose proof (IH (a + 1) r ltac:(intros x Hx; apply HP; lia) E2 ltac:(lia) ltac:(lia)) as (_ & L & B).
      split; [lia|]. split; [cbn [length]; lia|].
      intros [|i] Hi; cbn [nth_error].
      + rewrite Z.add_0_r. unfold mrd. rewrite (HP (wa a)) by (rewrite wa_unsigned by lia; lia). exact E.
      + replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. apply B. cbn in Hi. lia.
  Qed.

   
  Lemma ro_CB_relroA : forall (M : word -> option byte) a n bs,
    (forall i, ABase.ARELRO_LO <= i < ABase.ARELRO_HI -> M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa i) = None) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Image.image_bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs a n = Some bs ->
    ABase.ARELRO_LO <= a -> a + Z.of_nat n <= ABase.ARELRO_HI -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs M a [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB n bs].
  Proof.
    intros M a n bs HP HI Hlo Hhi.
    unfold ABase.ARELRO_LO, ABase.ARELRO_HI in *.
    pose proof (image_bytes_length psegs n a bs HI) as L.
    split; [cbn; split; [exact L| exact I]|]. cbn [cells_bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cbytes]. rewrite app_nil_r.
    apply (bytes_at_pristineA M a n bs); [| exact HI| lia| lia].
    intros x Hx. rewrite <- (bv_of_unsigned x) || idtac.
    pose proof (HP (bv_unsigned x) ltac:(lia)) as E. unfold wa in E.
    rewrite Z_to_bv_bv_unsigned in E || rewrite bv_of_unsigned in E || idtac. exact E.
  Qed.
End RelroR15.

 



Definition cfg_tab_bytesAU : list byte :=
  [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 40; Z_to_bv 8 145; Z_to_bv 8 9; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 4; Z_to_bv 8 0; Z_to_bv 8 4; Z_to_bv 8 0; Z_to_bv 8 8; Z_to_bv 8 0; Z_to_bv 8 4; Z_to_bv 8 0;
   Z_to_bv 8 188; Z_to_bv 8 203; Z_to_bv 8 9; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 4; Z_to_bv 8 0; Z_to_bv 8 5; Z_to_bv 8 0; Z_to_bv 8 16; Z_to_bv 8 0; Z_to_bv 8 8; Z_to_bv 8 0;
   Z_to_bv 8 188; Z_to_bv 8 203; Z_to_bv 8 9; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 4; Z_to_bv 8 0; Z_to_bv 8 6; Z_to_bv 8 0; Z_to_bv 8 32; Z_to_bv 8 0; Z_to_bv 8 32; Z_to_bv 8 0;
   Z_to_bv 8 188; Z_to_bv 8 203; Z_to_bv 8 9; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 4; Z_to_bv 8 0; Z_to_bv 8 4; Z_to_bv 8 0; Z_to_bv 8 16; Z_to_bv 8 0; Z_to_bv 8 16; Z_to_bv 8 0;
   Z_to_bv 8 64; Z_to_bv 8 227; Z_to_bv 8 9; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 8; Z_to_bv 8 0; Z_to_bv 8 16; Z_to_bv 8 0; Z_to_bv 8 32; Z_to_bv 8 0; Z_to_bv 8 32; Z_to_bv 8 0;
   Z_to_bv 8 64; Z_to_bv 8 227; Z_to_bv 8 9; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 8; Z_to_bv 8 0; Z_to_bv 8 16; Z_to_bv 8 0; Z_to_bv 8 128; Z_to_bv 8 0; Z_to_bv 8 128; Z_to_bv 8 0;
   Z_to_bv 8 64; Z_to_bv 8 227; Z_to_bv 8 9; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 8; Z_to_bv 8 0; Z_to_bv 8 32; Z_to_bv 8 0; Z_to_bv 8 128; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 1;
   Z_to_bv 8 64; Z_to_bv 8 227; Z_to_bv 8 9; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 32; Z_to_bv 8 0; Z_to_bv 8 128; Z_to_bv 8 0; Z_to_bv 8 2; Z_to_bv 8 1; Z_to_bv 8 0; Z_to_bv 8 4;
   Z_to_bv 8 64; Z_to_bv 8 227; Z_to_bv 8 9; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 32; Z_to_bv 8 0; Z_to_bv 8 2; Z_to_bv 8 1; Z_to_bv 8 2; Z_to_bv 8 1; Z_to_bv 8 0; Z_to_bv 8 16;
   Z_to_bv 8 64; Z_to_bv 8 227; Z_to_bv 8 9; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0].

Lemma cfg_rowA : forall (m : mem) lv, DeflPremA.relro_noneA m -> 0 <= lv <= 9 ->
  ro_cells psegs m (AddrAU.d_configuration_table + 16 * lv) (cfgA_row lv).
Proof.
  intros m lv HR Hl.
  assert (RT : ro_cells psegs m AddrAU.d_configuration_table [CB 160 cfg_tab_bytesAU]).
  { apply (RelroR15.ro_CB_relroA m); [| vm_compute; reflexivity | unfold ABase.ARELRO_LO; lia | unfold ABase.ARELRO_HI; lia].
    intros i Hi. apply HR. unfold ABase.ARELRO_LO, ABase.ARELRO_HI in *. lia. }
  destruct RT as (_ & B). cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  assert (SPL : cfg_tab_bytesAU = firstn (Z.to_nat (16 * lv)) cfg_tab_bytesAU ++ cells_bytes (cfgA_row lv)
                                 ++ skipn (Z.to_nat (16 * lv) + 8) cfg_tab_bytesAU).
  { assert (HIN : lv = 0 \/ lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8 \/ lv = 9)
      by lia.
     
     
    destruct HIN as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]].
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]).
    1: (vm_compute; repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]). }
  rewrite SPL in B. apply Mem.bytes_at_app in B as [_ B]. apply Mem.bytes_at_app in B as [B _].
  rewrite firstn_length_le in B by (unfold cfg_tab_bytesAU; cbn [length]; lia).
  rewrite Z2Nat.id in B by lia.
  split; [cbn; tauto | exact B].
Qed.

 

Lemma strm_apart_disjA : forall L pv ds lo hi a n,
  Forall (fun iv => fst iv >= hi \/ snd iv <= lo) (ZdStmtA.strm_ivlsA L pv ds) ->
  lo <= a -> a + n <= hi -> disjoint_from (ZdStmtA.strm_ivlsA L pv ds) a n.
Proof.
  intros L pv ds lo hi a n SA H1 H2.
  induction SA as [|[x y] W Hxy _ IH]; cbn [disjoint_from]; [exact I|]. cbn [fst snd] in Hxy. split; [lia | exact IH].
Qed.

 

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

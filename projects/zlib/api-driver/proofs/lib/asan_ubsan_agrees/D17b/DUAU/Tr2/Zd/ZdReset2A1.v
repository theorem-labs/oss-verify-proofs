(*                      (                  helper line;                          ):                              , the AU port by the 11-15 Both route: the Both text                               (             , unreplayed, five-pattern guard   ) by the shared bundle                                       +                , then                +                 (byte-identical, 0 REVIEW),            read by hand; built over                     Names and statements kept. Hand changes:     (                            ):            has no AU home, so its two lemmas used here are restated in a local Module RelroR15: bytes_at_pristineA (the 11-15 statement word for word, psegs := DAUImg.psegs) and ro_CB_relroA with the 11-15 RELRO page literals <11-15 addr> / <11-15 addr> -> the AU names ABase.ARELRO_LO / ARELRO_HI (= AddrAU.seg2_lo / seg2_hi; the ASan r2 ro_CB_relro_namedA form); the one call (cfg_rowA) uses RelroR15.ro_CB_relroA; and cfg_rowA's proof reads the table against a NEW local cfg_tab_bytesAU (the AU image's 160 bytes: the placed A_drStmt.cfg_tab_bytesA's value rows with the AU compress_func pointers AddrAU.f_deflate_stored / fast / slow), because the placed definition holds the 17b pointers; cfg_rowA's statement is unchanged. Speed edits (proof only): cfg_rowA's ten levels one sentence each and clear-first range lias in three goal ranges; each marked inline by a `               ` comment. *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zd/ZdReset2A1.v (b5 (                ), seat of             ,           ), handed in in
                          NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateLz Trees
  TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_ckitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drStmt.
(*         this text's cut imports (U's ZdDeqResetU / ZdReset2U) loaded spec/zmodel/HuffGen2, whose
   `Zify.zify_post_hook ::= Z.div_mod_to_equations` the texts that load this one were written under *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require HuffGen2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdReset2A1 () := KReplay.lz_vm "##XoI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00C<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr23D6A9DeflPremA;relro_noneA!to25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!v^>Z01!sD@!vWH1C=!uoh2Zd:ZdReset2A18RelroR15<ro_CB_!u~$AK!wj;3nat!t}/!sE71!whj!tw1?cfg_tab_bytesAU!t3j5AsanW5ABase9ARELRO_LO!xV>t!tG~HI!vx<4list01I4!tg&9micromega:ZM!s1';!t|%!tc$!|U/!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!}F=!v>%!t8J5K!#7@B2!wn<8B!up&C!z_@CZ!sT$Checker_soundK!#6m62eq01!xe=bool!#:P-!sF81I!t$;0!ttA=!tt0C!{o<4fi!u54!vS51!~2B2K!#=2C1C!sI@DZ_to_bv_obligation_1C9!#4UY3Lib5Image;image!#6o$C:!#5Lc6DAUImg5psegs!#4'?!|LF3!#7I;3add!sC<6of_nat!v;`4Step8ro_cellsI!w-`Cells4cell00K!spk5C!spe8!uS$_wf!sr`3Mem8!yV$_!w;b!td%;!td%!zP%!xo<mul!#?il8A_drStmt8cfgA_rowC!#3]66eq_indC!#AP;app!#3P'5Lists4List9app_nil_r!#9wE6!#7oH!#5O9or00!tn,!tR%7ListDef6firstn!|F=to!|F$!se:5skipn!us23Nat!}C$!t\78!vN%_rC3!#51$7tactics<f_equal_help!#J$=N00!#5l@;bv_unsigned!sPA5bv_eqI4ELinuxProcessSemantics?!s<2<MemImageType7Segment!vx/!#8V2length!|Vd<!|V'_app!#;a;3nat!#:~,!z$-@!xQ%_!t]%_le!#:w5;ZifyClasses;rew_iff_rev!yg3Peano2le!#M$=3max!t0B5mkrel!sh34Znat5Nat2Z6inj!twE5mk!|k/!sK,8ZifyInst@!#8D$_!{'%_eq!u+<8max_specK!#>`?!#H7/3!}LD5Psatz!}uF!sO&2!tLN!sRO1!#<d?3!#40E!#EdE5!|{A7!#@;%!xe9Z2Nat2i!#DC83and01!#3U77and_!#JH4!sC%4True!#D]3!sB/1".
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
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.F_fmt_fp_lib.le4_of_bytes by reflexivity.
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
  (*                (proof only): each range goal first by assumption, then over the destructed range / size facts only
     (clear -), the 11-15 whole-context lia as the fallback (3.5 / 2.1 s user over the whole context) *)
  split; [repeat split; first [ assumption
                              | (clear - R1 R2 R3 R4 R5 R6 R7 R8 WP; lia)
                              | (clear - R1 R2 R3 R4 R5 R6 R7 R8 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 Z14 WP; lia)
                              | lia ]|].
  split; [repeat split; first [ assumption
                              | (clear - R1 R2 R3 R4 R5 R6 R7 R8 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 Z14 WP; lia)
                              | lia ]|].
  split; [exact DB|].
  (*                (      PrbR2A1c: 39 goals: 24 by assumption, the rest by lia over the R / Z (/ I) facts, 0.15 - 0.35 s
     each): the goals in three range sentences, the whole-context lia as the last fallback *)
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

(**               (            via                ; to                 before publish):            has no AU twin
    (            drops it), so its two lemmas this text uses are restated here, the 11-15 Both A_tr_IA's statements
    word for word at AU names: bytes_at_pristineA as is (psegs := DAUImg.psegs); ro_CB_relroA with the RELRO page by
    the AU image's own names ABase.ARELRO_LO / ARELRO_HI (= AddrAU.seg2_lo / seg2_hi) where the 11-15 text has that
    image's two literals (the ASan r2 A_tr_IA's ro_CB_relro_namedA form). Proofs: the 11-15 ones, plus one unfold. *)
Module RelroR15.
  Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.
  Local Open Scope Z_scope.   (* the Import re-opens Mem's scopes; the 11-15 proofs read + / <= in Z *)

  (** an image range with no overlay reads as the image (U_zmisc's bytes_at_pristine) *)
  Lemma bytes_at_pristineA : forall (M : word -> option byte) a n bs,
    (forall x : word, a <= bv_unsigned x < a + Z.of_nat n -> M x = None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Image.image_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs a n = Some bs -> 0 <= a -> a + Z.of_nat n <= 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M a bs.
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

  (** the RELRO page unwritten (relro_noneA's form): its bytes as one readable cell run *)
  Lemma ro_CB_relroA : forall (M : word -> option byte) a n bs,
    (forall i, ABase.ARELRO_LO <= i < ABase.ARELRO_HI -> M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa i) = None) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Image.image_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs a n = Some bs ->
    ABase.ARELRO_LO <= a -> a + Z.of_nat n <= ABase.ARELRO_HI -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.ro_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M a [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB n bs].
  Proof.
    intros M a n bs HP HI Hlo Hhi.
    unfold ABase.ARELRO_LO, ABase.ARELRO_HI in *.
    pose proof (image_bytes_length psegs n a bs HI) as L.
    split; [cbn; split; [exact L| exact I]|]. cbn [cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes]. rewrite app_nil_r.
    apply (bytes_at_pristineA M a n bs); [| exact HI| lia| lia].
    intros x Hx. rewrite <- (bv_of_unsigned x) || idtac.
    pose proof (HP (bv_unsigned x) ltac:(lia)) as E. unfold wa in E.
    rewrite Z_to_bv_bv_unsigned in E || rewrite bv_of_unsigned in E || idtac. exact E.
  Qed.
End RelroR15.

(** ** one level's row of configuration_table, through the unwritten RELRO page *)

(**           (proof only): configuration_table's 160 bytes as the AU r2 image holds them. The placed statement text's
    A_drStmt.cfg_tab_bytesA has the 17b image's ten compress_func pointers (no statement uses that definition; only this
    proof read it); the ten value rows are its own, the pointers the AU image's AddrAU.f_deflate_stored (row 0),
    f_deflate_fast (rows 1-3), f_deflate_slow (rows 4-9) as u64 LE (              , checked against the image read the
    rst2 build printed). cfg_rowA's statement is unchanged. *)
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
  ltac2:(KReplay.run1z (kr_t_ZdReset2A1 ()) [] "#'Qap%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1O1g002;S19Q10Q11Q!sJ%:O1S1;O1pB1!t:$<g002]S1=g003;f!s]%4\S1>g0057S1?g005SS1@f1O2Q1?f1g0061S1Ag006OS1BQ!tQ%CO1S1DO2O2g0074f3Q1AQ!u24!s%$B!s%$!s/+!s%/!sG+!uT&E!s,%FO1!s/%G!s/%!s$7S1Hg008_S1IQ!s%~!s%~!s%~!s%~!s%~!s%8g009>S1J!xb%K!xq1LO1!s$~!s$~!s$~!s$@S1Mg009]S1NQ1=Q1>Q!~Q$;BS1Of0!~'$<_S1Pf0g00=;S1QO2O2f3f1Q1=g00>XS1Rg00?8S1SO1g00?dS1TQ!s3&@DS1UQ1=f1O2S1Vg00@bS1WQ1=!sE$A@S1Xg00AdS1Y!s;'BOS1Zg00BnS1[Q1[g00CNS1\g00CnS1]Q!sQ&Q1ZQ!sG$Q!sB$DRS1^!sB:E6S1_!u#%EaS1`!ua$!#4M:!s%2!#3y?aO2S1bg00FDS1cg00FkS1d!t,$3O2S1eO4g00GNS1fO7Q!tn9Q!ti$Q1eg00GnQ!tlQB!s21E!t{=!s$,S1gO2S1hO4Q1fO7O7S1ig00HUS1jQ1[O1Q1iO8g00I7!t~,\O2S1kg00IYf0f2g00JKS1lg00JeS1mg00KES1n!yH$KeS1oQ!s;$L?f0f2O2Q1nO3dg00Lk!uU$@f1O3O4S1pi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123!zr+Q1af0O2Q1Pf0Q1gO!tA$!s?'1!s?%1!s?&!#;C$pB1123f0f2f1O2i247__arith!t6$4!sd'O!sd-!{b$eO2i252Hi!tP$5i261!s1%6Q1lQ19Q1TQ1;O1S1qO1S1rg00MJS1sQ1qg00MlS1tQ1;g00NLS1uQ1:Q1@g00NoS1v!s4%O2O3S1wQ!sO$Q!s/c!t1%A!yJ4!#<P%x!y&'yO1S1zQ!tS&z!tS%{!sl4!z//C!yj/|!sa'|!sa%}!sa1D!sE'D!sE%~!uCa4O1S20!sz&20!sz$21!sV3!s85!sh,5O1S22!sh'2!sh%3!shO!vl+!s%%x!|r024!t%'4!t%%5!vi7!vl%F!s\,6!s\'6!s\%7!s\'!vNX!u4?xO1S28!t='8!t=%9!sV=6O1S2:!sV':!sV%;!t@4!v`5!uo'!uB~EO1S2<!tj'<!tj%=!sV=7O1S2>!sV'>!sV%?!t@4?!uB~!uB2!s86;!s8E!uH,8O1S2@!uH'!#3I$2A!sM4B!#9$3!#H:'2B!z~1C!ss'C!ss%D!uha3!uVF!wHG!uJ'!t^~!t^'!~H0!w#$!y~$F!v7'F!v7%G!sp4G!u+~!u+3?!tLE!uG63O1!#76&!s4%!uA%H!t~s!tlG!w+/!zI&I!w%'I!tf%J!sd'H!sv41!u%~!u%&!tL4!t^?;!t^mR!#?-$2KO3!s$3S2LO3S2MO3S2NO3S2OO3S2PO3S2QO3S2RO3S2SO3S2TO3S2UO3S2VO3S2WO3S2XO3S2YO3S2ZO3S2[O3S2\O3S2]O3S2^O3S2_O3S2`O3S2aO3S2bO3S2cO3S2dO3S2eO3S2fO3S2gO3S2hO3S2iO3S2jO3S2kO3S2lO3S2mO3S2nO3S2oO3S2pO3S2qO3S2rO3S2sO3S2tO3S2uO3S2vO3S2wO3S2xO3S2yO3S2zO3S2{O3S2|O3S2}O3S2~O3S30O3S31O3S32O3S33O3S34O3S35O3S36O3S37O3S38O3S39O3S3:O3S3;O3S3<O3S3=O3S3>O3S3?O3S3@O3S3AO3S3BO3S3CO3S3DO3S3EO3S3FO3S3GO3S3HO3S3IO3S3JO3S3KO3S3LO3S3MO3S3NO3S3OO3S3PO3S3QO3S3RO3S3SO3S3TO3S3UO3S3VO3S3WO3S3XO3S3YO3S3ZO3S3[O3S3\O3S3]O3S3^O3S3_O3S3`O3S3aO3S3bO3S3cO3S3dO3S3eO3S3fO3S3gO3S3hO3S3iO3S3jO3S3kO3S3lO3S3mO3S3nO3S3oO3S3pO3S3qO3S3rO3S3sO3S3tO3S3uO3S3vO3S3wO3S3xO3S3yO3S3zO3S3{O3S3|O3S3}O3S3~O3S40O3S41O3S42O3S43O3S44O3S45O3S46O3S47O3S48O3S49O3S4:O3S4;O3S4<O3S4=O3S4>O3S4?O3S4@O3S4AO3S4BO3S4CO3S4DO3S4E!#IL$oQ1rg00Obg00Q1S4FQ1HQ1MO3Q1sQ1qQ1NO2O3d!|N$SO1Q!#QD+RAS4G!#L>%!#Q:$!#NQAbQ1c!#NO&HO2S4H!#MJ%Q1kQ1!#Kg$0!#Km$!#Kd$!#K7$!sS$f0!#Jg&?Q1O!s9$e!tb3Q!t]Og00R!te$4H!#P33y!#=L%4IO2S4JO3!u/$h!t|Eg00SBS4KQ1HQ4IO2Q1g!u11!sA$g00S_S4LQ1MO1O2Q1QO2eO8g00T?S4MQ4Ff3!wL$tg00UJS4Ng00VTQ1M!wT$Q1RQ4NO!y:$OO4Q1>g00W^S4PQ4OO1S4Qg00XjS4RQ4Ff4!t?%Z4S4S!sF&TO4Q!t5%5!t_+[CS4UQ2:f4!#bS%[`S4Vf4O1O4f0Q4QQ!su%7!uQ$TO4g00]<S4W!#NG$]XS4XQ1;Q1NQ2KO3Q1q!sW&9Q1Hf0O4i271lpB0127f0Q1Ng00^5!sX%O2O6!sT&8!un$NO4!wW$!xM21V!xH,X!xH9!#Wu7!zUB!xk%@O2S4Y!xW$e!xW&S4Z!#VcB!{8-DO2S4[!#U\'Q!#UT%g00^SS4\!tgVeg00_7S4]Q4Y!ta+^Q!srYQ4]!{N-!#@2$!{6&!swc2I!srm!#G}%!#@H$4_!tsn0!srn8!srn<!v[p2BO1S4`!tnn2!sr,!s[F!{h-!s$48!#68:!#\l3@f0O2S4aQ1?f0!#X3$2S4bg00_^S4cQ1oQ1=f1Q1@O3Q!s6/!{A&!s;02I!s614_!sF20!s628!s62<!sf2`!sF22O3!tP,DO3O2!s$3!#^b19f7O2!#8c%!so+8!uD28!uD78!uD28!uD28!uD28!uD28!uD28!uD28!uD/8!uD:!sU,9!u&29!u&79!u&29!u&29!u&29!u&29!u&29!u&29!u&/9!u&8!sC$qQ1NQ4X!#ae$`8S4d!s1&WS4eQ!#;D$:O2O1S4fQ1NO3!sS%Q4SQ4Vf:O!#wu$a7S4g!s_%aUS4hQ4fQ1LO2!sX$!s$%f0!t[&:!v=$g00alS4i!{F$@Q1=Q4b!t_2Q!tZ$Q!tU+1O2S4jO1S4k!tX51O1O1Q!tS$Q4hQ4k!tN3i282Hl!z+$8i292lv!|o$9S4l!|o+Q1@O2!s1'DO2S4mO2Q1lQ1qQ4EO2S4n!trA!#e0$1S4o!tp4Q1@!tq2o!tq3d!t`$8f;f0f9O7i2:1H!s9$:f0O1!xJ,:!yg7:!yg2:!yg2:!yg2:!yg2:!yg2:!yg2:!yg/:!yg9!sS+;!tp7;!tp2;!tp2;!tp2;!tp2;!tp2;!tp2;!tp/;!tp6!sA$!yv=<!x%%p!wX$S4q!yv0<!x'2p!x'/S4r!{I0<!uu/iQ!#?E+Q!z'0!#?Y&!s6$!#Y$&D!vh%!z#D!#@>'1S4s!z+6!sF&!u+1s!z1;=f0f;O7!z+7<!w}2<!w}2<!w}2<!w}2<!w}2<!w}2<!w}/<!w}7!sQ+=!tY2=!tY2=!tY2=!tY2=!tY2=!tY2=!tY/=!tY4!s?$!yV=>!wS%t!yV&u!yV0>!wP2t!#5v;>!u[&!yN$2I!yI02I!yD%2I!y?L2I!te%v!y:52I!tc2v!y5;?f0f=!y59>!wJ2>!wJ2>!wJ2>!wJ2>!wJ2>!wJ/>!wJ5!sO+?!tG2?!tG2?!tG2?!tG2?!tG2?!tG/?!tG2!w'Af!#8D%w!#:64!#8C2w!xf<@!uF&!xf$4_!xf04_!xf%4_!xfL4_!tb%x!xf54_!tc2x!xf;Af0f?!xf9@!w52@!w52@!w52@!w52@!w5/@!w53!sM+A!t52A!t52A!t52A!t52A!t5/A!t50!xBBB!v^%y!~,&z!xE0B!#NI${!vc-y!vc,S4|!xK2B!u=&!~3%0!~310!~3&0!~3M0!tk%}!~360!xK2}!xK;Cf0fA!xK9B!w+2B!w+2B!w+2B!w+/B!w+1!sK+C!s{2C!s{2C!s{2C!s{/C!s{-!x#BD!v:%~!wQ%50!x#0D!x#$5!v?/~!}I<D!u$&!w|%8!w|18!w|&8!w|M8!th$52!w|68!w|152!w|;Ef0fC!w|9D!vo2D!vo2D!vo/D!vo/!sI+E!si2E!si2E!si/E!si+!wXBFO2S53O1S54!w[&5!w[0F!w[%6!uv-4!w[<F!tq&!w[%<!w[1<!w[&<!w[M!#C}$57!w[6!#C{157!w[;Gf0fE!w[9F!v`2F!v`/F!v`,!sG+G!sW2G!sW/G!sW&!w7BHO2S58O1S59!#:14H!w4%:!uO-9!w4<H!t\&!#:4$`!#:40`!#:4%`Q!$G}'bJS5;!ti$q!#sm'O2S5<Q5<Q4D!#tMQ!s/;!$2R'}!#uOZ!s/$!$%ZG!$0~E!$':}!$/T3!$/6~!$/6D!$-p4!$-R~!$-Rz!$'h~!$'h2!$,H~!$,HV!$+z~!$+zi!$'4$@!$+l,2Q2EO1S5=!$+t%5>Q2lO3S5?O3S5@O3S5AO3S5BO3S5CO3S5DO3S5EO3S5FO3S5GO3S5HO3S5IO3S5JO3S5KO3S5LO3S5MO3S5NO3S5OO3S5PO3S5QO3S5RO3S5SO3S5TO3S5UO3S5VO3S5WO3S5XO3S5YO3S5ZO3S5[O3S5\O3S5]O3S5^O3S5_O3S5`O3S5aO3S5bO3S5cO3S5dO3S5eO3S5fO3S5gO3S5hO3S5iO3S5jO3S5kO3S5!u\$mO3S5nO3S5oO3S5pO3S5qO3S5rO3S5sO3S5tO3S5uO3S5vO3S5wO3S5xO3S5yO3S5zO3S5{O3S5|O3S5}O3S5~O3S60O3S61O3S62O3S63O3S64O3S65O3S66O3S67O3S68O3S69O3S6:O3S6;O3S6<O3S6=O3S6>O3S6?O3S6@O3S6AO3S6BO3S6CO3S6DO3S6EO3S6FO3S6GO3S6HO3S6IO3S6JO3S6KO3S6LO3S6MO3S6NO3S6OO3S6PO3S6QO3S6RO3S6SO3S6TO3S6UO3S6VO3S6WO3S6XO3S6YO3S6ZO3S6[O3S6\O3S6]O3S6^O3S6_O3S6`O3S6aO3S6bO3S6cO3S6dO3!#`r%1q!$\c%6eQ5<O2S6fQ!#:l'!#:a%CQ6dQ!s>6BQ6c!s>7AQ6b!s>7@Q6a!s>7?Q6`!s>7>Q6_!s>7=Q6^!s>0!|S&{O2S6gQ6gQ4<Q6]Q1lQ6eQ6gO2S6h!sT4}O2S6iQ6iQ4;Q6\!sT'iO2S6j!sT4~O2S6kQ6kQ4:Q6[!sT'kO2S6l!tp49Q6Z!u078Q6Y!s>77Q6X!s>76Q6W!s>75Q6V!ux621O2S6mQ6mQ44Q6U!tt'mO2S6n!sl43Q6T!sl0!sa&2Q6SQ!sV61Q6R!tD73O2S6oQ6oQ40Q6Q!tD'oO2S6p!sl33~Q6P!tD63}Q6O!tD63|Q6N!tD75O2S6qQ6qQ3{Q6M!tD'qO2S6r!sT47O2S6sQ6sQ3zQ6L!sT'sO2S6t!tZ-!xQ$3yQ6KQ!xF53xQ6J!wV63wQ6I!s>7vQ6H!s>7uQ6G!s>7tQ6F!v:7sQ6E!v:7rQ6D!v:79O2S6uQ6uQ3qQ6C!ud'uO2S6v!sl4pQ6B!sl7;O2S6wQ6wQ3oQ6A!sl'wO2S6x!sl4nQ6@!u21!y%$3mQ6?Q!xv6lQ6>!sV1!x;%kQ6=Q!x0/!w}&jQ6<Q!wr6iQ6;!wr7hQ6:!w&7gQ69!s>7fQ68!s>7eQ67!s>7dQ66!wr7cQ65!wr7bQ64!w+7=O2S6yQ6yQ3aQ63!w+'yO2S6z!sl4`Q62!sl7?O2S6{Q6{Q3_Q61!sl'{O2S6|!sl4^Q60!u21!sa%]Q5~Q!sV6\Q5}!wr7[Q5|!wr7ZQ5{!wr7YQ5z!wr7XQ5y!w&7WQ5x!s>7VQ5w!s>7UQ5v!s>7TQ5u!wr7SQ5t!wr7RQ5s!sV7QQ5r!sV7PQ5q!sV1!|E%OQ5pQ!|:6NQ5o!sV7MQ5n!sV7LQ5m!xd7AO2S6}Q6}Q3KQ5l!xd'}O2S6~!sT4DO2S70Q70Q3JQ5k!sT&70O2S71!wr4IQ5j!wr7HQ5i!w&7GQ5h!s>7FQ5g!s>7EQ5f!s>7DQ5e!v:1!#3N$CQ5d!#3N6BQ5c!vj7AQ5b!vj7@Q5!#?l0!{b&?Q5`!{b7>Q5_!sV7=Q5^!sV7<Q5]!sV1!wg%;Q5\Q!w\/!wQ&:Q5[Q!wF69Q5Z!wF78Q5!#?&637Q5!#?&636Q5!#?&635Q5V!s>74Q5U!wF73Q5T!wF72Q5S!wF71Q5R!wF70Q5Q!{27GO2S72Q72Q2~Q5P!z\'2O2S73!sl32}Q5O!sl0!sa&|Q5NQ!sV6{Q5M!w\62zQ5L!w\62yQ5K!w\62xQ5J!w\62wQ5!#>@62vQ5!#>@62uQ5!#>@62tQ5F!s>7sQ5E!w\62rQ5D!w\62qQ5C!zt62pQ5B!zt62oQ5A!vn7nQ5@!vn7mQ5?!tv3!x7%5>O2Q2lQ2!vC%;Q6e!s@%O1S74Q74Q1wQ5>Q1l!sC%!#KF$Q74O2S75g00bgS76Q10f0O1Q10f1O1Q1>Q1oQ10f2O1f1f0!#aT&g00cES77f3f2O2Q!s/$!#S6$78!t#&!sN$Q77!$mh$!s/%0O!#b>&0f3O1!sA$3!#Lw%79Q78!sB&4O1!t$$!sB&g00cof2!tO%f0n20010!s#$12!s-%0i2;2b!$:#$;i2<2b!$oy$<i2=1n!s1$=S7:Q!uW479pB112;!s+$<!s+$=S7;f0Q1:!vO-!$E7%7<!uM+!sF%O2S7!s4'5>O2O3dO4pB212:O8!s`$qQ2lO2O8!s$~!s$~!s$Y!#i~A4`O2O1S7>!#x~5`!#i~07>!#i~:If0fG!#i~8H!#i=-H!#i=&!sE+I!sE/I!sE$!#iZAJ!t~%?!#iW4J!t}2?!#iT;J!tD%!#mb%2!#mb02!#mb%2!#mb&!~U2!#iD~!#iD~!#iD~!#iD~!#iD~!#iD~!#iD~!#iD~!#iD~!#iD~!#iD~!#iDU!sA+!$nx~!$nx@!$nk'!$_t%BQ!%Av$!#jl%7@!tq3!#kI712Q5=O1O1S7A!s`'BQ2\O3S7CO3S7DO3S7EO3S7FO3S7GO3S7HO3S7IO3S7JO3S7KO3S7LO3S7MO3S7NO3S7OO3S7PO3S7QO3S7RO3S7SO3S7TO3S7UO3S7VO3S7WO3S7XO3S7YO3S7ZO3S7[O3S7!tP$]O3S7^O3S7_O3S7`O3S7aO3S7bO3S7cO3S7dO3S7eO3S7fO3S7gO3S7hO3S7iO3S7jO3S7kO3S7lO3S7mO3S7nO3S7oO3S7pO3S7qO3S7rO3S7sO3S7tO3S7uO3S7vO3S7wO3S7xO3S7yO3S7zO3S7{O3S7|O3S7}O3S7~O3S80O3S81O3S82O3S83O3S84O3S85O3S86O3S87O3S88O3S89O3S8:O3S8;O3S8<O3S8=O3S8>O3S8?O3S8@O3S8AO3S8BO3S8CO3S8DO3S8EO3S8FO3S8GO3S8HO3S8IO3S8JO3S8KO3S8LO3S8MO3S8NO3S8OO3S8PO3S8QO3S8RO3S8SO3S8TO3S8UO3S8VO3S8WO3S8XO3S8YO3S8ZO3S8[O3S8\O3S8]O3S8^O3S8_O3S8`O3S8aO3S8bO3S8cO3S8dO3S8eO3S8fO3S8gO3S8hO3S8iO3S8jO3S8kO3S8lO3S8mO3S8nO3S8oO3S8pO3S8qO3S8rO3S8sO3S8tO3S8uO3S8vO3S8wO3S8xO3!#J[54CQ8!#Y=64BQ8!#Y=64AQ8!#Y=64@Q8u!s>7?Q8t!s>7>Q8s!s>7=Q8r!#Kc0!#k|&8qQ!#kq-!#kf'8pQ!#k[-!#kP'8oQ!#kE78n!tF78Q8m!s>77Q8l!s>76Q8k!s>75Q8j!u61!#k:&8i!#jW63Q8h!sV72Q8g!#k/88!#Xi0!#j|'8e!#T16~Q8d!t-63}Q8c!#jq88!#qW0!#jf'8a!#`]6zQ8`!#`]6yQ8_!#jE88^!vV63wQ8]!s>7vQ8\!s>7uQ8[!s>7tQ8Z!uf7sQ8Y!#jE88!#Xi0!#j:'8WQ!#j/78!#Xi0!#i|'8U!#Wy6nQ8T!wv63mQ8S!#iq88R!wF7kQ8Q!#iq88P!#iq88O!#iq88N!vV7gQ8M!s>7fQ8L!s>7eQ8K!s>7dQ8J!wF7cQ8I!#iq88!#XS0!#if'8GQ!#i[78!#om1!#iP&8E!#_Y6^Q8D!sV7]Q8C!#iE88B!wF7[Q8A!#iE88@!#iE88?!#iE88>!vV7WQ8=!s>7VQ8<!s>7UQ8;!s>7TQ8:!wF7SQ89!#iE888!sV7QQ87!#iE88!#oA1!#iE&85!#iE884!sV7MQ83!#iE88!#o'0!#i:'81!#dQ6JQ80!#dQ6IQ7~!#hq87}!vV7GQ7|!s>7FQ7{!s>7EQ7z!s>7DQ7!#nm0!#hq'7x!#hq87w!v>7AQ7v!#hq87!#nm1!#hq&7t!#hq87s!sV7=Q7r!#hq87q!wF7;Q7p!#hq87o!#hq87n!#hq87!#<V637Q7!#<V636Q7!#<V635Q7j!s>74Q7i!wF73Q7h!#hq87g!wF71Q7f!#hq87!#nA0!#hf'7d!#d;6}Q7c!sV7|Q7b!#h[87a!wF62zQ7`!#h[87_!#h[87^!#h[87!#<V62vQ7!#<V62uQ7!#<V62tQ7!$-E62sQ7Y!wF62rQ7X!#h[87W!z^62pQ7V!#h[87U!vn7nQ7T!#h[87S!tv7lQ7!$-/7HO2S8yQ8yQ2kQ7!$-/&8yO2S8z!w\4jQ7P!w\7iQ7O!w\7hQ7N!w\7gQ7!#<l62fQ7!#<l62eQ7!#<l62dQ7!$,[62cQ7I!w+7bQ7H!w+7aQ7G!w+7`Q7F!w+7_Q7E!vl7JO2S8!#`_&7@O2S8|Q2^Q7D!sQ$;Q6eQ!#lg$2JQ7@Q75Q7:Q!#iR&!s:%!#iR$!$f&$!#iO,2JO2!s1&7@!#iL1S8}!tY,!x<&]Q7CQ8!#?70!tf&BO2Q2\Q2\!tc31wQ7B!tc2!s:&!#k+'!t^'7B!#jy9\!#jy~!#jy~!#jyZ!s$C!#kAA22O2O1S8~!$VA52!#iB08~!#kA:Kf0fI!#kA/!#iY&1D!#iY'1D!#iY%4mQ1?Q1D!#iQ~!#iQ~!#iQ~!#iQ~!#iQ~!#iQ~!#iQ~!#iQ~!#iQ~!#iQ~!#iQ~!#iQ~!#iQ~!#iQ1!%Y$~!%Y$D!#jR4!#jdL7A!#kC,90Q2LO3S91O3S9!s8$3O3S94O3S95O3S96O3S97O3S98O3S99O3S9:O3S9;O3S9<O3S9=O3S9>O3S9?O3S9@O3S9AO3S9BO3S9CO3S9DO3S9EO3S9FO3S9GO3S9HO3S9IO3S9JO3S9KO3S9!tZ$MO3S9NO3S9OO3S9PO3S9QO3S9RO3S9SO3S9TO3S9UO3S9VO3S9WO3S9XO3S9YO3S9ZO3S9[O3S9\O3S9]O3S9^O3S9_O3S9`O3S9aO3S9bO3S9cO3S9dO3S9eO3S9fO3S9gO3S9hO3S9iO3S9jO3S9kO3S9lO3S9mO3S9nO3S9oO3S9pO3S9qO3S9rO3S9sO3S9tO3S9uO3S9vO3S9wO3S9xO3S9yO3S9zO3S9{O3S9|O3S9}O3S9~O3S:0O3S:1O3S:2O3S:3O3S:4O3S:5O3S:6O3S:7O3S:8O3S:9O3S::O3S:;O3S:<O3S:=O3S:>O3S:?O3S:@O3S:AO3S:BO3S:CO3S:DO3S:EO3S:FO3S:GO3S:HO3S:IO3S:JO3S:KO3S:LO3S:MO3S:NO3S:OO3S:PO3S:QO3S:RO3S:SO3S:TO3S:UO3S:VO3S:WO3S:XO3S:YO3S:ZO3S:[O3S:\O3S:]O3S:^O3S:_O3S:`O3S:aO3S:bO3S:cO3S:dO3S:eO3S:fO3S:gO3S:hO3S:iO3S:jO3S:kO3S:lO3S:mO3S:nO3S:oO3S:pO3S:qO3S:rO3S:sO3S:tO3S:uO3S:v!#kY::!#k%7BQ:!#k%7AQ:!#k%7@Q:!#k%7?Q:r!s>7>Q:q!s>7=Q:p!#J[0!#kY&:o!#kY8:n!#kY8:m!#kY8:!#k%78Q:!#k%77Q:!#UQ646Q:!$Dl645Q:!#k%74Q:!#k%73Q:f!sV72Q:e!#kY8:!#k%1!#kY&:c!#kY8:b!t-63}Q:a!#kY8:!$]Z0!#kY':_!#kY8:^!#kY8:]!#kY8:!#k%7wQ:!#k%7vQ:!#UQ63uQ:!$Dl7tQ:X!uf7sQ:W!#kY8:!#k%1!#kY&:U!#kY8:!#k%1!#kY&:S!#kY8:R!wv63mQ:Q!#kY8:P!wF7kQ:O!#kY8:N!#kY8:M!#kY8:!#k%7gQ:!#k%7fQ:!$[p7eQ:!$[p7dQ:H!wF7cQ:G!#kY8:!#k%1!#kY&:E!#kY8:!#k%7_Q:!#k%7^Q:B!sV7]Q:A!#kY8:@!wF7[Q:?!#kY8:>!#kY8:=!#kY8:!#k%7WQ:!#k%7VQ:!$[D7UQ:!$[D7TQ:!#k%7SQ:!#k%7RQ:!$[D7QQ:!$[D7PQ:!#k%7OQ:!#k%7NQ:2!sV7MQ:1!#kY8:!$Zp1!#kY&9~!#kY89}!#kY89|!#kY89!#k%7GQ9!#k%7FQ9!$Zp7EQ9!$Zp7DQ9!#k%1!#kY&9v!#kY89u!v>7AQ9t!#kY89!#k%7?Q9!#k%7>Q9q!sV7=Q9p!#kY89o!wF7;Q9n!#kY89m!#kY89l!#kY89!#k%77Q9!#k%76Q9!$ZD75Q9!$ZD74Q9g!wF73Q9f!#kY89e!wF71Q9d!#kY89!#k%7~Q9!#k%7}Q9a!sV7|Q9`!#kY89_!wF62zQ9^!#kY89]!#kY89\!#kY89!#k%7vQ9!#k%7uQ9!#<V62tQ9!$ZD62sQ9W!wF62rQ9V!#kY89U!z^62pQ9T!#kY89S!vn7nQ9R!#kY89Q!tv7lQ9!#<V0!#kN'9OQ!#kC79N!#kC89M!#kC89L!#kC89!#jk7fQ9!#jk7eQ9!$Z-7dQ9!$Z-7cQ9G!vn7bQ9F!#kC89E!vn7`Q9D!#kC89!$Z-08{Q8{Q2^Q9B!#n~&{!#c\-!#j0'9A!#j025<Q2\Q9!#<^1mQ6mQ2[Q9?!#9v/!wN&ZQ9>!wN7YQ9=!wN7XQ9<!wN7WQ9!#<^62VQ9!#<^62UQ9!#<^62TQ9!$p|62SQ97!wN7RQ96!wN7QQ95!vv4|Q2PQ94Q!#mx5OQ93!vn0!sV&NQ92!sV7MQ91!#nP890O2Q2LQ2L!sC$!#nP090!#nP490!#nP590!#nP9L!#nP~!#nP~!#nPz!s$C!#npA1!%LR$:!%Vo4Q1D!#np0:w!#npK!$a9'10211000!s'$!sF~!sF51!sF~!sFZi2>3HIN!{9$>!$]jA!%OG$:!%Yj4f!%OF1:!%Yi3Q4W!t$&!&+T';!&+T%!tp$7f1!tB99!tB%y!tB59!tB2y!tB1S:zf0!&,;':Q1HQ:zO4Q1Tg00dSS:{O1Q1<Q1=!#34%1>Q4Rf4f3f2!t6%!$gb$O4!s@&5!sB%O4!s3&Q4Kf3Q4Lg00eRS:|Q1;f2O2O1O2f1O4!%xP&S:}!t%/f1!sg%4f3Q4Kf2Q4LQ!sb%1!sb&0O4O2!t?+!tY&2!&ZL%:~!$jI%:~!s|&6!sN%!s|%6f5Q4Kf4!s|,3!s|&2!t`,g00f2!t\'f0O5f1!$j=8?3bs!$j>$?i2@3bs!$j?$@i2A1a!s1$Ai2B1m!s1$Bi2C4segs!s4$CS;0Q1TQ!w+4:}pB112?!s+$@!s+$A!s+$B!s+$CS;1f0Q4Ff<Q1H!x{3;!x{$;!%\u%;!x~1;!x~1;!%Vb/S;4f1O6!vR%!t,+;!vU%!s6%!&7%%!vW&Q;!vX&Q;4!wW$!s`+=!sM$q!s`+=!s`34q!s`&4r!&64'>!sK'!u>$=!%Rr$Vf=!&6&&!sp$?!sH$u!t$+@!t$4!v,1?!v,%5!uZ%!tB&!v0-?!v025!|004Q;0Q!w4'B!t9BA!t9%6!t9-S;7!t6&AO1O1S;8!t9-6!%ae,;9!wA1BQ;7Q;8!u]+!tJ$;7!wA-8!wA'9!wA1C!tt4z!tZ':Q4{!sx+!sN$;:!sN-{!v='|!wY+D!wY0C!wY'C!wY0E!t@350!sp&51!t=+FQ4K!v^BE!v^%;!wq0!sR+!vd$!&g`$!sA&!vg+;!wz-4Q4Wg00g@S;<!t]'5O2Q;<!tW&H!tT+f0!sn%!t$$G!wf%=!#6j%=f1Q54g00g_Q1;Q1N!s4%hDg00hoS;>Q54Q1MO!&@+%iIS;?Q1@Q53O2S;@Q4IO2g00ifQ;!~7$;>Q4L!sR%jKQ54Q;@g00jm!sB$!~Y%=Q4eQ1=f0i2D1x!tT$D!s[$=Q;!&1r&!s<%g00kRQ53Q5!%F5$=!tE$O<Q1MQ4I!s9&4IO2O<g00l!tg+Q4cQ1>Q1P!s7+!#CD$;!s4$!s6$>Q1?!s}$@!sD/1@!%]9%!u[%!wu%GO2S;AO2Q1=p-0!s%%!u?&1tQ1Sg00laS;Bg00mMS;C!$z}$n6S;D!sJ$KO2S;EQ!s4&JO2S;FO3g00n_Q!sT$Q;FQ;E!s9$o!sS$GO2!&@K&O3!&GX+107!si$UQ1=f2O2f!&F0'O4!&@hB!&7m:!&qv910US;H!sB7f4O6!&7oEg0119S;I!s7$!&8W$:O2S;JQ!&qG%!&V]%2S;K!#<F$!&A+%!&B`8!tZ:5O6Q4^!&Ae-!&C`Q!s~:6!uZC;KQ1cQ!&C55!&CwF4J!s]'8!&:rBi2E4__x!s4%Ei2F4__p!#<h$Fi2G4__p!sB%Gi2H4__p3!s4$H!zg3!{w$f!{P&f0Q4j!{m&f!$zg&0!{c,1>f5Q1?f!$yD'!s2$4I!&9~,!&:+'!s+$E!s+$F!s+$G!s+$Hf0!$z:$f!%}]%!|Y%IO2S;L!}'&!}T$;LO2fIf1f2!$||$2124i2I2z!v'%Ii2J2H!s2%JO4Q!#4>$!#5E$1tQ1;g011\S;M!$%5$O2S;N!#ON%!s/c!sy%zO2!s71|!s73DO2S;O!t1]20O2S;P!sC4P!sU:2O2S;Q!sUL4O2S;R!s:16O2S;S!s:'!u2Y!t>;8!v>,!s@2!~^$T!sC4!uA5!t|+!tqz<!tq<>O2S;U!sC4U!tq~!tq3!s85T!s8F!u5%!{f$V!s:1CO2S;W!ttaQ!tPF!vTG!ti+!t^~!t^'!ut%FO2S;X!sC4X!ti~!ti3U!tLF!u+1!&:O'S;Y!tns!t\G!vY%IO2S;Z!s:'Y!sL4P!ti~!ti&!tL5!t^>T!t^l!&lQ6!s$~!s$~!s$~!s$A2O2e!#=C0N!s:$O4!#Y|'G!#M<+54!#M\$6O4Q4WQ1=Q4LQ4eQ;AO1O1!s6$!sY$I!sY%f0O2Q5:O4i2K1zpB012Kf0Q;Ag012BQ;A!#A-&tQ1SQ;BQ;FQ!#Gz8!&aI\4Z!#Dj:3O6!#D=J!&af$!#GK$;JQ1e!#G0+!#DFA!#D0$!u^'>Q4!'5m%!#K}$j!&V00!#B|$f0Q1?!%?u$2S;[fHfFO3!#BO$!&do,!#PD&;AO2Q;=O4g012`S;\Q4P!&&0+;]!wX1Q58!wY&g013;!#D%%HO2S;^Q;[Q1>g013XS;_Q1>Q!s+2;_O2S;`O2S;aO2S;bO2Q;^Q1?!%AS$2Q;\!sM$bg0144S;c!s7'aQ!s2,`!s2-_!s2$cO4!s$%!vJ$J!s+$:fFO5Q;]e!&gx$L1B!uw$L!s+%i2M2_!&PU$M!s+$Lf1f0O2n21!#d[&12!#^X%!s^-:!sR%!s^%!sXK!t>%N3SP!s9%N!sE'!sqGi2O2RT!sX$O!sR$8i2P2HR!s2$P!s+$9!s+$Bo").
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

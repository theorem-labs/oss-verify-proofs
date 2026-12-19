(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dinit_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 61 of its 226 lines of code are new or changed and 389 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Startup_glue Z_kit Z_dview Z_drep Z_dinit_kit Z_dinit_model.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState ZProg DeflateLz Deflate RefDeflateInitLib RefDeflSafeI5b FillWinModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZG_dinit_kit () := "C;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1A<ZG_dinit_kit1S6Recast:recast_lenI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes3nat00C47Corelib4Init9Datatypes6lengthI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z6to_natK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1A<ZG_dinit_kit1S6Recast;recast_lenZI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsK47Corelib4Init9Datatypes4list02I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05K47Corelib4Init9Datatypes4list01C47Corelib4Init5Logic8eq_ind_rC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1A<ZG_dinit_kit1S7cb_subZC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z3maxK47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffK47Corelib4Init5Logic2eq01C46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2ltI46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P;Z_dinit_kit3subC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1A<ZG_dinit_kit1S@rw_cells_recastGC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P;Z_dinit_kit7dsD_rawC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P;Z_dinit_kit2jwC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<ds_of_oracleC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P;Z_dinit_kit3orcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P;Z_dinit_kit2jpK47Corelib4Init5Logic3and01I47Corelib4Init5Logic4True00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P;Z_dinit_kit:sub_lengthC46Stdlib9micromega;ZifyClasses;rew_iff_revI47Corelib4Init5Peano2le00C47Corelib4Init3Nat3addC56Stdlib6ZArith4Znat5Nat2Z6inj_leC46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addK47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cells_wfK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell01K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell02C45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_lit_bufsizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_sym_nextC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_sym_endC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_opt_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_static_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_matchesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_insertK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_high_waterC47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le4C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface8init_u32C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le8C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface8init_u64C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le2C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface8init_u16C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7swrap32C47Corelib5Lists7ListDef6repeatC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1A<ZG_dinit_kit1S6Recast9sub_zeroZC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC47Corelib7Classes?RelationClasses=eq_TransitiveC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes9Morphisms@reflexive_properC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes?RelationClasses<eq_ReflexiveC47Corelib7Classes9Morphisms?eq_proper_proxyC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P;Z_dinit_kit;concat_subsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Tac7sum_natC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P;Z_dinit_kit>concat_subs_eqC46Stdlib5Lists4List9app_nil_rC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P;Z_dinit_kit7le2_orcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P;Z_dinit_kit7le4_orcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P;Z_dinit_kit9le4_orc_sC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P;Z_dinit_kit7le8_orcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells;cells_bytes".
(* a 1.4 ZG_dinit_kit, standing in for compress's own 1.4 kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wq := (Z_to_bv 64).
Local Notation b0 := (Z_to_bv 8 0).

Section S.
Variable segs : list Segment.

Lemma rw_cells_recastG : forall (m : mem) A cs cs', rw_cells segs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells segs m A cs'.
Proof.
  intros m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

Lemma cb_sub : forall (m : mem) A (junk : list byte) (off n : nat), rw_cells segs m A [CB (length junk) junk] ->
  (off + n <= length junk)%nat -> rw_cells segs m (A + Z.of_nat off) [CB n (sub junk off n)].
Proof.
  intros m A junk off n H Hn.
  pose proof (rw_cells_split_CB segs m A [] (length junk) junk [] [off; n; (length junk - off - n)%nat] H ltac:(cbn [sum_nat]; lia)) as SP.
  cbn [app mk_CB_cells] in SP.
  change ([CB off (firstn off junk); CB n (firstn n (skipn off junk)); CB (length junk - off - n) (firstn (length junk - off - n) (skipn n (skipn off junk)))])
    with ([CB off (firstn off junk)] ++ [CB n (firstn n (skipn off junk))] ++ [CB (length junk - off - n) (firstn (length junk - off - n) (skipn n (skipn off junk)))]) in SP.
  apply (rw_cells_app segs) in SP. destruct SP as [_ SP]. apply (rw_cells_app segs) in SP. destruct SP as [SP _].
  cbn [cells_size csize] in SP. rewrite Nat.add_0_r in SP. exact SP.
Qed.

Lemma cb_subZ : forall (m : mem) A (junk : list byte) (off n : Z), rw_cells segs m A [CB (length junk) junk] ->
  0 <= off -> 0 <= n -> off + n <= Z.of_nat (length junk) ->
  rw_cells segs m (A + off) [CB (Z.to_nat n) (sub junk (Z.to_nat off) (Z.to_nat n))].
Proof.
  intros m A junk off n H H0 Hn HL. rewrite <- (Z2Nat.id off) at 1 by lia. apply cb_sub; [exact H| lia].
Qed.

Section Recast.
Variable I : dimg.
Variable m : mem.
Variable As : Z.
Variable junk : list byte.
Variable b : blk.
Variable cs : cstrm.
Hypothesis H : rw_cells segs m As [CB (Z.to_nat 5968) junk].
Local Notation g := (orc junk).
Local Notation s0 := (ds_of_oracle (orc junk) b cs).
Local Notation L0 := (mkDL 0 As 0 0 0 0 0 0).

Lemma recast_len : length junk = Z.to_nat 5968.
Proof. exact (proj1 (proj1 (proj1 H))). Qed.

Lemma recast_lenZ : Z.of_nat (length junk) = 5968.
Proof. rewrite recast_len. lia. Qed.

Local Ltac prep GA off n :=
  pose proof recast_len as LEN; pose proof recast_lenZ as LENZ;
  pose proof H as H'; rewrite <- LEN in H';
  pose proof (cb_subZ m As junk off n H' ltac:(lia) ltac:(lia) ltac:(lia)) as GA; clear H' LEN.

Lemma recast_A :
  rw_cells segs m As (dsA_raw (jw junk 0) (jw junk 16) (jw junk 32) (jw junk 56) (jw junk 96) (jw junk 112) (jw junk 120) s0
                         (jp junk 12 4) (jp junk 52 4) (jp junk 73 3) (jp junk 92 4) (jp junk 148 4)).
Proof.
  prep GA 0 212. rewrite Z.add_0_r in GA.
  eapply rw_cells_recastG; [exact GA| |].
  - unfold dsA_raw, jp. cbn [cells_wf cell_wf]. repeat split; apply sub_length; lia.
  - unfold dsA_raw, jw, jp.
    cbn [cells_bytes cbytes ds_of_oracle ds_status ds_pending_buf_size ds_pending ds_wrap ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask
         ds_window_size ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match ds_match_available
         ds_strstart ds_match_start ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match ds_nice_match].
    rewrite ?le1_orc by lia.
    rewrite ?le8_orc_s, ?le8_orc, ?le4_orc_s, ?le4_orc by lia.
    rewrite (app_nil_r (sub junk (Z.to_nat 0) (Z.to_nat 212))).
    change (sub junk (Z.to_nat 0) (Z.to_nat 212)) with (sub junk (Z.to_nat 0) (sum_nat [8;4;4;8;8;8;8;4;4;8;8;1;3;4;4;4;4;4;8;8;8;8;4;4;4;4;4;4;8;4;4;4;4;4;4;4;4;4;4;4;4;4]%nat)).
    rewrite <- concat_subs_eq by lia. reflexivity.
Qed.

Lemma recast_Bi :
  rw_cells segs m (As + 2904) (dsBi_cells s0 (jw junk 2904) (jw junk 2920) (jw junk 2928) (jw junk 2944) (jw junk 2952) (jw junk 2968)
                                  (jp junk 2916 4) (jp junk 2940 4) (jp junk 2964 4)).
Proof.
  prep GA 2904 72.
  eapply rw_cells_recastG; [exact GA| |].
  - unfold dsBi_cells, jp. cbn [cells_wf cell_wf]. repeat split; apply sub_length; lia.
  - unfold dsBi_cells, jw, jp.
    cbn [cells_bytes cbytes ds_of_oracle ds_l_max_code ds_d_max_code ds_bl_max_code].
    rewrite ?le8_orc, ?le4_orc_s by lia.
    rewrite (app_nil_r (sub junk (Z.to_nat 2904) (Z.to_nat 72))).
    change (sub junk (Z.to_nat 2904) (Z.to_nat 72)) with (sub junk (Z.to_nat 2904) (sum_nat [8;4;4;8;8;4;4;8;8;4;4;8]%nat)).
    rewrite <- concat_subs_eq by lia. reflexivity.
Qed.

Lemma recast_C : rw_cells segs m (As + 5300) (dsC_cells s0).
Proof.
  prep GA 5300 8.
  eapply rw_cells_recastG; [exact GA| |].
  - unfold dsC_cells. cbn [cells_wf cell_wf]. auto.
  - unfold dsC_cells.
    cbn [cells_bytes cbytes ds_of_oracle ds_heap_len ds_heap_max].
    rewrite ?le4_orc_s by lia.
    rewrite (app_nil_r (sub junk (Z.to_nat 5300) (Z.to_nat 8))).
    change (sub junk (Z.to_nat 5300) (Z.to_nat 8)) with (sub junk (Z.to_nat 5300) (sum_nat [4;4]%nat)).
    rewrite <- concat_subs_eq by lia. reflexivity.
Qed.

(* 1.4: deflateInit2_ zeroes the state past its first 8 bytes (memset(s + 8, 0, 5960)) before the recast, so every
   byte from 8 on is 0. The tail's two pads are zero cells, and high_water (5952) reads the same zeros the 1.3.1
   oracle reads at 5944. *)
Hypothesis HZ : forall k, 8 <= Z.of_nat k < 5968 -> nth k junk b0 = b0.

Lemma sub_zero : forall n off, 8 <= Z.of_nat off -> Z.of_nat off + Z.of_nat n <= 5968 -> sub junk off n = repeat b0 n.
Proof.
  induction n as [|n IH]; intros off H8 Hn; [reflexivity|].
  pose proof recast_lenZ as LEN.
  rewrite sub_S by lia. rewrite HZ by lia. cbn [repeat]. f_equal. apply IH; lia.
Qed.

Lemma sub_zeroZ : forall off n, 8 <= off -> off + Z.of_nat n <= 5968 -> sub junk (Z.to_nat off) n = repeat b0 n.
Proof. intros off n H8 Hn. apply sub_zero; lia. Qed.

Lemma recast_D :
  rw_cells segs m (As + 5881) (dsD_raw (jw junk 5888) s0 (jp junk 5881 7) (jp junk 5908 4) (jp junk 5938 2) (jp junk 5944 4) (jp junk 5960 4)).
Proof.
  ltac2:(KReplay.run1 (kr_t_ZG_dinit_kit ()) [] "p%1p%2p%3p%4p%5p'2g0000g001YS10g0023S11g002RS12g0032g003US13g0043S14Q14Q14g004XS15O1O1S16O1S17O1S18O1S19p,4junkO2S1:g005=S1;g005]S1<Q14Q14Q14Q14g006;S1=Q14Q1=Q14Q1=Q1=Q1=Q14Q15O1O1S1>O1S1?O1O1S1@O1O1S1AO1O1O1O1O1O1S1BO1S1CO3S1Dg006`Q10g008JS1Eg008hS1FQ1:O1S1GQ1BO3p,1Hg009HS1Hp,4segsp,1mp,2Asg00:`S1Ig00;@S1Jg00<WS1KQ1Cp,4junkO2g00=nS1LQ1JO1O3O4g00>NS1MQ11Q1CQ11Q1Hp,4segsp,1mp,2AsQ1IQ1JQ1Kf0p,4junkO2Q1LQ1JO1O3O4i201npB0120f0Q1:f2O6Q1Hp,4segsp,1mp,2AsQ1IQ1JQ1KQ1:p,4junkO2Q1LQ1JO1O3O4g00>lp,1mp,2Asp,4junkQ1<Q1=Q14Q14Q1=Q1=Q1=Q1=Q1=Q14Q1?O1O1O1O1O1O1O1O1O1O1S1NQ1<Q1=Q1=Q1=Q14Q1>O1O1O1O1O1S1Of0g00@KQ1DQ10Q1EQ1Gg00A2S1Pg00AOS1QQ1BO2S1RO3S1Sg00AmS1TQ11Q1EQ10Q11O1Q1FQ10Q1EO1Q11Q11g00BRQ10Q1EQ1Ff1O1Q1Ff0O1O3Q10Q11f1f0O3g00Bof1f0O2O3i211ypB0121i221xpB0122Q1:Q1Gg00CRS1UQ1EQ1GO2S1VQ1CQ1EQ1PQ1Qf0O2pB0122S1WQ1BO1g00ClS1XQ1EQ11Q1EQ1EQ1;Q1Ef0pB0122Q1FQ1Wg00DQS1YQ1BQ1BQ1UQ1EQ1BO2S1ZO<O<f3O4S1[Q1Sg00E>Q1:O1S1\g00EcS1]Q1QQ1GO2S1^g00F?S1_Q1QQ1BO2S1`g00FaS1ag00G;S1bg00GVS1cQ1QQ1BO2S1dQ10Q1EQ1RQ1BO3O2Q1bQ1]Q1BQ1QO2S1eQ10Q1EQ1RQ1QO3O2O2S1fQ1RQ1EQ1Lg00H2S1gO1g00H^S1hQ1gO1g00I>S1iQ1EO1g00I\S1jQ1EO1g00J:S1kg00J^S1lQ1EO1g00KIS1mg00KhS1nQ1ng00LHS1og00LhS1pQ1Eg00MSS1qQ1EQ1QO2S1rg00N6S1sQ1qQ1EQ1NO2S1tO4g00N]S1uO7g00O=Q1lQ1EO1Q1oO2S1vg00O_f0f2Q1Ug00PQS1wg00Q1S1xO2Q10Q1wg00QQf0f2O2Q1xO3dg00R=Q1EQ1Qf1O3O4S1yi234__ffpB2123i248__varmappB2124i255__witpB2125Q1]Q1QQ1NO2f0i267__arithpB2126S1zi272z0pB2127i282H0pB2128i294cstrpB2129i2:4LEN0pB212:Q1[Q1SQ1\Q1^Q1`Q1fQ1RQ1EQ1LQ1gO1Q1hQ1gO1Q1iQ1EO1Q1jQ1EO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ1rQ1sQ1qQ1EQ1OO2S1{O4Q1uO7Q1vQ1ypB2123pB2124pB2125Q1]Q1QQ1OO2f0pB2126pB2127pB2128pB2129pB212:Q1[Q1SQ1\Q1^Q1`Q1fQ1RQ1Ep-0p-0Q1EQ1EQ1IQ1gg00R\S1|g00SHS1}Q1Eg00T1S1~Q1Eg00TZQ1Eg00U;Q15O1O2S20g00UYS21Q1Eg00VBS22Q22g00VaS23O1O1S24O2S25O3Q1}Q1EQ1~Q1EQ20Q21Q1EQ22Q23O1O2O3Q21Q1EQ23O2O3S26O3g00W@S27O2Q1LQ1gO1O3Q1hQ1gO1g00WlQ1Eg00XJS28Q1Ef2O2f1Q1iQ1EO1O4S29Q1jQ1EO1g00XhS2:Q1lQ1EO1Q1mQ1nQ1nQ1og00YLS2;Q1lQ1EO1Q1mQ1nQ1nQ1og00Z0S2<Q1lQ1EO1Q1mQ1nQ1nQ1og00ZTS2=Q1lQ1EO1Q1mQ1nQ1nQ1of4O6S2>Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1Eg00[8S2?Q1EQ14Q15O1O2S2@g00[[S2AQ1qQ1EQ1BO2S2BO4Q1uO7S2CO7Q2<Q1lQ1EO1Q1mQ1nQ1nQ1oQ1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2BQ1sQ1rO4Q1uO7Q2=Q1lQ1EO1Q1mQ1nQ1nQ1of5O6S2DO7O7g00\BS2EQ1nO1Q2:Q1lQ1EO1Q1mQ1nQ1nQ1oQ1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2?Q1EQ15O2S2FQ2AQ2@O4Q1uO7Q2EQ1nO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1Eg00\dS2GQ1EQ1tQ1{O3Q1sQ2FO4Q1uO7O8O8Q1vQ1ypB2123pB2124pB2125i2;4__x1pB012;i2<4__x2pB012<i2=4__p1pB012=i2>4__p2pB012>p-0p-0Q1EQ1EQ1aQ1bf2Q10Q1Ef1Q1BO3O2Q1bQ1ef3O2O2Q10Q1Ef1f2O3Q1]g00]GS2HQ1NQ1OO2f2O2pB1000pB1000pB112;pB112<pB112=pB112>f0Q10Q1Ef1Q1QO3S2IQ1df1Q1Gf2f4O6pB2126pB2127pB2128pB2129pB212:O9Q1Hp,4segsp,1mQ2Hp,2AsQ1NO2S2JQ1IQ1JQ1KQ1;Q1OO1S2Kg00]dS2Lp,4junkQ1;Q1NO1S2MQ2KO3S2NO2Q1LQ1JO1O3S2OO4g00_<p,1mQ2JQ2Og00`dg00b@p,4junkQ1<Q14Q14Q14Q14Q14Q14Q14Q1@O1S2PO1S2QO1S2RO1O1O1O1O1S2SO2S2Tg00cWg00e9S2Up,4junkO1p,1bp,2csO3S2Vg00fQS2Wp,4junkQ1NQ22Q22Q22Q22Q22Q24O1O1S2XO1O1O1S2YO3Q2Wp,4junkQ1<Q14Q14Q1=Q14Q1=Q2QO1S2ZO1S2[O1O1O1O1S2\Q2XO3Q2Wp,4junkQ1<Q14Q1=Q14Q14Q1=Q1=Q2PO1S2]O1S2^O1S2_O1S2`O1O1O1S2aQ24O3Q2Wp,4junkQ1<Q14Q14Q14Q1=Q2^O1S2bO1O1O1O1S2cQ2XO3Q2Wp,4junkQ1<Q14Q14Q14Q1=Q14Q1AO1S2dO1S2eO1O1O1O1S2fQ2XO3O7S2gf0g00ghS2hQ10Q11Q12Q19Q2Lp,4junkQ2MQ2YO3S2iO2Q2YO3Q1bg00hCS2jQ1bQ2jQ1bQ2jQ1bQ2jQ1bQ10Q11Q12Q19Q2Lp,4junkQ1;Q2\O1S2kQ2XO3S2lO2Q2XO3S2mQ1bQ2jQ1bQ2jQ1bQ2jQ1bQ2jQ1bQ2jQ1bQ10Q11Q12Q19Q2Lp,4junkQ1;Q2aO1S2nQ24O3S2oO2Q24O3S2pQ1bQ2jQ1bQ10Q11Q12Q19Q2Lp,4junkQ1;Q2cO1S2qQ2XO3S2rO2Q2XO3S2sQ1bQ2jQ1bQ2jQ1bQ10Q11Q12Q19Q2Lp,4junkQ1;Q2fO1S2tQ2XO3S2uO2Q2XO3S2vQ1bQ2jQ2jO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2g00h_S38p,4junkQ2MQ2Yg00j>S39g00jiS3:g00kCS3;Q2MQ2YO2S3<Q1:O2Q1]Q2HQ1PQ1QQ1NO2S3=Q1<Q1=Q1=Q15O1O1O1S3>O2S3?Q1GO2Q1TQ11Q1EQ3:Q1FQ1]g00kZS3@Q3<Q3?g00l<S3AQ11Q11Q11Q1EQ1EQ1Eg00lbS3BQ1FQ1FQ1FQ2Hg00mBS3CQ2MQ3=Q1XQ1EQ11Q1EQ1EQ1;Q1Ef0pB0122Q1FQ1WQ1YQ1NQ1NQ1UQ1EQ1NO2O<Q2YQ3>Q1UQ1EQ3>O2OBQ1:Q1GQ1VO<Q1\Q1^Q1_Q1QQ1NO2Q1aQ1bQ1cQ1QQ1NO2S3DQ10Q1EQ3=Q1NO3O2Q1bQ1]Q1NQ1QO2S3EQ10Q1EQ3=Q1QO3O2O2Q3=Q1Ep-0p-0Q1EQ1EQ1IQ1gQ1|Q1}Q1EQ25Q26O3Q27O2Q1LQ1gO1O3S3FQ1hQ1gO1Q29Q1jQ1EO1Q2:Q1lQ1EO1Q1mQ1nQ1nQ1oQ2;Q1lQ1EO1Q1mQ1nQ1nQ1oQ2<Q1lQ1EO1Q1mQ1nQ1nQ1oQ2>Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2FQ2AQ1tO4Q1uO7O7Q2<Q1lQ1EO1Q1mQ1nQ1nQ1oQ1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ1tQ1sQ1rO4Q1uO7Q2DO7O7Q2EQ1nO1Q2:Q1lQ1EO1Q1mQ1nQ1nQ1oQ2CQ2EQ1nO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2GQ1EQ2FQ1qQ1EQ3>O2O3Q1sQ2@O4Q1uO7O8O8Q1vQ1ypB2123pB2124pB2125pB012;pB012<pB012=pB012>p-0p-0Q1EQ1EQ1aQ1bf2Q10Q1Ef0Q1NO3O2Q1bQ3Ef3O2O2Q10Q1Ef2Q1BO3S3GQ1]Q2Hf2Q3>O2f3O2pB1000pB1000pB112;pB112<pB112=pB112>f0Q2IQ3DQ1Gf1f2f7O6pB2126pB2127pB2128pB2129O4O4Q2hQ2jQ37g00meS3HQ2hQ2jQ36Q3HQ2hQ2jQ35Q3HQ2hQ2jQ34Q3HQ2hQ2mQ33Q38p,4junkQ2kQ2XQ39Q3:Q3;Q2kQ2XO2S3IQ1:O2Q1]Q2HQ1PQ1QQ2\O2S3JQ1<Q16O1S3KO2S3LQ1GO2Q1TQ11Q1EQ3:Q1FQ1]Q3@Q3IQ3LQ3AQ11Q11Q11Q1EQ1EQ1EQ3BQ1FQ1FQ1FQ2HQ3CQ2kQ3JQ1XQ1EQ11Q1EQ1EQ1;Q1Ef0pB0122Q1FQ1WQ1YQ2\Q2\Q1UQ1EQ2\O2O<Q2XQ3KQ1UQ1EQ3KO2S3MOBQ1:Q1GQ1VO<Q1\Q1^Q1_Q1QQ2\O2Q1aQ1bQ1cQ1QQ2\O2S3NQ10Q1EQ3JQ2\O3O2Q1bQ1]Q2\Q1QO2S3OQ10Q1EQ3JQ1QO3O2O2Q3JQ1Ep-0p-0Q1EQ1EQ3FQ1hQ1gO1Q29Q1jQ1EO1Q2:Q1lQ1EO1Q1mQ1nQ1nQ1oQ2;Q1lQ1EO1Q1mQ1nQ1nQ1oQ2<Q1lQ1EO1Q1mQ1nQ1nQ1oQ2>Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2FQ2AQ1qQ1EQ2\O2S3PO4Q1uO7O7Q2<Q1lQ1EO1Q1mQ1nQ1nQ1oQ1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ3PQ1sQ1rO4Q1uO7Q2DO7O7Q2EQ1nO1Q2:Q1lQ1EO1Q1mQ1nQ1nQ1oQ2CQ2EQ1nO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2GQ1EQ2FQ1qQ1EQ3KO2S3QO3Q1sQ2@O4Q1uO7O8S3RO8Q1vQ1ypB2123pB2124pB2125pB012;pB012<pB012=pB012>p-0p-0Q1EQ1EQ1aQ1bf2Q10Q1Ef0Q2\O3O2Q1bQ3Of3O2O2Q3GQ1]Q2Hf2Q3KO2f3O2pB1000S3SpB1000pB112;pB112<pB112=pB112>f0Q2IQ3NQ1Gf1f2f7O6pB2126pB2127pB2128pB2129O4O4Q2hQ2jQ32Q3HQ2hQ2jQ31Q3HQ2hQ2jQ30Q3HQ2hQ2jQ2~Q3HQ2hQ2jQ2}Q3HQ2hQ2pQ2|Q38p,4junkQ2nQ24Q39Q3:Q3;Q2nQ24O2S3TQ1:O2Q1]Q2HQ1PQ1QQ2aO2S3UQ1<Q14Q15O1O1S3VO2S3WQ1GO2Q1TQ11Q1EQ3:Q1FQ1]Q3@Q3TQ3WQ3AQ11Q11Q11Q1EQ1EQ1EQ3BQ1FQ1FQ1FQ2HQ3CQ2nQ3UQ1XQ1EQ11Q1EQ1EQ1;Q1Ef0pB0122Q1FQ1WQ1YQ2aQ2aQ1UQ1EQ2aO2O<Q24Q3VQ1UQ1EQ3VO2OBQ1:Q1GQ1VO<Q1\Q1^Q1_Q1QQ2aO2Q1aQ1bQ1cQ1QQ2aO2S3XQ10Q1EQ3UQ2aO3O2Q1bQ1]Q2aQ1QO2S3YQ10Q1EQ3UQ1QO3O2O2Q3UQ1Ep-0p-0Q1EQ1EQ3FQ1hQ1gO1Q29Q1jQ1EO1Q2:Q1lQ1EO1Q1mQ1nQ1nQ1oQ2;Q1lQ1EO1Q1mQ1nQ1nQ1oQ2<Q1lQ1EO1Q1mQ1nQ1nQ1oQ2>Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2FQ2AQ1qQ1EQ2aO2S3ZO4Q1uO7O7Q2<Q1lQ1EO1Q1mQ1nQ1nQ1oQ1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ3ZQ1sQ1rO4Q1uO7Q2DO7O7Q2EQ1nO1Q2:Q1lQ1EO1Q1mQ1nQ1nQ1oQ2CQ2EQ1nO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2GQ1EQ2FQ1qQ1EQ3VO2S3[O3Q1sQ2@O4Q1uO7O8O8Q1vQ1ypB2123pB2124pB2125pB012;pB012<pB012=pB012>p-0p-0Q1EQ1EQ1aQ1bf2Q10Q1Ef0Q2aO3O2Q1bQ3Yf3O2O2Q3GQ1]Q2Hf2Q3VO2f3O2pB1000pB1000pB112;pB112<pB112=pB112>f0Q2IQ3XQ1Gf1f2f7O6pB2126pB2127pB2128pB2129O4O4Q2hQ2jQ2{Q3HQ2hQ2sQ2zQ38p,4junkQ2qQ2XQ39Q3:Q3;Q2qQ2XO2S3\Q1:O2Q1]Q2HQ1PQ1QQ2cO2S3]Q3KO2S3^Q1GO2Q1TQ11Q1EQ3:Q1FQ1]Q3@Q3\Q3^Q3AQ11Q11Q11Q1EQ1EQ1EQ3BQ1FQ1FQ1FQ2HQ3CQ2qQ3]Q1XQ1EQ11Q1EQ1EQ1;Q1Ef0pB0122Q1FQ1WQ1YQ2cQ2cQ1UQ1EQ2cO2S3_O<Q2XQ3KQ3MOBQ1:Q1GQ1VO<Q1\Q1^Q1_Q1QQ2cO2Q1aQ1bQ1cQ1QQ2cO2S3`Q10Q1EQ3]Q2cO3O2Q1bQ1]Q2cQ1QO2S3aQ10Q1EQ3]Q1QO3O2O2Q3]Q1Ep-0p-0Q1EQ1EQ3FQ1hQ1gO1Q29Q1jQ1EO1Q2:Q1lQ1EO1Q1mQ1nQ1nQ1oQ2;Q1lQ1EO1Q1mQ1nQ1nQ1oQ2<Q1lQ1EO1Q1mQ1nQ1nQ1oQ2>Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2FQ2AQ1qQ1EQ2cO2S3bO4Q1uO7O7Q2<Q1lQ1EO1Q1mQ1nQ1nQ1oQ1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ3bQ1sQ1rO4Q1uO7Q2DO7O7Q2EQ1nO1Q3RO8Q1vQ1ypB2123pB2124pB2125pB012;pB012<pB012=pB012>p-0p-0Q1EQ1EQ1aQ1bf2Q10Q1Ef0Q2cO3O2Q1bQ3af3O2O2Q3SpB1000pB112;pB112<pB112=pB112>f0Q2IQ3`Q1Gf1f2f7O6pB2126pB2127pB2128pB2129O4O4Q2hQ2jQ2yQ3HQ2hQ2jQ2xQ3HQ2hQ2vQ2wQ38p,4junkQ2tQ2XQ39Q3:Q3;Q2tQ2XO2S3cQ1:O2Q1]Q2HQ1PQ1QQ2fO2S3dQ3KO2S3eQ1GO2Q1TQ11Q1EQ3:Q1FQ1]Q3@Q3cQ3eQ3AQ11Q11Q11Q1EQ1EQ1EQ3BQ1FQ1FQ1FQ2HQ3CQ2tQ3dQ1XQ1EQ11Q1EQ1EQ1;Q1Ef0pB0122Q1FQ1WQ1YQ2fQ2fQ1UQ1EQ2fO2O<Q2XQ3KQ3MOBQ1:Q1GQ1VO<Q1\Q1^Q1_Q1QQ2fO2Q1aQ1bQ1cQ1QQ2fO2S3fQ10Q1EQ3dQ2fO3O2Q1bQ1]Q2fQ1QO2S3gQ10Q1EQ3dQ1QO3O2O2Q3dQ1Ep-0p-0Q1EQ1EQ3FQ1hQ1gO1Q29Q1jQ1EO1Q2:Q1lQ1EO1Q1mQ1nQ1nQ1oQ2;Q1lQ1EO1Q1mQ1nQ1nQ1oQ2<Q1lQ1EO1Q1mQ1nQ1nQ1oQ2>Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2FQ2AQ1qQ1EQ2fO2S3hO4Q1uO7O7Q2<Q1lQ1EO1Q1mQ1nQ1nQ1oQ1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ3hQ1sQ1rO4Q1uO7Q2DO7O7Q2EQ1nO1Q3RO8Q1vQ1ypB2123pB2124pB2125pB012;pB012<pB012=pB012>p-0p-0Q1EQ1EQ1aQ1bf2Q10Q1Ef0Q2fO3O2Q1bQ3gf3O2O2Q3SpB1000pB112;pB112<pB112=pB112>f0Q2IQ3fQ1Gf1f2f7O6pB2126pB2127pB2128pB2129O4O4Q2hQ2jQ2jQ3HQ3HO4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4g00nAS3iQ1IQ1JQ1KQ2YQ2iO2S3jQ1IQ1Jg00oZS3kQ2TO1Q1IQ1Jg0111S3lg012HS3mQ13Q14Q14Q14Q17O1O1O1O1S3ng012nQ2VO1O2O1Q1IQ1JQ3lQ3mQ3ng014RQ2VO1O2O1Q1IQ1JQ3lQ3mQ3ng0163Q2VO1O2O1Q1IQ1JQ1KQ2XQ2lO2Q1IQ1JQ3kQ3mQ3ng017SQ2VO1O2O1Q1IQ1JQ3kQ3mQ3ng0193Q2VO1O2O1Q1IQ1JQ3lQ3mQ3ng01:VQ2VO1O2O1Q1IQ1JQ3lQ3mQ3ng01<6Q2VO1O2O1Q1IQ1Jg01=UQ3mQ3ng01>lQ2VO1O2O1Q1IQ1JQ1KQ24Q2oO2Q1IQ1JQ3lQ3mQ3ng01@KQ2VO1O2O1Q1IQ1JQ1KQ2XQ2rO2Q1IQ1JQ3lQ3mQ3nQ1QO2S3oO1S3pQ1IQ1JQ3kQ3mQ3ng01AlQ2VO1O2O1Q1IQ1JQ1KQ2XQ2uO2Q1IQ1JQ3pQ1LQ1JO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3S3qO3O3O1eQ3iQ2gO1eQ1MQ1hQ19O1S3rQ2Lp,4junkQ1;Q2SO1Q22Q2YO1S3sO3S3tQ3rQ10Q3rg01COS3uQ19Q2iQ3uQ19f0Q3uQ19g01ClS3vQ3mQ3ng01E>S3wQ2Up,4junkO1Q1<Q14Q14Q14Q1=Q2RO1S3xO1O1O1O1S3yQ1QO3O2O1S3zQ3uQ19Q3vQ3mQ3nQ3wQ2Up,4junkO1Q1<Q14Q14Q1=Q3xO1O1O1O1S3{Q1QO3O2O1S3|Q3uQ19Q3vQ3mQ3nQ3wQ2Up,4junkO1Q1<Q14Q14Q14Q2[O1O1O1O1S3}Q1QO3O2O1S3~Q3uQ19Q2lQ3uQ19g01FVS40Q3mQ3ng01GhS41Q2Up,4junkO1Q1<Q14Q14Q14Q1=Q2ZO1O1O1O1O1S42Q1QO3O2O1S43Q3uQ19Q40Q3mQ3nQ41Q2Up,4junkO1Q1<Q14Q14Q14Q14Q14Q2]O1S44O1O1O1O1O1S45Q1QO3O2O1S46Q3uQ19Q3vQ3mQ3nQ3wQ2Up,4junkO1Q1<Q14Q14Q14Q1=Q44O1S47O1O1O1O1S48Q1QO3O2O1S49Q3uQ19Q3vQ3mQ3nQ3wQ2Up,4junkO1Q1<Q14Q14Q1=Q47O1O1O1O1S4:Q1QO3O2O1S4;Q3uQ19g01I@Q3mQ3ng01JRQ2Up,4junkO1Q1<Q14Q14Q2`O1O1O1S4<Q1QO3O2O1S4=Q3uQ19Q2oQ3uQ19Q3vQ3mQ3ng01KjQ3wQ2Up,4junkO1Q1<Q14Q14Q1=Q2_O1O1O1O1S4>Q1QO3O1O2O1S4?Q3uQ19Q2rQ3uQ19Q3vQ3oO1S4@Q3uQ19Q40Q3mQ3nQ41Q2Up,4junkO1Q2cQ1QO3O2O1S4AQ3uQ19Q2uQ3uQ19Q4@Q1LQ19O1S4BO3O3S4CO3O3O3O3O3O3O3O3S4DO3S4EO3O3O3O3O3O3O3Q3uQ19Q2NQ4BO3S4FO3i2?1lpB012?Q1MQ3rQ2Lp,4junkQ1;Q42O1Q3sO3S4GQ3rQ10Q3rQ3uQ19Q2iQ3uQ19Q3tQ3uQ19Q3zQ3uQ19Q3|Q3uQ19Q3~Q3uQ19Q2lQ3uQ19f0Q4EO3O3O3O3O3O3O3Q4FO3pB012?Q1MQ3rQ2Lp,4junkQ1;Q45O1Q3sO3S4HQ3rQ10Q3rQ3uQ19Q2iQ3uQ19Q3tQ3uQ19Q3zQ3uQ19Q3|Q3uQ19Q3~Q3uQ19Q2lQ3uQ19Q4GQ3uQ19f0Q4DO3O3O3O3O3O3O3O3Q4FO3pB012?Q1MQ3rQ2Lp,4junkQ2qQ3sO3S4IQ3rQ10Q3rQ3uQ19Q2iQ3uQ19Q3tQ3uQ19Q3zQ3uQ19Q3|Q3uQ19Q3~Q3uQ19Q2lQ3uQ19Q4GQ3uQ19Q4HQ3uQ19Q49Q3uQ19Q4;Q3uQ19Q4=Q3uQ19Q2oQ3uQ19Q4?Q3uQ19Q2rQ3uQ19Q4@Q3uQ19f0Q4CO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q4FO3pB012?Q1MQ3rQ2Lp,4junkQ1;Q4>O1Q2XO3S4JQ3rQ10Q3rQ3uQ19Q2iQ3uQ19Q3tQ3uQ19Q3zQ3uQ19Q3|Q3uQ19Q3~Q3uQ19Q2lQ3uQ19Q4GQ3uQ19Q4HQ3uQ19Q49Q3uQ19Q4;Q3uQ19Q4=Q3uQ19Q2oQ3uQ19f0Q3uQ19Q2rQ3uQ19Q4@Q3uQ19Q4IQ4CO3S4KO3S4LO3S4MO3O3O3O3O3O3O3O3O3O3O3O3O3Q4FO3pB012?Q1MQ3rQ2Lp,4junkQ1;Q3yO1Q2XO3S4NQ3rQ10Q3rQ3uQ19Q2iQ3uQ19Q3tQ3uQ19f0Q3uQ19Q3|Q3uQ19Q3~Q3uQ19Q2lQ3uQ19Q4GQ3uQ19Q4HQ3uQ19Q49Q3uQ19Q4;Q3uQ19Q4=Q3uQ19Q2oQ3uQ19Q4JQ4MO3S4OO3S4PO3S4QO3S4RO3O3O3O3S4SO3S4TO3O3O3O3Q4FO3pB012?Q1MQ3rQ2Lp,4junkQ1;Q3{O1Q2XO3S4UQ3rQ10Q3rQ3uQ19Q2iQ3uQ19Q3tQ3uQ19Q4NQ3uQ19f0Q4TO3O3O3O3Q4FO3pB012?Q1MQ3rQ2Lp,4junkQ1;Q3}O1Q2XO3S4VQ3rQ10Q3rQ3uQ19Q2iQ3uQ19Q3tQ3uQ19Q4NQ3uQ19Q4UQ3uQ19f0Q4SO3O3O3O3O3Q4FO3pB012?Q1MQ3rQ2Lp,4junkQ1;Q48O1Q2XO3S4WQ3rQ10Q3rQ3uQ19Q2iQ3uQ19Q3tQ3uQ19Q4NQ3uQ19Q4UQ3uQ19Q4VQ3uQ19Q2lQ3uQ19Q4GQ3uQ19Q4HQ3uQ19f0Q4RO3O3O3O3O3O3O3O3O3Q4FO3pB012?Q1MQ3rQ2Lp,4junkQ1;Q4:O1Q2XO3S4XQ3rQ10Q3rQ3uQ19Q2iQ3uQ19Q3tQ3uQ19Q4NQ3uQ19Q4UQ3uQ19Q4VQ3uQ19Q2lQ3uQ19Q4GQ3uQ19Q4HQ3uQ19Q4WQ3uQ19f0Q4QO3O3O3O3O3O3O3O3O3O3Q4FO3pB012?Q1MQ3rQ2Lp,4junkQ1;Q4<O1Q24O3S4YQ3rQ10Q3rQ3uQ19Q2iQ3uQ19Q3tQ3uQ19Q4NQ3uQ19Q4UQ3uQ19Q4VQ3uQ19Q2lQ3uQ19Q4GQ3uQ19Q4HQ3uQ19Q4WQ3uQ19Q4XQ3uQ19f0Q4PO3O3O3O3O3O3O3O3O3O3O3Q4FO3pB012?Q1MQ3rg01MAS4ZQ19Q3mQ18Q1QO2S4[Q2XO3S4\Q3rQ10Q3rQ4@f0O3pB012?S4]Q1UQ3rQ4\O2S4^Q2Lp,4junkQ1;Q1<Q14Q14Q1=Q2bO1O1O1O1S4_O1Q2XO3S4`g01M`S4aQ4_Q2XQ1\Q1^Q1LQ1gO1Q1hQ1gO1Q1iQ1EO1Q1jQ1EO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ1qQ1EQ1<Q17O1S4bO2S4cQ1sQ1qQ1EQ4_O2S4dO4Q1uO7Q1vQ1ypB2123pB2124pB2125Q1]Q4bQ4_O2f0pB2126pB2129Q39Q1]Q2HQ4_Q1FQ2XO1S4eO2S4fQ1BO2Q1]Q2HQ4_Q3KO2S4gQ1BO2S4hQ1TQ1EQ1EQ1]Q1Ef0pB0122Q1]Q1EQ1Eg01OHQ1]f1f0O2O1pB0121pB0122S4iQ4fQ4gQ3AQ1EQ1EQ1EQ1EQ1EQ1EQ2HQ1Ef0pB0122Q1Ef0pB0122Q1Ef0pB0122Q2HQ1EQ1EQ1UQ1Eg01OfQ1EQ1Eg01PIQ2Hf1f0O2O4O2i2@1mpB012@pB0120S4jQ4_Q4_Q1UQ1EQ4_O2Q4eQ3KQ1XQ11Q1EQ1EQ1EQ1FQ1FQ1Ef0pB0122Q1Ef0pB0122Q11Q1UQ1EQ1Ff0O1O2pB0122S4kQ2XQ3KQ3MO<S4lOBQ1BQ1BQ1ZO<Q1\Q1^Q1LQ1gO1Q1hQ1gO1Q1iQ1EO1Q1jQ1EO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2GQ1EQ4dQ3QO3Q1sQ2BO4Q1uO7Q1vQ1ypB2123pB2124pB2125Q4hf0pB2126pB2129O4O4O6Q10Q3rQ4@Q4`O3S4mQ1MQ3rQ4\Q4]Q4^Q2Lp,4junkQ1;Q1<Q14Q14Q1=Q2eO1O1O1O1S4nO1Q2XO3S4oQ4aQ4nQ2XQ1\Q1^Q1LQ1gO1Q1hQ1gO1Q1iQ1EO1Q1jQ1EO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ4cQ1sQ1qQ1EQ4nO2S4pO4Q1uO7Q1vQ1ypB2123pB2124pB2125Q1]Q4bQ4nO2f0pB2126pB2129Q39Q1]Q2HQ4nQ4eO2S4qQ1BO2Q1]Q2HQ4nQ3KO2S4rQ1BO2S4sQ1TQ1EQ1EQ1]Q1Ef0pB0122Q1]Q4iQ4qQ4rQ3AQ1EQ1EQ1EQ1EQ1EQ1EQ2HQ1Ef0pB0122Q1Ef0pB0122Q1Ef0pB0122Q2HQ4jQ4nQ4nQ1UQ1EQ4nO2Q4eQ3KQ4lOBQ1BQ1BQ1ZO<Q1\Q1^Q1LQ1gO1Q1hQ1gO1Q1iQ1EO1Q1jQ1EO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2GQ1EQ4pQ3QO3Q1sQ2BO4Q1uO7Q1vQ1ypB2123pB2124pB2125Q4sf0pB2126pB2129O4O4O6Q10Q3rQ4@Q4oO3Q1MQ3rQ4ZQ19Q4[Q3sO3S4tQ3rQ10Q3rf0Q2Lp,4junkQ1;Q1<Q14Q14Q14Q14Q2dO1O1O1O1O1S4uO1Q3sO3S4vO3pB012?Q1MQ3rQ4tQ3rQ10Q3rQ4tf0O3pB012?Q1UQ3rQ4tO2Q4vQ4aQ4uQ3sQ1\Q1^Q1LQ1gO1Q1hQ1gO1Q1iQ1EO1Q1jQ1EO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ4cQ1sQ1qQ1EQ4uO2S4wO4Q1uO7Q1vQ1ypB2123pB2124pB2125Q1]Q4bQ4uO2f0pB2126pB2129Q39Q1]Q2HQ4uQ1FQ3sO1S4xO2S4yQ1BO2Q1]Q2HQ4uQ4bO2S4zQ1BO2S4{Q1TQ1EQ1EQ1]Q1Ef0pB0122Q1]Q4iQ4yQ4zQ3AQ1EQ1EQ1EQ1EQ1EQ1EQ2HQ1Ef0pB0122Q1Ef0pB0122Q1Ef0pB0122Q2HQ4jQ4uQ4uQ1UQ1EQ4uO2Q4xQ4bQ1XQ11Q1EQ1EQ1EQ1FQ1FQ1Ef0pB0122Q1Ef0pB0122Q4kQ3sQ4bQ1UQ1EQ4bO2O<S4|OBQ1BQ1BQ1ZO<Q1\Q1^Q1LQ1gO1Q1hQ1gO1Q1iQ1EO1Q1jQ1EO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2GQ1EQ4wQ4cO3Q1sQ2BO4Q1uO7Q1vQ1ypB2123pB2124pB2125Q4{f0pB2126pB2129O4O4O6Q4IQ4aQ2cQ3sQ1\Q1^Q1LQ1gO1Q1hQ1gO1Q1iQ1EO1Q1jQ1EO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ4cQ1sQ3bO4Q1uO7Q1vQ1ypB2123pB2124pB2125Q1]Q4bQ2cO2f0pB2126pB2129Q39Q1]Q2HQ2cQ4xO2S4}Q1BO2Q1]Q2HQ2cQ4bO2S4~Q1BO2S50Q1TQ1EQ1EQ1]Q1Ef0pB0122Q1]Q4iQ4}Q4~Q3AQ1EQ1EQ1EQ1EQ1EQ1EQ2HQ1Ef0pB0122Q1Ef0pB0122Q1Ef0pB0122Q2HQ4jQ2cQ2cQ3_Q4xQ4bQ4|OBQ1BQ1BQ1ZO<Q1\Q1^Q1LQ1gO1Q1hQ1gO1Q1iQ1EO1Q1jQ1EO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2GQ1EQ3bQ4cO3S51Q1sQ2BO4Q1uO7Q1vQ1ypB2123pB2124pB2125Q50f0pB2126pB2129O4O4O6Q10Q3rQ4IQ4vO3Q4mg01PmQ3rQ10Q3rO1S52g01QgQ3rO1Q3uQ19Q2iQ3uQ19Q3tQ3uQ19Q4NQ3uQ19Q4UQ3uQ19Q4VQ3uQ19Q2lQ3uQ19Q4GQ3uQ19Q4HQ3uQ19Q4WQ3uQ19Q4XQ3uQ19Q4YQ4PO3S53O3S54O3S55O3S56O3S57O3S58O3S59O3S5:O3S5;O3S5<O3Q3uQ19Q2iQ3uQ19Q3tQ3uQ19Q4NQ3uQ19Q4UQ3uQ19Q4VQ3uQ19Q2lQ3uQ19Q4GQ3uQ19Q4HQ3uQ19Q4WQ3uQ19Q4XQ3uQ19Q4YQ3uQ19Q2oQ3uQ19Q4JQ3uQ19Q2rQ3uQ19Q4`Q4KO3S5=O3S5>O3S5?O3S5@O3S5AO3S5BO3S5CO3S5DO3S5EO3S5FO3S5GO3S5HO3S5IO3S5JO3g01RWS5KQ3rQ3rQ3rpB1000S5LQ52g01SRS5MQ3rQ3rQ52Q52O4S5NQ3uQ19O1S5Og01T9S5PQ3rQ5LpB1000S5QQ5MQ3rQ5LQ52Q5NO4S5Rg01TfQ5QQ5Rg01U\S5SQ3rQ5LQ5NQ5SQ3rQ3rQ52g01VSQ3rO1O4O4O3S5TQ5OO4S5UQ2ig01WBS5VQ3rQ2iO2Q5<Q5JQ5KQ3rQ5LQ52Q5NQ5OQ5UQ3tQ5VQ3rQ3tO2Q5;Q5IQ5KQ3rQ5LQ52Q5NQ5OQ5UQ4NQ5VQ3rQ4NO2Q5:Q5HQ5KQ3rQ5LQ52Q5NQ5OQ5UQ4UQ5VQ3rQ4UO2Q59Q5GQ5KQ3rQ5LQ52Q5NQ5OQ5UQ4VQ5VQ3rQ4VO2Q58Q5FQ5KQ3rQ5LQ52Q5NQ5OQ5UQ2lQ5VQ3rQ2lO2Q57Q5EQ5KQ3rQ5LQ52Q5NQ5OQ5UQ4GQ5VQ3rQ4GO2Q56Q5DQ5KQ3rQ5LQ52Q5NQ5OQ5UQ4HQ5VQ3rQ4HO2Q55Q5CQ5KQ3rQ5LQ52Q5NQ5OQ5UQ4WQ5VQ3rQ4WO2Q54Q5BQ5KQ3rQ5LQ52Q5NQ5OQ5UQ4XQ5VQ3rQ4XO2Q53Q5AQ5KQ3rQ5LQ52Q5NQ5OQ5UQ4YQ5VQ3rQ4YO2Q4PQ5@Q5KQ3rQ5LQ52Q5NQ5OQ5UQ2oQ5VQ3rQ2oO2Q4OQ5?Q5KQ3rQ5LQ52Q5NQ5OQ5UQ4JQ5VQ3rQ4JO2Q4MQ5>Q5KQ3rQ5LQ52Q5NQ5OQ5UQ2rQ5VQ3rQ2rO2Q4LQ5=Q5PQ5QQ5RQ5TQ5OQ4@Q4`f0Q4KQ4KQ5VQ3rQ4KO2O:O;O;O;O;O;O;O;O;O;O;O;O;O;O;Q4FQ4FQ5VQ3rQ4FO2O9i2A5lemmapB012Af2Q1MQ3rQ4oQ3rQ10Q3rQ3uQ19Q2iQ3uQ19Q3tQ3uQ19Q4NQ3uQ19Q4UQ3uQ19Q4VQ3uQ19Q2lQ3uQ19Q4GQ3uQ19Q4HQ3uQ19Q4WQ3uQ19Q4XQ3uQ19Q4YQ3uQ19Q2oQ3uQ19Q4JQ3uQ19Q2rQ3uQ19Q4`Q3uQ19Q4IQ3uQ19Q2uQ3uQ19f0Q4BO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q4FO3pB012?Q1MQ3rQ4vQ3rQ10Q3rQ3uQ19Q2iQ3uQ19Q3tQ3uQ19Q4NQ3uQ19Q4UQ3uQ19Q4VQ3uQ19Q2lQ3uQ19Q4GQ3uQ19Q4HQ3uQ19Q4WQ3uQ19Q4XQ3uQ19Q4YQ3uQ19Q2oQ3uQ19Q4JQ3uQ19Q2rQ3uQ19Q4`Q3uQ19f0Q3uQ19Q2uQ3uQ19Q4oQ4BO3O3S5WO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q4FO3pB012?Q1MQ3rQ2NQ3rQ10Q3rQ3uQ19Q2iQ3uQ19Q3tQ3uQ19Q4NQ3uQ19Q4UQ3uQ19Q4VQ3uQ19Q2lQ3uQ19Q4GQ3uQ19Q4HQ3uQ19Q4WQ3uQ19Q4XQ3uQ19Q4YQ3uQ19Q2oQ3uQ19Q4JQ3uQ19Q2rQ3uQ19Q4`Q3uQ19Q4vQ5WO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3f0O3pB012?S5Xg01WnQ3rg01XJp,4junkQ1NQ1IQ11Q2YQ1IQ11Q3sQ1IQ11Q2XQ1IQ11Q2XQ1IQ11Q2XQ1IQ11Q2XQ1IQ11Q3sQ1IQ11Q3sQ1IQ11Q2XQ1IQ11Q2XQ1IQ11Q24Q1IQ11Q24Q1IQ11Q2XQ1IQ11Q2XQ1IQ11Q2XQ1IQ11Q3sQ1IQ11Q2XQ1IQ11Q2XQ1LQ11O1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3S5YO3S5ZQ5XQ1UQ3rQ5ZO2Q2Lp,4junkQ2Mg01YjQ5YO1O3g01[@p,4junkQ5YQ1NQ1\Q1^Q1zpB2129O4O6Q4Fg01\cQ19Q2NO2O6Q4If0O6Q4@f1O6O2i2B2ZHpB212Bi2C2ZBpB212Ci2D2ZApB212DQ4=g01]Ap,4junkQ4<Q1\Q1^Q1LQ1gO1Q1hQ1gO1Q1iQ1EO1Q1jQ1EO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ1rQ1sQ1qQ1EQ4<O2S5[O4Q1uO7Q1vQ1ypB2123pB2124pB2125Q1]Q1QQ4<O2f0pB2126pB2129Q1\Q1^Q1EQ1IQ1gQ1|Q26Q27O2Q1LQ1gO1O3S5\Q1hQ1gO1Q28Q1Ef1O2S5]Q1jQ1EO1Q2:Q1lQ1EO1Q1mQ1nQ1nQ1oQ1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2FQ2AQ2BO4Q1uO7S5^Q2EQ1nO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2GQ1EQ5[Q3[O3Q1sQ2FO4Q1uO7O8Q1vQ1ypB2123pB2124pB2125pB012;Q1EQ10Q1Ef0Q1BO3S5_Q1]Q2HQ4<Q3VO2f1O2pB1000pB112;f0Q1Gf5O2S5`pB2126pB2129O4O6Q4;g01^]S5ap,4junkQ4:Q1\Q1^Q1LQ1gO1Q1hQ1gO1Q1iQ1EO1Q1jQ1EO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ1rQ1sQ1qQ1EQ4:O2S5bO4Q1uO7Q1vQ1ypB2123pB2124pB2125Q1]Q1QQ4:O2f0pB2126pB2129Q1\Q1^Q1EQ5\Q1hQ1gO1Q5]Q1jQ1EO1Q2:Q1lQ1EO1Q1mQ1nQ1nQ1oQ5^Q2EQ1nO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2GQ1EQ5bQ3QO3Q1sQ2FO4Q1uO7O8Q1vQ1ypB2123pB2124pB2125pB012;Q1EQ5_Q1]Q2HQ4:Q3KO2f1O2pB1000pB112;Q5`pB2126pB2129O4O6Q49Q5ap,4junkQ48Q1\Q1^Q1LQ1gO1Q1hQ1gO1Q1iQ1EO1Q1jQ1EO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ1rQ1sQ1qQ1EQ48O2S5cO4Q1uO7Q1vQ1ypB2123pB2124pB2125Q1]Q1QQ48O2f0pB2126pB2129Q1\Q1^Q1EQ5\Q1hQ1gO1Q5]Q1jQ1EO1Q2:Q1lQ1EO1Q1mQ1nQ1nQ1oQ5^Q2EQ1nO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2GQ1EQ5cQ3QO3Q1sQ2FO4Q1uO7O8Q1vQ1ypB2123pB2124pB2125pB012;Q1EQ5_Q1]Q2HQ48Q3KO2f1O2pB1000pB112;Q5`pB2126pB2129O4O6Q3~Q5ap,4junkQ3}Q1\Q1^Q1LQ1gO1Q1hQ1gO1Q1iQ1EO1Q1jQ1EO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ1rQ1sQ1qQ1EQ3}O2S5dO4Q1uO7Q1vQ1ypB2123pB2124pB2125Q1]Q1QQ3}O2f0pB2126pB2129Q1\Q1^Q1EQ5\Q1hQ1gO1Q5]Q1jQ1EO1Q2:Q1lQ1EO1Q1mQ1nQ1nQ1oQ5^Q2EQ1nO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2GQ1EQ5dQ3QO3Q1sQ2FO4Q1uO7O8Q1vQ1ypB2123pB2124pB2125pB012;Q1EQ5_Q1]Q2HQ3}Q3KO2f1O2pB1000pB112;Q5`pB2126pB2129O4O6Q3|Q5ap,4junkQ3{Q1\Q1^Q1LQ1gO1Q1hQ1gO1Q1iQ1EO1Q1jQ1EO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ1rQ1sQ1qQ1EQ3{O2S5eO4Q1uO7Q1vQ1ypB2123pB2124pB2125Q1]Q1QQ3{O2f0pB2126pB2129Q1\Q1^Q1EQ5\Q1hQ1gO1Q5]Q1jQ1EO1Q2:Q1lQ1EO1Q1mQ1nQ1nQ1oQ5^Q2EQ1nO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2GQ1EQ5eQ3QO3Q1sQ2FO4Q1uO7O8Q1vQ1ypB2123pB2124pB2125pB012;Q1EQ5_Q1]Q2HQ3{Q3KO2f1O2pB1000pB112;Q5`pB2126pB2129O4O6Q3zQ5ap,4junkQ3yQ1\Q1^Q1LQ1gO1Q1hQ1gO1Q1iQ1EO1Q1jQ1EO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ1rQ1sQ1qQ1EQ3yO2S5fO4Q1uO7Q1vQ1ypB2123pB2124pB2125Q1]Q1QQ3yO2f0pB2126pB2129Q1\Q1^Q1EQ5\Q1hQ1gO1Q5]Q1jQ1EO1Q2:Q1lQ1EO1Q1mQ1nQ1nQ1oQ5^Q2EQ1nO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2GQ1EQ5fQ3QO3Q1sQ2FO4Q1uO7O8Q1vQ1ypB2123pB2124pB2125pB012;Q1EQ5_Q1]Q2HQ3yQ3KO2f1O2pB1000pB112;Q5`pB2126pB2129O4O6Q4?g01`9p,4junkQ4>Q1\Q1^Q1LQ1gO1Q1hQ1gO1Q1iQ1EO1Q1jQ1EO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ1rQ1sQ1qQ1EQ4>O2S5gO4Q1uO7Q1vQ1ypB2123pB2124pB2125Q1]Q1QQ4>O2f0pB2126pB2129Q1\Q1^Q1EQ5\Q1hQ1gO1Q5]Q1jQ1EO1Q2:Q1lQ1EO1Q1mQ1nQ1nQ1oQ5^Q2EQ1nO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2GQ1EQ5gQ3QO3Q1sQ2FO4Q1uO7O8Q1vQ1ypB2123pB2124pB2125pB012;Q1EQ5_Q1]Q2HQ4>Q3KO2f1O2pB1000pB112;Q5`pB2126pB2129O4O6Q4Ag01aWS5hp,4junkQ2cQ1\Q1^Q1LQ1gO1Q1hQ1gO1Q1iQ1EO1Q1jQ1EO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ1rQ1sQ3bO4Q1uO7Q1vQ1ypB2123pB2124pB2125Q1]Q1QQ2cO2f0pB2126pB2129Q1\Q1^Q1EQ5\Q1hQ1gO1Q5]Q1jQ1EO1Q2:Q1lQ1EO1Q1mQ1nQ1nQ1oQ5^Q2EQ1nO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ51Q1sQ2FO4Q1uO7O8Q1vQ1ypB2123pB2124pB2125pB012;Q1EQ5_Q1]Q4~f1O2pB1000pB112;Q5`pB2126pB2129O4O6Q46Q5hp,4junkQ45Q1\Q1^Q1LQ1gO1Q1hQ1gO1Q1iQ1EO1Q1jQ1EO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ1rQ1sQ1qQ1EQ45O2S5iO4Q1uO7Q1vQ1ypB2123pB2124pB2125Q1]Q1QQ45O2f0pB2126pB2129Q1\Q1^Q1EQ5\Q1hQ1gO1Q5]Q1jQ1EO1Q2:Q1lQ1EO1Q1mQ1nQ1nQ1oQ5^Q2EQ1nO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2GQ1EQ5iQ4cO3Q1sQ2FO4Q1uO7O8Q1vQ1ypB2123pB2124pB2125pB012;Q1EQ5_Q1]Q2HQ45Q4bO2f1O2pB1000pB112;Q5`pB2126pB2129O4O6Q43Q5hp,4junkQ42Q1\Q1^Q1LQ1gO1Q1hQ1gO1Q1iQ1EO1Q1jQ1EO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ1rQ1sQ1qQ1EQ42O2S5jO4Q1uO7Q1vQ1ypB2123pB2124pB2125Q1]Q1QQ42O2f0pB2126pB2129Q1\Q1^Q1EQ5\Q1hQ1gO1Q5]Q1jQ1EO1Q2:Q1lQ1EO1Q1mQ1nQ1nQ1oQ5^Q2EQ1nO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2GQ1EQ5jQ4cO3Q1sQ2FO4Q1uO7O8Q1vQ1ypB2123pB2124pB2125pB012;Q1EQ5_Q1]Q2HQ42Q4bO2f1O2pB1000pB112;Q5`pB2126pB2129O4O6Q40Q3mQ3nQ41Q2Up,4junkO1Q2SQ1QO3O2S5kO1Q5hp,4junkQ2SQ1\Q1^Q1LQ1gO1Q1hQ1gO1Q1iQ1EO1Q1jQ1EO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ1rQ1sQ1qQ1EQ2SO2S5lO4Q1uO7Q1vQ1ypB2123pB2124pB2125Q1]Q1QQ2SO2f0pB2126pB2129Q1\Q1^Q1EQ5\Q1hQ1gO1Q5]Q1jQ1EO1Q2:Q1lQ1EO1Q1mQ1nQ1nQ1oQ5^Q2EQ1nO1Q1kQ1lQ1EO1Q1mQ1nQ1nQ1oQ1pQ1EQ2GQ1EQ5lQ4cO3Q1sQ2FO4Q1uO7O8Q1vQ1ypB2123pB2124pB2125pB012;Q1EQ5_Q1]Q2HQ2SQ4bO2f1O2pB1000pB112;Q5`pB2126pB2129O4O6Q10Q3rg01c3S5mQ1IQ1JQ3jQ1IQ1JQ3kQ5kO1Q3qO3O3O1Q5mQ2OO1S5nO3eQ10Q3rQ5mQ2gO1Q5nO3eO7i2E2GApB212Ei2F2H'pB212FpB212Fi2G4LENZpB212Gi2H3LENpB212Ho").
Qed.

Local Ltac arr_prep GA off n :=
  prep GA off n; apply u8arr_of_rw_cells in GA.

Lemma recast_lt : dlt segs m L0 s0.
Proof.
  arr_prep GA 212 2292.
  unfold dlt, u16arr. cbn [dl_As ds_of_oracle ds_dyn_ltree_fc ds_dyn_ltree_dl].
  rewrite (avct_orc junk _ _ 212 573) by (try lia; intros i Hi; rewrite arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_dt : ddt segs m L0 s0.
Proof.
  arr_prep GA 2504 244.
  unfold ddt, u16arr. cbn [dl_As ds_of_oracle ds_dyn_dtree_fc ds_dyn_dtree_dl].
  rewrite (avct_orc junk _ _ 2504 61) by (try lia; intros i Hi; rewrite arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_bt : dbt segs m L0 s0.
Proof.
  arr_prep GA 2748 156.
  unfold dbt, u16arr. cbn [dl_As ds_of_oracle ds_bl_tree_fc ds_bl_tree_dl].
  rewrite (avct_orc junk _ _ 2748 39) by (try lia; intros i Hi; rewrite arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_blc : dblc segs m L0 s0.
Proof.
  arr_prep GA 2976 32.
  unfold dblc, u16arr. cbn [dl_As ds_of_oracle ds_bl_count].
  rewrite (av16_orc junk _ 2976 16) by (try lia; intros i Hi; rewrite arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_heap : dheap segs m L0 s0.
Proof.
  prep GA 3008 2292. apply u8arr_of_rw_cells in GA.
  unfold dheap, u32arr. cbn [dl_As ds_of_oracle ds_heap].
  destruct GA as [GB GW]. split.
  - rewrite (av32_orc_s junk _ 3008 573) by (try lia; intros i Hi; rewrite arr_s32_of_get; f_equal; f_equal; lia). exact GB.
  - rewrite av32_length. rewrite sub_length in GW by lia. exact GW.
Qed.
Lemma recast_dep : ddep segs m L0 s0.
Proof.
  arr_prep GA 5308 573.
  unfold ddep. cbn [dl_As ds_of_oracle ds_depth].
  rewrite (av8_orc junk _ 5308 573) by (try lia; intros i Hi; rewrite arr_u8_of_get; reflexivity). exact GA.
Qed.
End Recast.

Lemma recast_bytes : forall (m : mem) A (junk : list byte) n, rw_cells segs m A [CB (Z.to_nat n) junk] -> 0 <= n ->
  u8arr segs m A (av8 (blk_bytes (orc junk) n) n).
Proof.
  intros m A junk n H Hn. assert (LEN : length junk = Z.to_nat n) by exact (proj1 (proj1 (proj1 H))). apply u8arr_of_rw_cells in H.
  rewrite (av8_orc junk _ 0 n) by (try lia; intros i Hi; unfold blk_bytes; rewrite arr_get_init; unfold init_u8; rewrite wrap8_g by apply orc_range; reflexivity).
  change (Z.to_nat 0) with 0%nat. rewrite <- LEN, sub_all. exact H.
Qed.

Lemma recast_ush : forall (m : mem) A (junk : list byte) n, rw_cells segs m A [CB (Z.to_nat (2 * n)) junk] -> 0 <= n ->
  u16arr segs m A (av16 (blk_ush (orc junk) n) n).
Proof.
  intros m A junk n H Hn. assert (LEN : length junk = Z.to_nat (2 * n)) by exact (proj1 (proj1 (proj1 H))). apply u8arr_of_rw_cells in H.
  unfold u16arr.
  rewrite (av16_orc junk _ 0 n) by (try lia; intros i Hi; unfold blk_ush; rewrite arr_get_init, (init_u16_ole _ (orc_range junk)); reflexivity).
  change (Z.to_nat 0) with 0%nat. rewrite <- LEN, sub_all. exact H.
Qed.

Lemma c2_u8arr : forall (m : mem) A (w : word), rw_cells segs m A [C2 w] -> u8arr segs m A (le2 w).
Proof.
  intros m A w [[_ Hb] Hw]. cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. cbn [cells_size csize] in Hw.
  split; [exact Hb| rewrite length_le2; exact Hw].
Qed.

Lemma head_cleared : forall (m : mem) A (a : arr),
  u8arr segs m A (repeat (Z_to_bv 8 0) (Z.to_nat 65534)) ->
  rw_cells segs m (A + 65534) [C2 (wq 0)] -> arr_len a = 32768 ->
  u16arr segs m A (av16 (arr_fill (arr_set a (32768 - 1) DeflateState.NIL) 0 (32768 - 1) 0) 32768).
Proof.
  intros m A a H1 H2 LEN. apply c2_u8arr in H2.
  unfold u16arr. rewrite (av16_zero _ 32768) by (first [lia | intros i Hi; apply RefDeflSafeI5b.cleared_get; [exact LEN| exact Hi]]).
  replace (repeat b0 (Z.to_nat (2 * 32768))) with (repeat (Z_to_bv 8 0) (Z.to_nat 65534) ++ le2 (wq 0)).
  - apply u8arr_app. split; [exact H1|]. rewrite repeat_length. replace (A + Z.of_nat (Z.to_nat 65534)) with (A + 65534) by lia. exact H2.
  - change (le2 (wq 0)) with (repeat b0 2). rewrite <- repeat_app.
    replace (Z.to_nat (2 * 32768)) with (Z.to_nat 65534 + 2)%nat by lia. reflexivity.
Qed.

Lemma dhead_LM_cleared : forall (m : mem) L X, ds_hash_size X = 32768 -> dlens X ->
  u8arr segs m (dl_Ah L) (repeat (Z_to_bv 8 0) (Z.to_nat 65534)) ->
  rw_cells segs m (dl_Ah L + 65534) [C2 (wq 0)] -> dhead segs m L (RefDeflateInitLib.LM X).
Proof.
  intros m L X EHX LENS POST H2.
  unfold dhead, RefDeflateInitLib.LM, DeflateLz.clear_hash. FillWinModel.dsred. rewrite EHX.
  apply head_cleared; [exact POST| exact H2| exact (ln_head _ LENS)].
Qed.

Lemma zs_tail_recast : forall (m : mem) A pre (jrest : list byte), rw_cells segs m A (pre ++ [CB 24 jrest]) ->
  exists (dt : word) (p3 : list byte) (adl resv : word), rw_cells segs m A (pre ++ [C4 dt; CB 4 p3; C8 adl; C8 resv]).
Proof.
  intros m A pre jrest H.
  assert (LEN : length jrest = 24%nat).
  { destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. destruct Hwf as [_ [W _]]. exact W. }
  destruct (P.Zh_kit.le4_of_bytes (firstn 4 jrest)) as (zd & _ & Ed); [rewrite length_firstn; lia|].
  destruct (P.Zh_kit.le8_of_bytes (firstn 8 (skipn 8 jrest))) as (za & _ & Ea); [rewrite length_firstn, length_skipn; lia|].
  destruct (P.Zh_kit.le8_of_bytes (skipn 16 jrest)) as (zr & _ & Er); [rewrite length_skipn; lia|].
  exists (wq zd), (firstn 4 (skipn 4 jrest)), (wq za), (wq zr).
  eapply rw_cells_recastG; [exact H| |].
  - destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. destruct Hwf as [W1 _]. apply cells_wf_app. split; [exact W1|].
    cbn [cells_wf cell_wf]. repeat split. rewrite length_firstn, length_skipn. lia.
  - rewrite !cells_bytes_app. f_equal. cbn [cells_bytes cbytes]. rewrite Ed, Ea, Er, !app_nil_r.
    transitivity (firstn 4 jrest ++ skipn 4 jrest); [f_equal| apply firstn_skipn].
    transitivity (firstn 4 (skipn 4 jrest) ++ skipn 4 (skipn 4 jrest)); [f_equal| apply firstn_skipn].
    rewrite skipn_skipn. change (4 + 4)%nat with 8%nat.
    transitivity (firstn 8 (skipn 8 jrest) ++ skipn 8 (skipn 8 jrest)); [f_equal; rewrite skipn_skipn; reflexivity| apply firstn_skipn].
Qed.
End S.

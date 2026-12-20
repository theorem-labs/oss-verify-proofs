(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_tr_bt_mid.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 81 of its 112 lines of code are new or changed and 127 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees TreeModel BuildTreeModel RefBuildTree1 RefBuildTree3 GenBitlenModel GenCodesModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit L_libA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_dimgA ZA_trkit ZA_trrod ZA_tremit Z_trbtA_iface Z_trbtA13 Z_trbtA1 Z_trbtA3 Z_trbtA5 Z_trbtA2 Z_trbtA4 Z_trbtA7 Z_trbtA8 Z_trbtA9 Z_trbtA10 Z_trbtA11.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_trbtA_mid () := "I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8ZA_trrod:zforall_ltC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?static_ltree_dlC56Stdlib6ZArith6BinInt1Z3ltbK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2eq00C46Stdlib5Lists4List7forallbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview4zseqC46Stdlib4Bool4Bool=andb_true_iffC56Stdlib6ZArith6BinInt1Z6leb_leC56Stdlib6ZArith6BinInt1Z6ltb_ltK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega5Tauto8GFormula05C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4find".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition STP_A (t : tree_id) : Z := match t with TL => Z_STATIC_LTREE | TD => Z_STATIC_DTREE | TB => 0 end.
Definition XP_A (t : tree_id) : Z := match t with TL => Z_EXTRA_LBITS | TD => Z_EXTRA_DBITS | TB => Z_EXTRA_BLBITS end.
Definition SDA_A (t : tree_id) : Z := match t with TL => 0xbe1a0 | TD => 0xbe1e0 | TB => 0xbe220 end.
Definition sdA_cells (t : tree_id) : list cell :=
  [C8 (wz (STP_A t)); C8 (wz (XP_A t)); C4 (wz (sd_extra_base t)); C4 (wz (sd_elems t)); C4 (wz (sd_max_length t));
   CB 4 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]].

Lemma SDA_A_range : forall t, 0xbe1a0 <= SDA_A t <= 0xbe220. Proof. destruct t; cbn [SDA_A]; lia. Qed.
Lemma SDA_A_al32 : forall t, SDA_A t mod 32 = 0. Proof. destruct t; reflexivity. Qed.
Lemma STP_A_range : forall t, 0 <= STP_A t < 2 ^ 32. Proof. destruct t; cbn [STP_A]; unfold Z_STATIC_LTREE, Z_STATIC_DTREE; lia. Qed.
Lemma STP_A_mod4 : forall t, STP_A t mod 4 = 0. Proof. destruct t; reflexivity. Qed.
Lemma XP_A_range : forall t, 0 <= XP_A t < 2 ^ 32. Proof. destruct t; cbn [XP_A]; unfold Z_EXTRA_LBITS, Z_EXTRA_DBITS, Z_EXTRA_BLBITS; lia. Qed.

Lemma bt_desc_facts : forall t, 2904 <= bt_desc t <= 2952 /\ bt_desc t mod 8 = 0.
Proof. destruct t; cbn [bt_desc]; (split; [lia| reflexivity]). Qed.
Lemma sd_ml_range : forall t, 7 <= sd_max_length t <= 15 /\ 0 <= sd_extra_base t <= 257.
Proof. destruct t; cbn [sd_max_length sd_extra_base]; unfold MAX_BITS, MAX_BL_BITS, LITERALS; lia. Qed.

Lemma sdesc_lib : forall t m, LIB_A m -> ro_cells bsegs m (SDA_A t) (sdA_cells t).
Proof.
  intros t m LB. destruct t; cbn [SDA_A sdA_cells STP_A XP_A sd_extra_base sd_elems sd_max_length];
    unfold LITERALS, L_CODES, D_CODES, BL_CODES, MAX_BITS, MAX_BL_BITS, Z_STATIC_LTREE, Z_STATIC_DTREE, Z_EXTRA_LBITS, Z_EXTRA_DBITS, Z_EXTRA_BLBITS.
  - exact (LIB_A_static_l_desc m LB).
  - exact (LIB_A_static_d_desc m LB).
  - exact (LIB_A_static_bl_desc m LB).
Qed.

Lemma client_static_sdesc : forall t x, SDA_A t <= x < SDA_A t + 32 -> client_static x /\ ~ (0xc2cb0 <= x < 0xc3bf0).
Proof.
  intros t x Hx. pose proof (SDA_A_range t) as R. assert (C : 0xbe1a0 <= x < 0xbe1c0 \/ 0xbe1e0 <= x < 0xbe200 \/ 0xbe220 <= x < 0xbe240) by (destruct t; cbn [SDA_A] in Hx; lia).
  split; [| lia]. split.
  - exists 0xbe060, 0xbe260. split; [left; reflexivity| lia].
  - intros (lo & hi & Hin & Hlh). unfold RT_STATIC in Hin.
    repeat (destruct Hin as [E|Hin]; [injection E as <- <-; lia|]). destruct Hin.
Qed.

Lemma static_ltree_dl_range : forall n, 0 <= n < 288 -> 0 <= arr_get static_ltree_dl n < 16.
Proof. ltac2:(KReplay.run1 (kr_t_Z_trbtA_mid ()) [] "p%1p'2g0000S10g000NS11g000iS12g001ES13f0O2g001cS14f0g002?S15g002]S16Q16Q16Q16Q16g003BQ16Q16g003gS17O1O1S18O1O1O1O1O1O1O1S19O2O2g004LQ10g005hS1:g006FS1;Q13g006cS1<Q10g008:S1=f0O3S1>O2g009_S1?Q1>Q15Q16Q16Q18O1O1O1S1@O2O2i201ipB0120S1AQ19g00:<g00:VS1Bg00;6S1CO2S1Dg00;VS1EQ1Bg00<0Q10Q1Ag00<LQ19O1O3Q1CO3df1f0O5Q1EQ1BQ1Af1O1Q1CO3Q1BQ1BQ11Q1EQ1BQ1:f1f0O2Q1CO3Q11Q1EQ1Bf2Q1CO3S1FQ1EQ1Bf1Q1CO3S1GO2pB1000S1HQ11Q1GQ1EQ1Bf0Q1CO3O2Q1EQ1BQ1:f2f1O2Q1CO3S1IpB1000Q1IQ11Q1EQ1Bf3Q1CO3Q1FO2pB1000g00=af1f0O2f1n2001000000120000000i212b2pB0121i222b1pB0122Q1BQ1BQ1HpB1121pB1122f0Q1;Q13Q1<Q10Q1=f3O3S1JO2S1KQ1?Q1JQ1@O2S1Lf1O3Q11Q1EQ1BQ1KQ1CO3Q1EQ1BQ1LQ1CO3O2Q11Q1EQ1BQ1;Q13Q1<Q10Q1=f4O3S1MO2Q1CO3Q1EQ1BQ1?Q1MQ1@O2Q1CO3Q11Q12Q13Q1<Q10Q1=f5O3S1NO2Q14Q1NQ1@O2O2f0Q1EQ1BQ1;Q13Q1<Q10Q1=f6O3O2Q1CO3Q1EQ1BQ1?Q1<Q10Q1=f7O3Q1@O2Q1CO3Q10Q10Q11Q1EQ1BQ1;f1f0O2Q1CO3Q12f2f1O2pB1000S1OQ12f1f0O2Q1EQ1BQ1;f2f1O2Q1CO3S1PpB1000Q1PQ12f3f2O2pB1000g00>Bf1f0O2f1n2001000000120000000i231mpB0123i241npB0124Q10Q10Q1OpB1123pB1124f0Q13Q1<Q10Q1=f9O3S1Qf2O3Q12Q13Q1QO2Q10Q10Q11Q1EQ1BQ1?f1f0O2Q1CO3Q14f2f1O2pB1000S1RQ14f1f0O2Q1EQ1BQ1?f2f1O2Q1CO3S1SpB1000Q1SQ14f3f2O2pB1000g00>bf1f0O2f1n2001000000120000000pB0123pB0124Q10Q10Q1RpB1123pB1124f0Q1<Q10Q1=f;O3S1TQ1@f3O3Q14Q1TQ1@O2Q10g00?Bg00?bS1UO1g00@NQ1UO1g00@nQ10f1O2g00ALQ10O1g00AjS1Vg00BNS1WQ10O1g00C9S1Xg00CXS1YQ1Yg00D8S1Zg00DXS1[Q1WQ10O1Q1XQ1YQ1YQ1Zg00E<S1\Q10g00EgQ10Q17O2S1]g00FJg00G1S1^Q10Q1@O2O4g00GTS1_O7S1`g00H4S1aQ1YO1Q1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q1WQ10O1Q1XQ1YQ1YQ1ZQ1\Q10Q1^Q10Q13O2g00HVQ1]O4Q1_O7S1bQ1aQ1YO1g00I=Q1WQ10O1Q1XQ1YQ1YQ1ZQ1bQ1`O7O8O8g00IaQ1WQ10O1Q1ZO2g00JCf0f2Q1DQ1EQ1Bg00K5f0f2O2Q1CO3dg00KaQ10Q13f1O3O4i254__ffpB2125i268__varmappB2126i275__witpB2127i284__x1pB0128Q10Q14f0Q1@O2Q12Q13f1O2Q11Q12Q13f2O2Q14f2Q1@O2O2pB1000pB1000pB1128f0Q1<Q10Q1=f=O3f1f3O3i297__arithpB2129i2:1YpB212:i2;2H0pB212;i2<1XpB212<pB212;pB012:pB012<f1f0O2n2001000000121000000pB212<pB212;pB212<i2=1HpB012=pB0124o").
Qed.
Lemma static_dtree_dl_range : forall n, 0 <= n < 30 -> 0 <= arr_get static_dtree_dl n < 16.
Proof. intros n H. ztab_tac 30 (fun i => (0 <=? arr_get static_dtree_dl i) && (arr_get static_dtree_dl i <? 16)) H. lia. Qed.
Lemma extra_blbits_range : forall c, 0 <= c < 19 -> 0 <= arr_get extra_blbits_a c < 16.
Proof. intros c H. ztab_tac 19 (fun i => (0 <=? arr_get extra_blbits_a i) && (arr_get extra_blbits_a i <? 16)) H. lia. Qed.

Section Statics.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

Lemma shz_or_sdesc : forall t, shz_or RT Σ (SDA_A t) 32.
Proof using AF.
  intros t. pose proof (SDA_A_range t). pose proof (SDA_A_al32 t).
  apply (shz_or_static RT AF Σ (SDA_A t) 32); [lia| Z.div_mod_to_equations; lia| reflexivity| intros i Hi; apply (client_static_sdesc t); lia].
Qed.

Lemma shz_or_sltree : shz_or RT Σ Z_STATIC_LTREE 1152.
Proof using AF. apply (shz_or_lits RT AF Σ Z_STATIC_LTREE 1152 1152 acc_lits_static_ltree); first [reflexivity| unfold Z_STATIC_LTREE; lia]. Qed.
Lemma shz_or_sdtree : shz_or RT Σ Z_STATIC_DTREE 120.
Proof using AF. apply (shz_or_lits RT AF Σ Z_STATIC_DTREE 120 120 acc_lits_static_dtree); first [reflexivity| unfold Z_STATIC_DTREE; lia]. Qed.

Lemma stree_viewA_of : forall t, stree_viewA RT Σ t (STP_A t).
Proof using AF.
  intros [| |]; cbn [STP_A].
  - right. split; [unfold Z_STATIC_LTREE; lia|]. split; [reflexivity|]. split; [apply (shz_or_sub RT Σ Z_STATIC_LTREE 1152); [exact shz_or_sltree| lia| lia]|].
    intros mm node MI Hn. split.
    + apply (u16ro_read mm Z_STATIC_LTREE (avct static_ltree_fc static_ltree_dl 288) (2 * node + 1)); [apply rod_static_ltree; exact MI| apply avct_nth_dl; lia| lia| f_equal; lia].
    + cbn [stree_Len]. apply static_ltree_dl_range. lia.
  - right. split; [unfold Z_STATIC_DTREE; lia|]. split; [reflexivity|]. split; [apply (shz_or_sub RT Σ Z_STATIC_DTREE 120); [exact shz_or_sdtree| lia| lia]|].
    intros mm node MI Hn. split.
    + apply (u16ro_read mm Z_STATIC_DTREE (avct static_dtree_fc static_dtree_dl 30) (2 * node + 1)); [apply rod_static_dtree; exact MI| apply avct_nth_dl; lia| lia| f_equal; lia].
    + cbn [stree_Len]. apply static_dtree_dl_range. lia.
  - left. split; reflexivity.
Qed.
End Statics.

Definition btA_slots (L : dlay) (T E Fr dsc mc : Z) (j8 j352 : list byte) : list cell :=
  [C8 (wz (Z.land (dl_As L + 5304) 7 + 3)); CB 136 j8; C8 (wz (Z.land (dl_As L + 5300) 7 + 3)); C8 (wz (Z.land (dl_As L + 3012) 7 + 3));
   C8 (wz (Fr + 32)); C8 (wz mc); C8 (wz Fr); C8 (wz (Z.shiftr Fr 3 + SHB)); C8 (wz (Z.shiftr (dsc + 8) 3 + SHB)); C8 (wz (dsc + 8)); C8 (wz (dl_As L + 2976))]
  ++ g216_slots Fr dsc ++ bt4_slots L T E ++ [CB 16 j352; C8 (wz Fr)].

Notation WFA L T N dsc x9 Fr lo :=
  [(Fr%Z, (Fr + 24)%Z); ((Z.shiftr Fr 3 + SHB)%Z, (Z.shiftr Fr 3 + SHB + 16)%Z); (lo%Z, bv_unsigned x9 + 376);
   ((dsc + 8)%Z, (dsc + 12)%Z); (T%Z, (T + 4 * N)%Z); (dl_As L + 3008, dl_As L + 5968)] (only parsing).

Definition btA_mid_post (L : dlay) (s : deflate_state) (t : tree_id) (T N dsc Fr lo : Z) (hh : list byte)
    (x8 x9 gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x12 x13 x16 x17 x23 x28 x29 x30 x31 : word)
                    (FC DL HP DP : arr) (HM mc OL SL node : Z) (h0 h1 h2 h3 h4 js4 j8 j352 : list byte) (m' : mem),
    ms' = MS (al4R L T 1 node x5 x6 x7 x8 x9 (wz (dl_As L + 5304)) (wz 1) x12 x13 x16 x17 x23 x28 x29 x30 x31 gp tp) F (wz ZA_BT_PARTB) fc None m' (seg_rom bsegs)
    /\ munch (WFA L T N dsc x9 Fr lo) m0 m' /\ wmono bsegs m0 m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned x9)
    /\ rw_cells bsegs m' (bv_unsigned x9) (btA_slots L T (sd_elems t) Fr dsc mc j8 j352)
    /\ rw_cells bsegs m' Fr btF_hdr /\ rw_cells bsegs m' (Z.shiftr Fr 3 + SHB) (btF_sh0 js4)
    /\ u8arr bsegs m' T (u16s (avct FC DL N)) /\ u32arr bsegs m' (dl_As L + 3008) (av32 HP 573) /\ u8arr bsegs m' (dl_As L + 5308) (av8 DP 573)
    /\ rw_cells bsegs m' (dl_As L + 5300) [C4 (wz 1); C4 (wz HM)] /\ rw_cells bsegs m' (dl_As L + 5881) (bD_cells L s OL SL h0 h1 h2 h3 h4)
    /\ rw_cells bsegs m' dsc [C8 (wz T); C4 (wz mc); CB 4 hh; C8 (wz (SDA_A t))]
    /\ arr_len FC = N /\ arr_len DL = N /\ arr_len HP = 573 /\ arr_len DP = 573
    /\ 1 <= HM <= 571 /\ 0 <= arr_get HP 1 < N /\ -1 <= mc < sd_elems t
    /\ (forall k, HM - 1 + 1 <= k < 573 -> 0 <= arr_get (arr_set HP (HM - 1) (arr_get HP 1)) k < N)
    /\ (forall i, 0 <= i < N -> 0 <= arr_get DL i < 65536) /\ (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536)
    /\ (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256)
    /\ 0 <= OL < 2^64 /\ 0 <= SL < 2^64
    /\ gb1_ok t mc 573 (bt_upd s t FC (arr_set DL (arr_get HP 1) (wrap16 0)) (arr_set HP (HM - 1) (arr_get HP 1)) 1 (HM - 1) DP (arr_fill (ds_bl_count s) 0 16 0) OL SL mc) (HM - 1 + 1) 0
    /\ (forall X10 ovf,
          gen_bitlen_loop1 573 (bt_upd s t FC (arr_set DL (arr_get HP 1) (wrap16 0)) (arr_set HP (HM - 1) (arr_get HP 1)) 1 (HM - 1) DP (arr_fill (ds_bl_count s) 0 16 0) OL SL mc)
             t mc (sd_extra_base t) (sd_max_length t) (HM - 1 + 1) 0 = (X10, ovf) -> ovf <> 0 ->
          gb2_ok (sd_max_length t) 573 X10 ovf /\ gb3_ok t mc (Z.to_nat (sd_max_length t)) (gen_bitlen_loop2 573 X10 (sd_max_length t) ovf) (sd_max_length t) 573)
    /\ (forall i, 0 <= i <= mc -> 0 <= Len (gen_bitlen (bt_upd s t FC DL (arr_set HP (HM - 1) (arr_get HP 1)) 1 (HM - 1) DP (ds_bl_count s) OL SL mc) t) t i <= 15)
    /\ build_tree s t = gen_codes (gen_bitlen (bt_upd s t FC DL (arr_set HP (HM - 1) (arr_get HP 1)) 1 (HM - 1) DP (ds_bl_count s) OL SL mc) t) t mc.

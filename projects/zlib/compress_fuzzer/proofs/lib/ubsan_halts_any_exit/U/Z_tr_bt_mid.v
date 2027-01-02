(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_tr_bt_mid.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
                 
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit InitMem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_bt_iface Z_tr_kit Z_tr_rod Z_tr_emit Z_ukit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees SendModel TreeModel BuildTreeModel GenBitlenModel GenCodesModel RefBuildTree1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_tr_bt_mid () := "I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1U8Z_tr_rod:zforall_ltC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState?static_ltree_dlC56Stdlib6ZArith6BinInt1Z3ltbK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2eq00C46Stdlib5Lists4List7forallbC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1U7Z_dview4zseqC46Stdlib4Bool4Bool=andb_true_iffC56Stdlib6ZArith6BinInt1Z6leb_leC56Stdlib6ZArith6BinInt1Z6ltb_ltK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega5Tauto8GFormula05C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4find".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation ONES := 18446744073709551615.
Definition BT_TRAP : Z := 0x1d1f4.
Definition BT_L1 : Z := 0x1cc54.
Definition BT_L1X : Z := 0x1ccc4.
Definition BT_L2 : Z := 0x1d544.
Definition BT_L2X : Z := 0x1ccd0.
Definition BT_L3 : Z := 0x1ccec.
Definition BT_L4 : Z := 0x1cd40.
Definition BT_PARTB : Z := 0x1cecc.
Definition BT_EPI : Z := 0x1d4b8.
Notation ubt_frame j0 mc dsc E L T nc s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra :=
  ([CB 8 j0; C8 (wz mc); C8 (wz dsc); C8 (wz 0); C8 (wz E); C8 (wz (dl_As L + 5912)); C8 (wz (ONES - T)); C8 (wz (dl_As L)); C8 (wz (ONES - (dl_As L + 3008)));
    CB 32 nc; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])%list (only parsing).
Notation WBT L T N dsc lo sp := [(lo%Z, bv_unsigned sp); (T%Z, (T + 4 * N)%Z); ((dsc + 8)%Z, (dsc + 12)%Z); (dl_As L + 2976, dl_As L + 5968)] (only parsing).
Ltac name_term X EX t :=
  let H := fresh in
  assert (H : exists X0, X0 = t) by (eexists; reflexivity);
  destruct H as [X EX]; rewrite <- ?EX in *.
Definition bD_cells (L : dlay) (s : deflate_state) (OL SL : Z) (h0 h1 h2 h3 h4 : list byte) : list cell :=
  [CB 7 h0; C8 (wz (dl_Ab L + ds_lit_bufsize s)); C4 (wz (ds_lit_bufsize s)); C4 (wz (ds_sym_next s)); C4 (wz (ds_sym_end s)); CB 4 h1;
   C8 (wz OL); C8 (wz SL); C4 (wz (ds_matches s)); C4 (wz (ds_insert s)); C2 (wz (ds_bi_buf s)); CB 2 h2; C4 (wz (ds_bi_valid s)); CB 4 h3; C4 (wz 0); C8 (wz (ds_high_water s)); CB 4 h4; C4 (wz 0)].
Definition STP (t : tree_id) : Z := match t with TL => 0x11df0 | TD => 0x12270 | TB => 0 end.
Definition XP (t : tree_id) : Z := match t with TL => 0x122e8 | TD => 0x1235c | TB => 0x123d4 end.
Definition SDA (t : tree_id) : Z := match t with TL => 0x2c470 | TD => 0x2c490 | TB => 0x2c4b0 end.
Definition sd_cells (t : tree_id) : list cell :=
  [C8 (wz (STP t)); C8 (wz (XP t)); C4 (wz (sd_extra_base t)); C4 (wz (sd_elems t)); C4 (wz (sd_max_length t))].
Lemma SDA_range : forall t, 0x2c470 <= SDA t <= 0x2c4b0. Proof. destruct t; cbn; lia. Qed.
Lemma SDA_al8 : forall t, SDA t mod 8 = 0. Proof. destruct t; reflexivity. Qed.
Lemma STP_range : forall t, 0 <= STP t < 2 ^ 32. Proof. destruct t; cbn; lia. Qed.
Lemma XP_range : forall t, 0 <= XP t < 2 ^ 32. Proof. destruct t; cbn; lia. Qed.
Lemma bt_desc_range : forall t, 2904 <= bt_desc t <= 2952 /\ bt_desc t mod 8 = 0.
Proof. destruct t; cbn [bt_desc]; (split; [lia| reflexivity]). Qed.
Ltac relro_cells A cs n :=
  let RC := fresh "RC" in intros m RC; unfold relro_clean, RELRO_LO, RELRO_HI in RC;
  apply (InitMem.rw_cells_recast usegs m A [CB n (cells_bytes cs)] cs);
  [ apply (InitMem.rw_cells_image0 usegs m A (cells_bytes cs));
    [ intros a Ha; apply RC; change (Z.of_nat (length (cells_bytes cs))) with (Z.of_nat n) in Ha; lia
    | vm_compute; reflexivity | lia | change (Z.of_nat (length (cells_bytes cs))) with (Z.of_nat n); lia ]
  | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ].
Lemma sdesc_relro_l : forall m, relro_clean m -> rw_cells usegs m 0x2c470 [C8 (wz 0x11df0); C8 (wz 0x122e8); C4 (wz 257); C4 (wz 286); C4 (wz 15)].
Proof. relro_cells 0x2c470 [C8 (wz 0x11df0); C8 (wz 0x122e8); C4 (wz 257); C4 (wz 286); C4 (wz 15)] 28%nat. Qed.
Lemma sdesc_relro_d : forall m, relro_clean m -> rw_cells usegs m 0x2c490 [C8 (wz 0x12270); C8 (wz 0x1235c); C4 (wz 0); C4 (wz 30); C4 (wz 15)].
Proof. relro_cells 0x2c490 [C8 (wz 0x12270); C8 (wz 0x1235c); C4 (wz 0); C4 (wz 30); C4 (wz 15)] 28%nat. Qed.
Lemma sdesc_relro_bl : forall m, relro_clean m -> rw_cells usegs m 0x2c4b0 [C8 (wz 0); C8 (wz 0x123d4); C4 (wz 0); C4 (wz 19); C4 (wz 7)].
Proof. relro_cells 0x2c4b0 [C8 (wz 0); C8 (wz 0x123d4); C4 (wz 0); C4 (wz 19); C4 (wz 7)] 28%nat. Qed.
Lemma sdesc_relro : forall t m, relro_clean m -> rw_cells usegs m (SDA t) (sd_cells t).
Proof.
  intros t m RC. destruct t; cbn [SDA sd_cells STP XP sd_extra_base sd_elems sd_max_length]; unfold LITERALS, L_CODES, D_CODES, BL_CODES, MAX_BITS, MAX_BL_BITS;
    [apply sdesc_relro_l| apply sdesc_relro_d| apply sdesc_relro_bl]; exact RC.
Qed.
Lemma rod_extra_blbits : forall m, mem_inv usegs m -> bytes_at usegs m 0x123d4 (u32s (av32 extra_blbits_a 19)).
Proof. intros m MI. apply ro_bytes_at; [exact MI| lia | vm_compute; intros; discriminate | apply ro_bytes_b_sound; vm_compute; reflexivity]. Qed.
Lemma static_ltree_dl_range : forall n, 0 <= n < 288 -> 0 <= arr_get static_ltree_dl n < 16.
Proof. ltac2:(KReplay.run1 (kr_t_Z_tr_bt_mid ()) [] "p%1p'2g0000S10g000NS11g000iS12g001ES13f0O2g001cS14f0g002?S15g002]S16Q16Q16Q16Q16g003BQ16Q16g003gS17O1O1S18O1O1O1O1O1O1O1S19O2O2g004LQ10g005cS1:g006AS1;Q13g006^S1<Q10g0080S1=f0O3S1>O2g009PS1?Q1>Q15Q16Q16Q18O1O1O1S1@O2O2i201ipB0120S1AQ19g009mg00:GS1Bg00:gS1CO2S1Dg00;GS1EQ1Bg00;aQ10Q1Ag00<=Q19O1O3Q1CO3df1f0O5Q1EQ1BQ1Af1O1Q1CO3Q1BQ1BQ11Q1EQ1BQ1:f1f0O2Q1CO3Q11Q1EQ1Bf2Q1CO3S1FQ1EQ1Bf1Q1CO3S1GO2pB1000S1HQ11Q1GQ1EQ1Bf0Q1CO3O2Q1EQ1BQ1:f2f1O2Q1CO3S1IpB1000Q1IQ11Q1EQ1Bf3Q1CO3Q1FO2pB1000g00=Mf1f0O2f1n2001000000120000000i212b2pB0121i222b1pB0122Q1BQ1BQ1HpB1121pB1122f0Q1;Q13Q1<Q10Q1=f3O3S1JO2S1KQ1?Q1JQ1@O2S1Lf1O3Q11Q1EQ1BQ1KQ1CO3Q1EQ1BQ1LQ1CO3O2Q11Q1EQ1BQ1;Q13Q1<Q10Q1=f4O3S1MO2Q1CO3Q1EQ1BQ1?Q1MQ1@O2Q1CO3Q11Q12Q13Q1<Q10Q1=f5O3S1NO2Q14Q1NQ1@O2O2f0Q1EQ1BQ1;Q13Q1<Q10Q1=f6O3O2Q1CO3Q1EQ1BQ1?Q1<Q10Q1=f7O3Q1@O2Q1CO3Q10Q10Q11Q1EQ1BQ1;f1f0O2Q1CO3Q12f2f1O2pB1000S1OQ12f1f0O2Q1EQ1BQ1;f2f1O2Q1CO3S1PpB1000Q1PQ12f3f2O2pB1000g00=nf1f0O2f1n2001000000120000000i231mpB0123i241npB0124Q10Q10Q1OpB1123pB1124f0Q13Q1<Q10Q1=f9O3S1Qf2O3Q12Q13Q1QO2Q10Q10Q11Q1EQ1BQ1?f1f0O2Q1CO3Q14f2f1O2pB1000S1RQ14f1f0O2Q1EQ1BQ1?f2f1O2Q1CO3S1SpB1000Q1SQ14f3f2O2pB1000g00>Nf1f0O2f1n2001000000120000000pB0123pB0124Q10Q10Q1RpB1123pB1124f0Q1<Q10Q1=f;O3S1TQ1@f3O3Q14Q1TQ1@O2Q10g00>ng00?NS1UO1g00@:Q1UO1g00@ZQ10f1O2g00A8Q10O1g00AVS1Vg00B:S1WQ10O1g00BeS1Xg00CDS1YQ1Yg00CdS1Zg00DDS1[Q1WQ10O1Q1XQ1YQ1YQ1Zg00DhS1\Q10g00ESQ10Q17O2S1]g00F6g00F]S1^Q10Q1@O2O4g00G@S1_O7S1`g00G`S1aQ1YO1Q1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q1WQ10O1Q1XQ1YQ1YQ1ZQ1\Q10Q1^Q10Q13O2g00HBQ1]O4Q1_O7S1bQ1aQ1YO1g00HiQ1WQ10O1Q1XQ1YQ1YQ1ZQ1bQ1`O7O8O8g00IMQ1WQ10O1Q1ZO2g00Iof0f2Q1DQ1EQ1Bg00Jaf0f2O2Q1CO3dg00KMQ10Q13f1O3O4i254__ffpB2125i268__varmappB2126i275__witpB2127i284__x1pB0128Q10Q14f0Q1@O2Q12Q13f1O2Q11Q12Q13f2O2Q14f2Q1@O2O2pB1000pB1000pB1128f0Q1<Q10Q1=f=O3f1f3O3i297__arithpB2129i2:1YpB212:i2;2H0pB212;i2<1XpB212<pB212;pB012:pB012<f1f0O2n2001000000121000000pB212<pB212;pB212<i2=1HpB012=pB0124o").
Qed.
Lemma static_dtree_dl_range : forall n, 0 <= n < 30 -> 0 <= arr_get static_dtree_dl n < 16.
Proof. intros n H. ztab_tac 30 (fun i => (0 <=? arr_get static_dtree_dl i) && (arr_get static_dtree_dl i <? 16)) H. lia. Qed.
Lemma extra_blbits_range : forall c, 0 <= c < 19 -> 0 <= arr_get extra_blbits_a c < 16.
Proof. intros c H. ztab_tac 19 (fun i => (0 <=? arr_get extra_blbits_a i) && (arr_get extra_blbits_a i <? 16)) H. lia. Qed.
Definition stree_view (t : tree_id) (stp : Z) : Prop :=
  (stp = 0 /\ stree_has t = false)
  \/ (0 < stp < 2^32 /\ stree_has t = true
      /\ forall mm node, mem_inv usegs mm -> 0 <= node < 3 ->
           ov_read_bytes usegs mm (wa (stp + node * 4 + 2)) 2 = Some (le2 (wz (stree_Len t node))) /\ 0 <= stree_Len t node < 16).
Definition stree_view_n (t : tree_id) (stp : Z) : Prop :=
  (stp = 0 /\ stree_has t = false)
  \/ (0 < stp < 2^32 /\ stree_has t = true
      /\ forall mm n, mem_inv usegs mm -> 0 <= n < sd_elems t ->
           ov_read_bytes usegs mm (wa (stp + n * 4 + 2)) 2 = Some (le2 (wz (stree_Len t n))) /\ 0 <= stree_Len t n < 16).
Definition xbits_view (t : tree_id) (xp : Z) : Prop :=
  forall mm n, mem_inv usegs mm -> sd_extra_base t <= n < sd_elems t ->
    ov_read_bytes usegs mm (wa (xp + (n - sd_extra_base t) * 4)) 4 = Some (le4 (wz (arr_get (sd_extra_bits t) (n - sd_extra_base t))))
    /\ 0 <= arr_get (sd_extra_bits t) (n - sd_extra_base t) < 16.
Lemma stree_view_of : forall t, stree_view t (STP t).
Proof.
  intros [| |]; cbn [STP].
  - right. split; [lia|]. split; [reflexivity|]. intros mm node MI Hn. split.
    + apply (u16ro_read mm Z_STATIC_LTREE (avct static_ltree_fc static_ltree_dl 288) (2 * node + 1)); [apply rod_static_ltree; exact MI| apply avct_nth_dl; lia| lia| unfold Z_STATIC_LTREE; f_equal; lia].
    + cbn [stree_Len]. apply static_ltree_dl_range. lia.
  - right. split; [lia|]. split; [reflexivity|]. intros mm node MI Hn. split.
    + apply (u16ro_read mm Z_STATIC_DTREE (avct static_dtree_fc static_dtree_dl 30) (2 * node + 1)); [apply rod_static_dtree; exact MI| apply avct_nth_dl; lia| lia| unfold Z_STATIC_DTREE; f_equal; lia].
    + cbn [stree_Len]. apply static_dtree_dl_range. lia.
  - left. split; reflexivity.
Qed.
Lemma stree_view_n_of : forall t, stree_view_n t (STP t).
Proof.
  intros [| |]; cbn [STP]; unfold stree_view_n; cbn [sd_elems stree_has stree_Len]; unfold L_CODES, D_CODES.
  - right. split; [lia|]. split; [reflexivity|]. intros mm n MI Hn. split.
    + apply (u16ro_read mm Z_STATIC_LTREE (avct static_ltree_fc static_ltree_dl 288) (2 * n + 1)); [apply rod_static_ltree; exact MI| apply avct_nth_dl; lia| lia| unfold Z_STATIC_LTREE; f_equal; lia].
    + apply static_ltree_dl_range. lia.
  - right. split; [lia|]. split; [reflexivity|]. intros mm n MI Hn. split.
    + apply (u16ro_read mm Z_STATIC_DTREE (avct static_dtree_fc static_dtree_dl 30) (2 * n + 1)); [apply rod_static_dtree; exact MI| apply avct_nth_dl; lia| lia| unfold Z_STATIC_DTREE; f_equal; lia].
    + apply static_dtree_dl_range. lia.
  - left. split; reflexivity.
Qed.
Lemma xbits_view_of : forall t, xbits_view t (XP t).
Proof.
  intros [| |]; unfold xbits_view; cbn [XP sd_extra_base sd_elems sd_extra_bits]; unfold LITERALS, L_CODES, D_CODES, BL_CODES; intros mm n MI Hn; split.
  - apply (u32ro_read mm Z_EXTRA_LBITS (av32 extra_lbits_a 29) (n - (256 + 1))); [apply rod_extra_lbits; exact MI| apply av32_nth; lia| lia| unfold Z_EXTRA_LBITS; f_equal; lia].
  - pose proof (extra_lbits_facts (n - (256 + 1)) ltac:(lia)). lia.
  - apply (u32ro_read mm Z_EXTRA_DBITS (av32 extra_dbits_a 30) (n - 0)); [apply rod_extra_dbits; exact MI| apply av32_nth; lia| lia| unfold Z_EXTRA_DBITS; f_equal; lia].
  - pose proof (extra_dbits_facts (n - 0) ltac:(lia)). lia.
  - apply (u32ro_read mm 0x123d4 (av32 extra_blbits_a 19) (n - 0)); [apply rod_extra_blbits; exact MI| apply av32_nth; lia| lia| f_equal; lia].
  - apply extra_blbits_range. lia.
Qed.
Lemma rw_cells_app_iff : forall m A l1 l2,
  rw_cells usegs m A (l1 ++ l2) <-> rw_cells usegs m A l1 /\ rw_cells usegs m (A + Z.of_nat (cells_size l1)) l2.
Proof.
  intros m A l1 l2. unfold rw_cells, cells_at. rewrite cells_wf_app, cells_bytes_app, cells_size_app, Nat2Z.inj_add. split.
  - intros (([W1 W2] & BY) & WR).
    rewrite bytes_at_app in BY. destruct BY as [B1 B2]. rewrite (cells_bytes_length l1 W1) in B2.
    apply wr_at_app in WR; [| lia| lia]. destruct WR as [R1 R2].
    split; (split; [split|]); assumption.
  - intros (([W1 B1] & R1) & ([W2 B2] & R2)). split; [split; [split; assumption|]|].
    + apply bytes_at_app. rewrite (cells_bytes_length l1 W1). split; assumption.
    + apply wr_at_app; [lia| lia|]. split; assumption.
Qed.
Lemma rw_cells_split2 : forall m A l1 l2 B, rw_cells usegs m A (l1 ++ l2) -> B = A + Z.of_nat (cells_size l1) ->
  rw_cells usegs m A l1 /\ rw_cells usegs m B l2.
Proof. intros m A l1 l2 B H ->. apply rw_cells_app_iff. exact H. Qed.
Lemma rw_cells_join2 : forall m A l1 l2 B, rw_cells usegs m A l1 -> rw_cells usegs m B l2 -> B = A + Z.of_nat (cells_size l1) ->
  rw_cells usegs m A (l1 ++ l2).
Proof. intros m A l1 l2 B H1 H2 ->. apply rw_cells_app_iff. split; assumption. Qed.
Definition bt_mid_post (L : dlay) (s : deflate_state) (t : tree_id) (T N dsc lo : Z) (hh : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists (x1 t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x20 x21 x23 x26 x27 t3 t4 t5 t6 : word)
                    (FC DL HP DP : arr) (HM mc OL SL : Z) (h0 h1 h2 h3 h4 j0 nc : list byte) (m' : mem),
    ms' = MS (mkR x1 (wz (bv_unsigned sp - 208)) gp tp t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 (wz (dl_As L + 3008)) x20 x21 (wz T) x23
                  (wz (dl_As L + 2976)) (wz (dl_As L + 5300)) x26 x27 t3 t4 t5 t6) F (wz BT_PARTB) fc None m' (seg_rom usegs)
    /\ munch (WBT L T N dsc lo sp) m0 m' /\ wmono usegs m0 m' /\ mem_inv usegs m' /\ relro_clean m'
    /\ stk usegs m' lo (bv_unsigned sp - 208)
    /\ rw_cells usegs m' (bv_unsigned sp - 208) (ubt_frame j0 mc dsc (sd_elems t) L T nc s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
    /\ u8arr usegs m' T (u16s (avct FC DL N)) /\ u32arr usegs m' (dl_As L + 3008) (av32 HP 573) /\ u8arr usegs m' (dl_As L + 5308) (av8 DP 573)
    /\ u8arr usegs m' (dl_As L + 2976) (u16s (av16 (ds_bl_count s) 16))
    /\ rw_cells usegs m' (dl_As L + 5300) [C4 (wz 1); C4 (wz HM)] /\ rw_cells usegs m' (dl_As L + 5881) (bD_cells L s OL SL h0 h1 h2 h3 h4)
    /\ rw_cells usegs m' dsc [C8 (wz T); C4 (wz mc); CB 4 hh; C8 (wz (SDA t))]
    /\ arr_len FC = N /\ arr_len DL = N /\ arr_len HP = 573 /\ arr_len DP = 573
    /\ 1 <= HM <= 571 /\ 0 <= arr_get HP 1 < N /\ -1 <= mc < sd_elems t
    /\ (forall k, HM - 1 + 1 <= k < 573 -> 0 <= arr_get (arr_set HP (HM - 1) (arr_get HP 1)) k < N)
    /\ (forall i, 0 <= i < N -> 0 <= arr_get DL i < 65536) /\ (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536)
    /\ 0 <= OL < 2^64 /\ 0 <= SL < 2^64
    /\ gb1_ok t mc 573 (bt_upd s t FC (arr_set DL (arr_get HP 1) (wrap16 0)) (arr_set HP (HM - 1) (arr_get HP 1)) 1 (HM - 1) DP (arr_fill (ds_bl_count s) 0 16 0) OL SL mc) (HM - 1 + 1) 0
    /\ (forall X10 ovf,
          gen_bitlen_loop1 573 (bt_upd s t FC (arr_set DL (arr_get HP 1) (wrap16 0)) (arr_set HP (HM - 1) (arr_get HP 1)) 1 (HM - 1) DP (arr_fill (ds_bl_count s) 0 16 0) OL SL mc)
             t mc (sd_extra_base t) (sd_max_length t) (HM - 1 + 1) 0 = (X10, ovf) -> ovf <> 0 ->
          gb2_ok (sd_max_length t) 573 X10 ovf /\ gb3_ok t mc (Z.to_nat (sd_max_length t)) (gen_bitlen_loop2 573 X10 (sd_max_length t) ovf) (sd_max_length t) 573)
    /\ (forall i, 0 <= i <= mc -> 0 <= Len (gen_bitlen (bt_upd s t FC DL (arr_set HP (HM - 1) (arr_get HP 1)) 1 (HM - 1) DP (ds_bl_count s) OL SL mc) t) t i <= 15)
    /\ build_tree s t = gen_codes (gen_bitlen (bt_upd s t FC DL (arr_set HP (HM - 1) (arr_get HP 1)) 1 (HM - 1) DP (ds_bl_count s) OL SL mc) t) t mc.

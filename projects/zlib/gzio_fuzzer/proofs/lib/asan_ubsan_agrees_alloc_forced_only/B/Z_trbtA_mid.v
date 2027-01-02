(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_tr_bt_mid.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 81 of its 112 lines of code are new or changed and 127 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_trbtA_mid.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreeModel BuildTreeModel RefBuildTree1 RefBuildTree3 GenBitlenModel GenCodesModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit L_libA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_trkit ZA_trrod ZA_tremit Z_trbtA_iface Z_trbtA13 Z_trbtA1 Z_trbtA3 Z_trbtA5 Z_trbtA2 Z_trbtA4 Z_trbtA7 Z_trbtA8 Z_trbtA9 Z_trbtA10 Z_trbtA11.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_trbtA_mid () := KReplay.lz_vm "##;oI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!s`@2!sD=8positive!sKI1!sKG3C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8ZA_trrod:zforall_ltC!v~19Datatypes4andb!vG<3leb!tkpZ6ZIface7arr_get!t'q<DeflateState?static_ltree_dl!u[>tbK!z>72eq01I!vX<bool00K!sFA1I!t$;0C4!t_&5Lists4List7!wx%!w;qP7Z_dview4zseq!tE+4Bool!s'$=andb_true_iff!vG<6leb_le!sF>tb_!|i/!v03list01I!tO'9micromega:ZM!s1';!s{%!uj$!~v4!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'!x=,!su35eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op205!spE1K!urA!sF=6option!tZK3!vCF5!wn<8B!sJ&C!z_@CZ!sT$Checker_sound!sXA=!sX0C!zS<4find".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition STP_A (t : tree_id) : Z := match t with TL => Z_STATIC_LTREE | TD => Z_STATIC_DTREE | TB => 0 end.
Definition XP_A (t : tree_id) : Z := match t with TL => Z_EXTRA_LBITS | TD => Z_EXTRA_DBITS | TB => Z_EXTRA_BLBITS end.
Definition SDA_A (t : tree_id) : Z := match t with TL => 0xc8820 | TD => 0xc8860 | TB => 0xc88a0 end.
Definition sdA_cells (t : tree_id) : list cell :=
  [C8 (wz (STP_A t)); C8 (wz (XP_A t)); C4 (wz (sd_extra_base t)); C4 (wz (sd_elems t)); C4 (wz (sd_max_length t));
   CB 4 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]].

Lemma SDA_A_range : forall t, 0xc8820 <= SDA_A t <= 0xc88a0. Proof. destruct t; cbn [SDA_A]; lia. Qed.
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

Lemma client_static_sdesc : forall t x, SDA_A t <= x < SDA_A t + 32 -> client_static x /\ ~ (0xcd330 <= x < 0xce6b0).
Proof.
  intros t x Hx. pose proof (SDA_A_range t) as R. assert (C : 0xc8820 <= x < 0xc8840 \/ 0xc8860 <= x < 0xc8880 \/ 0xc88a0 <= x < 0xc88c0) by (destruct t; cbn [SDA_A] in Hx; lia).
  split; [| lia]. split.
  - exists 0xc86e0, 0xc88e0. split; [left; reflexivity| lia].
  - intros (lo & hi & Hin & Hlh). unfold RT_STATIC in Hin.
    repeat (destruct Hin as [E|Hin]; [injection E as <- <-; lia|]). destruct Hin.
Qed.

Lemma static_ltree_dl_range : forall n, 0 <= n < 288 -> 0 <= arr_get static_ltree_dl n < 16.
Proof. ltac2:(KReplay.run1z (kr_t_Z_trbtA_mid ()) [] "##<\p%1p'2g0000S10g000NS11g000iS12g001ES13f0O!s2$cS14f0g002?S15g002]S16Q!s%-g003B!s1,gS17O1O1S18O1!s$/S19O2!s{$4LQ!tG$5nS1:g006LS1;Q13g006iS1<!sD%8FS1=f0O3S1>!s]$:1S1?Q1>Q15!tK'!t1&S1@O2O2i201ipB0120S1AQ19g00:Ng00:hS1Bg00;HS1CO2S1Dg00;hS1EQ!s>$<BQ10Q1Ag00<^Q19O1O3Q1CO3df1f0O5Q!sO$Q1Af1O1!s?$!s5$BQ11!sA':!sP$2!sC&!s=&f!s6%S1F!s6&!sc%S1GO2pB1!wH$H!sT$G!sG&0!sG$O2!s},2f1!s}&S1I!s[%Q1I!t1,!tw%Q1F!sy'g00>9!t\%f1n20010!s#$12!s-%0i212b2!vF$1i222b1!s2$2!uJ'HpB1121!s+$2f0Q!wb$Q!w]$Q1=f3O3S1JO2S1KQ1?Q1JQ1@O2S1Lf1!uq-Q1K!tg&!s4%L!uO+!sG+!s}14O3S1M!v`+!sI%?Q1M!t,$!vv,2!s\05O3S1NO2Q14Q1N!sQ$O!u&$!t176!tO%!t-1!sC'7O3!t8/0!s%$!tz,!xM02!w\%!x1'OQ12!sF'!sU'!w}/P!w}'PQ12f3f2!wq/Z!wqA31m!wd$3i241n!s1$4!tl'O!wi$3!s+$4f0!ub09O3S1Qf2!t}$!s@$QO2!uM4?!uM04!uM1RQ14!uM1?!uM0S!uM'SQ14!uM2?:!uM?!uH%!uC1R!uC3!u@';O3S1TQ1@f3!ts$Q!s3$!uC$g00?Zg00@:S1UO1g00@fQ!s0&AFQ10f1O2g00AdQ10!s<$BBS1Vg00BfS1W!s;'CQS1Xg00D0S1YQ1Yg00DPS1Zg00E0S1[Q!sQ&Q1XQ!sG$Q!sB%TS1\!tT%F?!t{$7O2S1]g00Fbg00GIS1^!s>$@O2O4g00GlS1_O7S1`g00HLS1aQ1YO1Q1V!t17Q!tH9Q!tC$Q!t%&3!uW$HnQ1]O4Q!t+%bQ!t#&g00IU!sj9bQ1`O7O8O8g00J9!sK,Z!sw$J[f0f2Q1D!xi%g00KMf0f2!xk&dg00L9!tO%f1O3O4i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#4$$8!so$!xc$!xF$2!s|%2!~N+!tF%4f2!~?&!y}%!s++128!yG/=O3f1f3O3i297__arith!tD$9i2:1Y!s1$:i2;2H0!s2$;i2<1X!s1$<!s7%!td$:!s+$<!{-%!{+0!s/&!sX1212<i2=1H!s]$=!{C%o").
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

(* SPDX-License-Identifier: MIT *)
(** * BtExports — re-exports of proved [build_tree] facts in the exact
      shapes the emitter side consumes.

    (1) blcount support round-trips a build (the TK_D and
    TK_BL builds take entry support as a premise, so the TK_L build's output
    must supply it).  (2) pointwise [tr_dl] non-negativity survives a build
    (LdDynV's HLnn/HDnn quantify ALL indices, not just the live range);
    [KraftDlNn] has every per-write step, this file adds the loop walks. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  BtWin BtCensus2 BtCensus4 BtCensus5 BtPass1 BtItem6 BtItem6b BuildTree
  HuffGenCodes KraftAdjust KraftDlNn BtLive.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_BtExports () := "I47Corelib4Init9Datatypes3nat00C47Corelib4Init9Datatypes7nat_indI47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4Tree00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zarrI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4prod00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees7bt_initK47Corelib4Init9Datatypes4prod01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9KraftDlNn4DlNnK47Corelib4Init9Datatypes3nat01C47Corelib4Init5Logic7f_equalC47Corelib4Init5Logic6eq_indK47Corelib4Init9Datatypes3nat02C56Stdlib6ZArith6BinInt1Z3lebI47Corelib4Init9Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees6t_freqK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees8t_setlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zsetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9KraftDlNn;DlNn_setlen".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** (1) blcount support at the output *)

Theorem build_tree_blc0 :
  forall k s t0 hp0 dep0 hlen0 maxc0 t1 hp1 dep1 hlen1 maxc1 ol1 sl1 stf,
  3 <= sd_elems k <= L_CODES ->
  1 <= sd_max_length k <= 15 ->
  4 * (hlen1 - 1) < 2 ^ sd_max_length k ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount s b = 0) ->
  bt_init (Z.to_nat L_CODES + 2) 0 (sd_elems k) (ts_trees s k) (ts_heap s)
          (ts_depth s) 0 (-1) = (t0, hp0, dep0, hlen0, maxc0) ->
  bt_force2 3%nat (sd_stree k) t0 hp0 dep0 hlen0 maxc0
            (ts_optlen s) (ts_statlen s)
    = (t1, hp1, dep1, hlen1, maxc1, ol1, sl1) ->
  bt_loop (Z.to_nat HEAP_SIZE)
          {| b_tree := t1;
             b_heap := bt_heapify (Z.to_nat HEAP_SIZE) t1 dep1 hp1 hlen1
                                  (hlen1 / 2);
             b_dep := dep1; b_hlen := hlen1; b_hmax := HEAP_SIZE;
             b_node := sd_elems k |}
    = Some stf ->
  forall b, b < 1 \/ sd_max_length k < b ->
  ts_blcount (build_tree k s) b = 0.
Proof.
  intros k s t0 hp0 dep0 hlen0 maxc0 t1 hp1 dep1 hlen1 maxc1 ol1 sl1 stf
         Hel HM HK Hbl0 E0 E2 Eloop b Hb.
  destruct (build_tree_parked k s t0 hp0 dep0 hlen0 maxc0
              t1 hp1 dep1 hlen1 maxc1 ol1 sl1
              (bt_heapify (Z.to_nat HEAP_SIZE) t1 dep1 hp1 hlen1 (hlen1 / 2))
              stf Hel E0 E2 eq_refl Eloop)
    as [Hpk [Hout1 [Hsz [Hcen Hfr0]]]].
  set (hp3 := zset (b_heap stf) (b_hmax stf - 1) (b_heap stf 1)) in *.
  set (hmaxf := b_hmax stf - 1) in *.
  set (ndf := b_node stf) in *.
  set (M := sd_max_length k) in *.
  pose proof (bp_hmax _ _ _ _ _ _ _ Hpk) as Hhm.
  assert (Hmf0 : 0 <= hmaxf)
    by (unfold HEAP_SIZE in Hhm; unfold L_CODES in Hsz; lia).
  destruct (gen_bitlen_out k (s1_of k maxc1 stf ol1 sl1 s) (sd_elems k) maxc1
              M t1 (b_tree stf) hp3 hmaxf ndf hlen1
              Hpk HM Hmf0 eq_refl
              (s1_heap k maxc1 stf ol1 sl1 s)
              (s1_heapmax k maxc1 stf ol1 sl1 s)
              (s1_trees k maxc1 stf ol1 sl1 s)
              (s1_maxcode k maxc1 stf ol1 sl1 s)
              ltac:(intros b' Hb'; rewrite s1_blcount; apply Hbl0; exact Hb')
              Hcen ltac:(lia) HK)
    as [G1 [G2 [G3 [G4 [G5 G6]]]]].
  unfold build_tree. cbv zeta.
  rewrite E0. cbv beta match.
  rewrite E2. cbv beta match.
  rewrite Eloop. cbv beta match.
  fold (s1_of k maxc1 stf ol1 sl1 s).
  set (s2 := gen_bitlen k (s1_of k maxc1 stf ol1 sl1 s)) in *.
  rewrite blc_settree.
  apply G3. exact Hb.
Qed.


(** ** (2) [tr_dl] non-negativity survives a build

    [KraftDlNn] proves every per-write step; these are the loop walks it
    declined to claim, plus the [build_tree]-level composition. *)

Lemma DlNn_bt_init : forall fuel n elems t hp dep hlen maxc
                            t' hp' dep' hlen' maxc',
  bt_init fuel n elems t hp dep hlen maxc = (t', hp', dep', hlen', maxc') ->
  DlNn t -> DlNn t'.
Proof.
  ltac2:(KReplay.run1 (kr_t_BtExports ()) [] "p%1p'2g0000S10g000OQ10g0010S11Q11g001NS12g002iS13Q13Q11Q11Q12Q13Q13Q11Q11g004AS14g004[S15Q15Q15Q15Q12Q13O2S16Q13O2S17Q11O2S18Q11O2S19g005;S1:f<f;f:f9f8f7f6f5O8g006WS1;Q18Q11Q1;Q17Q11Q1;Q16Q13Q1;Q12Q13f4f3O4f2O4f1O4f0O4S1<O3g0077S1=f:O1Q1=f6O1pB1000pB1000i205maxc'pB1120i215hlen'pB1121i224dep'pB1122i233hp'pB1123i242t'pB1124i254maxcpB1125i264hlenpB1126i273deppB1127i282hppB1128i291tpB1129i2:5elemspB112:i2;1npB112;S1>i2<4fuelpB012<Q11Q11Q12Q13Q13Q11Q11Q12Q13Q13Q11Q11Q14Q19Q1:g008Tf;f:f9f8f7f6f5O8Q1<O3Q1=f:O1g0093S1?Q19Q11Q19Q15Q18Q11Q11f0f0i2=1pi2>1zn200112=00012012=12>i2?1epB012?S1@Q1;Q18Q11Q1;Q17Q11Q1;Q16Q13Q1;Q12Q13f;f:O4f9O4f8O4f7O4S1AQ1;Q18Q11Q1;Q17Q11Q1;Q16Q13Q1;Q12Q13f6f5O4f4O4f3O4f2O4f1O6Q14Q11f7f2O3Q1?Q19Q11Q19Q15Q18Q11Q11f0Q15Q17Q11Q11f1f0n200112=00012012=12>n200112=00012012=12>pB012?S1BQ1;Q18Q11Q1;Q17Q11Q1;Q16Q13Q1;Q12Q13f<f;O4f:O4f9O4f8O4S1CQ1;Q18Q11Q1;Q17Q11Q1;Q16Q13Q1;Q12Q13f7f6O4f5O4f4O4f3O4S1Df2O6Q14Q11f9f4O3S1EQ1?Q19Q13Q19Q15Q18Q11Q13f0Q15Q17Q11Q13f1Q15Q16Q13Q13f1f0n200112=00012012=12>n200112=00012012=12>n200112=00012012=12>pB012?S1FQ1;Q18Q11Q1;Q17Q11Q1;Q16Q13Q1;Q12Q13f=f<O4f;O4f:O4f9O4S1GQ1;Q18Q11Q1;Q17Q11Q1;Q16Q13Q1;Q12Q13f8f7O4f6O4f5O4f4O4S1Hf3O6Q14Q13f;f6O3Q1?Q19Q13Q19Q15Q18Q11Q13f0Q15Q17Q11Q13f1Q15Q16Q13Q13f1Q15Q12Q13Q13f1f0n200112=00012012912>n200112=00012012=12>n200112=00012012=12>n200112=00012012=12>pB012?S1IQ1;Q18Q11Q1;Q17Q11Q1;Q16Q13Q1;Q12Q13f>f=O4f<O4f;O4f:O4S1JQ1;Q18Q11Q1;Q17Q11Q1;Q16Q13Q1;Q12Q13f9f8O4f7O4f6O4f5O4S1Kf4O6Q14Q13f=f8O3S1LQ1?Q19Q12Q19Q15Q18Q11Q12f0Q15Q17Q11Q12f1Q15Q16Q13Q12f1Q15Q12Q13Q12f1f1n200112=00012012912>n200112=00012012=12>n200112=00012012=12>n200112=00012012=12>pB012?S1MQ1;Q18Q11Q1;Q17Q11Q1;Q16Q13Q1;Q12Q13f?f>O4f=O4f<O4f;O4S1NQ1;Q18Q11Q1;Q17Q11Q1;Q16Q13Q1;Q12Q13f:f9O4f8O4f7O4f6O4S1Of5O6Q14Q12f?f:O3Q14Q12f@f;O3g009PS1PQ12fAQ12Q14Q13fAf<O3S1QQ1QQ14Q11fAf<O3S1RQ1RQ1=f4O1pB1000pB1000pB1000pB1000pB0124Q14Q13f@f;O3S1SQ1SQ14Q11f@f;O3S1TQ1Tf:i2@3_H2pB012@i2A3_H1pB012Ai2B3_H0pB012Bi2C2_HpB012Cf<f0O6i2D1HpB012Df0O1i2E2H0pB212Ef0O1pB212Ef0O1pB212Ef0O1pB212Ef0O1pB212Ei2F2HtpB012FpB012DpB0120pB0121pB0122pB0123pB0124pB0125pB0126pB0127pB0128pB0129pB012:pB012;Q10Q1>Q11Q11Q12Q13Q13Q11Q11Q12Q13Q13Q11Q11Q14Q19Q1:g009lf=O1f;f:f9f8f7f6f5O8Q1<O3Q1=f:O1g00:Kf<f=O2g00:hS1UQ1UQ14Q19Q1UQ19f0Q1GQ1UQ19g00;HS1Vg00;eS1Wf=f?O2g00=@S1XO2S1YQ1:fAg00=^S1Zf?g00>;S1[g00>YS1\O1O2S1]f>g00?>S1^f=f?Q1XO3f<f;f:f9O8Q1:fAQ1]f>f=g00@[S1_f<Q1Zf:Q1[Q1\O1O2S1`f?O3Q1_f;f?Q1XO3Q1`f?O8n0100000020000n0100000020001Q1HO3Q1=f9O1pB112Df0Q14Q19Q1CQ1DO3Q1?Q19Q11Q1@Q1GQ1Hf0O6Q1EQ1?Q19Q11Q1BQ1JQ1Kf1O6Q14Q11f;f6O3Q1?Q19Q13Q1FQ1NQ1Of2O6Q1LQ1?Q19Q13Q1IQ1;Q18Q11Q1;Q17Q11Q1;Q16Q13Q1;Q12Q13f@f?O4f>O4f=O4f<O4Q1Af3O6Q14Q13f?f:O3Q1?Q19Q12Q1MQ1;Q18Q11Q1;Q17Q11Q1;Q16Q13Q1;Q12Q13fAf@O4f?O4f>O4f=O4Q1Cf4O6Q14Q12fAf<O3Q14Q12fBf=O3Q1PQ12fCQ12Q14Q13fCf>O3S1aQ1aQ14Q11fCf>O3S1bQ1bQ1=f4O1pB1000pB1000pB1000pB1000pB0124Q14Q13fBf=O3S1cQ1cQ14Q11fBf=O3S1dQ1df<pB012@pB012ApB012BpB012Cf>f0O6pB012Df0O1pB212Ef0O1pB212Ef0O1pB212Ef0O1pB212Ef0O1pB212EpB012DQ14Q19Q1UQ19Q1VQ1Wf<f>O2Q1XO2Q1:f@Q1Zf>Q1[Q1\O1O2S1ef=Q1^f<f>Q1XO3f;f:f9f8O8Q1:f@Q1ef=f<Q1_f;Q1Zf9Q1[Q1\O1O2S1ff>O3Q1_f:f>Q1XO3Q1ff>O8n0100000020000Q1DO3Q1YQ1UQ1UQ14Q19Q1UQ19f0Q1:fCQ1ZfAQ1[Q1\O1O2S1gf@Q1^f?fAQ1XO3S1hf>f=f<f;O8Q1:fCQ1gf@f?Q1_f>Q1Zf<Q1[Q1\O1O2S1ifAO3S1jQ1_f=fAQ1XO3S1kQ1ifAO8n0100000020000Q1OO3Q1=f;O1pB112Df0Q14Q19Q1:fBQ1Zf@Q1[Q1\O1O2S1lf?Q1^f>f@Q1XO3f=f<f;f:O8Q1KO3fBQ1gf@Q1hf>f=f<f;f:f9f8f7f6f0g00B3f?fAQ1Xf4O4O>pB012DQ14Q19Q1:fBQ1lf?f>Q1_f=Q1Zf;Q1[Q1\O1O2S1mf@O3Q1_f<f@Q1XO3Q1mf@O8Q1KO3fBQ1gf@f?Q1jQ1kQ1ifAf:f9f8f7f6f0f4O>pB012Di2G1bn0112G01020101f1O1pB212GpB012Dn0112G01020101f2O1pB212GpB012FpB012DpB0120pB0121pB0122pB0123pB0124pB0125pB0126pB0127pB0128pB0129pB012:pB012;i2H2IHpB012Hi2I1fpB012If0O4pB012<o").
Qed.

Lemma DlNn_bt_force2 : forall fuel stree t hp dep hlen maxc ol sl
                              t' hp' dep' hlen' maxc' ol' sl',
  bt_force2 fuel stree t hp dep hlen maxc ol sl
    = (t', hp', dep', hlen', maxc', ol', sl') ->
  DlNn t -> DlNn t'.
Proof.
  induction fuel as [|f IH];
    intros stree t hp dep hlen maxc ol sl t' hp' dep' hlen' maxc' ol' sl'
           H Ht;
    cbn [bt_force2] in H.
  - injection H as <- _ _ _ _ _ _. exact Ht.
  - destruct (Z.leb 2 hlen); [injection H as <- _ _ _ _ _ _; exact Ht|].
    cbv zeta in H.
    refine (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H _).
    apply DlNn_setfreq. exact Ht.
Qed.

Lemma DlNn_bt_step : forall st r,
  bt_step st = r ->
  DlNn (b_tree st) ->
  match r with
  | BtCont st' => DlNn (b_tree st')
  | BtDone st' => DlNn (b_tree st')
  end.
Proof.
  intros st r H Ht.
  unfold bt_step in H. cbv zeta in H.
  destruct (Z.leb 2 (b_hlen st - 1)); subst r; cbn [b_tree];
    apply DlNn_setdad, DlNn_setdad, DlNn_setfreq; exact Ht.
Qed.

Lemma DlNn_bt_loop : forall fuel st stf,
  bt_loop fuel st = Some stf ->
  DlNn (b_tree st) -> DlNn (b_tree stf).
Proof.
  induction fuel as [|f IH]; intros st stf H Ht; cbn [bt_loop] in H;
    [discriminate H|].
  destruct (bt_step st) as [st'|st'] eqn:Hs.
  - apply (IH st' stf H).
    exact (DlNn_bt_step st (BtCont st') Hs Ht).
  - injection H as <-.
    exact (DlNn_bt_step st (BtDone st') Hs Ht).
Qed.

Lemma DlNn_gb_pass1 : forall fuel k hp maxc maxlen base extra stree h t blc
                             ol sl ov t' blc' ol' sl' ov',
  gb_pass1 fuel k hp maxc maxlen base extra stree h t blc ol sl ov
    = (t', blc', ol', sl', ov') ->
  DlNn t -> DlNn t'.
Proof.
  induction fuel as [|f IH];
    intros k hp maxc maxlen base extra stree h t blc ol sl ov
           t' blc' ol' sl' ov' H Ht;
    cbn [gb_pass1] in H.
  - injection H as <- _ _ _ _. exact Ht.
  - destruct (Z.leb HEAP_SIZE h); [injection H as <- _ _ _ _; exact Ht|].
    cbv zeta in H.
    destruct (Z.ltb maxc (hp h)).
    + refine (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H _).
      apply DlNn_setlen. exact Ht.
    + refine (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H _).
      apply DlNn_setlen. exact Ht.
Qed.

Lemma DlNn_gb_pass2 : forall fuel hp maxc t blc bits n h ol t' ol',
  gb_pass2 fuel hp maxc t blc bits n h ol = (t', ol') ->
  DlNn t -> DlNn t'.
Proof.
  induction fuel as [|f IH]; intros hp maxc t blc bits n h ol t' ol' H Ht;
    cbn [gb_pass2] in H.
  - injection H as <- _. exact Ht.
  - destruct (Z.eqb n 0).
    + destruct (Z.leb bits 1); [injection H as <- _; exact Ht|].
      exact (IH _ _ _ _ _ _ _ _ _ _ H Ht).
    + cbv zeta in H.
      destruct (Z.ltb maxc (hp (h - 1)));
        [exact (IH _ _ _ _ _ _ _ _ _ _ H Ht)|].
      destruct (Z.eqb (t_len t (hp (h - 1))) bits);
        [exact (IH _ _ _ _ _ _ _ _ _ _ H Ht)|].
      refine (IH _ _ _ _ _ _ _ _ _ _ H _).
      apply DlNn_setlen. exact Ht.
Qed.

Lemma DlNn_gc_assign : forall fuel n maxc t nc,
  DlNn t -> DlNn (gc_assign fuel n maxc t nc).
Proof.
  induction fuel as [|f IH]; intros n maxc t nc Ht; cbn [gc_assign];
    [exact Ht|].
  destruct (Z.ltb maxc n); [exact Ht|].
  cbv zeta.
  destruct (Z.eqb (t_len t n) 0); [exact (IH _ _ _ _ Ht)|].
  apply IH. apply DlNn_setcode. exact Ht.
Qed.

Lemma DlNn_gen_bitlen : forall k s,
  DlNn (ts_trees s k) -> DlNn (ts_trees (gen_bitlen k s) k).
Proof.
  intros k s Ht. unfold gen_bitlen.
  destruct (gb_pass1 (Z.to_nat HEAP_SIZE + 1) k (ts_heap s)
              (ts_maxcode s k) (sd_max_length k) (sd_extra_base k)
              (sd_extra k) (sd_stree k) (ts_heapmax s + 1)
              (t_setlen (ts_trees s k) (ts_heap s (ts_heapmax s)) 0)
              (arr_zero (Z.to_nat MAX_BITS + 1) 0 (ts_blcount s))
              (ts_optlen s) (ts_statlen s) 0)
    as [[[[t2 blc1] ol1] sl1] ov] eqn:HP1.
  assert (Ht2 : DlNn t2).
  { refine (DlNn_gb_pass1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP1 _).
    apply DlNn_setlen. exact Ht. }
  destruct (Z.eqb ov 0).
  - cbn [ts_trees set_statlen set_optlen set_blcount].
    rewrite set_tree_same. exact Ht2.
  - destruct (gb_pass2 (2 * Z.to_nat HEAP_SIZE + Z.to_nat MAX_BITS + 4)
                (ts_heap s) (ts_maxcode s k) t2
                (gb_adjust (Z.to_nat ov + 1) (sd_max_length k) blc1 ov)
                (sd_max_length k)
                (gb_adjust (Z.to_nat ov + 1) (sd_max_length k) blc1 ov
                   (sd_max_length k))
                HEAP_SIZE ol1) as [t3 ol2] eqn:HP2.
    cbn [ts_trees set_statlen set_optlen set_blcount].
    rewrite set_tree_same.
    exact (DlNn_gb_pass2 _ _ _ _ _ _ _ _ _ _ _ HP2 Ht2).
Qed.

(** Fact (2), in the emitter side's spelling. *)
Theorem build_tree_len_nonneg : forall k s,
  (forall i, 0 <= t_len (ts_trees s k) i) ->
  forall i, 0 <= t_len (ts_trees (build_tree k s) k) i.
Proof.
  intros k s Ht.
  assert (Hd : DlNn (ts_trees s k)) by exact Ht.
  unfold build_tree. cbv zeta.
  destruct (bt_init (Z.to_nat L_CODES + 2) 0 (sd_elems k) (ts_trees s k)
              (ts_heap s) (ts_depth s) 0 (-1))
    as [[[[t0 hp0] dep0] hlen0] maxc0] eqn:E0.
  assert (H0 : DlNn t0)
    by exact (DlNn_bt_init _ _ _ _ _ _ _ _ _ _ _ _ _ E0 Hd).
  destruct (bt_force2 3%nat (sd_stree k) t0 hp0 dep0 hlen0 maxc0
              (ts_optlen s) (ts_statlen s))
    as [[[[[[t1 hp1] dep1] hlen1] maxc1] ol1] sl1] eqn:E2.
  assert (H1 : DlNn t1)
    by exact (DlNn_bt_force2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E2 H0).
  destruct (bt_loop (Z.to_nat HEAP_SIZE)
              {| b_tree := t1;
                 b_heap := bt_heapify (Z.to_nat HEAP_SIZE) t1 dep1 hp1 hlen1
                             (hlen1 / 2);
                 b_dep := dep1; b_hlen := hlen1; b_hmax := HEAP_SIZE;
                 b_node := sd_elems k |}) as [stf|] eqn:Eloop; [|exact Ht].
  assert (Hf : DlNn (b_tree stf))
    by exact (DlNn_bt_loop _ _ _ Eloop H1).
  fold (s1_of k maxc1 stf ol1 sl1 s).
  rewrite set_tree_same.
  intro i. rewrite gen_codes_len.
  refine (DlNn_gen_bitlen k (s1_of k maxc1 stf ol1 sl1 s) _ i).
  rewrite s1_trees. exact Hf.
Qed.

Print Assumptions build_tree_blc0.
Print Assumptions build_tree_len_nonneg.

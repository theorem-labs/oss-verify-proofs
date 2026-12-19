(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/ClsW/Lib/Frame.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 11 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

(* Modified by Theorem Labs, 2026-12. Derive memory transport from the shared frame rule. *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.Contracts.Framework Require Protected.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Frame () := "I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3ivlC47Corelib4Init9Datatypes8list_indI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame=disjoint_fromI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame7outsideI47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4list02I47Corelib4Init5Logic2or00C47Corelib4Init5Logic3notK47Corelib4Init5Logic3and01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr03K47Corelib7Numbers7BinNums8positive01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula07C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2eq00C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic5False00K47Corelib4Init9Datatypes4prod01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition mkR (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) : bvmap 5 word :=
  TNode
    (TNode (TNode (TNode (TNode (TNode TEmpty (Some x31) TEmpty) (Some x15) TEmpty) (Some x7) (TNode TEmpty (Some x23) TEmpty)) (Some x3) (TNode (TNode TEmpty (Some x19) TEmpty) (Some x11) (TNode TEmpty (Some x27) TEmpty)))
       (Some x1) (TNode (TNode (TNode TEmpty (Some x17) TEmpty) (Some x9) (TNode TEmpty (Some x25) TEmpty)) (Some x5) (TNode (TNode TEmpty (Some x21) TEmpty) (Some x13) (TNode TEmpty (Some x29) TEmpty))))
    None
    (TNode (TNode (TNode (TNode TEmpty (Some x16) TEmpty) (Some x8) (TNode TEmpty (Some x24) TEmpty)) (Some x4) (TNode (TNode TEmpty (Some x20) TEmpty) (Some x12) (TNode TEmpty (Some x28) TEmpty))) (Some x2)
       (TNode (TNode (TNode TEmpty (Some x18) TEmpty) (Some x10) (TNode TEmpty (Some x26) TEmpty)) (Some x6) (TNode (TNode TEmpty (Some x22) TEmpty) (Some x14) (TNode TEmpty (Some x30) TEmpty)))).

Definition ivl := (Z * Z)%type.

Fixpoint outside (W : list ivl) (x : Z) : Prop :=
  match W with
  | [] => True
  | (lo, hi) :: W' => ~ (lo <= x < hi)%Z /\ outside W' x
  end.

Fixpoint inside (W : list ivl) (a : Z) (n : Z) : Prop :=
  match W with
  | [] => False
  | (lo, hi) :: W' => (lo <= a /\ a + n <= hi)%Z \/ inside W' a n
  end.

Fixpoint disjoint_from (W : list ivl) (a : Z) (n : Z) : Prop :=
  match W with
  | [] => True
  | (lo, hi) :: W' => (a + n <= lo \/ hi <= a)%Z /\ disjoint_from W' a n
  end.

Lemma inside_not_outside : forall W a n x, inside W a n -> (a <= x < a + n)%Z -> ~ outside W x.
Proof.
  induction W as [|[lo hi] W IH]; cbn; intros a n x Hin Hx; [tauto|].
  intros [H1 H2]. destruct Hin as [Hin|Hin]; [lia|]. exact (IH _ _ _ Hin Hx H2).
Qed.

Lemma disjoint_outside : forall W a n x, disjoint_from W a n -> (a <= x < a + n)%Z -> outside W x.
Proof.
  ltac2:(KReplay.run1 (kr_t_Frame ()) [] "p%1p'2g0000S10g000PS11O1g001dQ11Q10Q11O1g002FS12Q12Q12g002dS13f3f2f1O3g004BS14g004]S15f3f1O2S16g0059S17f1g005US18f3f2O2O2O2S19g0062S1:f5f2O2pB1000pB1000i201xpB1120i211npB1121i221apB1122S1;i231WpB0123Q12Q12Q12g007JQ19g007fi242HxpB0124i252HdpB0125pB0120pB0121pB0122Q12Q12Q12Q13g008BS1<Q11O1f2f1O3Q19Q1:Q1<Q11O1f2O2pB1000pB1000pB1120pB1121pB1122eQ11g008bQ12Q12Q10Q11O1Q1;Q12Q12Q12Q13g009BS1=Q11f5f4O3f2f1O3Q19Q1:Q1=Q11f7f6O3f2O2pB1000pB1000pB1120pB1121pB1122pB1000i261lpB1126f0Q12Q12Q10Q11O1Q1;Q12Q12Q12Q14g009bS1>Q15Q18f2f1O2f6O2Q15f5f2O2O2Q13f4f2f1O3O2Q19Q14Q1>Q15Q18f4f3O2f8O2Q15f7f4O2O2Q13f6f4f3O3Q14g00:<S1?Q14Q15f9f3O2Q17f3f8O2O2O1Q1:f7f3O2O2f1Q1>Q15Q18f6f5O2f:O2Q15f9f6O2O2Q13f9f7f6O3g00:UQ1?Q14Q15f<f6O2Q17f6f;O2O2O1Q1:f:f6O2Q12Q12Q12Q12Q12Q1=g00;0S1@g00;\S1Ag00<HS1BQ12g00=1S1CQ12g00=ZS1DQ1DQ1Dg00>9S1EO1O1S1FO1S1GO2Q1BQ12Q1CQ12Q1FO2S1HQ1CQ12Q1DQ1EO1O2O3O3g00>XS1IO2Q1=Q1@Q1AQ1BQ12Q1CQ12Q1DQ1GO1O2Q1BQ12Q1HQ1CQ12Q1EO2O3O3Q1IO2Q1<Q1@O1O3O3Q10Q1@O1g00?DS1JQ12Q1JQ12g00?bS1KQ12f4O2f2g00@@S1LQ12O1O4f1Q1JQ12Q1KQ12f5O2f3Q1LQ12O1O4O4g00@^Q12O1g00A<S1Mg00A`S1NQ12O1g00BKS1Og00BjS1PQ1Pg00CJS1Qg00CjS1RQ1NQ12O1Q1OQ1PQ1PQ1Qg00DNS1SQ1NQ12O1Q1OQ1PQ1PQ1Qg00E2S1TQ12g00E]S1UQ12g00F@S1VQ1Vg00FeS1WO1O1O2S1Xg00GJS1YQ1UQ12Q1VQ1WO1O2S1ZO4g00H1S1[O7Q1SQ1NQ12O1Q1OQ1PQ1PQ1QQ1TQ12Q1Zg00HQS1\g00I8Q12Q1XQ1UQ12g00I[S1]Q1VQ1WO1O1O2O3S1^O4Q1[O7O7g00J@S1_Q1PO1Q1MQ1NQ12O1Q1OQ1PQ1PQ1Qg00JbQ1NQ12O1Q1OQ1PQ1PQ1QQ1SQ1NQ12O1Q1OQ1PQ1PQ1QQ1TQ12Q1^Q1YQ1UQ12Q1WO2S1`O4Q1[O7Q1SQ1NQ12O1Q1OQ1PQ1PQ1QQ1TQ12Q1UQ12Q1]Q1WO1O2S1aQ1YQ1XO4Q1[O7O7Q1_Q1PO1g00KFQ1NQ12O1Q1OQ1PQ1PQ1QQ1RQ1NQ12O1Q1OQ1PQ1PQ1QQ1SQ1NQ12O1Q1OQ1PQ1PQ1QQ1TQ12Q1`Q1YQ1ZO4Q1[O7Q1SQ1NQ12O1Q1OQ1PQ1PQ1QQ1TQ12Q1ZQ1\Q1aO4Q1[O7O7O6O8O8g00KjQ1NQ12O1Q1QO2g00LLf0f2g00M>g00MXS1bg00N8S1cO2g00NXQ1bg00O2f0f2O2Q1cO3dg00O^Q12g00P=f1O3O4i274__ffpB2127i288__varmappB2128i295__witpB2129i2:4__x1pB012:i2;4__x2pB012;i2<4__x3pB012<i2=4__x4pB012=i2>4__x5pB012>Q12Q12Q12Q12Q12Q14Q16Q17f1Q18f3f4O2O2O2Q1>Q15Q18f4f5O2f1O2Q15f3f4O2O2Q14Q15f2f3O2Q17f3f4O2O2g00P[pB1000pB1000pB1000pB112:pB112;pB112<pB112=pB112>f0f8f9f<f7f=f5f2O7i2?7__arithpB212?f9f8f7f6f0f4O5O4i2@2H2pB012@i2A2H1pB012Af1f0O2n2001000000121000000pB0124pB0125pB0120pB0121pB0122Q12Q12Q12Q13Q1=Q11g00Q8S1dQ12Q12f6f5O4f4O3f2f1O3Q19Q1:Q1=Q11Q1dQ12Q12f8f7O4f6O3f2O2pB1000pB1000pB1120pB1121pB1122ei2B2IHpB012BpB0123i2C2hipB012Ci2D2lopB012Df1f0O2i2E1pi2F1zn200112E01012112F12FpB0122f0O5pB0123o").
Qed.

Section WithSegs.
Variable segs : list Segment.

Definition munch (W : list ivl) (m m' : word -> option byte) : Prop :=
  forall x : word, outside W (bv_unsigned x) -> m' x = m x.
Definition wmono (m m' : word -> option byte) : Prop :=
  forall x : word, wview segs m x <> None -> wview segs m' x <> None.

Lemma munch_refl : forall W m, munch W m m. Proof. intros W m x _; reflexivity. Qed.
Lemma wmono_refl : forall m, wmono m m. Proof. intros m x H; exact H. Qed.
Lemma wmono_trans : forall m1 m2 m3, wmono m1 m2 -> wmono m2 m3 -> wmono m1 m3.
Proof. intros m1 m2 m3 H1 H2 x Hx. apply H2, H1, Hx. Qed.
Lemma munch_trans : forall W m1 m2 m3, munch W m1 m2 -> munch W m2 m3 -> munch W m1 m3.
Proof. intros W. exact (Protected.chain (outside W)). Qed.

Definition sub_fp (W W' : list ivl) : Prop := forall x, outside W' x -> outside W x.
Lemma munch_weaken : forall W W' m m', sub_fp W W' -> munch W m m' -> munch W' m m'.
Proof. intros W W'. exact (Protected.restrict (outside W) (outside W')). Qed.

Lemma munch_write : forall W m0 m a bs,
  munch W m0 m -> (0 <= a)%Z -> (a + Z.of_nat (length bs) <= 2^64)%Z ->
  inside W a (Z.of_nat (length bs)) ->
  munch W m0 (write_to_mem m (wa a) bs).
Proof. intros W m0 m a bs H Ha Hl Hin.
  exact (Protected.store (outside W) m0 m a bs H (fun x => inside_not_outside W a _ x Hin)
    (fun x => write_to_mem_spec bs m a x Ha Hl)). Qed.

Lemma wmono_write : forall m0 m a bs, wmono m0 m -> wmono m0 (write_to_mem m a bs).
Proof. intros m0 m a bs H x Hx. apply wview_write_mono. apply H, Hx. Qed.

Lemma bytes_at_transport : forall W m m' A bs,
  bytes_at segs m A bs -> munch W m m' -> disjoint_from W A (Z.of_nat (length bs)) ->
  bytes_at segs m' A bs.
Proof. intros W m m' A bs Bytes H D.
  exact (Protected.transport (seg_rom segs) (outside W) m m' A bs Bytes H
    (fun x => disjoint_outside W A _ x D)). Qed.

Lemma wr_at_transport : forall m m' A n, wr_at segs m A n -> wmono m m' -> wr_at segs m' A n.
Proof. intros m m' A n (Ha & Hn & H) Hw. split; [lia|]. split; [lia|]. intros i Hi. apply Hw, H, Hi. Qed.

Lemma rw_cells_transport : forall W m m' A cs,
  rw_cells segs m A cs -> munch W m m' -> wmono m m' ->
  disjoint_from W A (Z.of_nat (cells_size cs)) ->
  rw_cells segs m' A cs.
Proof.
  intros W m m' A cs [[Hwf Hb] Hw] Hm Hmono Hd. split; [split; [exact Hwf|]|].
  - eapply bytes_at_transport; eauto. rewrite cells_bytes_length by assumption. exact Hd.
  - eapply wr_at_transport; eauto.
Qed.

Lemma ro_cells_transport : forall W m m' A cs,
  ro_cells segs m A cs -> munch W m m' ->
  disjoint_from W A (Z.of_nat (cells_size cs)) ->
  ro_cells segs m' A cs.
Proof.
  intros W m m' A cs [Hwf Hb] Hm Hd. split; [exact Hwf|].
  eapply bytes_at_transport; eauto. rewrite cells_bytes_length by assumption. exact Hd.
Qed.

Definition stk (m : word -> option byte) (lo hi : Z) : Prop :=
  (0 <= lo)%Z /\ (hi <= 2^64)%Z /\
  forall a, (lo <= a < hi)%Z -> wview segs m (wa a) <> None /\ exists b, mrd segs m (wa a) = Some b.

Lemma stk_split : forall m lo mid hi, stk m lo hi -> (lo <= mid <= hi)%Z -> stk m lo mid /\ stk m mid hi.
Proof. exact (Protected.split_stack (seg_rom segs) (fun m x => wview segs m x <> None)). Qed.

Lemma stk_merge : forall m lo mid hi, stk m lo mid -> stk m mid hi -> (lo <= mid <= hi)%Z -> stk m lo hi.
Proof. exact (Protected.join_stack (seg_rom segs) (fun m x => wview segs m x <> None)). Qed.

Lemma stk_empty : forall m lo, (0 <= lo <= 2^64)%Z -> stk m lo lo.
Proof. intros. split; [lia|]. split; [lia|]. intros a Ha. lia. Qed.

Lemma stk_bytes : forall m lo hi, stk m lo hi -> (lo <= hi)%Z ->
  exists bs, length bs = Z.to_nat (hi - lo) /\ bytes_at segs m lo bs.
Proof. exact (Protected.bytes (seg_rom segs) (fun m x => wview segs m x <> None)). Qed.

Lemma stk_carve : forall m lo hi (n : nat),
  stk m lo hi -> (lo <= hi - Z.of_nat n)%Z ->
  stk m lo (hi - Z.of_nat n) /\ exists junk, rw_cells segs m (hi - Z.of_nat n) [CB n junk].
Proof.
  intros m lo hi n Hs Hle. pose proof Hs as (H1 & H2 & H).
  destruct (stk_split m lo (hi - Z.of_nat n) hi Hs ltac:(lia)) as [Hlo Hhi].
  split; [exact Hlo|].
  destruct (stk_bytes m (hi - Z.of_nat n) hi Hhi ltac:(lia)) as (bs & Hlen & Hb).
  exists bs. split.
  - split. { cbn. split; [lia|exact I]. }
    cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hb.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|].
    intros i Hi. apply H. lia.
Qed.

Lemma stk_of_rw_cells : forall m A cs,
  rw_cells segs m A cs -> stk m A (A + Z.of_nat (cells_size cs)).
Proof.
  intros m A cs [[Hwf (Ha & Hl & Hb)] (_ & _ & Hw)].
  rewrite cells_bytes_length in Hl, Hb by assumption.
  split; [lia|]. split; [lia|]. intros a Hr. split.
  - replace a with (A + (a - A))%Z by lia. apply Hw. lia.
  - replace a with (A + Z.of_nat (Z.to_nat (a - A)))%Z by lia. rewrite Hb by lia.
    destruct (nth_error (cells_bytes cs) (Z.to_nat (a - A))) eqn:E; [eexists; reflexivity|].
    apply nth_error_None in E. rewrite cells_bytes_length in E by assumption. lia.
Qed.

Lemma stk_release : forall m lo A cs,
  stk m lo A -> rw_cells segs m A cs -> (lo <= A)%Z ->
  stk m lo (A + Z.of_nat (cells_size cs)).
Proof.
  intros m lo A cs Hs Hc Hle. pose proof (rw_cells_bound segs m A cs Hc).
  eapply stk_merge; [exact Hs | apply stk_of_rw_cells; exact Hc | lia].
Qed.

Lemma stk_write : forall m lo hi a bs,
  stk m lo hi -> (0 <= a)%Z -> (a + Z.of_nat (length bs) <= 2^64)%Z -> stk (write_to_mem m (wa a) bs) lo hi.
Proof. intros m lo hi a bs Stack Lo Hi.
  exact (Protected.write (seg_rom segs) (fun m x => wview segs m x <> None) m lo hi a bs Stack Lo Hi
    (wview_write_mono segs m (wa a) bs) (fun x => write_to_mem_spec bs m a x Lo Hi)). Qed.

Lemma stk_transport : forall W m m' lo hi,
  stk m lo hi -> munch W m m' -> wmono m m' ->
  (forall x, (lo <= x < hi)%Z -> outside W x \/ exists b, m' (wa x) = Some b) ->
  stk m' lo hi.
Proof. intros W. exact (Protected.carry (seg_rom segs) (fun m x => wview segs m x <> None) (outside W)). Qed.

Lemma stk_transport_disjoint : forall W m m' lo hi,
  stk m lo hi -> munch W m m' -> wmono m m' -> disjoint_from W lo (hi - lo) -> stk m' lo hi.
Proof.
  intros. eapply stk_transport; eauto. intros x Hx. left. eapply disjoint_outside; eauto. lia.
Qed.

End WithSegs.

(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelArr — INTERFACE: array relations between the two models.

    S5 arrays are [parr] (length, default function, PositiveMap; a write past
    the length is dropped).  RT arrays are total closures [zarr = Z -> Z] and
    [ztbl = Z -> Code].  Every array conjunct of the state relations
    ([IRelDefl], [IRelInfl]) is one of the two relations below on an index
    range.  Each relation has a boolean checker for computed probes and
    differential checks, with its soundness lemma.

    Every proof imports this file; a change here changes every
    consumer. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Base.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_IRelArr () := "I47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes4bool00I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge7IRelArr4zallK47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge7IRelArr=zall_go_soundC56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z3subC46Stdlib9micromega;ZifyClasses;rew_iff_revC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3maxK47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega;ZifyClasses9and_morphC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses5mkrelK47Corelib4Init5Logic2eq01C46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC46Stdlib9micromega;ZifyClasses5mkappI47Corelib4Init9Datatypes3nat00C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00K47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K47Corelib7Numbers7BinNums8positive03K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr04K47Corelib7Numbers7BinNums8positive02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4find".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** S5's array agrees with RT's on [[lo, hi)]. *)
Definition arr_rel (a : arr) (z : Base.zarr) (lo hi : Z) : Prop :=
  forall i, lo <= i < hi -> arr_get a i = z i.

(** S5's packed code table agrees with RT's [Code] table on [[lo, hi)]:
    S5 stores [code_pack op bits val = op + 256 bits + 65536 val], which is
    RT's [code_enc]. *)
Definition tbl_rel (a : arr) (t : Base.ztbl) (lo hi : Z) : Prop :=
  forall i, lo <= i < hi -> arr_get a i = Base.code_enc (t i).

(** ** Checkers

    [zall lo hi p] tests [p] on every index of [[lo, hi)], carrying the index
    as a [Z] (a [seq]-of-[nat] version converts each index from unary and is
    quadratic in the window size). *)

Fixpoint zall_go (n : nat) (i : Z) (p : Z -> bool) : bool :=
  match n with
  | O => true
  | S n' => p i && zall_go n' (i + 1) p
  end.

Definition zall (lo hi : Z) (p : Z -> bool) : bool := zall_go (Z.to_nat (hi - lo)) lo p.

Lemma zall_go_sound : forall n i p, zall_go n i p = true -> forall j, i <= j < i + Z.of_nat n -> p j = true.
Proof.
  induction n as [|n IH]; intros i p H j Hj; [lia|].
  cbn [zall_go] in H. apply andb_prop in H as [H1 H2].
  destruct (Z.eq_dec j i) as [->|Hne]; [exact H1|].
  apply (IH (i + 1) p H2). lia.
Qed.

Lemma zall_sound : forall lo hi p, zall lo hi p = true -> forall j, lo <= j < hi -> p j = true.
Proof. ltac2:(KReplay.run1 (kr_t_IRelArr ()) [] "p%1p'2g0000S10Q10Q10g000NS11pB1000g000nS12Q11g001Hf2f1f0O3g002\S13O3Q10g003<S14g003WS15f4f0O2g0043S16f0f3O2O2g004Og005lS17g006LS18f4f5O2S19O1S1:f5f3f2f1g006iQ14Q15f5f1O2S1;Q16f1g007TS1<f5g0081S1=Q1:O1S1>O2S1?O2S1@O2Q14Q1;Q16f1Q1<f5g008QS1Ag008nS1BQ19O2S1CO2S1DO2S1EO2g009LQ1;Q1@Q1;Q1Eg00:5S1FQ1;O1g00:SQ10Q10Q16Q10f0i201xpB0120Q16Q10Q10Q1FQ16f1f0O2O1i211ypB0121pB0120f1f1g00;8S1GQ10f1O2Q1?Q1Dg00;RQ10Q10Q10Q10Q10Q10Q1<Q10f0pB0120Q10f0pB0120Q10f0pB0120Q1<Q10Q10Q1GQ10g00<8Q10Q10g00<[Q1<f1f0O2O4O2i221mpB0122i231npB0123f5f5Q1GQ10f5O2Q1>Q1Cg00=?S1Hg00=dS1IQ10Q10Q10Q1=Q1=Q10f0pB0120Q10f0pB0120Q1IQ1GQ10Q1=f0O1O2pB0120Q1:Q1CQ1HQ10Q1IQ10Q10Q17Q10f0pB0120Q1=Q10Q1AQ1Bf0O2pB0120g00>CQ19Q19Q1GQ10Q19O2O<O<OBO<O6g00?0Q1BQ19O2g00?RS1JQ14Q16Q1BQ19O2Q12Q10Q1CQ19O3O2Q14Q15Q19Q1BO2Q12Q10Q1CQ1BO3O2O2Q1AQ1BQ18f5f6O2O2Q10p-0p-0Q10Q10Q10Q10g00?lS1Kg00@LS1Lg00A8S1Mg00AdS1NQ10g00BMS1OQ10g00C6S1PQ1PQ1Pg00CUS1QO1O1S1RO1O2S1SQ1NQ10Q1OQ10Q1RO2Q1OQ10Q1PQ1QO1O2S1TO3O3g00D4S1UO2Q1KQ1LQ1MQ1NQ10g00D`Q10g00EIQ10g00Ejg00FHS1VO1O2Q1SO3Q1NQ10Q1TQ1OQ10Q1QO2O3O3Q1UO2g00FmQ1LO1O3O3g00GMQ1LO1g00GmS1WQ10Q1WQ10g00HKS1XQ10f4O2f2g00HiQ10O1O4f1Q1XQ10f3O2O4g00IGQ10O1g00IeS1Yg00JIS1ZQ10O1g00K4S1[g00KSS1\Q1\g00L3S1]g00LSQ1ZQ10O1Q1[Q1\Q1\Q1]g00M7S1^Q1ZQ10O1Q1[Q1\Q1\Q1]g00M[S1_Q1ZQ10O1Q1[Q1\Q1\Q1]f6O6g00N?S1`Q1ZQ10O1Q1[Q1\Q1\Q1]g00NcS1aQ10g00ONS1bQ10g00P1Q1VO1O2S1cg00PVg00Q=Q10Q1bQ10g00Q`S1dQ1dQ1VO1O1O2S1eQ1bQ10Q1VO2S1fO3S1gO4g00RES1hO7O7Q1^Q1ZQ10O1Q1[Q1\Q1\Q1]Q1`Q1ZQ10O1Q1[Q1\Q1\Q1]Q1aQ10Q1gg00ReS1ig00SLQ10Q1BO2O4Q1hO7Q1_Q1ZQ10O1Q1[Q1\Q1\Q1]f7O6O7O7g00SoS1jQ1\O1Q1YQ1ZQ10O1Q1[Q1\Q1\Q1]Q1^Q1ZQ10O1Q1[Q1\Q1\Q1]Q1`Q1ZQ10O1Q1[Q1\Q1\Q1]Q1aQ10Q1fQ1iQ1bQ10Q1dQ1VO1O2S1kO4Q1hO7S1lQ1`Q1ZQ10O1Q1[Q1\Q1\Q1]Q1aQ10Q1kg00TQS1mQ1eO4Q1hO7O7Q1jQ1\O1Q1^Q1ZQ10O1Q1[Q1\Q1\Q1]Q1lQ1`Q1ZQ10O1Q1[Q1\Q1\Q1]Q1aQ10Q1kQ1mg00U8Q10Q1fQ1cO3O4Q1hO7O7O8O8g00U[Q1ZQ10O1Q1]O2g00V=f0f2Q1GQ11Q13O2Q12Q11g00Vof0f2O2Q13O3dg00W[Q10Q1Bf1O3O4i244__ffpB2124i258__varmappB2125i265__witpB2126i274__x1pB0127i284__x2pB0128i294__x3pB0129i2:4__x4pB012:i2;4__p1pB012;i2<4__p2pB012<p-0p-0Q10Q10Q10Q10Q1JQ14f4Q12Q10f2Q18f3f0O2S1nO3O2Q14Q15Q1nQ1BO2f5O2O2Q14Q15f1f2O2Q16f2f4O2O2Q14Q15f2f3O2Q16f3Q1<f2f4O2O2O2pB1000pB1000pB1127pB1128pB1129pB112:pB112;pB112<f0Q12Q10f1Q1BO3Q16Q1BQ18f7f8O2O2f7f1f4f8f2f3O8i2=7__arithpB212=i2>2z0pB212>i2?2H0pB212?O4O6i2@2HjpB012@i2A1jpB012Ai2B1HpB012Bi2C1ppB012Ci2D2hipB012Di2E2lopB012Eo").
Qed.

Definition arr_relb (a : arr) (z : Base.zarr) (lo hi : Z) : bool :=
  zall lo hi (fun i => arr_get a i =? z i).

Definition tbl_relb (a : arr) (t : Base.ztbl) (lo hi : Z) : bool :=
  zall lo hi (fun i => arr_get a i =? Base.code_enc (t i)).

Lemma arr_relb_sound : forall a z lo hi, arr_relb a z lo hi = true -> arr_rel a z lo hi.
Proof. intros a z lo hi H i Hi. apply Z.eqb_eq, (zall_sound _ _ _ H i Hi). Qed.

Lemma tbl_relb_sound : forall a t lo hi, tbl_relb a t lo hi = true -> tbl_rel a t lo hi.
Proof. intros a t lo hi H i Hi. apply Z.eqb_eq, (zall_sound _ _ _ H i Hi). Qed.

(** ** The kit every array step uses *)

Lemma arr_rel_narrow : forall a z lo hi lo' hi',
  lo <= lo' -> hi' <= hi -> arr_rel a z lo hi -> arr_rel a z lo' hi'.
Proof. intros a z lo hi lo' hi' H1 H2 H i Hi. apply H. lia. Qed.

(** The same write on both sides.  S5 drops a write outside its length, so
    the written index must be inside it whenever it is inside the range. *)
Lemma arr_rel_set : forall a z lo hi i v,
  arr_rel a z lo hi -> (lo <= i < hi -> 0 <= i < arr_len a) ->
  arr_rel (arr_set a i v) (Base.zset z i v) lo hi.
Proof.
  intros a z lo hi i v H Hin j Hj.
  destruct (Z.eq_dec j i) as [->|Hne].
  - rewrite arr_get_set_same by (apply Hin; exact Hj). rewrite Base.zset_same. reflexivity.
  - rewrite arr_get_set_other by congruence. rewrite Base.zset_other by exact Hne. apply H, Hj.
Qed.

(** A write outside the range is invisible to it. *)
Lemma arr_rel_set_out_l : forall a z lo hi i v,
  ~ (lo <= i < hi) -> arr_rel a z lo hi -> arr_rel (arr_set a i v) z lo hi.
Proof.
  intros a z lo hi i v Hout H j Hj. rewrite arr_get_set_other by lia. apply H, Hj.
Qed.

Lemma arr_rel_set_out_r : forall a z lo hi i v,
  ~ (lo <= i < hi) -> arr_rel a z lo hi -> arr_rel a (Base.zset z i v) lo hi.
Proof.
  intros a z lo hi i v Hout H j Hj. rewrite Base.zset_other by lia. apply H, Hj.
Qed.

Lemma arr_rel_slice : forall a z lo hi ofs n,
  arr_rel a z lo hi -> lo <= ofs -> ofs + n <= hi -> 0 <= n ->
  arr_slice a ofs n = map (fun k => z (ofs + Z.of_nat k)) (seq 0 (Z.to_nat n)).
Proof.
  intros a z lo hi ofs n H H1 H2 Hn. unfold arr_slice.
  assert (Hgen : forall m o, lo <= o -> o + Z.of_nat m <= hi ->
            arr_slice_nat a o m = map (fun k => z (o + Z.of_nat k)) (seq 0 m)).
  { induction m as [|m IH]; intros o Ho1 Ho2; [reflexivity|].
    cbn [arr_slice_nat seq map]. rewrite Z.add_0_r, (H o) by lia. f_equal.
    rewrite IH by lia. rewrite <- seq_shift, map_map. apply map_ext. intros k. f_equal. lia. }
  apply Hgen; lia.
Qed.

(* SPDX-License-Identifier: MIT *)
(** * Bridge.BrBits — the deflate bit writer, S5 vs RT.

    S5 keeps the C's layout: a bounded byte array [ds_pending_buf], an index
    [ds_pending_out] (head of the queue) and a COUNT [ds_pending], plus
    [ds_bi_buf]/[ds_bi_valid] inside the 66-field [deflate_state].  As in the
    C, the queue is [[pending_out, pending_out + pending)] ([flush_pending]
    copies [pending] bytes from [pending_out]) while [put_byte] writes at
    [pending_buf[pending]] — the tail only when [pending_out = 0], which zlib
    maintains whenever it appends (a partial flush returns to the caller, and
    the next call drains the queue, resetting [pending_out], before any byte
    is added).  RT keeps only what the C observes: the queue [bw_out] as a
    list, plus [bw_buf]/[bw_valid] ([ZBitsOut.BW]).

    Bridge style: a SIMULATION RELATION ([bw_rel]) — RT's queue is S5's slice
    [[pending_out, pending_out + pending)] — preserved by each operation,
    under a ROOM premise for appends: [pending_out = 0] (the append point is
    the tail) and [pending + k <= arr_len pending_buf] (k = bytes the
    operation may emit), because S5's array silently drops a write past its
    end while RT's list never fills.  Room is the obligation the callers
    discharge (zlib's own [pending_buf_size] accounting); it is the seam where
    the sym_buf overlay invariant will enter for [compress_block]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require DeflateState Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Base ZBitsOut.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge Require Import IRelDefl.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_BrBits () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS=deflate_state00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8ZBitsOut2BW00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl6bw_relI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl8pend_relC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8ZBitsOut6bw_outI47Corelib4Init5Logic2eq00I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS9ds_bi_bufC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8ZBitsOut6bw_bufC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS;ds_bi_validC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8ZBitsOut8bw_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl4roomK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees9bi_windupC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8ZBitsOut9bw_windupC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<set_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:set_bi_bufI47Corelib4Init9Datatypes4bool00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00C56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees9put_shortC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_bi_bufK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8put_byteK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8ZBitsOut2BW01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8ZBitsOut<bw_put_shortC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8ZBitsOut;bw_put_byteC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6BrBits=sim_put_shortC47Corelib4Init9Datatypes3appK47Corelib4Init9Datatypes4list02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base2u8C56Stdlib6ZArith6BinInt1Z6shiftrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base3u16K47Corelib4Init9Datatypes4list01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_pending_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_pending_bufI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState5cstrm00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_strmC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init9Datatypes4list00K47Corelib4Init5Logic3and01K47Corelib4Init5Logic2eq01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8ZBitsOut@bw_put_short_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6BrBits<sim_put_byteC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS>ds_pending_outC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS:ds_pendingC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS>ds_pending_bufI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_pending".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  Array-slice kit (S5's [parr] side)                                    *)
(* ------------------------------------------------------------------------- *)

Lemma slice_nat_snoc : forall {A} n (a : parr A) ofs,
  arr_slice_nat a ofs (S n) = arr_slice_nat a ofs n ++ [arr_get a (ofs + Z.of_nat n)].
Proof.
  induction n as [|n IH]; intros a ofs.
  - cbn [arr_slice_nat app]. rewrite Z.add_0_r. reflexivity.
  - change (arr_slice_nat a ofs (S (S n))) with (arr_get a ofs :: arr_slice_nat a (ofs + 1) (S n)).
    rewrite IH.
    replace (ofs + Z.of_nat (S n)) with (ofs + 1 + Z.of_nat n) by lia.
    reflexivity.
Qed.

Lemma slice_nat_set_out : forall {A} n (a : parr A) ofs j v,
  (j < ofs \/ ofs + Z.of_nat n <= j) ->
  arr_slice_nat (arr_set a j v) ofs n = arr_slice_nat a ofs n.
Proof.
  induction n as [|n IH]; intros a ofs j v Hj; [reflexivity|].
  cbn [arr_slice_nat]. rewrite arr_get_set_other by lia. rewrite IH by lia. reflexivity.
Qed.

(** Writing one byte at the tail of a queue that starts at 0 extends it by that byte. *)
Lemma slice_set_snoc0 : forall (a : arr) p v,
  0 <= p < arr_len a ->
  arr_slice (arr_set a p v) 0 (p + 1) = arr_slice a 0 p ++ [v].
Proof.
  intros a p v Hp. unfold arr_slice.
  replace (Z.to_nat (p + 1)) with (S (Z.to_nat p)) by lia.
  rewrite slice_nat_snoc.
  rewrite slice_nat_set_out by lia.
  replace (0 + Z.of_nat (Z.to_nat p)) with p by lia.
  rewrite arr_get_set_same by lia. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The relation: [pend_rel], [bw_rel], [room], [flush_room] live in the  *)
(*     interface file [IRelDefl] (moved there unchanged)                     *)
(* ------------------------------------------------------------------------- *)

Lemma wrap8_u8 : forall v, wrap8 v = Base.u8 v.
Proof. intros v. rewrite wrap8_mod. reflexivity. Qed.

Lemma wrap16_u16 : forall v, wrap16 v = Base.u16 v.
Proof. intros v. rewrite wrap16_mod. reflexivity. Qed.

Lemma u8_land255 : forall w, Base.u8 (Z.land w 255) = Base.u8 w.
Proof.
  intros w. rewrite <- !wrap8_u8. unfold wrap8.
  rewrite <- Z.land_assoc, Z.land_diag. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  Per-operation simulation lemmas                                       *)
(* ------------------------------------------------------------------------- *)

Lemma sim_put_byte : forall s out c,
  pend_rel s out -> room s 1 ->
  pend_rel (DeflateState.put_byte s c) (out ++ [Base.u8 c])
  /\ DeflateState.ds_bi_buf (DeflateState.put_byte s c) = DeflateState.ds_bi_buf s
  /\ DeflateState.ds_bi_valid (DeflateState.put_byte s c) = DeflateState.ds_bi_valid s
  /\ DeflateState.ds_pending_out (DeflateState.put_byte s c) = DeflateState.ds_pending_out s
  /\ arr_len (DeflateState.ds_pending_buf (DeflateState.put_byte s c)) = arr_len (DeflateState.ds_pending_buf s)
  /\ DeflateState.ds_pending (DeflateState.put_byte s c) = DeflateState.ds_pending s + 1
  /\ DeflateState.ds_strm (DeflateState.put_byte s c) = DeflateState.ds_strm s.
Proof.
  intros s out c (Hpo & Hp & Hin & Hsl) [Hz Hroom]. unfold pend_rel.
  unfold DeflateState.put_byte, DeflateState.set_pending, DeflateState.set_pending_buf.
  cbn [DeflateState.ds_pending DeflateState.ds_pending_out DeflateState.ds_pending_buf
       DeflateState.ds_bi_buf DeflateState.ds_bi_valid DeflateState.ds_strm].
  rewrite arr_len_set.
  split; [|repeat split; reflexivity].
  rewrite Hz in *. split; [lia|]. split; [lia|]. split; [lia|].
  rewrite slice_set_snoc0 by lia. rewrite Hsl, wrap8_u8. reflexivity.
Qed.

Lemma sim_put_short : forall s out w,
  pend_rel s out -> room s 2 ->
  pend_rel (Trees.put_short s w) (out ++ [Base.u8 w; Base.u8 (Z.shiftr (Base.u16 w) 8)])
  /\ DeflateState.ds_bi_buf (Trees.put_short s w) = DeflateState.ds_bi_buf s
  /\ DeflateState.ds_bi_valid (Trees.put_short s w) = DeflateState.ds_bi_valid s
  /\ DeflateState.ds_pending_out (Trees.put_short s w) = DeflateState.ds_pending_out s
  /\ arr_len (DeflateState.ds_pending_buf (Trees.put_short s w)) = arr_len (DeflateState.ds_pending_buf s)
  /\ DeflateState.ds_strm (Trees.put_short s w) = DeflateState.ds_strm s.
Proof.
  intros s out w Hp [Hz Hroom]. unfold Trees.put_short. cbv zeta.
  destruct (sim_put_byte s out (Z.land w 255) Hp ltac:(split; [exact Hz | lia]))
    as (Hp1 & Hb1 & Hv1 & Ho1 & Hl1 & Hn1 & Hs1).
  destruct (sim_put_byte _ _ (Z.shiftr (wrap16 w) 8) Hp1 ltac:(split; [congruence | lia]))
    as ((Hr2a & Hr2b & Hr2c & Hs2) & Hb2 & Hv2 & Ho2 & Hl2 & _ & Hst2).
  split; [| repeat split; congruence].
  split; [exact Hr2a|]. split; [exact Hr2b|]. split; [exact Hr2c|].
  rewrite Hs2, u8_land255, wrap16_u16, <- app_assoc. reflexivity.
Qed.

Theorem br_put_byte : forall s b c,
  bw_rel s b -> room s 1 -> bw_rel (DeflateState.put_byte s c) (ZBitsOut.bw_put_byte c b).
Proof.
  intros s b c (Hp & Hb & Hv) Hroom.
  destruct (sim_put_byte s _ c Hp Hroom) as (Hp1 & Hb1 & Hv1 & _).
  unfold bw_rel. cbn [ZBitsOut.bw_put_byte ZBitsOut.bw_out ZBitsOut.bw_buf ZBitsOut.bw_valid].
  split; [exact Hp1|]. split; congruence.
Qed.

Theorem br_put_short : forall s b w,
  bw_rel s b -> room s 2 -> bw_rel (Trees.put_short s w) (ZBitsOut.bw_put_short w b).
Proof.
  intros s b w (Hp & Hb & Hv) Hroom.
  destruct (sim_put_short s _ w Hp Hroom) as (Hp1 & Hb1 & Hv1 & _).
  unfold bw_rel. rewrite ZBitsOut.bw_put_short_out.
  split; [exact Hp1|].
  cbn [ZBitsOut.bw_put_short ZBitsOut.bw_put_byte ZBitsOut.bw_buf ZBitsOut.bw_valid]. split; congruence.
Qed.

Theorem br_send_bits : forall s b value len,
  bw_rel s b -> room s 2 ->
  bw_rel (Trees.send_bits s value len) (ZBitsOut.bw_send_bits value len b).
Proof.
  intros s b value len (Hp & Hb & Hv) Hroom.
  unfold Trees.send_bits, ZBitsOut.bw_send_bits. cbv zeta.
  change DeflateState.Buf_size with 16. change ZBitsOut.Buf_size with 16.
  rewrite <- Hv, <- Hb, !wrap16_u16.
  set (m := Base.u16 (Z.lor (DeflateState.ds_bi_buf s)
                            (Z.shiftl (Base.u16 value) (DeflateState.ds_bi_valid s)))).
  destruct (Z.ltb (16 - len) (DeflateState.ds_bi_valid s)).
  - assert (Hp1 : pend_rel (DeflateState.set_bi_buf s m) (ZBitsOut.bw_out b)) by exact Hp.
    assert (Hr1 : room (DeflateState.set_bi_buf s m) 2) by exact Hroom.
    change (DeflateState.ds_bi_buf (DeflateState.set_bi_buf s m)) with m.
    destruct (sim_put_short _ _ m Hp1 Hr1) as (Hp2 & _ & Hv2 & _).
    change (DeflateState.ds_bi_valid (DeflateState.set_bi_buf s m))
      with (DeflateState.ds_bi_valid s) in Hv2.
    revert Hp2 Hv2. generalize (Trees.put_short (DeflateState.set_bi_buf s m) m). intros s2 Hp2 Hv2.
    unfold bw_rel. cbn [ZBitsOut.bw_out ZBitsOut.bw_buf ZBitsOut.bw_valid].
    rewrite ZBitsOut.bw_put_short_out.
    unfold DeflateState.set_bi_valid, DeflateState.set_bi_buf, pend_rel.
    cbn [DeflateState.ds_bi_buf DeflateState.ds_bi_valid DeflateState.ds_pending_buf
         DeflateState.ds_pending_out DeflateState.ds_pending].
    rewrite Hv2.
    split; [exact Hp2|]. split; reflexivity.
  - unfold bw_rel. cbn [ZBitsOut.bw_out ZBitsOut.bw_buf ZBitsOut.bw_valid].
    split; [exact Hp|]. split; reflexivity.
Qed.


Theorem br_bi_flush : forall s b,
  bw_rel s b -> flush_room s ->
  bw_rel (Trees.bi_flush s) (ZBitsOut.bw_flush b)
  /\ DeflateState.ds_pending_out (Trees.bi_flush s) = DeflateState.ds_pending_out s
  /\ arr_len (DeflateState.ds_pending_buf (Trees.bi_flush s)) = arr_len (DeflateState.ds_pending_buf s)
  /\ DeflateState.ds_strm (Trees.bi_flush s) = DeflateState.ds_strm s.
Proof.
  intros s b (Hp & Hb & Hv) Hfr.
  unfold Trees.bi_flush, ZBitsOut.bw_flush. cbv zeta. rewrite <- Hv, <- Hb.
  destruct (Z.eqb_spec (DeflateState.ds_bi_valid s) 16) as [E16|N16].
  - destruct Hfr as [Hlt|Hroom]; [lia|].
    destruct (sim_put_short s _ (DeflateState.ds_bi_buf s) Hp Hroom) as (Hp2 & _ & _ & Ho2 & Hl2 & Hs2).
    unfold bw_rel. cbn [ZBitsOut.bw_out ZBitsOut.bw_buf ZBitsOut.bw_valid].
    rewrite ZBitsOut.bw_put_short_out.
    unfold DeflateState.set_bi_valid, DeflateState.set_bi_buf.
    cbn [DeflateState.ds_pending_out DeflateState.ds_pending_buf DeflateState.ds_strm].
    split; [split; [exact Hp2 | split; reflexivity]|]. split; [exact Ho2|]. split; [exact Hl2 | exact Hs2].
  - destruct (Z.leb_spec 8 (DeflateState.ds_bi_valid s)) as [G8|L8].
    + destruct Hfr as [Hlt|Hroom]; [lia|].
      destruct (sim_put_byte s _ (DeflateState.ds_bi_buf s) Hp ltac:(destruct Hroom; split; [assumption | lia]))
        as (Hp2 & Hb2 & Hv2 & Ho2 & Hl2 & _ & Hs2).
      unfold bw_rel. cbn [ZBitsOut.bw_out ZBitsOut.bw_buf ZBitsOut.bw_valid ZBitsOut.bw_put_byte].
      unfold DeflateState.set_bi_valid, DeflateState.set_bi_buf, pend_rel.
      cbn [DeflateState.ds_bi_buf DeflateState.ds_bi_valid DeflateState.ds_pending_buf
           DeflateState.ds_pending_out DeflateState.ds_pending DeflateState.ds_strm].
      rewrite Hb2, Hv2.
      split; [split; [exact Hp2 | split; reflexivity]|]. split; [exact Ho2|]. split; [exact Hl2 | exact Hs2].
    + split; [exact (conj Hp (conj Hb Hv))|]. repeat split.
Qed.

Theorem br_bi_windup : forall s b,
  bw_rel s b -> room s 2 -> bw_rel (Trees.bi_windup s) (ZBitsOut.bw_windup b).
Proof.
  ltac2:(KReplay.run1 (kr_t_BrBits ()) [] "p%1p%2p'2g0000g001YS10g003;S11f1f0O2g004XS12g0053S13f2g006RS14f1O1O2Q12g0086S15g008PS16g008nS17f2O1g00:QS18f1O1O3Q15Q16g00<5S19f2O1g00=ZS1:f1O1O3O2g00?@S1;f3g00@[S1<g00A9S1=g00A^S1>O1O1S1?O2Q11g00BCS1@f4O1g00C[S1Af3O1O2pB1000f0Q13f4Q14f3O1O2Q12Q15Q16Q17f5O1Q18f4O1O3Q15Q16Q19f5O1Q1:f4O1O3O2Q12Q15Q16Q17f6O1Q18f5O1O3Q15Q16Q19f6O1Q1:f5O1O3Q1;f7Q1?O2Q11Q1@f8O1Q1Af7O1O2pB1000f0Q15Q16Q17f8O1Q18f7O1O3Q15Q16Q19f9O1Q1:f8O1O3Q1;f:Q1?O2g00EBS1BQ16Q19f;O1Q16Q11g00E^S1Cg00G@S1Dg00H`S1Eg00I@S1Fg00JeS1GQ1<Q1=Q1=Q1=Q1>O1O1O1O1S1Hg00KBS1If<O1O2g00LcS1Jf<g00N;S1Kf<O1O2S1LQ1EQ1FQ1Gg00OZS1MQ1If<O1O2S1Ng00P8S1Of<Q1Kf<O1O2f<n0100000020000n0100000020000Q1MO2Q1MO2S1Pg00QVS1QQ14Q1EQ10Q1GQ1Hf0O2g00S8S1RQ18f;O1f;O2Q1EQ10Q1GQ1Mf0O2g00TbS1SQ18f;O1f;O2f;n0100000020000n0100000020000O1Q1MQ1MO3O2i201zpB0120Q1BQ16Q17f;O1Q16Q11Q1PQ1QQ14Q1EQ10Q1GQ1HQ19f<O1O2Q1Rf0f;O2Q1EQ10Q1GQ1MQ19f<O1O2Q1Sf0f;O2f;n0100000020000n0100000020000O1Q1MQ1MO3O2pB0120Q1GQ1HQ1If;O1O2S1TQ1EQ1EQ12Q13Q1CQ1DQ1EQ1Ff0Q1Jf=Q1Kf=O1O2S1UQ1EQ1FQ1GQ1MQ1If=O1O2Q1Of=Q1Kf=O1O2S1Vf=n0100000020000n0100000020000Q1MO2Q1MO2S1WQ14Q1EQ10f0Q1RQ17f=O1f<O2Q1EQ10Q1GQ1MQ19f=O1O2Q1SQ17f=O1f<O2f<n0100000020000n0100000020000O1O2Q12Q15Q16Q17Q1WO1Q1MO3Q15Q16Q19Q1WO1Q1MO3O2O2f0g00VKf<Q14f;O1Q1Kf<O1f7f1O5Q12Q13Q1Lg00WmS1XQ16Q14f;O1g00XJS1YQ16g00XjS1ZQ1Kf<O1O1Q1YQ16Q1Zg00ZFS1[g00ZfS1\Q1Kf<O1O1Q1HO2O1g00\CS1]Q16O1O3O3O3O2Q12Q15Q16Q1KQ1LO1Q1Kf<O1O3Q12Q15Q16Q1IQ1LO1Q1If<O1O3Q12Q15Q16g00\cS1^Q1LO1Q1^f<O1O3Q12Q15Q16g00^GS1_Q16g00_^S1`Q1LO1O2Q1_Q16Q1`f<O1O2O3Q15g00aBS1ag00b_S1bQ1LO1Q1bf<O1O3O2O2O2O2O2Q12Q13Q1UQ1XQ16Q14f<O1Q1YQ16Q1ZQ1Kf=O1O1S1cQ1YQ16Q1ZQ1[Q1\Q1Kf=O1O1Q1HO2O1Q1]Q16O1O3O3O3O2Q12Q15Q16Q1KQ1UO1Q1Kf=O1O3Q12Q15Q16Q1IQ1UO1Q1If=O1O3Q12Q15Q16Q1^Q1UO1Q1^f=O1O3Q12Q15Q16Q1_Q16Q1`Q1UO1O2Q1_Q16Q1`f=O1O2S1dO3Q15Q1aQ1bQ1UO1Q1bf=O1O3O2O2O2O2Q12Q13Q1CQ1DQ1Jf>Q1Kf>O1O2Q1MO2Q1MO2S1eQ14Q1RQ17f>O1f=O2O1O2Q12Q15Q16Q17Q1eO1Q1MO3Q15Q16Q19Q1eO1Q1MO3O2O2f0Q13Q1Jf?Q1Kf?O1O2Q1XQ16Q14f>O1Q1YQ16Q1ZQ1Kf?O1O1Q1YQ16Q1ZQ1[Q1\Q1Kf?O1O1Q1HO2O1Q1]Q16O1O3O3O3O2Q12Q15Q16Q1KQ1Jf@Q1Kf@O1O2S1fO1Q1Kf@O1O3Q12Q15Q16Q1IQ1fO1Q1If@O1O3Q12Q15Q16Q1^Q1fO1Q1^f@O1O3Q12Q15Q16Q1_Q16Q1`Q1fO1O2Q1_Q16Q1`f@O1O2O3Q15Q1aQ1bQ1fO1Q1bf@O1O3O2O2O2O2g00d<g00dZS1gQ16O1Q1XQ16Q14f@O1Q1YQ16Q1ZQ17fAO1O1Q1YQ16Q1ZQ1[Q1\Q17fAO1O1Q1HO2O1Q1]Q16O1O3O3O3S1hQ1gQ16O1Q12Q13Q1CQ1DQ1JfBQ1KfBO1O2Q1MO2Q1MO2S1if0O2Q12Q15Q16Q17Q1iO1Q1MO3Q15Q16Q19Q1iO1Q1MO3O2O2i211lpB0121g00e:S1jQ13Q1CQ1DQ1JfAQ1KfAO1O2Q1MO2Q1MO2S1kQ1hO2Q12Q15Q16Q17Q1kO1Q1MO3S1lQ15Q16Q19Q1kO1Q1MO3S1mO2f1Q1jQ1lQ1mg00eUS1nQ16Q1MO2S1oQ1oO4O4Q14Q1RQ17fAO1f@O2O1g00eoQ17fAO1f@O2O6i222_HpB0122i233Hp2pB0123f1f0O2n2011000000121000000i241apB2124Q1NQ1EQ1EQ12Q13Q1CQ1DQ1EQ1Ff0Q1Of>Q1Kf>O1O2S1pf>n0100000020000Q1MO2Q1MO2S1qQ14Q1EQ10f0Q1SQ17f>O1f=O2f=n0100000020000O1O2Q12Q15Q16Q17Q1qO1Q1MO3Q15Q16Q19Q1qO1Q1MO3O2O2f0g00g]f=Q14f<O1Q1Kf=O1f8Q12Q15Q16g00i>S1rf=O1Q1MO3g00jfS1sg00kBS1tg00k_S1uf=O1Q1?O2Q1_Q16g00mCS1vf=O1O2O2Q1;f>Q1<Q1>O1O2f2Q15Q16Q1rf?O1Q1MO3Q1sQ1tQ1uf@O1Q1?O2Q1_Q16Q1vf@O1O2O2Q1jQ15Q16Q1rfAO1Q1MO3Q1sQ1tQ1ufAO1Q1<Q1>O1O2Q1_Q16Q1vfAO1O2O2f1Q16Q16Q1]g00nkS1wO1Q1gQ1wO1g00oWQ16g0105Q16f2O2f1g010SQ16O1O4g0111Q16O1g011Og0123S1xQ16O1g012^S1yg013=S1zQ1zg013]S1{g014=S1|Q1xQ16O1Q1yQ1zQ1zQ1{g014aS1}Q16g015LS1~Q16g015oS20Q16Q1>O2S21g016RS22Q16Q1?O2O3g0175S23Q20Q16Q1=Q1>O1O2S24O4g017\S25O7g018<Q1zO1Q1|Q1xQ16O1Q1yQ1zQ1zQ1{Q1}Q16Q1~Q16Q21Q22Q16Q1<Q1>O1O2O3Q23Q24O4Q25O7O8g018^Q1xQ16O1Q1{O2g019@f0f2Q1nQ1Eg01:2S26O2Q15Q1Eg01:Rf0f2O2Q26O3dg01;>Q16Q1Mf1O3O4i254__ffpB2125i268__varmappB2126i275__witpB2127i284__x1pB0128i294__x2pB0129Q16Q16Q1sQ1tf0Q1?O2f1O2Q1sQ1tf1Q1<Q1>O1O2f2O2pB1000pB1128pB1129f0Q1_Q16Q1vfBO1O2Q1ufBO1f1O3i2:7__arithpB212:O4i2;2H0pB012;i2<1HpB012<f1f0O2n2001000000121000000O5Q12Q13Q1VQ1XQ16Q14f<O1Q1YQ16Q1cQ1]Q16O1O3O3O2Q12Q15Q16Q1KQ1VO1Q1Kf=O1O3Q12Q15Q16Q1IQ1VO1Q1If=O1O3Q12Q15Q16Q1^Q1VO1Q1^f=O1O3Q12Q15Q16Q1_Q16Q1`Q1VO1O2Q1dO3Q12Q15Q16g01;]S27Q1VO1Q1tQ27f=O1Q1<Q1>O1O2O3Q15Q1aQ1bQ1VO1Q1bf=O1O3O2O2O2O2O2O2Q12Q13Q1pQ1XQ16Q14f=O1Q1YQ16Q1ZQ1Kf>O1O1Q1]Q16O1O3O3O2Q12Q15Q16Q1KQ1pO1Q1Kf>O1O3Q12Q15Q16Q1IQ1pO1Q1If>O1O3Q12Q15Q16Q1^Q1pO1Q1^f>O1O3Q12Q15Q16Q1_Q16Q1`Q1pO1O2Q1_Q16Q1`f>O1O2O3Q12Q15Q16Q27Q1pO1Q1tQ27f>O1Q1<Q1>O1O2O3Q15Q1aQ1bQ1pO1Q1bf>O1O3O2O2O2O2O2Q12Q13Q1CQ1DQ1Of?Q1Kf?O1O2Q1MO2Q1MO2S28Q14Q1SQ17f?O1f>O2O1O2Q12Q15Q16Q17Q28O1Q1MO3Q15Q16Q19Q28O1Q1MO3O2O2f0Q13Q1Of@Q1Kf@O1O2Q1XQ16Q14f?O1Q1YQ16Q1ZQ1Kf@O1O1Q1]Q16O1O3O3O2Q12Q15Q16Q1KQ1OfAQ1KfAO1O2S29O1Q1KfAO1O3Q12Q15Q16Q1IQ29O1Q1IfAO1O3Q12Q15Q16Q1^Q29O1Q1^fAO1O3Q12Q15Q16Q1_Q16Q1`Q29O1O2Q1_Q16Q1`fAO1O2O3Q12Q15Q16Q27Q29O1Q1tQ27fAO1Q1<Q1>O1O2O3Q15Q1aQ1bQ29O1Q1bfAO1O3O2O2O2O2O2Q1jQ13Q1CQ1DQ1OfBQ1KfBO1O2Q1MO2Q1MO2S2:Q1XQ16Q14fAO1Q1YQ16Q1ZQ17fBO1O1Q1]Q16O1O3O3O2Q12Q15Q16Q17Q2:O1Q1MO3S2;Q15Q16Q19Q2:O1Q1MO3S2<O2S2=f1Q1jQ2;Q2<Q1oQ1oO4O4Q12Q13Q2:Q14Q1SQ17fBO1fAO2O1O2Q2=O2epB0122pB0123f1f0O2n2011000000121000000pB2124Q1jQ13Q1CQ1Df=Q1MO2Q1MO2S2>Q14f<O1O2Q12Q15Q16Q17Q2>O1Q1MO3S2?Q15Q16Q19Q2>O1Q1MO3S2@O2f8Q1jQ2?Q2@Q1oQ1oO4O4i2=1bn0112=01020101i2>2b0pB212>n0112=01020101pB212>Q12Q13Q1CQ1DQ1EQ1FQ1TQ1Jf;Q1Kf;O1O2Q1EQ1FQ1GQ1MQ1If;O1O2Q1Of;Q1Kf;O1O2f;n0100000020000n0100000020000Q1MO2Q1MO2S2AQ14Q1QQ14Q1EQ10Q1GQ1HQ19f;O1O2Q1RQ17f;O1f:O2Q1EQ10Q1GQ1MQ19f;O1O2Q1SQ17f;O1f:O2f:n0100000020000n0100000020000O1Q1MQ1MO3S2BO1O2Q12Q15Q16Q17Q2AO1Q18Q2BO1O3Q15Q16Q19Q2AO1Q1:Q2BO1O3O2O2eQ11Q2AQ2BO2eQ18f:O1f2O6Q1:f:O1f1O6Q11Q2AQ1QQ14Q1EQ10Q1GQ1HQ1:f:O1O2Q1RQ18f:O1f:O2Q1EQ10Q1GQ1MQ1:f:O1O2Q1SQ18f:O1f:O2f:n0100000020000n0100000020000O1Q1MQ1MO3O2eQ11Q1@f;O1Q1Af:O1O2ei2?5HroompB012?i2@2HvpB012@i2A2HbpB012Af1f0O2n2001000000121000000pB012<i2B2HppB012Bf1f0O2n2001000000121000000pB012<pB012=i2C1spB012Co").
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  Non-vacuity probes                                                    *)
(* ------------------------------------------------------------------------- *)

(** An S5 state built the way [deflateInit2_m] builds it ([ds_of_oracle] with
    the all-zero oracle the harness passes, then a 64 KiB pending buffer)
    against RT's [bw_init]: the same eight [send_bits] calls and a [windup]
    leave the same non-empty queue. *)
Definition s5_bw0 : DeflateState.deflate_state :=
  DeflateState.set_pending_buf
    (DeflateState.ds_of_oracle (fun _ => 0) 0%N
       (DeflateState.cstrm_of_call (mkZCall [] 0 zstrm0)))
    (arr_make 65536 0).

Definition calls : list (Z * Z) := [(5, 3); (300, 9); (1, 1); (65535, 16); (7, 3); (12, 5); (0, 7); (255, 8)].

Definition s5_run : DeflateState.deflate_state :=
  Trees.bi_windup (fold_left (fun s vl => Trees.send_bits s (fst vl) (snd vl)) calls s5_bw0).
Definition rt_run : ZBitsOut.BW :=
  ZBitsOut.bw_windup (fold_left (fun b vl => ZBitsOut.bw_send_bits (fst vl) (snd vl) b) calls ZBitsOut.bw_init).

Example probe_same_queue :
  arr_slice (DeflateState.ds_pending_buf s5_run) (DeflateState.ds_pending_out s5_run)
            (DeflateState.ds_pending s5_run)
  = ZBitsOut.bw_out rt_run
  /\ ZBitsOut.bw_out rt_run <> [].
Proof. split; vm_compute; [reflexivity | discriminate]. Qed.

(** Both halves of [room] are real premises.  (a) With a 1-byte pending
    buffer S5 drops the second byte of a [put_short] that RT keeps.  (b) With
    a queue that does not start at 0 (one byte at index 1, [pending_out = 1],
    [pending = 1]) S5's [put_byte] writes at index [pending] = 1, OVER the
    queued byte, so its queue no longer extends RT's. *)
Example probe_room_needed :
  let s := DeflateState.set_pending_buf s5_bw0 (arr_make 1 0) in
  arr_slice (DeflateState.ds_pending_buf (Trees.put_short s 513)) 0
            (DeflateState.ds_pending (Trees.put_short s 513))
  <> ZBitsOut.bw_out (ZBitsOut.bw_put_short 513 ZBitsOut.bw_init).
Proof. cbv zeta. vm_compute. discriminate. Qed.

Example probe_tail_needed :
  let s := DeflateState.set_pending (DeflateState.set_pending_out
             (DeflateState.set_pending_buf s5_bw0 (arr_set (arr_make 65536 0) 1 7)) 1) 1 in
  pend_rel s [7]
  /\ arr_slice (DeflateState.ds_pending_buf (DeflateState.put_byte s 9))
               (DeflateState.ds_pending_out (DeflateState.put_byte s 9))
               (DeflateState.ds_pending (DeflateState.put_byte s 9))
     <> [7; 9].
Proof.
  cbv zeta. split.
  - unfold pend_rel. vm_compute. repeat split; try discriminate; reflexivity.
  - vm_compute. discriminate.
Qed.

Print Assumptions br_put_byte.
Print Assumptions br_put_short.
Print Assumptions br_send_bits.
Print Assumptions br_bi_flush.
Print Assumptions br_bi_windup.

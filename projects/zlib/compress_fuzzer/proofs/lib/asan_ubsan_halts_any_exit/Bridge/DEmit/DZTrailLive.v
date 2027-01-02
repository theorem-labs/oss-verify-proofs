(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require DeflateState Trees DeflateLz Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields BrBits BrFlush.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitDefs BrDFlush BrStored BrFbKit BrZKit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DEmit Require DZHeader.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_DZTrailLive () := "I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00C47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS>ds_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8put_byteC56Stdlib6ZArith6BinInt1Z6shiftrK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic3and00I47Corelib4Init5Logic2eq00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS;ds_bi_validC56Stdlib6ZArith6BinInt1Z4landK47Corelib7Numbers7BinNums8positive01I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS5cstrm00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS7ds_strmC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS>ds_lit_bufsizeK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_setC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface5wrap8C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsLds_bi_valid__set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsHds_bi_valid__set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsKds_pending__set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsKds_pending_buf__set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsGds_pending__set_pendingC47Corelib4Init5Logic5proj1C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS8put_byteC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS:ds_sym_endC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit6BrZKit:gl_fields'C47Corelib4Init5Logic8eq_transI47Corelib4Init9Datatypes4prod00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit7BrFbKit7gl_viewC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit6BrZKit;gl_put_byteC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit6BrZKit=strm_put_byteC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit8BrStored>pblen_put_byteC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DL;putShortMSB".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module DZ := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z.Deflate.
Module DSf := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z.DeflateSafe.

Lemma rt_psm_wrap32 : forall y ts, RD.putShortMSB (wrap32 y) ts = RD.putShortMSB y ts.
Proof.
  intros y ts. unfold RD.putShortMSB.
  rewrite (DZHeader.bw_put_byte_u8 (Z.shiftr (wrap32 y) 8) (Z.shiftr y 8)) by apply DZHeader.u8_shiftr8_wrap32.
  rewrite (DZHeader.bw_put_byte_u8 (Z.land (wrap32 y) 255) (Z.land y 255)) by apply DZHeader.u8_land_wrap32.
  reflexivity.
Qed.

Lemma setD_ts_twice : forall x y t, RD.setD_ts x (RD.setD_ts y t) = RD.setD_ts x t.
Proof. reflexivity. Qed.

Lemma psm_frame : forall s b,
  arr_len (DS.ds_pending_buf (DL.putShortMSB s b)) = arr_len (DS.ds_pending_buf s)
  /\ DS.ds_bi_valid (DL.putShortMSB s b) = DS.ds_bi_valid s
  /\ DS.ds_strm (DL.putShortMSB s b) = DS.ds_strm s
  /\ DS.ds_lit_bufsize (DL.putShortMSB s b) = DS.ds_lit_bufsize s.
Proof.
  ltac2:(KReplay.run1 (kr_t_DZTrailLive ()) [] "p%1p%2p'2g0000g001US10g0023S11Q10g002QS12Q10g003hS13g005PS14f1g006nS15f0g007NS16g007lS17Q17Q17g008QS18O1O1O1O1S19O2S1:O2S1;O1O2Q10g0096S1<g009QS1=Q10f0Q12Q10Q13f2O1O2S1>O3Q1<Q1=Q10g009kS1?Q14Q14f2Q15f1Q19O2S1@O2g00;PS1Af1Q16g00;nS1BQ1BQ1BQ1BQ1BQ1BQ1BQ18O1O1O1O1O1O1O1O1S1CO2S1DO2S1EO1Q1?f2O1O3S1FQ1<Q1=g00<SS1Gg00>4S1HQ1EO1Q1Hf2O1O3Q1=Q10g00?US1IQ1EO1Q1If2O1O3S1JO2O2O2i201zpB0120S1KQ11Q10Q12Q10Q13f1O1O2S1LQ1KQ11Q1GQ1HQ1;O1Q1GQ1<Q1=Q10Q1>Q1>O3Q1<Q1FQ1<Q1=Q1Gf0Q1Hf2O1O3Q1JO2O2O2i211cpB0121S1MQ11Q1GQ1Hf1O1Q1Mg00A=S1NQ1=Q10Q1LQ1LO3Q1<Q1=Q10Q1?Q14Q1;Q1Af0Q1CO2S1OO2S1PO1Q1?f1O1O3S1QQ1<Q1=Q1GQ1Hf1O1Q1Hf1O1O3S1RQ1=Q10Q1IQ1PO1Q1If1O1O3S1SO2S1TO2g00AXS1UQ10Q1LO2Q1NQ1QQ1TQ11Q10g00B2S1Vg00CSS1Wg00E8S1XQ1Wf1g00FYS1YQ10g00H0S1Zf1O1g00ITS1[f1O1g00K4S1\Q1:O1O4S1]O2S1^g00LIS1_Q1[Q1^O1S1`Q16Q18O1O2S1aO2S1bQ1YQ10Q1ZQ1bO1S1cQ1[Q1bO1S1dQ1\Q1OO1S1eO4O2S1fO1Q10Q1=Q10f0Q1?f2O1O3pB0120S1gQ11Q10Q1aQ10Q1=Q10Q1VQ1WQ1XQ1Wf2Q1YQ10Q1Zf2O1Q1[f2O1Q1\Q1@O1O4O2S1hQ1_Q1[Q1hO1Q16Q18O1O2S1iO2S1jQ1YQ10Q1ZQ1jO1f0Q1\Q1DO1S1kO4O2O1Q1?f2O1O3pB0120Q11g00LfS1lQ1ZQ1^O1S1mQ1lQ1=Q10Q1VQ1WQ1jQ1YQ10f0Q1iQ1kO4O2O1Q1?f2O1O3i221apB0122Q11Q10Q1VQ1bO1Q1gQ11Q10Q1[f1O1Q10Q1=Q10Q1VQ1XQ1hQ1_f0Q16Q18O1O2O2O1Q1?f2O1O3pB0120Q11Q10Q1VQ1^O1S1nQ1gQ11Q10Q1Vf1O1Q1gQ1UQ10Q1?f1O1O2Q1ng00N9S1of1Q1]O2O6Q1VQ1XQ1^Q1_Q1[f1O1Q16Q18O1O2S1pO2O1g00OlS1qQ1^Q1pO2O6Q1`g00Q[f1Q1]O2O6Q1VQ1WQ1bQ1YQ10Q1mQ1aQ1eO4S1rO2O1Q1oQ1bQ1rO2O6Q1cg00SMQ1^Q1aO2O6Q1dg00U?Q1^Q1aO2O6Q1VQ1XQ1fQ1_Q1[Q1fO1Q16Q18O1O2S1sO2S1tO1Q1qQ1fQ1sO2O6Q1=Q10Q1?Q1tO1Q1?f1O1O3eQ1QeQ1NQ1RQ1SQ1UQ1GQ1Hf1O1O2g00VmQ1=Q10Q1Ig00WHS1uQ1uf1Q1:O2S1vQ1OO2S1wO1Q1If1O1O3Q1=Q10g00XjS1xQ1wO1Q1xf1O1O3g00ZNQ1wf1g00\3g00\QS1yQ1yQ1yQ1yQ1yQ1yQ1yQ1yQ1yQ1yQ1yQ1yQ10Q10O2Q10O2Q10O2Q10O2S1zQ10O2Q10O2Q10O2Q10O2S1{Q10O2Q1{O2Q1yQ1yQ1yQ1yQ1yQ1yQ1yQ1yQ1yQ1lQ1lO2Q1lO2Q10O2Q10O2Q10O2Q10O2Q10O2Q10O2Q10O2O2Q1zO2g00]1S1|Q1wO1Q1|Q1vO1Q1|f1O1g00^TS1}Q1vQ1OO2Q1}f1Q1:O2O6O3O3O4O4O4Q1HQ1vO1g00`:S1~f1Q1:O2O6Q1HQ1uQ1;Q1OO2S20O1Q1~Q1;Q1OO2O6Q12Q10Q13Q1vO1O2g00abS21f1Q1:O2O6Q12Q10Q13Q20O1O2Q21Q1;Q1OO2O6Q1<Q1=Q10Q12Q10Q13Q1PO1O2Q1LO3Q1<Q1QQ1<Q1=Q1GQ1HQ1PO1Q1Hf1O1O3Q1SO2O2O2eQ1<Q1=Q10Q12Q10Q13g00cMf1f0O2S22O1O2Q1LO3Q1<Q1=Q10Q1?Q22O1Q1?f1O1O3Q1<Q1=Q1GQ1HQ22O1Q1Hf1O1O3Q1=Q10Q1IQ22O1Q1If1O1O3O2O2O2ei231bpB0123i241spB0124o").
Qed.

Theorem pair_deflate_trailer_live : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> room s 10 -> fp_ok s ->
  DS.ds_wrap s = 1 -> 0 <= DS.ds_bi_valid s <= 16 -> DS.ds_pending s + 10 <= DS.ds_lit_bufsize s ->
  exists t', RD.deflate_trailer t = RD.DfRet (snd (DZ.deflate_trailer s)) t'
             /\ dst_rel (fst (DZ.deflate_trailer s)) t' pre_out pre_in.
Proof.
  intros s t pre_out pre_in Hrel [Hpo Hroom] Hok Hw Hbv Hlbs.
  pose proof Hrel as (Hg & _ & _ & _ & _ & Hm).
  assert (Gw : DS.ds_wrap s = RD.d_wrap t)
    by (destruct Hg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gw & _); exact Gw).
  assert (Sad : RD.zs_adler (RD.d_strm t) = DS.cs_adler (DS.ds_strm s))
    by (destruct Hm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Sad & _); exact Sad).
  pose proof Hok as (Hav & Hlen32 & Htot0 & Htot64).
  rewrite DSf.deflate_trailer_eq. unfold RD.deflate_trailer. unfold DSf.trailer_st. cbv zeta.
  rewrite <- Gw, Hw, Sad. cbn [Z.eqb Pos.eqb].
  set (a := DS.cs_adler (DS.ds_strm s)).
  (* the two halves of the adler *)
  destruct (dst_putShortMSB s t pre_out pre_in (wrap32 (Z.shiftr a 16)) Hrel ltac:(split; lia) ltac:(intros; lia))
    as (R1 & P1 & O1).
  destruct (psm_frame s (wrap32 (Z.shiftr a 16))) as (L1 & V1 & S1 & B1).
  rewrite rt_psm_wrap32 in R1.
  set (s1 := DL.putShortMSB s (wrap32 (Z.shiftr a 16))) in *.
  destruct (dst_putShortMSB s1 _ pre_out pre_in (Z.land a 65535) R1
              ltac:(split; [exact O1 | rewrite P1, L1; lia]) ltac:(intros; rewrite P1, B1; lia))
    as (R2 & P2 & O2).
  destruct (psm_frame s1 (Z.land a 65535)) as (L2 & V2 & S2 & B2).
  rewrite d_ts_setD_ts', setD_ts_twice in R2.
  set (s2 := DL.putShortMSB s1 (Z.land a 65535)) in *.
  (* the flush *)
  assert (Hbv2 : 0 <= DS.ds_bi_valid s2 <= 16) by (rewrite V2, V1; exact Hbv).
  assert (Hp2 : DS.ds_pending s2 + 2 < 2 ^ 32) by (rewrite P2, P1; lia).
  assert (Hsy2 : 0 < DS.ds_sym_next s2 -> DS.ds_pending s2 + 2 <= DS.ds_lit_bufsize s2)
    by (intros _; rewrite P2, P1, B2, B1; lia).
  assert (Hfr2 : flush_room s2) by (right; split; [exact O2 | rewrite P2, P1, L2, L1; lia]).
  assert (Hok2 : fp_ok s2) by (unfold fp_ok; rewrite S2, S1, L2, L1; exact Hok).
  pose proof (dst_flush_pending' s2 _ pre_out pre_in R2 O2 Hbv2 Hp2 Hsy2 Hfr2 Hok2) as H2.
  clearbody s1 s2.
  revert H2.
  generalize (DL.flush_pending s2) as x2.
  generalize (RD.flush_pending (RD.setD_ts (RD.putShortMSB (Z.land a 65535) (RD.putShortMSB (Z.shiftr a 16) (RD.d_ts t))) t))
    as t2.
  intros t2 x2 H2.
  assert (Ew : DS.ds_wrap x2 = RD.d_wrap t2)
    by (destruct H2 as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gw2 & _) & _);
        exact Gw2).
  rewrite <- Ew.
  destruct (0 <? DS.ds_wrap x2); cbn [fst snd].
  - exists (RD.setD_wrap (- DS.ds_wrap x2) t2).
    pose proof (DZHeader.dst_rel_wrap _ _ _ _ (- DS.ds_wrap x2) H2) as H3.
    split; [|exact H3].
    rewrite (DZHeader.pend_zlen _ _ _ _ H3).
    destruct (negb (DS.ds_pending (DS.set_wrap x2 (- DS.ds_wrap x2)) =? 0)); reflexivity.
  - exists t2. split; [|exact H2].
    rewrite (DZHeader.pend_zlen _ _ _ _ H2). destruct (negb (DS.ds_pending x2 =? 0)); reflexivity.
Qed.

Print Assumptions pair_deflate_trailer_live.

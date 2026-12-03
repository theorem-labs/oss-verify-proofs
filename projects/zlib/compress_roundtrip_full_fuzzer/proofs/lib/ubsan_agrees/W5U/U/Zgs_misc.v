(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* w5u-carry (       ): U/Zgs_misc.v, source md5                                 , mover md5                                  *)
                                                  
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_drep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_trees_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_defl_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
  RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow5 RefDeflSlow6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit.k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit.k1_zsep_fast | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit.zsep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zgs_misc: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section MISC.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.
Hypothesis HFL : 0 <= flush <= 5.

Lemma slow_avail : forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= ds_strstart X < 2^31 -> 0 <= ds_lookahead X < 2^31 ->
  SK L flush rest0 lo r fj F fc me Q Z_SLOW_HEAD (avail0_st X) ->
  SK L flush rest0 lo r fj F fc me Q Z_SLOW_AVAIL X.
Proof using CTX inp.
  intros Q X Rss Rla HK. unfold SK. intros until m'. intros (DR & DOUT & BOX & FR & STK & MU & WM & MI).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  pose proof LAY as LAYK. destruct LAYK as [lo_s lo_w lo_p lo_S].
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  pose proof (io_os _ _ _ _ I0) as OSX. unfold apart in OSX.
  unfold slowR. unfold slow_frame in FR. unfold slow_W in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  do 8 zs. name_mem mB.
  tr_groups MUf WMf.
  assert (SI' : SINV L flush rest0 lo r fj me (avail0_st X) mB).
  { split; [split|].
    - exact ZS.
    - unfold avail0_st. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY1].
    - split; [ assert (DDX : dout mB L rest0 (ds_strm (avail0_st X))) by (apply (dout_munch _ mA mB L rest0 (ds_strm (avail0_st X)) DOUT BOX MUf WMf); cbn [disjoint_from]; split; [ lia | exact I ]); exact DDX | ]. split; [exact BOX|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| first [exact MI | eassumption | match goal with |- ?g => fail 0 "GOALX" g end]]. }
  exact (HK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mB SI').
Qed.

Lemma slow_ltail : forall (Q : machine_state -> Prop) (Y : deflate_state),
  0 <= ds_strstart Y < 2^31 -> 0 <= ds_lookahead Y < 2^31 -> 0 <= cs_avail_out (ds_strm Y) < 2^31 ->
  (cs_avail_out (ds_strm Y) = 0 -> SKret L flush rest0 lo r fj F fc me Q 0 (ltail_st Y)) ->
  (cs_avail_out (ds_strm Y) <> 0 -> SK L flush rest0 lo r fj F fc me Q Z_SLOW_HEAD (ltail_st Y)) ->
  SK L flush rest0 lo r fj F fc me Q Z_SLOW_LTAIL Y.
Proof using CTX inp.
  intros Q Y Rss Rla Rao KR KH0. unfold SK. intros until m'. intros (DR & DOUT & ROOM & FR & STK & MU & WM & MI).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  pose proof LAY as LAYK. destruct LAYK as [lo_s lo_w lo_p lo_S].
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_zs ZS. open_A GA.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  pose proof (io_os _ _ _ _ I0) as OSX. unfold apart in OSX.
  unfold slowR, Z_SLOW_LTAIL. unfold slow_frame in FR. unfold slow_W in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  do 8 zs. name_mem mB.
  tr_groups MUf WMf.
  assert (SI' : SINV L flush rest0 lo r fj me (ltail_st Y) mB).
  { split; [split|].
    - do 4 eexists. exact ZS.
    - unfold ltail_st. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY1].
    - split; [ assert (DDX : dout mB L rest0 (ds_strm (ltail_st Y))) by (apply (dout_munch _ mA mB L rest0 (ds_strm (ltail_st Y)) DOUT ROOM MUf WMf); cbn [disjoint_from]; split; [ lia | exact I ]); exact DDX | ]. split; [exact ROOM|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| first [exact MI | eassumption | match goal with |- ?g => fail 0 "GOALX" g end]]. }
  assert (NZP : bv_eqb (wz (dl_S L)) (wz 0) = false)
    by (unfold bv_eqb; rewrite !unsigned_lit by lia; cbn; apply Z.eqb_neq; lia).
  rewrite NZP. cbv beta iota.
  repeat zs.
  assert (AL : Z.land (dl_S L) 7 = 0) by (al8 (dl_S L); lia).
  rewrite AL.
  replace (bv_eqb (wz 0) (wz 0)) with true by reflexivity.
  cbn [negb]. cbv beta iota.
  repeat zs.
  assert (EQA : cs_avail_out (ds_strm (ltail_st Y)) = cs_avail_out (ds_strm Y)) by reflexivity.
  try rewrite EQA.
  destruct (Z.eq_dec (cs_avail_out (ds_strm Y)) 0) as [EZ | NZ0].
  - rewrite EZ. replace (bv_eqb (wz 0) (wz 0)) with true by reflexivity.
    cbn [negb]. cbv beta iota. zs.
    exact (KR EZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mB SI').
  - assert (AV : negb (bv_eqb (wz (cs_avail_out (ds_strm Y))) (wz 0)) = true)
      by (unfold bv_eqb; rewrite !unsigned_lit by lia; cbn; rewrite Bool.negb_true_iff; apply Z.eqb_neq; lia).
    rewrite AV. cbv beta iota.
    exact (KH0 NZ0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mB SI').
Qed.

Lemma slow_aexit : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 ->
  (cs_avail_out (ds_strm Z0) = 0 -> SKret L flush rest0 lo r fj F fc me Q 0 Z0) ->
  (cs_avail_out (ds_strm Z0) <> 0 -> SK L flush rest0 lo r fj F fc me Q Z_SLOW_HEAD Z0) ->
  SK L flush rest0 lo r fj F fc me Q (symaddr (Symbols.Ubsan.s_deflate_slow + 0x658)%Z) Z0.
Proof using CTX inp.
  intros Q Z0 RNG H1 H2. unfold SK. intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' SI.
  pose proof (sc_lay _ _ _ _ _ _ CTX) as LAY. destruct LAY as [lo_s lo_w lo_p lo_S].
  pose proof SI as (DR & DOUT & BOX & FR & STK & MU & WM & MI).
  destruct DR as [ZS ST]. open_DST ST. open_A GA.
  destruct ZS as (p1 & p2 & p3 & resv & ZC).
  pose proof (rw_cells_read_at usegs m' (dl_As L) _ 0 (C8 (wz (dl_S L))) 8 (wa (dl_As L + 0)) GA ltac:(cells_cbv; reflexivity) ltac:(reflexivity) ltac:(reflexivity)) as RS.
  pose proof (rw_cells_read_at usegs m' (dl_S L) _ 32 (C4 (wz (cs_avail_out (ds_strm Z0)))) 4 (wa (dl_S L + 32)) ZC ltac:(cells_cbv; reflexivity) ltac:(reflexivity) ltac:(reflexivity)) as RA.
  unfold slowR.
  repeat zs.
  assert (NZ : negb (bv_eqb (wz (dl_S L)) (wz 0)) = true)
    by (unfold bv_eqb; rewrite !unsigned_lit by lia; cbn; rewrite Bool.negb_true_iff; apply Z.eqb_neq; lia).
  rewrite NZ. cbv beta iota.
  repeat zs.
  assert (AL : Z.land (dl_S L) 7 = 0) by (al8 (dl_S L); lia).
  rewrite AL.
  replace (bv_eqb (wz 0) (wz 0)) with true by reflexivity.
  cbn [negb]. cbv beta iota.
  repeat zs.
  destruct (Z.eq_dec (cs_avail_out (ds_strm Z0)) 0) as [EZ | NZ0].
  - rewrite EZ. replace (bv_eqb (wz 0) (wz 0)) with true by reflexivity.
    cbn [negb]. cbv beta iota. zs.
    exact (H1 EZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m' SI).
  - assert (AV : negb (bv_eqb (wz (cs_avail_out (ds_strm Z0))) (wz 0)) = true)
      by (unfold bv_eqb; rewrite !unsigned_lit by lia; cbn; rewrite Bool.negb_true_iff; apply Z.eqb_neq; lia).
    rewrite AV. cbv beta iota.
    exact (H2 NZ0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m' SI).
Qed.

(*                         (hand, 1.4): FLUSH_BLOCK(s, 1) with avail_out = 0 returns 3 when pending = 0 and
   wrap = 0 (       -       ); under wrap <> 0 it returns 2, so the return below is the code. As my plain 1.4
   P/Z_slow_misc.slow_fin; SCFGg's g_nraw / g_wrng carry wrap here. *)
Lemma slow_fin : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 -> ds_wrap Z0 <> 0 -> - 2^31 <= ds_wrap Z0 < 2^31 ->
  SKret L flush rest0 lo r fj F fc me Q (if cs_avail_out (ds_strm Z0) =? 0 then 2 else 3) Z0 ->
  SK L flush rest0 lo r fj F fc me Q (symaddr (Symbols.Ubsan.s_deflate_slow + 0x894)%Z) Z0.
Proof using CTX inp.
  intros Q Z0 RNG HW HWR HK. unfold SK. intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' SI.
  (* helpers: bv_unsigned of wz, and sx32 is the identity on a signed 32-bit wrap value *)
  assert (BU : forall w : Z, bv_unsigned (wz w) = w mod 2^64).
  { intro w. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64)%Z. reflexivity. }
  assert (SXW : forall w : Z, - 2^31 <= w < 2^31 -> sx32 (wz w) = wz w).
  { intros w Hw. unfold sx32. rewrite BU. f_equal.
    unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 64)%Z with (2^64)%Z. change (2 ^ Z.of_N 32)%Z with (2^32)%Z.
    change (2 ^ 32 `div` 2)%Z with (2^31)%Z.
    lia. }
  pose proof (sc_lay _ _ _ _ _ _ CTX) as LAY. destruct LAY as [lo_s lo_w lo_p lo_S].
  pose proof SI as (DR & DOUT & BOX & FR & STK & MU & WM & MI).
  destruct DR as [ZS ST]. open_DST ST. open_A GA.
  destruct ZS as (p1 & p2 & p3 & resv & ZC).
  pose proof (rw_cells_read_at usegs m' (dl_As L) _ 0 (C8 (wz (dl_S L))) 8 (wa (dl_As L + 0)) GA ltac:(cells_cbv; reflexivity) ltac:(reflexivity) ltac:(reflexivity)) as RS.
  pose proof (rw_cells_read_at usegs m' (dl_S L) _ 32 (C4 (wz (cs_avail_out (ds_strm Z0)))) 4 (wa (dl_S L + 32)) ZC ltac:(cells_cbv; reflexivity) ltac:(reflexivity) ltac:(reflexivity)) as RA.
  pose proof (rw_cells_read_at usegs m' (dl_As L) _ 40 (C8 (wz (ds_pending Z0))) 8 (wa (dl_As L + 40)) GA ltac:(cells_cbv; reflexivity) ltac:(reflexivity) ltac:(reflexivity)) as RP.
  pose proof (rw_cells_read_at usegs m' (dl_As L) _ 48 (C4 (wz (ds_wrap Z0))) 4 (wa (dl_As L + 48)) GA ltac:(cells_cbv; reflexivity) ltac:(reflexivity) ltac:(reflexivity)) as RW.
  unfold slowR.
  repeat zs.
  assert (NZ : bv_eqb (wz (dl_S L)) (wz 0) = false)
    by (unfold bv_eqb; rewrite !unsigned_lit by lia; cbn; apply Z.eqb_neq; lia).
  rewrite ?NZ. cbv beta iota.
  repeat zs.
  assert (AL : Z.land (dl_S L) 7 = 0) by (al8 (dl_S L); lia).
  rewrite AL.
  replace (bv_eqb (wz 0) (wz 0)) with true by reflexivity.
  cbn [negb]. cbv beta iota.
  repeat zs.
  destruct (Z.eq_dec (cs_avail_out (ds_strm Z0)) 0) as [EZ | NZ0].
  - rewrite EZ in *. replace (bv_eqb (wz 0) (wz 0)) with true by reflexivity. cbv beta iota.
    repeat zs.
    replace (0 =? 0) with true in HK by reflexivity.
    destruct (bv_eqb (wz (ds_pending Z0)) (wz 0)) eqn:EP; cbn [negb]; cbv beta iota.
    + repeat zs.
      destruct (bv_eqb (sx32 (wz (ds_wrap Z0))) (wz 0)) eqn:EW; cbn [negb]; cbv beta iota.
      * exfalso. apply HW.
        rewrite (SXW _ HWR) in EW. unfold bv_eqb in EW. rewrite !BU in EW. apply Z.eqb_eq in EW. lia.
      * repeat zs.
        assert (NW : bv_eqb (wz (ds_wrap Z0)) (wz 0) = false)
          by (unfold bv_eqb; rewrite !BU; apply Z.eqb_neq; intro; apply HW; lia).
        rewrite NW. cbn [negb]. cbv beta iota.
        exact (HK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m' SI).
    + repeat zs.
      exact (HK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m' SI).
  - assert (AV : bv_eqb (wz (cs_avail_out (ds_strm Z0))) (wz 0) = false)
      by (unfold bv_eqb; rewrite !unsigned_lit by lia; cbn; apply Z.eqb_neq; lia).
    rewrite AV. cbv beta iota.
    repeat zs.
    replace (cs_avail_out (ds_strm Z0) =? 0) with false in HK by (symmetry; apply Z.eqb_neq; exact NZ0).
    exact (HK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m' SI).
Qed.

Lemma slow_decide : forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= ds_prev_length X <= 258 -> 0 <= ds_match_length X <= 258 -> 0 <= ds_match_available X <= 1 ->
  (dist_cond X = true ->
   forall (y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
     SINV L flush rest0 lo r fj me X m' ->
     evt usegs Q (MS (slowR L flush r y1 y5 y6 y7 (wz (ds_match_length X)) y11 (wz (ds_prev_length X)) y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate_slow + 0x23c)%Z)) fc None m' (seg_rom usegs))) ->
  (dist_cond X = false -> ds_match_available X <> 0 -> SK L flush rest0 lo r fj F fc me Q (symaddr (Symbols.Ubsan.s_deflate_slow + 0x498)%Z) X) ->
  (dist_cond X = false -> ds_match_available X = 0 -> SK L flush rest0 lo r fj F fc me Q Z_SLOW_AVAIL X) ->
  KD L flush rest0 lo r fj F fc me Q X.
Proof using HFL.
  intros Q X R1 R2 R3 H1 H2 H3.
  unfold KD, Z_SLOW_DECIDE. intros y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' SI.
  pose proof SI as (DR & DOUT & BOX & FR & STK & MU & WM & MI).
  destruct DR as [ZS ST]. open_DST ST. open_A GA.
  pose proof (rw_cells_read_at usegs m' (dl_As L) _ 184 (C4 (wz (ds_prev_length X))) 4 (wa (dl_As L + 184)) GA ltac:(cells_cbv; reflexivity) ltac:(reflexivity) ltac:(reflexivity)) as RP.
  unfold slowR.
  pose proof (rw_cells_read_at usegs m' (dl_As L) _ 168 (C4 (wz (ds_match_available X))) 4 (wa (dl_As L + 168)) GA ltac:(cells_cbv; reflexivity) ltac:(reflexivity) ltac:(reflexivity)) as RA.
  zs. zs.
  lazymatch goal with |- context [if ?c then _ else _] => destruct c eqn:KA end.
  - zify_cond KA; rewrite ?unsigned_lit in KA by lia.
    assert (DF : dist_cond X = false) by (unfold dist_cond; apply Bool.andb_false_iff; left; apply Z.leb_gt; lia).
    zs. zs.
    lazymatch goal with |- context [if ?c then _ else _] => destruct c eqn:KB end.
    + zify_cond KB; rewrite ?unsigned_lit in KB by lia.
      exact (H3 DF ltac:(lia) y1 y5 y6 y7 (wz (ds_match_available X)) y11 (wz (ds_prev_length X)) y13 y14 y15 y16 y17 y28 y29 y30 y31 m' SI).
    + zify_cond KB; rewrite ?unsigned_lit in KB by lia.
      exact (H2 DF ltac:(lia) y1 y5 y6 y7 (wz (ds_match_available X)) y11 (wz (ds_prev_length X)) y13 y14 y15 y16 y17 y28 y29 y30 y31 m' SI).
  - zify_cond KA; rewrite ?unsigned_lit in KA by lia.
    zs.
    lazymatch goal with |- context [if ?c then _ else _] => destruct c eqn:KC end.
    + zify_cond KC; rewrite ?unsigned_lit in KC by lia.
      assert (DF : dist_cond X = false) by (unfold dist_cond; apply Bool.andb_false_iff; right; apply Z.leb_gt; lia).
      zs. zs.
      lazymatch goal with |- context [if ?c then _ else _] => destruct c eqn:KB end.
      * zify_cond KB; rewrite ?unsigned_lit in KB by lia.
        exact (H3 DF ltac:(lia) y1 y5 y6 y7 (wz (ds_match_available X)) y11 (wz (ds_prev_length X)) y13 y14 y15 y16 y17 y28 y29 y30 y31 m' SI).
      * zify_cond KB; rewrite ?unsigned_lit in KB by lia.
        exact (H2 DF ltac:(lia) y1 y5 y6 y7 (wz (ds_match_available X)) y11 (wz (ds_prev_length X)) y13 y14 y15 y16 y17 y28 y29 y30 y31 m' SI).
    + zify_cond KC; rewrite ?unsigned_lit in KC by lia.
      assert (DT : dist_cond X = true) by (unfold dist_cond; apply Bool.andb_true_iff; split; [apply Z.leb_le; lia | apply Z.leb_le; lia]).
      exact (H1 DT y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' SI).
Qed.
End MISC.

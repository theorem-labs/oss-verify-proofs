(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Hf_tailG — deflate_huff's exits at every deflateInit2 geometry, on the UBSan round-trip image
      (                  , roots follow-on DRAFT; the U twin of plain               , proofs ported from        's
      ACCEPTED U Zg_fast_tailG).

    UBSan code (w5u/startup-dis/all.dis):
      AOUT        : strm (null / align checks), avail_out: non-zero back to the head        , zero returns 0;
      TAIL        : flush = 0 returns 0 (       ); else insert = 0 ([sw zero,44(s3)], s + 5932); FINISH goes to FBB
                           , anything else to SYMC        ;
      SYMC        : sym_next = 0 returns 1 (       ), else FBC        ;
      FINB        : (strm checks) 1.4: avail_out != 0 returns 3; else pending or wrap nonzero returns 2, else 3
                    (mmap-port             the 1.3.1 `seqz; xor 3` is gone; see huff_finBG / huff_finB14G);
      FINC        : (strm checks) returns avail_out = 0 ? 0 : 1.
    The statements are plain's, except that FINB / FINC keep the loop's register shape ([HKG]): on this image
    flush_pending is a call, so no s register is scratch.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Hf_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Hf_kit2G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section HTAIL.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs)
  (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.

Local Notation HKq := (HKG L WS HS LB flush rest0 lo r fj F fc me).
Local Notation HKr := (HKretG L WS HS LB flush rest0 lo r fj F fc me).

Lemma huff_aexitG : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 ->
  (cs_avail_out (ds_strm Z0) = 0 -> HKr Q 0 Z0) ->
  (cs_avail_out (ds_strm Z0) <> 0 -> HKq Q Z_HUFF_HEAD Z0) ->
  HKq Q Z_HUFF_AOUT Z0.
Proof using All.
  intros Q Z0 Rao KR KH0.
  unfold HKG. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1 _].
  open_zs ZS. open_A GA. unfold Z_HUFF_AOUT, hufR.
  unfold HKretG, Z_HUFF_EPI in KR. unfold HKG, hufR, Z_HUFF_HEAD in KH0.
  pose proof (lgo_S _ _ _ _ LAY1) as (S0 & S8 & S1).
  zs. zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia. { exfalso. lia. }
  assert (Land7 : Z.land (dl_S L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; lia).
  zs. zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia. { exfalso. lia. }
  zs. zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - eapply (KH0 KB). exact SI.
  - zs. replace (wz (cs_avail_out (ds_strm Z0))) with (wz 0) by (f_equal; lia).
    eapply (KR KB). exact SI.
Qed.

Lemma huff_tailG : forall (Q : machine_state -> Prop) (Y : deflate_state),
  0 <= flush <= 5 ->
  (flush = 0 -> HKr Q 0 Y) ->
  (flush = Z_FINISH -> HKq Q Z_HUFF_FBB (set_insert Y 0)) ->
  (flush <> 0 -> flush <> Z_FINISH -> HKq Q Z_HUFF_SYMC (set_insert Y 0)) ->
  HKq Q Z_HUFF_TAIL Y.
Proof using All.
  intros Q Y HFL K0 KB KC.
  unfold HKG. intros until m'. intros SI. pose proof SI as (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI).
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO].
  open_A GA. open_D GD.
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold hufR, Z_HUFF_TAIL. unfold huff_frame in FR. unfold slow_WG in MU. unfold Z_FINISH in KB, KC.
  unfold HKretG, Z_HUFF_EPI, hufR in K0. unfold HKG, hufR, Z_HUFF_FBB, Z_HUFF_SYMC in KB, KC.
  zstep. if_cases KF0; zify_cond KF0; rewrite ?unsigned_lit in KF0 by lia.
  - zs. zs. eapply (K0 ltac:(lia)). exact SI.
  - name_mem mA.
    pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
    zs. zs. name_mem mB.
    assert (SI' : HINVG L WS HS LB flush rest0 lo r fj me (set_insert Y 0) mB).
    { tr_groupsG MUf WMf.
      split; [split|].
      - exact ZS.
      - constructor; [do 5 eexists; exact GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
          | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
          | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY1 | exact GEO].
      - split; [exact SZ|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
        split; [exact ROOM|].
        split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
    + eapply (KC ltac:(lia) ltac:(lia)). exact SI'.
    + eapply (KB ltac:(lia)). exact SI'.
Qed.

Lemma huff_symCG : forall (Q : machine_state -> Prop) (Z1 : deflate_state),
  0 <= ds_sym_next Z1 < 2^31 ->
  (ds_sym_next Z1 = 0 -> HKr Q 1 Z1) ->
  (ds_sym_next Z1 <> 0 -> HKq Q Z_HUFF_FBC Z1) ->
  HKq Q Z_HUFF_SYMC Z1.
Proof using All.
  intros Q Z1 Rsn K0 KC.
  unfold HKG. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ GD _ _ _ _ _ _ _ _ _ _ _ LAY1 _]. open_D GD. open_A GA.
  unfold Z_HUFF_SYMC, hufR.
  unfold HKretG, Z_HUFF_EPI, hufR in K0. unfold HKG, hufR, Z_HUFF_FBC in KC.
  zs. zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
  - zs. eapply (K0 ltac:(lia)). exact SI.
  - eapply (KC ltac:(lia)). exact SI.
Qed.

(* mmap-port           , UBSan 1.4: FINB         (strm's null / align checks), lw a0,32(a0) (avail_out); beqz a0 ->        ;
   else li a0,3; j EPI.                                                                                               ;
   else           (li a0,3; j EPI).  As plain ZL2D3/Hf_tailG: huff_finBG takes wrap <> 0 (the 1.3.1 answer code), and
   huff_finB14G is the 1.4 model's answer code. *)
Lemma huff_finBG : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 ->
  ds_wrap Z0 <> 0 -> - 2^31 <= ds_wrap Z0 < 2^31 ->
  HKr Q (if cs_avail_out (ds_strm Z0) =? 0 then 2 else 3) Z0 ->
  HKq Q Z_HUFF_FINB Z0.
Proof using All.
  intros Q Z0 Rao W0 Rw KR.
  unfold HKG. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1 _].
  open_zs ZS. open_A GA. unfold Z_HUFF_FINB, hufR.
  unfold HKretG, Z_HUFF_EPI, hufR in KR.
  pose proof (lgo_S _ _ _ _ LAY1) as (S0 & S8 & S1).
  assert (Land7 : Z.land (dl_S L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; lia).
  zs. zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia. { exfalso. lia. }
  zs. zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia. { exfalso. lia. }
  zs. zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - replace (cs_avail_out (ds_strm Z0) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; lia).
    zs. zs. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    + eapply KR. exact SI.
    + zs. zstep. if_cases K3; zify_cond K3.
      * eapply KR. exact SI.
      * exfalso. apply W0. Z.div_mod_to_equations. lia.
  - replace (cs_avail_out (ds_strm Z0) =? 0) with false in KR by (symmetry; apply Z.eqb_neq; lia).
    zs. zstep. eapply KR. exact SI.
Qed.

Lemma huff_finB14G : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 ->
  0 <= ds_pending Z0 < 2^64 -> - 2^31 <= ds_wrap Z0 < 2^31 ->
  HKr Q (if cs_avail_out (ds_strm Z0) =? 0 then (if negb (ds_pending Z0 =? 0) || negb (ds_wrap Z0 =? 0) then 2 else 3) else 3) Z0 ->
  HKq Q Z_HUFF_FINB Z0.
Proof using All.
  intros Q Z0 Rao Rp Rw KR.
  unfold HKG. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1 _].
  open_zs ZS. open_A GA. unfold Z_HUFF_FINB, hufR.
  unfold HKretG, Z_HUFF_EPI, hufR in KR.
  pose proof (lgo_S _ _ _ _ LAY1) as (S0 & S8 & S1).
  assert (Land7 : Z.land (dl_S L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; lia).
  zs. zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia. { exfalso. lia. }
  zs. zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia. { exfalso. lia. }
  zs. zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - replace (cs_avail_out (ds_strm Z0) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; lia).
    zs. zs. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    + replace (ds_pending Z0 =? 0) with false in KR by (symmetry; apply Z.eqb_neq; Z.div_mod_to_equations; lia).
      eapply KR. exact SI.
    + replace (ds_pending Z0 =? 0) with true in KR by (symmetry; apply Z.eqb_eq; Z.div_mod_to_equations; lia).
      zs. zstep. if_cases K3; zify_cond K3.
      * replace (ds_wrap Z0 =? 0) with false in KR by (symmetry; apply Z.eqb_neq; Z.div_mod_to_equations; lia).
        eapply KR. exact SI.
      * replace (ds_wrap Z0 =? 0) with true in KR by (symmetry; apply Z.eqb_eq; Z.div_mod_to_equations; lia).
        zs. zs. zstep. eapply KR. exact SI.
  - replace (cs_avail_out (ds_strm Z0) =? 0) with false in KR by (symmetry; apply Z.eqb_neq; lia).
    zs. zstep. eapply KR. exact SI.
Qed.

Lemma huff_finCG : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 ->
  HKr Q (if cs_avail_out (ds_strm Z0) =? 0 then 0 else 1) Z0 ->
  HKq Q Z_HUFF_FINC Z0.
Proof using All.
  intros Q Z0 Rao KR.
  unfold HKG. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1 _].
  open_zs ZS. open_A GA. unfold Z_HUFF_FINC, hufR.
  unfold HKretG, Z_HUFF_EPI, hufR in KR.
  pose proof (lgo_S _ _ _ _ LAY1) as (S0 & S8 & S1).
  assert (Land7 : Z.land (dl_S L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; lia).
  zs. zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia. { exfalso. lia. }
  zs. zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia. { exfalso. lia. }
  zs. zstep. if_cases KAO; zify_cond KAO; rewrite ?unsigned_lit in KAO by lia.
  - replace (wz (cs_avail_out (ds_strm Z0))) with (wz (if cs_avail_out (ds_strm Z0) =? 0 then 0 else 1))
      by (replace (cs_avail_out (ds_strm Z0) =? 0) with true by (symmetry; apply Z.eqb_eq; lia); f_equal; lia).
    eapply KR. exact SI.
  - zs. replace (wz 1) with (wz (if cs_avail_out (ds_strm Z0) =? 0 then 0 else 1))
      by (replace (cs_avail_out (ds_strm Z0) =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
    eapply KR. exact SI.
Qed.
End HTAIL.

(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2D3.Dp4_hdrG — deflate()'s zlib header on rt292 at strategy 0..4 and every windowBits 9..15 (D6 at every
    geometry;                        )

    Live [ZL2D3.Dp4_hdr] (md5                                 ) over mmap-port's deflate-arms kit G (DINVG / DKHG /
    DKLG / DKG, flush_pending_specG), with the window bits free in 9..15 instead of pinned to 15.  The code forms the
    header as [(w_bits << 12) - 30720] (       ..       : CMF = 8 + 16 * (w_bits - 8)); the model's [zhdr_st] writes
    [putShortMSB] of [hdrG w_bits level_flags preset].  [zhdr_eqgG] states [zhdr_st] with the two header bytes as
    [Z.shiftr hdrG 8] / [Z.land hdrG 255] (no case split: it is [zhdr_st] unfolded).  The header word
    stays a variable in the walk; the facts about it are computed for each of the seven window sizes.  NEW; live
    Dp4_hdr unchanged. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_arms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_put4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_flushpend.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_hdr.
(* 1.4 (                       ): the non-G ZL2D3.Dp4_hdr is no longer imported (rt14v5 has no 1.4 .vo of it, and it
   is outside live's Proof cone); its two definitions used here are restated below, word for word. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_armsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_flushpendG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_put4G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** word for word ZL2D3.Dp4_hdr's (live, mine) *)
Definition hflags4 (X : deflate_state) : Z := if 1 <? ds_strategy X then 0 else hflags X.

Lemma hflags4_range : forall X, hflags4 X = 0 \/ hflags4 X = 1 \/ hflags4 X = 2 \/ hflags4 X = 3.
Proof. intros X. unfold hflags4. destruct (1 <? ds_strategy X); [tauto|]. apply hflags_range. Qed.

Ltac pbsH ARR A idx v RNG := lazymatch type of ARR with u8arr _ _ _ (av8 ?a ?n) => pb_store ARR a n A idx v RNG end.

(** the zlib header word of [zhdr_st] at window bits [w], level flags [f], preset dictionary [p] *)
Definition hdrG (w f : Z) (p : bool) : Z :=
  let h := Z.lor (Z.shiftl (Z_DEFLATED + Z.shiftl (w - 8) 4) 8) (Z.shiftl f 6) in
  let h := if p then Z.lor h PRESET_DICT else h in
  h + (31 - h mod 31).

(** A fact about the header's bits: true for each window size and each value of the level flags. *)
Local Ltac hdr_bits X W7 F4 Ec :=
  rewrite ?Ec; revert W7 F4; generalize (ds_w_bits X) (hflags4 X); clear; intros w f W7 F4;
  destruct W7 as [->|[->|[->|[->|[->|[->| ->]]]]]]; destruct F4 as [->|[->|[->| ->]]]; vm_compute; reflexivity.
(** The code divides the header word by 31 with a multiplication and shifts; the last one is by 4. *)
Local Ltac hdr_quot X W7 F4 Ec :=
  match goal with |- context [Z.shiftr ?q 4] => match q with context [Z.lor (Z.lor ?a ?b) ?d] =>
    replace (Z.shiftr q 4) with (Z.lor (Z.lor a b) d / 31) by (hdr_bits X W7 F4 Ec) end end.

Lemma zhdr_eqgG : forall s, 0 <= ds_strategy s <= 4 ->
  zhdr_st s =
  (let s2 := put_byte (put_byte s (Z.shiftr (hdrG (ds_w_bits s) (hflags4 s) (negb (ds_strstart s =? 0))) 8))
                      (Z.land (hdrG (ds_w_bits s) (hflags4 s) (negb (ds_strstart s =? 0))) 255) in
   let s3 := if ds_strstart s =? 0 then s2 else put_adler s2 in
   set_status (set_strm s3 (cset_adler (ds_strm s3) adler32_init)) BUSY_STATE).
Proof.
  intros s SG. unfold zhdr_st.
  replace (if (Z_HUFFMAN_ONLY <=? ds_strategy s) || (ds_level s <? 2) then 0 else if ds_level s <? 6 then 1 else if ds_level s =? 6 then 2 else 3)
    with (hflags4 s)
    by (unfold hflags4, hflags, Z_HUFFMAN_ONLY; destruct (Z.leb_spec 2 (ds_strategy s));
        [ replace (1 <? ds_strategy s) with true by (symmetry; apply Z.ltb_lt; lia)
        | replace (1 <? ds_strategy s) with false by (symmetry; apply Z.ltb_ge; lia) ]; reflexivity).
  cbv zeta. change (ds_strstart (putShortMSB s ?h)) with (ds_strstart s).
  unfold putShortMSB, hdrG. cbv zeta. destruct (ds_strstart s =? 0); cbn [negb]; cbv iota; reflexivity.
Qed.

Section HDRG4G.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmtG.

Lemma defl_hdrg4G : forall (Q : machine_state -> Prop) (X : deflate_state),
  ds_wrap X = 1 -> 9 <= ds_w_bits X <= 15 -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 ->
  0 <= ds_strstart X < 2^31 -> 0 <= ds_pending X -> ds_pending X + 6 <= 4 * LB -> ds_lit_bufsize X = LB ->
  0 <= cs_adler (ds_strm X) < 2^64 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  fp_ok (zhdr_st X) -> ds_status (flush_pending (zhdr_st X)) = 113 -> 0 <= ds_pending (flush_pending (zhdr_st X)) < 2^64 ->
  Box (length (cs_out_rev (ds_strm (flush_pending (zhdr_st X)))) <= length rest0)%nat ->
  (ds_pending (flush_pending (zhdr_st X)) <> 0 -> DKLG L WS HS LB flush rest0 lo r F fc me Q (flush_pending (zhdr_st X))) ->
  (ds_pending (flush_pending (zhdr_st X)) = 0 -> DKG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate + 0xcc4)%Z) (flush_pending (zhdr_st X))) ->
  DKHG L WS HS LB flush rest0 lo r F fc me Q X.
Proof using L WS HS LB flush inp rest0 lo r F fc me CTX HTFB.
  intros Q X WR WB LV SG RSS RP0 RP6 LBS RAD RAO FPOK STF RPF ROOMF KL K90.
  unfold DKHG. intros until m'. intros (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  pose proof (zhdr_eqgG X SG) as EH. cbv zeta in EH.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO].
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_zs ZS. open_A GA. open_pendG Gpend. pose proof (lng_pend _ LENS) as Lpend.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold deflR. unfold defl_frame in FR. unfold defl_WG in MU.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 4 * LB)] m') as MUf. pose proof (wmono_refl psegs m') as WMf.
  assert (RW : - 2^31 <= ds_wrap X < 2^31) by lia. assert (RWB : - 2^31 <= ds_w_bits X < 2^31) by lia.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  assert (W7 : ds_w_bits X = 9 \/ ds_w_bits X = 10 \/ ds_w_bits X = 11 \/ ds_w_bits X = 12 \/ ds_w_bits X = 13
               \/ ds_w_bits X = 14 \/ ds_w_bits X = 15) by lia.

  assert (C_D74 : forall (s3 : deflate_state) (z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z18 z19 z21 z22 z28 z29 z30 z31 : word) (mm : mem),
    zhdr_st X = set_status (set_strm s3 (cset_adler (ds_strm s3) adler32_init)) BUSY_STATE ->
    ds_lit_bufsize s3 = LB -> ds_strm s3 = ds_strm X ->
    DINVG L WS HS LB rest0 lo r me s3 mm ->
    evt psegs Q (MS (deflR L flush r z1 z5 z6 z7 (wz (dl_S L)) z11 z12 z13 z14 z15 z16 z17 z18 z19 z21 z22 z28 z29 z30 z31)
                    F (wz (symaddr (Symbols.Plain.s_deflate + 0x2f8)%Z)) fc None mm (seg_rom psegs))).
  { clear GA Gpend ZS FR STK MU WM MUf WMf DOUT ROOM GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead LENS Lpend.
    intros s3 z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z18 z19 z21 z22 z28 z29 z30 z31 mm EH3 LBS3 ES3 (DR3 & SZ3 & DOUT3 & ROOM3 & FR3 & STK3 & MU3 & WM3 & MI3).
    destruct DR3 as [ZS3 ST3]. destruct ST3 as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS3 LAY3 GEO3].
    pose proof SZ3 as (SZ3w & SZ3h & SZ3l). pose proof (geoG_ranges _ GEO3) as (Rgw3 & Rgh3 & Rgl3).
    open_zs ZS3. open_A GA.
    unfold deflR. unfold defl_frame in FR3. unfold defl_WG in MU3.
    pose proof (munch_refl [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] mm) as MUf. pose proof (wmono_refl psegs mm) as WMf.
    do 5 zs.
    call (adler32_null_spec).
    1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ eassumption. }
    do 5 zs.
    name_mem mC. tr_groupsG MUf WMf.
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
    assert (DRH : DREPG mC L (zhdr_st X)).
    { rewrite EH3. split.
      - dsred. do 4 eexists. unfold zs_call_cells, zs_priv_cells, adler32_init. cbn [app]. dsred. close_cells ZS3.
      - constructor; [do 5 eexists; unfold dsA_cells, BUSY_STATE; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS3 | exact LAY3| exact GEO3]. }
    assert (SZH : dszG (zhdr_st X) WS HS LB) by (rewrite EH3; exact SZ3).
    assert (DOH : dout mC L rest0 (ds_strm (zhdr_st X))).
    { rewrite EH3. dsred. apply (dout_munch _ mm mC L rest0 _ DOUT3 ROOM3 MUf WMf); cbn [disjoint_from]; slia. }
    clear ZS3 GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUf WMf.
    call (flush_pending_specG HTFB L WS HS LB (zhdr_st X) rest0 (zlength inp) lo).
    1:{ exact DRH. } 1:{ exact SZH. } 1:{ exact DOH. } 1:{ eassumption. } 1:{ rewrite ESP. exact STK3. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. unfold dlay_belowG. lia. }
    1:{ exact IO. } 1:{ exact FPOK. } 1:{ rewrite EH3. dsred. rewrite ES3. exact RAO. }
    1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. }
    name_mem mD.
    lazymatch goal with H : stk psegs mD _ _ |- _ => rename H into STKF end. rewrite ESP in STKF.
    lazymatch goal with H : DREPG mD L _ |- _ => rename H into DRF end.
    lazymatch goal with H : dszG (flush_pending _) _ _ _ |- _ => rename H into SZF end.
    lazymatch goal with H : dout mD L _ _ |- _ => rename H into DOF end.
    assert (DIF : DINVG L WS HS LB rest0 lo r me (flush_pending (zhdr_st X)) mD).
    { split; [exact DRF|]. split; [exact SZF|]. split; [exact DOF|]. split; [exact ROOMF|]. split; [exact FR3|]. split; [exact STKF|]. split; [exact MU3|]. split; [exact WM3| eassumption]. }
    destruct DRF as [_ STF']. destruct STF' as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]. open_A GA.
    assert (RSTF : - 2^31 <= ds_status (flush_pending (zhdr_st X)) < 2^31) by lia.
    zs. zstep. if_cases KP; zify_cond KP; rewrite ?unsigned_lit in KP by lia.
    - unfold DKLG, deflR in KL. eapply (KL ltac:(lia)). exact DIF.
    - zs. rewrite STF. zs. zs.
      zs. zstep. closed_br. zs. zstep. closed_br. zs. zstep. closed_br. zs. zstep. closed_br. zs.
      unfold DKG, deflR in K90. eapply (K90 ltac:(lia)). exact DIF. }

  (* the join at        : the header base [(w_bits << 12) - 30720] in a1, level_flags << 6 in a3 *)
  assert (JN : forall (v14 : word) (c : Z), c = 4096 * ds_w_bits X - 30720 ->
    evt psegs Q (MS (deflR L flush r y1 y5 y6 y7 (wz (dl_S L)) (wz c) (wz (ds_pending X)) (wz (64 * hflags4 X)) v14 (wz 1) y16 y17 y18 y19 y21 y22 y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Plain.s_deflate + 0x1fc)%Z)) fc None m' (seg_rom psegs))).
  { intros v14 c Ec. unfold deflR. pose proof (hflags4_range X) as F4.
    destruct (Z.eq_dec (ds_strstart X) 0) as [SS0|SSN].
    - replace (ds_strstart X =? 0) with true in EH by (symmetry; apply Z.eqb_eq; exact SS0).
      do 5 zs.
      (rewrite SS0; do 6 zs; change (Z.b2z (0 <? 0)) with 0; zs).
      pbsH Gpend (dl_Ab L) (ds_pending X) (wrap8 (Z.shiftr (hdrG (ds_w_bits X) (hflags4 X) false) 8))
        ltac:(hdr_bits X W7 F4 Ec).
      do 12 zs. hdr_quot X W7 F4 Ec. do 6 zs.
      pbsH Gpend (dl_Ab L) (ds_pending X + 1) (wrap8 (Z.land (hdrG (ds_w_bits X) (hflags4 X) false) 255))
        ltac:(hdr_bits X W7 F4 Ec).
      (zs; rewrite SS0; zstep; closed_br).
      (name_mem mB; tr_groupsG MUf WMf).
      (eapply (C_D74 (put_byte (put_byte X (Z.shiftr (hdrG (ds_w_bits X) (hflags4 X) false) 8))
                                    (Z.land (hdrG (ds_w_bits X) (hflags4 X) false) 255)));
            [exact EH| exact LBS| reflexivity|]).
      (split; [split; [ unfold put_byte; dsred; do 4 eexists; exact ZS
                           | unfold put_byte;
                             constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                                          | exact Gwin| exact Gprev| exact Ghead| unfold dpendG; dsred; exact Gpend| close_lens_set LENS | exact LAY1| exact GEO] ]
                   | split; [exact SZ|];
                     split; [unfold put_byte; dsred; apply (dout_munch _ m' mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|];
                     split; [unfold put_byte; dsred; exact ROOM|];
                     split; [exact FR|]; split; [exact STK|]; split; [exact MU|]; split; [exact WM| eassumption] ]).
    - replace (ds_strstart X =? 0) with false in EH by (symmetry; apply Z.eqb_neq; exact SSN).
      do 5 zs.
      (do 6 zs; replace (0 <? ds_strstart X) with true by (symmetry; apply Z.ltb_lt; lia); change (Z.b2z true) with 1;
        zs).
      pbsH Gpend (dl_Ab L) (ds_pending X) (wrap8 (Z.shiftr (hdrG (ds_w_bits X) (hflags4 X) true) 8))
        ltac:(hdr_bits X W7 F4 Ec).
      do 12 zs. hdr_quot X W7 F4 Ec. do 6 zs.
      pbsH Gpend (dl_Ab L) (ds_pending X + 1) (wrap8 (Z.land (hdrG (ds_w_bits X) (hflags4 X) true) 255))
        ltac:(hdr_bits X W7 F4 Ec).
      (zs; zstep; if_cases KDI; zify_cond KDI; rewrite ?unsigned_lit in KDI by lia; [exfalso; lia|]; clear KDI).
      zs.
      (name_mem mB; tr_groupsG MUf WMf).
      (eapply (defl_put4G L WS HS LB flush inp rest0 lo r F fc me CTX Q
                      (put_byte (put_byte X (Z.shiftr (hdrG (ds_w_bits X) (hflags4 X) true) 8))
                                (Z.land (hdrG (ds_w_bits X) (hflags4 X) true) 255)) (symaddr (Symbols.Plain.s_deflate + 0x288)%Z)); [left; reflexivity| | | | |];
            [ split; [split; [ unfold put_byte; dsred; do 4 eexists; exact ZS
                             | unfold put_byte;
                               constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                                            | exact Gwin| exact Gprev| exact Ghead| unfold dpendG; dsred; exact Gpend| close_lens_set LENS | exact LAY1| exact GEO] ]
                     | split; [exact SZ|];
                       split; [unfold put_byte; dsred; apply (dout_munch _ m' mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|];
                       split; [unfold put_byte; dsred; exact ROOM|];
                       split; [exact FR|]; split; [exact STK|]; split; [exact MU|]; split; [exact WM| eassumption] ]
            | unfold put_byte; dsred; lia
            | unfold put_byte; dsred; lia
            | unfold put_byte; dsred; exact RAD
            | intros z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z18 z19 z21 z22 z28 z29 z30 z31 mm DI4;
              eapply (C_D74 (put_adler (put_byte (put_byte X (Z.shiftr (hdrG (ds_w_bits X) (hflags4 X) true) 8))
                                                 (Z.land (hdrG (ds_w_bits X) (hflags4 X) true) 255))));
              [exact EH| unfold put_adler, putShortMSB, put_byte; dsred; exact LBS| reflexivity| exact DI4] ]). }

  zs. zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia; [exfalso; lia|]. clear K1.
  zs. zs. zs.
  zs; zs; zs; zs.
  match goal with |- context [wz (Z.shiftl ?a ?b + ?d)] =>
    replace (wz (Z.shiftl a b + d)) with (wz (4096 * a - 30720))
      by (revert W7; generalize (ds_w_bits X); clear; intros w [->|[->|[->|[->|[->|[->| ->]]]]]]; apply bv_eq;
        vm_compute; reflexivity)
  end.

  (* the strategy test (       ): taken at strategy 2..4, where level_flags is 0 (       ); live's text
     as one structured tactic *)
  (zstep; if_cases KSG; zify_cond KSG; rewrite ?signed_wz in KSG by lia;
        [ zs;
          match goal with |- evt _ _ (MS (TNode (TNode _ _ (TNode _ _ (TNode _ (Some (wz ?c)) _))) None _) _ _ _ _ _ _) =>
            replace (wz c) with (wz (64 * hflags4 X))
              by (f_equal; unfold hflags4; replace (1 <? ds_strategy X) with true by (symmetry; apply Z.ltb_lt; lia); cbv iota; lia)
          end;
          eapply JN; reflexivity
        | zs; zs; zstep; if_cases KL2; zify_cond KL2; rewrite ?signed_wz in KL2 by lia;
          [ zs; zstep; if_cases KL6; zify_cond KL6; rewrite ?unsigned_lit in KL6 by lia;
            [ zstep; if_cases KE6; zify_cond KE6; rewrite ?unsigned_lit in KE6 by lia; [ zs; zs; zs | zs; zs; zs; zs ]
            | zs; zs ]
          | zs ];
          match goal with |- evt _ _ (MS (TNode (TNode _ _ (TNode _ _ (TNode _ (Some (wz ?c)) _))) None _) _ _ _ _ _ _) =>
            replace (wz c) with (wz (64 * hflags4 X))
              by (f_equal; unfold hflags4, hflags; replace (1 <? ds_strategy X) with false by (symmetry; apply Z.ltb_ge; lia); cbv iota;
                  destruct (Z.ltb_spec (ds_level X) 2); [lia|]; destruct (Z.ltb_spec (ds_level X) 6); [lia|]; destruct (Z.eqb_spec (ds_level X) 6); lia)
          end;
          eapply JN; reflexivity ]).
Qed.
End HDRG4G.

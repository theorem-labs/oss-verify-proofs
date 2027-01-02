(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Zg_fast_tailG — U G copy of                      at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(* gp-strip (                  ): live W5V/U/Zg_fast_tail.v md5                                 , record proofs -> DEV STUB (record-base) *)
(*                   (u5/gfix22): this text = the r11/r12 copy md5          with fast_tail1G and fast_finBG re-walked at 1.4
   from the 1.4 base W5V/U/Zg_fast_tail.v md5                                  (finBG takes the base's wrap premises). *)
(*                   (u5/gfix26): + fast_finB14G (the G form without `ds_wrap <> 0`, as ASan's W5R fb14); pkg-g4-r1's
   tailG 9bdbcd1c otherwise unchanged. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_fw_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fw_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5V.U.Zg_fast_tail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section FTAIL.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.

Local Notation FKq := (FKG L WS HS LB flush rest0 lo r fj F fc me).
Local Notation FKr := (FKretG L WS HS LB flush rest0 lo r fj F fc me).

Lemma fast_aexitG : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 ->
  (cs_avail_out (ds_strm Z0) = 0 -> FKr Q 0 Z0) ->
  (cs_avail_out (ds_strm Z0) <> 0 -> FKq Q Z_FAST_HEAD Z0) ->
  FKq Q Z_FAST_AOUT Z0.
Proof using All.
  intros Q Z0 Rao KR KH0.
  unfold FKG. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1 _].
  open_zs ZS. open_A GA. unfold Z_FAST_AOUT, fastR.
  unfold FKretG, Z_FAST_EPI in KR. unfold FKG, fastR, Z_FAST_HEAD in KH0.
  pose proof (lgo_S _ _ _ _ LAY1) as (S0 & S8 & S1).
  zs. zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia. { exfalso. lia. }
  assert (Land7 : Z.land (dl_S L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; lia).
  zs. zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia. { exfalso. lia. }
  zs. zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - eapply (KH0 KB). exact SI.
  - zs. replace (wz (cs_avail_out (ds_strm Z0))) with (wz 0) by (f_equal; lia).
    eapply (KR KB). exact SI.
Qed.


Lemma fast_tail1G : forall (Q : machine_state -> Prop) (Y : deflate_state),
  0 <= ds_strstart Y <= 2 * WS -> 0 <= flush <= 5 ->
  (flush = Z_FINISH -> forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
     FINVG L WS HS LB flush rest0 lo r fj me (tail_st Y) m' ->
     evt usegs Q (MS (fastR L flush r y1 y5 y6 y7 (wz (ds_strstart (tail_st Y))) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz Z_FAST_FBB) fc None m' (seg_rom usegs))) ->
  (flush <> Z_FINISH -> forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
     FINVG L WS HS LB flush rest0 lo r fj me (tail_st Y) m' ->
     evt usegs Q (MS (fastR L flush r y1 y5 y6 y7 (wz (ds_strstart (tail_st Y))) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz Z_FAST_SYMC) fc None m' (seg_rom usegs))) ->
  FKq Q Z_FAST_TAIL Y.
Proof using All.
  intros Q Y Rss HFL HK HKD.
  unfold FKG. intros until m'. intros (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI).
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO].
  open_A GA. open_D GD.
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl). rewrite SZw in Rgw.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold fastR, Z_FAST_TAIL. unfold fast_frame in FR. unfold slow_WG in MU. unfold Z_FINISH in HK, HKD.
  unfold fastR, Z_FAST_FBB, Z_FAST_SYMC in HK, HKD.
  name_mem mA.
  (*                   (gfix22): the 1.4 walk of the tail, as the 1.4 base W5V/U/Zg_fast_tail (        ) steps it:
     the munch reaches dl_As L + 5968, the cut is at        with x13 = 4, both K2 arms take one more zs, and the
     tail ends `zs. name_mem mB. zstep.`; the D group closes with 5 hidden lists (1.4). *)
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  zs. zs. zs. zstep.
  eapply (evt_cut usegs (fun ms' => ms' = MS (fastR L flush r y1 y5 y6 y7 (wz (ds_strstart Y)) (wz (if ds_strstart Y <? 2 then ds_strstart Y else 2)) (wz 4)
                                                  y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate_fast + 0x610)%Z)) fc None mA (seg_rom usegs))).
  { if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    - zs. apply evt_done. unfold fastR. assert (E : (ds_strstart Y <? 2) = true) by (apply Z.ltb_lt; lia). rewrite E. reflexivity.
    - zs. zs. apply evt_done. unfold fastR. assert (E : (ds_strstart Y <? 2) = false) by (apply Z.ltb_ge; lia). rewrite E. reflexivity. }
  intros ms' ->. unfold fastR.
  zs. name_mem mB. zstep.
  assert (SI : FINVG L WS HS LB flush rest0 lo r fj me (tail_st Y) mB).
  { tr_groupsG MUf WMf.
    split; [split|].
    - exact ZS.
    - unfold tail_st. change (MIN_MATCH - 1) with 2. constructor; [do 5 eexists; exact GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY1 | exact GEO].
    - split; [unfold tail_st; exact SZ|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
      split; [exact ROOM|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  replace (wz (ds_strstart Y)) with (wz (ds_strstart (tail_st Y))) by reflexivity.
  if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
  - eapply (HKD ltac:(lia)). exact SI.
  - eapply (HK ltac:(lia)). exact SI.
Qed.



Lemma fast_symCG : forall (Q : machine_state -> Prop) (Z1 : deflate_state),
  0 <= ds_sym_next Z1 < 2^31 ->
  (ds_sym_next Z1 = 0 -> FKr Q 1 Z1) ->
  (ds_sym_next Z1 <> 0 -> forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
     FINVG L WS HS LB flush rest0 lo r fj me Z1 m' ->
     evt usegs Q (MS (fastR L flush r y1 y5 y6 y7 (wz (ds_strstart Z1)) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz Z_FAST_FBC) fc None m' (seg_rom usegs))) ->
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    FINVG L WS HS LB flush rest0 lo r fj me Z1 m' ->
    evt usegs Q (MS (fastR L flush r y1 y5 y6 y7 (wz (ds_strstart Z1)) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz Z_FAST_SYMC) fc None m' (seg_rom usegs)).
Proof using All.
  intros Q Z1 Rsn K0 KC.
  intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ GD _ _ _ _ _ _ _ _ _ _ _ LAY1 _]. open_D GD. open_A GA. unfold Z_FAST_SYMC, fastR.
  unfold FKretG, Z_FAST_EPI, fastR in K0. unfold fastR, Z_FAST_FBC in KC.
  pose proof (lgo_S _ _ _ _ LAY1) as (S0 & S8 & S1).
  assert (Land7 : Z.land (dl_S L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; lia).
  zs. zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
  - zs. eapply (K0 ltac:(lia)). exact SI.
  - eapply (KC ltac:(lia)). exact SI.
Qed.

(* 1.4 (zl14-cmp, the 1.4 base's note): FLUSH_BLOCK(s, 1)'s finish test is `avail_out == 0 && (pending != 0 || wrap != 0)`
   for finish_started (2), else finish_done (3) (       ..       ; 1.3.1 computed `avail_out == 0 ? 2 : 3` branch-free).
   Under wrap <> 0 the two agree, so the statement keeps the code and takes wrap <> 0 as a premise (as the plain port).
                     (gfix22): the 1.4 walk from the base W5V/U/Zg_fast_tail (        ), at the G record. *)
Lemma fast_finBG : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 -> ds_wrap Z0 <> 0 -> - 2^31 <= ds_wrap Z0 < 2^31 ->
  FKr Q (if cs_avail_out (ds_strm Z0) =? 0 then 2 else 3) Z0 ->
  FKq Q Z_FAST_FINB Z0.
Proof using All.
  intros Q Z0 Rao W0 Rw KR.
  unfold FKG. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1 _].
  open_zs ZS. open_A GA. unfold Z_FAST_FINB, fastR.
  unfold FKretG, Z_FAST_EPI, fastR in KR.
  pose proof (lgo_S _ _ _ _ LAY1) as (S0 & S8 & S1).
  zs. zstep. if_cases KN; zify_cond KN; rewrite ?unsigned_lit in KN by lia.
  - exfalso. lia.
  - zs. zstep. if_cases KA; zify_cond KA; rewrite ?unsigned_lit in KA by lia.
    + exfalso. replace 7 with (Z.ones 3) in KA by reflexivity. rewrite Z.land_ones in KA by lia.
      apply KA. change (2^3) with 8. lia.
    + zs. zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
      * replace (cs_avail_out (ds_strm Z0) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; lia).
        zs. zs. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
        -- eapply KR. exact SI.
        -- zs. zstep. if_cases K3; zify_cond K3.
           ++ eapply KR. exact SI.
           ++ exfalso. apply W0. Z.div_mod_to_equations. lia.
      * replace (cs_avail_out (ds_strm Z0) =? 0) with false in KR by (symmetry; apply Z.eqb_neq; lia).
        zs. zs. eapply KR. exact SI.
Qed.

(*                   (u5/gfix26): the 1.4-model arm at G, as ASan's W5R/P Zg_fast_tailG.fast_finB14G (mmap-port fb14):
   no `ds_wrap <> 0` premise, so it covers raw deflate (wrap 0), which the UBSan G top (D6: raw, zlib, gzip) reaches.
   The exit code is the 1.4 model's FLUSH_BLOCK(s, 1) answer; the walk is fast_finBG's 1.4 walk above. *)
Lemma fast_finB14G : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 -> 0 <= ds_pending Z0 < 2^64 -> - 2^31 <= ds_wrap Z0 < 2^31 ->
  FKr Q (if cs_avail_out (ds_strm Z0) =? 0 then (if negb (ds_pending Z0 =? 0) || negb (ds_wrap Z0 =? 0) then 2 else 3) else 3) Z0 ->
  FKq Q Z_FAST_FINB Z0.
Proof using All.
  intros Q Z0 Rao Rp Rw KR.
  unfold FKG. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1 _].
  open_zs ZS. open_A GA. unfold Z_FAST_FINB, fastR.
  unfold FKretG, Z_FAST_EPI, fastR in KR.
  pose proof (lgo_S _ _ _ _ LAY1) as (S0 & S8 & S1).
  zs. zstep. if_cases KN; zify_cond KN; rewrite ?unsigned_lit in KN by lia.
  - exfalso. lia.
  - zs. zstep. if_cases KA; zify_cond KA; rewrite ?unsigned_lit in KA by lia.
    + exfalso. replace 7 with (Z.ones 3) in KA by reflexivity. rewrite Z.land_ones in KA by lia.
      apply KA. change (2^3) with 8. lia.
    + zs. zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
      * replace (cs_avail_out (ds_strm Z0) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; lia).
        zs. zs. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
        -- replace (ds_pending Z0 =? 0) with false in KR by (symmetry; apply Z.eqb_neq; Z.div_mod_to_equations; lia).
           eapply KR. exact SI.
        -- replace (ds_pending Z0 =? 0) with true in KR by (symmetry; apply Z.eqb_eq; Z.div_mod_to_equations; lia).
           zs. zstep. if_cases K3; zify_cond K3.
           ++ replace (ds_wrap Z0 =? 0) with false in KR by (symmetry; apply Z.eqb_neq; Z.div_mod_to_equations; lia).
              eapply KR. exact SI.
           ++ replace (ds_wrap Z0 =? 0) with true in KR by (symmetry; apply Z.eqb_eq; Z.div_mod_to_equations; lia).
              first [ (eapply KR; exact SI) | (zs; eapply KR; exact SI) | (zs; zs; eapply KR; exact SI)
                    | (zstep; eapply KR; exact SI) | (zs; zstep; eapply KR; exact SI) | (zs; zs; zstep; eapply KR; exact SI) ].
      * replace (cs_avail_out (ds_strm Z0) =? 0) with false in KR by (symmetry; apply Z.eqb_neq; lia).
        zs. zs. eapply KR. exact SI.
Qed.


Lemma fast_finCG : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 ->
  FKr Q (if cs_avail_out (ds_strm Z0) =? 0 then 0 else 1) Z0 ->
  FKq Q Z_FAST_FINC Z0.
Proof using All.
  intros Q Z0 Rao KR.
  unfold FKG. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1 _].
  open_zs ZS. open_A GA. unfold Z_FAST_FINC, fastR.
  unfold FKretG, Z_FAST_EPI, fastR in KR.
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

End FTAIL.

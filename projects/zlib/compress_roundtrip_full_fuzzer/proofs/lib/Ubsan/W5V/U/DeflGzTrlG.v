(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.DeflGzTrlG - the U twin (UBSan round-trip image RtImageU) of plain live                    (md5 of record in the unit table),
    drafted by                           r2            (          s3   , step 2): imports to the U kits; the
    deflate() register file is the s3-free [deflR3] (W5V/U/Z_defl_kitG3; s2, s5 .. s8 fixed as in W5V);
    image proofs stubbed; addresses and U-only premises by hand from the GzUW donor (w5u/guw1, RT
    addresses).  NEW. *)

(** * ZL2D6.DeflGzTrlG — deflate()'s gzip trailer at every deflateInit2 geometry: live ZL2D6.DeflGzTrl (md5
                                    ) drafted by                           (                       ), then by hand:
    the model pieces ([gztrl_pb], [put_gztrl], [gzip_trailer_eq], [byte_lo], [pbs]) are live DeflGzTrl's, Required,
    not copied; the walk over [DINVG] / [defl_ctxG], [flush_pending_specG], the pending bound 4 * LB.  NEW. *)
(*              ZL2D6 port (                     ) of live GzW/DeflGzTrl.v md5                                  onto rt292 *)
(** * GzW.DeflGzTrl: deflate()'s trailer at wrap 2 (the gzip trailer) on gzio_fuzzer's image

    At Z_FINISH after the last block (       ): with wrap 2, the four bytes of strm->adler (the crc32) and of
    strm->total_in, least significant first, then flush_pending, wrap = -wrap, and Z_STREAM_END when nothing is
    pending (Deflate.deflate_trailer).  [defl_fing3G] joins this arm to submission 5's wrap <> 2 arm
    ([P.Zg_defl_fin.defl_fing]). *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_putmsb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_flushpend.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_defl_fin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_defl_kitG3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_defl_armsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_flushpendG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.D6_models.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_defl_finG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_defl_arms3G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* the model pieces gztrl_pb / put_gztrl / gztrl_chain / gzip_trailer_eq / byte_lo and the pbs tactic: live
   ZL2D6.DeflGzTrl's (Required above), geometry-free *)

Local Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into id end.
Ltac pbs ARR A idx v RNG := lazymatch type of ARR with u8arr _ _ _ (av8 ?a ?n) => pb_store ARR a n A idx v RNG end.

Section TRL.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmtG.

Lemma defl_fing_gzG : forall (Q : machine_state -> Prop) (X : deflate_state),
  (flush = 0 \/ flush = 4 \/ flush = 5) -> ds_wrap X = 2 ->
  (flush = 4 ->
   0 <= ds_pending X /\ ds_pending X + 8 <= 4 * LB /\ 0 <= cs_adler (ds_strm X) < 2^64
   /\ 0 <= cs_total_in (ds_strm X) < 2^64 /\ ds_lit_bufsize X = LB
   /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_gztrl X)
   /\ ds_wrap (flush_pending (put_gztrl X)) = 2 /\ 0 <= ds_pending (flush_pending (put_gztrl X)) < 2^64
   /\ Box (length (cs_out_rev (ds_strm (flush_pending (put_gztrl X)))) <= length rest0)%nat) ->
  (flush <> 4 -> DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 0) X) ->
  (flush = 4 -> ds_pending (flush_pending (put_gztrl X)) = 0 ->
   DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 1) (set_wrap (flush_pending (put_gztrl X)) (- ds_wrap (flush_pending (put_gztrl X))))) ->
  (flush = 4 -> ds_pending (flush_pending (put_gztrl X)) <> 0 ->
   DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 0) (set_wrap (flush_pending (put_gztrl X)) (- ds_wrap (flush_pending (put_gztrl X))))) ->
  DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) X.
Proof using All.
  intros Q X HFL W2 TRL KOK KT1 KT0. unfold DKSG3. intros until m'. intros DI.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  unfold deflR3. unfold DKEG3, Z_DEFL_EPI in KOK, KT1, KT0.
  zs. zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
  2:{ zs. zstep. eapply (KOK ltac:(lia)). exact DI. }
  assert (F4 : flush = 4) by lia. specialize (KT1 F4). specialize (KT0 F4).
  destruct (TRL F4) as (RP0 & RP8 & RAD & RTI & LBS & RAO & FPOK & EWR & RPF & ROOMF). clear KOK TRL.
  destruct DI as (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI).
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_zs ZS. open_A GA. open_pendG Gpend. pose proof (lng_pend _ LENS) as Lpend.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold defl_frame in FR. unfold defl_WG in MU.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 4 * LB)] m') as MUf. pose proof (wmono_refl usegs m') as WMf.
  remember (cs_adler (ds_strm X)) as a eqn:Ea. remember (cs_total_in (ds_strm X)) as t eqn:Et.
  assert (Ra1 : 0 <= Z.shiftr a 8 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (Ra2 : 0 <= Z.shiftr a 16 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (Ra3 : 0 <= Z.shiftr a 24 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (Rt1 : 0 <= Z.shiftr t 8 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (Rt2 : 0 <= Z.shiftr t 16 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (Rt3 : 0 <= Z.shiftr t 24 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  zs. rewrite W2. zstep. closed_br.
  zs. zs. zstep. closed_br.
  do 5 zs. gF. zs2. zs2. zs2. gX. gF.
  pbs Gpend (dl_Ab L) (ds_pending X) (wrap8 (Z.land a 255))
      ltac:(rewrite unsigned_lit by lia; exact (byte_lo a)).
  do 6 zs. gF. zs2. zs2. zs2. gX. gF. zs.
  pbs Gpend (dl_Ab L) (ds_pending X + 1) (wrap8 (Z.land (Z.shiftr a 8) 255))
      ltac:(rewrite unsigned_lit by lia; exact (byte_lo (Z.shiftr a 8))).
  do 6 zs. gF. zs2. zs2. zs2. gX. gF. zs.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1) (wrap8 (Z.land (Z.shiftr a 16) 255))
      ltac:(rewrite unsigned_lit by lia; exact (byte_lo (Z.shiftr a 16))).
  do 6 zs. gF. zs2. zs2. zs2. gX. gF. zs.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr a 24) 255))
      ltac:(rewrite unsigned_lit by lia; exact (byte_lo (Z.shiftr a 24))).
  do 6 zs. gF. zs2. zs2. zs2. gX. gF.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1) (wrap8 (Z.land t 255))
      ltac:(rewrite unsigned_lit by lia; exact (byte_lo t)).
  do 6 zs. gF. zs2. zs2. zs2. gX. gF. zs.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 8) 255))
      ltac:(rewrite unsigned_lit by lia; exact (byte_lo (Z.shiftr t 8))).
  do 6 zs. gF. zs2. zs2. zs2. gX. gF. zs.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 16) 255))
      ltac:(rewrite unsigned_lit by lia; exact (byte_lo (Z.shiftr t 16))).
  do 6 zs. gF. zs2. zs2. zs2. gX. gF. zs.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 24) 255))
      ltac:(rewrite unsigned_lit by lia; exact (byte_lo (Z.shiftr t 24))).
  name_mem mB. tr_groupsG MUf WMf. subst a t.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
  assert (DR4 : DREPG mB L (put_gztrl X)).
  { split.
    - unfold put_gztrl. dsred. do 4 eexists. exact ZS.
    - unfold put_gztrl.
      constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt
                   | exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead
                   | unfold dpendG; dsred; exact Gpend| unfold gztrl_pb; close_lens_set LENS | exact LAY1| exact GEO]. }
  assert (DOUT4 : dout mB L rest0 (ds_strm (put_gztrl X)))
    by (unfold put_gztrl; dsred; apply (dout_munch _ m' mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia).
  clear ZS GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUf WMf.
  zstep. zs. zstep.
  (* mmap-port 1.4: deflate()'s stack fact ends at sp - 56; the call takes lo .. sp - 64, the slot rides across it *)
  pose proof (proj2 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia))) as STKB.
  eapply evt_cut;
    [ eapply (flush_pending_specG HTFB L WS HS LB (put_gztrl X) rest0 (zlength inp) lo);
      [ exact DR4| exact SZ| exact DOUT4| eassumption| rewrite ESP; exact (proj1 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia)))| rewrite ESP; lia| rewrite ESP; unfold dlay_belowG; lia
      | exact IO| exact FPOK| unfold put_gztrl; dsred; exact RAO
      | exact (unbox _ ROOMF)| reflexivity ]
    | post_call usegs mB ].
  name_mem mD.
  rename PC into STKF, PC0 into DRF, PC1 into SZF, POST into DOF. rewrite ESP in STKF.
  revert DRF SZF DOF EWR RPF ROOMF KT1 KT0. generalize (flush_pending (put_gztrl X)). intros s2 DRF SZF DOF EWR RPF ROOMF KT1 KT0.
  destruct DRF as [ZSF STF]. destruct STF as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENSF LAYF GEOF]. open_A GA.
  pose proof SZF as (SZFw & SZFh & SZFl). pose proof (geoG_ranges _ GEOF) as (RgwF & RghF & RglF).
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mD) as MUf. pose proof (wmono_refl usegs mD) as WMf.
  assert (RW2 : - 2^31 <= ds_wrap s2 < 2^31) by lia.
  zs. rewrite EWR. zstep. closed_br. zs. zs. name_mem mE. zs.
  tr_groupsG MUf WMf.
  assert (DIE : DINVG L WS HS LB rest0 lo r me (set_wrap s2 (- ds_wrap s2)) mE).
  { split; [split|].
    - exact ZSF.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt
                   | exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend
                   | close_lensG LENSF | exact LAYF| exact GEOF].
    - split; [exact SZF|]. split; [dsred; apply (dout_munch _ mD mE L rest0 _ DOF ROOMF MUf WMf); cbn [disjoint_from]; slia|].
      split; [exact ROOMF|]. split; [exact FR|]. split; [first [exact STKF | exact (stk_merge usegs _ lo (bv_unsigned (r_sp r) + -64) (bv_unsigned (r_sp r) + -56) STKF STKB ltac:(lia))]|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  destruct (Z.eq_dec (ds_pending s2) 0) as [P0|PN].
  - rewrite P0. zs. zs. eapply (KT1 P0). exact DIE.
  - zs. replace (ds_pending s2 <? 1) with false by (symmetry; apply Z.ltb_ge; lia). change (Z.b2z false) with 0.
    zs. eapply (KT0 PN). exact DIE.
Qed.

(** both trailers: submission 5's [P.Zg_defl_fin.defl_fing] at wrap <> 2, [defl_fing_gzG] at wrap 2 *)
Lemma defl_fing3G : forall (Q : machine_state -> Prop) (X : deflate_state),
  (flush = 0 \/ flush = 4 \/ flush = 5) -> - 2 <= ds_wrap X <= 2 ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 ->
   0 <= ds_pending X /\ ds_pending X + 4 <= 4 * LB /\ 0 <= cs_adler (ds_strm X) < 2^64 /\ ds_lit_bufsize X = LB
   /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_adler X)
   /\ ds_wrap (flush_pending (put_adler X)) = ds_wrap X /\ 0 <= ds_pending (flush_pending (put_adler X)) < 2^64
   /\ Box (length (cs_out_rev (ds_strm (flush_pending (put_adler X)))) <= length rest0)%nat) ->
  (flush = 4 -> ds_wrap X = 2 ->
   0 <= ds_pending X /\ ds_pending X + 8 <= 4 * LB /\ 0 <= cs_adler (ds_strm X) < 2^64
   /\ 0 <= cs_total_in (ds_strm X) < 2^64 /\ ds_lit_bufsize X = LB
   /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_gztrl X)
   /\ ds_wrap (flush_pending (put_gztrl X)) = 2 /\ 0 <= ds_pending (flush_pending (put_gztrl X)) < 2^64
   /\ Box (length (cs_out_rev (ds_strm (flush_pending (put_gztrl X)))) <= length rest0)%nat) ->
  (flush <> 4 -> DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 0) X) ->
  (flush = 4 -> ds_wrap X <= 0 -> DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 1) X) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 -> ds_pending (flush_pending (put_adler X)) = 0 ->
   DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 1) (set_wrap (flush_pending (put_adler X)) (- ds_wrap (flush_pending (put_adler X))))) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 -> ds_pending (flush_pending (put_adler X)) <> 0 ->
   DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 0) (set_wrap (flush_pending (put_adler X)) (- ds_wrap (flush_pending (put_adler X))))) ->
  (flush = 4 -> ds_wrap X = 2 -> ds_pending (flush_pending (put_gztrl X)) = 0 ->
   DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 1) (set_wrap (flush_pending (put_gztrl X)) (- ds_wrap (flush_pending (put_gztrl X))))) ->
  (flush = 4 -> ds_wrap X = 2 -> ds_pending (flush_pending (put_gztrl X)) <> 0 ->
   DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 0) (set_wrap (flush_pending (put_gztrl X)) (- ds_wrap (flush_pending (put_gztrl X))))) ->
  DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) X.
Proof using All.
  intros Q X HFL RW TRL1 TRL2 KOK KEND K11 K10 K21 K20.
  destruct (Z.eq_dec (ds_wrap X) 2) as [W2|W2].
  - apply defl_fing_gzG; [exact HFL| exact W2| intros F4; exact (TRL2 F4 W2)| exact KOK
                        | intros F4; exact (K21 F4 W2)| intros F4; exact (K20 F4 W2)].
  - apply (defl_fingG3 L WS HS LB flush inp rest0 lo r F fc me CTX HTFB Q X HFL RW W2);
      [intros F4 WP; exact (TRL1 F4 WP W2)| exact KOK| exact KEND| intros F4 WP; exact (K11 F4 WP W2)
      | intros F4 WP; exact (K10 F4 WP W2)].
Qed.
End TRL.

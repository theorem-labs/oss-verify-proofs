(** * W5V.U.Zgs_miscG — U G copy of                  at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                  md5                                  *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fast_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_fw_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fast_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fw_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_slow_frameG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
  RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow5 RefDeflSlow6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zgs_misc: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section MISC.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HFL : 0 <= flush <= 5.

Lemma slow_availG : forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= ds_strstart X < 2^31 -> 0 <= ds_lookahead X < 2^31 ->
  SKG L WS HS LB flush rest0 lo r fj F fc me Q Z_SLOW_HEAD (avail0_st X) ->
  SKG L WS HS LB flush rest0 lo r fj F fc me Q Z_SLOW_AVAIL X.
Proof using CTX inp.
  intros Q X Rss Rla HK. unfold SKG. intros until m'. intros (DR & SZ & DOUT & BOX & FR & STK & MU & WM & MI). pose proof (geoG_ranges _ (stg_geo _ _ _ _ (proj2 DR))) as (Rgw0 & Rgh0 & Rgl0). pose proof SZ as (SZw0 & SZh0 & SZl0).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  pose proof LAY as LAYK. destruct LAYK as [lo_s lo_w lo_p lo_S].
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO1]. pose proof (geoG_ranges _ GEO1) as (Rgw_1 & Rgh_1 & Rgl_1).
  open_A GA.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  pose proof (iog_os _ _ _ _ _ _ _ I0) as OSX. unfold apart in OSX.
  unfold slowR. unfold slow_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  do 8 zs. name_mem mB.
  tr_groupsG MUf WMf.
  assert (SI' : SINVG L WS HS LB flush rest0 lo r fj me (avail0_st X) mB).
  { split; [split|].
    - exact ZS.
    - unfold avail0_st. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | (match goal with H : dlay_okG _ _ _ _ |- _ => exact H end) | (match goal with H : geoG _ |- _ => exact H end)].
    - split; [first [exact SZ | (unfold dszG in *; dsred; repeat split; lia)] | ]. split; [ assert (DDX : dout mB L rest0 (ds_strm (avail0_st X))) by (apply (dout_munch _ mA mB L rest0 (ds_strm (avail0_st X)) DOUT BOX MUf WMf); cbn [disjoint_from]; split; [ lia | exact I ]); exact DDX | ]. split; [exact BOX|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| first [exact MI | eassumption | match goal with |- ?g => fail 0 "GOALX" g end]]. }
  exact (HK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mB SI').
Qed.

Lemma slow_ltailG : forall (Q : machine_state -> Prop) (Y : deflate_state),
  0 <= ds_strstart Y < 2^31 -> 0 <= ds_lookahead Y < 2^31 -> 0 <= cs_avail_out (ds_strm Y) < 2^31 ->
  (cs_avail_out (ds_strm Y) = 0 -> SKretG L WS HS LB flush rest0 lo r fj F fc me Q 0 (ltail_st Y)) ->
  (cs_avail_out (ds_strm Y) <> 0 -> SKG L WS HS LB flush rest0 lo r fj F fc me Q Z_SLOW_HEAD (ltail_st Y)) ->
  SKG L WS HS LB flush rest0 lo r fj F fc me Q Z_SLOW_LTAIL Y.
Proof using CTX inp.
  intros Q Y Rss Rla Rao KR KH0. unfold SKG. intros until m'. intros (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI). pose proof (geoG_ranges _ (stg_geo _ _ _ _ (proj2 DR))) as (Rgw0 & Rgh0 & Rgl0). pose proof SZ as (SZw0 & SZh0 & SZl0).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  pose proof LAY as LAYK. destruct LAYK as [lo_s lo_w lo_p lo_S].
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO1]. pose proof (geoG_ranges _ GEO1) as (Rgw_1 & Rgh_1 & Rgl_1).
  open_zs ZS. open_A GA.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  pose proof (iog_os _ _ _ _ _ _ _ I0) as OSX. unfold apart in OSX.
  unfold slowR, Z_SLOW_LTAIL. unfold slow_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  do 8 zs. name_mem mB.
  tr_groupsG MUf WMf.
  assert (SI' : SINVG L WS HS LB flush rest0 lo r fj me (ltail_st Y) mB).
  { split; [split|].
    - do 4 eexists. exact ZS.
    - unfold ltail_st. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | (match goal with H : dlay_okG _ _ _ _ |- _ => exact H end) | (match goal with H : geoG _ |- _ => exact H end)].
    - split; [first [exact SZ | (unfold dszG in *; dsred; repeat split; lia)] | ]. split; [ assert (DDX : dout mB L rest0 (ds_strm (ltail_st Y))) by (apply (dout_munch _ mA mB L rest0 (ds_strm (ltail_st Y)) DOUT ROOM MUf WMf); cbn [disjoint_from]; split; [ lia | exact I ]); exact DDX | ]. split; [exact ROOM|].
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

Lemma slow_aexitG : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 ->
  (cs_avail_out (ds_strm Z0) = 0 -> SKretG L WS HS LB flush rest0 lo r fj F fc me Q 0 Z0) ->
  (cs_avail_out (ds_strm Z0) <> 0 -> SKG L WS HS LB flush rest0 lo r fj F fc me Q Z_SLOW_HEAD Z0) ->
  SKG L WS HS LB flush rest0 lo r fj F fc me Q (symaddr (Symbols.Ubsan.s_deflate_slow + 0x658)%Z) Z0.
Proof using CTX inp.
  intros Q Z0 RNG H1 H2. unfold SKG. intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' SI.
  pose proof (scg_lay _ _ _ _ _ _ _ _ _ CTX) as LAY. pose proof (lgo_s _ _ _ _ LAY) as lo_s. pose proof (lgo_w _ _ _ _ LAY) as lo_w. pose proof (lgo_p _ _ _ _ LAY) as lo_p. pose proof (lgo_S _ _ _ _ LAY) as lo_S.
  pose proof SI as (DR & SZ & DOUT & BOX & FR & STK & MU & WM & MI). sto_geo DR SZ.
  destruct DR as [ZS ST]. open_DSTG ST. try (match goal with H : geoG _ |- _ => pose proof (geoG_ranges _ H) end). open_A GA.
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
Lemma slow_finG : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 -> ds_wrap Z0 <> 0 -> - 2^31 <= ds_wrap Z0 < 2^31 ->
  SKretG L WS HS LB flush rest0 lo r fj F fc me Q (if cs_avail_out (ds_strm Z0) =? 0 then 2 else 3) Z0 ->
  SKG L WS HS LB flush rest0 lo r fj F fc me Q (symaddr (Symbols.Ubsan.s_deflate_slow + 0x894)%Z) Z0.
Proof using CTX inp.
  intros Q Z0 RNG HW HWR HK. unfold SKG. intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' SI.
  (* helpers: bv_unsigned of wz, and sx32 is the identity on a signed 32-bit wrap value *)
  assert (BU : forall w : Z, bv_unsigned (wz w) = w mod 2^64).
  { intro w. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64)%Z. reflexivity. }
  assert (SXW : forall w : Z, - 2^31 <= w < 2^31 -> sx32 (wz w) = wz w).
  { intros w Hw. unfold sx32. rewrite BU. f_equal.
    unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 64)%Z with (2^64)%Z. change (2 ^ Z.of_N 32)%Z with (2^32)%Z.
    change (2 ^ 32 `div` 2)%Z with (2^31)%Z.
    lia. }
  pose proof (scg_lay _ _ _ _ _ _ _ _ _ CTX) as LAY. pose proof (lgo_s _ _ _ _ LAY) as lo_s. pose proof (lgo_w _ _ _ _ LAY) as lo_w. pose proof (lgo_p _ _ _ _ LAY) as lo_p. pose proof (lgo_S _ _ _ _ LAY) as lo_S.
  pose proof SI as (DR & SZ & DOUT & BOX & FR & STK & MU & WM & MI). sto_geo DR SZ.
  destruct DR as [ZS ST]. open_DSTG ST. try (match goal with H : geoG _ |- _ => pose proof (geoG_ranges _ H) end). open_A GA.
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

(**                                 [slow_finG] at EVERY wrap (the G top covers raw deflate, wrap 0).  1.4's
    FLUSH_BLOCK(s, 1) answers finish_started on a full output only if output is pending or a wrapper follows
    (Z/DeflateBlk.flush_block); with wrap <> 0 this is [slow_finG]. *)
Lemma slow_finGw : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 -> - 2^31 <= ds_wrap Z0 < 2^31 -> 0 <= ds_pending Z0 < 2^64 ->
  SKretG L WS HS LB flush rest0 lo r fj F fc me Q
    (if cs_avail_out (ds_strm Z0) =? 0 then (if negb (ds_pending Z0 =? 0) || negb (ds_wrap Z0 =? 0) then 2 else 3) else 3) Z0 ->
  SKG L WS HS LB flush rest0 lo r fj F fc me Q (symaddr (Symbols.Ubsan.s_deflate_slow + 0x894)%Z) Z0.
Proof using CTX inp.
  intros Q Z0 RNG HWR HPR HK0.
  destruct (Z.eq_dec (ds_wrap Z0) 0) as [W0 | WN].
  2:{ apply slow_finG; [exact RNG | exact WN | exact HWR |].
      replace (negb (ds_wrap Z0 =? 0)) with true in HK0 by (symmetry; apply Bool.negb_true_iff, Z.eqb_neq; exact WN).
      rewrite Bool.orb_true_r in HK0. exact HK0. }
  unfold SKG. intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' SI.
  assert (BU : forall w : Z, bv_unsigned (wz w) = w mod 2^64).
  { intro w. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64)%Z. reflexivity. }
  assert (SXW : forall w : Z, - 2^31 <= w < 2^31 -> sx32 (wz w) = wz w).
  { intros w Hw. unfold sx32. rewrite BU. f_equal.
    unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 64)%Z with (2^64)%Z. change (2 ^ Z.of_N 32)%Z with (2^32)%Z.
    change (2 ^ 32 `div` 2)%Z with (2^31)%Z.
    lia. }
  pose proof (scg_lay _ _ _ _ _ _ _ _ _ CTX) as LAY. pose proof (lgo_s _ _ _ _ LAY) as lo_s. pose proof (lgo_w _ _ _ _ LAY) as lo_w. pose proof (lgo_p _ _ _ _ LAY) as lo_p. pose proof (lgo_S _ _ _ _ LAY) as lo_S.
  pose proof SI as (DR & SZ & DOUT & BOX & FR & STK & MU & WM & MI). sto_geo DR SZ.
  destruct DR as [ZS ST]. open_DSTG ST. try (match goal with H : geoG _ |- _ => pose proof (geoG_ranges _ H) end). open_A GA.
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
    replace (0 =? 0) with true in HK0 by reflexivity.
    destruct (bv_eqb (wz (ds_pending Z0)) (wz 0)) eqn:EP; cbn [negb]; cbv beta iota.
    + assert (P0 : ds_pending Z0 = 0)
        by (unfold bv_eqb in EP; rewrite !BU in EP; apply Z.eqb_eq in EP; rewrite Z.mod_small in EP by lia; exact EP).
      rewrite P0, W0 in HK0. change (negb (0 =? 0) || negb (0 =? 0)) with false in HK0. cbv beta iota in HK0.
      repeat zs.
      rewrite W0. try (replace (bv_eqb (sx32 (wz 0)) (wz 0)) with true by reflexivity). cbn [negb]. cbv beta iota.
      repeat (first [ (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ _ _) =>
                         lazymatch eval vm_compute in (pc =? Z_SLOW_EPI) with true => fail | false => first [zs | zstep] end end)
                    | (lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) =>
                         replace (bv_eqb (wz 0) (wz 0)) with true by reflexivity; cbn [negb]; cbv beta iota end) ]).
      exact (HK0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m' SI).
    + assert (P1 : ds_pending Z0 <> 0)
        by (intro E; rewrite E in EP; vm_compute in EP; discriminate EP).
      replace (negb (ds_pending Z0 =? 0)) with true in HK0 by (symmetry; apply Bool.negb_true_iff, Z.eqb_neq; exact P1).
      cbn [orb] in HK0.
      repeat zs.
      exact (HK0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m' SI).
  - assert (AV : bv_eqb (wz (cs_avail_out (ds_strm Z0))) (wz 0) = false)
      by (unfold bv_eqb; rewrite !unsigned_lit by lia; cbn; apply Z.eqb_neq; lia).
    rewrite AV. cbv beta iota.
    repeat zs.
    replace (cs_avail_out (ds_strm Z0) =? 0) with false in HK0 by (symmetry; apply Z.eqb_neq; exact NZ0).
    exact (HK0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m' SI).
Qed.

Lemma slow_decideG : forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= ds_prev_length X <= 258 -> 0 <= ds_match_length X <= 258 -> 0 <= ds_match_available X <= 1 ->
  (dist_cond X = true ->
   forall (y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
     SINVG L WS HS LB flush rest0 lo r fj me X m' ->
     evt usegs Q (MS (slowR L flush r y1 y5 y6 y7 (wz (ds_match_length X)) y11 (wz (ds_prev_length X)) y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate_slow + 0x23c)%Z)) fc None m' (seg_rom usegs))) ->
  (dist_cond X = false -> ds_match_available X <> 0 -> SKG L WS HS LB flush rest0 lo r fj F fc me Q (symaddr (Symbols.Ubsan.s_deflate_slow + 0x498)%Z) X) ->
  (dist_cond X = false -> ds_match_available X = 0 -> SKG L WS HS LB flush rest0 lo r fj F fc me Q Z_SLOW_AVAIL X) ->
  KDG L WS HS LB flush rest0 lo r fj F fc me Q X.
Proof using HFL.
  intros Q X R1 R2 R3 H1 H2 H3.
  unfold KDG, Z_SLOW_DECIDE. intros y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' SI.
  pose proof SI as (DR & SZ & DOUT & BOX & FR & STK & MU & WM & MI). sto_geo DR SZ.
  destruct DR as [ZS ST]. open_DSTG ST. try (match goal with H : geoG _ |- _ => pose proof (geoG_ranges _ H) end). open_A GA.
  pose proof (rw_cells_read_at usegs m' (dl_As L) _ 184 (C4 (wz (ds_prev_length X))) 4 (wa (dl_As L + 184)) GA ltac:(cells_cbv; reflexivity) ltac:(reflexivity) ltac:(reflexivity)) as RP.
  unfold slowR.
  pose proof (rw_cells_read_at usegs m' (dl_As L) _ 168 (C4 (wz (ds_match_available X))) 4 (wa (dl_As L + 168)) GA ltac:(cells_cbv; reflexivity) ltac:(reflexivity) ltac:(reflexivity)) as RA.
  zs. zs.
  lazymatch goal with |- context [if ?c then _ else _] => destruct c eqn:KAG end.
  - zify_cond KAG; rewrite ?unsigned_lit in KAG by lia.
    assert (DF : dist_cond X = false) by (unfold dist_cond; apply Bool.andb_false_iff; left; apply Z.leb_gt; lia).
    zs. zs.
    lazymatch goal with |- context [if ?c then _ else _] => destruct c eqn:KB end.
    + zify_cond KB; rewrite ?unsigned_lit in KB by lia.
      exact (H3 DF ltac:(lia) y1 y5 y6 y7 (wz (ds_match_available X)) y11 (wz (ds_prev_length X)) y13 y14 y15 y16 y17 y28 y29 y30 y31 m' SI).
    + zify_cond KB; rewrite ?unsigned_lit in KB by lia.
      exact (H2 DF ltac:(lia) y1 y5 y6 y7 (wz (ds_match_available X)) y11 (wz (ds_prev_length X)) y13 y14 y15 y16 y17 y28 y29 y30 y31 m' SI).
  - zify_cond KAG; rewrite ?unsigned_lit in KAG by lia.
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

(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Zg_fast_hashG — U G copy of                      at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(*                   (gfix9): the world's G text (r12's         ) with fast_hashG's walk replaced by the 1.4
   base's walk (the base W5V/U/Zg_fast_hash moved to 1.4 in           ); the G state handling, the transports and
   the close are the world G text's, unchanged.  Statements unchanged. *)
(* gp-strip (                  ): live W5V/U/Zg_fast_hash.v md5                                 , record proofs -> DEV STUB (record-base) *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_lmatch.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_lmatchG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast2
  ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.LmatchModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
(*                   (gfix9): the 1.4 base's helpers and its fast zstep (W5V/U/Zg_fast_hash         , l.19-31;
   ltu_nowrapG is mmap-port's local copy of cvm Z_lmatch's, as in the base). *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StepFast.sf_core Ltac2.Init.true).
Ltac tbrG K := zstep; first [ gdecide_false | if_cases K;
  [ zify_cond K; rewrite ?unsigned_lit in K by lia; exfalso; lia
  | zify_cond K; rewrite ?unsigned_lit in K by lia ] | match goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => fail 0 "TBRC" c end ].
Lemma ltu_nowrapG : forall a k, 0 <= a -> 0 <= k -> a + k < 2^64 -> bv_ltu (Z_to_bv 64 (a + k)) (Z_to_bv 64 a) = false.
Proof.
  intros a k Ha Hk H. unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_ge. lia.
Qed.

Lemma fh_land1_even : forall a h, a mod 16 = 0 -> Z.land (a + 2 * h) 1 = 0.
Proof.
  intros a h Ha. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. change (2^1) with 2.
  Z.div_mod_to_equations. lia.
Qed.

Ltac fh_noors := repeat match goal with H : _ \/ _ |- _ => clear H end.
Ltac fh_dj1 := first
  [ exact I
  | fh_noors; first [left; lia | right; lia]
  | match goal with H : _ \/ _ |- _ =>
      let H' := fresh "Hdj" in pose proof H as H'; destruct H' as [H'|H']; fh_noors; first [left; lia | right; lia] end ].
Ltac fh_dj := cbn [disjoint_from]; repeat split; fh_dj1.
Ltac fh_m1 MUf WMf H := lazymatch type of MUf with munch ?W ?ma ?mb =>
  lazymatch type of H with
  | dsB ma ?L ?s => apply (dsB_munch ma mb L s W) in H; [ | exact MUf | exact WMf | fh_dj ]
  | dsC ma ?L ?s => apply (dsC_munch ma mb L s W) in H; [ | exact MUf | exact WMf | fh_dj ]
  | dsD ma ?L ?s => apply (dsD_munch ma mb L s W) in H; [ | exact MUf | exact WMf | fh_dj ]
  | dlt ma ?L ?s => apply (dlt_munch ma mb L s W) in H; [ | exact MUf | exact WMf | fh_dj ]
  | ddt ma ?L ?s => apply (ddt_munch ma mb L s W) in H; [ | exact MUf | exact WMf | fh_dj ]
  | dbt ma ?L ?s => apply (dbt_munch ma mb L s W) in H; [ | exact MUf | exact WMf | fh_dj ]
  | dblc ma ?L ?s => apply (dblc_munch ma mb L s W) in H; [ | exact MUf | exact WMf | fh_dj ]
  | dheap ma ?L ?s => apply (dheap_munch ma mb L s W) in H; [ | exact MUf | exact WMf | fh_dj ]
  | ddep ma ?L ?s => apply (ddep_munch ma mb L s W) in H; [ | exact MUf | exact WMf | fh_dj ]
  | dwinG ma ?L ?s => apply (dwinG_munch ma mb L s W) in H; [ | exact MUf | exact WMf | fh_noors; lia | fh_dj ]
  | dprevG ma ?L ?s => apply (dprevG_munch ma mb L s W) in H; [ | exact MUf | exact WMf | fh_noors; lia | fh_dj ]
  | dheadG ma ?L ?s => apply (dheadG_munch ma mb L s W) in H; [ | exact MUf | exact WMf | fh_noors; lia | fh_dj ]
  | dpendG ma ?L ?s => apply (dpendG_munch ma mb L s W) in H; [ | exact MUf | exact WMf | fh_noors; lia | fh_dj ]
  end end.

Section FHASH.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.

Lemma fast_hashG : forall (Q : machine_state -> Prop) (X : deflate_state),
  trip_inv X -> 3 <= ds_lookahead X -> (lm_cond (ins_str X (ds_strstart X)) (hash_hh X) = false -> FKG L WS HS LB flush rest0 lo r fj F fc me Q Z_FAST_MTEST (ins_str X (ds_strstart X))) ->
  (lm_cond (ins_str X (ds_strstart X)) (hash_hh X) = true -> FKLG L WS HS LB flush rest0 lo r fj F fc me Q (ins_str X (ds_strstart X)) (hash_hh X)) ->
  FKG L WS HS LB flush rest0 lo r fj F fc me Q Z_FAST_HASH X.
Proof using All.
  intros Q X SV LA3 KM KL.
  unfold FKG. intros until m'. intros (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO].
  pose proof SZ as (SW & SH & SLB). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  pose proof (lng_prev _ LENS) as Lprev. pose proof (lng_head _ LENS) as Lhead.
  open_A GA. open_u16G Gprev. open_u16G Ghead. unfold dwinG in Gwin. rewrite SW in Gwin, Gprev. rewrite SH in Ghead.
  pose proof (av16_zlength (ds_prev X) WS ltac:(lia)) as LPv. pose proof (av16_zlength (ds_head X) HS ltac:(lia)) as LHv.
  pose proof (av8_zlength (ds_window X) (2 * WS) ltac:(lia)) as LWv.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  (*        gfix10: the apart facts AP1 .. AP10 moved after the walk (see after name_mem mB). *)
  unfold fastR, Z_FAST_HASH. unfold fast_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS)] mA) as MUf. pose proof (wmono_refl OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZL2W.RtImageU.rtu_psegs mA) as WMf.
  (*                   (gfix9): the 1.4 walk of the hash step, as the 1.4 base W5V/U/Zg_fast_hash (          
             , l.53-93) steps it, at the geometry: window 2 * WS, prev WS, head HS (the base's 65536 / 32768). *)
  pose proof (lgo_h _ _ _ _ LAY) as (_ & Hh16 & _ & _). pose proof (lgo_p _ _ _ _ LAY) as (_ & Hp16 & _ & _).
  zs. tbrG K0.
  do 6 zs.
  tbrG K1.
  do 3 zs.
  tbrG K2.
  tbrG K3.
  zs.
  ld8 Gwin (ds_window X) (2 * WS) (dl_Aw L) (ds_strstart X + 2) ltac:(apply Rwb; lia).
  do 9 zs.
  rewrite (hash_mach X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 2))) by lia.
  pose proof (update_hash_range X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 2)) ltac:(lia)) as Rhv.
  remember (update_hash X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 2))) as h eqn:Eh.
  rewrite (shl32_shr31 h) by lia.
  tbrG K4.
  do 3 zs.
  tbrG K5.
  tbrG K6.
  zs.
  al2 (dl_Ah L + 2 * h).
  zstep. replace (negb (bv_eqb (wz 0) (wz 0))) with false by reflexivity. cbv iota.
  pose proof (rw_cells_read_at usegs _ (dl_As L) _ 88 (C4 (wz (ds_w_mask X))) 4 (wa (dl_As L + 88)) GA ltac:(cells_cbv; reflexivity) ltac:(reflexivity) ltac:(reflexivity)) as RDw.
  pose proof (rw_cells_read_at usegs _ (dl_As L) _ 112 (C8 (wz (dl_Ap L))) 8 (wa (dl_As L + 112)) GA ltac:(cells_cbv; reflexivity) ltac:(reflexivity) ltac:(reflexivity)) as RDp.
  do 5 zs.
  rewrite (Z.land_comm (ds_w_mask X) (ds_strstart X)), Z.shiftl_mul_pow2 by lia. change (2^1) with 2. rewrite (Z.mul_comm _ 2).
  pose proof (LmatchModel.land_upper_both (ds_strstart X) (ds_w_mask X) ltac:(lia) ltac:(lia)) as Rpi.
  remember (Z.land (ds_strstart X) (ds_w_mask X)) as pi eqn:Epi.
  assert (Hpi : 0 <= pi <= WS - 1) by (rewrite Epi; lia). assert (Hh : 0 <= h < HS) by lia.
  zstep. rewrite (ltu_nowrapG (dl_Ap L) (2 * pi) ltac:(lia) ltac:(lia) ltac:(lia)). cbv iota.
  do 3 zs.
  tbrG K9.
  tbrG K10.
  zs.
  al2 (dl_Ap L + 2 * pi).
  zstep. replace (negb (bv_eqb (wz 0) (wz 0))) with false by reflexivity. cbv iota.
  pose proof (Rhb h ltac:(lia)) as Rhh.
  ld16 Ghead (ds_head X) HS (dl_Ah L) h ltac:(apply Rhb; lia).
  st16 Gprev (ds_prev X) WS (dl_Ap L) pi (arr_get (ds_head X) h) ltac:(reflexivity).
  tbrG K12.
  st16 Ghead (ds_head X) HS (dl_Ah L) h (wrap16 (ds_strstart X)) ltac:(apply le2_wz_mod; rewrite unsigned_lit by lia; rewrite wrap16_mod, Z.mod_mod by lia; reflexivity).
  name_mem mB.
  (*        gfix11: the walk's branch facts are cleared before the transports, as the world G text clears its KS* *)
  try clear K0; try clear K1; try clear K2; try clear K3; try clear K4; try clear K5; try clear K6; try clear K9; try clear K10; try clear K12.
  try clear RDw; try clear RDp.
  (*        gfix10: the layout's apart facts are posed AFTER the walk (they were before it in the world G text):
     ten disjunctions in context made each tbrG lia split 2^10 ways, and the 1.4 walk timed out at 300 s. *)
  pose proof (lgo_sw _ _ _ _ LAY) as AP1. pose proof (lgo_sp _ _ _ _ LAY) as AP2. pose proof (lgo_sh _ _ _ _ LAY) as AP3.
  pose proof (lgo_sb _ _ _ _ LAY) as AP4. pose proof (lgo_wp _ _ _ _ LAY) as AP5. pose proof (lgo_wh _ _ _ _ LAY) as AP6.
  pose proof (lgo_wb _ _ _ _ LAY) as AP7. pose proof (lgo_ph _ _ _ _ LAY) as AP8. pose proof (lgo_pb _ _ _ _ LAY) as AP9.
  pose proof (lgo_hb _ _ _ _ LAY) as AP10. unfold apart in AP1, AP2, AP3, AP4, AP5, AP6, AP7, AP8, AP9, AP10.
  pose proof (lgo_Ss _ _ _ _ LAY) as SS1; pose proof (lgo_Sp _ _ _ _ LAY) as SS2; pose proof (lgo_Sh _ _ _ _ LAY) as SS3; unfold apart in SS1, SS2, SS3.
  lazymatch type of MUf with munch ?W' _ _ => apply (dzs_munch mA mB L W' (ds_strm X)) in ZS; [| exact MUf | exact WMf | cbn [disjoint_from]; clear - SS1 SS2 SS3; first [lia | (repeat split; lia) | intuition lia]] end.
  lazymatch type of MUf with munch ?W' _ _ =>
    apply (dsB_munch mA mB L X W') in GB; [ | exact MUf | exact WMf | fh_dj ];
    apply (dsC_munch mA mB L X W') in GC; [ | exact MUf | exact WMf | fh_dj ];
    apply (dsD_munch mA mB L X W') in GD; [ | exact MUf | exact WMf | fh_dj ];
    apply (dlt_munch mA mB L X W') in Glt; [ | exact MUf | exact WMf | fh_dj ];
    apply (ddt_munch mA mB L X W') in Gdt; [ | exact MUf | exact WMf | fh_dj ];
    apply (dbt_munch mA mB L X W') in Gbt; [ | exact MUf | exact WMf | fh_dj ];
    apply (dblc_munch mA mB L X W') in Gblc; [ | exact MUf | exact WMf | fh_dj ];
    apply (dheap_munch mA mB L X W') in Gheap; [ | exact MUf | exact WMf | fh_dj ];
    apply (ddep_munch mA mB L X W') in Gdep; [ | exact MUf | exact WMf | fh_dj ];
    try (apply (dpendG_munch mA mB L X W') in Gpend; [ | exact MUf | exact WMf | clear - Rgw Rgh Rgl SW SH SLB; lia | fh_dj ])
  end.
  assert (SI' : FINVG L WS HS LB flush rest0 lo r fj me (ins_str X (ds_strstart X)) mB).
  { subst h pi. split; [split|].
    - exact ZS.
    - unfold ins_str. constructor;
        [do 5 eexists; unfold dsA_cells; dsred; close_cells GA
        | exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | (unfold dwinG; cbn [ds_w_size ds_hash_size set_head set_prev set_ins_h]; rewrite ?SW, ?SH; exact Gwin)| (unfold dprevG; cbn [ds_w_size ds_hash_size set_head set_prev set_ins_h]; rewrite ?SW, ?SH; exact Gprev)| (unfold dheadG; cbn [ds_w_size ds_hash_size set_head set_prev set_ins_h]; rewrite ?SW, ?SH; exact Ghead)| exact Gpend| close_lens_set LENS | exact LAY1 | exact GEO].
      (*        gfix12: the 1.4 base's two closers of the record's leftover goals (W5V/U/Zg_fast_hash l.101-102) *)
      all: try reflexivity.
      all: try (rewrite <- (hash_mach X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 2))) by lia; reflexivity).
    - split; [exact SZ|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); pose proof (iog_os _ _ _ _ _ _ _ IO) as IOS; pose proof (iog_op _ _ _ _ _ _ _ IO) as IOP; pose proof (iog_oh _ _ _ _ _ _ _ IO) as IOH; pose proof (iog_no _ _ _ _ _ _ _ IO) as ION; unfold apart in IOS, IOP, IOH; fh_dj|]. split; [exact ROOM|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  assert (EHH : hash_hh X = arr_get (ds_head X) h) by (rewrite Eh; reflexivity).
  rewrite lm_cond_eq in KM, KL. replace (ds_strstart (ins_str X (ds_strstart X))) with (ds_strstart X) in KM, KL by reflexivity.
  rewrite EHH in KM, KL. unfold FKG, FKLG, FKDG, fastR, Z_FAST_MTEST, Z_FAST_LMCALL in KM, KL.
  clear Gprev Ghead MUf WMf.
  try clear ZS; try clear GB; try clear GC; try clear GD; try clear Glt; try clear Gdt; try clear Gbt; try clear Gblc; try clear Gheap; try clear Gdep; try clear Gwin; try clear Gpend; try clear DOUT. fh_noors.
  zstep. if_cases KH0; zify_cond KH0; rewrite ?unsigned_lit in KH0 by lia.
  -
    eapply KM; [| exact SI'].
    replace (arr_get (ds_head X) h =? 0) with true by (symmetry; apply Z.eqb_eq; lia). reflexivity.
  - zs. zs. zs. zstep. if_cases KD0.
    +
      zify_cond KD0; rewrite ?SW in KD0.
      pose proof (SW : ds_w_size (ins_str X (ds_strstart X)) = WS) as SWi.
      eapply KL; [| exact SI'].
      replace (arr_get (ds_head X) h =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (wrap32 (ds_strstart X - arr_get (ds_head X) h) <=? ds_w_size (ins_str X (ds_strstart X)) - 262) with true; [reflexivity|].
      symmetry. apply Z.leb_le. rewrite wrap32_mod. change (2^32) with 4294967296.
      first [ (clear - KD0 Rhh Rstr Rsl Rlook Rgw SW SWi; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ].
    +
      zify_cond KD0; rewrite ?SW in KD0.
      pose proof (SW : ds_w_size (ins_str X (ds_strstart X)) = WS) as SWi.
      eapply KM; [| exact SI'].
      replace (wrap32 (ds_strstart X - arr_get (ds_head X) h) <=? ds_w_size (ins_str X (ds_strstart X)) - 262) with false; [rewrite andb_false_r; reflexivity|].
      symmetry. apply Z.leb_gt. rewrite wrap32_mod. change (2^32) with 4294967296.
      first [ (clear - KD0 Rhh Rstr Rsl Rlook Rgw SW SWi; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ].
Qed.

Lemma fast_mtestG : forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= ds_match_length X <= 258 ->
  (3 <= ds_match_length X -> FKDG L WS HS LB flush rest0 lo r fj F fc me Q X) ->
  (ds_match_length X < 3 -> FKG L WS HS LB flush rest0 lo r fj F fc me Q Z_FAST_LIT X) ->
  FKG L WS HS LB flush rest0 lo r fj F fc me Q Z_FAST_MTEST X.
Proof using All.
  intros Q X Rml KD KLIT.
  unfold FKG. intros until m'. intros SI.
  pose proof SI as (DR & _). destruct DR as [_ ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]. open_A GA.
  unfold fastR, Z_FAST_MTEST. unfold FKG, FKDG, fastR, Z_FAST_LIT, Z_FAST_DIST in KD, KLIT.
  zs. zstep. if_cases KM; zify_cond KM; rewrite ?unsigned_lit in KM by lia.
  - eapply (KLIT ltac:(lia)). exact SI.
  - eapply (KD ltac:(lia)). exact SI.
Qed.

Lemma fast_lmG : forall (Q : machine_state -> Prop) (s : deflate_state) (hh : Z),
  lm_ok s hh ->
  (3 <= snd (longest_match s hh) -> FKDG L WS HS LB flush rest0 lo r fj F fc me Q (set_match_length (fst (longest_match s hh)) (snd (longest_match s hh)))) ->
  (snd (longest_match s hh) < 3 -> FKG L WS HS LB flush rest0 lo r fj F fc me Q Z_FAST_LIT (set_match_length (fst (longest_match s hh)) (snd (longest_match s hh)))) ->
  FKLG L WS HS LB flush rest0 lo r fj F fc me Q s hh.
Proof using All.
  intros Q s hh LM KD KLIT.
  unfold FKLG. intros until m'. intros SI.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  pose proof BEL as BEL0.
  unfold fastR, Z_FAST_LMCALL. unfold FKG, FKDG, fastR, Z_FAST_LIT, Z_FAST_DIST in KD, KLIT.
  pose proof SI as (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI).
  destruct DR as [ZS ST0].
  pose proof SZ as (SW & SH & SLB).
  pose proof (stg_geo _ _ _ _ ST0) as GEO0. pose proof (geoG_ranges _ GEO0) as (Rgw & Rgh & Rgl).
  lay_openG LAY. below_openG BEL. rewrite <- SW in Bw, Bp. rewrite <- SH in Bh. rewrite <- SLB in Bb. pose proof IO as I0. io_openG I0.
  unfold fast_frame in FR. unfold slow_WG in MU.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -112)) = bv_unsigned (r_sp r) + -112) by (apply unsigned_lit; lia).
  name_mem mA.
  pose proof (munch_refl [(lo, bv_unsigned (r_sp r) + -112); (dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZL2W.RtImageU.rtu_psegs mA) as WMf.
  zs. zs.
  call (longest_match_specG L WS HS LB s hh lo).
  1:{ exact ST0. } 1:{ exact SZ. } 1:{ exact MI. } 1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. } 1:{ unfold dlay_belowG. rewrite ESP. lia. }
  1:{ exact LM. } 1:{ reflexivity. } 1:{ reflexivity. }
  name_mem mB.
  try lazymatch goal with H : stk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZL2W.RtImageU.rtu_psegs mB lo _ |- _ => rename H into PC end.
  try lazymatch goal with H : DSTG mB L _ |- _ => rename H into POST end.
  rewrite ?ESP in PC.
  assert (Rrl : 0 <= snd (longest_match s hh) <= 258) by (unfold lm_ok in LM; decompose [and] LM; lia).
  destruct (longest_match_ms s hh) as (ms & Ems).
  rewrite Ems in POST, KD, KLIT.
  remember (snd (longest_match s hh)) as rl eqn:Erl. clear Erl Ems.
  destruct POST as [GA' GB' GC' GD' Glt' Gdt' Gbt' Gblc' Gheap' Gdep' Gwin' Gprev' Ghead' Gpend' LENS' LAY' GEO'].
  clear ST0.
  assert (EW1 : ds_w_size (set_match_start s ms) = ds_w_size s) by reflexivity.
  assert (EH1 : ds_hash_size (set_match_start s ms) = ds_hash_size s) by reflexivity.
  assert (EL1 : ds_lit_bufsize (set_match_start s ms) = ds_lit_bufsize s) by reflexivity.
  try cbn [ds_w_size ds_hash_size ds_lit_bufsize set_match_start] in Gwin', Gprev', Ghead', Gpend', LAY', GEO'.
  pose proof (lgo_Ss _ _ _ _ LAY) as SS1; unfold apart in SS1.
  pose proof (lgo_sw _ _ _ _ LAY) as AP1. pose proof (lgo_sp _ _ _ _ LAY) as AP2. pose proof (lgo_sh _ _ _ _ LAY) as AP3. pose proof (lgo_sb _ _ _ _ LAY) as AP4. unfold apart in AP1, AP2, AP3, AP4.
  try (lazymatch type of MUf with munch ?W' _ _ => apply (dzs_munch mA mB L W' (ds_strm s)) in ZS; [| exact MUf | exact WMf | fh_dj] end).
  assert (DOUTB : dout mB L rest0 (ds_strm s)) by (apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); pose proof (iog_os _ _ _ _ _ _ _ IO) as IOS; pose proof (iog_op _ _ _ _ _ _ _ IO) as IOP; pose proof (iog_oh _ _ _ _ _ _ _ IO) as IOH; pose proof (iog_no _ _ _ _ _ _ _ IO) as ION; unfold apart in IOS, IOP, IOH; fh_dj).
  clear MUf WMf DOUT.
  open_A GA'. dsred in GA'.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mB) as MUf. pose proof (wmono_refl OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZL2W.RtImageU.rtu_psegs mB) as WMf.
  zs. name_mem mC.
  try (lazymatch type of MUf with munch ?W' _ _ => apply (dzs_munch mB mC L W' (ds_strm s)) in ZS; [| exact MUf | exact WMf | fh_dj] end).
  try (fh_m1 MUf WMf GB'). try (fh_m1 MUf WMf GC'). try (fh_m1 MUf WMf GD'). try (fh_m1 MUf WMf Glt'). try (fh_m1 MUf WMf Gdt'). try (fh_m1 MUf WMf Gbt'). try (fh_m1 MUf WMf Gblc').
  try (fh_m1 MUf WMf Gheap'). try (fh_m1 MUf WMf Gdep'). fh_m1 MUf WMf Gwin'. fh_m1 MUf WMf Ghead'. fh_m1 MUf WMf Gprev'. fh_m1 MUf WMf Gpend'.
  assert (DOUTC : dout mC L rest0 (ds_strm s)) by (apply (dout_munch _ mB mC L rest0 _ DOUTB ROOM MUf WMf); pose proof (iog_os _ _ _ _ _ _ _ IO) as IOS; pose proof (iog_op _ _ _ _ _ _ _ IO) as IOP; pose proof (iog_oh _ _ _ _ _ _ _ IO) as IOH; pose proof (iog_no _ _ _ _ _ _ _ IO) as ION; unfold apart in IOS, IOP, IOH; fh_dj).
  clear MUf WMf DOUTB.
  remember (set_match_length (set_match_start s ms) rl) as s1 eqn:Es1.
  assert (SI1 : FINVG L WS HS LB flush rest0 lo r fj me s1 mC).
  { rewrite Es1. split; [split|].
    - exact ZS.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA'
        | exact GB'| exact GC'| exact GD'| exact Glt'| exact Gdt'| exact Gbt'| exact Gblc'| exact Gheap'| exact Gdep'
        | exact Gwin'| exact Gprev'| exact Ghead'| exact Gpend'| close_lens_set LENS' | exact LAY' | exact GEO'].
    - split; [exact SZ|]. split; [exact DOUTC|]. split; [exact ROOM|]. split; [exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  assert (EML : ds_match_length s1 = rl) by (rewrite Es1; reflexivity).
  rewrite EML in KD.
  zstep. if_cases KM; zify_cond KM; rewrite ?unsigned_lit in KM by lia.
  - eapply (KD ltac:(lia)). exact SI1.
  - eapply (KLIT ltac:(lia)). exact SI1.
Qed.
(*         transplant2: proof of fast_lmG from live U/Zg_fast_hash.v (EQ        ->       ,       ->       ,      ->      ,      ->      ) *)
(*         transplant2: proof of fast_lmG from live U/Zg_fast_hash.v (EQ        ->       ,       ->       ,      ->      ,      ->      ) *)
(*         transplant2: proof of fast_lmG from live U/Zg_fast_hash.v (EQ) *)
End FHASH.

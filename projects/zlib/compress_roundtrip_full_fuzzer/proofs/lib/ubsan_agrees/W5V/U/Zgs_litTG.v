(** * W5V.U.Zgs_litTG — U G copy of                  at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                  md5                                  *)
(* w5u-carry (       ): U/Zgs_litT.v, source md5                                 , mover md5                                  *)
                                                  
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
  RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zgs_litT: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma ltu_add_falseG : forall a x, 0 <= a -> 0 <= x -> a + x < 2^64 -> bv_ltu (Z_to_bv 64 (a + x)) (Z_to_bv 64 a) = false.
Proof.
  intros a x Ha Hx Hb. unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_nlt. lia.
Qed.

Ltac gAG := zstep; lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
  replace c with false; [cbv iota | symmetry; apply ltu_add_falseG; lia] end.

Ltac gXbG := rewrite xor_guard by lia; unfold bv_eqb; rewrite ?unsigned_lit by lia; cbv [Z.eqb]; cbv iota.

Ltac gZG := lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb (wz ?e) (wz 0) then _ else _) _ _ _ _) =>
  replace (bv_eqb (wz e) (wz 0)) with false by (unfold bv_eqb; rewrite ?unsigned_lit by lia; first [apply Z.eqb_neq; lia | symmetry; apply Z.eqb_neq; lia]); cbv iota end.

Lemma ltu_sub_falseG : forall K v, 0 <= K -> 0 <= v -> v + K <= 18446744073709551615 ->
  bv_ltu (Z_to_bv 64 (18446744073709551615 - K)) (Z_to_bv 64 v) = false.
Proof.
  intros K v HK Hv H. unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_nlt. lia.
Qed.

Ltac gA1G := lazymatch goal with |- evt _ _ (MS _ _ (if bv_ltu (wz (18446744073709551615 - ?K)) (wz (?v ≪ 2)) then _ else _) _ _ _ _) =>
  replace (bv_ltu (wz (18446744073709551615 - K)) (wz (v ≪ 2))) with false by (symmetry; rewrite Z.shiftl_mul_pow2 by lia; apply ltu_sub_falseG; lia); cbv iota end.

Ltac gA0G := lazymatch goal with |- evt _ _ (MS _ _ (if bv_ltu (wz (?a + ?x)) (wz ?a) then _ else _) _ _ _ _) =>
  replace (bv_ltu (wz (a + x)) (wz a)) with false by (symmetry; apply ltu_add_falseG; lia); cbv iota end.

Section LITT.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HFL : 0 <= flush <= 5.

Ltac sym_stepG := zs; zs.
Ltac sym_guardsG := zstep; zstep; zs; gF; zstep; zstep; zstep; gX; gF.

Lemma slow_tlitTG : forall (Q : machine_state -> Prop) (X : deflate_state)
    (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m : mem),
  SINVG L WS HS LB flush rest0 lo r fj me X m ->
  strip_inv X -> 1 <= ds_strstart X -> ds_strstart X <= 65536 -> ds_w_size X = WS -> ds_lit_bufsize X = LB -> SKG L WS HS LB flush rest0 lo r fj F fc me Q (symaddr (Symbols.Ubsan.s_deflate_slow + 0x7bc)%Z) (break1_st X) ->
  evt usegs Q (MS (slowR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate_slow + 0x6dc)%Z)) fc None m (seg_rom usegs)).
Proof using CTX inp.
  intros until m. intros (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI) SV SS1 SS2 WSh LBS HK. pose proof (geoG_ranges _ (stg_geo _ _ _ _ (proj2 DR))) as (Rgw0 & Rgh0 & Rgl0). pose proof SZ as (SZw0 & SZh0 & SZl0).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  rewrite WSh in *.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO1]. pose proof (geoG_ranges _ GEO1) as (Rgw_1 & Rgh_1 & Rgl_1).
  open_A GA. open_D GD. open_pendG Gpend. open_ct Glt.
  pose proof (lng_pend _ LENS) as Lpend. pose proof (lng_ltf _ LENS) as Lltf.
  lay_openG LAY. pose proof (lgo_w _ _ _ _ LAY) as (Lw1 & Lw2 & Lw3 & Lw4). below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold slowR. unfold slow_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 212, dl_As L + 2504); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * LB)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  repeat first [zs | gXbG | gZG | gA0G | gA1G | gF].
  repeat first [zs | gXbG | gZG | gA0G | gA1G | gF].
  replace (bv_eqb (wz (dl_Aw L)) (wz 0)) with false by (unfold bv_eqb; rewrite ?unsigned_lit by lia; first [apply Z.eqb_neq; lia | symmetry; apply Z.eqb_neq; lia]). cbv iota.
  repeat first [zs | gXbG | gZG | gA0G | gA1G | gF].
  ld8 Gwin (ds_window X) (2 * ds_w_size X) (dl_Aw L) (ds_strstart X + -1) ltac:(apply Rwb; lia).
  pose proof (Rwb (ds_strstart X + -1) ltac:(lia)) as Rc.
  repeat first [zs | gXbG | gZG | gA0G | gA1G | gF].
  pb_store Gpend (ds_pending_buf X) (4 * ds_lit_bufsize X) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X) (wrap8 0) ltac:(reflexivity).
  repeat first [zs | gXbG | gZG | gA0G | gA1G | gF].
  pb_store Gpend (arr_set (ds_pending_buf X) (ds_lit_bufsize X + ds_sym_next X) (wrap8 0)) (4 * ds_lit_bufsize X) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X + 1) (wrap8 0) ltac:(reflexivity).
  repeat first [zs | gXbG | gZG | gA0G | gA1G | gF].
  remember (arr_get (ds_window X) (ds_strstart X + -1)) as c eqn:Ec.
  assert (Ewc : wrap8 c = c) by (apply wrap8_id; lia).
  assert (Bc : 0 <= c < 256) by (rewrite <- Ewc; first [apply wrap8_range | unfold wrap8; lia]).
  pb_store Gpend (arr_set (arr_set (ds_pending_buf X) (ds_lit_bufsize X + ds_sym_next X) (wrap8 0)) (ds_lit_bufsize X + ds_sym_next X + 1) (wrap8 0))
    (4 * ds_lit_bufsize X) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X + 2) (wrap8 (wrap8 c)) ltac:(rewrite unsigned_lit by lia; rewrite !Ewc; reflexivity).
  repeat first [zs | gXbG | gZG | gA0G | gA1G | gF].
  replace (wz (dl_As L + 212 + c ≪ 2)) with (wz (dl_As L + 212 + 4 * c)) by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
  pose proof (u16arr_read usegs _ (dl_As L + 212) (avct (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573) (2 * wrap8 c)
                (wz (arr_get (ds_dyn_ltree_fc X) (wrap8 c))) (wa (dl_As L + 212 + 4 * c)) Glt
                (avct_nth_fc _ _ 573 (wrap8 c) ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  repeat first [zs | gXbG | gZG | gA0G | gA1G | gF].
  clear RD.
  repeat first [zs | gXbG | gZG | gA0G | gA1G | gF].
  ct_store_fc Glt (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573 (dl_As L + 212) (wrap8 c) (wrap16 (arr_get (ds_dyn_ltree_fc X) (wrap8 c) + 1))
    ltac:(first [apply le2_swrap16_inc_mod | apply le2_swrap16_inc | apply le2_sx16_inc]; apply Rlfc; lia).
  zs. name_mem mB.
  tr_groupsG MUf WMf.
  eapply HK.
  subst c. unfold break1_st, slit1. cbv zeta. replace (ds_strstart X - 1) with (ds_strstart X + -1) by lia.
  split; [split|].
  - exact ZS.
  - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
      | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
      | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | (match goal with H : dlay_okG _ _ _ _ |- _ => exact H end) | (match goal with H : geoG _ |- _ => exact H end)].
  - split; [first [exact SZ | (unfold dszG in *; dsred; repeat split; lia)]|]; split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
    split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.
End LITT.

(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
(* Modified by Theorem Labs, 2027-01: the faster step tactics of Lib/WalkStore.v are loaded. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Zp_drep Zp_dkit Zp_trees_iface Zp_defl_iface Zp_slow_model Zp_slow_kit Zgp_fast_kit Zgp_defl_iface3 Zgp_huff_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
  RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 DeflateSafe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkStore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section HLIT.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

Lemma huff_lit : forall (Q : machine_state -> Prop) (X : deflate_state)
    (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y23 y24 y28 y29 y30 y31 : word) (m : mem),
  HINV L flush rest0 lo r me X m ->
  0 <= ds_strstart X -> 1 <= ds_lookahead X -> ds_strstart X + ds_lookahead X <= 2 * dl_ws L ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * dl_lb L -> 0 <= ds_sym_end X < 2^32 ->
  (forall j, 0 <= j < 2 * dl_ws L -> 0 <= arr_get (ds_window X) j < 256) ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  ds_w_size X = dl_ws L -> ds_lit_bufsize X = dl_lb L ->
  (ds_sym_next X + 3 <> ds_sym_end X -> HK L flush rest0 lo r F fc me Q Z_HUFF_HEAD (tlit1 (set_match_length X 0))) ->
  (ds_sym_next X + 3 = ds_sym_end X -> HKA L flush rest0 lo r F fc me Q (tlit1 (set_match_length X 0))) ->
  evt psegs Q (MS (huffR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y23 y24 y28 y29 y30 y31) F (wz Z_HUFF_LIT) fc None m (seg_rom psegs)).
Proof using CTX inp.
  intros until m. intros (DR & DOUT & ROOM & [j0 FR] & STK & MU & WM & MI) Rstr LA1 Rsl Rsn0 Rsn3 Rse Rwb Rlfc WS LBS K1 K2.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  rewrite ?WS in *.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. open_D GD. open_pend Gpend. open_ct Glt. open_win Gwin.
  pose proof (ln_pend _ _ LENS) as Lpend. pose proof (ln_ltf _ _ LENS) as Lltf.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold huffR. unfold huff_frame in FR. unfold slow_W in MU. unfold Z_HUFF_LIT.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 212, dl_As L + 2504); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + dl_lb L * 4)] mA) as MUf. pose proof (wmono_refl psegs mA) as WMf.
  do 8 zs. rewrite ?Z.mod_small by lia.
  ld8 Gwin (ds_window X) (2 * dl_ws L) (dl_Aw L) (ds_strstart X) ltac:(apply Rwb; lia).
  pose proof (Rwb (ds_strstart X) ltac:(lia)) as Rc.
  zs.
  pb_store Gpend (ds_pending_buf X) (dl_lb L * 4) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X) (wrap8 0) ltac:(reflexivity).
  do 5 zs.
  pb_store Gpend (arr_set (ds_pending_buf X) (ds_lit_bufsize X + ds_sym_next X) (wrap8 0)) (dl_lb L * 4) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X + 1) (wrap8 0) ltac:(reflexivity).
  do 7 zs.
  remember (arr_get (ds_window X) (ds_strstart X)) as c eqn:Ec.
  assert (Ewc : wrap8 c = c) by (apply wrap8_id; lia).
  pb_store Gpend (arr_set (arr_set (ds_pending_buf X) (ds_lit_bufsize X + ds_sym_next X) (wrap8 0)) (ds_lit_bufsize X + ds_sym_next X + 1) (wrap8 0))
    (dl_lb L * 4) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X + 2) (wrap8 (wrap8 c)) ltac:(rewrite unsigned_lit by lia; rewrite !Ewc; reflexivity).
  replace (wz (dl_As L + 212 + c ≪ 2)) with (wz (dl_As L + 212 + 4 * c)) by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
  pose proof (u16arr_read psegs _ (dl_As L + 212) (avct (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573) (2 * wrap8 c)
                (wz (arr_get (ds_dyn_ltree_fc X) (wrap8 c))) (wa (dl_As L + 212 + 4 * c)) Glt
                (avct_nth_fc _ _ 573 (wrap8 c) ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD.
  zs. zs.
  zs.
  ct_store_fc Glt (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573 (dl_As L + 212) (wrap8 c) (wrap16 (arr_get (ds_dyn_ltree_fc X) (wrap8 c) + 1))
    ltac:(first [apply le2_swrap16_inc_mod | apply le2_swrap16_inc | apply le2_sx16_inc]; apply Rlfc; lia).
  do 6 zs.
  name_mem mB.
  tr_groups MUf WMf.
  assert (SI' : HINV L flush rest0 lo r me (tlit1 (set_match_length X 0)) mB).
  { subst c. unfold tlit1. cbv zeta.
    split; [split|].
    - exact ZS.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | exact LAY1].
    - split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exists j0; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  destruct (Z_lt_le_dec (ds_sym_end X) (2^31)) as [SEs|SEb].
  - rewrite ?sx32_wz by lia.
    zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
    + unfold Z_HUFF_HEAD, HK, huffR in K1. eapply (K1 ltac:(lia)). exact SI'.
    + specialize (K2 ltac:(lia)). unfold Z_HUFF_FBA, HKA, huffR in K2.
      replace (ds_strstart (tlit1 (set_match_length X 0))) with (ds_strstart X + 1) in K2 by reflexivity.
      eapply K2. exact SI'.
  -
    rewrite ?(sx32_wz_big (ds_sym_end X)) by lia.
    zstep. if_cases KB; [clear KB| kill_brh KB].
    unfold Z_HUFF_HEAD, HK, huffR in K1. eapply (K1 ltac:(lia)). exact SI'.
Qed.
End HLIT.

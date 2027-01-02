(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit; the faster step tactics of asan_agrees_alloc_forced_only/Lib/WalkMem.v are loaded. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Zp_drep Zp_dkit Zp_trees_iface Zp_defl_iface Zp_slow_model Zp_slow_kit Z_tr_rod Zp_ukit Zgp_fast_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma shr55_7f : forall dd, 0 <= dd -> Z.shiftr (dd * 281474976710656) 55 = Z.shiftr dd 7.
Proof.
  intros dd Hd. rewrite !Z.shiftr_div_pow2 by lia. change (2^55) with (281474976710656 * 128). change (2^7) with 128.
  rewrite <- Z.div_div by lia. rewrite Z.div_mul by lia. reflexivity.
Qed.

Lemma d_code_idxf : forall dd, d_code dd = arr_get dist_code_a (if dd <? 256 then dd else 256 + Z.shiftr dd 7).
Proof. intros dd. unfold d_code. destruct (dd <? 256); reflexivity. Qed.

Section FDIST2.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

Definition KDEC (Q : machine_state -> Prop) (pc : Z) (T : deflate_state) (sn se : Z) : Prop :=
  forall (y1 y5 y6 y7 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    FINV L flush rest0 lo r fj me T m' ->
    evt usegs Q (MS (fastR L flush r y1 y5 y6 y7 (wz sn) (wz se) (wz (ds_match_length T)) y13 y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom usegs)).

Lemma fast_tdist2 : forall (Q : machine_state -> Prop) (S : deflate_state) (dd : Z)
    (y1 y5 y6 y7 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m : mem),
  FINV L flush rest0 lo r fj me S m ->
  0 <= dd < 32768 ->
  0 <= ds_match_length S <= 258 -> 0 <= ds_lookahead S <= 2 * dl_ws L -> ds_match_length S <= ds_lookahead S -> 0 <= ds_max_lazy_match S < 2^31 ->
  0 <= ds_sym_next S < 2^18 -> 0 <= ds_sym_end S < 2^18 ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc S) i < 65536) ->
  (ins_cond (tdist2 S (d_code dd)) = true -> KDEC Q Z_FAST_INS (tdist2 S (d_code dd)) (ds_sym_next S) (ds_sym_end S)) ->
  (ins_cond (tdist2 S (d_code dd)) = false -> KDEC Q Z_FAST_NOINS (tdist2 S (d_code dd)) (ds_sym_next S) (ds_sym_end S)) ->
  evt usegs Q (MS (fastR L flush r y1 y5 y6 y7 (wz 72440) (wz dd) (wz (dd * 281474976710656)) y13 y14 y15 y16 y17 y28 y29 y30 y31)
                  F (wz 0x19dc0) fc None m (seg_rom usegs)).
Proof using CTX inp.
  intros until m. intros (DR & DOUT & ROOM & FR & STK & MU & WM & MI) Rdd Rml Rla MLLA Rlazy Rsn Rse Rdfc KI KN.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. open_D GD. open_ct Gdt.
  pose proof (ln_dtf _ _ LENS) as Ldtf.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  pose proof (lo_s _ LAY) as BKs. unfold blk_ok in BKs.
  unfold fastR. unfold fast_frame in FR. unfold slow_W in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 2504, dl_As L + 2748)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  assert (Rdci : 0 <= (if dd <? 256 then dd else 256 + Z.shiftr dd 7) < 512).
  { destruct (Z.ltb_spec dd 256); [lia|]. rewrite Z.shiftr_div_pow2 by lia. change (2^7) with 128. Z.div_mod_to_equations. lia. }
  zstep. zstep.
  eapply (evt_cut usegs (fun ms' => exists v12, ms' = MS (fastR L flush r y1 y5 y6 y7 (wz 72440) (wz (if dd <? 256 then dd else 256 + Z.shiftr dd 7)) v12 (wz 255) y14 y15 y16 y17 y28 y29 y30 y31)
                                                              F (wz 0x19dd0) fc None mA (seg_rom usegs))).
  { if_cases KDD; zify_cond KDD; rewrite ?unsigned_lit in KDD by lia.
    -
      replace (wz dd) with (wz (if dd <? 256 then dd else 256 + Z.shiftr dd 7)) at 1 by (replace (dd <? 256) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      apply evt_done. eexists. reflexivity.
    -
      zstep. rewrite (shr55_7f dd) by lia. zstep.
      assert (Rd7 : 2 <= Z.shiftr dd 7 < 256) by (rewrite Z.shiftr_div_pow2 by lia; change (2^7) with 128; Z.div_mod_to_equations; lia).
      apply evt_done. eexists. unfold fastR.
      replace (dd <? 256) with false by (symmetry; apply Z.ltb_ge; lia). replace (dd ≫ 7 + 256) with (256 + dd ≫ 7) by lia. reflexivity. }
  intros ms' (v12 & ->). unfold fastR.
  pose proof (d_code_idxf dd) as EDC.
  remember (if dd <? 256 then dd else 256 + Z.shiftr dd 7) as dci eqn:Edci in *. clear Edci.
  zstep. try rewrite (zb_lxor_ones 72440) by lia. gF. zstep.
  pose proof (rod_dist_code _ MI) as TDC. unfold Z_DIST_CODE in TDC.
  ld8ro TDC dist_code_a 512 72440 dci dc Edc ltac:(pose proof (dist_code_range dci Rdci); lia).
  clear TDC. pose proof (dist_code_range dci Rdci) as Rdc30. rewrite <- Edc in Rdc30. rewrite <- EDC in Edc.
  zstep. gF. zstep. rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4. gF. zstep.

  zs. zs.
  pose proof (u16arr_read usegs _ (dl_As L + 2504) (avct (ds_dyn_dtree_fc S) (ds_dyn_dtree_dl S) 61) (2 * dc)
                (wz (arr_get (ds_dyn_dtree_fc S) dc)) (wa (dl_As L + 2504 + dc * 4)) Gdt
                (avct_nth_fc _ _ 61 dc ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD.
  zs. zs. zs. zstep.
  ct_store_fc Gdt (ds_dyn_dtree_fc S) (ds_dyn_dtree_dl S) 61 (dl_As L + 2504) dc (wrap16 (arr_get (ds_dyn_dtree_fc S) dc + 1))
    ltac:(first [apply le2_swrap16_inc_mod | apply le2_swrap16_inc | apply le2_sx16_inc]; apply Rdfc; lia).

  zs. zs. name_mem mB.
  tr_groups MUf WMf.
  assert (SI' : FINV L flush rest0 lo r fj me (tdist2 S (d_code dd)) mB).
  { subst dc. split; [split|].
    - exact ZS.
    - unfold tdist2. constructor;
        [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists; exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | exact LAY1].
    - split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  unfold ins_cond, MIN_MATCH in KI, KN. unfold KDEC, fastR, Z_FAST_INS, Z_FAST_NOINS in KI, KN.
  replace (ds_match_length (tdist2 S (d_code dd))) with (ds_match_length S) in KI, KN by reflexivity.
  replace (ds_max_lazy_match (tdist2 S (d_code dd))) with (ds_max_lazy_match S) in KI, KN by reflexivity.
  replace (ds_lookahead (tdist2 S (d_code dd))) with (ds_lookahead S - ds_match_length S) in KI, KN by reflexivity.
  zstep. if_cases KC1; zify_cond KC1; rewrite ?unsigned_lit in KC1 by lia.
  -
    eapply KN; [| exact SI'].
    replace (ds_match_length S <=? ds_max_lazy_match S) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
  - zstep. if_cases KC2; zify_cond KC2; rewrite ?unsigned_lit in KC2 by lia.
    +
      eapply KN; [| exact SI'].
      replace (3 <=? ds_lookahead S - ds_match_length S) with false by (symmetry; apply Z.leb_gt; lia). apply andb_false_r.
    + eapply KI; [| exact SI'].
      replace (ds_match_length S <=? ds_max_lazy_match S) with true by (symmetry; apply Z.leb_le; lia).
      replace (3 <=? ds_lookahead S - ds_match_length S) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
Qed.
End FDIST2.

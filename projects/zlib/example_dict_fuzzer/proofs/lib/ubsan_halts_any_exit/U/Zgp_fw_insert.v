(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit; the faster step tactics of asan_agrees_alloc_forced_only/Lib/WalkStore.v are loaded; a
   comment that says nothing about the proof is taken out. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.InitMem
  asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Zp_drep Zp_dkit Zp_defl_iface Zp_slow_model Zp_slow_kit Zp_tr_kit Zp_fw_model Zp_fw_kit Zgp_fw_model Zp_ukit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz FillWinModel LmatchModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkStore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_FW_INSL : Z := 0x17028.
Definition Z_FW_LOOPT : Z := 0x170dc.

Definition il_h (s : deflate_state) (str : Z) : Z := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 2)).
Definition il_next (s : deflate_state) (str : Z) : deflate_state :=
  set_insert (set_head (set_prev (set_ins_h s (il_h s str)) (arr_set (ds_prev s) (Z.land str (ds_w_mask s)) (arr_get (ds_head s) (il_h s str))))
                       (arr_set (ds_head s) (il_h s str) (wrap16 str))) (ds_insert s - 1).

Lemma fill_window_insert_next : forall s str, ds_insert s <> 0 -> 1 <= ds_insert s ->
  fill_window_insert (Z.to_nat (ds_insert s)) s str
  = (if ds_lookahead s + (ds_insert s - 1) <? 3 then il_next s str else fill_window_insert (Z.to_nat (ds_insert (il_next s str))) (il_next s str) (str + 1)).
Proof.
  intros s str Hnz H1. rewrite (fill_window_insert_step (ds_insert s) s str H1).
  replace (ds_insert s =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hnz). cbn [negb]. cbv zeta. unfold il_next, il_h, MIN_MATCH. dsred.
  change (3 - 1) with 2. reflexivity.
Qed.

Lemma fill_window_insert_shape : forall n s str, exists pv hd ih ins,
  fill_window_insert n s str = set_insert (set_head (set_prev (set_ins_h s ih) pv) hd) ins
  /\ arr_len pv = arr_len (ds_prev s) /\ arr_len hd = arr_len (ds_head s).
Proof.
  induction n as [|n IH]; intros s str.
  - exists (ds_prev s), (ds_head s), (ds_ins_h s), (ds_insert s). split; [destruct s; reflexivity| split; reflexivity].
  - cbn [fill_window_insert]. destruct (negb (ds_insert s =? 0)).
    2:{ exists (ds_prev s), (ds_head s), (ds_ins_h s), (ds_insert s). split; [destruct s; reflexivity| split; reflexivity]. }
    cbv zeta. dsred. destruct (_ <? MIN_MATCH).
    + do 4 eexists. split; [reflexivity|]. rewrite !arr_len_set. split; reflexivity.
    + lazymatch goal with |- exists pv hd ih ins, fill_window_insert n ?s4 ?str4 = _ /\ _ =>
        destruct (IH s4 str4) as (pv & hd & ih & ins & E & Lp & Lh); rewrite E; exists pv, hd, ih, ins end.
      revert Lp Lh. dsred. rewrite !arr_len_set. intros Lp Lh. split; [destruct s; reflexivity| split; [exact Lp| exact Lh]].
Qed.

Section INSL.
Variables (L : dlay) (r : sregs) (F : bvmap 5 word) (fc : bv 32).
Variables (hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4 : list byte).
Variables (y1 y9 y19 y20 y21 y23 y24 y25 y26 y27 y30 y31 : word).

Definition il_post (look : Z) (s' : deflate_state) (m : mem) : machine_state -> Prop :=
  fun ms' => exists v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 v28 v29 m',
    ms' = MS (mkR y1 (wz (bv_unsigned (r_sp r) + -96)) (r_gp r) (r_tp r) v5 v6 v7 (wz (dl_As L)) y9 (wz look) v11 v12 v13 v14 v15 v16 v17 (wz (dl_As L + 5932)) y19
                  y20 y21 (wz 2) y23 y24 y25 y26 y27 v28 v29 y30 y31)
             F (wz Z_FW_LOOPT) fc None m' (seg_rom usegs)
    /\ munch [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ap L, dl_Ap L + 2 * dl_ws L); (dl_Ah L, dl_Ah L + 2 * dl_hs L)] m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ rw_cells usegs m' (dl_As L) (dsA_cells L s' hA1 hA2 hA3 hA4 hA5)
    /\ rw_cells usegs m' (dl_As L + 5881) (dsD_cells L s' hD0 hD1 hD2 hD3 hD4)
    /\ u8arr usegs m' (dl_Ap L) (u16s (av16 (ds_prev s') (dl_ws L)))
    /\ u8arr usegs m' (dl_Ah L) (u16s (av16 (ds_head s') (dl_hs L))).

Hypothesis LAY : dlay_ok L.

Lemma fw_insloop : forall (k : nat) (s : deflate_state) (str : Z) (y5 y6 y7 y28 y29 : word) (m : mem),
  ds_insert s = Z.of_nat k ->
  fw_wf (dl_ws L) (dl_hs L) s -> 0 <= str -> ds_insert s = ds_strstart s - str -> (ds_insert s <> 0 -> 3 <= ds_lookahead s + ds_insert s) ->
  rw_cells usegs m (dl_As L) (dsA_cells L s hA1 hA2 hA3 hA4 hA5) ->
  rw_cells usegs m (dl_As L + 5881) (dsD_cells L s hD0 hD1 hD2 hD3 hD4) ->
  u8arr usegs m (dl_Aw L) (av8 (ds_window s) (2 * dl_ws L)) ->
  u8arr usegs m (dl_Ap L) (u16s (av16 (ds_prev s) (dl_ws L))) ->
  u8arr usegs m (dl_Ah L) (u16s (av16 (ds_head s) (dl_hs L))) ->
  mem_inv usegs m ->
  evt usegs (il_post (ds_lookahead s) (fill_window_insert (Z.to_nat (ds_insert s)) s str) m)
    (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -96)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) y9 (wz (ds_lookahead s)) (wz (ds_insert s))
             (wz (dl_Aw L)) (wz str) (wz (ds_hash_shift s)) (wz (18446744073709551615 - dl_Aw L)) (wz (ds_hash_mask s)) (wz (ds_ins_h s)) (wz (dl_As L + 5932)) y19
             y20 y21 (wz 2) y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (wz Z_FW_INSL) fc None m (seg_rom usegs)).
Proof.
  induction k as [|k IH]; intros s str y5 y6 y7 y28 y29 m Hk FW Hstr Hins Hbig GA GD Gwin Gprev Ghead MI; unfold Z_FW_INSL.
  -
    pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ap L, dl_Ap L + 2 * dl_ws L); (dl_Ah L, dl_Ah L + 2 * dl_hs L)] m) as MU0.
    pose proof (wmono_refl usegs m) as WM0.
    rewrite Hk. change (Z.to_nat (Z.of_nat 0)) with 0%nat. cbn [fill_window_insert].
    zstep. br_true.
    apply evt_done. unfold il_post, Z_FW_LOOPT. do 12 eexists. exists m.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [exact MI|].
    split; [exact GA|]. split; [exact GD|]. split; [exact Gprev| exact Ghead].
  -
    pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ap L, dl_Ap L + 2 * dl_ws L); (dl_Ah L, dl_Ah L + 2 * dl_hs L)] m) as MU0.
    pose proof (wmono_refl usegs m) as WM0.
    lay_open LAY. pose proof (lo_h _ LAY) as BKh. unfold blk_ok in BKh. pose proof (lo_p _ LAY) as BKp. unfold blk_ok in BKp.
    pose proof FW as FW0. destruct FW as [Wws Wwsr Wwl Wwsz Wpl Wwm Whs Whsr Whl Whm Whsh Wins Wlook Wsl Wms Wih Whw Wni Wai Winl Wti Wwr Wad1 Wad2 Wwb Wpb Whb Wib].
    specialize (Hbig ltac:(lia)).
    unfold dsA_cells in GA. unfold dsD_cells in GD.
    pose proof (av16_zlength (ds_prev s) (dl_ws L) ltac:(lia)) as L16p. pose proof (av16_zlength (ds_head s) (dl_hs L) ltac:(lia)) as L16h.
    pose proof (av8_zlength (ds_window s) (2 * dl_ws L) ltac:(lia)) as LW.
    rewrite (fill_window_insert_next s str) by lia.
    zstep. br_false.
    zstep. zstep. zstep. rewrite ?Z.mod_small by lia. gF. zstep.
    ld8 Gwin (ds_window s) (2 * dl_ws L) (dl_Aw L) (str + 2) ltac:(apply Wwb; lia).
    zs. zs. zs. zs.
    replace (Z.land (Z.lxor (bv_swrap 32 (Z.shiftl (ds_ins_h s) (ds_hash_shift s mod 32)) mod 18446744073709551616) (arr_get (ds_window s) (str + 2) mod 18446744073709551616)) (ds_hash_mask s))
      with (il_h s str).
    2:{ unfold il_h. rewrite <- (hash_mach s (ds_ins_h s) (arr_get (ds_window s) (str + 2))) by lia. reflexivity. }
    pose proof (update_hash_range s (ds_ins_h s) (arr_get (ds_window s) (str + 2)) ltac:(lia)) as Rhv. change (update_hash _ _ _) with (il_h s str) in Rhv.
    remember (il_h s str) as h eqn:Eh.
    zstep. zstep. rewrite (shl32_shr31 h) by lia. zstep. zs.
    gF. zstep. zstep. zstep. gX. gF. zstep.
    assert (ALh : (dl_Ah L + 2 * h) mod 2 = 0) by (clear - BKh Rhv; Z.div_mod_to_equations; lia).
    first [rewrite (land1_mod2 _ ALh) | replace (2 * h + dl_Ah L) with (dl_Ah L + 2 * h) by lia; rewrite (land1_mod2 _ ALh)]. gF.

    zs. zs. zstep. zstep.
    rewrite ?(Z.land_comm (ds_w_mask s) str), ?Z.shiftl_mul_pow2 by lia. change (2^1) with 2. rewrite ?(Z.mul_comm _ 2).
    pose proof (land_upper_both str (ds_w_mask s) ltac:(lia) ltac:(lia)) as Rpi.
    remember (Z.land str (ds_w_mask s)) as pi eqn:Epi.
    zstep. gF. zstep. zstep. zstep. gX. gF. zstep.
    assert (ALp : (dl_Ap L + 2 * pi) mod 2 = 0) by (clear - BKp Rpi; Z.div_mod_to_equations; lia).
    first [rewrite (land1_mod2 _ ALp) | replace (2 * pi + dl_Ap L) with (dl_Ap L + 2 * pi) by lia; rewrite (land1_mod2 _ ALp) | replace (dl_Ap L + pi * 2) with (dl_Ap L + 2 * pi) by lia; rewrite (land1_mod2 _ ALp)]. gF.

    ld16 Ghead (ds_head s) (dl_hs L) (dl_Ah L) h ltac:(apply Whb; lia).
    st16 Gprev (ds_prev s) (dl_ws L) (dl_Ap L) pi (arr_get (ds_head s) h) ltac:(reflexivity).
    gF.
    st16 Ghead (ds_head s) (dl_hs L) (dl_Ah L) h (wrap16 str) ltac:(apply le2_wz_mod; rewrite unsigned_lit by lia; rewrite wrap16_mod, Z.mod_mod by lia; reflexivity).
    zs. zs. zs. zs.
    name_mem m1.
    zstep. br_cases K.
    +
      replace (ds_lookahead s + (ds_insert s - 1) <? 3) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
      replace (wz (ds_insert s + -1)) with (wz (ds_insert (il_next s str))) by (unfold il_next; dsred; f_equal; lia).
      replace (wz h) with (wz (ds_ins_h (il_next s str))) by (unfold il_next; dsred; rewrite Eh; reflexivity).
      change (wz (ds_lookahead s)) with (wz (ds_lookahead (il_next s str))).
      change (wz (ds_hash_shift s)) with (wz (ds_hash_shift (il_next s str))).
      change (wz (ds_hash_mask s)) with (wz (ds_hash_mask (il_next s str))).
      eapply evt_mono.
      * eapply (IH (il_next s str) (str + 1)).
        -- unfold il_next. dsred. lia.
        -- unfold il_next. rewrite <- Eh, <- Epi. destruct FW0; constructor; dsred; try assumption; try lia;
             first [ rewrite arr_len_set; assumption
                   | intros i Hi; rewrite arr_get_set; destruct (_ && _); first [apply wrap16_range| apply Whb; lia| apply Wpb; lia] ].
        -- lia.
        -- unfold il_next. dsred. lia.
        -- unfold il_next. dsred. lia.
        -- unfold dsA_cells, il_next. dsred. rewrite <- Eh. close_cells GA.
        -- unfold dsD_cells, il_next. dsred. close_cells GD.
        -- unfold il_next. dsred. exact Gwin.
        -- unfold il_next. dsred. rewrite <- Eh, <- Epi. exact Gprev.
        -- unfold il_next. dsred. rewrite <- Eh. exact Ghead.
        -- assumption.
      * intros ms' (v5 & v6 & v7 & v11 & v12 & v13 & v14 & v15 & v16 & v17 & v28 & v29 & m2 & -> & MU2 & WM2 & MI2 & GA2 & GD2 & P2 & H2).
        unfold il_post. exists v5, v6, v7, v11, v12, v13, v14, v15, v16, v17, v28, v29, m2.
        split; [reflexivity|]. split; [eapply munch_trans; [exact MU0| exact MU2]|]. split; [eapply wmono_trans; [exact WM0| exact WM2]|].
        split; [exact MI2|]. split; [exact GA2|]. split; [exact GD2|]. split; [exact P2| exact H2].
    +
      replace (ds_lookahead s + (ds_insert s - 1) <? 3) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
      apply evt_done. unfold il_post, Z_FW_LOOPT. do 12 eexists. exists m1.
      split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [assumption|].
      split; [unfold dsA_cells, il_next; dsred; rewrite <- Eh; close_cells GA|].
      split; [unfold dsD_cells, il_next; dsred; close_cells GD|].
      split; [unfold il_next; dsred; rewrite <- Eh, <- Epi; exact Gprev| unfold il_next; dsred; rewrite <- Eh; exact Ghead].
Qed.
End INSL.

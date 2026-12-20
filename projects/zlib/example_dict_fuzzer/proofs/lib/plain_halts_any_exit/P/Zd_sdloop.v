(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.P Require Import InitMem Z_kit Z_dview Zp_drep Zp_dkit Zp_defl_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Zp_slow_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.P Require Import Zp_slow_kit Zp_tr_kit Zp_fw_model Zp_fw_kit Zgp_fw_model Zgp_fw_insert Zd_sdkit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz Deflate FillWinModel LmatchModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition sdi_h (s : deflate_state) (str : Z) : Z := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 2)).
Definition sdi_next (s : deflate_state) (str : Z) : deflate_state :=
  set_head (set_prev (set_ins_h s (sdi_h s str)) (arr_set (ds_prev s) (Z.land str (ds_w_mask s)) (arr_get (ds_head s) (sdi_h s str))))
           (arr_set (ds_head s) (sdi_h s str) (wrap16 str)).
Fixpoint sdi_run (k : nat) (s : deflate_state) (str : Z) : deflate_state :=
  match k with O => s | S k' => sdi_run k' (sdi_next s str) (str + 1) end.

Lemma setdict_inner_run : forall k s str n, k = Z.to_nat n -> 1 <= n ->
  fst (setdict_inner k s str n) = sdi_run k s str /\ snd (setdict_inner k s str n) = str + n.
Proof.
  induction k as [|k IH]; intros s str n Hk Hn; [lia|].
  cbn [setdict_inner sdi_run]. cbv zeta.
  change (set_head _ _) with (sdi_next s str).
  destruct (Z.eqb_spec (n - 1) 0) as [E|E]; cbn [negb].
  - assert (k = 0%nat) by lia. subst k. cbn [sdi_run fst snd]. split; [reflexivity| lia].
  - destruct (IH (sdi_next s str) (str + 1) (n - 1) ltac:(lia) ltac:(lia)) as [A B]. split; [exact A| rewrite B; lia].
Qed.

Lemma sdi_run_shape : forall k s str, exists pv hd ih,
  sdi_run k s str = set_head (set_prev (set_ins_h s ih) pv) hd /\ arr_len pv = arr_len (ds_prev s) /\ arr_len hd = arr_len (ds_head s).
Proof.
  induction k as [|k IH]; intros s str.
  - exists (ds_prev s), (ds_head s), (ds_ins_h s). split; [destruct s; reflexivity| split; reflexivity].
  - cbn [sdi_run]. destruct (IH (sdi_next s str) (str + 1)) as (pv & hd & ih & E & Lp & Lh). rewrite E.
    exists pv, hd, ih. revert Lp Lh. unfold sdi_next. dsred. rewrite !arr_len_set. intros Lp Lh.
    split; [destruct s; reflexivity| split; [exact Lp| exact Lh]].
Qed.

Lemma sdi_next_wf : forall ws hs s str, fw_wf ws hs s -> 0 <= str -> fw_wf ws hs (sdi_next s str).
Proof.
  intros ws hs s str FW Hstr.
  pose proof (update_hash_range s (ds_ins_h s) (arr_get (ds_window s) (str + 2)) ltac:(rewrite (wf_hmask _ _ _ FW); pose proof (wf_hsr _ _ _ FW); lia)) as Rh.
  change (update_hash _ _ _) with (sdi_h s str) in Rh. pose proof (wf_hmask _ _ _ FW) as Ehm. pose proof (wf_hsr _ _ _ FW) as Rhs.
  unfold sdi_next. destruct FW; constructor; dsred; try assumption; try lia;
    first [ rewrite arr_len_set; assumption
          | intros i Hi; rewrite arr_get_set; destruct (_ && _); first [apply wrap16_range| apply wf_hb; lia| apply wf_pb; lia] ].
Qed.

Lemma hash_mach_land : forall s ih c, 0 <= ds_hash_shift s < 32 -> 0 <= ds_hash_mask s < 2^31 ->
  Z.land (Z.lxor (Z.land (bv_swrap 32 (Z.shiftl ih (ds_hash_shift s))) 18446744073709551615) (Z.land c 18446744073709551615)) (ds_hash_mask s)
  = update_hash s ih c.
Proof.
  intros s ih c Hs Hm. change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia. change (2 ^ 64) with 18446744073709551616.
  rewrite <- (hash_mach s ih c) by lia. rewrite (Z.mod_small (ds_hash_shift s) 32) by lia. reflexivity.
Qed.
Lemma shl32_shr31_land : forall h, 0 <= h < 2^32 -> Z.shiftr (Z.land (Z.shiftl h 32) 18446744073709551615) 31 = 2 * h.
Proof.
  intros h Hh. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. change (2 ^ 64) with 18446744073709551616.
  apply shl32_shr31. exact Hh.
Qed.

Section INNER.
Variables (L : dlay) (F : bvmap 5 word) (fc : bv 32).
Variables (hA1 hA2 hA3 hA4 hA5 : list byte).
Variables (y1 y2 y3 y4 y9 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y29 y30 y31 : word).
Variable END : Z.
Hypothesis LAY : dlay_ok L.
Hypothesis HE2 : END + 2 <= 2 * dl_ws L.

Definition sdi_post (s' : deflate_state) (m : mem) : machine_state -> Prop :=
  fun ms' => exists y6 y7 y28 m',
    ms' = MS (mkR y1 y2 y3 y4 (wz (dl_Ah L)) y6 y7 (wz (dl_As L)) y9 (wz END) (wz (ds_hash_mask s')) (wz END) (wz (ds_hash_shift s'))
                  (wz (ds_ins_h s')) (wz (ds_w_mask s')) (wz (dl_Aw L)) (wz (dl_Ap L)) y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
             F (wz ZSD_OTAIL) fc None m' (seg_rom psegs)
    /\ munch [(dl_As L, dl_As L + 212); (dl_Ap L, dl_Ap L + 2 * dl_ws L); (dl_Ah L, dl_Ah L + 2 * dl_hs L)] m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' (dl_As L) (dsA_cells L s' hA1 hA2 hA3 hA4 hA5)
    /\ u8arr psegs m' (dl_Aw L) (av8 (ds_window s') (2 * dl_ws L))
    /\ u8arr psegs m' (dl_Ap L) (u16s (av16 (ds_prev s') (dl_ws L)))
    /\ u8arr psegs m' (dl_Ah L) (u16s (av16 (ds_head s') (dl_hs L))).

Lemma sd_inner : forall (k : nat) (s : deflate_state) (str : Z) (y6 y7 y28 : word) (m : mem),
  END - str = Z.of_nat k -> (0 < k)%nat ->
  fw_wf (dl_ws L) (dl_hs L) s -> 0 <= str ->
  rw_cells psegs m (dl_As L) (dsA_cells L s hA1 hA2 hA3 hA4 hA5) ->
  u8arr psegs m (dl_Aw L) (av8 (ds_window s) (2 * dl_ws L)) ->
  u8arr psegs m (dl_Ap L) (u16s (av16 (ds_prev s) (dl_ws L))) ->
  u8arr psegs m (dl_Ah L) (u16s (av16 (ds_head s) (dl_hs L))) ->
  mem_inv psegs m ->
  evt psegs (sdi_post (sdi_run k s str) m)
    (MS (mkR y1 y2 y3 y4 (wz (dl_Ah L)) y6 y7 (wz (dl_As L)) y9 (wz END) (wz (ds_hash_mask s)) (wz str) (wz (ds_hash_shift s))
             (wz (ds_ins_h s)) (wz (ds_w_mask s)) (wz (dl_Aw L)) (wz (dl_Ap L)) y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (wz ZSD_INNER) fc None m (seg_rom psegs)).
Proof.
  induction k as [|k IH]; intros s str y6 y7 y28 m Hk Hpos FW Hstr GA Gwin Gprev Ghead MI; [lia|]. unfold ZSD_INNER.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ap L, dl_Ap L + 2 * dl_ws L); (dl_Ah L, dl_Ah L + 2 * dl_hs L)] m) as MU0.
  pose proof (wmono_refl psegs m) as WM0.
  lay_open LAY.
  pose proof FW as FW0. destruct FW as [Wws Wwsr Wwl Wwsz Wpl Wwm Whs Whsr Whl Whm Whsh Wins Wlook Wsl Wms Wih Whw Wni Wai Winl Wti Wwr Wad1 Wad2 Wwb Wpb Whb Wib].
  unfold dsA_cells in GA.
  pose proof (av16_zlength (ds_prev s) (dl_ws L) ltac:(lia)) as L16p. pose proof (av16_zlength (ds_head s) (dl_hs L) ltac:(lia)) as L16h.
  pose proof (av8_zlength (ds_window s) (2 * dl_ws L) ltac:(lia)) as LW.
  cbn [sdi_run].

  zs. zs. zs.
  replace (Z.land (str + 2) 4294967295) with (str + 2) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; rewrite Z.mod_small by lia; reflexivity).
  zs.
  ld8 Gwin (ds_window s) (2 * dl_ws L) (dl_Aw L) (str + 2) ltac:(apply Wwb; lia).

  zs. rewrite ?Z.mod_small by lia. zs. zs.
  rewrite (hash_mach_land s (ds_ins_h s) (arr_get (ds_window s) (str + 2))) by lia. change (update_hash _ _ _) with (sdi_h s str).
  pose proof (update_hash_range s (ds_ins_h s) (arr_get (ds_window s) (str + 2)) ltac:(lia)) as Rhv. change (update_hash _ _ _) with (sdi_h s str) in Rhv.
  remember (sdi_h s str) as h eqn:Eh.

  zs. zs. rewrite (shl32_shr31_land h) by lia. zs.
  pose proof (u16arr_read psegs _ (dl_Ah L) (av16 (ds_head s) (dl_hs L)) h (wz (arr_get (ds_head s) h)) (wa (dl_Ah L + 2 * h)) Ghead (av16_nth (ds_head s) (dl_hs L) h ltac:(lia)) ltac:(lia) eq_refl) as RD.
  zs. clear RD. pose proof (Whb h ltac:(lia)) as Rhh.

  zs.
  pose proof (land_upper_both str (ds_w_mask s) ltac:(lia) ltac:(lia)) as Rpi.
  remember (Z.land str (ds_w_mask s)) as pi eqn:Epi.
  zs.
  rewrite (Z.shiftl_mul_pow2 pi 1) by lia. change (2^1) with 2. rewrite (Z.mul_comm pi 2).
  zs.

  st16 Gprev (ds_prev s) (dl_ws L) (dl_Ap L) pi (arr_get (ds_head s) h) ltac:(apply le2_sx16; exact Rhh).
  st16 Ghead (ds_head s) (dl_hs L) (dl_Ah L) h (wrap16 str) ltac:(apply le2_wz_mod; rewrite unsigned_lit by lia; rewrite wrap16_mod, Z.mod_mod by lia; reflexivity).

  zs. zs.
  name_mem m1.
  zstep. br_cases K.
  -
    replace (wz h) with (wz (ds_ins_h (sdi_next s str))) by (unfold sdi_next; dsred; rewrite Eh; reflexivity).
    change (wz (ds_hash_shift s)) with (wz (ds_hash_shift (sdi_next s str))).
    change (wz (ds_hash_mask s)) with (wz (ds_hash_mask (sdi_next s str))).
    change (wz (ds_w_mask s)) with (wz (ds_w_mask (sdi_next s str))).
    eapply evt_mono.
    + eapply (IH (sdi_next s str) (str + 1)).
      * lia.
      * lia.
      * apply sdi_next_wf; [exact FW0| lia].
      * lia.
      * unfold dsA_cells, sdi_next. dsred. rewrite <- Eh. close_cells GA.
      * unfold sdi_next. dsred. exact Gwin.
      * unfold sdi_next. dsred. rewrite <- Eh, <- Epi. exact Gprev.
      * unfold sdi_next. dsred. rewrite <- Eh. exact Ghead.
      * assumption.
    + intros ms' (v6 & v7 & v28 & m2 & -> & MU2 & WM2 & MI2 & GA2 & W2 & P2 & H2).
      unfold sdi_post. exists v6, v7, v28, m2.
      split; [reflexivity|]. split; [eapply munch_trans; [exact MU0| exact MU2]|]. split; [eapply wmono_trans; [exact WM0| exact WM2]|].
      split; [exact MI2|]. split; [exact GA2|]. split; [exact W2|]. split; [exact P2| exact H2].
  -
    assert (k = 0%nat) by lia. subst k. cbn [sdi_run].
    replace (wz (str + 1)) with (wz END) by (f_equal; lia).
    apply evt_done. unfold sdi_post, ZSD_OTAIL. eexists. eexists. eexists. exists m1.
    split; [unfold sdi_next; dsred; rewrite <- Eh; reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [assumption|].
    split; [unfold dsA_cells, sdi_next; dsred; rewrite <- Eh; close_cells GA|].
    split; [unfold sdi_next; dsred; exact Gwin|].
    split; [unfold sdi_next; dsred; rewrite <- Eh, <- Epi; exact Gprev| unfold sdi_next; dsred; rewrite <- Eh; exact Ghead].
Qed.
End INNER.

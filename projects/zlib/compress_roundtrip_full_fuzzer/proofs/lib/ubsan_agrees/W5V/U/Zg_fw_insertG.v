(** * W5V.U.Zg_fw_insertG — U G copy of                      at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(*                   (gfix18,           s2): REGENERATED from the 1.4 base W5V/U/Zg_fw_insert (                   )
   with                               , then by hand at the geometry, as the world's 1.3.1 G copy states it: window
   2 * WS, prev WS, head HS (the porter wrote 4 * LB / 32768), and fw_wf WS HS (the porter left the pins 32768 32768).
   The 1.4 base gives the addresses (Z_FW_INSL        , Z_FW_LOOPT        ), the frame sp-96 and the 5-list D group. *)
(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                      md5                                  *)
(* w5u-carry (       ): U/Zg_fw_insert.v, source md5                                 , mover md5                                  *)
                                                  
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import InitMem Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_fw_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_fw_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fw_model.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState DeflateLz FillWinModel LmatchModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zg_fw_insert: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_FW_INSL : Z := (symaddr (Symbols.Ubsan.s_fill_window + 0x294)%Z).
Definition Z_FW_LOOPT : Z := (symaddr (Symbols.Ubsan.s_fill_window + 0x348)%Z).

Definition il_hG (s : deflate_state) (str : Z) : Z := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 2)).
Definition il_nextG (s : deflate_state) (str : Z) : deflate_state :=
  set_insert (set_head (set_prev (set_ins_h s (il_hG s str)) (arr_set (ds_prev s) (Z.land str (ds_w_mask s)) (arr_get (ds_head s) (il_hG s str))))
                       (arr_set (ds_head s) (il_hG s str) (wrap16 str))) (ds_insert s - 1).



Lemma fill_window_insert_nextG : forall s str, ds_insert s <> 0 -> 1 <= ds_insert s ->
  fill_window_insert (Z.to_nat (ds_insert s)) s str
  = (if ds_lookahead s + (ds_insert s - 1) <? 3 then il_nextG s str else fill_window_insert (Z.to_nat (ds_insert (il_nextG s str))) (il_nextG s str) (str + 1)).
Proof.
  intros s str Hnz H1. rewrite (fill_window_insert_step (ds_insert s) s str H1).
  replace (ds_insert s =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hnz). cbn [negb]. cbv zeta. unfold il_nextG, il_hG, MIN_MATCH. dsred.
  change (3 - 1) with 2. reflexivity.
Qed.

Lemma fill_window_insert_shapeG : forall n s str, exists pv hd ih ins,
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


Lemma zx16_wz_gG : forall v, 0 <= v < 65536 -> zx16 (wz v) = wz v.
Proof. intros v Hv. unfold zx16. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.
Lemma le2_zx16gG : forall v, 0 <= v < 65536 -> le2 (zx16 (wz v)) = le2 (wz v).
Proof. intros v Hv. rewrite zx16_wz_gG by lia. reflexivity. Qed.
Lemma le2_sx16G : forall v, 0 <= v < 65536 -> le2 (sx16 (wz v)) = le2 (wz v).
Proof.
  intros v Hv. apply le2_wz_mod. unfold sx16. rewrite !Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul N.sub N.of_nat Pos.of_succ_nat].
  Z.div_mod_to_equations. lia.
Qed.

Section INSL.
Variables (L : dlay) (WS HS LB : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32).
Variables (hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4 : list byte).
Variables (y1 y9 y19 y20 y21 y23 y24 y25 y26 y27 y30 y31 : word).

Definition il_postG (look : Z) (s' : deflate_state) (m : mem) : machine_state -> Prop :=
  fun ms' => exists v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 v28 v29 m',
    ms' = MS (mkR y1 (wz (bv_unsigned (r_sp r) + -96)) (r_gp r) (r_tp r) v5 v6 v7 (wz (dl_As L)) y9 (wz look) v11 v12 v13 v14 v15 v16 v17 (wz (dl_As L + 5932)) y19
                  y20 y21 (wz 2) y23 y24 y25 y26 y27 v28 v29 y30 y31)
             F (wz Z_FW_LOOPT) fc None m' (seg_rom usegs)
    /\ munch [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS)] m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ rw_cells usegs m' (dl_As L) (dsA_cells L s' hA1 hA2 hA3 hA4 hA5)
    /\ rw_cells usegs m' (dl_As L + 5881) (dsD_cells L s' hD0 hD1 hD2 hD3 hD4)
    /\ u8arr usegs m' (dl_Ap L) (u16s (av16 (ds_prev s') WS))
    /\ u8arr usegs m' (dl_Ah L) (u16s (av16 (ds_head s') HS)).

Hypothesis LAY : dlayR L WS HS LB.

Ltac brzG := let K := fresh "K" in step; br_cases K; [exfalso; rewrite ?unsigned_lit_wrap in K; lia |].
Ltac brcG := let K := fresh "K" in step; br_cases K; [exfalso; lia |].
Lemma fw_insloopG : forall (k : nat) (s : deflate_state) (str : Z) (y5 y6 y7 y28 y29 : word) (m : mem),
  ds_insert s = Z.of_nat k ->
  fw_wf WS HS s -> 0 <= str -> ds_insert s = ds_strstart s - str -> (ds_insert s <> 0 -> 3 <= ds_lookahead s + ds_insert s) ->
  rw_cells usegs m (dl_As L) (dsA_cells L s hA1 hA2 hA3 hA4 hA5) ->
  rw_cells usegs m (dl_As L + 5881) (dsD_cells L s hD0 hD1 hD2 hD3 hD4) ->
  u8arr usegs m (dl_Aw L) (av8 (ds_window s) (2 * WS)) ->
  u8arr usegs m (dl_Ap L) (u16s (av16 (ds_prev s) WS)) ->
  u8arr usegs m (dl_Ah L) (u16s (av16 (ds_head s) HS)) ->
  mem_inv usegs m ->
  evt usegs (il_postG (ds_lookahead s) (fill_window_insert (Z.to_nat (ds_insert s)) s str) m)
    (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -96)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) y9 (wz (ds_lookahead s)) (wz (ds_insert s))
             (wz (dl_Aw L)) (wz str) (wz (ds_hash_shift s)) (wz (18446744073709551615 - dl_Aw L)) (wz (ds_hash_mask s)) (wz (ds_ins_h s)) (wz (dl_As L + 5932)) y19
             y20 y21 (wz 2) y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (wz Z_FW_INSL) fc None m (seg_rom usegs)).
Proof using LAY.
  induction k as [|k IH]; intros s str y5 y6 y7 y28 y29 m Hk FW Hstr Hins Hbig GA GD Gwin Gprev Ghead MI; unfold Z_FW_INSL.
  -
    pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS)] m) as MU0.
    pose proof (wmono_refl usegs m) as WM0.
    rewrite Hk. change (Z.to_nat (Z.of_nat 0)) with 0%nat. cbn [fill_window_insert].
    zstep. br_true.
    apply evt_done. unfold il_postG, Z_FW_LOOPT. do 12 eexists. exists m.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [exact MI|].
    split; [exact GA|]. split; [exact GD|]. split; [exact Gprev| exact Ghead].
  -
    pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS)] m) as MU0.
    pose proof (wmono_refl usegs m) as WM0.
    lay_openR LAY.
    pose proof (lgo_h _ _ _ _ (proj1 LAY)) as LHk. unfold blk_ok in LHk. destruct LHk as (_ & LHm & _ & _).
    pose proof (lgo_p _ _ _ _ (proj1 LAY)) as LPk. unfold blk_ok in LPk. destruct LPk as (_ & LPm & _ & _).
    pose proof FW as FW0. destruct FW as [Wws Wwsr Wwl Wwsz Wpl Wwm Whs Whsr Whl Whm Whsh Wins Wlook Wsl Wms Wih Whw Wni Wai Winl Wti Wwr Wad1 Wad2 Wwb Wpb Whb Wib].
    specialize (Hbig ltac:(lia)).
    unfold dsA_cells in GA. unfold dsD_cells in GD.
    pose proof (av16_zlength (ds_prev s) WS ltac:(lia)) as L16p. pose proof (av16_zlength (ds_head s) HS ltac:(lia)) as L16h.
    pose proof (av8_zlength (ds_window s) (2 * WS) ltac:(lia)) as LW.
    rewrite (fill_window_insert_nextG s str) by lia.
    zstep. br_false.
    zs. zs. zs.
    rewrite ?Z.mod_small by lia.
    zstep. br_false.
    zs.
    ld8 Gwin (ds_window s) (2 * WS) (dl_Aw L) (str + 2) ltac:(apply Wwb; lia).
    zs. zs. zs. zs.
    replace (Z.land (Z.lxor (bv_swrap 32 (Z.shiftl (ds_ins_h s) (ds_hash_shift s mod 32)) mod 18446744073709551616) (arr_get (ds_window s) (str + 2) mod 18446744073709551616)) (ds_hash_mask s))
      with (il_hG s str).
    2:{ unfold il_hG. rewrite <- (hash_mach s (ds_ins_h s) (arr_get (ds_window s) (str + 2))) by lia. rewrite (Z.mod_small (ds_hash_shift s) 32) by lia. reflexivity. }
    pose proof (update_hash_range s (ds_ins_h s) (arr_get (ds_window s) (str + 2)) ltac:(lia)) as Rhv. change (update_hash _ _ _) with (il_hG s str) in Rhv.
    remember (il_hG s str) as h eqn:Eh.
    zs. zs.
    rewrite (shl32_shr31 h) by lia.
    zs. zs.
    brcG.
    zs. zs. zs.
    step.
    replace (0 <? dl_Ah L) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (dl_Ah L + 2 * h <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z Z.lxor]. br_false.
    brzG.
    zs.
    replace (Z.land (dl_Ah L + 2 * h) 1) with 0 by (change 1 with (Z.ones 1); rewrite Z.land_ones by lia; change (2^1) with 2; lia).
    brzG.
    zs. zs. zs. zs.
    rewrite (Z.shiftl_mul_pow2 (Z.land str (ds_w_mask s)) 1) by lia. change (2^1) with 2. rewrite (Z.mul_comm (Z.land str (ds_w_mask s)) 2).
    pose proof (land_upper_both str (ds_w_mask s) ltac:(lia) ltac:(lia)) as Rpi.
    remember (Z.land str (ds_w_mask s)) as pi eqn:Epi.
    zs.
    brcG.
    zs. zs. zs.
    step.
    replace (0 <? dl_Ap L) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (dl_Ap L + 2 * pi <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z Z.lxor]. br_false.
    brzG.
    zs.
    replace (Z.land (dl_Ap L + 2 * pi) 1) with 0 by (change 1 with (Z.ones 1); rewrite Z.land_ones by lia; change (2^1) with 2; lia).
    brzG.
    pose proof (u16arr_read usegs _ (dl_Ah L) (av16 (ds_head s) HS) h (wz (arr_get (ds_head s) h)) (wa (dl_Ah L + 2 * h)) Ghead (av16_nth (ds_head s) HS h ltac:(lia)) ltac:(lia) eq_refl) as RD.
    zs. clear RD. pose proof (Whb h ltac:(lia)) as Rhh.
    st16 Gprev (ds_prev s) WS (dl_Ap L) pi (arr_get (ds_head s) h) ltac:(apply le2_zx16gG; exact Rhh).
    brzG.
    st16 Ghead (ds_head s) HS (dl_Ah L) h (wrap16 str) ltac:(apply le2_wz_mod; rewrite unsigned_lit by lia; rewrite wrap16_mod, Z.mod_mod by lia; reflexivity).
    zs. zs. zs. zs.
    name_mem m1.
    zstep. br_cases KL.
    +
      replace (ds_lookahead s + (ds_insert s - 1) <? 3) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
      replace (wz (ds_insert s + -1)) with (wz (ds_insert (il_nextG s str))) by (unfold il_nextG; dsred; f_equal; lia).
      replace (wz h) with (wz (ds_ins_h (il_nextG s str))) by (unfold il_nextG; dsred; rewrite Eh; reflexivity).
      change (wz (ds_lookahead s)) with (wz (ds_lookahead (il_nextG s str))).
      change (wz (ds_hash_shift s)) with (wz (ds_hash_shift (il_nextG s str))).
      change (wz (ds_hash_mask s)) with (wz (ds_hash_mask (il_nextG s str))).
      eapply evt_mono.
      * eapply (IH (il_nextG s str) (str + 1)).
        -- unfold il_nextG. dsred. lia.
        -- unfold il_nextG. rewrite <- Eh, <- Epi. destruct FW0; constructor; dsred; try assumption; try lia;
             first [ rewrite arr_len_set; assumption
                   | intros i Hi; rewrite arr_get_set; destruct (_ && _); first [apply wrap16_range| apply Whb; lia| apply Wpb; lia] ].
        -- lia.
        -- unfold il_nextG. dsred. lia.
        -- unfold il_nextG. dsred. lia.
        -- unfold dsA_cells, il_nextG. dsred. rewrite <- Eh. close_cells GA.
        -- unfold dsD_cells, il_nextG. dsred. close_cells GD.
        -- unfold il_nextG. dsred. exact Gwin.
        -- unfold il_nextG. dsred. rewrite <- Eh, <- Epi. exact Gprev.
        -- unfold il_nextG. dsred. rewrite <- Eh. exact Ghead.
        -- assumption.
      * intros ms' (v5 & v6 & v7 & v11 & v12 & v13 & v14 & v15 & v16 & v17 & v28 & v29 & m2 & -> & MU2 & WM2 & MI2 & GA2 & GD2 & P2 & H2).
        unfold il_postG. exists v5, v6, v7, v11, v12, v13, v14, v15, v16, v17, v28, v29, m2.
        split; [reflexivity|]. split; [eapply munch_trans; [exact MU0| exact MU2]|]. split; [eapply wmono_trans; [exact WM0| exact WM2]|].
        split; [exact MI2|]. split; [exact GA2|]. split; [exact GD2|]. split; [exact P2| exact H2].
    +
      replace (ds_lookahead s + (ds_insert s - 1) <? 3) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
      apply evt_done. unfold il_postG, Z_FW_LOOPT. do 12 eexists. exists m1.
      split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [assumption|].
      split; [unfold dsA_cells, il_nextG; dsred; rewrite <- Eh; close_cells GA|].
      split; [unfold dsD_cells, il_nextG; dsred; close_cells GD|].
      split; [unfold il_nextG; dsred; rewrite <- Eh, <- Epi; exact Gprev| unfold il_nextG; dsred; rewrite <- Eh; exact Ghead].
Qed.
End INSL.

(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Zp_defl_iface Zp_fw_model Zp_slow_model Zp_slow_kit Zgp_fw_model Zgp_fw_insert Zd_sdloop.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface ZChecksum DeflateState DeflateLz FillWinModel DeflateSafe LmatchModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZGp_drep ZA_kit Zp_dimgA ZGp_dkit ZAp_env Zp_defl_iface Zp_fwA_defs Zp_fwA_w0 Zp_fwA_sloop Zp_fwA_tail.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A.ZA_kit.shz_sc ::= first [ reflexivity | lia8 ].
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac pick_inside :=
  lazymatch goal with
  | |- _ \/ _ => first [ left; pick_inside | right; pick_inside ]
  | |- _ /\ _ => split; lia
  | |- False => fail
  end.
Local Ltac footprint_after_store_with segs m a bs n Hn Ha Hl ::=
  repeat match goal with
  | MU : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_write_n Wq mq m a bs n Hn Ha Hl) in MU; [ | cbn [inside]; pick_inside ]
            | fail 100 "store outside the declared footprint:" a ]
  | WMo : wmono segs ?mq m |- _ => apply (wmono_write segs mq m (wa a) bs) in WMo
  | STq : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_write_n segs m loq hiq a bs n Hn Ha Hl) in STq
            | fail 100 "cannot transport stk hypothesis" STq ]
  end.

Ltac dsred_in H :=
  cbn [set_status set_pending_buf set_pending_buf_size set_pending_out set_pending set_wrap set_gzhead
       set_gzindex set_method set_last_flush set_w_size set_w_bits set_w_mask set_window set_window_size
       set_prev set_head set_ins_h set_hash_size set_hash_bits set_hash_mask set_hash_shift set_block_start
       set_match_length set_prev_match set_match_available set_strstart set_match_start set_lookahead
       set_prev_length set_max_chain_length set_max_lazy_match set_level set_strategy set_good_match
       set_nice_match set_dyn_ltree_fc set_dyn_ltree_dl set_dyn_dtree_fc set_dyn_dtree_dl set_bl_tree_fc
       set_bl_tree_dl set_l_max_code set_d_max_code set_bl_max_code set_bl_count set_heap set_heap_len
       set_heap_max set_depth set_lit_bufsize set_sym_next set_sym_end set_opt_len set_static_len
       set_matches set_insert set_bi_buf set_bi_valid set_high_water set_self_blk set_window_blk
       set_prev_blk set_head_blk set_pending_buf_blk set_strm
       ds_status ds_pending_buf ds_pending_buf_size ds_pending_out ds_pending ds_wrap ds_gzhead
       ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask ds_window ds_window_size
       ds_prev ds_head ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start
       ds_match_length ds_prev_match ds_match_available ds_strstart ds_match_start ds_lookahead
       ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match
       ds_nice_match ds_dyn_ltree_fc ds_dyn_ltree_dl ds_dyn_dtree_fc ds_dyn_dtree_dl ds_bl_tree_fc
       ds_bl_tree_dl ds_l_max_code ds_d_max_code ds_bl_max_code ds_bl_count ds_heap ds_heap_len
       ds_heap_max ds_depth ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len
       ds_matches ds_insert ds_bi_buf ds_bi_valid ds_high_water ds_self_blk ds_window_blk
       ds_prev_blk ds_head_blk ds_pending_buf_blk ds_strm
       cset_input cset_next_in cset_avail_in cset_out_rev cset_avail_out cset_total_in cset_total_out
       cset_msg cset_data_type cset_adler
       cs_input cs_next_in cs_avail_in cs_out_rev cs_avail_out cs_total_in cs_total_out cs_msg
       cs_data_type cs_adler
       fst snd] in H.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.
Ltac land64 :=
  repeat match goal with
  | |- context [Z.land ?x 18446744073709551615] =>
      replace (Z.land x 18446744073709551615) with x
        by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; rewrite Z.mod_small by lia; reflexivity)
  end.

Definition sd_W (L : dlay) (lo sp : Z) : list (Z * Z) :=
  [(lo, sp); (dl_S L, dl_S L + 112); (dl_Ab L, dl_Ab L + dl_lb L * 4); (dl_Ah L, dl_Ah L + 2 * dl_hs L);
   (dl_Ap L, dl_Ap L + 2 * dl_ws L); (dl_Aw L, dl_Aw L + 2 * dl_ws L); (dl_As L, dl_As L + 5968)].

Definition ZSDA_INNER : Z := 0x86e04.
Definition ZSDA_OTAIL : Z := 0x86ecc.

Section TL.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (lo sp : Z).
Variables (y1 y2 y3 y4 y19 y20 y21 y23 y24 y25 y26 y27 y30 y31 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).

Lemma J_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma J_INw : In (dl_Aw L, 2 * dl_ws L) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.
Lemma J_INp : In (dl_Ap L, 2 * dl_ws L) (rt_live RT Σ). Proof. apply LV. do 2 right. left. reflexivity. Qed.
Lemma J_INh : In (dl_Ah L, 2 * dl_hs L) (rt_live RT Σ). Proof. apply LV. right. left. reflexivity. Qed.

Definition sdiR (x5 x6 x7 x10 x11 x12 x13 x14 x16 x28 x29 : word) : bvmap 5 word :=
  mkR y1 y2 y3 y4 x5 x6 x7 (wz SHB) (wz (dl_As L)) x10 x11 x12 x13 x14 (wz (dl_Aw L)) x16 (wz (dl_Ah L))
      (wz (Z.shiftr (dl_As L + 128) 3 + SHB)) y19 y20 y21 (wz (dl_As L + 128)) y23 y24 y25 y26 y27 x28 x29 y30 y31.

Definition sdi_postA (me m : mem) (F : bvmap 5 word) (fc : bv 32) (s' : deflate_state) (strE : Z) (hA1 hA2 hA3 hA4 hA5 : list byte) : machine_state -> Prop :=
  fun ms' => exists (x10 x11 x28 x29 : word) (m' : mem),
    ms' = MS (sdiR (wz (dl_Ap L)) (wz (ds_w_mask s')) (wz (ds_ins_h s')) x10 x11 (wz 0) (wz strE) (wz (ds_hash_shift s')) (wz (ds_hash_mask s')) x28 x29)
             F (wz ZSDA_OTAIL) fc None m' (seg_rom asegs)
    /\ munch [(dl_As L, dl_As L + 212); (dl_Ap L, dl_Ap L + 2 * dl_ws L); (dl_Ah L, dl_Ah L + 2 * dl_hs L)] m m'
    /\ wmono asegs m m' /\ munch (sd_W L lo sp) me m' /\ wmono asegs me m' /\ mem_inv asegs m'
    /\ rw_cells asegs m' (dl_As L) (dsA_cells L s' hA1 hA2 hA3 hA4 hA5)
    /\ u8arr asegs m' (dl_Aw L) (av8 (ds_window s') (2 * dl_ws L))
    /\ u8arr asegs m' (dl_Ap L) (u16s (av16 (ds_prev s') (dl_ws L)))
    /\ u8arr asegs m' (dl_Ah L) (u16s (av16 (ds_head s') (dl_hs L))).

Lemma sdA_inner : forall (k : nat) (s : deflate_state) (str : Z) (me m : mem) (x10 x11 x28 x29 : word) (F : bvmap 5 word) (fc : bv 32)
    (hA1 hA2 hA3 hA4 hA5 : list byte),
  (0 < k)%nat -> str + Z.of_nat k + 2 <= 2 * dl_ws L ->
  fw_wf (dl_ws L) (dl_hs L) s -> 0 <= str ->
  (forall m', munch (sd_W L lo sp) me m' -> wmono asegs me m' -> ART RT Σ m') -> munch (sd_W L lo sp) me m -> wmono asegs me m -> mem_inv asegs m ->
  rw_cells asegs m (dl_As L) (dsA_cells L s hA1 hA2 hA3 hA4 hA5) ->
  u8arr asegs m (dl_Aw L) (av8 (ds_window s) (2 * dl_ws L)) ->
  u8arr asegs m (dl_Ap L) (u16s (av16 (ds_prev s) (dl_ws L))) ->
  u8arr asegs m (dl_Ah L) (u16s (av16 (ds_head s) (dl_hs L))) ->
  evt asegs (sdi_postA me m F fc (P.Zd_sdloop.sdi_run k s str) (str + Z.of_nat k) hA1 hA2 hA3 hA4 hA5)
    (MS (sdiR (wz (dl_Ap L)) (wz (ds_w_mask s)) (wz (ds_ins_h s)) x10 x11 (wz (Z.of_nat k)) (wz str) (wz (ds_hash_shift s)) (wz (ds_hash_mask s)) x28 x29)
        F (wz ZSDA_INNER) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  induction k as [|k IH]; intros s str me m x10 x11 x28 x29 F fc hA1 hA2 hA3 hA4 hA5 Hpos Hend FWs Hstr AM MU WM MI GA Gwin Gprev Ghead;
    [lia|].
  unfold ZSDA_INNER, sdiR in *.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ap L, dl_Ap L + 2 * dl_ws L); (dl_Ah L, dl_Ah L + 2 * dl_hs L)] m) as MU0.
  pose proof (wmono_refl asegs m) as WM0.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof J_INs as INs. pose proof J_INw as INw. pose proof J_INp as INp. pose proof J_INh as INh.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  pose proof FWs as FW0. destruct FWs as [Wws Wwsr Wwl Wwsz Wpl Wwm Whs Whsr Whl Whm Whsh Wins Wlook Wsl Wms Wih Whw Wni Wai Winl Wti Wwr Wad1 Wad2 Wwb Wpb Whb Wib].
  unfold dsA_cells in GA. unfold sd_W in MU, AM |- *.
  pose proof (av16_zlength (ds_prev s) (dl_ws L) ltac:(lia)) as L16p. pose proof (av16_zlength (ds_head s) (dl_hs L) ltac:(lia)) as L16h.
  pose proof (av8_zlength (ds_window s) (2 * dl_ws L) ltac:(lia)) as LW.
  cbn [P.Zd_sdloop.sdi_run].
  pose proof (la_sw _ _ LAY) as Qsw. pose proof (la_sp _ _ LAY) as Qsp. pose proof (la_sh _ _ LAY) as Qsh. unfold apart in Qsw, Qsp, Qsh.

  zstep. zstep. zstep.
  replace (Z.land (str + 2) 4294967295) with (str + 2) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; rewrite Z.mod_small by lia; reflexivity).
  rewrite ?Z.mod_small by lia. zstep. land64.
  zstep. zstep. zstep. zstep. if_false.
  zstep.
  ld8 Gwin (ds_window s) (2 * dl_ws L) (dl_Aw L) (str + 2) ltac:(apply Wwb; lia).
  zstep. if_false.
  zstep. zstep. zstep.
  rewrite (Z.mod_small (ds_hash_shift s) 32) by lia.
  first [ rewrite (P.Zp_slow_model.hash_mach s (ds_ins_h s) (arr_get (ds_window s) (str + 2))) by lia
        | rewrite (P.Zd_sdloop.hash_mach_land s (ds_ins_h s) (arr_get (ds_window s) (str + 2))) by lia ].
  pose proof (P.Zp_slow_model.update_hash_range s (ds_ins_h s) (arr_get (ds_window s) (str + 2)) ltac:(lia)) as Rhv.
  change (update_hash _ _ _) with (P.Zd_sdloop.sdi_h s str) in Rhv |- *.
  remember (P.Zd_sdloop.sdi_h s str) as h eqn:Eh.
  zs.
  zstep. zstep.
  first [ rewrite (P.Zp_slow_model.shl32_shr31 h) by lia | rewrite (P.Zd_sdloop.shl32_shr31_land h) by lia ].
  zstep. land64.
  zstep. zstep. zstep. zstep. if_false.
  zstep. zstep.
  pose proof (land_upper_both str (ds_w_mask s) ltac:(lia) ltac:(lia)) as Rpi.
  rewrite (Z.shiftl_mul_pow2 (Z.land str (ds_w_mask s)) 1) by lia. change (2^1) with 2. rewrite (Z.mul_comm (Z.land str (ds_w_mask s)) 2).
  remember (Z.land str (ds_w_mask s)) as pi eqn:Epi.
  zstep. land64.
  zstep. zstep. zstep.
  ld16 Ghead (ds_head s) (dl_hs L) (dl_Ah L) h ltac:(apply Whb; lia).
  zstep. if_false.
  pose proof (Whb h ltac:(lia)) as Rhh.

  clear Qsw Qsh. pose proof (la_wp _ _ LAY) as Qwp. pose proof (la_ph _ _ LAY) as Qph. unfold apart in Qwp, Qph.
  st16 Gprev (ds_prev s) (dl_ws L) (dl_Ap L) pi (arr_get (ds_head s) h) ltac:(first [reflexivity | apply le2_sx16; exact Rhh]).
  clear Qsp Qwp. pose proof (la_sh _ _ LAY) as Qsh. pose proof (la_wh _ _ LAY) as Qwh. unfold apart in Qsh, Qwh.
  st16 Ghead (ds_head s) (dl_hs L) (dl_Ah L) h (wrap16 str) ltac:(apply le2_wz_mod; rewrite unsigned_lit by lia; rewrite wrap16_mod, Z.mod_mod by lia; reflexivity).
  clear Qwh Qph.

  zs. zs.
  name_mem m1.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - replace (wz (Z.of_nat (S k) + -1)) with (wz (Z.of_nat k)) by (f_equal; lia).
    replace (wz h) with (wz (ds_ins_h (P.Zd_sdloop.sdi_next s str))) by (unfold P.Zd_sdloop.sdi_next; dsred; rewrite Eh; reflexivity).
    change (wz (ds_hash_shift s)) with (wz (ds_hash_shift (P.Zd_sdloop.sdi_next s str))).
    change (wz (ds_hash_mask s)) with (wz (ds_hash_mask (P.Zd_sdloop.sdi_next s str))).
    change (wz (ds_w_mask s)) with (wz (ds_w_mask (P.Zd_sdloop.sdi_next s str))).
    replace (str + Z.of_nat (S k)) with ((str + 1) + Z.of_nat k) by lia.
    eapply evt_mono.
    + eapply (IH (P.Zd_sdloop.sdi_next s str) (str + 1) me m1).
      * lia.
      * lia.
      * apply P.Zd_sdloop.sdi_next_wf; [exact FW0| lia].
      * lia.
      * exact AM.
      * exact MU.
      * exact WM.
      * assumption.
      * unfold dsA_cells, P.Zd_sdloop.sdi_next. dsred. rewrite <- Eh. close_cells GA.
      * unfold P.Zd_sdloop.sdi_next. dsred. exact Gwin.
      * unfold P.Zd_sdloop.sdi_next. dsred. rewrite <- Eh, <- Epi. exact Gprev.
      * unfold P.Zd_sdloop.sdi_next. dsred. rewrite <- Eh. exact Ghead.
    + cbv beta. intros ms' (v10 & v11 & v28 & v29 & m2 & -> & MU2 & WM2 & MUe2 & WMe2 & MI2 & GA2 & W2 & P2 & H2).
      unfold sdi_postA. exists v10, v11, v28, v29, m2.
      split; [reflexivity|].
      split; [eapply munch_trans; [exact MU0| exact MU2]|]. split; [eapply wmono_trans; [exact WM0| exact WM2]|].
      split; [exact MUe2|]. split; [exact WMe2|]. split; [exact MI2|]. split; [exact GA2|]. split; [exact W2|]. split; [exact P2| exact H2].
  - assert (k = 0%nat) by lia. subst k. cbn [P.Zd_sdloop.sdi_run].
    zstep.
    apply evt_done. unfold sdi_postA, sdiR, ZSDA_OTAIL. do 4 eexists. exists m1.
    split; [unfold P.Zd_sdloop.sdi_next; dsred; rewrite <- Eh; reflexivity|].
    split; [exact MU0|]. split; [exact WM0|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    split; [unfold dsA_cells, P.Zd_sdloop.sdi_next; dsred; rewrite <- Eh; close_cells GA|].
    split; [unfold P.Zd_sdloop.sdi_next; dsred; exact Gwin|].
    split; [unfold P.Zd_sdloop.sdi_next; dsred; rewrite <- Eh, <- Epi; exact Gprev| unfold P.Zd_sdloop.sdi_next; dsred; rewrite <- Eh; exact Ghead].
Qed.
End TL.

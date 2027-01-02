(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_fwA_tail.v md5                                  *)
(* w5a-carry (            ): A/Zg_fwA_tail.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Asan.P.Z_fw_model
  ubsan_halts.W5U.U.Z_slow_model Core.P.Z_slow_kit Asan.P.Zg_fw_model Asan.P.Zg_fw_insert.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.ZChecksum ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.FillWinModel
  ubsan_halts.Z.DeflateSafe ubsan_halts.Z.LmatchModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_fwA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_fwA_w0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_fwA_sloop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_fwA_tail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_fwA_ins.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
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

Section TL.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (X : deflate_state) (inp : list Z) (nout lo sp : Z).
Context `{SZR : szR X wsG hsG lbG}.
Variables (gp tp : word).
Variables (j0 : list byte) (v8 v16 v24 : word) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 : word).
Let S := dl_S L.
Let FRM := (fwA_slots L wsG hsG lbG v8 v16 v24) ++ fwA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0.
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) nout lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis FW : fw_wf wsG hsG X.

Lemma TG_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma TG_INw : In (dl_Aw L, (2 * wsG)) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.

Lemma fwA_tailg : forall (x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x28 x29 : word) F (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (n : Z),
  (forall m', munch (fw_W L wsG hsG lbG lo sp) m m' -> wmono asegs m m' -> ART RT Σ m') ->
  mem_inv asegs m -> stk asegs m lo (sp + -320) -> DSTAGs haG asegs m L X wsG hsG lbG -> rw_cells asegs m (sp + -320)
    FRM ->
  rw_cells asegs m S (zs_call_cells haG L (ds_strm X) zp1 zp2 zp3 zresv) -> zsh asegs m S 14 ->
  0 <= n -> ds_strstart X + ds_lookahead X + n <= (2 * wsG) -> (ds_lookahead X + n <= 261 -> cs_avail_in (ds_strm X) = 0) ->
  evt asegs (tailpost L wsG hsG lbG X lo sp gp tp v8 v16 v24 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 F fc m (fw_insert (set_lookahead X (ds_lookahead X + n))) zp1 zp2 zp3 zresv)
    (MS (fwR L sp gp tp (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (wz SHB) x21 x22 (wz n) x28 x29)
        F (wz FW_TAIL) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LOW LV FW GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until n. intros AMb MI STK ST FRL ZS ZSH Hn SLN EXIT. unfold S, FRM in *. unfold FW_TAIL, fwR, fwA_slots, fwA_saved in *. cbn [app] in FRL |- *.
  pose proof FW as FW0. destruct FW as [Wws _ Wwl Wwsz Wpl Wwm Whs Whsr Whl Whm Whsh Wins Wlook Wsl _ Wih _ _ _ _ _ _ _ _ Wwb Wpb Whb _].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEP1. pose proof (lag_zs _ _ _ _ _ LAY) as SEP4. pose proof (lag_sw _ _ _ _ _ LAY) as SEP8. pose proof (lag_sp _ _ _ _ _ LAY) as SEPp. pose proof (lag_sh _ _ _ _ _ LAY) as SEPh.
  unfold apart, sh_apart in SEP1, SEP4, SEP8, SEPp, SEPh.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof TG_INs as INs. pose proof TG_INw as INw.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  pose proof (munch_refl (fw_W L wsG hsG lbG lo sp) m) as MU. pose proof (wmono_refl asegs m) as WM. unfold fw_W in MU, AMb |- *.
  unfold zs_call_cells, zs_priv_cells in ZS |- *. cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS |- *.
  open_DSTAGs ST. open_A GA. open_D GD. open_winGs Gwin. open_u16Gs Gprev. open_u16Gs Ghead.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ap L, dl_Ap L + (2 * wsG)); (dl_Ah L, dl_Ah L + 2 * hsG)] m) as MUf.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf1.

  zstep. zstep. if_false. zs. zs. zs.

  zstep. zstep. zstep. zstep. zstep. zstep. zstep. if_false. zs. zs. zstep. zstep.

  assert (KEND : forall (X3 : deflate_state) (mA : mem) (u5 u6 u7 u10 u11 u15 u28 u13 u14 u16 u17 u21 u22 : word),
    DSTAGs haG asegs mA L X3 wsG hsG lbG -> munch [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968); (dl_Aw
      L, dl_Aw L + (2 * wsG)); (dl_Ap L, dl_Ap L + 2 * wsG); (dl_Ah L, dl_Ah L + 2 * hsG)] m mA ->
    wmono asegs m mA -> mem_inv asegs mA -> stk asegs mA lo (sp + -320) ->
    rw_cells asegs mA (sp + -320) ((fwA_slots L wsG hsG lbG v8 v16 v24) ++ fwA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
    rw_cells asegs mA (dl_S L) (zs_call_cells haG L (ds_strm X) zp1 zp2 zp3 zresv) -> zsh asegs mA (dl_S L) 14 ->
    evt asegs (tailpost L wsG hsG lbG X lo sp gp tp v8 v16 v24 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 F fc m X3 zp1 zp2 zp3 zresv)
      (MS (fwR L sp gp tp (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) u5 u6 u7 (wz 2) u10 u11 (wz (ds_lookahead X + n)) u13 u14 u15 u16 u17 (wz SHB)
               u21 u22 (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) u28 x29)
          F (wz FW_COND) fc None mA (seg_rom asegs))).
  { intros X3 mA u5 u6 u7 u10 u11 u15 u28 u13 u14 u16 u17 u21 u22 STA MUA WMA MIA STKA FRA ZSA ZSHA.
    apply (fwA_condg RT AF Σ L X lo sp gp tp v8 v16 v24 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 LO LOS SPH LAY BEL LV FW u5 u6 u7 (wz 2) u10 u11 u13 u14 u15 u16 u17 u21 u22 u28 x29 F fc m mA zp1 zp2 zp3 zresv X3 (ds_lookahead X + n));
      [exact AMb| exact MUA| exact WMA| exact MIA| exact STKA| exact STA| exact FRA| exact ZSA| exact ZSHA| lia| exact EXIT]. }
  unfold fwR, FW_COND, fwA_slots, fwA_saved in KEND. cbn [app] in KEND.
  zstep. if_cases K6; zify_cond K6; rewrite ?unsigned_lit in K6 by lia.
  -
    replace (fw_insert (set_lookahead X (ds_lookahead X + n))) with (set_lookahead X (ds_lookahead X + n))
      by (unfold fw_insert; dsred; replace (MIN_MATCH <=? ds_lookahead X + n + ds_insert X) with false by (symmetry; apply Z.leb_gt; unfold MIN_MATCH; lia); reflexivity).
    clear MUf. tr_groupsAGs MUf1.
    apply KEND; [| exact MU| exact WM| assumption| assumption| exact FRL| exact ZS| exact ZSH].
    constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
               | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| unfold dprevGs, u16arr; dsred; exact Gprev| unfold dheadGs, u16arr; dsred; exact Ghead| exact Gpend| close_lens LENS| exact LAY0| assumption| assumption].
  -
    clear MUf1.
    zstep. zstep. zstep. if_false. zstep. zstep. if_false.
    zs. zstep. zstep. zs.
    remember (ds_strstart X - ds_insert X) as str eqn:Estr.
    zstep. zstep. rewrite ?Z.mod_small by lia. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. if_false.
    zstep. zstep. zstep.
    ld8 Gwin (ds_window X) (2 * wsG) (dl_Aw L) str ltac:(apply Wwb; lia).
    zstep. if_false.
    zs.
    zstep. zstep. zstep. zstep. if_false.
    zstep. zstep. zstep. rewrite ?Z.mod_small by lia. zstep.
    zstep. zstep. zstep. zs. zstep. if_false.
    zstep. zstep. zstep.
    ld8 Gwin (ds_window X) (2 * wsG) (dl_Aw L) (str + 1) ltac:(apply Wwb; lia).
    zstep. if_false.
    zs. zstep. zstep. zstep.
    rewrite (Z.mod_small (arr_get (ds_window X) str) 18446744073709551616) by (pose proof (Wwb str ltac:(lia)); lia).
    rewrite (ubsan_halts.W5U.U.Z_slow_model.hash_mach X (arr_get (ds_window X) str) (arr_get (ds_window X) (str + 1)))
      by lia.
    pose proof (ubsan_halts.W5U.U.Z_slow_model.update_hash_range X (arr_get (ds_window X) str) (arr_get (ds_window X)
      (str + 1)) ltac:(lia)) as Rhv.
    remember (update_hash X (arr_get (ds_window X) str) (arr_get (ds_window X) (str + 1))) as h eqn:Eh.
    zs.
    zstep. zstep. if_false. zs.
    name_mem m1.

    eapply evt_cut.
    { eapply (fwA_insloop RT AF Σ L lo sp gp tp LO LOS SPH LAY BEL LV (Z.to_nat (ds_insert X))
                (set_ins_h (set_ins_h (set_lookahead X (ds_lookahead X + n)) (arr_get (ds_window X) str)) h) str m m1
                _ _ _ _ _ _ F fc hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2).
      - dsred. lia.
      - subst h. destruct FW0; constructor; dsred; first [assumption | lia | apply
        ubsan_halts.W5U.U.Z_slow_model.update_hash_range; lia].
      - lia.
      - dsred. lia.
      - dsred. lia.
      - dsred. lia.
      - dsred. lia.
      - exact AMb.
      - exact MU.
      - exact WM.
      - assumption.
      - unfold dsA_cells. dsred. close_cells GA.
      - unfold dsD_cells. dsred. close_cells GD.
      - dsred. exact Gwin.
      - dsred. exact Gprev.
      - dsred. exact Ghead. }
    cbv beta. intros ms2 (w5 & w6 & w7 & w10 & w11 & w15 & w28 & m2 & -> & MUl & WMl & MU2 & WM2 & MI2 & GA2 & GD2 & W2 & P2 & H2). unfold fwR.
    clear GA GD Gwin Gprev Ghead MU WM.
    pose proof (lag_Sp _ _ _ _ _ LAY) as SEP3. pose proof (lag_Sh _ _ _ _ _ LAY) as SEP2. pose proof (lag_zp _ _ _ _ _ LAY) as SEP6. pose proof (lag_zh _ _ _ _ _ LAY) as SEP5.
    unfold apart, sh_apart in SEP3, SEP2, SEP6, SEP5.
    lazymatch type of MUl with munch _ ?ma ?mc => transport_after_call_fast asegs ma mc MUl WMl end.
    clear SEP3 SEP2 SEP6 SEP5.
    change (ds_insert (set_ins_h (set_ins_h (set_lookahead X (ds_lookahead X + n)) (arr_get (ds_window X) str)) h)) with (ds_insert X) in *.
    change (ds_lookahead (set_ins_h (set_ins_h (set_lookahead X (ds_lookahead X + n)) (arr_get (ds_window X) str)) h)) with (ds_lookahead X + n) in *.
    change (ds_hash_shift (set_ins_h (set_ins_h (set_lookahead X (ds_lookahead X + n)) (arr_get (ds_window X) str)) h)) with (ds_hash_shift X) in *.
    replace (fw_insert (set_lookahead X (ds_lookahead X + n)))
      with (fill_window_insert (Z.to_nat (ds_insert X)) (set_ins_h (set_ins_h (set_lookahead X (ds_lookahead X + n)) (arr_get (ds_window X) str)) h) str).
    2:{ unfold fw_insert. dsred. replace (MIN_MATCH <=? ds_lookahead X + n + ds_insert X) with true by (symmetry; apply Z.leb_le; unfold MIN_MATCH; lia).
        subst str h. reflexivity. }
    destruct (P.Zg_fw_insert.fill_window_insert_shape (Z.to_nat (ds_insert X)) (set_ins_h (set_ins_h (set_lookahead X (ds_lookahead X + n)) (arr_get (ds_window X) str)) h) str)
      as (pv & hd & ih & ins & ES & Lp & Lh).
    rewrite ES in GA2, GD2, P2, H2, W2 |- *.
    tr_groupsAGs MUf.
    apply KEND; [| exact MU2| exact WM2| exact MI2| assumption| exact FRL| exact ZS| exact ZSH].
    constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA2| exact GB| exact GC| exists hD0, hD1, hD2, hD3, hD4; exact GD2
                 | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| unfold dwinGs; dsred; exact W2
                 | unfold dprevGs, u16arr; dsred; exact P2| unfold dheadGs, u16arr; dsred; exact H2| exact Gpend| | exact LAY0| assumption| assumption].
    revert Lp Lh. dsred. intros Lp Lh.
    destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
    constructor; dsred; [exact l1|exact l2|exact l3|exact l4|exact l5|exact l6|exact l7|exact l8|exact l9|exact l10| rewrite Lp; exact l11| rewrite Lh; exact l12|exact l13].
Qed.
End TL.

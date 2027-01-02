(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/FillWinModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 246 of its 279 lines of code are new or changed and 414 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zg_fwA_ins.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_fw_model Z_slow_model Z_slow_kit Zg_fw_model Zg_fw_insert.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface ZChecksum DeflateState DeflateLz FillWinModel DeflateSafe LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_defl_iface Z_fwA_defs Z_bkit Z_fwA_w0 Z_fwA_sloop Z_fwA_tail.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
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
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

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

Ltac join_x24 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode ?A None (TNode (TNode (TNode ?N16 ?x8 (TNode TEmpty (Some _) TEmpty)) ?x4 ?R12) ?x2 ?R6)) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut bsegs (fun ms' => ms' = MS (TNode A None (TNode (TNode (TNode N16 x8 (TNode TEmpty (Some v) TEmpty)) x4 R12) x2 R6)) F (wz pcj) fc None m rom))
  end.

Ltac pg := match goal with |- ?g => idtac g end.

Ltac join_x9 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode (TNode ?LL ?x1 (TNode (TNode ?N17 (Some _) ?N25) ?x5 ?R13)) None ?RR) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut bsegs (fun ms' => ms' = MS (TNode (TNode LL x1 (TNode (TNode N17 (Some v) N25) x5 R13)) None RR) F (wz pcj) fc None m rom))
  end.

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
Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.

Section TL.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (X : deflate_state) (inp : list Z) (nout lo sp : Z).
Variables (gp tp : word).

Variables (v8 v16 v24 : word) (c72 : cell) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 : word).
Hypothesis C72 : csize c72 = 8%nat.
Let S := dl_S L.

Let FRa := let s := dl_As L in
  [C8 v8; C8 v16; C8 v24; C8 (wz (s + 140)); C8 (wz (s + 144)); C8 (wz (s + 5960)); C8 (wz (s + 132)); C8 (wz (s + 176)); C8 (wz (s + 152)); c72].
Let FRb := let s := dl_As L in
  [C8 (wz 32506); C8 (wz (Z.shiftr (s + 104) 3 + SHB)); C8 (wz (s + 104)); C8 (wz (s + 172)); C8 (wz 32768);
   C8 (wz (Z.shiftr (s + 80) 3 + SHB)); C8 (wz (s + 80)); C8 (wz (Z.shiftr s 3 + SHB)); C8 (wz (Z.shiftr (s + 96) 3 + SHB)); C8 (wz (s + 96)); C8 (wz s);
   C8 (wz (Z.shiftr (s + 180) 3 + SHB)); C8 (wz (Z.shiftr (s + 172) 3 + SHB))] ++ fwA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0.
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) nout lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis FW : fw_wf 32768 32768 X.

Lemma I_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma I_INw : In (dl_Aw L, 65536) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.
Lemma I_INp : In (dl_Ap L, 65536) (rt_live RT Σ). Proof. apply LV. do 2 right. left. reflexivity. Qed.
Lemma I_INh : In (dl_Ah L, 65536) (rt_live RT Σ). Proof. apply LV. right. left. reflexivity. Qed.

Lemma fwA_condg : forall (u5 u6 u7 u10 u11 u13 u14 u15 u16 u17 u18 u20 u21 u22 u28 u29 u30 u31 : word) F fc (m0 mA : mem) (zp1 zp2 zp3 : list byte) (zresv : word)
    (X3 : deflate_state) (look : Z),
  (forall m', munch (fw_W L lo sp) m0 m' -> wmono bsegs m0 m' -> ART RT Σ m') -> munch (fw_W L lo sp) m0 mA -> wmono bsegs m0 mA ->
  mem_inv bsegs mA -> stk bsegs mA lo (sp + -288) -> DST haI bsegs mA L X3 -> rw_cells bsegs mA (sp + -288) FRa -> rw_cells bsegs mA (sp + -208) FRb ->
  rw_cells bsegs mA S (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv) -> zsh bsegs mA S 14 ->
  0 <= look < 2^32 -> (look <= 261 -> cs_avail_in (ds_strm X) = 0) ->
  evt bsegs (tailpost L X lo sp gp tp v8 v16 v24 c72 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 F fc m0 X3 zp1 zp2 zp3 zresv)
    (MS (fwR L sp gp tp (wz (dl_As L + 172)) u5 u6 u7 u10 u11 (wz look) u13 u14 u15 u16 u17 u18 u20 u21 u22 u28 u29 u30 u31)
        F (wz FW_COND) fc None mA (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LV FW C72.
  intros until look. intros AM MU WM MI STK ST FRa0 FRb0 ZS ZSH RL EXIT. unfold tailpost, FW_COND, FW_HIGH, fwR, fwA_saved in *. subst S FRa FRb.
  cbv zeta in FRa0, FRb0 |- *. cbn [app] in FRb0 |- *.
  destruct FW as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti _ _ _ _ Wpb Whb _].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof I_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU288 : bv_unsigned (wz (sp + -288)) = sp + -288) by (apply unsigned_lit; lia).
  unfold fw_W in AM, MU |- *.
  unfold zs_call_cells, zs_priv_cells in ZS |- *. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS |- *.
  pose proof ST as ST0. open_DST ST. open_A GA.
  zstep. zstep. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia.
  - apply evt_done. do 20 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|]. split; [exact ST0|]. split; [exact FRa0|]. split; [exact FRb0|]. split; [exact ZS| exact ZSH].
  -
    zstep. zstep. sl. zstep. zs. gF. zstep. al8 (dl_S L). gF. zstep. ck3. sl. zs. rewrite (EXIT ltac:(lia)) in ZS |- *. zstep. if_false. zstep.
    apply evt_done. do 20 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|]. split; [exact ST0|]. split; [exact FRa0|]. split; [exact FRb0|]. split; [exact ZS| exact ZSH].
Qed.

Definition FW_INSL : Z := 0x9ce88.

Definition il_postB (me m : mem) (x1 : word) (F : bvmap 5 word) (fc : bv 32) (look : Z) (s' : deflate_state)
    (hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4 : list byte) : machine_state -> Prop :=
  fun ms' => exists (v6 v7 v10 v11 v14 v28 v29 v30 v31 : word) (m' : mem),
    ms' = MS (fwR L sp gp tp x1 (wz (ds_hash_mask s')) v6 v7 v10 v11 (wz look) (wz (dl_Aw L)) v14
                 (wz (Z.shiftr (dl_As L + 128) 3 + SHB)) (wz (ds_hash_shift s')) (wz (18446744073709551615 - dl_Aw L))
                 (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 5932) 3 + SHB)) (wz (Z.shiftr (dl_As L + 5932) 3))
                 v28 v29 v30 v31)
             F (wz FW_COND) fc None m' (seg_rom bsegs)
    /\ munch [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ap L, dl_Ap L + 65536); (dl_Ah L, dl_Ah L + 65536)] m m'
    /\ wmono bsegs m m' /\ munch (fw_W L lo sp) me m' /\ wmono bsegs me m' /\ mem_inv bsegs m'
    /\ rw_cells bsegs m' (dl_As L) (dsA_cells L s' hA1 hA2 hA3 hA4 hA5)
    /\ rw_cells bsegs m' (dl_As L + 5881) (dsD_cells L s' hD0 hD1 hD2 hD3 hD4)
    /\ u8arr bsegs m' (dl_Aw L) (av8 (ds_window s') 65536)
    /\ u8arr bsegs m' (dl_Ap L) (u16s (av16 (ds_prev s') 32768))
    /\ u8arr bsegs m' (dl_Ah L) (u16s (av16 (ds_head s') 32768)).

Lemma fwA_insloop : forall (k : nat) (s : deflate_state) (str : Z) (me m : mem) (x1 x7 x10 x11 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32)
    (hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4 : list byte),
  ds_insert s = Z.of_nat k ->
  fw_wf 32768 32768 s -> 0 <= str -> ds_insert s = ds_strstart s - str -> (ds_insert s <> 0 -> 3 <= ds_lookahead s + ds_insert s) -> ds_lookahead s < 2^31 -> ds_ins_h s <= ds_hash_mask s ->
  (forall m', munch (fw_W L lo sp) me m' -> wmono bsegs me m' -> ART RT Σ m') -> munch (fw_W L lo sp) me m -> wmono bsegs me m -> mem_inv bsegs m ->
  rw_cells bsegs m (dl_As L) (dsA_cells L s hA1 hA2 hA3 hA4 hA5) ->
  rw_cells bsegs m (dl_As L + 5881) (dsD_cells L s hD0 hD1 hD2 hD3 hD4) ->
  u8arr bsegs m (dl_Aw L) (av8 (ds_window s) 65536) ->
  u8arr bsegs m (dl_Ap L) (u16s (av16 (ds_prev s) 32768)) ->
  u8arr bsegs m (dl_Ah L) (u16s (av16 (ds_head s) 32768)) ->
  evt bsegs (il_postB me m x1 F fc (ds_lookahead s) (fill_window_insert (Z.to_nat (ds_insert s)) s str) hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4)
    (MS (fwR L sp gp tp x1 (wz (ds_hash_mask s)) (wz (ds_insert s)) x7 x10 x11 (wz (ds_lookahead s)) (wz (dl_Aw L)) (wz str)
             (wz (Z.shiftr (dl_As L + 128) 3 + SHB)) (wz (ds_hash_shift s)) (wz (18446744073709551615 - dl_Aw L))
             (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 5932) 3 + SHB)) (wz (Z.shiftr (dl_As L + 5932) 3))
             x28 x29 x30 x31)
        F (wz FW_INSL) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LV C72.
  induction k as [|k IH]; intros s str me m x1 x7 x10 x11 x28 x29 x30 x31 F fc hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4 Hk FWs Hstr Hins Hbig Hlook Hih AM MU WM MI GA GD Gwin Gprev Ghead;
    unfold FW_INSL, fwR in *.
  -
    pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ap L, dl_Ap L + 65536); (dl_Ah L, dl_Ah L + 65536)] m) as MU0.
    pose proof (wmono_refl bsegs m) as WM0.
    rewrite Hk. change (Z.to_nat (Z.of_nat 0)) with 0%nat. cbn [fill_window_insert].
    assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
    zstep. brT.
    apply evt_done. unfold il_postB, FW_COND. do 9 eexists. exists m.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    split; [exact GA|]. split; [exact GD|]. split; [exact Gwin|]. split; [exact Gprev| exact Ghead].
  -
    pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ap L, dl_Ap L + 65536); (dl_Ah L, dl_Ah L + 65536)] m) as MU0.
    pose proof (wmono_refl bsegs m) as WM0.
    pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
    pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
    pose proof I_INs as INs. pose proof I_INw as INw. pose proof I_INp as INp. pose proof I_INh as INh.
    assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
    pose proof FWs as FW0. destruct FWs as [Wws _ Wwl _ Wpl Wwm Whs Whsr Whl Whm Whsh Wins Wlook Wsl _ Wih _ _ _ _ _ _ _ _ Wwb Wpb Whb _].
    specialize (Hbig ltac:(lia)).
    unfold dsA_cells in GA. unfold dsD_cells in GD. unfold fw_W in MU, AM |- *.
    pose proof (av16_zlength (ds_prev s) 32768 ltac:(lia)) as L16p. pose proof (av16_zlength (ds_head s) 32768 ltac:(lia)) as L16h.
    pose proof (av8_zlength (ds_window s) 65536 ltac:(lia)) as LW.
    rewrite (P.Zg_fw_insert.fill_window_insert_next s str) by lia.
    pose proof (la_sw _ _ LAY) as Qsw. pose proof (la_sp _ _ LAY) as Qsp. pose proof (la_sh _ _ LAY) as Qsh. unfold apart in Qsw, Qsp, Qsh.
    zstep. brF.

    zstep. zstep. zstep. rewrite ?Z.mod_small by lia. zstep. gdecide_false.
    zstep. sl.
    zstep. ck3. zs. sl.
    ld8 Gwin (ds_window s) 65536 (dl_Aw L) (str + 2) ltac:(apply Wwb; lia).
    zstep. zstep. zstep.
    rewrite (P.Z_slow_model.hash_mach s (ds_ins_h s) (arr_get (ds_window s) (str + 2))) by lia.
    pose proof (P.Z_slow_model.update_hash_range s (ds_ins_h s) (arr_get (ds_window s) (str + 2)) ltac:(lia)) as Rhv.
    change (update_hash _ _ _) with (P.Zg_fw_insert.il_h s str) in Rhv |- *.
    remember (P.Zg_fw_insert.il_h s str) as h eqn:Eh.
    zs.

    zstep. zstep. sl.
    zs.
    zstep. zstep. rewrite (P.Z_slow_model.shl32_shr31 h) by lia.
    zstep.
    gF. zstep. zstep. zstep. gX. gF.
    zstep. al2 (dl_Ah L + 2 * h). gF.
    ck3. sl.
    zstep. zstep. sl.
    ld16 Ghead (ds_head s) 32768 (dl_Ah L) h ltac:(apply Whb; lia).

    ck3. zs. sl. zs.
    zstep.
    pose proof (land_upper_both str (ds_w_mask s) ltac:(lia) ltac:(lia)) as Rpi.
    remember (Z.land str (ds_w_mask s)) as pi eqn:Epi.
    zstep. rewrite (Z.shiftl_mul_pow2 pi 1) by lia. change (2^1) with 2. rewrite (Z.mul_comm pi 2).
    zstep.
    gF. zstep. zstep. zstep. gX. gF.
    zstep. al2 (dl_Ap L + 2 * pi). gF.
    ck3. sl.

    clear Qsw Qsh. pose proof (la_wp _ _ LAY) as Qwp. pose proof (la_ph _ _ LAY) as Qph. unfold apart in Qwp, Qph.
    st16 Gprev (ds_prev s) 32768 (dl_Ap L) pi (arr_get (ds_head s) h) ltac:(reflexivity).

    gF. zstep. sl.
    clear Qsp Qwp. pose proof (la_sh _ _ LAY) as Qsh. pose proof (la_wh _ _ LAY) as Qwh. unfold apart in Qsh, Qwh.
    st16 Ghead (ds_head s) 32768 (dl_Ah L) h (wrap16 str) ltac:(apply le2_wz_mod; rewrite unsigned_lit by lia; rewrite wrap16_mod, Z.mod_mod by lia; reflexivity).
    clear Qwh Qph. pose proof (la_sw _ _ LAY) as Qsw. pose proof (la_sp _ _ LAY) as Qsp. unfold apart in Qsw, Qsp.

    zstep. sl.
    zs. zs. zs. zs.
    name_mem m1.
    zstep.
    zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
    +
      replace (ds_lookahead s + (ds_insert s - 1) <? 3) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
      replace (wz (ds_insert s + -1)) with (wz (ds_insert (P.Zg_fw_insert.il_next s str))) by (unfold P.Zg_fw_insert.il_next; dsred; f_equal; lia).
      replace (wz (ds_hash_mask s)) with (wz (ds_hash_mask (P.Zg_fw_insert.il_next s str))) by (unfold P.Zg_fw_insert.il_next; dsred; reflexivity).
      replace (wz (ds_hash_shift s)) with (wz (ds_hash_shift (P.Zg_fw_insert.il_next s str))) by (unfold P.Zg_fw_insert.il_next; dsred; reflexivity).
      replace (wz (ds_lookahead s)) with (wz (ds_lookahead (P.Zg_fw_insert.il_next s str))) by (unfold P.Zg_fw_insert.il_next; dsred; reflexivity).
      eapply evt_mono.
      * eapply (IH (P.Zg_fw_insert.il_next s str) (str + 1) me m1).
        -- unfold P.Zg_fw_insert.il_next. dsred. lia.
        -- unfold P.Zg_fw_insert.il_next. rewrite <- Eh, <- Epi. destruct FW0; constructor; dsred; try assumption; try lia;
             first [ rewrite arr_len_set; assumption
                   | intros i Hi; rewrite arr_get_set; destruct (_ && _); first [apply wrap16_range| apply Whb; lia| apply Wpb; lia] ].
        -- lia.
        -- unfold P.Zg_fw_insert.il_next. dsred. lia.
        -- unfold P.Zg_fw_insert.il_next. dsred. lia.
        -- unfold P.Zg_fw_insert.il_next. dsred. lia.
        -- unfold P.Zg_fw_insert.il_next. dsred. rewrite <- Eh. lia.
        -- exact AM.
        -- exact MU.
        -- exact WM.
        -- assumption.
        -- unfold dsA_cells, P.Zg_fw_insert.il_next. dsred. rewrite <- Eh. close_cells GA.
        -- unfold dsD_cells, P.Zg_fw_insert.il_next. dsred. close_cells GD.
        -- unfold P.Zg_fw_insert.il_next. dsred. exact Gwin.
        -- unfold P.Zg_fw_insert.il_next. dsred. rewrite <- Eh, <- Epi. exact Gprev.
        -- unfold P.Zg_fw_insert.il_next. dsred. rewrite <- Eh. exact Ghead.
      * cbv beta. intros ms' (v6 & v7 & v10 & v11 & v14 & v28 & v29 & v30 & v31 & m2 & -> & MU2 & WM2 & MUe2 & WMe2 & MI2 & GA2 & GD2 & W2 & P2 & H2).
        unfold il_postB. exists v6, v7, v10, v11, v14, v28, v29, v30, v31, m2.
        split; [unfold P.Zg_fw_insert.il_next; dsred; reflexivity|].
        split; [eapply munch_trans; [exact MU0| exact MU2]|]. split; [eapply wmono_trans; [exact WM0| exact WM2]|].
        split; [exact MUe2|]. split; [exact WMe2|]. split; [exact MI2|]. split; [exact GA2|]. split; [exact GD2|]. split; [exact W2|]. split; [exact P2| exact H2].
    +
      replace (ds_lookahead s + (ds_insert s - 1) <? 3) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
      zstep. apply evt_done. unfold il_postB, FW_COND. do 9 eexists. exists m1.
      split; [unfold P.Zg_fw_insert.il_next; dsred; reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
      split; [unfold dsA_cells, P.Zg_fw_insert.il_next; dsred; rewrite <- Eh; close_cells GA|].
      split; [unfold dsD_cells, P.Zg_fw_insert.il_next; dsred; close_cells GD|].
      split; [unfold P.Zg_fw_insert.il_next; dsred; exact Gwin|].
      split; [unfold P.Zg_fw_insert.il_next; dsred; rewrite <- Eh, <- Epi; exact Gprev| unfold P.Zg_fw_insert.il_next; dsred; rewrite <- Eh; exact Ghead].
Qed.
End TL.

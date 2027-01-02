(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: the faster step tactics of Lib/WalkMem.v are loaded; comments that say nothing
   about the proof are taken out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_fw_model Z_fw_read Zg_fw_model Zg_sto_model Z_dkit Z_tr_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface ZChecksum AdlerModel DeflateState DeflateLz FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require RefDeflStored1.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_rlkit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_defl_iface Z_bkit Zg_adler32_ifaceA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Z_fwA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib Require Import asan_ubsan_agrees_alloc_forced_only.Lib.WalkMem.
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
Local Ltac OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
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
Ltac pg := match goal with |- ?g => idtac g end.

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac slT := zstep; if_true.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into id end.

Ltac join_x9 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode (TNode ?LL ?x1 (TNode (TNode ?N17 (Some _) ?N25) ?x5 ?R13)) None ?RR) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut bsegs (fun ms' => ms' = MS (TNode (TNode LL x1 (TNode (TNode N17 (Some v) N25) x5 R13)) None RR) F (wz pcj) fc None m rom))
  end.

Definition ZB_READ_BUF : Z := 0x8e494.
Definition ZB_RB_MCPY_RA : Z := 0x8e53c.
Definition ZB_RB_CNT : Z := 0x8e5ec.

Definition ZB_RB_STACK : Z := 80 + RT_STACK.

Definition rbB_saved (s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition rbB_W1 (L : dlay) (lo sp : Z) : list (Z * Z) := [(lo, sp); (dl_S L, dl_S L + 112)].
Definition rbB_W2 (L : dlay) (lo sp : Z) : list (Z * Z) := [(lo, sp + -80); (dl_S L, dl_S L + 112)].

Definition rb_bytes (X : deflate_state) (n : Z) : list Z := arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n.

Definition rbB_cells (L : dlay) (X : deflate_state) (l : list Z) (n : Z) (p1 p2 p3 : list byte) (resv : word) : list cell :=
  [C8 (wz (dl_NI L + (cs_next_in (ds_strm X) + n))); C4 (wz (cs_avail_in (ds_strm X) - n)); CB 4 p1;
   C8 (wz (wrap64 (cs_total_in (ds_strm X) + n)));
   C8 (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X))))); C4 (wz (cs_avail_out (ds_strm X))); CB 4 p2;
   C8 (wz (cs_total_out (ds_strm X)));
   C8 (wz (msg_ptr haI (cs_msg (ds_strm X)))); C8 (wz (dl_As L)); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0);
   C4 (wz (cs_data_type (ds_strm X))); CB 4 p3; C8 (wz (P.Zg_fw_model.rbn_adler X l)); C8 resv].

Lemma rbn_cellsB : forall L X (l : list Z) (n : Z) p1 p2 p3 resv,
  zs_call_cells haI L (P.Zg_fw_model.rbn_strm X l n) p1 p2 p3 resv = rbB_cells L X l n p1 p2 p3 resv.
Proof.
  intros. unfold zs_call_cells, zs_priv_cells, rbB_cells, P.Zg_fw_model.rbn_strm, P.Zg_fw_model.rbn_adler. destruct (ds_wrap X =? 1); reflexivity.
Qed.

Definition rbw_W (L : dlay) (lo sp : Z) : list (Z * Z) := [(lo, sp); (dl_S L, dl_S L + 112); (dl_Aw L, dl_Aw L + DS_WIN)].
Definition rbo_W (L : dlay) (rest0 : list byte) (lo sp : Z) : list (Z * Z) := [(lo, sp); (dl_S L, dl_S L + 112); (dl_NO L, dl_NO L + Z.of_nat (length rest0))].

Lemma arr_slice_of_list : forall l i n, 0 <= i -> 0 <= n -> i + n <= zlength l ->
  arr_slice (arr_of_list l) i n = firstn (Z.to_nat n) (skipn (Z.to_nat i) l).
Proof.
  intros l i n Hi Hn Hin. unfold zlength in Hin. apply (nth_ext _ _ 0 0).
  - rewrite P.Z_dkit.arr_slice_length', length_firstn, length_skipn. lia.
  - intros k Hk. rewrite P.Z_dkit.arr_slice_length' in Hk. unfold arr_slice. rewrite arr_slice_nat_nth by exact Hk.
    rewrite P.Z_fw_read.arr_get_of_list_nth by lia. rewrite nth_firstn, nth_skipn. replace (k <? Z.to_nat n)%nat with true by (symmetry; apply Nat.ltb_lt; exact Hk).
    f_equal. lia.
Qed.

Lemma din_bytesB : forall (m : mem) L inp i n, din bsegs m L inp -> 0 <= i -> 0 <= n -> i + n <= zlength inp ->
  bytes_at bsegs m (dl_NI L + i) (zb8 (arr_slice (arr_of_list inp) i n)).
Proof.
  intros m L inp i n D Hi Hn Hin. unfold din in D. unfold zlength in Hin.
  rewrite (arr_slice_of_list inp i n Hi Hn ltac:(unfold zlength; lia)).
  rewrite <- (firstn_skipn (Z.to_nat i) (zb8 inp)) in D. apply bytes_at_app in D. destruct D as [_ D].
  rewrite length_firstn, zb8_length in D. replace (Z.of_nat (Nat.min (Z.to_nat i) (length inp))) with i in D by lia.
  rewrite <- (firstn_skipn (Z.to_nat n) (skipn (Z.to_nat i) (zb8 inp))) in D. apply bytes_at_app in D. destruct D as [D _].
  unfold zb8 in *. rewrite skipn_map, firstn_map in D. exact D.
Qed.

Lemma Forall_slice_list : forall (P : Z -> Prop) l i n, Forall P l -> 0 <= i -> 0 <= n -> i + n <= zlength l -> Forall P (arr_slice (arr_of_list l) i n).
Proof.
  intros P l i n F Hi Hn Hin. rewrite arr_slice_of_list by assumption. apply (incl_Forall (l1 := l)); [| exact F].
  intros x Hx. rewrite <- (firstn_skipn (Z.to_nat i) l). apply in_or_app. right.
  rewrite <- (firstn_skipn (Z.to_nat n) (skipn (Z.to_nat i) l)). apply in_or_app. left. exact Hx.
Qed.

Section STMT.
Variable RT : rt_sig.

Definition read_buf_win_cpsB : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : dlay) (X : deflate_state) (inp : list Z) (nout lo off more : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = wz (dl_S L) -> a1 = wz (dl_Aw L + off) -> a2 = wz more -> tp = wz TP_A ->
  DREP haI bsegs m L X -> din bsegs m L inp -> P.Z_defl_iface.din_tie inp X ->
  denvA RT Σ m L (bv_unsigned sp) lo -> lo + ZB_RB_STACK <= bv_unsigned sp ->
  dlay_below L lo (bv_unsigned sp) -> dio_sep haI L (zlength inp) nout lo ->
  (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp)) ->
  0 <= off -> 0 <= more < 2^31 -> off + more <= 65536 ->
  0 <= ds_wrap X <= 2 -> ds_wrap X <> 2 -> (ds_wrap X = 1 -> 0 <= cs_adler (ds_strm X) < 2^64) ->
  0 <= cs_next_in (ds_strm X) -> 0 <= cs_avail_in (ds_strm X) < 2^31 ->
  cs_next_in (ds_strm X) + cs_avail_in (ds_strm X) <= zlength inp -> 0 <= cs_total_in (ds_strm X) < 2^64 ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZB_READ_BUF m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (rbw_W L lo (bv_unsigned sp)) 0 m
            (fun v m' => v = wz (snd (read_buf X (RB_window off) more))
                         /\ DREP haI bsegs m' L (fst (read_buf X (RB_window off) more)) /\ din bsegs m' L inp)).

Definition read_buf_out_cpsB : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : dlay) (X : deflate_state) (inp : list Z) (rest0 : list byte) (lo more : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = wz (dl_S L) -> a1 = wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X)))) -> a2 = wz more -> tp = wz TP_A ->
  DREP haI bsegs m L X -> din bsegs m L inp -> P.Z_defl_iface.din_tie inp X -> dout bsegs m L rest0 (ds_strm X) ->
  denvA RT Σ m L (bv_unsigned sp) lo -> lo + ZB_RB_STACK <= bv_unsigned sp ->
  dlay_below L lo (bv_unsigned sp) -> dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo ->
  (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp)) -> (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  (Z.of_nat (length (cs_out_rev (ds_strm X))) + more <= Z.of_nat (length rest0)) -> 0 <= more < 2^31 ->
  0 <= ds_wrap X <= 2 -> ds_wrap X <> 2 -> (ds_wrap X = 1 -> 0 <= cs_adler (ds_strm X) < 2^64) ->
  0 <= cs_next_in (ds_strm X) -> 0 <= cs_avail_in (ds_strm X) < 2^31 ->
  cs_next_in (ds_strm X) + cs_avail_in (ds_strm X) <= zlength inp -> 0 <= cs_total_in (ds_strm X) < 2^64 ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZB_READ_BUF m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (rbo_W L rest0 lo (bv_unsigned sp)) 0 m
            (fun v m' => let n := P.Z_fw_model.rb_len X more in let l := rb_bytes X n in
                         v = wz n
                         /\ (exists p1 p2 p3 resv, rw_cells bsegs m' (dl_S L) (if n =? 0 then zs_call_cells haI L (ds_strm X) p1 p2 p3 resv else rbB_cells L X l n p1 p2 p3 resv))
                         /\ DST haI bsegs m' L X /\ din bsegs m' L inp
                         /\ dout bsegs m' L rest0 (if n =? 0 then ds_strm X else cs_emit (ds_strm X) l))).
End STMT.

Section RB.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis ADLER : adler32_specA.

Section W.
Variables (Σ : rts RT) (L : dlay) (X : deflate_state) (inp : list Z) (nout lo sp : Z).
Variables (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Let S := dl_S L.
Hypothesis LO : lo + 256 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) nout lo.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).

Hypothesis RAI : 0 <= cs_avail_in (ds_strm X) < 2^31.
Hypothesis RNI : 0 <= cs_next_in (ds_strm X).
Hypothesis RTI : 0 <= cs_total_in (ds_strm X) < 2^64.
Hypothesis INL : cs_next_in (ds_strm X) + cs_avail_in (ds_strm X) <= zlength inp.

Lemma W_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.

Definition rb_ret0 (ra : word) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F' fc',
    ms = MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F' (ret_pc ra) fc' None m1 (seg_rom bsegs)
    /\ munch [(lo, sp)] me m1 /\ wmono bsegs me m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo sp.

Lemma rb_w1z : forall (ra t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (zp1 zp2 zp3 : list byte) (zresv : word) (D more : Z),
  stk bsegs me lo sp -> mem_inv bsegs me -> client_consts me ->
  rw_cells bsegs me S (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv) -> zsh bsegs me S 14 ->
  0 <= D < 2^64 -> 0 <= more < 2^32 -> P.Z_fw_model.rb_len X more = 0 -> 0 <= bv_unsigned ra < 2^64 ->
  evt bsegs (rb_ret0 ra)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) (wz D) (wz more) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZB_READ_BUF) fc None me (seg_rom bsegs)).
Proof using LO LOS SPH LAY BEL RAI.
  intros until more. intros STK MI CC ZS ZSH RD RM N0 RRA. unfold ZB_READ_BUF, rb_ret0 in *. subst S.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb' & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_zs _ _ LAY) as SEP4. pose proof (la_zS _ _ LAY) as SEP9. unfold apart, sh_apart in SEP4, SEP9.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EU80 : bv_unsigned (wz (sp + -80)) = sp + -80) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, sp)] me) as MU. pose proof (wmono_refl bsegs me) as WM.
  unfold zs_call_cells, zs_priv_cells in ZS |- *. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS |- *.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold P.Z_fw_model.rb_len in N0.
  carve_frame 80%nat STK.
  apply (rw_cells_split_CB bsegs _ _ [] 80 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  zstep. do 9 lstep.

  gF. zstep. zstep. al8 (dl_S L). gF. zstep.
  zstep. zstep. clear G1. zstep.

  zstep. ck3. sl. zs. zstep. zstep.
  join_x9 (wz 0) 0x8e500.
  { if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
    - apply evt_done. replace (cs_avail_in (ds_strm X)) with 0 by (destruct (Z.ltb_spec more (cs_avail_in (ds_strm X))); lia). reflexivity.
    - zstep. apply evt_done. replace more with 0 by (destruct (Z.ltb_spec more (cs_avail_in (ds_strm X))); lia). reflexivity. }
  intros ms' ->.
  zstep. brT.
  do 11 zstep. release_frame FR STK sp. zstep.
  apply evt_done. do 17 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| exact STK].
Qed.

Lemma rb_w1m : forall (ra t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (zp1 zp2 zp3 : list byte) (zresv : word) (D more n : Z),
  stk bsegs me lo sp -> mem_inv bsegs me -> client_consts me ->
  rw_cells bsegs me S (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv) -> zsh bsegs me S 14 ->
  0 <= D < 2^64 -> 0 <= more < 2^32 -> n = P.Z_fw_model.rb_len X more -> 0 < n ->
  evt bsegs (fun ms => exists (m1 : mem) (j0 : list byte) (x14 : word),
      ms = MS (mkR (wz ZB_RB_MCPY_RA) (wz (sp + -80)) gp tp t0 t1 t2 (wz S) (wz n) (wz D) (wz (dl_NI L + cs_next_in (ds_strm X))) (wz n)
                   (wz (cs_avail_in (ds_strm X) - n)) x14 a5 a6 a7 (wz D) (wz n) s4 (wz SHB) (wz (Z.shiftr S 3 + SHB)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz e_asan_memcpy) fc None m1 (seg_rom bsegs)
      /\ munch (rbB_W1 L lo sp) me m1 /\ wmono bsegs me m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (sp + -80)
      /\ rw_cells bsegs m1 (sp + -80) (CB 8 j0 :: rbB_saved s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells bsegs m1 S (zs_call_cells haI L (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - n)) zp1 zp2 zp3 zresv) /\ zsh bsegs m1 S 14)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) (wz D) (wz more) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZB_READ_BUF) fc None me (seg_rom bsegs)).
Proof using LO LOS SPH LAY BEL IO RAI RNI INL.
  intros until n. intros STK MI CC ZS ZSH RD RM En Pn. unfold ZB_READ_BUF, ZB_RB_MCPY_RA, e_asan_memcpy, rbB_saved, rbB_W1 in *. subst S.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb' & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof IO as IO'. destruct IO' as [NI0 NO0 _ _ SEPis SEPiw _ _ _ SEPiS _ _ _ _ _ _ _ _].
  pose proof (la_zs _ _ LAY) as SEP4. pose proof (la_zS _ _ LAY) as SEP9. unfold apart, sh_apart in SEP4, SEP9, SEPis, SEPiw, SEPiS.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EU80 : bv_unsigned (wz (sp + -80)) = sp + -80) by (apply unsigned_lit; lia).
  pose proof (P.Zg_fw_model.rb_len_range X more ltac:(lia) ltac:(lia)) as RN. rewrite <- En in RN. destruct RN as (RN1 & RN2 & RN3).
  unfold zlength in *.
  pose proof (munch_refl [(lo, sp); (dl_S L, dl_S L + 112)] me) as MU. pose proof (wmono_refl bsegs me) as WM.
  unfold zs_call_cells, zs_priv_cells in ZS |- *. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS |- *. dsred.
  destruct CC as (G1 & G2 & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  carve_frame 80%nat STK.
  apply (rw_cells_split_CB bsegs _ _ [] 80 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  zstep. do 9 lstep.

  gF. zstep. zstep. al8 (dl_S L). gF. zstep.
  zstep. zstep. clear G1. zstep.

  zstep. ck3. sl. zs. zstep. zstep.
  join_x9 (wz n) 0x8e500.
  { if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
    - apply evt_done. rewrite En. unfold P.Z_fw_model.rb_len. destruct (Z.ltb_spec more (cs_avail_in (ds_strm X))); [exfalso; lia| reflexivity].
    - zstep. apply evt_done. rewrite En. unfold P.Z_fw_model.rb_len.
      destruct (Z.ltb_spec more (cs_avail_in (ds_strm X))); [reflexivity| replace more with (cs_avail_in (ds_strm X)) by lia; reflexivity]. }
  intros ms' ->.
  zstep. brF.

  zstep. sl. zstep. zstep. zs. zstep. zstep. sl. zs.
  zstep. zstep. zstep. zstep. rewrite ?Z.mod_small by lia. zstep.
  rewrite bv_swrap32_id in ZS by lia.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [exact FR|]. split; [exact ZS| exact ZSH].
Qed.

Definition rb_retn (ra : word) (m : mem) (X2 : deflate_state) (l : list Z) (n : Z) (zp1 zp2 zp3 : list byte) (zresv : word) : machine_state -> Prop :=
  fun ms => exists (m3 : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F' fc',
    ms = MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F' (ret_pc ra) fc' None m3 (seg_rom bsegs)
    /\ munch (rbB_W2 L lo sp) m m3 /\ wmono bsegs m m3 /\ mem_inv bsegs m3 /\ stk bsegs m3 lo sp
    /\ rw_cells bsegs m3 S (rbB_cells L X l n zp1 zp2 zp3 zresv) /\ zsh bsegs m3 S 14 /\ DST haI bsegs m3 L X2.

Lemma rb_cnt : forall (ra u1 u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u20 u23 u28 u29 u30 u31 : word) F fc (m0 mA : mem) (j0 : list byte)
    (zp1 zp2 zp3 : list byte) (zresv : word) (X2 : deflate_state) (l : list Z) (D n : Z),
  rw_cells bsegs mA S
    [C8 (wz (dl_NI L + cs_next_in (ds_strm X))); C4 (wz (cs_avail_in (ds_strm X) - n)); CB 4 zp1; C8 (wz (cs_total_in (ds_strm X)));
     C8 (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X))))); C4 (wz (cs_avail_out (ds_strm X))); CB 4 zp2; C8 (wz (cs_total_out (ds_strm X)));
     C8 (wz (msg_ptr haI (cs_msg (ds_strm X)))); C8 (wz (dl_As L)); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0);
     C4 (wz (cs_data_type (ds_strm X))); CB 4 zp3; C8 (wz (P.Zg_fw_model.rbn_adler X l)); C8 zresv] ->
  rw_cells bsegs mA (sp + -80) (CB 8 j0 :: rbB_saved s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  zsh bsegs mA S 14 -> DST haI bsegs mA L X2 ->
  munch (rbB_W2 L lo sp) m0 mA -> wmono bsegs m0 mA -> mem_inv bsegs mA -> stk bsegs mA lo (sp + -80) ->
  0 < n <= cs_avail_in (ds_strm X) -> 0 <= bv_unsigned ra < 2^64 ->
  evt bsegs (rb_retn ra m0 X2 l n zp1 zp2 zp3 zresv)
    (MS (mkR u1 (wz (sp + -80)) gp tp u5 u6 u7 (wz S) (wz n) u10 u11 u12 u13 u14 u15 u16 u17 (wz D) (wz n) u20 (wz SHB) (wz (Z.shiftr S 3 + SHB)) u23
             s8 s9 s10 s11 u28 u29 u30 u31)
        F (wz ZB_RB_CNT) fc None mA (seg_rom bsegs)).
Proof using LO LOS SPH LAY BEL IO RAI RNI RTI INL.
  intros until n. intros ZS FR ZSH ST MU WM MI STK Rn RRA. unfold rb_retn, ZB_RB_CNT, rbB_saved, rbB_W2 in *. subst S.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb' & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof IO as IO'. destruct IO' as [NI0 NO0 _ _ SEPis SEPiw _ _ _ SEPiS _ _ _ _ _ _ _ _].
  pose proof (la_zs _ _ LAY) as SEP4. pose proof (la_zS _ _ LAY) as SEP9. unfold apart, sh_apart in SEP4, SEP9, SEPis, SEPiw, SEPiS.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EU80 : bv_unsigned (wz (sp + -80)) = sp + -80) by (apply unsigned_lit; lia).
  unfold zlength in *.
  pose proof ST as ST0. clear ST.
  pose proof (munch_refl [(lo, sp); (dl_S L, dl_S L + 112)] mA) as MUf.

  zstep. sl. zs. zstep. gF. gF. gF. zstep. sl. zs.

  zstep. ck3. sl. zs. zstep. zs.

  zstep. do 9 zstep. zstep. release_frame FR STK sp. zstep.
  name_mem m3.
  assert (ST1 : DST haI bsegs m3 L X2).
  { apply (DST_agree haI bsegs mA m3 L _ ST0); eapply (ag_blocks_munch haI); [exact LAY| exact MUf| ..];
    pose proof (la_Sb _ _ LAY) as SEPb; pose proof (la_Sp _ _ LAY) as SEPp; pose proof (la_Sh _ _ LAY) as SEPh;
    pose proof (la_Ss _ _ LAY) as SEPs; pose proof (la_Sw _ _ LAY) as SEPw;
    unfold apart in SEPb, SEPp, SEPh, SEPs, SEPw; cbn [disjoint_from]; lia. }
  apply evt_done. do 17 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK|].
  split; [| split; [exact ZSH| exact ST1]].
  unfold rbB_cells. close_cells ZS.
Qed.

Lemma rb_w2 : forall (ra u1 u5 u6 u7 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31 : word) F fc (m : mem) (j0 : list byte) (zp1 zp2 zp3 : list byte) (zresv : word)
    (X2 : deflate_state) (l : list Z) (D n : Z),
  (forall m', munch (rbB_W2 L lo sp) m m' -> wmono bsegs m m' -> ART RT Σ m') -> mem_inv bsegs m -> stk bsegs m lo (sp + -80) ->
  DST haI bsegs m L X2 -> ds_wrap X2 = ds_wrap X ->
  rw_cells bsegs m (sp + -80) (CB 8 j0 :: rbB_saved s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells bsegs m S (zs_call_cells haI L (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - n)) zp1 zp2 zp3 zresv) -> zsh bsegs m S 14 ->
  0 < n <= cs_avail_in (ds_strm X) -> 0 <= bv_unsigned ra < 2^64 ->
  0 <= ds_wrap X <= 2 -> ds_wrap X <> 2 -> (ds_wrap X = 1 -> 0 <= cs_adler (ds_strm X) < 2^64) ->
  0 < D -> D + n <= lo -> length l = Z.to_nat n -> Forall (fun b => 0 <= b < 256) l ->
  bytes_at bsegs m D (zb8 l) -> acc bsegs m D n ->
  evt bsegs (rb_retn ra m X2 l n zp1 zp2 zp3 zresv)
    (MS (mkR u1 (wz (sp + -80)) gp tp u5 u6 u7 (wz S) (wz n) (wz D) u11 u12 u13 u14 u15 u16 u17 (wz D) (wz n) s4 (wz SHB) (wz (Z.shiftr S 3 + SHB)) s7
             s8 s9 s10 s11 u28 u29 u30 u31)
        F (wz ZB_RB_MCPY_RA) fc None m (seg_rom bsegs)).
Proof using AF ADLER LO LOS SPH LAY BEL IO LOW LV RAI RNI RTI INL.
  intros until n. intros AM MI STK ST EW FR ZS ZSH Rn RRA RWR W2 RAD D0 DLO Ll Bl BY ACC. unfold ZB_RB_MCPY_RA, rbB_saved in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb' & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof IO as IO'. destruct IO' as [NI0 NO0 _ _ SEPis SEPiw _ _ _ SEPiS _ _ _ _ _ _ _ _].
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zs _ _ LAY) as SEP4. pose proof (la_zS _ _ LAY) as SEP9.
  unfold apart, sh_apart in SEP1, SEP4, SEP9, SEPis, SEPiw, SEPiS.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof W_INs as INs.
  assert (EU80 : bv_unsigned (wz (sp + -80)) = sp + -80) by (apply unsigned_lit; lia).
  assert (LBZ : Z.of_nat (length (zb8 l)) = n) by (rewrite zb8_length, Ll; lia).
  unfold zlength in *.
  pose proof (munch_refl (rbB_W2 L lo sp) m) as MU. pose proof (wmono_refl bsegs m) as WM. unfold rbB_W2 in MU, AM |- *.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. dsred_in ZS.
  pose proof ST as ST0. open_DST ST. open_A GA. dsred_in GA. rewrite EW in GA. unfold S in *.
  pose proof (munch_refl [(lo, sp + -80); (dl_S L, dl_S L + 112)] m) as MUf.

  zstep. ck3. sl. zs. gF. zstep. al8 (dl_As L). gF. zstep. ck3. sl. zs.
  zstep. zstep. brF.
  zstep. zstep. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
  -
    apply (rb_cnt ra _ _ _ _ _ _ _ _ _ _ _ _ s4 s7 _ _ _ _ F fc m m j0 zp1 zp2 zp3 zresv X2 l D n);
      [| exact FR| exact ZSH| exact ST0| exact MU| exact WM| exact MI| exact STK| lia| lia].
    unfold P.Zg_fw_model.rbn_adler. replace (ds_wrap X =? 1) with false by (symmetry; apply Z.eqb_neq; exact K4). exact ZS.
  -
    zstep. ck3. sl. zs. zstep. zstep.
    replace (wz n) with (wz (Z.of_nat (length (zb8 l)))) by (rewrite LBZ; reflexivity).
    zstep.
    call (ADLER (sp + -80) lo (cs_adler (ds_strm X)) D (zb8 l)).
    1:{ exact STK. } 1:{ lia. } 1:{ exact LOS. } 1:{ lia. } 1:{ apply RAD. lia. } 1:{ lia. }
    1:{ rewrite LBZ. lia. } 1:{ rewrite LBZ. lia. } 1:{ left. rewrite LBZ. lia. }
    1:{ exact BY. } 1:{ rewrite LBZ. exact ACC. } 1:{ apply (af_client_consts RT AF Σ). apply AM; assumption. } 1:{ assumption. }
    rewrite (P.Zg_sto_model.adler32_upd_spec (cs_adler (ds_strm X)) D l ltac:(pose proof (RAD ltac:(lia)); lia) ltac:(lia) Bl).
    rewrite LBZ.

    zstep. zstep. if_true. zs.
    name_mem mA.
    assert (ST2 : DST haI bsegs mA L X2).
    { apply (DST_agree haI bsegs m mA L _ ST0); eapply (ag_blocks_munch haI); [exact LAY| exact MUf| ..];
      pose proof (la_Sb _ _ LAY) as SEPb; pose proof (la_Sp _ _ LAY) as SEPp; pose proof (la_Sh _ _ LAY) as SEPh; pose proof (la_Sw _ _ LAY) as SEPw;
      unfold apart in SEPb, SEPp, SEPh, SEPw; cbn [disjoint_from]; lia. }
    lazymatch goal with |- evt _ _ (MS _ ?F1 _ ?fc1 _ _ _) =>
      eapply (rb_cnt ra _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F1 fc1 m mA j0 zp1 zp2 zp3 zresv X2 l D n);
      [| | exact ZSH| exact ST2| exact MU| exact WM| assumption| assumption| lia| lia] end.
    + unfold P.Zg_fw_model.rbn_adler. rewrite K4. cbn [Z.eqb Pos.eqb]. exact ZS.
    + exact FR.
Qed.

End W.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.
Hypothesis MCPY : memcpy_icontract RT e_asan_memcpy.

Theorem read_buf_win_proofB : read_buf_win_cpsB RT.
Proof.
  unfold read_buf_win_cpsB.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L X inp nout lo off more.
  intros FDO MST -> -> -> -> [ZS ST] DIN TIE ENV DEPTH BEL IO INC ROFF RM ROM RWR W2 RAD RNI RAI INL RTI. intros T c Hc Hk.
  pose proof (denvA_geom RT AF Σ m L _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  destruct ENV as [ART0 MI0 ST0 LOW TOP AL SP0 LV (f & k & INf & Ff1 & Ff2) ZSH FRM LIBm].
  unfold ZB_RB_STACK, RT_STACK in DEPTH.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (st_lay _ _ _ _ _ _ ST) as LAY.
  pose proof (dlayA_ranges haI L LAY) as ((Rs0 & _ & Rs1) & (Rw0 & _ & Rw1) & (Rp0 & _ & Rp1) & (Rh0 & _ & Rh1) & (Rb0 & _ & Rb1) & (RS0 & RS8 & RS1 & RSt)). cbn [di_top haI] in RSt.
  assert (ALq : exists q, sp_ = 16 * q) by (exists (sp_ / 16); clear - AL; subst sp_; Z.div_mod_to_equations; lia). clear AL.
  pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'. unfold zlength in *.
  pose proof (la_Sb _ _ LAY) as SEPSb. pose proof (la_Sp _ _ LAY) as SEPSp. pose proof (la_Sh _ _ LAY) as SEPSh. pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_Sw _ _ LAY) as SEPSw.
  pose proof (io_iS _ _ _ _ _ IO) as SEPiS. pose proof (io_iw _ _ _ _ _ IO) as SEPiw. pose proof (io_is _ _ _ _ _ IO) as SEPis.

  assert (G_LO : lo + 256 <= sp_) by (clear - DEPTH; lia).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_frames_range RT AF Σ m f k ART0 INf) as (FR0 & FRr1 & _). pose proof (fs_size_nonneg k) as FSZ.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  assert (INw : In (dl_Aw L, 65536) (rt_live RT Σ)) by (apply LV; do 3 right; left; reflexivity).

  assert (WC : wclient (rbw_W L lo sp_) (rt_live RT Σ) (rt_frames RT Σ) lo).
  { clear - TOP INf Ff1 Ff2 INw. unfold rbw_W. apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
    apply wclient_cons; [intros x Hx; right; right; right; left; exists f, k; split; [exact INf| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx; right; right; left; exists (dl_Aw L), 65536; split; [exact INw| lia]. }
  assert (AM : forall m', munch (rbw_W L lo sp_) m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU WM; exact (ART_of_munch RT AF Σ m m' _ lo ART0 LOW MU WM WC)).
  destruct ZS as (zp1 & zp2 & zp3 & zresv & ZS).
  destruct TIE as [TIE1 TIE2].
  pose proof (bv_unsigned_in_range 64 ra) as RRA. unfold bv_modulus in RRA. cbn in RRA.
  remember (P.Z_fw_model.rb_len X more) as n eqn:En.
  pose proof (P.Zg_fw_model.rb_len_range X more ltac:(lia) ltac:(lia)) as RN. rewrite <- En in RN. destruct RN as (RN1 & RN2 & RN3).
  destruct (Z.eq_dec n 0) as [N0|N0]; [clear RN3| assert (NP : 0 < n) by (clear - N0 RN1; lia); clear RN3].
  -
    pose proof (rb_w1z L X lo sp_ gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m G_LO G_LOS G_SPH LAY BEL RAI
                  ra t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc zp1 zp2 zp3 zresv (dl_Aw L + off) more
                  ST0 MI0 (af_client_consts RT AF Σ m ART0) ZS ZSH ltac:(lia) ltac:(lia) ltac:(rewrite <- En; exact N0) ltac:(lia)) as W.
    rewrite <- ESP in W.
    walk_cps W c Hc Σ MST. intros c1 Hc1. clear Hc.
    apply Hk. exists Σ. split; [| split; [reflexivity| split; [reflexivity| split; [reflexivity| lia]]]].
    eapply ASTA_conseq; [exact Hc1|].
    intros ms (m1 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & -> & MU1 & WM1 & MI1 & STK1).
    exists (wz 0), m1. split; [rewrite ESP; unfold ret_st; do 16 eexists; reflexivity|].
    assert (MU1' : munch (rbw_W L lo sp_) m m1) by (intros a Ho; clear - MU1 Ho; apply MU1; unfold rbw_W in Ho; cbn [outside] in Ho |- *; lia).
    split; [split; [exact (AM m1 MU1' WM1)| split; [exact MI1| split; [exact WM1| exact STK1]]]|].
    split; [intros a Ha Ho; apply MU1'; exact Ho|].
    unfold read_buf. cbv zeta. unfold P.Z_fw_model.rb_len in En. rewrite <- En, N0. cbn [Z.eqb fst snd].
    split; [reflexivity|]. split.
    + split; [exists zp1, zp2, zp3, zresv; apply (rw_cells_agree bsegs m m1 _ _ ZS)|].
      * unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app]. apply (agree_iv_of_munch _ m m1 _ _ MU1); [lia| lia| cbn [disjoint_from]; lia].
      * apply (DST_agree haI bsegs m m1 L X ST). eapply (ag_blocks_munch haI); [exact LAY| exact MU1| ..]; cbn [disjoint_from]; lia.
    + apply (din_agree bsegs m m1 L inp DIN). apply (agree_iv_of_munch _ m m1 _ _ MU1); [lia| lia| cbn [disjoint_from]; lia].
  -
    pose proof (rb_w1m L X inp nout lo sp_ gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m G_LO G_LOS G_SPH LAY BEL IO RAI RNI ltac:(unfold zlength; lia)
                  ra t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc zp1 zp2 zp3 zresv (dl_Aw L + off) more n
                  ST0 MI0 (af_client_consts RT AF Σ m ART0) ZS ZSH ltac:(lia) ltac:(lia) En NP) as W.
    rewrite <- ESP in W.
    walk_cps W c Hc Σ MST. intros c1 Hc1. clear Hc.
    destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & j0 & x14 & -> & MU1 & WM1 & MI1 & STK1 & FR1 & ZS1 & ZSH1) & Hc1'). clear Hc1.
    assert (MU1' : munch (rbw_W L lo sp_) m m1) by (intros a Ho; clear - MU1 Ho; apply MU1; unfold rbw_W in Ho; unfold rbB_W1; cbn [outside] in Ho |- *; lia).
    pose proof (AM m1 MU1' WM1) as ART1.
    assert (EU80 : bv_unsigned (wz (sp_ + -80)) = sp_ + -80) by (apply unsigned_lit; lia).

    set (l := rb_bytes X n).
    assert (Ll : length l = Z.to_nat n) by (subst l; apply P.Z_dkit.arr_slice_length').
    assert (LBZ : Z.of_nat (length (zb8 l)) = n) by (rewrite zb8_length, Ll; lia).
    assert (Bl : Forall (fun b => 0 <= b < 256) l) by (subst l; unfold rb_bytes; rewrite TIE1; apply Forall_slice_list; [exact TIE2| lia| lia| unfold zlength; lia]).
    assert (DIN1 : din bsegs m1 L inp).
    { clear - DIN MU1 IOi SEPiS G_LO G_SPH. unfold apart in SEPiS.
      apply (din_agree bsegs m m1 L inp DIN). apply (agree_iv_of_munch _ m m1 _ _ MU1); [lia| lia| unfold rbB_W1; cbn [disjoint_from]; lia]. }
    pose proof (din_bytesB m1 L inp (cs_next_in (ds_strm X)) n DIN1 ltac:(lia) ltac:(lia) ltac:(unfold zlength; lia)) as SRC.
    rewrite <- TIE1 in SRC. fold (rb_bytes X n) l in SRC.
    assert (NE : inp <> []) by (intros E; rewrite E in INL; cbn in INL; lia).
    destruct INC as [E|(p & pk & INp & P1 & P2)]; [exact (False_ind _ (NE E))|].
    assert (DST1 : DST haI bsegs m1 L X).
    { clear - ST LAY MU1 Bs Bw Bp Bh Bb SEPSs SEPSw SEPSp SEPSh SEPSb. unfold apart in SEPSs, SEPSw, SEPSp, SEPSh, SEPSb.
      apply (DST_agree haI bsegs m m1 L X ST). eapply (ag_blocks_munch haI); [exact LAY| exact MU1| ..]; unfold rbB_W1; cbn [disjoint_from]; lia. }
    pose proof (st_win _ _ _ _ _ _ DST1) as Gwin. unfold dwin in Gwin. pose proof (ln_win _ (st_lens _ _ _ _ _ _ ST)) as LW.
    set (dst := dl_Aw L + off) in *.
    apply (MCPY Σ PMc (wz ZB_RB_MCPY_RA) (wz (sp_ + -80)) gp (wz TP_A) t0 t1 t2 (wz (dl_S L)) (wz n)
             (wz dst) (wz (dl_NI L + cs_next_in (ds_strm X))) (wz n) (wz (cs_avail_in (ds_strm X) - n)) x14 a5 a6 a7
             (wz dst) (wz n) s4 (wz SHB) (wz (Z.shiftr (dl_S L) 3 + SHB)) s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1
             dst (dl_NI L + cs_next_in (ds_strm X)) (zb8 l) lo FDO MST).
    + reflexivity.
    + reflexivity.
    + rewrite LBZ. reflexivity.
    + subst dst. lia.
    + lia.
    + rewrite LBZ. lia.
    + exact SRC.
    + rewrite LBZ. exact (checked_src_live RT AF Σ m1 (wz (sp_ + -80)) lo p pk (dl_NI L + cs_next_in (ds_strm X)) n ART1 INp ltac:(lia) ltac:(lia) LOW).
    + rewrite LBZ. exact (checked_dst_live RT AF Σ m1 (wz (sp_ + -80)) (dl_Aw L) 65536 dst n ART1 INw ltac:(lia) ltac:(lia) ltac:(lia)).
    + rewrite LBZ. subst dst. clear - SEPiw ROFF ROM RN1 RN2 RNI INL IOi. unfold apart in SEPiw. unfold zlength in *. lia.
    + exact ART1.
    + exact MI1.
    + unfold call_ok. rewrite EU80. split; [exact STK1|]. split; [exact LOW|]. clear - DEPTH TOP ALq G_LO. unfold RT_STACK, USTACK_TOP in *.
      destruct ALq as [q Hq]. split; [lia|]. split; [lia|]. rewrite Hq. replace (16 * q + -80) with ((q + - 5) * 16) by lia. apply Z_mod_mult.
    + exact Hc1'.
    + intros c2 Hc2. clear Hc1'.
      destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & STK2) & PRES2 & BS2) & Hc2'). clear Hc2.
      destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & ->).
      rewrite EU80 in STK2, PRES2. rewrite LBZ in PRES2. unfold ZB_RB_MCPY_RA in Hc2'. rewrite (ret_pc_even 0x8e53c) in Hc2' by lia.

      assert (PW : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -80) x /\ ~ (dst <= x < dst + n)) (bv_unsigned a) -> m2 a = m1 a)
        by (intros a [H1 H2]; exact (PRES2 a H1 H2)).
      pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
      pose proof (la_zw _ _ LAY) as SEPzw. pose proof (la_sw _ _ LAY) as SEPsw.
      assert (FR2 : rw_cells bsegs m2 (sp_ + -80) (CB 8 j0 :: rbB_saved s7 s6 s5 s4 s3 s2 s1 s0 ra)).
      { clear - FR1 PW TOP Bw G_LO G_LOS ROFF ROM RN1. apply (rw_cells_agree bsegs m1 m2 _ _ FR1). apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| |].
        - unfold rbB_saved. cbn [cells_size csize Nat.add]. unfold USTACK_TOP in TOP. lia.
        - intros x Hx. unfold rbB_saved in Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; unfold USTACK_TOP in *; lia| subst dst; lia]. }
      assert (ZS2 : rw_cells bsegs m2 (dl_S L) (zs_call_cells haI L (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - n)) zp1 zp2 zp3 zresv)).
      { clear - ZS1 PW INf Ff1 Ff2 SEPSw ROFF ROM RN1 RS0 RS1. unfold apart in SEPSw. apply (rw_cells_agree bsegs m1 m2 _ _ ZS1). apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| |].
        - unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app]. lia.
        - intros x Hx. unfold zs_call_cells, zs_priv_cells in Hx. cbn [cells_size csize Nat.add app] in Hx.
          split; [right; right; right; left; exists f, k; split; [exact INf| lia]| subst dst; lia]. }
      assert (ZSH2 : zsh bsegs m2 (dl_S L) 14).
      { clear - ZSH1 PRES2 INf Ff1 Ff2 FSZ FR0 SR SEPzw ROFF ROM RN1 RS0 RS8 RS1. unfold sh_apart in SEPzw.
        apply (zsh_agree bsegs m1 m2 (dl_S L) 14 ZSH1). intros a Ha. change (Z.of_nat 14) with 14 in Ha.
        apply PRES2; unfold wa; rewrite unsigned_lit by lia.
        - right; right; right; right. exists f, k. split; [exact INf|].
          pose proof (shad_mono f (dl_S L) Ff1). pose proof (shad_mono (dl_S L + 8 * 14) (f + fs_size k) ltac:(lia)) as M2.
          rewrite (shad_add8 (dl_S L) 14) in M2 by exact RS8. clear RS8. lia.
        - subst dst. lia. }
      assert (AGs : agree_iv (dl_As L) (dl_As L + 5968) m1 m2).
      { clear - PW INs SEPsw ROFF ROM RN1 Rs0 Rs1. unfold apart in SEPsw. apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| lia|]. intros x Hx.
        split; [right; right; left; exists (dl_As L), 5968; split; [exact INs| lia]| subst dst; lia]. }
      assert (AGp : agree_iv (dl_Ap L) (dl_Ap L + 65536) m1 m2).
      { pose proof (la_wp _ _ LAY) as S1. unfold apart in S1. clear - PW LV S1 ROFF ROM RN1 Rp0 Rp1.
        apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| lia|]. intros x Hx.
        split; [right; right; left; exists (dl_Ap L), 65536; split; [apply LV; do 2 right; left; reflexivity| lia]| subst dst; lia]. }
      assert (AGh : agree_iv (dl_Ah L) (dl_Ah L + 65536) m1 m2).
      { pose proof (la_wh _ _ LAY) as S1. unfold apart in S1. clear - PW LV S1 ROFF ROM RN1 Rh0 Rh1.
        apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| lia|]. intros x Hx.
        split; [right; right; left; exists (dl_Ah L), 65536; split; [apply LV; right; left; reflexivity| lia]| subst dst; lia]. }
      assert (AGb : agree_iv (dl_Ab L) (dl_Ab L + 65536) m1 m2).
      { pose proof (la_wb _ _ LAY) as S1. unfold apart in S1. clear - PW LV S1 ROFF ROM RN1 Rb0 Rb1.
        apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| lia|]. intros x Hx.
        split; [right; right; left; exists (dl_Ab L), 65536; split; [apply LV; left; reflexivity| lia]| subst dst; lia]. }
      pose proof BS2 as BY.
      subst dst.
      pose proof (Z_fwA.win_splice RT Σ m1 m2 L (av8 (ds_window X) 65536) (sp_ + -80) off n (zb8 l) Gwin (av8_zlength (ds_window X) 65536 ltac:(lia))
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PRES2 INw BS2 LBZ WM2) as WIN2.
      unfold zb8 in WIN2. unfold l, rb_bytes in WIN2.
      rewrite (P.Z_tr_kit.av8_blit' (ds_window X) (cs_input (ds_strm X)) 65536 off (cs_next_in (ds_strm X)) n) in WIN2 by lia.
      rewrite RefDeflStored1.arr_blit_upd in WIN2. fold (rb_bytes X n) l in WIN2.
      pose proof (Z_fwA.DST_rewindow m1 m2 L X _ DST1 AGs AGp AGh AGb WIN2 ltac:(rewrite arr_len_upd; reflexivity)) as DST2.
      set (w' := arr_upd (ds_window X) off l) in *.
      assert (ACC2 : acc bsegs m2 (dl_Aw L + off) n).
      { destruct (af_acc_live RT AF Σ m2 (dl_Aw L) 65536 ART2 INw) as [_ AC]. apply (acc_sub bsegs m2 (dl_Aw L) 65536 _ n AC); lia. }

      assert (WC2 : wclient (rbB_W2 L lo sp_) (rt_live RT Σ) (rt_frames RT Σ) lo).
      { unfold rbB_W2. apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
        apply wclient_cons; [| apply wclient_nil]. intros x Hx; right; right; right; left; exists f, k; split; [exact INf| lia]. }
      assert (AM2 : forall m', munch (rbB_W2 L lo sp_) m2 m' -> wmono bsegs m2 m' -> ART RT Σ m')
        by (intros m' MU WM; exact (ART_of_munch RT AF Σ m2 m' _ lo ART2 LOW MU WM WC2)).
      pose proof (rb_w2 Σ L X inp nout lo sp_ gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO G_LOS G_SPH LAY BEL IO LOW LV RAI RNI RTI ltac:(unfold zlength; lia)
                    ra (wz ZB_RB_MCPY_RA) u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F2 fc2 m2 j0 zp1 zp2 zp3 zresv (set_window X w') l (dl_Aw L + off) n
                    AM2 MI2 STK2 DST2 eq_refl FR2 ZS2 ZSH2 ltac:(lia) ltac:(lia) RWR W2 RAD ltac:(lia) ltac:(lia) Ll Bl BY ACC2) as W.
      walk_cps W c2 Hc2' Σ MST. intros c3 Hc3. clear Hc2'.
      apply Hk. exists Σ. split; [| split; [reflexivity| split; [reflexivity| split; [reflexivity| lia]]]].
      eapply ASTA_conseq; [exact Hc3|].
      intros ms (m3 & v0 & v1 & v2 & w0 & w1 & w2 & w3 & w4 & w5 & w6 & v3 & v4 & v5 & v6 & F3 & fc3 & -> & MU3 & WM3 & MI3 & STK3 & ZS3 & ZSH3 & DST3).
      exists (wz n), m3. split; [rewrite ESP; unfold ret_st; do 16 eexists; reflexivity|].
      split; [split; [exact (AM2 m3 MU3 WM3)| split; [exact MI3| split; [exact (wmono_trans _ _ _ _ WM1 (wmono_trans _ _ _ _ WM2 WM3))| exact STK3]]]|].
      split.
      { intros a Ha Ho. clear - Ha Ho MU3 PRES2 MU1 ROFF ROM RN1. pose proof Ho as Ho'. unfold rbw_W in Ho'. cbn [outside] in Ho'. destruct Ho' as (Ho1 & Ho2 & Ho3 & _).
        rewrite (MU3 a) by (unfold rbB_W2; cbn [outside]; split; [lia| split; [exact Ho2| exact I]]).
        rewrite (PRES2 a); [apply MU1; unfold rbB_W1; cbn [outside]; split; [exact Ho1| split; [exact Ho2| exact I]]| | clear - Ho3 ROFF ROM RN1; lia].
        apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| auto| auto| lia]. }
      rewrite (P.Zg_fw_model.read_buf_eqn X off more n En NP W2). cbn [fst snd]. fold (rb_bytes X n). fold l. fold w'.
      split; [reflexivity|]. split.
      { split; [exists zp1, zp2, zp3, zresv; dsred; rewrite rbn_cellsB; exact ZS3| apply Z_fwA.DST_set_strmA; exact DST3]. }
      { clear - DIN1 PW MU3 INp P1 P2 IOi SEPiS SEPiw ROFF ROM RN1 G_LO G_SPH. unfold apart in SEPiS, SEPiw. apply (din_agree bsegs m2 m3 L inp).
        - apply (din_agree bsegs m1 m2 L inp DIN1).
          apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| lia|]. intros x Hx. split; [right; right; left; exists p, pk; split; [exact INp| lia]| lia].
        - apply (agree_iv_of_munch _ m2 m3 _ _ MU3); [lia| lia| unfold rbB_W2; cbn [disjoint_from]; lia]. }
Qed.

Theorem read_buf_out_proofB : read_buf_out_cpsB RT.
Proof.
  unfold read_buf_out_cpsB.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L X inp rest0 lo more.
  intros FDO MST -> -> -> -> [ZS ST] DIN TIE OUT ENV DEPTH BEL IO INC OUC ROOM RM RWR W2 RAD RNI RAI INL RTI. intros T c Hc Hk.
  pose proof (denvA_geom RT AF Σ m L _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  destruct ENV as [ART0 MI0 ST0 LOW TOP AL SP0 LV (f & k & INf & Ff1 & Ff2) ZSH FRM LIBm].
  unfold ZB_RB_STACK, RT_STACK in DEPTH.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (st_lay _ _ _ _ _ _ ST) as LAY.
  pose proof (dlayA_ranges haI L LAY) as ((Rs0 & _ & Rs1) & (Rw0 & _ & Rw1) & (Rp0 & _ & Rp1) & (Rh0 & _ & Rh1) & (Rb0 & _ & Rb1) & (RS0 & RS8 & RS1 & RSt)). cbn [di_top haI] in RSt.
  assert (ALq : exists q, sp_ = 16 * q) by (exists (sp_ / 16); clear - AL; subst sp_; Z.div_mod_to_equations; lia). clear AL.
  pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'. unfold zlength in *.
  pose proof (la_Sb _ _ LAY) as SEPSb. pose proof (la_Sp _ _ LAY) as SEPSp. pose proof (la_Sh _ _ LAY) as SEPSh. pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_Sw _ _ LAY) as SEPSw.
  pose proof (io_iS _ _ _ _ _ IO) as SEPiS. pose proof (io_iw _ _ _ _ _ IO) as SEPiw. pose proof (io_is _ _ _ _ _ IO) as SEPis. pose proof (io_io _ _ _ _ _ IO) as SEPio.
  pose proof (io_oS _ _ _ _ _ IO) as SEPoS. pose proof (io_os _ _ _ _ _ IO) as SEPos. pose proof (io_ow _ _ _ _ _ IO) as SEPow. pose proof (io_op _ _ _ _ _ IO) as SEPop.
  pose proof (io_oh _ _ _ _ _ IO) as SEPoh. pose proof (io_ob _ _ _ _ _ IO) as SEPob.

  assert (G_LO : lo + 256 <= sp_) by (clear - DEPTH; lia).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_frames_range RT AF Σ m f k ART0 INf) as (FR0 & FRr1 & _). pose proof (fs_size_nonneg k) as FSZ.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  set (kk := length (cs_out_rev (ds_strm X))) in *.
  assert (OL0 : (kk <= length rest0)%nat) by lia.
  pose proof (outv_length rest0 (ds_strm X) OL0) as OL.

  assert (WC : wclient (rbo_W L rest0 lo sp_) (rt_live RT Σ) (rt_frames RT Σ) lo).
  { clear - TOP INf Ff1 Ff2 OUC. unfold rbo_W. apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
    apply wclient_cons; [intros x Hx; right; right; right; left; exists f, k; split; [exact INf| lia]|].
    apply wclient_cons; [| apply wclient_nil].
    intros x Hx. destruct OUC as [E|(p' & kk' & INp' & Q1 & Q2)]; [rewrite E in Hx; cbn in Hx; lia|].
    right; right; left. exists p', kk'. split; [exact INp'| lia]. }
  assert (AM : forall m', munch (rbo_W L rest0 lo sp_) m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU WM; exact (ART_of_munch RT AF Σ m m' _ lo ART0 LOW MU WM WC)).
  destruct ZS as (zp1 & zp2 & zp3 & zresv & ZS).
  destruct TIE as [TIE1 TIE2].
  pose proof (bv_unsigned_in_range 64 ra) as RRA. unfold bv_modulus in RRA. cbn in RRA.
  remember (P.Z_fw_model.rb_len X more) as n eqn:En.
  pose proof (P.Zg_fw_model.rb_len_range X more ltac:(lia) ltac:(lia)) as RN. rewrite <- En in RN. destruct RN as (RN1 & RN2 & RN3).
  destruct (Z.eq_dec n 0) as [N0|N0]; [clear RN3| assert (NP : 0 < n) by (clear - N0 RN1; lia); clear RN3].
  -
    pose proof (rb_w1z L X lo sp_ gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m G_LO G_LOS G_SPH LAY BEL RAI
                  ra t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc zp1 zp2 zp3 zresv (dl_NO L + Z.of_nat kk) more
                  ST0 MI0 (af_client_consts RT AF Σ m ART0) ZS ZSH ltac:(lia) ltac:(lia) ltac:(rewrite <- En; exact N0) ltac:(lia)) as W.
    rewrite <- ESP in W.
    walk_cps W c Hc Σ MST. intros c1 Hc1. clear Hc.
    apply Hk. exists Σ. split; [| split; [reflexivity| split; [reflexivity| split; [reflexivity| lia]]]].
    eapply ASTA_conseq; [exact Hc1|].
    intros ms (m1 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & -> & MU1 & WM1 & MI1 & STK1).
    exists (wz 0), m1. split; [rewrite ESP; unfold ret_st; do 16 eexists; reflexivity|].
    assert (MU1' : munch (rbo_W L rest0 lo sp_) m m1) by (intros a Ho; clear - MU1 Ho; apply MU1; unfold rbo_W in Ho; cbn [outside] in Ho |- *; lia).
    split; [split; [exact (AM m1 MU1' WM1)| split; [exact MI1| split; [exact WM1| exact STK1]]]|].
    split; [intros a Ha Ho; apply MU1'; exact Ho|].
    cbv zeta. rewrite N0. cbn [Z.eqb].
    split; [reflexivity|]. split; [| split; [| split]].
    + exists zp1, zp2, zp3, zresv. clear - ZS MU1 BS RS0 RS1. apply (rw_cells_agree bsegs m m1 _ _ ZS).
      unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app]. apply (agree_iv_of_munch _ m m1 _ _ MU1); [lia| lia| cbn [disjoint_from]; lia].
    + clear - ST LAY MU1 Bs Bw Bp Bh Bb. apply (DST_agree haI bsegs m m1 L X ST). eapply (ag_blocks_munch haI); [exact LAY| exact MU1| ..]; cbn [disjoint_from]; lia.
    + clear - DIN MU1 IOi G_LO G_SPH. apply (din_agree bsegs m m1 L inp DIN). apply (agree_iv_of_munch _ m m1 _ _ MU1); [lia| lia| cbn [disjoint_from]; lia].
    + clear - OUT OL0 MU1 IOo G_LO G_SPH. apply (dout_agree bsegs m m1 L rest0 _ OUT OL0). apply (agree_iv_of_munch _ m m1 _ _ MU1); [lia| lia| cbn [disjoint_from]; lia].
  -
    pose proof (rb_w1m L X inp (Z.of_nat (length rest0)) lo sp_ gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m G_LO G_LOS G_SPH LAY BEL IO RAI RNI ltac:(unfold zlength; lia)
                  ra t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc zp1 zp2 zp3 zresv (dl_NO L + Z.of_nat kk) more n
                  ST0 MI0 (af_client_consts RT AF Σ m ART0) ZS ZSH ltac:(lia) ltac:(lia) En NP) as W.
    rewrite <- ESP in W.
    walk_cps W c Hc Σ MST. intros c1 Hc1. clear Hc.
    destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & j0 & x14 & -> & MU1 & WM1 & MI1 & STK1 & FR1 & ZS1 & ZSH1) & Hc1'). clear Hc1.
    assert (MU1' : munch (rbo_W L rest0 lo sp_) m m1) by (intros a Ho; clear - MU1 Ho; apply MU1; unfold rbo_W in Ho; unfold rbB_W1; cbn [outside] in Ho |- *; lia).
    pose proof (AM m1 MU1' WM1) as ART1.
    assert (EU80 : bv_unsigned (wz (sp_ + -80)) = sp_ + -80) by (apply unsigned_lit; lia).

    set (l := rb_bytes X n).
    assert (Ll : length l = Z.to_nat n) by (subst l; apply P.Z_dkit.arr_slice_length').
    assert (LBZ : Z.of_nat (length (zb8 l)) = n) by (rewrite zb8_length, Ll; lia).
    assert (Bl : Forall (fun b => 0 <= b < 256) l) by (subst l; unfold rb_bytes; rewrite TIE1; apply Forall_slice_list; [exact TIE2| lia| lia| unfold zlength; lia]).
    assert (DIN1 : din bsegs m1 L inp).
    { clear - DIN MU1 IOi SEPiS G_LO G_SPH. unfold apart in SEPiS.
      apply (din_agree bsegs m m1 L inp DIN). apply (agree_iv_of_munch _ m m1 _ _ MU1); [lia| lia| unfold rbB_W1; cbn [disjoint_from]; lia]. }
    pose proof (din_bytesB m1 L inp (cs_next_in (ds_strm X)) n DIN1 ltac:(lia) ltac:(lia) ltac:(unfold zlength; lia)) as SRC.
    rewrite <- TIE1 in SRC. fold (rb_bytes X n) l in SRC.
    assert (NE : inp <> []) by (intros E; rewrite E in INL; cbn in INL; lia).
    destruct INC as [E|(p & pk & INp & P1 & P2)]; [exact (False_ind _ (NE E))|].
    assert (NEo : rest0 <> []) by (intros E; rewrite E in ROOM; cbn in ROOM; lia).
    destruct OUC as [E|(p' & pk' & INp' & Q1 & Q2)]; [exact (False_ind _ (NEo E))|].
    assert (DST1 : DST haI bsegs m1 L X).
    { clear - ST LAY MU1 Bs Bw Bp Bh Bb SEPSs SEPSw SEPSp SEPSh SEPSb. unfold apart in SEPSs, SEPSw, SEPSp, SEPSh, SEPSb.
      apply (DST_agree haI bsegs m m1 L X ST). eapply (ag_blocks_munch haI); [exact LAY| exact MU1| ..]; unfold rbB_W1; cbn [disjoint_from]; lia. }
    assert (OUT1 : dout bsegs m1 L rest0 (ds_strm X)).
    { clear - OUT OL0 MU1 IOo SEPoS G_LO G_SPH. unfold apart in SEPoS.
      apply (dout_agree bsegs m m1 L rest0 _ OUT OL0). apply (agree_iv_of_munch _ m m1 _ _ MU1); [lia| lia| unfold rbB_W1; cbn [disjoint_from]; lia]. }
    unfold dout in OUT1.
    assert (KL : (kk + Z.to_nat n <= length rest0)%nat) by lia.
    destruct (u8arr_split3 bsegs m1 (dl_NO L) _ kk (Z.to_nat n) OUT1 ltac:(rewrite OL; exact KL)) as (O1 & _ & O3).
    pose proof (proj2 OUT1) as WR1. rewrite OL in WR1.
    set (dst := dl_NO L + Z.of_nat kk) in *.
    apply (MCPY Σ PMc (wz ZB_RB_MCPY_RA) (wz (sp_ + -80)) gp (wz TP_A) t0 t1 t2 (wz (dl_S L)) (wz n)
             (wz dst) (wz (dl_NI L + cs_next_in (ds_strm X))) (wz n) (wz (cs_avail_in (ds_strm X) - n)) x14 a5 a6 a7
             (wz dst) (wz n) s4 (wz SHB) (wz (Z.shiftr (dl_S L) 3 + SHB)) s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1
             dst (dl_NI L + cs_next_in (ds_strm X)) (zb8 l) lo FDO MST).
    + reflexivity.
    + reflexivity.
    + rewrite LBZ. reflexivity.
    + subst dst. lia.
    + lia.
    + rewrite LBZ. lia.
    + exact SRC.
    + rewrite LBZ. exact (checked_src_live RT AF Σ m1 (wz (sp_ + -80)) lo p pk (dl_NI L + cs_next_in (ds_strm X)) n ART1 INp ltac:(lia) ltac:(lia) LOW).
    + rewrite LBZ. exact (checked_dst_live RT AF Σ m1 (wz (sp_ + -80)) p' pk' dst n ART1 INp' ltac:(lia) ltac:(lia) ltac:(lia)).
    + rewrite LBZ. subst dst. clear - SEPio KL OL RN1 RN2 RNI INL IOi IOo. unfold apart in SEPio. unfold zlength in *. lia.
    + exact ART1.
    + exact MI1.
    + unfold call_ok. rewrite EU80. split; [exact STK1|]. split; [exact LOW|]. clear - DEPTH TOP ALq G_LO. unfold RT_STACK, USTACK_TOP in *.
      destruct ALq as [q Hq]. split; [lia|]. split; [lia|]. rewrite Hq. replace (16 * q + -80) with ((q + - 5) * 16) by lia. apply Z_mod_mult.
    + exact Hc1'.
    + intros c2 Hc2. clear Hc1'.
      destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & STK2) & PRES2 & BS2) & Hc2'). clear Hc2.
      destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & ->).
      rewrite EU80 in STK2, PRES2. rewrite LBZ in PRES2. unfold ZB_RB_MCPY_RA in Hc2'. rewrite (ret_pc_even 0x8e53c) in Hc2' by lia.

      assert (PW : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -80) x /\ ~ (dst <= x < dst + n)) (bv_unsigned a) -> m2 a = m1 a)
        by (intros a [H1 H2]; exact (PRES2 a H1 H2)).
      pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
      pose proof (io_zo _ _ _ _ _ IO) as SEPzo.
      assert (FR2 : rw_cells bsegs m2 (sp_ + -80) (CB 8 j0 :: rbB_saved s7 s6 s5 s4 s3 s2 s1 s0 ra)).
      { clear - FR1 PW TOP IOo G_LO G_LOS KL OL RN1. apply (rw_cells_agree bsegs m1 m2 _ _ FR1). apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| |].
        - unfold rbB_saved. cbn [cells_size csize Nat.add]. unfold USTACK_TOP in TOP. lia.
        - intros x Hx. unfold rbB_saved in Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; unfold USTACK_TOP in *; lia| subst dst; lia]. }
      assert (ZS2 : rw_cells bsegs m2 (dl_S L) (zs_call_cells haI L (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - n)) zp1 zp2 zp3 zresv)).
      { clear - ZS1 PW INf Ff1 Ff2 SEPoS KL OL RN1 RS0 RS1. unfold apart in SEPoS. apply (rw_cells_agree bsegs m1 m2 _ _ ZS1). apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| |].
        - unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app]. lia.
        - intros x Hx. unfold zs_call_cells, zs_priv_cells in Hx. cbn [cells_size csize Nat.add app] in Hx.
          split; [right; right; right; left; exists f, k; split; [exact INf| lia]| subst dst; lia]. }
      assert (ZSH2 : zsh bsegs m2 (dl_S L) 14).
      { clear - ZSH1 PRES2 INf Ff1 Ff2 FSZ FR0 SR SEPzo KL OL RN1 RS0 RS8 RS1. unfold sh_apart in SEPzo.
        apply (zsh_agree bsegs m1 m2 (dl_S L) 14 ZSH1). intros a Ha. change (Z.of_nat 14) with 14 in Ha.
        apply PRES2; unfold wa; rewrite unsigned_lit by lia.
        - right; right; right; right. exists f, k. split; [exact INf|].
          pose proof (shad_mono f (dl_S L) Ff1). pose proof (shad_mono (dl_S L + 8 * 14) (f + fs_size k) ltac:(lia)) as M2.
          rewrite (shad_add8 (dl_S L) 14) in M2 by exact RS8. clear RS8. lia.
        - subst dst. lia. }
      assert (DST2 : DST haI bsegs m2 L X).
      { clear - DST1 LAY PW LV SEPos SEPow SEPop SEPoh SEPob KL OL RN1. apply (DST_agree haI bsegs m1 m2 L X DST1). apply (ag_blocks_of_pw haI _ m1 m2 L LAY PW).
        intros x Hx. destruct (in_dchunks L x Hx) as (q & qn & INq & Rq). split.
        - right; right; left. exists q, qn. split; [apply LV; exact INq| exact Rq].
        - clear - Hx SEPos SEPow SEPop SEPoh SEPob KL OL RN1. unfold apart in *. unfold in_dblocks in Hx. subst dst. lia. }
      assert (O1' : u8arr bsegs m2 (dl_NO L) (firstn kk (outv rest0 (ds_strm X)))).
      { clear - O1 PW INp' Q1 Q2 KL OL RN1 IOo G_LO G_SPH. apply (u8arr_agree bsegs m1 m2 _ _ O1). rewrite length_firstn, OL, Nat.min_l by lia.
        apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| lia|]. intros x Hx. split; [right; right; left; exists p', pk'; split; [exact INp'| lia]| subst dst; lia]. }
      assert (O3' : u8arr bsegs m2 (dst + n) (skipn (kk + Z.to_nat n) (outv rest0 (ds_strm X)))).
      { clear - O3 PW INp' Q1 Q2 KL OL RN1 IOo G_LO G_SPH. replace (dst + n) with (dl_NO L + Z.of_nat kk + Z.of_nat (Z.to_nat n)) by lia.
        apply (u8arr_agree bsegs m1 m2 _ _ O3). rewrite length_skipn, OL.
        apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| lia|]. intros x Hx. split; [right; right; left; exists p', pk'; split; [exact INp'| lia]| subst dst; lia]. }
      assert (NEW : u8arr bsegs m2 dst (zb8 l)).
      { split; [exact BS2|]. rewrite LBZ. apply (wr_at_transport bsegs m1 m2); [| exact WM2].
        clear - WR1 KL OL RN1. apply (wr_at_sub m1 (dl_NO L) (Z.of_nat (length rest0))); [exact WR1| lia| lia| lia]. }
      assert (OUT2 : u8arr bsegs m2 (dl_NO L) (outv rest0 (cs_emit (ds_strm X) l))).
      { rewrite outv_emit by (fold kk; rewrite Ll; exact KL).
        apply u8arr_app. split; [exact O1'|]. rewrite length_firstn, OL, Nat.min_l by lia.
        apply u8arr_app. split; [exact NEW|]. rewrite LBZ. fold kk. rewrite Ll. exact O3'. }
      clear O1 O3 O1' O3' NEW WR1.
      pose proof BS2 as BY.
      assert (ACC2 : acc bsegs m2 dst n).
      { destruct (af_acc_live RT AF Σ m2 p' pk' ART2 INp') as [_ AC]. clear - AC Q1 Q2 KL OL RN1. apply (acc_sub bsegs m2 p' pk' _ n AC); lia. }

      assert (WC2 : wclient (rbB_W2 L lo sp_) (rt_live RT Σ) (rt_frames RT Σ) lo).
      { unfold rbB_W2. apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
        apply wclient_cons; [| apply wclient_nil]. intros x Hx; right; right; right; left; exists f, k; split; [exact INf| lia]. }
      assert (AM2 : forall m', munch (rbB_W2 L lo sp_) m2 m' -> wmono bsegs m2 m' -> ART RT Σ m')
        by (intros m' MU WM; exact (ART_of_munch RT AF Σ m2 m' _ lo ART2 LOW MU WM WC2)).
      pose proof (rb_w2 Σ L X inp (Z.of_nat (length rest0)) lo sp_ gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO G_LOS G_SPH LAY BEL IO LOW LV RAI RNI RTI ltac:(unfold zlength; lia)
                    ra (wz ZB_RB_MCPY_RA) u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F2 fc2 m2 j0 zp1 zp2 zp3 zresv X l dst n
                    AM2 MI2 STK2 DST2 eq_refl FR2 ZS2 ZSH2 ltac:(lia) ltac:(lia) RWR W2 RAD ltac:(lia) ltac:(lia) Ll Bl BY ACC2) as W.
      walk_cps W c2 Hc2' Σ MST. intros c3 Hc3. clear Hc2'.
      apply Hk. exists Σ. split; [| split; [reflexivity| split; [reflexivity| split; [reflexivity| lia]]]].
      eapply ASTA_conseq; [exact Hc3|].
      intros ms (m3 & v0 & v1 & v2 & w0 & w1 & w2 & w3 & w4 & w5 & w6 & v3 & v4 & v5 & v6 & F3 & fc3 & -> & MU3 & WM3 & MI3 & STK3 & ZS3 & ZSH3 & DST3).
      exists (wz n), m3. split; [rewrite ESP; unfold ret_st; do 16 eexists; reflexivity|].
      split; [split; [exact (AM2 m3 MU3 WM3)| split; [exact MI3| split; [exact (wmono_trans _ _ _ _ WM1 (wmono_trans _ _ _ _ WM2 WM3))| exact STK3]]]|].
      split.
      { intros a Ha Ho. clear - Ha Ho MU3 PRES2 MU1 KL OL RN1. pose proof Ho as Ho'. unfold rbo_W in Ho'. cbn [outside] in Ho'. destruct Ho' as (Ho1 & Ho2 & Ho3 & _).
        rewrite (MU3 a) by (unfold rbB_W2; cbn [outside]; split; [lia| split; [exact Ho2| exact I]]).
        rewrite (PRES2 a); [apply MU1; unfold rbB_W1; cbn [outside]; split; [exact Ho1| split; [exact Ho2| exact I]]| | clear - Ho3 KL OL RN1; subst dst; lia].
        apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| auto| auto| lia]. }
      cbv zeta. replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia). fold l.
      split; [reflexivity|]. split; [exists zp1, zp2, zp3, zresv; exact ZS3|]. split; [exact DST3|]. split.
      { clear - DIN1 PW MU3 INp P1 P2 IOi SEPiS SEPio KL OL RN1 G_LO G_SPH. unfold apart in SEPiS, SEPio. apply (din_agree bsegs m2 m3 L inp).
        - apply (din_agree bsegs m1 m2 L inp DIN1).
          apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| lia|]. intros x Hx. split; [right; right; left; exists p, pk; split; [exact INp| lia]| subst dst; lia].
        - apply (agree_iv_of_munch _ m2 m3 _ _ MU3); [lia| lia| unfold rbB_W2; cbn [disjoint_from]; lia]. }
      { clear - OUT2 MU3 KL OL Ll IOo SEPoS G_LO G_SPH. unfold apart in SEPoS.
        unfold dout. apply (u8arr_agree bsegs m2 m3 _ _ OUT2). rewrite outv_length by (rewrite P.Z_dkit.cs_emit_out_len; fold kk; rewrite Ll; exact KL).
        apply (agree_iv_of_munch _ m2 m3 _ _ MU3); [lia| lia| unfold rbB_W2; cbn [disjoint_from]; lia]. }
Qed.

End RB.

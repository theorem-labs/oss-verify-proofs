(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/FillWinModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 265 of its 301 lines of code are new or changed and 411 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Z_defl_iface Z_fw_model Z_fw_read Z_adler32 Z_dkit Zg_fw_model Zg_sto_model Zg_sto_rdo.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface ZChecksum DeflateState DeflateLz FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_defl_iface Z_adler32 Z_fwA_defs Z_fwA_w0 Z_fwA_read Zg_adler32_ifaceA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzCrcA Require CrcA_kit CrcA_wrap.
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
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(* many range side goals, among them those of the 32-bit sign and zero extensions, hold without the
   disjunctive separation facts of the blocks *)
Local Ltac lia_nd := (repeat match goal with H : _ \/ _ |- _ => clear H end); lia.
(* a separation goal between two blocks of the layout needs at most the separation facts that name those blocks *)
Local Ltac lia_rel :=
  (repeat match goal with
   | L0 : dlay, H : _ \/ _ |- ?G =>
       match type of H with
       | context [?f L0] => lazymatch G with context [f L0] => fail | _ => clear H end
       end
   end); lia.
Local Ltac lia_sep := first [ lia_rel | sf_unhide; lia_rel ].
(* during the walk the block-separation facts are kept wrapped (set aside, not removed), so the range side goals
   of the loads and stores do not case-split on them; a separation goal unwraps them *)
Local Ltac sep_hide1 H := lazymatch type of H with sf_hide _ => idtac | ?T => change T with (sf_hide T) in H end.
Local Ltac sp_lin :=
  lazymatch goal with
  | |- context [Z.shiftl _ _] => fail
  | |- context [bv_swrap _ _] => fail
  | _ => idtac
  end.
Local Ltac flia ::= first [ assumption | sp_lin; first [ lia_nd | lia | slim; lia ] ].
Local Ltac zt_ins Wq A sT k kfail ::=
  lazymatch goal with
  | I : zins Wq A sT |- _ => k I
  | _ : znot (zins Wq A sT) |- _ => kfail
  | _ => let I := fresh "zhI" in
         tryif assert (I : zins Wq A sT) by (unfold zins; first [ cbn [inside]; simpl_sizes; slia | lia | simpl_sizes; slia ])
         then (zh_settle I; k I)
         else (let N := fresh "zhN" in assert (N : znot (zins Wq A sT)) by exact I; zh_settle N; kfail)
  end.
Local Ltac zs ::= zstep; try (fix_litstore; mem_after_store_opt); rewrite ?sx32_wz, ?zx32_wz, ?bv_swrap32_id by first [ lia_nd | lia ].
Local Ltac tslia ::= first [ exact I | lia_sep | split; [ lia_sep | exact I ] ].
Local Ltac cell_eq ::=
  first [ reflexivity
        | f_equal; lia_rel
        | apply Z_to_bv_eqm; rewrite ?wrap64_mod, ?wrap32_mod, ?Z.mod_mod by lia_rel; first [ reflexivity | Z.div_mod_to_equations; lia_rel ]
        | apply le4_wz_mod; rewrite ?Z_to_bv_unsigned, ?wrap32_mod; unfold bv_wrap, bv_modulus; cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul];
          Z.div_mod_to_equations; lia_rel
        | apply le2_wz_mod; rewrite ?Z_to_bv_unsigned, ?wrap16_mod; unfold bv_wrap, bv_modulus; cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul];
          Z.div_mod_to_equations; lia_rel
        | f_equal; lia
        | apply Z_to_bv_eqm; rewrite ?wrap64_mod, ?wrap32_mod, ?Z.mod_mod by lia; first [ reflexivity | Z.div_mod_to_equations; lia ]
        | apply le4_wz_mod; rewrite ?Z_to_bv_unsigned, ?wrap32_mod; unfold bv_wrap, bv_modulus; cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul];
          Z.div_mod_to_equations; lia
        | apply le2_wz_mod; rewrite ?Z_to_bv_unsigned, ?wrap16_mod; unfold bv_wrap, bv_modulus; cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul];
          Z.div_mod_to_equations; lia ].
(* the callee's footprint lies inside the caller's: each range of the callee's footprint lies inside one range of the
   caller's, shown range by range; then the same transport as the library's *)
Local Ltac fp_one :=
  let R := fresh "R" in intro R;
  match goal with
  | A : ~ _ |- False => apply A; first [ clear - R; lia | (repeat match goal with H : ~ _ |- _ => clear H end); lia_nd ]
  end.
Local Ltac fp_sub :=
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx;
  repeat match type of Hx with _ /\ _ => let A := fresh "Ho" in destruct Hx as [A Hx] end;
  repeat split; first [ exact I | fp_one ].
Local Ltac transport_after_call_with segs m m' MU WM ::=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ zh_call1 bytes_at bytes_at_transport_s zh_szB segs W m m' MU WM H A2 bs2
            | apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ zh_call1 rw_cells rw_cells_transport_s zh_szC segs W m m' MU WM H A2 cs2
            | apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ zh_call1 ro_cells ro_cells_transport_s zh_szC segs W m m' MU WM H A2 cs2
            | apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ zh_call1 u8arr u8arr_transport_s zh_szB segs W m m' MU WM H A2 xs
            | apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ zh_call1 u32arr u32arr_transport_s zh_sz4 segs W m m' MU WM H A2 xs
            | apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ zh_call1 u64arr u64arr_transport_s zh_sz8 segs W m m' MU WM H A2 xs
            | apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ zh_call1 u8ro u8ro_transport_s zh_szB segs W m m' MU WM H A2 xs
            | apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | disjoint_goal ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H;
              [ | eapply (munch_weaken W Wq m m');
                [ unfold sub_fp; cbn [outside];
                  first [ fp_sub
                        | intros; lia_sep
                        | intros; Zify.zify; xlia zchecker
                        | sf_unhide; zify_prune_plain; intros; Zify.zify; xlia zchecker
                        | intros; tslia ]
                | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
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

Ltac join_x24 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode ?A None (TNode (TNode (TNode ?N16 ?x8 (TNode TEmpty (Some _) TEmpty)) ?x4 ?R12) ?x2 ?R6)) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut asegs (fun ms' => ms' = MS (TNode A None (TNode (TNode (TNode N16 x8 (TNode TEmpty (Some v) TEmpty)) x4 R12) x2 R6)) F (wz pcj) fc None m rom))
  end.
Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.

Section RD.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (X : deflate_state) (inp : list Z) (nout lo sp : Z).
Variables (gp tp : word).

Variables (j0 : list byte) (v8 v16 v24 : word) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 : word).
Let S := dl_S L.
Let FRM := (fwA_slots L v8 v16 v24) ++ fwA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0.
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) nout lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis FW : fw_wf 32768 32768 X.
Hypothesis AI31 : cs_avail_in (ds_strm X) < 2^31.

Lemma RG_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma RG_INw : In (dl_Aw L, 65536) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.

Lemma fwA_rzg : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 : word) F (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  ART RT Σ m -> DST haI asegs m L X -> rw_cells asegs m (sp + -320) FRM -> rw_cells asegs m S (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv) ->
  zsh asegs m S 14 -> cs_avail_in (ds_strm X) <> 0 ->
  evt asegs (fun ms => exists (y14 y15 : word),
      ms = MS (fwR L sp gp tp (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) x5 x6 x7 (wz 0) (wz (S + 8)) (wz (cs_avail_in (ds_strm X))) (wz (Z.shiftr (S + 8) 3 + SHB)) (wz (dl_Aw L)) y14 y15 x16 x17
                   (wz SHB) (wz 2) (wz S) (wz 0) x28 x29)
              F (wz FW_TAIL) fc None m (seg_rom asegs))
    (MS (fwR L sp gp tp (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) x5 x6 x7 (wz 0) x10 x11 x12 x13 x14 x15 x16 x17 (wz SHB) (wz 2) (wz 32768)
             (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) x28 x29)
        F (wz FW_READ) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV FW AI31.
  intros until zresv. intros HA ST FRL ZS ZSH A1. unfold FW_READ, FW_TAIL, fwR, fwA_slots, fwA_saved in *. cbn [app] in FRL |- *. subst S FRM.
  destruct FW as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti _ _ _ _ Wpb Whb _].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RG_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold zs_call_cells, zs_priv_cells in ZS |- *. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS |- *.
  open_DST ST. open_A GA.
  zstep. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep. if_false. zs. zstep. brF.
  zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. if_false. zstep. zs. zstep. if_false.
  zstep. zstep. brF. zstep. zstep. if_true.
  apply evt_done. do 2 eexists. reflexivity.
Qed.

Lemma fwA_rmg : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 : word) F (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (more n : Z),
  (forall m', munch (fw_W L lo sp) m m' -> wmono asegs m m' -> ART RT Σ m') ->
  DST haI asegs m L X -> rw_cells asegs m (sp + -320) FRM -> rw_cells asegs m S (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv) ->
  zsh asegs m S 14 -> mem_inv asegs m -> stk asegs m lo (sp + -320) ->
  cs_avail_in (ds_strm X) <> 0 -> 1 <= more -> more = ds_window_size X - ds_lookahead X - ds_strstart X -> n = P.Z_fw_model.rb_len X more ->
  evt asegs (fun ms => exists (m' : mem) (y13 y14 y15 : word),
      ms = MS (mkR (wz FW_READ_RA) (wz (sp + -320)) gp tp x5 x6 x7 (wz (dl_Aw L + ds_strstart X + ds_lookahead X)) (wz (dl_As L + 180))
                   (wz (dl_Aw L + ds_strstart X + ds_lookahead X)) (wz (dl_NI L + cs_next_in (ds_strm X))) (wz n) y13 y14 y15 x16 x17
                   (wz SHB) (wz n) (wz (dl_As L + 5932)) (wz 2) (wz S) (wz (dl_As L + 172)) (wz n) (wz (Z.shiftr S 3 + SHB))
                   (wz (dl_As L + 88)) (wz (dl_As L + 128)) x28 x29 (wz (dl_As L + 120)) (wz (dl_As L + 112)))
              F (wz e_asan_memcpy) fc None m' (seg_rom asegs)
      /\ munch (fw_W L lo sp) m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (sp + -320)
      /\ DST haI asegs m' L X /\ rw_cells asegs m' (sp + -320) FRM
      /\ rw_cells asegs m' S (zs_call_cells haI L (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - n)) zp1 zp2 zp3 zresv) /\ zsh asegs m' S 14)
    (MS (fwR L sp gp tp (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) x5 x6 x7 (wz more) x10 x11 x12 x13 x14 x15 x16 x17 (wz SHB) (wz 2) (wz 32768)
             (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) x28 x29)
        F (wz FW_READ) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LOW LV FW AI31.
  intros until n. intros AMb ST FRL ZS ZSH MI STK A1 M1 EM En. unfold FW_READ, FW_READ_RA, e_asan_memcpy, fwR, fwA_slots, fwA_saved in *. cbn [app] in FRL |- *. subst S FRM.
  pose proof FW as FW0. destruct FW as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti _ _ _ _ Wpb Whb _].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof (io_no _ _ _ _ _ _ IO) as NO0.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zs _ _ LAY) as SEP4. pose proof (la_Sw _ _ LAY) as SEP2. pose proof (la_zw _ _ LAY) as SEP5. pose proof (la_zS _ _ LAY) as SEP9.
  pose proof (io_is0 _ _ _ _ _ _ IO) as SEPis. pose proof (io_iw0 _ _ _ _ _ _ IO) as SEPiw. pose proof (io_iS0 _ _ _ _ _ _ IO) as SEPiS.
  unfold apart, sh_apart in SEP1, SEP4, SEP2, SEP5, SEP9, SEPis, SEPiw, SEPiS.
  sep_hide1 SEP1; sep_hide1 SEP4; sep_hide1 SEP2; sep_hide1 SEP5; sep_hide1 SEP9; sep_hide1 SEPis; sep_hide1 SEPiw; sep_hide1 SEPiS.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RG_INs as INs. pose proof RG_INw as INw.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; clear - LO LOS SPH; lia).
  pose proof (munch_refl (fw_W L lo sp) m) as MU. pose proof (wmono_refl asegs m) as WM. unfold fw_W in MU, AMb |- *.
  unfold zs_call_cells, zs_priv_cells in ZS |- *. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS |- *. dsred.
  pose proof ST as ST0. open_DST ST. open_A GA.
  pose proof (munch_refl [(dl_S L, dl_S L + 112)] m) as MUf.
  assert (Rm : 1 <= more <= 2 ^ 16) by (clear - M1 EM Wwsz Wlook Wins; lia).
  assert (Rn : 1 <= n <= more /\ n <= cs_avail_in (ds_strm X)) by (subst n; unfold P.Z_fw_model.rb_len; destruct (Z.ltb_spec more (cs_avail_in (ds_strm X))); lia).

  zstep. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep. if_false. zs. zstep. brF.

  zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. if_false. zstep. zs. zstep. if_false.

  assert (EN1 : cs_avail_in (ds_strm X) < more -> n = cs_avail_in (ds_strm X)) by (intros; subst n; unfold P.Z_fw_model.rb_len; destruct (Z.ltb_spec more (cs_avail_in (ds_strm X))); lia).
  assert (EN2 : more <= cs_avail_in (ds_strm X) -> n = more) by (intros; subst n; unfold P.Z_fw_model.rb_len; destruct (Z.ltb_spec more (cs_avail_in (ds_strm X))); lia).
  clear En.
  zstep. zstep. join_x24 (wz n) 0x8d280.
  { if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
    - apply evt_done. rewrite (EN1 ltac:(lia)). reflexivity.
    - zstep. apply evt_done. rewrite (EN2 ltac:(lia)). reflexivity. }
  clear EN1 EN2.
  intros ms' ->.
  zstep. brF.
  zstep. zs. zstep. if_false.

  zs. zstep. zs. zstep. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. rewrite ?Z.mod_small by lia_nd.
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (ST1 : DST haI asegs mm L X)
      by (apply (DST_agree haI asegs m mm L X ST0); eapply (ag_blocks_munch haI); [exact LAY| exact MUf| ..];
          pose proof (la_Sb _ _ LAY) as SEPb; pose proof (la_Sp _ _ LAY) as SEPp; pose proof (la_Sh _ _ LAY) as SEPh;
          unfold apart in SEPb, SEPp, SEPh; cbn [disjoint_from]; repeat split; first [ exact I | lia_sep ]) end.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [exact ST1|]. split; [exact FRL|]. split; [exact ZS| exact ZSH].
Qed.

Lemma rbn_cellsA : forall (l : list Z) (n : Z) p1 p2 p3 resv,
  zs_call_cells haI L (P.Zg_fw_model.rbn_strm X l n) p1 p2 p3 resv =
  [C8 (wz (dl_NI L + (cs_next_in (ds_strm X) + n))); C4 (wz (cs_avail_in (ds_strm X) - n)); CB 4 p1;
   C8 (wz (wrap64 (cs_total_in (ds_strm X) + n)));
   C8 (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X))))); C4 (wz (cs_avail_out (ds_strm X))); CB 4 p2;
   C8 (wz (cs_total_out (ds_strm X)));
   C8 (wz (msg_ptr haI (cs_msg (ds_strm X)))); C8 (wz (dl_As L)); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0);
   C4 (wz (cs_data_type (ds_strm X))); CB 4 p3; C8 (wz (P.Zg_fw_model.rbn_adler X l)); C8 resv].
Proof.
  intros. unfold zs_call_cells, zs_priv_cells, P.Zg_fw_model.rbn_strm, P.Zg_fw_model.rbn_adler.
  destruct (ds_wrap X =? 1); [|destruct (ds_wrap X =? 2)]; reflexivity.
Qed.

Definition r2postg (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) (w' : arr) (l : list Z) (n : Z) (zp1 zp2 zp3 : list byte) (zresv : word) : machine_state -> Prop :=
  fun ms => exists (m' : mem) (F' : bvmap 5 word) (fc' : fcsr0) (y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y28 y29 : word),
      ms = MS (fwR L sp gp tp (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 (wz SHB) y21 y22 (wz n) y28 y29)
              F' (wz FW_TAIL) fc' None m' (seg_rom asegs)
      /\ munch (fw_W L lo sp) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m' /\ stk asegs m' lo (sp + -320)
      /\ DST haI asegs m' L (set_window X w') /\ rw_cells asegs m' (sp + -320) FRM
      /\ rw_cells asegs m' S (zs_call_cells haI L (P.Zg_fw_model.rbn_strm X l n) zp1 zp2 zp3 zresv) /\ zsh asegs m' S 14.

Lemma fwA_rcntg : forall (u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u21 u28 u29 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 mA : mem) (zp1 zp2 zp3 : list byte) (zresv : word)
    (w' : arr) (l : list Z) (n : Z),
  rw_cells asegs mA S
    [C8 (wz (dl_NI L + cs_next_in (ds_strm X))); C4 (wz (cs_avail_in (ds_strm X) - n)); CB 4 zp1; C8 (wz (cs_total_in (ds_strm X)));
     C8 (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X))))); C4 (wz (cs_avail_out (ds_strm X))); CB 4 zp2; C8 (wz (cs_total_out (ds_strm X)));
     C8 (wz (msg_ptr haI (cs_msg (ds_strm X)))); C8 (wz (dl_As L)); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0);
     C4 (wz (cs_data_type (ds_strm X))); CB 4 zp3; C8 (wz (P.Zg_fw_model.rbn_adler X l)); C8 zresv] ->
  rw_cells asegs mA (sp + -320) FRM -> zsh asegs mA S 14 -> DST haI asegs mA L (set_window X w') ->
  munch (fw_W L lo sp) m0 mA -> wmono asegs m0 mA -> mem_inv asegs mA -> stk asegs mA lo (sp + -320) -> 0 <= n < 2^32 ->
  evt asegs (r2postg F fc m0 w' l n zp1 zp2 zp3 zresv)
    (MS (mkR (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) (wz (sp + -320)) gp tp u5 u6 u7 (wz (dl_Aw L + ds_strstart X + ds_lookahead X)) (wz (dl_As L + 180))
             u10 u11 u12 u13 u14 u15 u16 u17 (wz SHB) (wz n) (wz (dl_As L + 5932)) u21 (wz S) (wz (dl_As L + 172)) (wz n) (wz (Z.shiftr S 3 + SHB))
             (wz (dl_As L + 88)) (wz (dl_As L + 128)) u28 u29 (wz (dl_As L + 120)) (wz (dl_As L + 112)))
        F (wz FW_RCNT) fc None mA (seg_rom asegs)).
Proof using LO LOS SPH LAY BEL IO FW.
  intros until n. intros ZS FRL ZSH ST MU WM MI STK Rn. unfold r2postg, FW_RCNT, FW_TAIL, fwR, fwA_slots, fwA_saved in *. cbn [app] in FRL |- *. subst S FRM.
  destruct FW as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti Wwr Wad1 _ _ Wpb Whb _].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof (io_no _ _ _ _ _ _ IO) as NO0.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zs _ _ LAY) as SEP4. pose proof (la_Sw _ _ LAY) as SEP2. pose proof (la_zw _ _ LAY) as SEP5. pose proof (la_zS _ _ LAY) as SEP9.
  pose proof (io_is0 _ _ _ _ _ _ IO) as SEPis. pose proof (io_iw0 _ _ _ _ _ _ IO) as SEPiw. pose proof (io_iS0 _ _ _ _ _ _ IO) as SEPiS.
  unfold apart, sh_apart in SEP1, SEP4, SEP2, SEP5, SEP9, SEPis, SEPiw, SEPiS.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; clear - LO LOS SPH; lia).
  unfold fw_W in MU |- *.
  pose proof ST as ST0. clear ST.
  pose proof (munch_refl [(dl_S L, dl_S L + 112)] mA) as MUf.

  zstep. zstep. if_false. zstep. zstep. zstep.

  zstep. zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (ST1 : DST haI asegs mm L (set_window X w'))
      by (apply (DST_agree haI asegs mA mm L _ ST0); eapply (ag_blocks_munch haI); [exact LAY| exact MUf| ..];
          pose proof (la_Sb _ _ LAY) as SEPb; pose proof (la_Sp _ _ LAY) as SEPp; pose proof (la_Sh _ _ LAY) as SEPh;
          unfold apart in SEPb, SEPp, SEPh; cbn [disjoint_from]; repeat split; first [ exact I | lia_sep ]) end.
  apply evt_done. do 19 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK|]. split; [exact ST1|]. split; [exact FRL|]. split; [| exact ZSH].
  rewrite rbn_cellsA. close_cells ZS.
Qed.
Hypothesis ADL : adler32_specA.

Lemma fwA_r2g : forall (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word)
    (w' : arr) (l : list Z) (n : Z),
  (forall m', munch (fw_W L lo sp) m m' -> wmono asegs m m' -> ART RT Σ m') -> mem_inv asegs m -> stk asegs m lo (sp + -320) ->
  DST haI asegs m L (set_window X w') -> rw_cells asegs m (sp + -320) FRM ->
  rw_cells asegs m S (zs_call_cells haI L (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - n)) zp1 zp2 zp3 zresv) -> zsh asegs m S 14 ->
  0 < n <= cs_avail_in (ds_strm X) -> ds_strstart X + ds_lookahead X + n <= 65536 ->
  length l = Z.to_nat n -> Forall (fun b => 0 <= b < 256) l ->
  bytes_at asegs m (dl_Aw L + ds_strstart X + ds_lookahead X) (zb8 l) -> acc asegs m (dl_Aw L + ds_strstart X + ds_lookahead X) n ->
  evt asegs (r2postg F fc m w' l n zp1 zp2 zp3 zresv)
    (MS (mkR (wz FW_READ_RA) (wz (sp + -320)) gp tp x5 x6 x7 (wz (dl_Aw L + ds_strstart X + ds_lookahead X)) (wz (dl_As L + 180))
             (wz (dl_Aw L + ds_strstart X + ds_lookahead X)) x11 x12 x13 x14 x15 x16 x17
             (wz SHB) (wz n) (wz (dl_As L + 5932)) (wz 2) (wz S) (wz (dl_As L + 172)) (wz n) (wz (Z.shiftr S 3 + SHB))
             (wz (dl_As L + 88)) (wz (dl_As L + 128)) x28 x29 x30 x31)
        F (wz FW_READ_RA) fc None m (seg_rom asegs)).
Proof using AF ADL LO LOS SPH LAY BEL IO LOW LV FW AI31.
  intros until n. intros AM MI STK ST FRL ZS ZSH Rn DL Ll Bl BY ACC. unfold S, FRM in *. unfold FW_READ_RA, fwA_slots, fwA_saved in *. cbn [app] in FRL |- *.
  pose proof FW as FW0. destruct FW as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti Wwr Wad1 Wad2 _ Wpb Whb _].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof (io_no _ _ _ _ _ _ IO) as NO0.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zs _ _ LAY) as SEP4. pose proof (la_Sw _ _ LAY) as SEP2. pose proof (la_zw _ _ LAY) as SEP5. pose proof (la_zS _ _ LAY) as SEP9.
  pose proof (io_is0 _ _ _ _ _ _ IO) as SEPis. pose proof (io_iw0 _ _ _ _ _ _ IO) as SEPiw. pose proof (io_iS0 _ _ _ _ _ _ IO) as SEPiS.
  unfold apart, sh_apart in SEP1, SEP4, SEP2, SEP5, SEP9, SEPis, SEPiw, SEPiS.
  sep_hide1 SEP1; sep_hide1 SEP4; sep_hide1 SEP2; sep_hide1 SEP5; sep_hide1 SEP9; sep_hide1 SEPis; sep_hide1 SEPiw; sep_hide1 SEPiS.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RG_INs as INs. pose proof RG_INw as INw.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; clear - LO LOS SPH; lia).
  assert (LBZ : Z.of_nat (length (zb8 l)) = n) by (rewrite zb8_length, Ll; clear - Rn; lia).
  pose proof (munch_refl (fw_W L lo sp) m) as MU. pose proof (wmono_refl asegs m) as WM. unfold fw_W in MU, AM |- *.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. dsred_in ZS.
  pose proof ST as ST0. open_DST ST. open_A GA. dsred_in GA.
  pose proof (munch_refl [(lo, sp + -320); (dl_S L, dl_S L + 112)] m) as MUf.

  zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep. if_false. zs. zstep. zstep. zstep.
  zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  - (* gzio c2: read_buf's wrap-2 arm (0x8c774): strm->adler = crc32(strm->adler, buf, len) *)
    assert (EU2 : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; clear - LO LOS SPH; lia).
    zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. zstep.
    zstep.
    call (CrcA_wrap.crc32_specA RT AF Σ lo (cs_adler (ds_strm X)) (dl_Aw L + ds_strstart X + ds_lookahead X) (zb8 l)).
    1:{ assumption. } 1:{ apply (af_client_consts RT AF Σ). apply AM; assumption. } 1:{ apply AM; assumption. } 1:{ exact LOW. }
    1:{ rewrite EU2. exact STK. } 1:{ rewrite EU2. unfold CrcA_kit.ZA_CRC32_STACK. lia. } 1:{ rewrite EU2. unfold USTACK_TOP. lia. }
    1:{ apply Wad2. exact K2. } 1:{ clear - Rw Wins Wlook; lia. } 1:{ rewrite LBZ. clear - DL Bw LO SPH; lia. } 1:{ rewrite LBZ. clear - Rn Wai; lia. } 1:{ left. rewrite LBZ. clear - DL Bw; lia. }
    1:{ exact BY. } 1:{ rewrite LBZ. exact ACC. } 1:{ reflexivity. } 1:{ reflexivity. } 1:{ rewrite LBZ. reflexivity. }
    rewrite ?EU2 in *.
    sep_hide1 SEP1; sep_hide1 SEP4; sep_hide1 SEP2; sep_hide1 SEP5; sep_hide1 SEP9; sep_hide1 SEPis; sep_hide1 SEPiw; sep_hide1 SEPiS.
    replace (map (fun b : byte => bv_unsigned b) (zb8 l)) with l by (symmetry; exact (P.Zg_sto_model.bZ_zb8 l Bl)).
    zstep. zstep. if_false. zs. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (ST2 : DST haI asegs mm L (set_window X w'))
        by (apply (DST_agree haI asegs m mm L _ ST0); eapply (ag_blocks_munch haI); [exact LAY| exact MUf| ..];
            pose proof (la_Sb _ _ LAY) as SEPb; pose proof (la_Sp _ _ LAY) as SEPp; pose proof (la_Sh _ _ LAY) as SEPh;
            unfold apart in SEPb, SEPp, SEPh; cbn [disjoint_from]; repeat split; first [ exact I | lia_sep ]) end.
    lazymatch goal with |- evt _ _ (MS _ ?F1 _ ?fc1 _ ?mm _) =>
      eapply (fwA_rcntg _ _ _ _ _ _ _ _ _ _ _ _ _ _ F1 fc1 m mm zp1 zp2 zp3 zresv w' l n);
      [| exact FRL| exact ZSH| exact ST2| exact MU| exact WM| assumption| assumption| clear - Rn Wai; lia] end.
    unfold P.Zg_fw_model.rbn_adler. rewrite K2. cbn [Z.eqb Pos.eqb]. exact ZS.
  -
    zstep. zstep. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
    +
      apply (fwA_rcntg x5 x6 x7 (wz (ds_wrap X)) (wz 1) x12 x13 x14 x15 x16 x17 (wz 2) x28 x29 F fc m m zp1 zp2 zp3 zresv w' l n);
        [| exact FRL| exact ZSH| exact ST0| exact MU| exact WM| exact MI| exact STK| clear - Rn Wai; lia].
      unfold P.Zg_fw_model.rbn_adler. replace (ds_wrap X =? 1) with false by (symmetry; apply Z.eqb_neq; exact K4).
      replace (ds_wrap X =? 2) with false by (symmetry; apply Z.eqb_neq; exact K2). exact ZS.
    +
      zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. zstep.
      replace (wz n) with (wz (Z.of_nat (length (zb8 l)))) by (rewrite LBZ; reflexivity).
      zstep.
      call (ADL (sp + -320) lo (cs_adler (ds_strm X)) (dl_Aw L + ds_strstart X + ds_lookahead X) (zb8 l)).
      1:{ exact STK. } 1:{ lia. } 1:{ exact LOS. } 1:{ lia. } 1:{ apply Wad1. exact K4. } 1:{ clear - Rw Wins Wlook; lia. }
      1:{ rewrite LBZ. clear - DL Bw LO SPH; lia. } 1:{ rewrite LBZ. clear - Rn Wai; lia. } 1:{ left. rewrite LBZ. clear - DL Bw; lia. }
      1:{ exact BY. } 1:{ rewrite LBZ. exact ACC. } 1:{ apply (af_client_consts RT AF Σ). apply AM; assumption. } 1:{ assumption. }
      rewrite (P.Zg_sto_model.adler32_upd_spec (cs_adler (ds_strm X)) (dl_Aw L + ds_strstart X + ds_lookahead X) l (proj1 (Wad1 K4)) ltac:(clear - Rw Wins Wlook; lia) Bl).
      rewrite LBZ.
      sep_hide1 SEP1; sep_hide1 SEP4; sep_hide1 SEP2; sep_hide1 SEP5; sep_hide1 SEP9; sep_hide1 SEPis; sep_hide1 SEPiw; sep_hide1 SEPiS.

      zstep. zstep. if_true. zs. zstep. zstep. zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        assert (ST2 : DST haI asegs mm L (set_window X w'))
          by (apply (DST_agree haI asegs m mm L _ ST0); eapply (ag_blocks_munch haI); [exact LAY| exact MUf| ..];
              pose proof (la_Sb _ _ LAY) as SEPb; pose proof (la_Sp _ _ LAY) as SEPp; pose proof (la_Sh _ _ LAY) as SEPh;
              unfold apart in SEPb, SEPp, SEPh; cbn [disjoint_from]; repeat split; first [ exact I | lia_sep ]) end.
      lazymatch goal with |- evt _ _ (MS _ ?F1 _ ?fc1 _ ?mm _) =>
        eapply (fwA_rcntg _ _ _ _ _ _ _ _ _ _ _ _ _ _ F1 fc1 m mm zp1 zp2 zp3 zresv w' l n);
        [| exact FRL| exact ZSH| exact ST2| exact MU| exact WM| assumption| assumption| clear - Rn Wai; lia] end.
      unfold P.Zg_fw_model.rbn_adler. rewrite K4. cbn [Z.eqb Pos.eqb]. exact ZS.
Qed.
End RD.

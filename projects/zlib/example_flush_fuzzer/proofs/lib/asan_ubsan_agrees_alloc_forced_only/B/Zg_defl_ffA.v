(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path Z_flushpend Z_slow_model Z_dkit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_defl_model Zg_defl_hdr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflSlow6 RefDeflSafeS RefDeflStored8.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA Zg_defl_ifaceA Zg_defl_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import D_rlkit Zg_defl_armsA Zg_defl_blocksA Zg_deflA ZG_dinit_kit Zg_defl_blocks3A.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section FFA.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HTSB : tr_stored_block_cpsAg RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Variable B : Z.
Hypothesis CRB : B <= rt_credit RT Σ0.
Variable POST : config -> Prop.
Let DI := DINVA RT Σ0 L rest0 lo r me.
Local Notation fbw := (Z_to_bv 64 (bv_unsigned (r_sp r) + -256)).
Local Notation CK := (CK RT PMc POST).

(* _tr_stored_block's return in the arm: ra = 0x8a088, the callee-saved registers as at the call *)
Definition DKTSBRG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y25 y26 y27 y28 y29 y30 y31 : word) (j0 j128 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128) m ->
    evt bsegs Q (MS (mkR (wz 0x8a088) fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 y10 y11 y12 y13 y14 y15 y16 y17 y18
                         (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
                    F (wz 0x8a088) fc None m (seg_rom bsegs)).

Lemma tsbW_out : forall x, outside (deflA_W L rest0 lo r) x ->
  outside [(lo, bv_unsigned (r_sp r) + -256); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + DS_PEND)] x.
Proof.
  intros x Hx. pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. pose proof BEL as BEL'. below_openA BEL'.
  unfold deflA_W, slow_W in Hx. cbn [outside] in Hx |- *.
  destruct Hx as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & _). repeat split; lia.
Qed.

Lemma tsbW_frame : forall x, bv_unsigned (r_sp r) + -256 <= x < bv_unsigned (r_sp r) ->
  outside [(lo, bv_unsigned (r_sp r) + -256); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + DS_PEND)] x.
Proof.
  intros x Hx. pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. pose proof BEL as BEL'. below_openA BEL'.
  cbn [outside]. clear - Hx LO Bs Bb BS. repeat split; lia.
Qed.

(* 0x8a074: mv a0,s3; li a1,0; li a2,0; li a3,0; jal _tr_stored_block (ra 0x8a088).  The call is cut on
   tr_stored_block_cpsAg (buf None, len 0, last 0), and DI is re-closed by dinvG_call *)
Lemma cut_tsbG : forall Σ c X1,
  BINV 65536 X1 -> ds_pending (tr_stored_block X1 None 0 0) <= 65536 -> c <= B ->
  (forall Σ', DKTSBRG Σ' c (CK Σ') (tr_stored_block X1 None 0 0)) ->
  DKFFG RT Σ0 L flush rest0 lo r me Σ c (CK Σ) X1.
Proof.
  intros Σ c X1 BI RP HC KR. unfold DKFFG. intros F fc. intros until m. intros DI0.
  zstep. zstep. zstep. zstep. zstep.
  apply evt_done. unfold Zg_deflA.CK. intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  pose proof DR as [ZSx ST]. destruct ZSx as (zp1 & zp2 & zp3 & zresv & ZSc).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -256) by (apply unsigned_lit; lia).
  apply (HTSB Σ PMc (wz 0x8a088) fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_As L)) (wz 0) (wz 0) (wz 0) y14 y15 y16 y17
           y18 (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31
           F fc m L X1 None 0 0 lo FDO MST TP eq_refl).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact ST.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_TSB_STACK_G, RT_STACK. lia.
  - exact BI.
  - exact RP.
  - intros C. exfalso. apply C. reflexivity.
  - exact I.
  - lia.
  - lia.
  - exact Hc.
  - intros c2 (Σ' & Hc2 & SAME'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c2 Hc2) as (ms2 & (v & m1 & RST & RA & PRESc & ST1) & Hc2'). clear Hc2.
    destruct RST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F1 & fc1 & ->).
    rewrite EU in RA, PRESc. rewrite (ret_pc_even 0x8a088) in Hc2' by lia.
    pose proof (sb_keep X1 None 0 0) as KK. cbv zeta in KK. destruct KK as (K1s & _).
    pose proof ENV as [_ _ _ _ _ _ _ _ (f & kf & INf & Ff1 & Ff2) _ _ _].
    set (Wc := [(lo, bv_unsigned (r_sp r) + -256); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + DS_PEND)]) in *.
    assert (ZS1 : rw_cells bsegs m1 (dl_S L) (zs_call_cells haI L (ds_strm (tr_stored_block X1 None 0 0)) zp1 zp2 zp3 zresv)).
    { rewrite K1s. apply (rw_cells_agree bsegs m m1 _ _ ZSc).
      apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -256) x /\ outside Wc x) m m1);
        [intros a [Ha Ho]; exact (PRESc a Ha Ho)| lia| |].
      - unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length]. lia.
      - intros x Hx. unfold zs_call_cells, zs_priv_cells in Hx. cbn [cells_size csize Nat.add app length] in Hx.
        pose proof (la_Ss _ _ LAY) as Q1. pose proof (la_Sb _ _ LAY) as Q2. unfold apart in Q1, Q2.
        split; [right; right; right; left; exists f, kf; split; [exact INf| lia]| unfold Wc; cbn [outside]; lia]. }
    assert (DOUT1 : dout bsegs m1 L rest0 (ds_strm (tr_stored_block X1 None 0 0))).
    { rewrite K1s. apply (dout_agree bsegs m m1 L rest0 _ DOUT (unbox _ ROOMX)).
      destruct OUC as [E0|INO].
      - rewrite E0. cbn [length]. intros x Hx. lia.
      - apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -256) x /\ outside Wc x) m m1);
          [intros a [Ha Ho]; exact (PRESc a Ha Ho)| lia| lia|].
        intros x Hx. rewrite <- LVe in INO. destruct INO as (p & k & INp & P1 & P2).
        pose proof (io_no _ _ _ _ _ IO) as NO0. pose proof (io_os _ _ _ _ _ IO) as SEPos. pose proof (io_ob _ _ _ _ _ IO) as SEPob.
        unfold apart in SEPos, SEPob.
        split; [right; right; left; exists p, k; split; [exact INp| lia]| unfold Wc; cbn [outside]; clear - Hx NO0 SEPos SEPob LO; repeat split; lia]. }
    pose proof (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c 0 X1 _ m m1 (tr_stored_block X1 None 0 0) _ DI0 eq_refl RA SAME' PRESc
                  tsbW_out tsbW_frame (conj (ex_intro _ zp1 (ex_intro _ zp2 (ex_intro _ zp3 (ex_intro _ zresv ZS1)))) ST1) DOUT1
                  ltac:(apply box; rewrite K1s; exact (unbox _ ROOMX))) as DI2.
    rewrite Z.add_0_r in DI2.
    pose proof (KR Σ' F1 fc1 t0 t1 t2 y9 v a1 a2 a3 a4 a5 a6 a7 y18 y25 y26 y27 t3 t4 t5 t6 j0 j128 m1 DI2) as W.
    exact (cps_of_evtK RT AF Σ' PMc POST _ MST W T c2 Hc2' Hk).
Qed.

End FFA.

(* ===================================================================================================================
   Part 2: the arm's walk from _tr_stored_block's return (0x8a088) to the asan memset call of CLEAR_HASH (0x8a120). *)
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_shlit ].
Local Ltac OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Ltac sl := zstep; if_false.
Ltac slT := zstep; if_true.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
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

Section FFW.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (rest0 : list byte) (lo sp : Z) (gp tp : word).
Hypothesis LO : lo + 512 <= sp + -256.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.

Lemma F_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma F_INh : In (dl_Ah L, 65536) (rt_live RT Σ). Proof. apply LV. right. left. reflexivity. Qed.

(* 0x8a088: li a1,3; ld a2,144(sp) (strm); ld a0,120(sp) (flush = 3); bne a0,a1 (untaken); the shadow of s+120
   (beqz, taken); the shadow of s+132 with the head load; lw hash_size; head + 2 (hash_size - 1); UBSan's checks on
   that pointer (bltu / xor of the null tests / beqz head / the halfword alignment; all untaken); its shadow;
   s2 = s + 5932; sh zero (head[32767] = 0); li a1,0; jal __asan_memset *)
Lemma ff_clearw : forall (X : deflate_state)
    (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (j0 j128 : list byte),
  mem_inv bsegs m -> stk bsegs m lo (sp + -256) -> DST haI bsegs m L X ->
  rw_cells bsegs m (sp + -256) (spF L 3 j0 j128) ->
  (forall m', munch (slow_W L rest0 lo sp) m m' -> wmono bsegs m m' -> ART RT Σ m') ->
  ds_hash_size X = 32768 ->
  evt bsegs (fun ms => exists (m' : mem) (y13 y14 : word),
      ms = MS (mkR (wz 0x8a124) (wz (sp + -256)) gp tp x5 x6 x7 (wz (dl_As L + 40)) x9 (wz (dl_Ah L)) (wz 0) (wz 65534)
                   y13 y14 x15 x16 x17 (wz (dl_As L + 5932)) (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32)))
                   (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) x25 x26 x27 x28 x29 x30 x31)
              F (wz e_asan_memset) fc None m' (seg_rom bsegs)
      /\ munch [(dl_Ah L + 65534, dl_Ah L + 65536)] m m' /\ munch (slow_W L rest0 lo sp) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ stk bsegs m' lo (sp + -256)
      /\ u8arr bsegs m' (dl_Ah L) (firstn (Z.to_nat 65534) (u16s (av16 (ds_head X) 32768)))
      /\ rw_cells bsegs m' (dl_Ah L + 65534) [C2 (wz 0)])
    (MS (mkR x1 (wz (sp + -256)) gp tp x5 x6 x7 (wz (dl_As L + 40)) x9 x10 x11 x12 x13 x14 x15 x16 x17
             x18 (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) x25 x26 x27 x28 x29 x30 x31)
        F (wz 0x8a088) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LV LOW.
  intros until j128. intros MI STK ST FRm AM Whs.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_sh _ _ LAY) as SEPh. unfold apart in SEPh.
  pose proof F_INs as INs. pose proof F_INh as INh.
  pose proof (munch_refl [(dl_Ah L + 65534, dl_Ah L + 65536)] m) as MU0.
  pose proof (munch_refl (slow_W L rest0 lo sp) m) as MUs. pose proof (wmono_refl bsegs m) as WM.
  unfold slow_W in AM, MUs |- *.
  unfold spF in FRm.
  open_DST ST. open_A GA. dsred_in GA. rewrite Whs in GA.
  unfold dhead, u16arr in Ghead. pose proof (av16_zlength (ds_head X) 32768 ltac:(lia)) as LH.
  destruct (u8arr_split3 bsegs m (dl_Ah L) _ (Z.to_nat 65534) 2 Ghead ltac:(lia)) as (H1 & H2 & _). clear Ghead.
  replace (dl_Ah L + Z.of_nat (Z.to_nat 65534)) with (dl_Ah L + 65534) in H2 by lia.
  apply P.Z_dinit_kit.box in H1.
  (* li a1,3; ld a2,144(sp); ld a0,120(sp); bne a0,a1 *)
  zstep. zstep. zstep. sl.
  (* the shadow of s+120: add / srl / add / lbu; beqz (taken) *)
  zstep. zstep. zstep. zstep. slT.
  (* add a1,s3,132; srl; add; lb (the shadow of s+132); ld a0,120(s3) (head); bnez *)
  zstep. zstep. zstep. zstep. zstep. sl.
  (* lw a1,0(a1) = hash_size; add a1,a1,-1; sll a1,a1,32; srl a2,a1,31; add a1,a0,a2 *)
  zstep. rewrite ?(sx32_wz 32768) by lia.
  zstep. zstep. zstep. zstep.
  repeat match goal with |- context [Z_to_bv 64 ?e] =>
    lazymatch e with Zpos _ => fail | Z0 => fail | Zneg _ => fail | _ => idtac end;
    lazymatch e with context [dl_Ah L] => fail | context [dl_As L] => fail | context [dl_S L] => fail | context [sp] => fail
                   | context [SHB] => fail | context [e_asan_memset] => fail | _ => idtac end;
    let v := eval vm_compute in e in lazymatch v with Zpos _ => change e with v | Z0 => change e with v end end.
  (* UBSan's pointer-overflow check: bltu a1,a0 (untaken) *)
  zstep; brF.
  (* snez a3,a0; seqz a4,a1; xor a3,a3,a4; beqz a3 (untaken); beqz a0 (untaken) *)
  pose proof (la_h _ _ LAY) as (HAh0 & HAh16 & _).
  assert (Q1 : (0 <? dl_Ah L) = true) by (apply Z.ltb_lt; lia).
  assert (Q2 : (dl_Ah L + 65534 <? 1) = false) by (apply Z.ltb_ge; lia).
  assert (AL1 : Z.land (dl_Ah L + 65534) 1 = 0).
  { change 1 with (Z.ones 1). rewrite Z.land_ones by lia. change (2^1) with 2. Z.div_mod_to_equations. lia. }
  zstep. zstep. zstep. zstep. rewrite Q1, Q2. cbn [Z.b2z Z.lxor].
  if_false.
  zstep; brF.
  (* and a3,a1,1; bnez a3 (the halfword alignment, untaken) *)
  zstep. rewrite ?AL1. zstep; if_false.
  (* the shadow of head[32767]: srl / add / lb; bnez *)
  zstep. zstep. zstep. sl.
  (* lui a3,1; addw s2,a3,1836; add s2,s3,s2; sh zero,0(a1) *)
  zstep. zstep. zstep. zs.
  (* li a1,0; jal __asan_memset *)
  zstep. zstep.
  repeat match goal with |- context [Z_to_bv 64 ?e] =>
    lazymatch e with Zpos _ => fail | Z0 => fail | Zneg _ => fail | _ => idtac end;
    lazymatch e with context [dl_Ah L] => fail | context [dl_As L] => fail | context [dl_S L] => fail | context [sp] => fail
                   | context [SHB] => fail | context [e_asan_memset] => fail | _ => idtac end;
    let v := eval vm_compute in e in lazymatch v with Zpos _ => change e with v | Z0 => change e with v end end.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  split; [| exact H2]. apply P.Z_dinit_kit.unbox in H1. apply (u8arr_agree bsegs m _ _ _ H1). rewrite length_firstn, Nat.min_l by lia.
  apply (agree_iv_of_munch _ m _ _ _ MU0); [lia| lia| cbn [disjoint_from]; lia].
Qed.

(* 0x8a124 (memset's return): slid = 0 (s2 + 28 = s + 5960); lookahead (s + 180); ld a2,144(sp) (strm), the
   reloads of s4 (64(sp)) and s6 (56(sp)); if lookahead == 0: strstart (s + 172) = 0, block_start (s + 152) = 0,
   insert (s2 = s + 5932) = 0, the same three loads; join 0x8a1b8: mv a0,a2 (strm); jal flush_pending (ra 0x8a1c0) *)
Lemma ff_tailw : forall (X : deflate_state)
    (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (j0 j128 : list byte),
  mem_inv bsegs m -> stk bsegs m lo (sp + -256) -> DST haI bsegs m L X ->
  rw_cells bsegs m (sp + -256) (spF L 3 j0 j128) ->
  (forall m', munch (slow_W L rest0 lo sp) m m' -> wmono bsegs m m' -> ART RT Σ m') ->
  0 <= ds_lookahead X < 2^31 -> zsh bsegs m (dl_S L) 14 ->
  evt bsegs (fun ms => exists (m' : mem) (z11 z12 : word),
      ms = MS (mkR (wz 0x8a1c0) (wz (sp + -256)) gp tp x5 x6 x7 (wz (dl_As L + 40)) x9 (wz (dl_S L)) z11 z12 x13 x14 x15 x16 x17
                   (wz (dl_As L + 5932)) (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8)))
                   x25 x26 x27 x28 x29 x30 x31)
              F (wz ZA_FLUSH_PENDING) fc None m' (seg_rom bsegs)
      /\ munch [(dl_As L, dl_As L + 212); (dl_As L + 5928, dl_As L + 5936); (dl_As L + 5960, dl_As L + 5964)] m m'
      /\ munch (slow_W L rest0 lo sp) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (sp + -256)
      /\ zsh bsegs m' (dl_S L) 14
      /\ DST haI bsegs m' L (if Z.eqb (ds_lookahead X) 0 then set_insert (set_block_start (set_strstart X 0) 0) 0 else X))
    (MS (mkR x1 (wz (sp + -256)) gp tp x5 x6 x7 (wz (dl_As L + 40)) x9 x10 x11 x12 x13 x14 x15 x16 x17
             (wz (dl_As L + 5932)) (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8)))
             x25 x26 x27 x28 x29 x30 x31)
        F (wz 0x8a124) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LV LOW.
  intros until j128. intros MI STK ST FRm AM RLA ZSH.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zS _ _ LAY) as SEPzS. pose proof (la_zs _ _ LAY) as SEPzs.
  unfold apart, sh_apart in SEPSs, SEPzS, SEPzs.
  pose proof F_INs as INs.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5928, dl_As L + 5936); (dl_As L + 5960, dl_As L + 5964)] m) as MU0.
  pose proof (munch_refl (slow_W L rest0 lo sp) m) as MUs. pose proof (wmono_refl bsegs m) as WM.
  unfold slow_W in AM, MUs |- *.
  unfold spF in FRm.
  open_DST ST. open_A GA. dsred_in GA. open_D GD. dsred_in GD.
  (* add a0,s2,28; the shadow of s + 5960; bnez; sw zero (slid) *)
  zstep. zstep. zstep. zstep. sl. zs.
  (* add a0,s3,180; the shadow; bnez; lw a0 (lookahead) *)
  zstep. zstep. zstep. zstep. sl.
  zstep. rewrite ?(sx32_wz (ds_lookahead X)) by lia.
  (* ld a2,144(sp); ld s4,64(sp); ld s6,56(sp); bnez a0 *)
  zstep. zstep. zstep.
  zstep. let KL := fresh "KL" in if_cases KL; zify_cond KL; rewrite ?unsigned_lit in KL by lia.
  - (* lookahead <> 0: the join *)
    replace (Z.eqb (ds_lookahead X) 0) with false by (symmetry; apply Z.eqb_neq; lia).
    zstep. zstep.
    apply evt_done; do 3 eexists; split; [reflexivity|].
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|].
    tr_groupsA MU0.
    constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC
                 | do 5 eexists; unfold dsD_cells; dsred; close_cells GD
                 | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS| exact LAY0].
  - (* lookahead = 0: strstart, block_start, insert := 0 *)
    replace (Z.eqb (ds_lookahead X) 0) with true by (symmetry; apply Z.eqb_eq; lia).
    zstep. zstep. zstep. zstep. sl. zs.
    zstep. zstep. zstep. zstep. slT. zs.
    zstep. zstep. zstep. sl. zs.
    zstep. zstep. zstep. zstep. zstep.
    apply evt_done; do 3 eexists; split; [reflexivity|].
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|].
    tr_groupsA MU0.
    constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC
                 | do 5 eexists; unfold dsD_cells; dsred; close_cells GD
                 | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| destruct LENS; constructor; dsred; assumption| exact LAY0].
Qed.

End FFW.

(* After CLEAR_HASH's memset: the state is clear_hash X when memory agrees with the old one outside the head array,
   the first 65534 head bytes are zero and the last halfword is 0 *)
Lemma DST_clear : forall (m m5 : mem) L X,
  DST haI bsegs m L X ->
  (forall x, (dl_As L <= x < dl_As L + 5968 \/ dl_Aw L <= x < dl_Aw L + 65536 \/ dl_Ap L <= x < dl_Ap L + 65536
              \/ dl_Ab L <= x < dl_Ab L + 65536) -> m5 (wa x) = m (wa x)) ->
  u8arr bsegs m5 (dl_Ah L) (repeat (Z_to_bv 8 0) (Z.to_nat 65534)) -> rw_cells bsegs m5 (dl_Ah L + 65534) [C2 (wz 0)] ->
  ds_hash_size X = 32768 -> DST haI bsegs m5 L (clear_hash X).
Proof.
  intros m m5 L X ST AG HZ HC EHX. open_DST ST.
  assert (G : forall lo hi, (forall x, lo <= x < hi -> (dl_As L <= x < dl_As L + 5968 \/ dl_Aw L <= x < dl_Aw L + 65536
                                                       \/ dl_Ap L <= x < dl_Ap L + 65536 \/ dl_Ab L <= x < dl_Ab L + 65536))
                -> agree_iv lo hi m m5)
    by (intros lo hi H a Ha; apply AG, H, Ha).
  constructor.
  - destruct GA as (k1 & k2 & k3 & k4 & k5 & GA). exists k1, k2, k3, k4, k5.
    apply (rw_cells_agree bsegs m m5 _ _ GA). apply G. intros x Hx. unfold dsA_cells in Hx. cbn [cells_size csize Nat.add] in Hx. lia.
  - apply (dsB_agree haI bsegs m m5 L); [exact GB| apply G; intros x Hx; lia].
  - apply (dsC_agree bsegs m m5 L); [exact GC| apply G; intros x Hx; lia].
  - destruct GD as (hd0 & hd1 & hd2 & hd3 & hd4 & GD). exists hd0, hd1, hd2, hd3, hd4.
    apply (rw_cells_agree bsegs m m5 _ _ GD). apply G. intros x Hx. unfold dsD_cells in Hx. cbn [cells_size csize Nat.add] in Hx. lia.
  - apply (dlt_agree bsegs m m5 L); [exact Glt| apply G; intros x Hx; lia].
  - apply (ddt_agree bsegs m m5 L); [exact Gdt| apply G; intros x Hx; lia].
  - apply (dbt_agree bsegs m m5 L); [exact Gbt| apply G; intros x Hx; lia].
  - apply (dblc_agree bsegs m m5 L); [exact Gblc| apply G; intros x Hx; lia].
  - apply (dheap_agree bsegs m m5 L); [exact Gheap| apply G; intros x Hx; lia].
  - apply (ddep_agree bsegs m m5 L); [exact Gdep| apply G; intros x Hx; lia].
  - apply (dwin_agree bsegs m m5 L); [exact Gwin| apply G; intros x Hx; lia].
  - apply (dprev_agree bsegs m m5 L); [exact Gprev| apply G; intros x Hx; lia].
  - unfold dhead, clear_hash. FillWinModel.dsred. rewrite EHX.
    apply head_cleared; [exact HZ| exact HC| exact (ln_head _ LENS)].
  - apply (dpend_agree bsegs m m5 L); [exact Gpend| apply G; intros x Hx; lia].
  - destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
    constructor; unfold clear_hash; dsred; rewrite ?arr_len_fill, ?arr_len_set;
      [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| exact l11| exact l12| exact l13].
  - exact LAY.
Qed.

(* the arm's resets after CLEAR_HASH (ff_st's tail) *)
Definition ffr (X : deflate_state) : deflate_state :=
  if Z.eqb (ds_lookahead X) 0 then set_insert (set_block_start (set_strstart X 0) 0) 0 else X.

Lemma ffr_strm : forall X, ds_strm (ffr X) = ds_strm X.
Proof. intros X. unfold ffr. destruct (Z.eqb (ds_lookahead X) 0); [destruct X; reflexivity| reflexivity]. Qed.

Lemma clear_hash_strm : forall X, ds_strm (clear_hash X) = ds_strm X.
Proof. intros X. destruct X. reflexivity. Qed.

(* ===================================================================================================================
   Part 3: the join.  From _tr_stored_block's return (DKTSBRG) through CLEAR_HASH (ff_clearw), the asan memset cut
   (memset_icontract), the state's re-closure (DST_clear, dinvG_call over the composite step m -> m4) and the tail
   (ff_tailw, dinvG_silent), to the flush_pending cut DKFP3G of ffr (clear_hash X2). *)
Section FFJ.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Variable POST : config -> Prop.
Local Notation fbw := (Z_to_bv 64 (bv_unsigned (r_sp r) + -256)).
Local Notation CK := (CK RT PMc POST).

Lemma defl_ff2G : forall Σ c X2,
  flush = 3 -> ds_hash_size X2 = 32768 -> 0 <= ds_lookahead (clear_hash X2) < 2^31 ->
  (forall Σ', DKFP3G RT Σ0 L flush rest0 lo r me Σ' c (CK Σ') (ffr (clear_hash X2))) ->
  DKTSBRG RT Σ0 L flush rest0 lo r me Σ c (CK Σ) X2.
Proof.
  intros Σ c X2 F3 EHX RLA KR. unfold DKTSBRG. intros F fc. intros until m. intros DI0.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS).
  pose proof DR as [ZSx ST]. destruct ZSx as (zp1 & zp2 & zp3 & zresv & ZSc).
  pose proof ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  destruct FRMf as (f & kf & INf & Ff1 & Ff2).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -256) by (apply unsigned_lit; lia).
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X2 _ m DI0) as AM. unfold deflA_W in AM.
  assert (INb : In (dl_Ab L, 65536) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  assert (INh : In (dl_Ah L, 65536) (rt_live RT Σ)) by (apply LVf; right; left; reflexivity).
  assert (INp : In (dl_Ap L, 65536) (rt_live RT Σ)) by (apply LVf; do 2 right; left; reflexivity).
  assert (INw : In (dl_Aw L, 65536) (rt_live RT Σ)) by (apply LVf; do 3 right; left; reflexivity).
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof FR as FRx. apply rw_cells_app in FRx. destruct FRx as [FR1 FR2]. rewrite F3 in FR1.
  (* CLEAR_HASH up to the memset call *)
  eapply evt_cut;
    [ apply (ff_clearw RT AF Σ L rest0 lo (bv_unsigned (r_sp r)) (r_gp r) (r_tp r) ltac:(lia) ltac:(lia) ltac:(lia) LAY BEL LVf LOWf X2
               (wz 0x8a088) y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y25 y26 y27 y28 y29 y30 y31 F fc m j0 j128
               MI STK ST FR1 AM EHX) |].
  cbv beta. intros ms1 (m1 & y13' & y14' & -> & MUh & MUs1 & WM1 & MI1 & STK1 & HB1 & HC1).
  pose proof (AM m1 MUs1 WM1) as ART1.
  pose proof (av16_zlength (ds_head X2) 32768 ltac:(lia)) as LH.
  assert (LHB : Z.of_nat (length (firstn (Z.to_nat 65534) (u16s (av16 (ds_head X2) 32768)))) = 65534)
    by (rewrite length_firstn, Nat.min_l by lia; lia).
  (* the memset call: zmemzero(head, 65534) *)
  apply evt_done. unfold Zg_deflA.CK. intros T cfg Hcf Hk.
  apply (MSET Σ PMc (wz 0x8a124) fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_Ah L)) (wz 0) (wz 65534)
           y13' y14' y15 y16 y17 (wz (dl_As L + 5932)) (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32)))
           (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31
           F fc m1 (dl_Ah L) 65534 (Z_to_bv 8 0) lo FDO MST).
  + reflexivity.
  + reflexivity.
  + reflexivity.
  + lia.
  + lia.
  + exact (checked_dst_live RT AF Σ m1 fbw (dl_Ah L) 65536 (dl_Ah L) 65534 ART1 INh ltac:(lia) ltac:(lia) ltac:(lia)).
  + exact ART1.
  + exact MI1.
  + unfold call_ok. rewrite EU. split; [exact STK1|]. split; [exact LOWf|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
    replace (bv_unsigned (r_sp r) + -256) with (bv_unsigned (r_sp r) + (-16) * 16) by lia. rewrite Z_mod_plus_full. exact SP16.
  + exact Hcf.
  + intros c4 Hc4. clear Hcf.
    destruct (ASTA_unpack RT Σ _ _ c4 Hc4) as (ms4 & (m4 & RS4 & (ART4 & MI4 & WM4 & ST4) & PRES4 & BZ4) & Hc4'). clear Hc4.
    destruct RS4 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F4 & fc4 & ->).
    rewrite EU in ST4, PRES4. rewrite (ret_pc_even 0x8a124) in Hc4' by lia.
    assert (PW4 : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -256) x /\ ~ (dl_Ah L <= x < dl_Ah L + 65534)) (bv_unsigned a) -> m4 a = m1 a)
      by (intros a [H1 H2]; exact (PRES4 a H1 H2)).
    (* the composite step m -> m4 changes only the head array, at client addresses *)
    assert (PW : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -256) (bv_unsigned a) ->
                   outside [(dl_Ah L, dl_Ah L + 65536)] (bv_unsigned a) -> m4 a = m a).
    { intros a Ha Ho. cbn [outside] in Ho. destruct Ho as [Ho _]. rewrite (PRES4 a Ha) by lia. apply MUh. cbn [outside]. split; [lia| exact I]. }
    assert (AGs : forall x, (dl_As L <= x < dl_As L + 5968 \/ dl_Aw L <= x < dl_Aw L + 65536 \/ dl_Ap L <= x < dl_Ap L + 65536
                              \/ dl_Ab L <= x < dl_Ab L + 65536) -> m4 (wa x) = m (wa x)).
    { pose proof (la_sh _ _ LAY) as Q1. pose proof (la_wh _ _ LAY) as Q2. pose proof (la_ph _ _ LAY) as Q3. pose proof (la_hb _ _ LAY) as Q4.
      unfold apart in Q1, Q2, Q3, Q4.
      intros x Hx. assert (EX : bv_unsigned (wa x) = x) by (unfold wa; apply unsigned_lit; lia).
      apply PW; rewrite EX; [| cbn [outside]; split; [lia| exact I]].
      right; right; left. destruct Hx as [Hx|[Hx|[Hx|Hx]]];
        [exists (dl_As L), 5968| exists (dl_Aw L), 65536| exists (dl_Ap L), 65536| exists (dl_Ab L), 65536]; (split; [assumption| lia]). }
    assert (HZ : u8arr bsegs m4 (dl_Ah L) (repeat (Z_to_bv 8 0) (Z.to_nat 65534))).
    { split; [exact BZ4|]. rewrite repeat_length. replace (Z.of_nat (Z.to_nat 65534)) with 65534 by lia.
      apply (wr_at_transport bsegs m1 m4); [| exact WM4]. destruct HB1 as [_ HW1]. rewrite LHB in HW1. exact HW1. }
    assert (HC4 : rw_cells bsegs m4 (dl_Ah L + 65534) [C2 (wz 0)]).
    { apply (rw_cells_agree bsegs m1 m4 _ _ HC1). apply (agree_iv_of_pw _ m1 m4 _ _ PW4); [lia| cbn [cells_size csize Nat.add]; lia|].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. split; [right; right; left; exists (dl_Ah L), 65536; split; [exact INh| lia]| lia]. }
    pose proof (DST_clear m m4 L X2 ST AGs HZ HC4 EHX) as ST4c.
    (* the z_stream cells and the output buffer, moved to m4 *)
    assert (ZS4 : rw_cells bsegs m4 (dl_S L) (zs_call_cells haI L (ds_strm (clear_hash X2)) zp1 zp2 zp3 zresv)).
    { rewrite clear_hash_strm. apply (rw_cells_agree bsegs m m4 _ _ ZSc).
      apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -256) x /\ outside [(dl_Ah L, dl_Ah L + 65536)] x) m m4);
        [intros a [Ha Ho]; exact (PW a Ha Ho)| lia| |].
      - unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length]. lia.
      - intros x Hx. unfold zs_call_cells, zs_priv_cells in Hx. cbn [cells_size csize Nat.add app length] in Hx.
        pose proof (la_Sh _ _ LAY) as Q1. unfold apart in Q1.
        split; [right; right; right; left; exists f, kf; split; [exact INf| lia]| cbn [outside]; lia]. }
    assert (DOUT4 : dout bsegs m4 L rest0 (ds_strm (clear_hash X2))).
    { rewrite clear_hash_strm. apply (dout_agree bsegs m m4 L rest0 _ DOUT (unbox _ ROOMX)).
      destruct OUC as [E0|INO].
      - rewrite E0. cbn [length]. intros x Hx. lia.
      - apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -256) x /\ outside [(dl_Ah L, dl_Ah L + 65536)] x) m m4);
          [intros a [Ha Ho]; exact (PW a Ha Ho)| lia| lia|].
        destruct ZS as (LVe & FRe & SPe & CRe).
        intros x Hx. rewrite <- LVe in INO. destruct INO as (p & k & INp' & P1 & P2).
        pose proof (io_no _ _ _ _ _ IO) as NO0. pose proof (io_oh _ _ _ _ _ IO) as SEPoh. unfold apart in SEPoh.
        split; [right; right; left; exists p, k; split; [exact INp'| lia]| cbn [outside]; clear - Hx NO0 SEPoh LO; repeat split; lia]. }
    assert (SAME : za_same RT Σ Σ 0) by (unfold za_same; repeat split; lia).
    assert (RA4 : rt_after RT Σ (bv_unsigned (r_sp r) + -256) lo m m4).
    { split; [exact ART4|]. split; [exact MI4|]. split; [exact (wmono_trans _ _ _ _ WM1 WM4)| exact ST4]. }
    assert (HWo : forall x, outside (deflA_W L rest0 lo r) x -> outside [(dl_Ah L, dl_Ah L + 65536)] x).
    { intros x Hx. unfold deflA_W, slow_W in Hx. cbn [outside] in Hx |- *. destruct Hx as (_ & _ & _ & _ & _ & H6 & _). split; [lia| exact I]. }
    assert (HWf : forall x, bv_unsigned (r_sp r) + -256 <= x < bv_unsigned (r_sp r) -> outside [(dl_Ah L, dl_Ah L + 65536)] x).
    { intros x Hx. cbn [outside]. split; [| exact I]. clear - Hx LO Bh. lia. }
    pose proof (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ c 0 X2 _ m m4 (clear_hash X2) [(dl_Ah L, dl_Ah L + 65536)] DI0 eq_refl
                  RA4 SAME PW HWo HWf
                  (conj (ex_intro _ zp1 (ex_intro _ zp2 (ex_intro _ zp3 (ex_intro _ zresv ZS4)))) ST4c) DOUT4
                  ltac:(apply box; rewrite clear_hash_strm; exact (unbox _ ROOMX))) as DI4.
    rewrite Z.add_0_r in DI4.
    (* the tail: slid, lookahead, the resets, flush_pending's call *)
    pose proof DI4 as (_ & _ & _ & FR4 & ENV4 & _ & _ & _).
    pose proof ENV4 as [_ _ _ _ _ _ _ _ _ ZSH4 _ _].
    pose proof FR4 as FR4x. apply rw_cells_app in FR4x. destruct FR4x as [FR41 FR42]. rewrite F3 in FR41.
    pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c (clear_hash X2) _ m4 DI4) as AM4. unfold deflA_W in AM4.
    pose proof (ff_tailw RT AF Σ L rest0 lo (bv_unsigned (r_sp r)) (r_gp r) (r_tp r) ltac:(lia) ltac:(lia) ltac:(lia) LAY BEL LVf LOWf (clear_hash X2)
                  (wz 0x8a124) w0 w1 w2 y9 (wz (dl_Ah L)) d1 d2 d3 d4 d5 d6 d7 y25 y26 y27 w3 w4 w5 w6 F4 fc4 m4 j0 j128
                  MI4 ST4 ST4c FR41 AM4 RLA ZSH4) as W.
    refine (cps_of_evtK RT AF Σ PMc POST _ MST _ T c4 Hc4' Hk).
    eapply evt_cut; [exact W|]. cbv beta.
    intros ms5 (m5 & z11 & z12 & -> & MU5a & MU5s & WM5 & MI5 & STK5 & ZSH5 & ST5).
    assert (FR5 : rw_cells bsegs m5 (bv_unsigned (r_sp r) + -256) (spF L flush j0 j128 ++ deflA_saved r)).
    { apply (rw_cells_agree bsegs m4 m5 _ _ FR4). rewrite cells_size_app.
      change (cells_size (spF L flush j0 j128)) with 152%nat. change (cells_size (deflA_saved r)) with 104%nat.
      apply (agree_iv_of_munch _ m4 m5 _ _ MU5a); [lia| lia| cbn [disjoint_from]; lia]. }
    assert (ZS5 : rw_cells bsegs m5 (dl_S L) (zs_call_cells haI L (ds_strm (ffr (clear_hash X2))) zp1 zp2 zp3 zresv)).
    { rewrite ffr_strm. apply (rw_cells_agree bsegs m4 m5 _ _ ZS4). apply (agree_iv_of_munch _ m4 m5 _ _ MU5a); [lia| |].
      - unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length]. lia.
      - unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length disjoint_from].
        pose proof (la_Ss _ _ LAY) as Q1. unfold apart in Q1. lia. }
    assert (DOUT5 : dout bsegs m5 L rest0 (ds_strm (ffr (clear_hash X2)))).
    { rewrite ffr_strm. apply (dout_agree bsegs m4 m5 L rest0 _ DOUT4 ltac:(rewrite clear_hash_strm; exact (unbox _ ROOMX))).
      pose proof (io_no _ _ _ _ _ IO) as NO0. pose proof (io_os _ _ _ _ _ IO) as SEPos. unfold zlength, apart in NO0, SEPos.
      apply (agree_iv_of_munch _ m4 m5 _ _ MU5a); [lia| lia| cbn [disjoint_from]; lia]. }
    pose proof (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c (clear_hash X2) _ m4 m5 (ffr (clear_hash X2)) _ DI4 MU5s WM5 MI5 STK5 ZSH5
                  (conj (ex_intro _ zp1 (ex_intro _ zp2 (ex_intro _ zp3 (ex_intro _ zresv ZS5)))) ST5) DOUT5
                  ltac:(apply box; rewrite ffr_strm, clear_hash_strm; exact (unbox _ ROOMX))
                  FR5) as DI5.
    exact (KR Σ F4 fc4 w0 w1 w2 y9 z11 z12 d3 d4 d5 d6 d7 (wz (dl_As L + 5932)) y25 y26 y27 w3 w4 w5 w6
              j0 j128 m5 DI5).
Qed.

End FFJ.

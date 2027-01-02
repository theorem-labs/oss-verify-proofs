(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_stoA_used.v md5                                  *)
(* w5a-carry (            ): A/Zg_stoA_used.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta ba002a19b10d6d6f400542e64cff3775 *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_slow_kit
  Core.P.Z_dkit Asan.P.Zg_sto_head Asan.P.Zg_sto_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe ubsan_halts.Z.RefDeflFast1
  ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored4 ubsan_halts.Z.RefDeflStored5
  ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7 ubsan_halts.Z.RefDeflStored8 ubsan_halts.Z.RefDeflSafeS
  ubsan_halts.Z.BitsModel.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_pass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_fwA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_kit.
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
Ltac ck3 := zstep; zstep; zstep.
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
Section US.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush used0 : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 1024 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINVS L wsG hsG lbG flush used0 rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Lemma U_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRMS, stoA_slots, stoA_saved in FRL; cbn [app] in FRL.

(* mmap-port             the 1.4 BRK (       ): strm (ld a0,0(s11)), its avail_in's shadow check (lb a2; the slot
   load ld a4,32(sp) = used0 sits between lb and bnez), lw a1 = avail_in, beq a4,a1 -> LASTT        , else
           (the used <> 0 block). a2 keeps the shadow byte, so the post leaves it free. *)
Lemma stoA_brk : forall (mb : mem) (XL : deflate_state) (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x24 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb XL m j168 j192 j200 zp1 zp2 zp3 zresv -> 0 <= cs_avail_in (ds_strm XL) < 2^31 -> 0 <= used0 < 2^31 ->
  evt asegs (fun ms => exists y12 : word,
                ms = MS (stoRA L sp gp tp x1 x5 x6 x7 x8 (wz (dl_S L)) (wz (cs_avail_in (ds_strm XL))) y12 x13 (wz used0) x15 x16 x17 x18 x19 (wz flush) x21 x24 x28 x29 x30 x31)
                    F (wz (if used0 =? cs_avail_in (ds_strm XL) then STA_LASTT else 0x8e948)) fc None m (seg_rom asegs))
    (MS (stoRA L sp gp tp x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz flush) x21 x24 x28 x29 x30 x31) F (wz STA_BRK) fc None m (seg_rom asegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros until zresv. intros AM W RAI RU. winv_intro W. unfold stoRA, STA_BRK, STA_LASTT in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof U_INs as INs.
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS.
  open_DSTAGs ST. open_A GA.
  zstep. sl. zstep. zstep. ck3. zstep. sl. zs.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - replace (used0 =? cs_avail_in (ds_strm XL)) with true by (symmetry; apply Z.eqb_eq; lia). apply evt_done. eexists. reflexivity.
  - replace (used0 =? cs_avail_in (ds_strm XL)) with false by (symmetry; apply Z.eqb_neq; lia). apply evt_done. eexists. reflexivity.
Qed.

(* mmap-port             the 1.4 LASTT (       ): high_water at s + 5952 (s5 = s10 + 24, its shadow address in
   s2) := strstart when below; then `beqz s0` (the break flag). lz = 0: finish_done, a0 = 3, and 1.4 stores
   bi_used = 8 (s10 + 16 = s + 5944, the D group's junk word h3) at EPIBU before the epilogue. lz = 1: block_done
   (a0 = 1) when flush is neither 0 nor 4, avail_in = 0 and block_start = strstart; else FILL        . *)
Lemma stoA_lastt : forall (mb : mem) (X2 : deflate_state) (lz : Z) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x24 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X2 m j168 j192 j200 zp1 zp2 zp3 zresv ->
  0 <= lz <= 1 -> 0 <= flush <= 5 -> 0 <= ds_high_water X2 < 2^64 -> 0 <= ds_strstart X2 <= 65536 -> 0 <= cs_avail_in (ds_strm X2) < 2^31 ->
  0 <= ds_block_start X2 <= ds_strstart X2 ->
  evt asegs (fun ms => exists (m' : mem),
      WI mb (hw_st X2) m' j168 j192 j200 zp1 zp2 zp3 zresv
      /\ ((lz = 0 /\ exists (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
              ms = MS (mkR y1 (wz (sp + -320)) gp tp y5 y6 y7 y8 y9 (wz 3) y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (wz STA_EPI) fc None m' (seg_rom asegs))
          \/ (lz = 1 /\ flush <> 0 /\ flush <> 4 /\ cs_avail_in (ds_strm X2) = 0 /\ ds_block_start X2 = ds_strstart X2
              /\ exists (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
              ms = MS (mkR y1 (wz (sp + -320)) gp tp y5 y6 y7 y8 y9 (wz 1) y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (wz STA_EPI) fc None m' (seg_rom asegs))
          \/ (lz = 1 /\ ~ (flush <> 0 /\ flush <> 4 /\ cs_avail_in (ds_strm X2) = 0 /\ ds_block_start X2 = ds_strstart X2)
              /\ exists (y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y19 y22 y24 y28 y29 y30 y31 : word),
              ms = MS (mkR y1 (wz (sp + -320)) gp tp y5 y6 y7 (wz 1) (wz (dl_As L + 96)) y10 (wz (ds_strstart X2)) y12 y13 y14 y15 y16 y17 (wz (gsh (dl_As L + 5952))) y19 (wz flush)
                           (wz (dl_As L + 5952)) y22 (wz (gsh (dl_As L))) y24 (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) y28 y29 y30 y31) F (wz STA_FILL) fc None m' (seg_rom asegs))))
    (MS (mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 (wz lz) (wz (dl_As L + 96)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz flush) x21 x22 (wz (gsh (dl_As L))) x24 (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) x28 x29 x30 x31)
        F (wz STA_LASTT) fc None m (seg_rom asegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros until zresv. intros AM W RLZ HFL RHW RSS RAI RBS. winv_intro W. unfold stoRA, STA_LASTT, STA_EPI, STA_FILL in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof U_INs as INs.
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. unfold apart, sh_apart in Qzs, QSs.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m) as MUf.
  open_DSTAGs ST. open_A GA. open_D GD.

  (* add s5,s10,24 (s + 5952); srl s2; add s2; lbu (its shadow); bnez; ld a0,160(sp); lb a1 (strstart's shadow); ld a0,0(s5) (high_water); bnez;
     ld a1,152(sp); lwu a1 (strstart) *)
  zstep. zstep. zstep. zstep. sl.
  zstep. zstep. zs. sl.
  zstep. zs.

  assert (TAIL : forall (m1 : mem) (v10 v12 : word),
    WI mb (hw_st X2) m1 j168 j192 j200 zp1 zp2 zp3 zresv ->
    evt asegs (fun ms => exists (m' : mem),
      WI mb (hw_st X2) m' j168 j192 j200 zp1 zp2 zp3 zresv
      /\ ((lz = 0 /\ exists (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
              ms = MS (mkR y1 (wz (sp + -320)) gp tp y5 y6 y7 y8 y9 (wz 3) y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (wz 0x8f274) fc None m' (seg_rom asegs))
          \/ (lz = 1 /\ flush <> 0 /\ flush <> 4 /\ cs_avail_in (ds_strm X2) = 0 /\ ds_block_start X2 = ds_strstart X2
              /\ exists (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
              ms = MS (mkR y1 (wz (sp + -320)) gp tp y5 y6 y7 y8 y9 (wz 1) y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (wz 0x8f274) fc None m' (seg_rom asegs))
          \/ (lz = 1 /\ ~ (flush <> 0 /\ flush <> 4 /\ cs_avail_in (ds_strm X2) = 0 /\ ds_block_start X2 = ds_strstart X2)
              /\ exists (y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y19 y22 y24 y28 y29 y30 y31 : word),
              ms = MS (mkR y1 (wz (sp + -320)) gp tp y5 y6 y7 (wz 1) (wz (dl_As L + 96)) y10 (wz (ds_strstart X2)) y12 y13 y14 y15 y16 y17 (wz (gsh (dl_As L + 5952))) y19 (wz flush)
                           (wz (dl_As L + 5952)) y22 (wz (gsh (dl_As L))) y24 (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) y28 y29 y30 y31) F (wz 0x8ec68) fc None m' (seg_rom asegs))))
      (MS (mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 (wz lz) (wz (dl_As L + 96)) v10 (wz (ds_strstart X2)) v12 x13 x14 x15 x16 x17 (wz (gsh (dl_As L + 5952))) x19 (wz flush)
               (wz (dl_As L + 5952)) x22 (wz (gsh (dl_As L))) x24 (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) x28 x29 x30 x31) F (wz 0x8ebf4) fc None m1 (seg_rom asegs))).
  { clear MU WM MI STK ZSH FRL GA GD ZS OUT ROOM BZS BOUT MUf GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY0.
    clear hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4.
    intros m1 v10 v12 W1. pose proof W1 as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM). unfold FRMS, stoA_slots, stoA_saved in FRL; cbn [app] in FRL.
    pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT.
    unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS.
    pose proof ST as ST1. open_DSTAGs ST. open_A GA.
    assert (EBS : ds_block_start (hw_st X2) = ds_block_start X2) by (unfold hw_st; destruct (_ <? _); reflexivity).
    assert (ESS : ds_strstart (hw_st X2) = ds_strstart X2) by (unfold hw_st; destruct (_ <? _); reflexivity).
    assert (EST : ds_strm (hw_st X2) = ds_strm X2) by (unfold hw_st; destruct (_ <? _); reflexivity).
    rewrite EBS, ESS in GA. rewrite EST in ZS.
    zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
    { (* lz = 0 (       ): li a0,3; add a1,s10,16; srl; add; lb (bi_used's shadow); beqz -> EPIBU        ; li a2,8;
         sw a2,0(a1) (bi_used = 8, into the D group's junk word h3); j EPI *)
      open_D GD. pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m1) as MUf1. unfold slow_W in MU.
      zstep. zstep. zstep. zstep. zstep. slT. zstep. zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        destruct (fine_passiveD (ALLOC := ALLOC) L inp rest0 lo sp SPH LAY BEL IO _ m1 mm _ _ _ _ _ MUf1
                    ltac:(pose proof (lag_Ss _ _ _ _ _ LAY) as Q1; unfold apart in Q1; cbn [disjoint_from]; lia)
                    ltac:(pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as Q3; pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as Q2; unfold apart in Q2; cbn [disjoint_from]; lia)
                    (unbox _ BZS) (unbox _ BOUT) ROOM) as [ZS2 OUT2]
      end.
      tr_groupsAGs MUf1.
      apply evt_done. eexists. split; [| left; split; [lia| do 27 eexists; reflexivity]].
      split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [exact ZSH|]. split; [unfold FRMS, stoA_slots, stoA_saved; cbn [app]; exact FRL|].
      split.
      { rewrite <- EBS, <- ESS in GA.
        constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA| exact GB| exact GC
                     | exists hD0, hD1, hD2; eexists; exists hD4; unfold dsD_cells; dsred; eapply rw_cells_sim; [exact GD| cells_sim_tac]
                     | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS| exact LAY0| assumption| assumption]. }
      split; [exact ZS2|]. split; [exact OUT2| exact ROOM]. }
    (* or a0,s4,4; li a2,4; beq -> FILL *)
    zstep. zstep. zstep.
    assert (EOR : bv_eqb (wz (Z.lor flush 4)) (wz 4) = ((flush =? 0) || (flush =? 4))%bool).
    { assert (FC : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
      destruct FC as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity. }
    rewrite EOR. clear EOR. replace (wz lz) with (wz 1) by (f_equal; lia).
    destruct (Z.eqb_spec flush 0) as [F0|F0]; [| destruct (Z.eqb_spec flush 4) as [F4|F4]]; cbn [orb]; cbv iota.
    1,2: apply evt_done; exists m1; split; [exact W1|]; right; right; split; [lia|]; split; [intros (H1 & H2 & _); lia| do 18 eexists; reflexivity].
    zstep. sl. zstep. zstep. ck3. sl. zs.
    zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
    {   apply evt_done. exists m1. split; [exact W1|]. right; right. split; [lia|]. split; [intros (_ & _ & H3 & _); lia| do 18 eexists; reflexivity]. }
    zstep. zstep. sl. zstep. zs.
    zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    {   apply evt_done. exists m1. split; [exact W1|]. right; right. split; [lia|]. split; [intros (_ & _ & _ & H4); lia| do 18 eexists; reflexivity]. }
    zstep. zstep. apply evt_done. exists m1. split; [exact W1|]. right; left. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. do 27 eexists. reflexivity. }
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  -
    apply (TAIL m). unfold hw_st. replace (ds_high_water X2 <? ds_strstart X2) with false by (symmetry; apply Z.ltb_ge; lia). exact W.
  -
    zstep. sl. zs.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      destruct (fine_passiveD (ALLOC := ALLOC) L inp rest0 lo sp SPH LAY BEL IO _ m mm _ _ _ _ _ MUf
                  ltac:(pose proof (lag_Ss _ _ _ _ _ LAY) as Q1; unfold apart in Q1; cbn [disjoint_from]; lia)
                  ltac:(pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as Q3; pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as Q2; unfold apart in Q2; cbn [disjoint_from]; lia)
                  (unbox _ BZS) (unbox _ BOUT) ROOM) as [ZS2 OUT2]
    end.
    tr_groupsAGs MUf.
    apply (TAIL _ _ _). unfold hw_st. replace (ds_high_water X2 <? ds_strstart X2) with true by (symmetry; apply Z.ltb_lt; lia).
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [exact ZSH|]. split; [unfold FRMS, stoA_slots, stoA_saved; cbn [app]; exact FRL|].
    split.
    { constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; exact GA| exact GB| exact GC| exists hD0, hD1, hD2, hD3, hD4; unfold dsD_cells; dsred; close_cells GD
                   | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS| exact LAY0| assumption| assumption]. }
    split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM].
Qed.
End US.

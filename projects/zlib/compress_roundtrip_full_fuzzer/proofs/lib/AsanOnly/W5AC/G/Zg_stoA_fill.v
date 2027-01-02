(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_stoA_fill.v md5                                  *)
(* w5a-carry (            ): A/Zg_stoA_fill.v, source md5                                  *)
(* ASan 1.4 re-walk (mmap-port           ): frame sp-320 (j168 j192 j200); FILL        , memcpy            , MC7_RA        , FILLJ        ;
   s1 = s+96, s2 = gsh(s+5952), s5 = s+5952, s10 = s+5928 (matches), s11 = s; the 5-list D group. *)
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
Section FL.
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
Lemma F_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRMS, stoA_slots, stoA_saved in FRL; cbn [app] in FRL.

(* 1.4 (MC7_RA         .. FILLJ        ): matches via s10 (s+5928), then insert at s10+4; have (s4) += w_size. *)
Lemma stoA_slideB : forall (Y : deflate_state) (have : Z) (x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x22 x24 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : fcsr0) (me2 : mem) (j168 j192 j200 : word) (h1 h2 h3 h4 h5 d0 d1 d2 d3 d4 : list byte),
  let mv := (if ds_matches Y <? 2 then ds_matches Y + 1 else ds_matches Y) in
  let iv := (if ds_strstart Y <? ds_insert Y then ds_strstart Y else ds_insert Y) in
  ds_w_size Y = wsG -> 0 <= ds_strstart Y <= wsG -> 0 <= ds_insert Y <= wsG -> 0 <= ds_matches Y < 2^31 -> 0 <= have <= wsG ->
  mem_inv asegs me2 ->
  (forall m', munch [(dl_As L + 5881, dl_As L + 5968)] me2 m' -> wmono asegs me2 m' -> ART RT Σ m') ->
  rw_cells asegs me2 (sp + -320) (FRMS L wsG hsG lbG flush used0 ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j168 j192 j200) ->
  rw_cells asegs me2 (dl_As L) (dsA_cells L Y h1 h2 h3 h4 h5) ->
  rw_cells asegs me2 (dl_As L + 5881) (dsD_cells L Y d0 d1 d2 d3 d4) ->
  evt asegs (fun ms => exists (m3 : mem) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
      ms = MS (mkR y1 (wz (sp + -320)) gp tp y5 y6 y7 x8 (wz (dl_As L + 96)) y10 y11 y12 y13 y14 y15 y16 y17 (wz (gsh (dl_As L + 5952))) x19 (wz (have + wsG))
                   (wz (dl_As L + 5952)) x22 (wz (gsh (dl_As L))) x24 (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) y28 y29 y30 y31) F (wz STA_FILLJ) fc None m3 (seg_rom asegs)
      /\ munch [(dl_As L + 5881, dl_As L + 5968)] me2 m3 /\ wmono asegs me2 m3 /\ mem_inv asegs m3
      /\ rw_cells asegs m3 (sp + -320) (FRMS L wsG hsG lbG flush used0 ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j168 j192 j200)
      /\ rw_cells asegs m3 (dl_As L) (dsA_cells L Y h1 h2 h3 h4 h5)
      /\ rw_cells asegs m3 (dl_As L + 5881) (dsD_cells L (set_insert (set_matches Y mv) iv) d0 d1 d2 d3 d4))
    (MS (mkR (wz STA_MC7_RA) (wz (sp + -320)) gp tp x5 x6 x7 x8 (wz (dl_As L + 96)) x10 x11 x12 x13 x14 x15 x16 x17 (wz (gsh (dl_As L + 5952))) x19 (wz have)
             (wz (dl_As L + 5952)) x22 (wz (gsh (dl_As L))) x24 (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) x28 x29 x30 x31) F (wz STA_MC7_RA) fc None me2 (seg_rom asegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros until d4. intros mv iv WS RSS RINS RMAT RHV MI AM2 FRL GA GD. unfold STA_MC7_RA, STA_FILLJ, FRMS, stoA_slots, stoA_saved in *. cbn [app] in FRL.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof F_INs as INs.
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] me2) as MU. pose proof (wmono_refl asegs me2) as WM.
  unfold dsA_cells in GA. unfold dsD_cells in GD. rewrite WS in GA.
  zhide.

  (* srl a0,s10,3; add; lb a1; bnez; lw a1,0(s10); li a2,1; bltu a2,a1 ->        ; lb; bnez; add a1,1; sw a1,0(s10) *)
  zstep. zstep. zstep. sl.
  zs. zstep.
  zstep. if_cases Km; zify_cond Km; rewrite ?unsigned_lit in Km by lia.
  2: zstep; sl; zstep; zs.
  (* ld a0,48(sp); lb (w_size's shadow); bnez; add a0,s10,4; srl; add; lb a3 (insert's shadow); lw a2,80(s11) (w_size); bnez *)
  all: zstep; zstep; sl.
  all: zstep; zstep; zstep; zstep; zs; sl.
  all: zstep; zstep; zs; sl.
  all: zstep; zs; zs; replace (wz (wsG + have)) with (wz (have + wsG)) by (f_equal; lia).
  all: zstep; if_cases Ki; zify_cond Ki; rewrite ?unsigned_lit in Ki by lia.
  2,4: zstep; sl; zs.
  all: apply evt_done; do 17 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [exact FRL|]; split; [unfold dsA_cells; rewrite WS; exact GA|];
       subst mv iv;
       repeat (match goal with |- context [if ?c then _ else _] =>
                 first [replace c with true by (symmetry; apply Z.ltb_lt; lia) | replace c with false by (symmetry; apply Z.ltb_ge; lia)]; cbv iota end);
       unfold dsD_cells; dsred; close_cells GD.
Qed.

(* 1.4 (FILL         .. FILLJ         or the memcpy            ): have = window_size - strstart (s4); slide when
   have < avail_in and block_start >= w_size: block_start -= w_size (slot 176), strstart -= w_size (slot 152),
   memcpy(window, window + w_size, strstart) with the window read through s11 + 96 (its shadow through s1 = s+96). *)
Lemma stoA_fillA : forall (mb : mem) (X : deflate_state) (x1 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x19 x20 x22 x24 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X m j168 j192 j200 zp1 zp2 zp3 zresv ->
  ds_w_size X = wsG -> ds_window_size X = (2 * wsG) -> 0 <= ds_block_start X <= ds_strstart X -> ds_strstart X <= (2 * wsG) ->
  0 <= cs_avail_in (ds_strm X) < 2^31 ->
  let have := ds_window_size X - ds_strstart X in
  let SC := ((have <? cs_avail_in (ds_strm X)) && (ds_w_size X <=? ds_block_start X))%bool in
  let X1 := set_block_start (set_strstart X (ds_strstart X - wsG)) (ds_block_start X - wsG) in
  evt asegs (fun ms => exists (m' : mem),
      (SC = false /\ WI mb X m' j168 j192 j200 zp1 zp2 zp3 zresv
        /\ exists (y10 y12 y13 : word),
             ms = MS (mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 x8 (wz (dl_As L + 96)) y10 (wz (ds_strstart X)) y12 y13 x14 x15 x16 x17 (wz (gsh (dl_As L + 5952))) x19 (wz have)
                          (wz (dl_As L + 5952)) x22 (wz (gsh (dl_As L))) x24 (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) x28 x29 x30 x31) F (wz STA_FILLJ) fc None m' (seg_rom asegs))
   \/ (SC = true /\ WI mb X1 m' j168 j192 j200 zp1 zp2 zp3 zresv
        /\ exists (y13 : word),
             ms = MS (mkR (wz STA_MC7_RA) (wz (sp + -320)) gp tp x5 x6 x7 x8 (wz (dl_As L + 96)) (wz (dl_Aw L)) (wz (dl_Aw L + wsG)) (wz (ds_strstart X - wsG)) y13
                          x14 x15 x16 x17 (wz (gsh (dl_As L + 5952))) x19 (wz have) (wz (dl_As L + 5952)) x22 (wz (gsh (dl_As L))) x24 (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) x28 x29 x30 x31)
                     F (wz e_asan_memcpy) fc None m' (seg_rom asegs)))
    (MS (mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 x8 (wz (dl_As L + 96)) x10 (wz (ds_strstart X)) x12 x13 x14 x15 x16 x17 (wz (gsh (dl_As L + 5952))) x19 x20
             (wz (dl_As L + 5952)) x22 (wz (gsh (dl_As L))) x24 (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) x28 x29 x30 x31) F (wz STA_FILL) fc None m (seg_rom asegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros until zresv. intros AM W WS WSZ RBS RSS RAI. cbv zeta. winv_intro W. unfold STA_FILL, STA_FILLJ, STA_MC7_RA, e_asan_memcpy in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof F_INs as INs.
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. unfold apart, sh_apart in Qzs, QSs.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf.
  pose proof W as W0.
  open_DSTAGs ST. open_A GA.

  zstep. ck3. sl.
  zstep. sl.
  zstep. zstep. ck3. rd_lo4 GA 104%nat. zs. sl.
  zs. zs.
  zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  {
    apply evt_done. exists m. left. split; [apply Bool.andb_false_iff; left; apply Z.ltb_ge; lia|]. split; [exact W0|]. do 3 eexists; reflexivity. }
  zstep. zstep. sl.
  zstep. zstep. zstep. zs. sl.
  zstep. zs. rewrite WS.
  zstep. if_cases K2; unfold bv_eqb, bv_ltu, bv_lts, bv_leu in K2; rewrite ?signed_wz, ?unsigned_lit in K2 by lia; bool2prop K2.
  {
    apply evt_done. exists m. left. split; [apply Bool.andb_false_iff; right; apply Z.leb_gt; lia|]. split; [exact W0|]. do 3 eexists; reflexivity. }

  clear W0. pose proof (P.Z_slow_kit.box _ ZSH) as BZSH.
  zstep. zstep. sl.
  clear ZS ZSH OUT.
  zstep. zstep. zs.
  zstep. zstep. sl.
  zs.
  (* 1.4: srl a0,s1,3 (the window pointer's shadow, s1 = s+96; 1.3.1 loaded it from a slot first); ld a3,152(sp); sw a1 (strstart); add; lbu; bnez *)
  zstep. zstep. zs. zstep. zstep. sl.
  zs. zstep. zstep. zstep. rewrite (Z.mod_small (ds_strstart X - wsG)) by lia. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    destruct (fine_passiveD (ALLOC := ALLOC) L inp rest0 lo sp SPH LAY BEL IO _ m mm _ _ _ _ _ MUf
                ltac:(pose proof (lag_Ss _ _ _ _ _ LAY) as Q1; unfold apart in Q1; cbn [disjoint_from]; lia)
                ltac:(pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as Q3; pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as Q2; unfold apart in Q2; cbn [disjoint_from]; lia)
                (unbox _ BZS) (unbox _ BOUT) ROOM) as [ZS2 OUT2];
    assert (ZSH2 : zsh asegs mm (dl_S L) 14) by (apply (zsh_munch asegs _ m mm (dl_S L) 14 (unbox _ BZSH) MUf); cbn [disjoint_from]; lia)
  end.
  tr_groupsAGs MUf.
  apply evt_done. eexists. right. split; [apply Bool.andb_true_iff; split; [apply Z.ltb_lt; lia| apply Z.leb_le; lia]|].
  split; [| eexists; reflexivity].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [exact ZSH2|]. split; [exact FRL|].
  split.
  { constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD
                 | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS| exact LAY0| assumption| assumption]. }
  split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM].
Qed.
End FL.

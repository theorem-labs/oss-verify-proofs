(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/Zg_fwA_readW2.v md5                                 ; global table               (23 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_fwA_readW2.v md5                                  *)
(* w5a-carry (            ): A/Zg_fwA_readW2.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require asan_agrees.P.Z_defl_iface asan_agrees.P.Z_fw_model asan_agrees.P.Z_fw_read asan_agrees.P.Z_adler32 asan_agrees.P.Z_dkit asan_agrees.P.Zg_fw_model plain_halts.P.Zg_sto_model asan_agrees.P.Zg_sto_rdo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface ZChecksum DeflateState DeflateLz FillWinModel DeflateSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_fwA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_fwA_w0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_fwA_read.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zg_adler32_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.GzCrcA.CrcA_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.GzCrcA.CrcA_wrap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (        applier): winner W5AR/A/ZG_dioG.v *)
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac sp_c1 :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : ~ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         end.
Local Ltac sp_c2 :=
  repeat match goal with
         | H : _ <> _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : _ = _ \/ _ |- _ => clear H
         | H : _ \/ _ = _ |- _ => clear H
         end.
Local Ltac Lia.lia ::=
  first [ solve [ sp_c1; Zify.zify; xlia Lia.zchecker ]
        | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
        | Zify.zify; xlia Lia.zchecker ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.tlia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_clear_big;
  first [ solve [ sp_c1; Zify.zify; xlia Lia.zchecker ]
        | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
        | Zify.zify; xlia Lia.zchecker
        | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_unhide;
          first [ solve [ sp_c1; Zify.zify; xlia Lia.zchecker ]
                | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
                | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.zify_prune_neg; Zify.zify; xlia Lia.zchecker
                | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.zify_prune_plain; Zify.zify; xlia Lia.zchecker
                | Zify.zify; xlia Lia.zchecker ] ].
Local Ltac shz_sc ::=
  first [ reflexivity
        | solve [ sp_c1; Zify.zify; xlia Lia.zchecker ]
        | solve [ geo_facts; sp_c1; Zify.zify; xlia Lia.zchecker ] ].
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
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haI L wsG hsG lbG (zlength inp) nout lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis FW : fw_wf wsG hsG X.
Hypothesis AI31 : cs_avail_in (ds_strm X) < 2^31.

Lemma RG_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma RG_INw : In (dl_Aw L, (2 * wsG)) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.

(* cure (mmap-port): Zg_fwA_read split by lemma; this part holds r2g_w2 *)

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
      /\ munch (fw_W L wsG hsG lbG lo sp) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m' /\ stk asegs m' lo (sp + -320)
      /\ DSTAGs haI asegs m' L (set_window X w') wsG hsG lbG /\ rw_cells asegs m' (sp + -320) FRM
      /\ rw_cells asegs m' S (zs_call_cells haI L (P.Zg_fw_model.rbn_strm X l n) zp1 zp2 zp3 zresv) /\ zsh asegs m' S 14.

Lemma fwA_rcntg : forall (u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u21 u28 u29 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 mA : mem) (zp1 zp2 zp3 : list byte) (zresv : word)
    (w' : arr) (l : list Z) (n : Z),
  rw_cells asegs mA S
    [C8 (wz (dl_NI L + cs_next_in (ds_strm X))); C4 (wz (cs_avail_in (ds_strm X) - n)); CB 4 zp1; C8 (wz (cs_total_in (ds_strm X)));
     C8 (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X))))); C4 (wz (cs_avail_out (ds_strm X))); CB 4 zp2; C8 (wz (cs_total_out (ds_strm X)));
     C8 (wz (msg_ptr haI (cs_msg (ds_strm X)))); C8 (wz (dl_As L)); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0);
     C4 (wz (cs_data_type (ds_strm X))); CB 4 zp3; C8 (wz (P.Zg_fw_model.rbn_adler X l)); C8 zresv] ->
  rw_cells asegs mA (sp + -320) FRM -> zsh asegs mA S 14 -> DSTAGs haI asegs mA L (set_window X w') wsG hsG lbG ->
  munch (fw_W L wsG hsG lbG lo sp) m0 mA -> wmono asegs m0 mA -> mem_inv asegs mA -> stk asegs mA lo (sp + -320) -> 0 <= n < 2^32 ->
  evt asegs (r2postg F fc m0 w' l n zp1 zp2 zp3 zresv)
    (MS (mkR (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) (wz (sp + -320)) gp tp u5 u6 u7 (wz (dl_Aw L + ds_strstart X + ds_lookahead X)) (wz (dl_As L + 180))
             u10 u11 u12 u13 u14 u15 u16 u17 (wz SHB) (wz n) (wz (dl_As L + 5932)) u21 (wz S) (wz (dl_As L + 172)) (wz n) (wz (Z.shiftr S 3 + SHB))
             (wz (dl_As L + 88)) (wz (dl_As L + 128)) u28 u29 (wz (dl_As L + 120)) (wz (dl_As L + 112)))
        F (wz FW_RCNT) fc None mA (seg_rom asegs)).
Proof using LO LOS SPH LAY BEL IO FW GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until n. intros ZS FRL ZSH ST MU WM MI STK Rn. unfold r2postg, FW_RCNT, FW_TAIL, fwR, fwA_slots, fwA_saved in *. cbn [app] in FRL |- *. subst S FRM.
  destruct FW as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti Wwr Wad1 _ _ Wpb Whb _].
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'. pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEP1. pose proof (lag_zs _ _ _ _ _ LAY) as SEP4. pose proof (lag_Sw _ _ _ _ _ LAY) as SEP2. pose proof (lag_zw _ _ _ _ _ LAY) as SEP5. pose proof (lag_zS _ _ _ _ _ LAY) as SEP9.
  pose proof (iog_is0 _ _ _ _ _ _ _ _ _ IO) as SEPis. pose proof (iog_iw0 _ _ _ _ _ _ _ _ _ IO) as SEPiw. pose proof (iog_iS0 _ _ _ _ _ _ _ _ _ IO) as SEPiS.
  unfold apart, sh_apart in SEP1, SEP4, SEP2, SEP5, SEP9, SEPis, SEPiw, SEPiS.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold fw_W in MU |- *.
  pose proof ST as ST0. clear ST.
  pose proof (munch_refl [(dl_S L, dl_S L + 112)] mA) as MUf.

  zstep. zstep. if_false. zstep. zstep. zstep.

  zstep. zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (ST1 : DSTAGs haI asegs mm L (set_window X w') wsG hsG lbG)
      by (apply (DSTAGs_agree haI asegs mA mm L _ ST0); eapply (ag_blocksAGs_munch haI); [exact LAY| exact MUf| ..];
          pose proof (lag_Sb _ _ _ _ _ LAY) as SEPb; pose proof (lag_Sp _ _ _ _ _ LAY) as SEPp; pose proof (lag_Sh _ _ _ _ _ LAY) as SEPh;
          unfold apart in SEPb, SEPp, SEPh; cbn [disjoint_from]; lia) end.
  apply evt_done. do 19 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK|]. split; [exact ST1|]. split; [exact FRL|]. split; [| exact ZSH].
  clear SEP1 SEP4 SEP2 SEP5 SEP9 SEPis SEPiw SEPiS. rewrite rbn_cellsA. close_cells ZS.
Qed.
Hypothesis ADL : adler32_specA.

Local Ltac lia0 := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ].
Lemma r2g_w2 : ds_wrap X = 2 -> forall (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word)
    (w' : arr) (l : list Z) (n : Z),
  (forall m', munch (fw_W L wsG hsG lbG lo sp) m m' -> wmono asegs m m' -> ART RT Σ m') -> mem_inv asegs m -> stk asegs m lo (sp + -320) ->
  DSTAGs haI asegs m L (set_window X w') wsG hsG lbG -> rw_cells asegs m (sp + -320) FRM ->
  rw_cells asegs m S (zs_call_cells haI L (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - n)) zp1 zp2 zp3 zresv) -> zsh asegs m S 14 ->
  0 < n <= cs_avail_in (ds_strm X) -> ds_strstart X + ds_lookahead X + n <= (2 * wsG) ->
  length l = Z.to_nat n -> Forall (fun b => 0 <= b < 256) l ->
  bytes_at asegs m (dl_Aw L + ds_strstart X + ds_lookahead X) (zb8 l) -> acc asegs m (dl_Aw L + ds_strstart X + ds_lookahead X) n ->
  evt asegs (r2postg F fc m w' l n zp1 zp2 zp3 zresv)
    (MS (mkR (wz FW_READ_RA) (wz (sp + -320)) gp tp x5 x6 x7 (wz (dl_Aw L + ds_strstart X + ds_lookahead X)) (wz (dl_As L + 180))
             (wz (dl_Aw L + ds_strstart X + ds_lookahead X)) x11 x12 x13 x14 x15 x16 x17
             (wz SHB) (wz n) (wz (dl_As L + 5932)) (wz 2) (wz S) (wz (dl_As L + 172)) (wz n) (wz (Z.shiftr S 3 + SHB))
             (wz (dl_As L + 88)) (wz (dl_As L + 128)) x28 x29 x30 x31)
        F (wz FW_READ_RA) fc None m (seg_rom asegs)).
Proof using AF ADL LO LOS SPH LAY BEL IO LOW LV FW AI31 GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros HW.
  intros until n. intros AM MI STK ST FRL ZS ZSH Rn DL Ll Bl BY ACC. unfold S, FRM in *. unfold FW_READ_RA, fwA_slots, fwA_saved in *. cbn [app] in FRL |- *.
  pose proof FW as FW0. destruct FW as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti Wwr Wad1 Wad2 _ Wpb Whb _].
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'. pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEP1. pose proof (lag_zs _ _ _ _ _ LAY) as SEP4. pose proof (lag_Sw _ _ _ _ _ LAY) as SEP2. pose proof (lag_zw _ _ _ _ _ LAY) as SEP5. pose proof (lag_zS _ _ _ _ _ LAY) as SEP9.
  pose proof (iog_is0 _ _ _ _ _ _ _ _ _ IO) as SEPis. pose proof (iog_iw0 _ _ _ _ _ _ _ _ _ IO) as SEPiw. pose proof (iog_iS0 _ _ _ _ _ _ _ _ _ IO) as SEPiS.
  unfold apart, sh_apart in SEP1, SEP4, SEP2, SEP5, SEP9, SEPis, SEPiw, SEPiS.
  pose proof (shad_range (dl_S L) ltac:(lia0)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RG_INs as INs. pose proof RG_INw as INw.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia0).
  assert (LBZ : Z.of_nat (length (zb8 l)) = n) by (rewrite zb8_length, Ll; lia0).
  pose proof (munch_refl (fw_W L wsG hsG lbG lo sp) m) as MU. pose proof (wmono_refl asegs m) as WM. unfold fw_W in MU, AM |- *.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. dsred_in ZS.
  pose proof ST as ST0. open_DSTAGs ST. open_A GA. dsred_in GA.
  pose proof (munch_refl [(lo, sp + -320); (dl_S L, dl_S L + 112)] m) as MUf.

  zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep. if_false. zs. zstep. zstep. zstep.
  zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia0.
  - (* gzio c2 (gz-deflate-arms): read_buf's wrap-2 arm (       ): strm->adler = crc32(strm->adler, buf, len) *)
    assert (EU2 : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia0).
    zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. zstep.
    zstep.
    clear SEP1 SEP4 SEP2 SEP5 SEP9 SEPis SEPiw SEPiS. apply (id : _ -> id _) in MU.
    call (CrcA_wrap.crc32_specA RT AF Σ lo (cs_adler (ds_strm X)) (dl_Aw L + ds_strstart X + ds_lookahead X) (zb8 l)).
    1:{ assumption. } 1:{ apply (af_client_consts RT AF Σ). apply AM; assumption. } 1:{ apply AM; assumption. } 1:{ exact LOW. }
    1:{ rewrite EU2. exact STK. } 1:{ rewrite EU2. unfold CrcA_kit.ZA_CRC32_STACK. lia0. } 1:{ rewrite EU2. unfold USTACK_TOP. lia0. }
    1:{ apply Wad2. lia0. } 1:{ lia0. } 1:{ rewrite LBZ. lia0. } 1:{ rewrite LBZ. lia0. } 1:{ left. rewrite LBZ. lia0. }
    1:{ exact BY. } 1:{ rewrite LBZ. exact ACC. } 1:{ reflexivity. } 1:{ reflexivity. } 1:{ rewrite LBZ. reflexivity. }
    pose proof (lag_Ss _ _ _ _ _ LAY) as SEP1. pose proof (lag_zs _ _ _ _ _ LAY) as SEP4. pose proof (lag_Sw _ _ _ _ _ LAY) as SEP2. pose proof (lag_zw _ _ _ _ _ LAY) as SEP5. pose proof (lag_zS _ _ _ _ _ LAY) as SEP9. unfold apart, sh_apart in SEP1, SEP4, SEP2, SEP5, SEP9.
    unfold id in MU.
    lazymatch type of MUf with munch ?W2 _ ?mm =>
      apply (munch_trans _ m m mm) in MU;
        [| apply (munch_weaken W2 _ m mm); [| exact MUf]; unfold sub_fp; cbn [outside]; intros a0 (O1 & O2 & _);
           split; [clear - O1; lia | split; [exact O2 | exact I]]] end.
    rewrite ?EU2 in *.
    replace (map (fun b : byte => bv_unsigned b) (zb8 l)) with l by (symmetry; exact (P.Zg_sto_model.bZ_zb8 l Bl)).
    zstep. zstep. if_false. zs. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (ST2 : DSTAGs haI asegs mm L (set_window X w') wsG hsG lbG)
        by (apply (DSTAGs_agree haI asegs m mm L _ ST0); eapply (ag_blocksAGs_munch haI); [exact LAY| exact MUf| ..];
            pose proof (lag_Sb _ _ _ _ _ LAY) as SEPb; pose proof (lag_Sp _ _ _ _ _ LAY) as SEPp; pose proof (lag_Sh _ _ _ _ _ LAY) as SEPh;
            unfold apart in SEPb, SEPp, SEPh; cbn [disjoint_from]; lia) end.
    lazymatch goal with |- evt _ _ (MS _ ?F1 _ ?fc1 _ ?mm _) =>
      eapply (fwA_rcntg _ _ _ _ _ _ _ _ _ _ _ _ _ _ F1 fc1 m mm zp1 zp2 zp3 zresv w' l n);
      [| exact FRL| exact ZSH| exact ST2| exact MU| exact WM| assumption| assumption| lia0] end.
    unfold P.Zg_fw_model.rbn_adler. rewrite K2. cbn [Z.eqb Pos.eqb]. exact ZS.
  - exfalso; lia0.
Qed.
End RD.
Arguments r2postg : clear implicits.

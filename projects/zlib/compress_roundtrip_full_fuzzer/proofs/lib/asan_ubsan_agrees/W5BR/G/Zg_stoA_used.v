(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_stoA_used.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_stoA_used.v from live:BOBb/Zg_stoA_used.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_defl_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_defl_path.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dkit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_tr_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Zg_sto_head.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateBlk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Deflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.SendModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored7.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored8.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored9.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.Z_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.Zg_defl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.Zg_readbufA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.Zg_stoA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.Zg_stoA_head.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_tremit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.Z_slowA_pass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.Z_fwA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)









































(* w5b-carry P4: the RT text's asegs notation dropped *)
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac pg := match goal with |- ?g => idtac g end.
Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into id end.
Ltac gU := zstep; gdecide_false.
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

Lemma sl_fix_decB : forall s,
  sl_fix s = set_insert (set_matches s (if ds_matches s <? 2 then ds_matches s + 1 else ds_matches s))
                        (if ds_strstart s <? ds_insert s then ds_strstart s else ds_insert s).
Proof.
  intros s. unfold sl_fix. destruct (ds_matches s <? 2); dsred; destruct (ds_strstart s <? ds_insert s); destruct s; reflexivity.
Qed.

Section USED.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush ai0 : Z) (j0 : list byte) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : sto_ctxB RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := SINV RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me.
Let fbw : word := wz (bv_unsigned (r_sp r) + -240).
Variables (Σ : rts RT) (c : Z) (Q : machine_state -> Prop).

Variable lz : Z.

Lemma HGEOM : lo + 0x10180 <= bv_unsigned (r_sp r) /\ bv_unsigned (r_sp r) + 16 <= 2^47 /\ 0x7fff7f800000 <= lo.
Proof. pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (A1 & A2 & A3 & _). split; [exact A1| split; [exact A2| exact A3]]. Qed.

Local Ltac prep DI0 m' :=
  pose proof HGEOM as (LO & SPH & LOS);
  pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (_ & _ & _ & LAY & BEL & IO);
  assert (EU : bv_unsigned (wz (bv_unsigned (r_sp r) + -240)) = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia);
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM); unfold stoB_spills, deflA_saved in FR; cbv zeta in FR; cbn [app] in FR;
  pose proof ENV as ENV0; destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB];
  pose proof (dlayAG_ranges haR L _ _ _ LAY) as ((Rs0 & Rs16 & Rs1) & (Rw0 & _ & Rw1) & (Rp0 & _ & Rp1) & (Rh0 & _ & Rh1) & (Rb0 & _ & Rb1) & (RS0 & RS8 & RS1 & RSt)); cbn [di_top haR] in RSt;
  pose proof BEL as BEL'; below_openAG BEL'; pose proof IO as IO'; io_openAG IO'; unfold zlength in *;
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia); assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia);
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR; pose proof (shad_range (dl_As L) ltac:(lia)) as SRA; unfold SHB, K_HIGH_SHADOW_hi in SR, SRA;
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs; pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs; pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS; unfold apart, sh_apart in SEPSs, SEPzs, SEPzS;
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity);
  assert (INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ)) by (apply LVf; do 3 right; left; reflexivity);
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m') as MU; unfold deflA_W, slow_W in MU; pose proof (wmono_refl bosegs m') as WM;
  pose proof (sinv_AM RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c _ m' DI0) as AM; unfold deflA_W, slow_W in AM;
  pose proof DR as [ZS ST]; open_zs ZS; cbn [msg_ptr di_zcalloc di_zcfree haR] in ZS; unfold RZA_ZALLOC_AR, RZA_ZFREE_AR, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry in ZS;
  pose proof ST as ST0.

Definition KLASTT (Y : deflate_state) : Prop := forall x1 x10 x11 x12 x13 x18 x22 x25 x26 x27,
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_LASTT Σ c Q x1 x10 x11 x12 x13 x18 (wz lz) x27 x22 x25 x26 (wz (dl_As L + 5928)) Y.
Definition KUEND (Y : deflate_state) : Prop := forall x1 x10 x11 x12 x13 x18 x22 x25 x26 x27,
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_UEND Σ c Q x1 x10 x11 x12 x13 x18 (wz lz) x27 x22 x25 x26 (wz (dl_As L + 5928)) Y.

Section UEND.
Variable Y : deflate_state.
Hypothesis RSTR : 0 <= ds_strstart Y < 2^32.
Hypothesis KL2 : KLASTT (set_block_start Y (ds_strstart Y)).
Lemma stoB_uend : KUEND Y.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  unfold KUEND. intros. unfold KG. intros F fc. intros until m'. intros DI0. prep DI0 m'. open_DSTAGs ST. open_A GA. clear LAY0 || idtac.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m') as MUf.
  unfold dout in DOUT. pose proof (P.Z_slow_kit.box _ DOUT) as BOUT. clear DOUT.
  unfold STB_UEND. unfold KLASTT, KG in KL2.
  zstep. zstep. sl. zstep. sl. zstep. zs. zs. name_mem mB.
  eapply KL2.
  apply (sinv_silent RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c Y m' mB _ DI0 MU WM); [assumption| exact STK| exact ZSH| | | | exact FR].
  - clear - GRw GRh GRl GRwa GRha GRla ZS ST0 GA MUf LAY SEPSs Rs0 Rs1 RS0 RS1 RSTR. split.
    + exists zp1, zp2, zp3, zresv. unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haR]. unfold RZA_ZALLOC_AR, RZA_ZFREE_AR, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry. dsred.
      first [exact ZS | eapply dzs_munch_cells; [exact ZS| exact MUf| cbn [disjoint_from]; lia] | close_cells ZS].
    + destruct ST0 as [_ GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS _]. tr_groupsAGs MUf.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD
                   | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | unfold dwinGs; dsred; exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY| assumption| assumption].
  - pose proof (unbox _ BOUT) as DOUT. clear - GRw GRh GRl GRwa GRha GRla DOUT MUf IO LO SPH ROOM. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as S1. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as S2. pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as S3. unfold apart in S1, S2.
    unfold dout. dsred. apply (u8arr_agree bosegs m' mB _ _ DOUT). rewrite (outv_length rest0 _ (unbox _ ROOM)).
    apply (agree_iv_of_munch _ m' mB _ _ MUf); [lia| lia| cbn [disjoint_from]; lia].
  - clear - GRw GRh GRl GRwa GRha GRla ROOM. dsred. exact ROOM.
Qed.
End UEND.

Section SUPP2.

Variable Ws : deflate_state.
Hypothesis WSs : ds_w_size Ws = wsG.
Hypothesis KU : KUEND (set_insert (set_strstart Ws wsG) wsG).

Lemma stoB_supp2 : forall x1 x10 x11 x12 x13 x18 x21 x22 x25 x26 x27,
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_MCS_RA Σ c Q x1 x10 x11 x12 x13 x18 (wz lz) x21 x22 x25 x26 x27 Ws.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros. unfold KG. intros F fc. intros until m'. intros DI0. prep DI0 m'. open_DSTAGs ST. open_A GA. open_D GD. clear LAY0 || idtac.
  rewrite WSs in GA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m') as MUf.
  unfold dout in DOUT. pose proof (P.Z_slow_kit.box _ DOUT) as BOUT. clear DOUT.
  unfold STB_MCS_RA. unfold KUEND, KG in KU.
  zstep. zstep. zstep. sl. zstep. zstep. zstep. zs. sl. zs.
  zstep. ck3. sl. zs. name_mem mB.
  eapply KU.
  apply (sinv_silent RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c Ws m' mB _ DI0 MU WM); [assumption| exact STK| exact ZSH| | | | exact FR].
  - clear - GRw GRh GRl GRwa GRha GRla ZS ST0 GA GD MUf LAY SEPSs Rs0 Rs1 RS0 RS1 WSs. split.
    + exists zp1, zp2, zp3, zresv. unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haR]. unfold RZA_ZALLOC_AR, RZA_ZFREE_AR, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry. dsred.
      first [exact ZS | eapply dzs_munch_cells; [exact ZS| exact MUf| cbn [disjoint_from]; lia] | close_cells ZS].
    + destruct ST0 as [_ GB GC _ Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS _]. tr_groupsAGs MUf.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; rewrite WSs; close_cells GA| exact GB| exact GC
                   | exists hD0, hD1, hD2, hD3, hD4; unfold dsD_cells; dsred; close_cells GD
                   | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | unfold dwinGs; dsred; exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY| assumption| assumption].
  - pose proof (unbox _ BOUT) as DOUT. clear - GRw GRh GRl GRwa GRha GRla DOUT MUf IO LO SPH ROOM. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as S1. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as S2. pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as S3. unfold apart in S1, S2.
    unfold dout. dsred. apply (u8arr_agree bosegs m' mB _ _ DOUT). rewrite (outv_length rest0 _ (unbox _ ROOM)).
    apply (agree_iv_of_munch _ m' mB _ _ MUf); [lia| lia| cbn [disjoint_from]; lia].
  - clear - GRw GRh GRl GRwa GRha GRla ROOM. dsred. exact ROOM.
Qed.
End SUPP2.

Section WUPD.
Variable XL : deflate_state.
Let used := ai0 - cs_avail_in (ds_strm XL).

Definition KAPP (W : deflate_state) : Prop := forall x1 x10 x11 x12 x13 x22 x25 x26 x27,
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_APP Σ c Q x1 x10 x11 x12 x13 (wz used) (wz lz) (wz used) x22 x25 x26 x27 W.
Definition KMCS : Prop := forall x13 x22 x25 x26 x27,
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me e_asan_memcpy Σ c Q (wz STB_MCS_RA) (wz (dl_Aw L)) (wz (dl_NI L + (cs_next_in (ds_strm XL) - wsG))) (wz wsG) x13
     (wz used) (wz lz) x27 x22 x25 x26 (wz (dl_As L + 5928)) (set_matches XL 2).
Definition KMCL : Prop := forall x13 x22 x25 x26 x27,
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me e_asan_memcpy Σ c Q (wz STB_MCL_RA) (wz (dl_Aw L)) (wz (dl_Aw L + wsG)) (wz (ds_strstart XL - wsG)) x13
     (wz used) (wz lz) (wz used) x22 x25 x26 x27 (set_strstart XL (ds_strstart XL - wsG)).
Definition KMCA (W : deflate_state) : Prop := forall x13 x22 x25 x26 x27,
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me e_asan_memcpy Σ c Q (wz STB_MCA_RA) (wz (dl_Aw L + ds_strstart W)) (wz (dl_NI L + (cs_next_in (ds_strm W) - used))) (wz used) x13
     (wz used) (wz lz) (wz used) x22 x25 x26 x27 W.

Section BRK.
Hypothesis HVL : so_inv XL.
Hypothesis WS : ds_w_size XL = wsG.
Hypothesis RAI0 : 0 <= ai0 < 2^31.
Hypothesis RAIL : 0 <= cs_avail_in (ds_strm XL) <= ai0.
Hypothesis RUNI : used <= cs_next_in (ds_strm XL).
Hypothesis RNIL : cs_next_in (ds_strm XL) <= Z.of_nat (length inp).
Hypothesis K0 : used = 0 -> KLASTT XL.
Hypothesis KS : wsG <= used -> KMCS.
Hypothesis KL : 0 < used < wsG -> ds_window_size XL - ds_strstart XL <= used -> KMCL.
Hypothesis KA : 0 < used < wsG -> used < ds_window_size XL - ds_strstart XL -> KAPP XL.

Lemma stoB_used : forall x1 x10 x11 x12 x13 x18 x21 x22 x25 x26 x27,
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_BREAK Σ c Q x1 x10 x11 x12 x13 x18 (wz lz) x21 x22 x25 x26 x27 XL.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros. unfold KG. intros F fc. intros until m'. intros DI0. prep DI0 m'. open_DSTAGs ST. open_A GA. open_D GD. clear LAY0 || idtac.
  pose proof (vi_str _ HVL) as Vstr. pose proof (vi_bs _ HVL) as Vbs. pose proof (vi_wsz _ HVL) as Vwsz. pose proof (vi_ins _ HVL) as Vins.
  pose proof (vi_mat _ HVL) as Vmat. pose proof (vi_ni _ HVL) as Vni. rewrite WS in Vstr, Vwsz, Vins.
  assert (Eused : used = ai0 - cs_avail_in (ds_strm XL)) by reflexivity.
  assert (RU : 0 <= used < 2^31) by (rewrite Eused; lia).
  rewrite WS, Vwsz in GA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m') as MUf.
  unfold dout in DOUT. pose proof (P.Z_slow_kit.box _ DOUT) as BOUT. clear DOUT.
  unfold STB_BREAK.

  zstep. sl. zs. gF. zstep. al8 (dl_S L). gF.
  zstep. ck3. sl. zs. zstep. zstep.
  zstep. if_cases Kz; zify_cond Kz; rewrite ?unsigned_lit in Kz by lia.
  {   unfold KLASTT, KG in K0. eapply (K0 ltac:(lia)). exact DI0. }

  zstep. zstep. sl. zstep. zs. zs. rewrite <- Eused. zs.
  zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  -
    (* gzio (io_in): the input facts hold under 0 < nin; here used >= w_size bytes were read *)
    pose proof (iog_ni _ _ _ _ _ _ _ _ _ IO ltac:(lia)) as IOi1.
    ck3. sl. zstep. zs.
    ck3. sl. zs. gF. zstep. zstep. zstep. zstep. gU.
    zstep. ck3. sl. zs. zstep. zstep. name_mem mC.
    replace (wz (dl_NI L + cs_next_in (ds_strm XL) + - (wsG))) with (wz (dl_NI L + (cs_next_in (ds_strm XL) - wsG))) by (f_equal; lia).
    unfold KMCS, KG in KS. eapply (KS K1).
    apply (sinv_silent RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c XL m' mC _ DI0 MU WM); [assumption| exact STK| exact ZSH| | | | exact FR].
    + clear - GRw GRh GRl GRwa GRha GRla ZS ST0 GA GD MUf LAY SEPSs Rs0 Rs1 RS0 RS1 WS Vwsz. split.
      * exists zp1, zp2, zp3, zresv. unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haR]. unfold RZA_ZALLOC_AR, RZA_ZFREE_AR, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry. dsred.
        first [exact ZS | eapply dzs_munch_cells; [exact ZS| exact MUf| cbn [disjoint_from]; lia] | close_cells ZS].
      * destruct ST0 as [_ GB GC _ Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS _]. tr_groupsAGs MUf.
        constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; rewrite WS, Vwsz; close_cells GA| exact GB| exact GC
                     | exists hD0, hD1, hD2, hD3, hD4; unfold dsD_cells; dsred; close_cells GD
                     | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | unfold dwinGs; dsred; exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY| assumption| assumption].
    + pose proof (unbox _ BOUT) as DOUT. clear - GRw GRh GRl GRwa GRha GRla DOUT MUf IO LO SPH ROOM. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as S1. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as S2. pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as S3. unfold apart in S1, S2.
      unfold dout. dsred. apply (u8arr_agree bosegs m' mC _ _ DOUT). rewrite (outv_length rest0 _ (unbox _ ROOM)).
      apply (agree_iv_of_munch _ m' mC _ _ MUf); [lia| lia| cbn [disjoint_from]; lia].
    + clear - GRw GRh GRl GRwa GRha GRla ROOM. dsred. exact ROOM.
  -
    zstep. ck3. sl. zstep. zstep. zs. sl. zstep. zs. zstep. zstep. zstep. rewrite (Z.mod_small used 4294967296) by lia.
    zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    +   unfold KAPP, KG in KA. eapply (KA ltac:(lia) ltac:(lia)). exact DI0.
    +
      zstep. zstep. sl. zs. zstep. zstep. zstep. zs. zstep. zstep. sl. zs.
      zstep. gF. gF. gF. zstep. zstep. try rewrite (Z.mod_small (ds_strstart XL - wsG)) by lia. zstep. name_mem mC.
      unfold KMCL, KG in KL. eapply (KL ltac:(lia) ltac:(lia)).
      apply (sinv_silent RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c XL m' mC _ DI0 MU WM); [assumption| exact STK| exact ZSH| | | | exact FR].
      * clear - GRw GRh GRl GRwa GRha GRla ZS ST0 GA GD MUf LAY SEPSs Rs0 Rs1 RS0 RS1 WS Vwsz. split.
        -- exists zp1, zp2, zp3, zresv. unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haR]. unfold RZA_ZALLOC_AR, RZA_ZFREE_AR, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry. dsred.
           first [exact ZS | eapply dzs_munch_cells; [exact ZS| exact MUf| cbn [disjoint_from]; lia] | close_cells ZS].
        -- destruct ST0 as [_ GB GC _ Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS _]. tr_groupsAGs MUf.
           constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; rewrite WS, Vwsz; close_cells GA| exact GB| exact GC
                        | exists hD0, hD1, hD2, hD3, hD4; unfold dsD_cells; dsred; close_cells GD
                        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                        | unfold dwinGs; dsred; exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY| assumption| assumption].
      * pose proof (unbox _ BOUT) as DOUT. clear - GRw GRh GRl GRwa GRha GRla DOUT MUf IO LO SPH ROOM. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as S1. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as S2. pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as S3. unfold apart in S1, S2.
        unfold dout. dsred. apply (u8arr_agree bosegs m' mC _ _ DOUT). rewrite (outv_length rest0 _ (unbox _ ROOM)).
        apply (agree_iv_of_munch _ m' mC _ _ MUf); [lia| lia| cbn [disjoint_from]; lia].
      * clear - GRw GRh GRl GRwa GRha GRla ROOM. dsred. exact ROOM.
Qed.
End BRK.

Section SL1.

Variable Xw : deflate_state.
Hypothesis RMw : 0 <= ds_matches Xw < 2^31.
Hypothesis RIw : 0 <= ds_insert Xw <= wsG.
Hypothesis RSw : 0 <= ds_strstart Xw <= wsG.
Hypothesis KA2 : KAPP (sl_fix Xw).

Lemma stoB_slide1b : forall x1 x10 x11 x12 x13 x22 x25 x26 x27,
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_MCL_RA Σ c Q x1 x10 x11 x12 x13 (wz used) (wz lz) (wz used) x22 x25 x26 x27 Xw.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros. unfold KG. intros F fc. intros until m'. intros DI0. prep DI0 m'. open_DSTAGs ST. open_A GA. open_D GD. clear LAY0 || idtac.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m') as MUf. unfold dout in DOUT. pose proof (P.Z_slow_kit.box _ DOUT) as BOUT. clear DOUT.
  unfold STB_MCL_RA. unfold KAPP, KG in KA2.

  assert (LEAF : forall (mv iv : Z) (mB : mem) (F0 : bvmap 5 word) (fc0 : fcsr0) y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y22 y25 y26 y27 y28 y29 y30 y31,
    set_insert (set_matches Xw mv) iv = sl_fix Xw ->
    rw_cells bosegs mB (dl_As L + 5881) (dsD_cells L (set_insert (set_matches Xw mv) iv) hD0 hD1 hD2 hD3 hD4) ->
    munch (deflA_W L wsG hsG lbG rest0 lo r) m' mB -> munch [(dl_As L + 5881, dl_As L + 5968)] m' mB -> wmono bosegs m' mB -> wmono bosegs me mB -> mem_inv bosegs mB ->
    stk bosegs mB lo (bv_unsigned (r_sp r) + -240) -> zsh bosegs mB (dl_S L) 14 ->
    rw_cells bosegs mB (dl_S L) (zs_call_cells haR L (ds_strm Xw) zp1 zp2 zp3 zresv) ->
    rw_cells bosegs mB (bv_unsigned (r_sp r) + -240) (stoB_spills L wsG hsG lbG flush ai0 j0 ++ deflA_saved r) ->
    evt bosegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -240)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_As L + 152)) y10 y11 y12 y13 y14 y15 y16 y17
                      (wz (gsh (dl_As L))) (wz used) (wz (gsh (dl_As L + 152))) y27 (wz used) y22 (wz SHB) y25 y26 (wz lz) y28 y29 y30 y31)
                F0 (wz STB_APP) fc0 None mB (seg_rom bosegs))).
  { intros mv iv mB F0 fc0. do 20 intro. intros EWd GD' MUw MU' WM' WMt MI' STK' ZSH' ZS' FR'. eapply KA2. rewrite <- EWd.
    apply (sinv_rebuild RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c m' mB _ ENV0 PR ZSM MUw WM' WMt MI' STK' ZSH'); [| | | exact FR'].
    - split; [exists zp1, zp2, zp3, zresv; dsred; exact ZS'|].
      clear - GRw GRh GRl GRwa GRha GRla ST0 GD' MU' LAY. destruct ST0 as [GA GB GC _ Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS _]. tr_groupsAGs MU'.
      constructor; [exact GA| exact GB| exact GC| exists hD0, hD1, hD2, hD3, hD4; exact GD'| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY| assumption| assumption].
    - pose proof (unbox _ BOUT) as DOUT. clear - GRw GRh GRl GRwa GRha GRla DOUT ROOM MU' IO LO SPH. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as S1. pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as S3. unfold apart in S1.
      unfold dout in DOUT |- *. dsred. apply (dout_agree bosegs m' mB L rest0 _ DOUT (unbox _ ROOM)). apply (agree_iv_of_munch _ m' mB _ _ MU'); [lia| lia| cbn [disjoint_from]; lia].
    - dsred. exact ROOM. }
  assert (EDEC : forall mv iv, mv = (if ds_matches Xw <? 2 then ds_matches Xw + 1 else ds_matches Xw) -> iv = (if ds_strstart Xw <? ds_insert Xw then ds_strstart Xw else ds_insert Xw) ->
                 set_insert (set_matches Xw mv) iv = sl_fix Xw).
  { intros mv iv -> ->. symmetry. apply sl_fix_decB. }

  zstep. ck3. sl. zs. zstep. zstep. if_cases Km; zify_cond Km; rewrite ?unsigned_lit in Km by lia.
  -
    zstep. ck3. sl. zstep. zstep. zs. sl. zstep. zs.
    zstep. if_cases Ki; zify_cond Ki; rewrite ?unsigned_lit in Ki by lia.
    + name_mem mB. apply (LEAF (ds_matches Xw) (ds_insert Xw) mB);
        [apply EDEC; [replace (ds_matches Xw <? 2) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity| replace (_ <? ds_insert Xw) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity]
        | unfold dsD_cells; dsred; close_cells GD| exact MU| exact MUf| exact WM| exact WM0| exact MI| exact STK| exact ZSH| exact ZS| exact FR].
    + zstep. sl. zs. name_mem mB. apply (LEAF (ds_matches Xw) (ds_strstart Xw) mB);
        [apply EDEC; [replace (ds_matches Xw <? 2) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity| replace (_ <? ds_insert Xw) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity]
        | unfold dsD_cells; dsred; close_cells GD| exact MU| exact MUf| exact WM| exact WM0| exact MI| exact STK| exact ZSH| exact ZS| exact FR].
  -
    zstep. sl. zstep. zs.
    zstep. ck3. sl. zstep. zstep. zs. sl. zstep. zs.
    zstep. if_cases Ki; zify_cond Ki; rewrite ?unsigned_lit in Ki by lia.
    + name_mem mB. apply (LEAF (ds_matches Xw + 1) (ds_insert Xw) mB);
        [apply EDEC; [replace (ds_matches Xw <? 2) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity| replace (_ <? ds_insert Xw) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity]
        | unfold dsD_cells; dsred; close_cells GD| exact MU| exact MUf| exact WM| exact WM0| exact MI| exact STK| exact ZSH| exact ZS| exact FR].
    + zstep. sl. zs. name_mem mB. apply (LEAF (ds_matches Xw + 1) (ds_strstart Xw) mB);
        [apply EDEC; [replace (ds_matches Xw <? 2) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity| replace (_ <? ds_insert Xw) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity]
        | unfold dsD_cells; dsred; close_cells GD| exact MU| exact MUf| exact WM| exact WM0| exact MI| exact STK| exact ZSH| exact ZS| exact FR].
Qed.
End SL1.

Section APP.

Variable W : deflate_state.
Hypothesis RUW : 0 < used < wsG.
Hypothesis RSW : 0 <= ds_strstart W /\ ds_strstart W + used <= (2 * wsG).
Hypothesis RNW : used <= cs_next_in (ds_strm W) <= Z.of_nat (length inp).
Hypothesis KM : KMCA W.

Lemma stoB_app : KAPP W.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  unfold KAPP. intros. unfold KG. intros F fc. intros until m'. intros DI0. prep DI0 m'. open_DSTAGs ST. open_A GA. clear LAY0 || idtac.
  pose proof RSW as (RS1' & RS2'). pose proof RNW as (RN1' & RN2').
  (* gzio (io_in): the input facts hold under 0 < nin; used > 0 bytes were read *)
  pose proof (iog_ni _ _ _ _ _ _ _ _ _ IO ltac:(lia)) as IOi1.
  unfold STB_APP. unfold KMCA, KG in KM.
  zstep. ck3. sl. zstep. zstep. zs. sl. zstep. zs.
  zstep. gF. zstep. zstep. zstep. gU.
  zstep. sl. zs. gF. zstep. al8 (dl_S L). gF. ck3. sl. zs.
  gF. zstep. zstep. zstep.
  replace (wz (dl_NI L + cs_next_in (ds_strm W) + - used)) with (wz (dl_NI L + (cs_next_in (ds_strm W) - used))) by (f_equal; lia).
  eapply KM. exact DI0.
Qed.
End APP.

Section APP2.

Variable Wa : deflate_state.
Hypothesis RUa : 0 < used < wsG.
Hypothesis WSa : ds_w_size Wa = wsG.
Hypothesis RSa : 0 <= ds_strstart Wa /\ ds_strstart Wa + used <= (2 * wsG).
Hypothesis RIa : 0 <= ds_insert Wa <= wsG.
Hypothesis KU2 : KUEND (set_insert (set_strstart Wa (ds_strstart Wa + used)) (ins_add (ds_insert Wa) used wsG)).

Lemma stoB_app2 : forall x1 x10 x11 x12 x13 x21 x22 x25 x26 x27,
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_MCA_RA Σ c Q x1 x10 x11 x12 x13 (wz used) (wz lz) x21 x22 x25 x26 x27 Wa.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros. unfold KG. intros F fc. intros until m'. intros DI0. prep DI0 m'. open_DSTAGs ST. open_A GA. open_D GD. clear LAY0 || idtac.
  pose proof RSa as (RS1' & RS2').
  rewrite WSa in GA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m') as MUf.
  unfold dout in DOUT. pose proof (P.Z_slow_kit.box _ DOUT) as BOUT. clear DOUT.
  pose proof (ins_add_eq (ds_insert Wa) used wsG ltac:(lia) ltac:(lia) ltac:(lia)) as [EIA RIA].
  unfold STB_MCA_RA. unfold KUEND, KG in KU2.

  assert (LEAF : forall (mn : Z) (mB : mem) (F0 : bvmap 5 word) (fc0 : fcsr0) y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y22 y25 y26 y27 y28 y29 y30 y31,
    mn = (if used <? wsG - ds_insert Wa then used else wsG - ds_insert Wa) ->
    rw_cells bosegs mB (dl_As L) (dsA_cells L (set_strstart Wa (ds_strstart Wa + used)) hA1 hA2 hA3 hA4 hA5) ->
    rw_cells bosegs mB (dl_As L + 5881) (dsD_cells L (set_insert Wa (ds_insert Wa + mn)) hD0 hD1 hD2 hD3 hD4) ->
    munch (deflA_W L wsG hsG lbG rest0 lo r) m' mB -> munch [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m' mB -> wmono bosegs m' mB -> wmono bosegs me mB -> mem_inv bosegs mB ->
    stk bosegs mB lo (bv_unsigned (r_sp r) + -240) -> zsh bosegs mB (dl_S L) 14 ->
    rw_cells bosegs mB (dl_S L) (zs_call_cells haR L (ds_strm Wa) zp1 zp2 zp3 zresv) ->
    rw_cells bosegs mB (bv_unsigned (r_sp r) + -240) (stoB_spills L wsG hsG lbG flush ai0 j0 ++ deflA_saved r) ->
    evt bosegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -240)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_As L + 152)) y10 y11 y12 y13 y14 y15 y16 y17
                      (wz (gsh (dl_As L))) y18 (wz (gsh (dl_As L + 152))) (wz (dl_As L + 5928)) y27 y22 (wz SHB) y25 y26 (wz lz) y28 y29 y30 y31)
                F0 (wz STB_UEND) fc0 None mB (seg_rom bosegs))).
  { intros mn mB F0 fc0. do 21 intro. intros Emn GA' GD' MUw MU' WM' WMt MI' STK' ZSH' ZS' FR'. eapply KU2.
    replace (ins_add (ds_insert Wa) used wsG) with (ds_insert Wa + mn) by (rewrite EIA, Emn; reflexivity).
    apply (sinv_rebuild RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c m' mB _ ENV0 PR ZSM MUw WM' WMt MI' STK' ZSH'); [| | | exact FR'].
    - split; [exists zp1, zp2, zp3, zresv; dsred; exact ZS'|].
      clear - GRw GRh GRl GRwa GRha GRla ST0 GA' GD' MU' LAY WSa. destruct ST0 as [_ GB GC _ Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS _]. tr_groupsAGs MU'.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells in GA' |- *; dsred; dsred_in GA'; close_cells GA'| exact GB| exact GC
                   | exists hD0, hD1, hD2, hD3, hD4; unfold dsD_cells in GD' |- *; dsred; dsred_in GD'; close_cells GD'
                   | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY| assumption| assumption].
    - pose proof (unbox _ BOUT) as DOUT. clear - GRw GRh GRl GRwa GRha GRla DOUT ROOM MU' IO LO SPH. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as S1. pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as S3. unfold apart in S1.
      unfold dout in DOUT |- *. dsred. apply (dout_agree bosegs m' mB L rest0 _ DOUT (unbox _ ROOM)). apply (agree_iv_of_munch _ m' mB _ _ MU'); [lia| lia| cbn [disjoint_from]; lia].
    - dsred. exact ROOM. }

  zstep. zstep. sl. zs. zstep. zs.

  zstep. zstep. zstep. sl. zstep. ck3. zstep. zs. sl. zs. zs.
  zstep. if_cases Ki; zify_cond Ki; rewrite ?unsigned_lit in Ki by lia.
  -
    zstep. sl. zstep. zs. zstep. name_mem mB. apply (LEAF used mB);
      [replace (used <? wsG - ds_insert Wa) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity
      | unfold dsA_cells; dsred; close_cells GA| unfold dsD_cells; dsred; close_cells GD| exact MU| exact MUf| exact WM| exact WM0| exact MI| exact STK| exact ZSH| exact ZS| exact FR].
  - zstep. zstep. sl. zstep. zs. zstep. name_mem mB. apply (LEAF (wsG - ds_insert Wa) mB);
      [replace (used <? wsG - ds_insert Wa) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity
      | unfold dsA_cells; dsred; close_cells GA| unfold dsD_cells; dsred; close_cells GD| exact MU| exact MUf| exact WM| exact WM0| exact MI| exact STK| exact ZSH| exact ZS| exact FR].
Qed.
End APP2.

End WUPD.
End USED.
Arguments KAPP : clear implicits.
Arguments KMCS : clear implicits.
Arguments KMCL : clear implicits.
Arguments KMCA : clear implicits.
Arguments KLASTT : clear implicits.
Arguments KUEND : clear implicits.

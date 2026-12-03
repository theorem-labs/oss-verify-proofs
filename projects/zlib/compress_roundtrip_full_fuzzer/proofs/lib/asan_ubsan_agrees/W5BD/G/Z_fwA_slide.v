(* W5BD clone (                         ,                       ): W5BR/G/Z_fwA_slide.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_fwA_slide.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_fwA_slide.v from live:BOBB/Z_fwA_slide.v, source md5                                  *)
(* [comment removed for export] *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBLib.ZZExN.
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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_defl_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_fw_model.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_fw_slide.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_fw_read.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_fwA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_fwA_w0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_fwA_sloop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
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
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.

Local Ltac pick_inside :=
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

Local Definition fws_hideP (P : Prop) : Prop := P.
Local Ltac hide H := lazymatch type of H with ?T => change T with (fws_hideP T) in H end.
Local Ltac unhide4 A B C D := pose proof A as UH1; pose proof B as UH2; pose proof C as UH3; pose proof D as UH4; unfold fws_hideP in UH1, UH2, UH3, UH4.
Local Ltac gside3 GEO S1 S2 S3 :=
  let G1 := fresh "GS" in let G2 := fresh "GS" in let G3 := fresh "GS" in
  pose proof S1 as G1; pose proof S2 as G2; pose proof S3 as G3; unfold fws_hideP in G1, G2, G3; clear - G1 G2 G3 GEO; cbn [disjoint_from]; slia.

Local Ltac tr_groupsBf MUf GEO Ssh Ssp Ssw Swh Swp Ssb Shb Spb :=
  lazymatch type of MUf with
  | munch ?W ?ma ?mb =>
      repeat match goal with
      | H : dsA ?sg ma ?L ?s |- _ => apply (dsA_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : dsB ?I ?sg ma ?L ?s |- _ => apply (dsB_munch I sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : dsC ?sg ma ?L ?s |- _ => apply (dsC_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : dsD ?sg ma ?L ?s |- _ => apply (dsD_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : dlt ?sg ma ?L ?s |- _ => apply (dlt_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : ddt ?sg ma ?L ?s |- _ => apply (ddt_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : dbt ?sg ma ?L ?s |- _ => apply (dbt_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : dblc ?sg ma ?L ?s |- _ => apply (dblc_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : dheap ?sg ma ?L ?s |- _ => apply (dheap_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : ddep ?sg ma ?L ?s |- _ => apply (ddep_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : dwinGs ?sg ma ?L ?s ?zG |- _ => apply (@dwinGs_munch sg ma mb L s zG W) in H; [ | exact MUf | first [slia | geo_facts; lia] | gside3 GEO Ssw Swh Swp ]
      | H : dpendGs ?sg ma ?L ?s ?zG |- _ => apply (@dpendGs_munch sg ma mb L s zG W) in H; [ | exact MUf | first [slia | geo_facts; lia] | gside3 GEO Ssb Shb Spb ]
      end
  end.

Ltac st16 ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok bosegs _ A (av16 a n) idx (wa (A + 2 * idx)) ARR ltac:(rewrite av16_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av16_write bosegs m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "L16" in pose proof (av16_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; try clear SOK; rename ARR' into ARR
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

Lemma bs_guard : forall {wsG hsG lbG : Z} bs, 0 < wsG <= 32768 -> - 2 ^ 62 <= bs < 2 ^ 62 ->
  Z.b2z (Z.lxor ((bs mod 18446744073709551616 - wsG) mod 18446744073709551616) 9223372036854775808
         <? Z.lxor (bs mod 18446744073709551616) 9223372036854775808) = 1.
Proof.
  intros wsG hsG lbG bs Hw Hbs. change 9223372036854775808 with (2^63).
  rewrite !zb_lxor_sign by (Z.div_mod_to_equations; lia).
  replace (_ <? _) with true; [reflexivity|]. symmetry. apply Z.ltb_lt.
  change (2^63) with 9223372036854775808. change (2^64) with 18446744073709551616.
  destruct (Z_lt_le_dec bs 0).
  - replace (bs mod 18446744073709551616) with (bs + 18446744073709551616) by (Z.div_mod_to_equations; lia).
    rewrite (Z.mod_small (bs + 18446744073709551616 - wsG)) by lia.
    Z.div_mod_to_equations. lia.
  - rewrite (Z.mod_small bs) by lia.
    destruct (Z_lt_le_dec bs wsG).
    + replace ((bs - wsG) mod 18446744073709551616) with (bs - wsG + 18446744073709551616) by (Z.div_mod_to_equations; lia).
      Z.div_mod_to_equations. lia.
    + rewrite (Z.mod_small (bs - wsG)) by lia. Z.div_mod_to_equations. lia.
Qed.
Ltac pg := match goal with |- ?g => idtac g end.

Lemma bs_guardB : forall {wsG hsG lbG : Z} bs, 0 < wsG <= 32768 -> - 2 ^ 62 <= bs < 2 ^ 62 ->
  Z.b2z (Z.lxor ((bs + - (wsG)) mod 18446744073709551616) 9223372036854775808
         <? Z.lxor (bs mod 18446744073709551616) 9223372036854775808) = 1.
Proof.
  intros wsG hsG lbG bs Hw H. rewrite <- (@bs_guard wsG hsG lbG bs Hw H). do 3 f_equal. rewrite Zminus_mod_idemp_l. reflexivity.
Qed.

Lemma sgtz_wsG : forall w, 0 < w <= 32768 ->
  Z.b2z (9223372036854775808 <? Z.lxor w 9223372036854775808) = 1.
Proof.
  intros w Hw. change (Z.lxor w 9223372036854775808) with (Z.lxor w (2^63)).
  rewrite zb_lxor_sign by (change (2^64) with 18446744073709551616; lia).
  change (2^63) with 9223372036854775808. change (2^64) with 18446744073709551616.
  rewrite Z.mod_small by lia. replace (9223372036854775808 <? w + 9223372036854775808) with true; [reflexivity|].
  symmetry. apply Z.ltb_lt. lia.
Qed.

Section SLD.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (d : deflate_state) (inp : list Z) (nout lo sp : Z).
Context `{SZR : szR d wsG hsG lbG}.
Variables (gp tp : word) (me : mem).
Let S := dl_S L.
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haI L wsG hsG lbG (zlength inp) nout lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis FW : fw_wf wsG hsG d.
Hypothesis INS : ds_insert d = 0.
Let more := P.Z_fw_model.fw_more0 d.

Lemma D_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.

Hypothesis BS : - 2 ^ 62 <= ds_block_start d < 2 ^ 62.

Lemma fwA_wS1 : forall (x6 x7 x21 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem) (j72 : list byte) (v8 v16 v24 : word)
    (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 : word),
  (forall m', munch [(lo, sp)] m m' -> wmono bosegs m m' -> ART RT Σ m') -> mem_inv bosegs m -> stk bosegs m lo (sp + -288) ->
  DSTAGs haI bosegs m L d wsG hsG lbG -> rw_cells bosegs m (sp + -288) ((fwA_slots L wsG hsG lbG v8 v16 v24 (CB 8 j72)) ++ fwA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  (wsG + (wsG - 262)) <= ds_strstart d ->
  evt bosegs (fun ms => exists (m1 : mem) (x13 : word),
      ms = MS (mkR (wz FW_SLIDE_RA) (wz (sp + -288)) gp tp (wz wsG) x6 x7 (wz 3) (wz wsG) (wz (dl_Aw L)) (wz (dl_Aw L + wsG)) (wz (wsG - more)) x13
                   (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz more) (wz (dl_As L + 96)) (wz (dl_As L)) (wz (Z.shiftr (dl_As L + 120) 3)) (wz (dl_As L + 5932))
                   (wz (Z.shiftr (dl_As L + 112) 3)) (wz (dl_As L + 180)) (wz (Z.shiftr (dl_As L + 5932) 3)) (wz SHB) (wz (dl_As L + 120)) (wz (dl_As L + 128))
                   (wz (dl_As L + 112)) (wz (dl_As L + 88)) x28 x29 x30 x31)
              F (wz e_asan_memcpy) fc None m1 (seg_rom bosegs)
      /\ munch [(lo, sp)] m m1 /\ wmono bosegs m m1 /\ mem_inv bosegs m1 /\ stk bosegs m1 lo (sp + -288) /\ DSTAGs haI bosegs m1 L d wsG hsG lbG
      /\ rw_cells bosegs m1 (sp + -288) ((fwA_slots L wsG hsG lbG v8 v16 v24 (C8 (wz more))) ++ fwA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0))
    (MS (fwR L sp gp tp (wz (dl_As L + 172)) (wz wsG) x6 x7 (wz (wsG + -262 + wsG)) (wz (ds_lookahead d + ds_strstart d)) (wz (ds_strstart d)) (wz wsG)
             (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz more) (wz (dl_As L + 96)) (wz (dl_As L)) (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 112) 3))
             x21 (wz (Z.shiftr (dl_As L + 5932) 3)) x28 x29 x30 x31) F (wz FW_SLIDE) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL LV FW GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl]. clear INS.
  intros until ra0. intros AM MI STK ST FRL SS. unfold fwR, FW_SLIDE, FW_SLIDE_RA, e_asan_memcpy, fwA_slots, fwA_saved in *. cbn [app] in FRL |- *.
  subst more. unfold P.Z_fw_model.fw_more0.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU288 : bv_unsigned (wz (sp + -288)) = sp + -288) by (apply unsigned_lit; lia).
  destruct FW as [Wws _ Wwl Wwsz _ _ Whs _ _ _ _ Wins Wlook Wsl Wms _ Whw _ Wai _ _ _ _ _ _ _ _ _].
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'. pose proof D_INs as INs.
  pose proof (munch_refl [(lo, sp)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof ST as ST0. open_DSTAGs ST. open_A GA.
  zstep. zstep. sl. zstep. zs. zstep. zstep.

  gF. zstep. zstep. zstep. gX.

  zstep. zstep. zs. zs. zstep. zstep. rewrite Z.mod_small by lia. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (ST1 : DSTAGs haI bosegs mm L d wsG hsG lbG) by (apply (DSTAGs_agree haI bosegs m mm L d ST0); eapply (ag_blocksAGs_munch haI); [exact LAY| exact MU| ..]; cbn [disjoint_from]; lia) end.
  apply evt_done. exn_2. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [exact ST1| exact FRL].
Qed.

End SLD.

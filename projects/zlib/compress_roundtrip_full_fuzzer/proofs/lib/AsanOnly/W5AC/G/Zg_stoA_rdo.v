(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_stoA_rdo.v md5                                  *)
(* w5a-carry (            ): A/Zg_stoA_rdo.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta de2a23681d83e437ee717f34b0ddf598 *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.GzCrcA.CrcA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.GzCrcA.CrcA_wrap.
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
Section RD.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis ADL : adler32_specA.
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
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0)).
Local Notation WI := (WINVS L wsG hsG lbG flush used0 rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Lemma R_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRMS, stoA_slots, stoA_saved in FRL; cbn [app] in FRL.

Variables (mb : mem) (X5 : deflate_state) (n : Z).
Let X5a := set_strm X5 (cset_avail_in (ds_strm X5) (cs_avail_in (ds_strm X5) - n)).
Let l := arr_slice (arr_of_list inp) (cs_next_in (ds_strm X5)) n.
Hypothesis TIE : P.Z_defl_iface.din_tie inp X5.
Hypothesis HV5 : so_inv X5.
Hypothesis RAI : 0 <= cs_avail_in (ds_strm X5) < 2^31.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X5) < 2^31.
Hypothesis RINL : cs_next_in (ds_strm X5) + cs_avail_in (ds_strm X5) <= zlength inp.
Hypothesis RN : 0 < n <= cs_avail_in (ds_strm X5) /\ n <= cs_avail_out (ds_strm X5).

(* mmap-port             the 1.4 read_buf into next_out (RDO         .. memcpy at        ). The same C as 1.3.1
   with strm in s6 (1.3.1 s5), next_out in s0 (s8), len in s2 (s0), the zero-extended copy count in s5 (s4), the
   strm shadow in s1 (s0); 1.3.1's `mv s7,s0` is gone (s7 stays gsh s). *)
Lemma stoA_rdo : forall (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x24 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X5 m j168 j192 j200 zp1 zp2 zp3 zresv ->
  evt asegs (fun ms => exists (m' : mem),
      WI mb X5a m' j168 j192 j200 zp1 zp2 zp3 zresv
      /\ exists (y5 y6 y7 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
           ms = MS (mkR (wz STA_MC3_RA) (wz (sp + -320)) gp tp y5 y6 y7 (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X5))))) (wz (gsh (dl_S L)))
                        (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X5))))) (wz (dl_NI L + cs_next_in (ds_strm X5))) (wz n)
                        y13 y14 y15 y16 y17 (wz n) (wz n) (wz flush) (wz n) (wz (dl_S L))
                        (wz (gsh (dl_As L))) (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) y28 y29 y30 y31)
                   F (wz e_asan_memcpy) fc None m' (seg_rom asegs))
    (MS (stoRA L sp gp tp x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (wz n) x19 (wz flush) x21 x24 x28 x29 x30 x31) F (wz STA_RDO) fc None m (seg_rom asegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros until zresv. intros AM W. winv_intro W. unfold stoRA, STA_RDO, STA_MC3_RA in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof R_INs as INs.
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. pose proof (lag_zS _ _ _ _ _ LAY) as QzS. unfold apart, sh_apart in Qzs, QSs, QzS.
  pose proof (lag_Sw _ _ _ _ _ LAY) as QSw. pose proof (lag_Sp _ _ _ _ _ LAY) as QSp. pose proof (lag_Sh _ _ _ _ _ LAY) as QSh. pose proof (lag_Sb _ _ _ _ _ LAY) as QSb. unfold apart in QSw, QSp, QSh, QSb.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEPoS. unfold apart in SEPos, SEPob, SEPoS.
  pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear OUT.
  pose proof (munch_refl [(dl_S L, dl_S L + 112)] m) as MUf.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS.
  pose proof ST as STd. open_DSTAGs ST. open_A GA.
  zstep. slT.
  zstep. zstep. ck3. slT.
  zstep. zstep. zstep. zstep. zstep. sl.
  zs. zstep. zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia; [exfalso; lia|].
  zstep. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia; [exfalso; lia|].
  zstep. sl.
  zs. zstep. zs. zstep. zstep. slT.
  zstep. zstep. zstep. rewrite (Z.mod_small n) by lia. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (ST2 : DSTAGs haG asegs mm L X5a wsG hsG lbG)
      by (apply DST_set_strmA; apply (DSTAGs_agree haG asegs m mm L X5 STd); eapply (ag_blocksAGs_munch haG); [exact
        LAY| exact MUf| ..]; cbn [disjoint_from]; lia);
    assert (OUT2 : dout asegs mm L rest0 (ds_strm X5a))
      by (subst X5a; unfold dout; dsred; eapply (u8arr_agree asegs m mm); [exact (unbox _ BOUT)|]; rewrite (outv_length rest0 (ds_strm X5) (unbox _ ROOM));
          eapply agree_iv_munch; [exact MUf| lia| lia| cbn [disjoint_from]; lia])
  end.
  apply evt_done. eexists. split; [| do 12 eexists; reflexivity].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|].
  split; [exact ST2|]. split; [subst X5a; unfold zs_call_cells, zs_priv_cells; cbn [app msg_ptr di_zcalloc di_zcfree
    haG]; dsred; exact ZS|].
  split; [exact OUT2| subst X5a; dsred; exact ROOM].
Qed.

(* 1.4 (MC3_RA         .. LATCH): the wrap test, adler32 / crc32 into strm->adler (s8 = &strm->adler, s4 its
   shadow, both reloaded to 65535 / flush after the store), next_in / total_in += n (s5), `ld s1,128(sp)` (s + 96),
   then next_out / avail_out / total_out by s2 (= n), j LATCH. *)
Lemma stoA_rdoB : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (me2 : mem)
    (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (h1 h2 h3 h4 h5 : list byte),
  let k := length (cs_out_rev (ds_strm X5)) in
  (k + Z.to_nat n <= length rest0)%nat ->
  mem_inv asegs me2 -> stk asegs me2 lo (sp + -320) ->
  (forall m', munch [(lo, sp + -320); (dl_S L, dl_S L + 112)] me2 m' -> wmono asegs me2 m' -> ART RT Σ m') ->
  rw_cells asegs me2 (sp + -320) (FRMS L wsG hsG lbG flush used0 ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j168 j192 j200) ->
  rw_cells asegs me2 (dl_S L) (zs_call_cells haG L (ds_strm X5a) zp1 zp2 zp3 zresv) -> zsh asegs me2 (dl_S L) 14 ->
  rw_cells asegs me2 (dl_As L) (dsA_cells L X5 h1 h2 h3 h4 h5) ->
  bytes_at asegs me2 (dl_NO L + Z.of_nat k) (zb8 l) -> acc asegs me2 (dl_NO L + Z.of_nat k) n ->
  evt asegs (fun ms => exists (m3 : mem) (F' : bvmap 5 word) (fc' : fcsr0) (y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y19 y21 y24 y28 y29 y30 y31 : word),
      ms = MS (stoRA L sp gp tp y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 (wz n) y19 (wz flush) y21 y24 y28 y29 y30 y31) F' (wz STA_LATCH) fc' None m3 (seg_rom asegs)
      /\ munch [(lo, sp + -320); (dl_S L, dl_S L + 112)] me2 m3 /\ wmono asegs me2 m3 /\ mem_inv asegs m3 /\ stk asegs m3 lo (sp + -320)
      /\ rw_cells asegs m3 (sp + -320) (FRMS L wsG hsG lbG flush used0 ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j168 j192 j200)
      /\ rw_cells asegs m3 (dl_S L) (zs_call_cells haG L (ds_strm (st_rdo X5 n)) zp1 zp2 zp3 zresv) /\ zsh asegs m3
        (dl_S L) 14
      /\ rw_cells asegs m3 (dl_As L) (dsA_cells L X5 h1 h2 h3 h4 h5))
    (MS (mkR (wz STA_MC3_RA) (wz (sp + -320)) gp tp x5 x6 x7 (wz (dl_NO L + Z.of_nat k)) (wz (gsh (dl_S L))) x10 x11 x12 x13 x14 x15 x16 x17 (wz n) (wz n) (wz flush) (wz n) (wz (dl_S L))
             (wz (gsh (dl_As L))) (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) x28 x29 x30 x31)
        F (wz STA_MC3_RA) fc None me2 (seg_rom asegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros until h5. intros k KL MI STK AM2 FRL ZS ZSH GA BY ACC. unfold stoRA, STA_MC3_RA, STA_LATCH, FRMS, stoA_slots, stoA_saved in *. cbn [app] in FRL.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof R_INs as INs.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEPoS. unfold apart in SEPos, SEPob, SEPoS.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. pose proof (lag_zS _ _ _ _ _ LAY) as QzS. unfold apart, sh_apart in Qzs, QSs, QzS.
  destruct TIE as [TIE1 TIE2]. pose proof HV5 as [_ _ Vni Vinl Vib Vti Vto Vwr Vad _ _ _ _ _ _ _ _].
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  assert (Ll : length l = Z.to_nat n) by (subst l; apply P.Z_dkit.arr_slice_length').
  assert (LBZ : Z.of_nat (length (zb8 l)) = n) by (rewrite zb8_length, Ll; lia).
  assert (Bl : Forall (fun b => 0 <= b < 256) l).
  { subst l. rewrite <- TIE1. apply Forall_forall. apply (slice_input_bytes X5); [exact HV5| lia| rewrite TIE1, arr_len_of_list; unfold zlength in RINL |- *; lia]. }
  pose proof (munch_refl [(lo, sp + -320); (dl_S L, dl_S L + 112)] me2) as MU. pose proof (wmono_refl asegs me2) as WM.
  subst X5a. unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS. dsred_in ZS.
    unfold dsA_cells in GA.
  zhide.

  zstep. ck3. slT.
  zstep. zstep. ck3. sl.
  zs. zstep. zstep.

  assert (KJ : forall (mA : mem) (F1 : bvmap 5 word) (fc1 : fcsr0) (adl : Z) (v1 v5 v6 v7 v10 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 : word),
    adl = (if ds_wrap X5 =? 1 then adler32_upd (cs_adler (ds_strm X5)) l
           else if ds_wrap X5 =? 2 then crc32_upd (cs_adler (ds_strm X5)) l else cs_adler (ds_strm X5)) ->
    rw_cells asegs mA (dl_S L)
      [C8 (wz (dl_NI L + cs_next_in (ds_strm X5))); C4 (wz (cs_avail_in (ds_strm X5) - n)); CB 4 zp1; C8 (wz (cs_total_in (ds_strm X5)));
       C8 (wz (dl_NO L + Z.of_nat k)); C4 (wz (cs_avail_out (ds_strm X5))); CB 4 zp2; C8 (wz (cs_total_out (ds_strm X5)));
       C8 (wz (msg_ptr haG (cs_msg (ds_strm X5)))); C8 (wz (dl_As L)); C8 (wz ZG_ZALLOC); C8 (wz ZG_ZFREE); C8 (wz 0);
       C4 (wz (cs_data_type (ds_strm X5))); CB 4 zp3; C8 (wz adl); C8 zresv] ->
    rw_cells asegs mA (dl_As L) (dsA_cells L X5 h1 h2 h3 h4 h5) ->
    rw_cells asegs mA (sp + -320) (stoA_slots L wsG hsG lbG flush used0 j168 j192 j200 ++ stoA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
    stk asegs mA lo (sp + -320) -> zsh asegs mA (dl_S L) 14 ->
    munch [(lo, sp + -320); (dl_S L, dl_S L + 112)] me2 mA -> wmono asegs me2 mA -> mem_inv asegs mA ->
    evt asegs (fun ms => exists (m3 : mem) (F' : bvmap 5 word) (fc' : fcsr0) (y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y19 y21 y24 y28 y29 y30 y31 : word),
      ms = MS (mkR y1 (wz (sp + -320)) gp tp y5 y6 y7 y8 (wz (dl_As L + 96)) y10 y11 y12 y13 y14 y15 y16 y17 (wz n) y19 (wz flush) y21 y24 (wz (gsh (dl_As L))) (wz 65535) (wz SHB)
                    (wz (dl_As L + 5928)) (wz (dl_As L)) y28 y29 y30 y31) F' (wz 0x8e16c) fc' None m3 (seg_rom asegs)
      /\ munch [(lo, sp + -320); (dl_S L, dl_S L + 112)] me2 m3 /\ wmono asegs me2 m3 /\ mem_inv asegs m3 /\ stk asegs m3 lo (sp + -320)
      /\ rw_cells asegs m3 (sp + -320) (stoA_slots L wsG hsG lbG flush used0 j168 j192 j200 ++ stoA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0)
      /\ rw_cells asegs m3 (dl_S L) (zs_call_cells haG L (ds_strm (st_rdo X5 n)) zp1 zp2 zp3 zresv) /\ zsh asegs m3
        (dl_S L) 14
      /\ rw_cells asegs m3 (dl_As L) (dsA_cells L X5 h1 h2 h3 h4 h5))
      (MS (mkR v1 (wz (sp + -320)) gp tp v5 v6 v7 (wz (dl_NO L + Z.of_nat k)) (wz (gsh (dl_S L))) v10 v11 v12 v13 v14 v15 v16 v17 (wz n) (wz n) (wz flush) (wz n) (wz (dl_S L))
               (wz (gsh (dl_As L))) (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) v28 v29 v30 v31)
          F1 (wz 0x8e778) fc1 None mA (seg_rom asegs))).
  { clear ZS GA FRL STK MU WM ZSH BY ACC. try clear MI.
    intros mA F1 fc1 adl v1 v5 v6 v7 v10 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 EADL ZS GA FRL STK ZSH MU WM MI.
    unfold stoA_slots, stoA_saved in FRL |- *. cbn [app] in FRL |- *. unfold dsA_cells in GA.
    zstep. slT. zs. zs. zs.
    zstep. ck3. zstep. slT. zs. zs. zs.
    zstep. sl.
    zstep. zstep. ck3. sl.
    zstep. zstep. zstep. zstep. rewrite (Z.mod_small n) by lia. zs. zs.
    ck3. sl.
    zs. zs. zs. zs.
    ck3. sl.
    zs. zs. zs. zstep.
    apply evt_done. do 23 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|].
    split; [| split; [assumption| exact GA]].
    rewrite (st_rdo_eq X5 n) by lia. unfold st_rbfin, rb_mid. cbv zeta. rewrite TIE1. fold l.
    destruct (ds_wrap X5 =? 1); [|destruct (ds_wrap X5 =? 2)]; subst adl;
      unfold zs_call_cells, zs_priv_cells; cbn [app msg_ptr di_zcalloc di_zcfree haG]; unfold cs_emit; dsred;
      rewrite ?rev_append_rev, ?length_app, ?length_rev, ?Ll; subst k; close_cells ZS. }
  if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  - (* gzio c2 (gz-deflate-arms): read_buf's wrap-2 arm (       ): strm->adler = crc32(strm->adler, buf, len) *)
    zstep. ck3. slT. zstep. zstep. zstep.
    zstep.
    call (CrcA_wrap.crc32_specA RT AF Σ lo (cs_adler (ds_strm X5)) (dl_NO L + Z.of_nat k) (zb8 l)).
    1:{ assumption. } 1:{ apply (af_client_consts RT AF Σ). apply AM2; assumption. } 1:{ apply AM2; assumption. } 1:{ exact LOW. }
    1:{ rewrite EU. exact STK. } 1:{ rewrite EU. unfold CrcA_kit.ZA_CRC32_STACK. lia. } 1:{ rewrite EU. unfold USTACK_TOP. lia. }
    1:{ apply Vad. lia. } 1:{ lia. } 1:{ rewrite LBZ. subst k. lia. } 1:{ rewrite LBZ. lia. } 1:{ left. rewrite LBZ. subst k. lia. }
    1:{ exact BY. } 1:{ rewrite LBZ. exact ACC. } 1:{ reflexivity. } 1:{ reflexivity. } 1:{ rewrite LBZ. reflexivity. }
    rewrite ?EU in *.
    replace (map (fun b : byte => bv_unsigned b) (zb8 l)) with l by (symmetry; exact (P.Zg_sto_model.bZ_zb8 l Bl)).
    (* 1.4: sd a0,0(s8); ld s4,144(sp); ld s8,136(sp) *)
    zstep. slT. zs. zstep. zstep. name_mem mE.
    apply (KJ mE _ _ (crc32_upd (cs_adler (ds_strm X5)) l));
      [replace (ds_wrap X5 =? 1) with false by (symmetry; apply Z.eqb_neq; lia);
       replace (ds_wrap X5 =? 2) with true by (symmetry; apply Z.eqb_eq; lia); reflexivity
      | exact ZS| exact GA| exact FRL| assumption| assumption| exact MU| exact WM| assumption].
  -
    zstep. zstep. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
    +
      apply (KJ _ F fc (cs_adler (ds_strm X5)));
        [replace (ds_wrap X5 =? 1) with false by (symmetry; apply Z.eqb_neq; lia);
         replace (ds_wrap X5 =? 2) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity
        | exact ZS| exact GA| exact FRL| exact STK| exact ZSH| exact MU| exact WM| assumption].
    +
      zstep. ck3. slT. zstep. zstep. zstep.
      replace (wz n) with (wz (Z.of_nat (length (zb8 l)))) by (rewrite LBZ; reflexivity).
      zstep.
      call (ADL (sp + -320) lo (cs_adler (ds_strm X5)) (dl_NO L + Z.of_nat k) (zb8 l)).
      1:{ exact STK. } 1:{ lia. } 1:{ exact LOS. } 1:{ lia. } 1:{ apply Vad. lia. } 1:{ lia. }
      1:{ rewrite LBZ. subst k. lia. } 1:{ rewrite LBZ. lia. } 1:{ left. rewrite LBZ. subst k. lia. }
      1:{ exact BY. } 1:{ rewrite LBZ. exact ACC. } 1:{ apply (af_client_consts RT AF Σ). apply AM2; assumption. } 1:{ assumption. }
      rewrite (P.Zg_sto_model.adler32_upd_spec (cs_adler (ds_strm X5)) (dl_NO L + Z.of_nat k) l ltac:(pose proof (Vad ltac:(lia)); lia) ltac:(lia) Bl).
      rewrite LBZ.
      zstep. slT. zs. zstep. zstep. name_mem mE.
      apply (KJ mE _ _ (adler32_upd (cs_adler (ds_strm X5)) l)); [replace (ds_wrap X5 =? 1) with true by (symmetry; apply Z.eqb_eq; lia); reflexivity
        | exact ZS| exact GA| exact FRL| assumption| assumption| exact MU| exact WM| assumption].
Qed.
End RD.

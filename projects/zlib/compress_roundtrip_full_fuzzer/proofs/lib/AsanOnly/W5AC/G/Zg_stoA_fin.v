(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_stoA_fin.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/Zg_stoA_fin.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 2567bf409a83e748cf0bc5a17cd24d60 *)
(* ASan 1.4 re-walk (mmap-port           ): frame sp-320 (j168 j192 j200); FIN        , cond2        , BLK        ,
   jal _tr_stored_block         (TSB2_RA        ); s1 = s (set at HW2), strstart in a4 and flush in a6 (both from HW2);
   len in s0, last in s6 (1.3.1: s4, s3); have via add + srlw (1.3.1: sraw + zero extension). *)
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
  ubsan_halts.Z.RefDeflStored9 ubsan_halts.Z.BitsModel.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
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

Lemma cond3_mach : forall flush a b, 0 <= flush <= 5 -> 0 <= a -> 0 <= b ->
  Z.land (Z.b2z (0 <? (flush + -4) mod 18446744073709551616)) (Z.b2z (Z.lxor a b <? 1)) = (if ((a =? b) && negb (flush =? 4))%bool then 1 else 0).
Proof.
  intros flush a b Hf Ha Hb.
  assert (E1 : (0 <? (flush + -4) mod 18446744073709551616) = negb (flush =? 4)).
  { assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
    destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]]; reflexivity. }
  rewrite E1.
  assert (E2 : (Z.lxor a b <? 1) = (a =? b)).
  { pose proof (proj2 (Z.lxor_nonneg a b) ltac:(lia)) as N. destruct (Z.eqb_spec a b) as [E|NE].
    - subst. rewrite Z.lxor_nilpotent. reflexivity.
    - apply Z.ltb_ge. destruct (Z.eq_dec (Z.lxor a b) 0) as [Z0|Z0]; [|lia]. exfalso. apply NE. apply (proj1 (Z.lxor_eq_0_iff a b)). exact Z0. }
  rewrite E2. destruct (a =? b), (flush =? 4); reflexivity.
Qed.

Section FN.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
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
Hypothesis HFL : 0 <= flush <= 5.
Local Notation WI := (WINVS L wsG hsG lbG flush used0 rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Lemma N_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRMS, stoA_slots, stoA_saved in FRL; cbn [app] in FRL.

Variables (mb : mem) (X : deflate_state).
Let left := ds_strstart X - ds_block_start X.
Let len := fin_len X.
Let last := fin_last X flush.
Hypothesis HV : so_inv X.
Hypothesis WS : ds_w_size X = wsG.
Hypothesis PBS : ds_pending_buf_size X = 4 * lbG.
Hypothesis RAI : cs_avail_in (ds_strm X) < 2^31.

(* mmap-port           , ASan 1.4: the register file at `jal _tr_stored_block` (       ): a0 = s (s1), a1 = window + block_start,
   a2 = len (s0), a3 = last (s6); a4..a7 are left free as in the head's KTSB1. *)

(* 1.4 (BLK         .. the            ): len = MIN (left, have) into s0; last into s6 (1 iff flush = Z_FINISH, avail_in = 0
   and len = left,        ); the window's shadow through slot 128 (s + 96). *)
Lemma stoA_blkA : forall (x1 x5 x6 x7 x8 x10 x14 x15 x17 x18 x19 x20 x21 x22 x24 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X m j168 j192 j200 zp1 zp2 zp3 zresv -> fin_cond X flush = true ->
  evt asegs (fun ms => exists (y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31 : word),
      ms = MS (mkR (wz STA_TSB2_RA) (wz (sp + -320)) gp tp y5 y6 y7 (wz len) (wz (dl_As L)) (wz (dl_As L)) (wz (dl_Aw L + ds_block_start X)) (wz len) (wz last) y14 y15 y16 y17
                   x18 x19 x20 x21 (wz last) (wz (gsh (dl_As L))) x24 (wz SHB) x26 x27 y28 y29 y30 y31) F (wz ZA_TR_STORED_BLOCK_G) fc None m (seg_rom asegs))
    (MS (mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 x8 (wz (dl_As L)) x10 (wz (t_have X)) (wz (ds_block_start X)) (wz left) x14 x15 (wz flush) x17 x18 x19 x20 x21 x22
             (wz (gsh (dl_As L))) x24 (wz SHB) x26 x27 x28 x29 x30 x31) F (wz STA_BLK) fc None m (seg_rom asegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros until zresv. intros AM W FC. winv_intro W. unfold STA_BLK, STA_TSB2_RA, ZA_TR_STORED_BLOCK_G in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof N_INs as INs.
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (vi_str _ HV) as Vstr. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_bv _ HV) as Vbv. pose proof (vi_ai _ HV) as Vai. rewrite WS in Vstr.
  destruct (t_have_eq X Vbv ltac:(lia)) as (_ & RTH & _).
  assert (ELEFT : wrap32 (ds_strstart X - ds_block_start X) = left) by (subst left; rewrite wrap32_mod; apply Z.mod_small; lia).
  assert (EFL : len = (if left <? t_have X then left else t_have X)).
  { subst len. unfold fin_len, MIN. rewrite ELEFT. destruct (Z.ltb_spec (t_have X) left), (Z.ltb_spec left (t_have X)); lia. }
  assert (ELAST : last = (if ((flush =? Z_FINISH) && (cs_avail_in (ds_strm X) =? 0) && (len =? left))%bool then 1 else 0)).
  { subst last len. unfold fin_last. rewrite ELEFT. reflexivity. }
  assert (RLEN : 0 <= len <= left /\ len <= t_have X) by (rewrite EFL; destruct (Z.ltb_spec left (t_have X)); lia).
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS.
  open_DSTAGs ST. open_A GA.

  (* sext.w a0,a1; mv s0,a3; bltu a3,a0 ->        ; mv s0,a0 *)
  zstep. rewrite (Z.add_0_r (t_have X)), (bv_swrap32_id (t_have X)) by lia. zstep.
  eapply (evt_cut asegs (fun ms' => ms' = _)).
  (* occurrences count in the register TREE's order (x11, x13 before x8, then x10), not by register number: s0 is the 2nd in both arms *)
  { zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
    - replace (wz left) with (wz len) at 2 by (f_equal; rewrite EFL; destruct (Z.ltb_spec left (t_have X)); lia). apply evt_done. reflexivity.
    - zstep. replace (wz (t_have X)) with (wz len) at 2 by (f_equal; rewrite EFL; destruct (Z.ltb_spec left (t_have X)); lia). apply evt_done. reflexivity. }
  intros ms' ->.

  (*                                                                                                  *)
  assert (KTS : forall (v10 v11 v14 v15 : word),
    evt asegs (fun ms => exists (y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31 : word),
      ms = MS (mkR (wz (symaddr (Symbols.Asan.s_deflate_stored + 0x1110)%Z)) (wz (sp + -320)) gp tp y5 y6 y7 (wz len) (wz (dl_As L)) (wz (dl_As L)) (wz (dl_Aw L + ds_block_start X)) (wz len) (wz last) y14 y15 y16 y17
                   x18 x19 x20 x21 (wz last) (wz (gsh (dl_As L))) x24 (wz SHB) x26 x27 y28 y29 y30 y31) F (wz (symaddr Symbols.Asan.s__tr_stored_block)) fc None m (seg_rom asegs))
      (MS (mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 (wz len) (wz (dl_As L)) v10 v11 (wz (ds_block_start X)) (wz left) v14 v15 (wz flush) x17 x18 x19 x20 x21 (wz last)
               (wz (gsh (dl_As L))) x24 (wz SHB) x26 x27 x28 x29 x30 x31) F (wz (symaddr (Symbols.Asan.s_deflate_stored + 0x10f8)%Z)) fc None m (seg_rom asegs))).
  { intros v10 v11 v14 v15. zs. zstep. zstep. zstep. zstep. zstep. apply evt_done. do 11 eexists. reflexivity. }
  (* li a0,4; bne a6,a0 ->         *)
  zstep. zstep. if_cases K7; zify_cond K7; rewrite ?unsigned_lit in K7 by lia.
  - (*                                ; srl; add; lbu (the window pointer's shadow); bnez *)
    replace (flush =? Z_FINISH) with false in ELAST by (symmetry; apply Z.eqb_neq; unfold Z_FINISH; lia). cbn [andb] in ELAST.
    rewrite ELAST in KTS |- *.
    zstep. zstep. ck3. sl. apply KTS.
  - replace (flush =? Z_FINISH) with true in ELAST by (symmetry; apply Z.eqb_eq; unfold Z_FINISH; lia). cbn [andb] in ELAST.
    (* lbu a0,0(s7); bnez; ld a0,0(s1); add a0,8; srl a4; add; lb a4; bnez; lw a0 (avail_in); beqz a0 ->         *)
    zstep. sl. zs. zstep. ck3. sl. zs.
    zstep. if_cases K8; zify_cond K8; rewrite ?unsigned_lit in K8 by lia.
    + (*                                                                 ; srl; add; lbu; beqz ->         *)
      replace (cs_avail_in (ds_strm X) =? 0) with true in ELAST by (symmetry; apply Z.eqb_eq; lia). cbn [andb] in ELAST.
      zstep. rewrite (Z.add_0_r (t_have X)), (bv_swrap32_id (t_have X)) by lia. zstep. zstep.
      rewrite ELAST in KTS |- *.
      replace (wz (Z.lxor (Z.b2z (t_have X <? left)) 1)) with (wz (if len =? left then 1 else 0)).
      2:{ f_equal. rewrite EFL. destruct (Z.ltb_spec (t_have X) left); destruct (Z.ltb_spec left (t_have X)); try lia.
          - replace (t_have X =? left) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
          - rewrite Z.eqb_refl. reflexivity.
          - replace (t_have X =? left) with true by (symmetry; apply Z.eqb_eq; lia). reflexivity. }
      zstep. ck3. slT. apply KTS.
    + replace (cs_avail_in (ds_strm X) =? 0) with false in ELAST by (symmetry; apply Z.eqb_neq; lia). cbn [andb] in ELAST.
      rewrite ELAST in KTS |- *.
      zstep. zstep. ck3. sl. apply KTS.
Qed.

(* 1.4 (       , left < min_block): li a0,0; beqz a6 (flush = Z_NO_FLUSH) -> EPI; the `flush != 4 && strstart == block_start`
   test (a4 / a5) -> EPI; avail_in != 0 ->         (li a0,0) -> EPI; else falls into BLK. *)
Lemma stoA_cond2A : forall (x1 x5 x6 x7 x8 x10 x15 x17 x18 x19 x20 x21 x22 x24 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X m j168 j192 j200 zp1 zp2 zp3 zresv -> left < t_mb X ->
  evt asegs (fun ms =>
      (fin_cond X flush = false /\ exists (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
          ms = MS (mkR y1 (wz (sp + -320)) gp tp y5 y6 y7 y8 y9 (wz 0) y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (wz STA_EPI) fc None m (seg_rom asegs))
   \/ (fin_cond X flush = true /\ exists (y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31 : word),
          ms = MS (mkR (wz STA_TSB2_RA) (wz (sp + -320)) gp tp y5 y6 y7 (wz len) (wz (dl_As L)) (wz (dl_As L)) (wz (dl_Aw L + ds_block_start X)) (wz len) (wz last) y14 y15 y16 y17
                       x18 x19 x20 x21 (wz last) (wz (gsh (dl_As L))) x24 (wz SHB) x26 x27 y28 y29 y30 y31) F (wz ZA_TR_STORED_BLOCK_G) fc None m (seg_rom asegs)))
    (MS (mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 x8 (wz (dl_As L)) x10 (wz (t_have X)) (wz (ds_block_start X)) (wz left) (wz (ds_strstart X)) x15 (wz flush) x17 x18 x19 x20 x21 x22
             (wz (gsh (dl_As L))) x24 (wz SHB) x26 x27 x28 x29 x30 x31) F (wz (symaddr (Symbols.Asan.s_deflate_stored + 0x1050)%Z)) fc None m (seg_rom asegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros until zresv. intros AM W KM. pose proof W as W0. winv_intro W. unfold STA_EPI, STA_TSB2_RA, ZA_TR_STORED_BLOCK_G in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof N_INs as INs.
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (vi_str _ HV) as Vstr. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_bv _ HV) as Vbv. pose proof (vi_ai _ HV) as Vai. rewrite WS in Vstr.
  pose proof (sb_hdr_eq X Vbv) as [EH RH].
  destruct (t_have_eq X Vbv ltac:(lia)) as (ETH & RTH & _). rewrite PBS in ETH.
  pose proof (t_mb_eq X ltac:(lia)) as EMB. rewrite WS in EMB.
  assert (MBH : t_mb X <= t_have X /\ t_mb X <= wsG) by (rewrite EMB; destruct (Z.leb_spec (t_have X) wsG); lia).
  assert (ELEFT : wrap32 (ds_strstart X - ds_block_start X) = left) by (subst left; rewrite wrap32_mod; apply Z.mod_small; lia).
  assert (EFL : len = (if left <? t_have X then left else t_have X)).
  { subst len. unfold fin_len, MIN. rewrite ELEFT. destruct (Z.ltb_spec (t_have X) left), (Z.ltb_spec left (t_have X)); lia. }
  assert (ELAST : last = (if (flush =? Z_FINISH) && (cs_avail_in (ds_strm X) =? 0) && (len =? left) then 1 else 0)).
  { subst last len. unfold fin_last. rewrite ELEFT. reflexivity. }
  assert (RL : 0 <= last <= 1) by (rewrite ELAST; destruct (_ && _); lia).
  assert (RLEN : 0 <= len <= left /\ len <= t_have X) by (rewrite EFL; destruct (Z.ltb_spec left (t_have X)); lia).
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS.
  open_DSTAGs ST. open_A GA. open_D GD.
    assert (EFC : fin_cond X flush = ((negb (left =? 0) || (flush =? Z_FINISH)) && negb (flush =? Z_NO_FLUSH) && (cs_avail_in (ds_strm X) =? 0))%bool).
    { unfold fin_cond. cbv zeta. rewrite ELEFT.
      replace (t_mb X <=? left) with false by (symmetry; apply Z.leb_gt; lia). cbn [orb].
      replace (left <=? t_have X) with true by (symmetry; apply Z.leb_le; lia). rewrite Bool.andb_true_r. reflexivity. }
    zstep. zstep. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
    {   apply evt_done. left. split; [| do 27 eexists; reflexivity].
      rewrite EFC. replace (flush =? Z_NO_FLUSH) with true by (symmetry; apply Z.eqb_eq; unfold Z_NO_FLUSH; lia). rewrite Bool.andb_false_r. reflexivity. }
    (* sext.w a5,a2; sext.w a4,a4; xor a4,a4,a5; add a5,a6,-4; seqz a4; snez a5; and a4,a5,a4 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite !Z.add_0_r. rewrite (bv_swrap32_id (ds_strstart X)), (bv_swrap32_id (ds_block_start X)) by lia.
    rewrite (Z.mod_small (ds_strstart X)), (Z.mod_small (ds_block_start X)) by lia.
    rewrite (cond3_mach flush (ds_strstart X) (ds_block_start X)) by lia.
    assert (ELB : (ds_strstart X =? ds_block_start X) = (left =? 0)).
    { subst left. destruct (Z.eqb_spec (ds_strstart X) (ds_block_start X)), (Z.eqb_spec (ds_strstart X - ds_block_start X) 0); try reflexivity; lia. }
    rewrite ELB. replace (flush =? Z_NO_FLUSH) with false in EFC by (symmetry; apply Z.eqb_neq; unfold Z_NO_FLUSH; lia). unfold Z_FINISH in EFC.
    assert (EB2 : ((left =? 0) && negb (flush =? 4))%bool = negb (negb (left =? 0) || (flush =? 4))) by (destruct (left =? 0), (flush =? 4); reflexivity).
    rewrite EB2. destruct (negb (left =? 0) || (flush =? 4)) eqn:EB; cbn [negb andb] in EFC; cbn [negb].
    2:{ zstep. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia; [| exfalso; clear - GRw GRh GRl GRwa GRha GRla K5; cbn in K5; lia].
        apply evt_done. left. split; [exact EFC| do 27 eexists; reflexivity]. }
    zstep. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia; [exfalso; clear - GRw GRh GRl GRwa GRha GRla K5; cbn in K5; lia|].
    (* lbu a0,0(s7); bnez; ld a0,0(s1) (strm); add a0,8; srl a4; add; lb a4; bnez; lw a0 (avail_in); bnez a0 ->         *)
    zstep. sl. zs. zstep. ck3. sl. zs.
    zstep. if_cases K6; zify_cond K6; rewrite ?unsigned_lit in K6 by lia.
    1:{   zstep. apply evt_done. left. split; [rewrite EFC; apply Z.eqb_neq; lia| do 27 eexists; reflexivity]. }
    eapply evt_mono; [eapply (stoA_blkA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m j168 j192 j200 zp1 zp2 zp3 zresv AM W0); rewrite EFC; apply Z.eqb_eq; lia|].
    intros ms (y5 & y6 & y7 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & ->). right. split; [rewrite EFC; apply Z.eqb_eq; lia| do 11 eexists; reflexivity].
Qed.

(* 1.4 (FIN         .. BLK         or        ): have = MIN (pending_buf_size - ((bi_valid + 42) >> 3), 65535) in a1;
   min_block = MIN (have, w_size) in a0; left = strstart (a4, from HW2) - block_start in a3; flush in a6 (from HW2). *)
Lemma stoA_finA : forall (x1 x5 x6 x7 x8 x10 x11 x12 x13 x15 x17 x18 x19 x20 x21 x22 x24 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X m j168 j192 j200 zp1 zp2 zp3 zresv ->
  evt asegs (fun ms =>
      (fin_cond X flush = false /\ exists (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
          ms = MS (mkR y1 (wz (sp + -320)) gp tp y5 y6 y7 y8 y9 (wz 0) y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (wz STA_EPI) fc None m (seg_rom asegs))
   \/ (fin_cond X flush = true /\ exists (y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31 : word),
          ms = MS (mkR (wz STA_TSB2_RA) (wz (sp + -320)) gp tp y5 y6 y7 (wz len) (wz (dl_As L)) (wz (dl_As L)) (wz (dl_Aw L + ds_block_start X)) (wz len) (wz last) y14 y15 y16 y17
                       x18 x19 x20 x21 (wz last) (wz (gsh (dl_As L))) x24 (wz SHB) x26 x27 y28 y29 y30 y31) F (wz ZA_TR_STORED_BLOCK_G) fc None m (seg_rom asegs)))
    (MS (mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 x8 (wz (dl_As L)) x10 x11 x12 x13 (wz (ds_strstart X)) x15 (wz flush) x17 x18 x19 x20 x21 x22 (wz (gsh (dl_As L))) x24 (wz SHB) x26 x27 x28 x29 x30 x31)
        F (wz STA_FIN) fc None m (seg_rom asegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros until zresv. intros AM W. pose proof W as W0. winv_intro W. unfold STA_FIN, STA_EPI, STA_TSB2_RA, ZA_TR_STORED_BLOCK_G in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof N_INs as INs.
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (vi_str _ HV) as Vstr. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_bv _ HV) as Vbv. pose proof (vi_ai _ HV) as Vai. rewrite WS in Vstr.
  pose proof (sb_hdr_eq X Vbv) as [EH RH].
  destruct (t_have_eq X Vbv ltac:(lia)) as (ETH & RTH & _). rewrite PBS in ETH.
  (* HAND (r40): at every geometry have = MIN (4 * lbG - hdr, 65535) and min_block = MIN (have, wsG) take either
     value (c13: 65536 - hdr and 32768); the two machine joins (       ,        ) are walked on both arms *)
  pose proof (t_mb_eq X ltac:(lia)) as EMB. rewrite WS in EMB.
  assert (MBH : t_mb X <= t_have X /\ t_mb X <= wsG) by (rewrite EMB; destruct (Z.leb_spec (t_have X) wsG); lia).
  assert (ELEFT : wrap32 (ds_strstart X - ds_block_start X) = left) by (subst left; rewrite wrap32_mod; apply Z.mod_small; lia).
  assert (EFL : len = (if left <? t_have X then left else t_have X)).
  { subst len. unfold fin_len, MIN. rewrite ELEFT. destruct (Z.ltb_spec (t_have X) left), (Z.ltb_spec left (t_have X)); lia. }
  assert (ELAST : last = (if (flush =? Z_FINISH) && (cs_avail_in (ds_strm X) =? 0) && (len =? left) then 1 else 0)).
  { subst last len. unfold fin_last. rewrite ELEFT. reflexivity. }
  assert (RL : 0 <= last <= 1) by (rewrite ELAST; destruct (_ && _); lia).
  assert (RLEN : 0 <= len <= left /\ len <= t_have X) by (rewrite EFL; destruct (Z.ltb_spec left (t_have X)); lia).
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS.
  open_DSTAGs ST. open_A GA. open_D GD.

  (* ld a0,112(sp); lb (bi_valid's shadow); bnez; ld a0,16(sp); lbu (pending_buf_size's shadow); bnez *)
  zstep. zstep. sl.
  zstep. zstep. sl.
  (* ld a0,120(sp); lw a0 (bi_valid); ld a1,24(sp); ld a1 (pending_buf_size); add a0,a0,42; srlw a0,a0,3 *)
  zstep. zs. zstep. zs. rewrite PBS. zstep.
  zstep.
  replace (bv_wrap 32 (ds_bi_valid X + 42)) with (ds_bi_valid X + 42) by (unfold bv_wrap, bv_modulus; cbn [Z.of_N]; rewrite Z.mod_small by lia; reflexivity).
  rewrite (Z.shiftr_div_pow2 (ds_bi_valid X + 42) 3) by lia. rewrite (bv_swrap32_id ((ds_bi_valid X + 42) / 2^3)) by lia.
  (* sub a1,a1,a0; lui a0,0x10; addw a0,a0,-1 *)
  zstep. zstep. zstep.
  change (2 ^ 3) with 8 in *.
  assert (TH1 : 4 * lbG - (ds_bi_valid X + 42) / 8 < 65535 -> t_have X = 4 * lbG - (ds_bi_valid X + 42) / 8)
    by (intros; rewrite ETH; destruct (Z.ltb_spec (4 * lbG - (ds_bi_valid X + 42) / 8) 65536); lia).
  assert (TH2 : 65535 <= 4 * lbG - (ds_bi_valid X + 42) / 8 -> t_have X = 65535)
    by (intros; rewrite ETH; destruct (Z.ltb_spec (4 * lbG - (ds_bi_valid X + 42) / 8) 65536); lia).
  (* the arms are told apart by what lia proves (a goal selector list reorders the goals) *)
  zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  all: first
    [ assert (C1 : 4 * lbG - (ds_bi_valid X + 42) / 8 < 65535) by (clear - K1; lia);
      replace (wz (4 * lbG - (ds_bi_valid X + 42) / 8)) with (wz (t_have X)) by (rewrite TH1 by lia; reflexivity)
    | zstep; replace (wz 65535) with (wz (t_have X)) by (rewrite TH2 by lia; reflexivity) ].

  (* ld a0,48(sp); lb; bnez; ld a0,40(sp); lw a0 (w_size); sext.w a2,a1; bltu a0,a2; mv a0,a2 *)
  all: zstep; zstep; sl; zstep; zs; rewrite WS; zstep; rewrite (Z.add_0_r (t_have X)), (bv_swrap32_id (t_have X)) by lia.
  all: zstep; if_cases K2; zify_cond K2; rewrite ?unsigned_lit, ?Z.mod_small in K2 by lia.
  all: first [ assert (C2 : wsG < t_have X) by (clear - K2; lia) | zstep ].

  (* ld a2,184(sp); lbu; bnez; ld a2,176(sp); ld a2 (block_start); subw a3,a4,a2 (left); bgeu a3,a0 -> BLK *)
  all: zstep; zstep; sl; zstep; zs; zs; fold left.
  all: zstep; if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  all: first
    [ assert (KM : left < t_mb X) by (rewrite EMB; destruct (Z.leb_spec (t_have X) wsG); lia);
      exact (stoA_cond2A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m j168 j192 j200 zp1 zp2 zp3 zresv AM W0 KM)
    | assert (FC : fin_cond X flush = true)
        by (unfold fin_cond; cbv zeta; rewrite ELEFT; replace (t_mb X <=? left) with true
              by (symmetry; apply Z.leb_le; rewrite EMB; destruct (Z.leb_spec (t_have X) wsG); lia); reflexivity);
      eapply evt_mono; [exact (stoA_blkA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m j168 j192 j200 zp1 zp2 zp3 zresv AM W0 FC)|];
      intros ms (y5 & y6 & y7 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & ->); right; split; [exact FC| do 11 eexists; reflexivity] ].
Qed.
End FN.

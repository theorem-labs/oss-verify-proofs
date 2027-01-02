(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_fwA_ins.v md5                                  *)
(* w5a-carry (            ): A/Zg_fwA_ins.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 02d31a2c0e732cb87917d43242602868 *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Asan.P.Z_fw_model
  ubsan_halts.W5U.U.Z_slow_model Core.P.Z_slow_kit Asan.P.Zg_fw_model Asan.P.Zg_fw_insert.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.ZChecksum ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.FillWinModel
  ubsan_halts.Z.DeflateSafe ubsan_halts.Z.LmatchModel.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_fwA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_fwA_w0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_fwA_sloop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_fwA_tail.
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

Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.

Section TL.
Context {ALLOC : allocator}.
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
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) nout lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis FW : fw_wf wsG hsG X.

Lemma I_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma I_INw : In (dl_Aw L, (2 * wsG)) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.
Lemma I_INp : In (dl_Ap L, (2 * wsG)) (rt_live RT Σ). Proof. apply LV. do 2 right. left. reflexivity. Qed.
Lemma I_INh : In (dl_Ah L, 2 * hsG) (rt_live RT Σ). Proof. apply LV. right. left. reflexivity. Qed.

Lemma fwA_condg : forall (u5 u6 u7 u8 u10 u11 u13 u14 u15 u16 u17 u21 u22 u28 u29 : word) F (fc : fcsr0) (m0 mA : mem) (zp1 zp2 zp3 : list byte) (zresv : word)
    (X3 : deflate_state) (look : Z),
  (forall m', munch (fw_W L wsG hsG lbG lo sp) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') -> munch (fw_W L wsG hsG lbG lo sp) m0 mA -> wmono asegs m0 mA ->
  mem_inv asegs mA -> stk asegs mA lo (sp + -320) -> DSTAGs haG asegs mA L X3 wsG hsG lbG -> rw_cells asegs mA (sp +
    -320) FRM ->
  rw_cells asegs mA S (zs_call_cells haG L (ds_strm X) zp1 zp2 zp3 zresv) -> zsh asegs mA S 14 ->
  0 <= look < 2^32 -> (look <= 261 -> cs_avail_in (ds_strm X) = 0) ->
  evt asegs (tailpost L wsG hsG lbG X lo sp gp tp v8 v16 v24 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 F fc m0 X3 zp1 zp2 zp3 zresv)
    (MS (fwR L sp gp tp (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) u5 u6 u7 u8 u10 u11 (wz look) u13 u14 u15 u16 u17 (wz SHB) u21 u22
             (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) u28 u29)
        F (wz FW_COND) fc None mA (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV FW GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until look. intros AM MU WM MI STK ST FRL ZS ZSH RL EXIT. unfold tailpost, FW_COND, FW_HIGH, fwR, fwA_slots, fwA_saved in *. unfold S, FRM in *. cbn [app] in FRL |- *.
  destruct FW as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti _ _ _ _ Wpb Whb _].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof I_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold fw_W in AM, MU |- *.
  unfold zs_call_cells, zs_priv_cells in ZS |- *. cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS |- *.
  pose proof ST as ST0. open_DSTAGs ST. open_A GA.
  zstep. zstep. zstep. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia.
  - apply evt_done. do 17 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|]. split; [exact ST0|]. split; [exact FRL|]. split; [exact ZS| exact ZSH].
  - zstep. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep. if_false. zs. rewrite (EXIT ltac:(lia)) in ZS |- *. zstep. if_false. zstep.
    apply evt_done. do 17 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|]. split; [exact ST0|]. split; [exact FRL|]. split; [exact ZS| exact ZSH].
Qed.

Definition FW_INSL : Z := 0x899a8.

Definition il_postA (me m : mem) (x1 x29 : word) (F : bvmap 5 word) (fc : fcsr0) (look : Z) (s' : deflate_state)
    (hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4 : list byte) : machine_state -> Prop :=
  fun ms' => exists (v5 v6 v7 v10 v11 v15 v28 : word) (m' : mem),
    ms' = MS (fwR L sp gp tp x1 v5 v6 v7 (wz 2) v10 v11 (wz look) (wz (Z.shiftr (dl_As L + 5932) 3 + SHB)) (wz (dl_Aw L)) v15
                 (wz (Z.shiftr (dl_As L + 128) 3 + SHB)) (wz (ds_hash_shift s')) (wz SHB) (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 112) 3))
                 (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) v28 x29)
             F (wz FW_COND) fc None m' (seg_rom asegs)
    /\ munch [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ap L, dl_Ap L + (2 * wsG)); (dl_Ah L, dl_Ah L + 2 * hsG)] m m'
    /\ wmono asegs m m' /\ munch (fw_W L wsG hsG lbG lo sp) me m' /\ wmono asegs me m' /\ mem_inv asegs m'
    /\ rw_cells asegs m' (dl_As L) (dsA_cells L s' hA1 hA2 hA3 hA4 hA5)
    /\ rw_cells asegs m' (dl_As L + 5881) (dsD_cells L s' hD0 hD1 hD2 hD3 hD4)
    /\ u8arr asegs m' (dl_Aw L) (av8 (ds_window s') (2 * wsG))
    /\ u8arr asegs m' (dl_Ap L) (u16s (av16 (ds_prev s') wsG))
    /\ u8arr asegs m' (dl_Ah L) (u16s (av16 (ds_head s') hsG)).

Lemma fwA_insloop : forall (k : nat) (s : deflate_state) (str : Z) (me m : mem) (x1 x7 x10 x11 x28 x29 : word) (F : bvmap 5 word) (fc : fcsr0)
    (hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4 : list byte),
  ds_insert s = Z.of_nat k ->
  fw_wf wsG hsG s -> 0 <= str -> ds_insert s = ds_strstart s - str -> (ds_insert s <> 0 -> 3 <= ds_lookahead s + ds_insert s) -> ds_lookahead s < 2^31 -> ds_ins_h s <= ds_hash_mask s ->
  (forall m', munch (fw_W L wsG hsG lbG lo sp) me m' -> wmono asegs me m' -> ART RT Σ m') -> munch (fw_W L wsG hsG lbG lo sp) me m -> wmono asegs me m -> mem_inv asegs m ->
  rw_cells asegs m (dl_As L) (dsA_cells L s hA1 hA2 hA3 hA4 hA5) ->
  rw_cells asegs m (dl_As L + 5881) (dsD_cells L s hD0 hD1 hD2 hD3 hD4) ->
  u8arr asegs m (dl_Aw L) (av8 (ds_window s) (2 * wsG)) ->
  u8arr asegs m (dl_Ap L) (u16s (av16 (ds_prev s) wsG)) ->
  u8arr asegs m (dl_Ah L) (u16s (av16 (ds_head s) hsG)) ->
  evt asegs (il_postA me m x1 x29 F fc (ds_lookahead s) (fill_window_insert (Z.to_nat (ds_insert s)) s str) hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4)
    (MS (fwR L sp gp tp x1 (wz (ds_hash_mask s)) (wz (ds_insert s)) x7 (wz 2) x10 x11 (wz (ds_lookahead s)) (wz (Z.shiftr (dl_As L + 5932) 3 + SHB)) (wz (dl_Aw L)) (wz str)
             (wz (Z.shiftr (dl_As L + 128) 3 + SHB)) (wz (ds_hash_shift s)) (wz SHB) (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 112) 3))
             (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) x28 x29)
        F (wz FW_INSL) fc None m (seg_rom asegs)).
Proof using ALLOC AF LO LOS SPH LAY BEL LV GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  induction k as [|k IH]; intros s str me m x1 x7 x10 x11 x28 x29 F fc hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4 Hk FWs Hstr Hins Hbig Hlook Hih AM MU WM MI GA GD Gwin Gprev Ghead;
    unfold FW_INSL, fwR in *.
  -
    pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ap L, dl_Ap L + (2 * wsG)); (dl_Ah L, dl_Ah L + 2 * hsG)] m) as MU0.
    pose proof (wmono_refl asegs m) as WM0.
    rewrite Hk. change (Z.to_nat (Z.of_nat 0)) with 0%nat. cbn [fill_window_insert].
    assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
    zstep. brT.
    apply evt_done. unfold il_postA, FW_COND. do 7 eexists. exists m.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    split; [exact GA|]. split; [exact GD|]. split; [exact Gwin|]. split; [exact Gprev| exact Ghead].
  -
    pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ap L, dl_Ap L + (2 * wsG)); (dl_Ah L, dl_Ah L + 2 * hsG)] m) as MU0.
    pose proof (wmono_refl asegs m) as WM0.
    pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
      BEL'.
    pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
    pose proof I_INs as INs. pose proof I_INw as INw. pose proof I_INp as INp. pose proof I_INh as INh.
    assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
    pose proof FWs as FW0. destruct FWs as [Wws _ Wwl _ Wpl Wwm Whs Whsr Whl Whm Whsh Wins Wlook Wsl _ Wih _ _ _ _ _ _ _ _ Wwb Wpb Whb _].
    specialize (Hbig ltac:(lia)).
    unfold dsA_cells in GA. unfold dsD_cells in GD. unfold fw_W in MU, AM |- *.
    pose proof (av16_zlength (ds_prev s) wsG ltac:(lia)) as L16p. pose proof (av16_zlength (ds_head s) hsG ltac:(lia)) as L16h.
    pose proof (av8_zlength (ds_window s) (2 * wsG) ltac:(lia)) as LW.
    rewrite (P.Zg_fw_insert.fill_window_insert_next s str) by lia.
    pose proof (lag_sw _ _ _ _ _ LAY) as Qsw. pose proof (lag_sp _ _ _ _ _ LAY) as Qsp. pose proof (lag_sh _ _ _ _ _ LAY) as Qsh. unfold apart in Qsw, Qsp, Qsh.
    zstep. brF.

    zstep. zstep. if_false.
    zstep. zstep. zstep. rewrite ?Z.mod_small by lia. zstep.
    zstep. zstep. zstep. zs. zstep. if_false.
    ld8 Gwin (ds_window s) (2 * wsG) (dl_Aw L) (str + 2) ltac:(apply Wwb; lia).
    zstep. zstep. zstep.
    rewrite (ubsan_halts.W5U.U.Z_slow_model.hash_mach s (ds_ins_h s) (arr_get (ds_window s) (str + 2))) by lia.
    pose proof (ubsan_halts.W5U.U.Z_slow_model.update_hash_range s (ds_ins_h s) (arr_get (ds_window s) (str + 2))
      ltac:(lia)) as Rhv.
    change (update_hash _ _ _) with (P.Zg_fw_insert.il_h s str) in Rhv |- *.
    remember (P.Zg_fw_insert.il_h s str) as h eqn:Eh.
    zs.

    zstep. zstep. zstep. if_false.
    zstep. zstep. zstep. rewrite (ubsan_halts.W5U.U.Z_slow_model.shl32_shr31 h) by lia. zstep.
    zstep. zstep. zstep. zstep. if_false.
    zstep. zstep. zstep. if_false.
    ld16 Ghead (ds_head s) hsG (dl_Ah L) h ltac:(apply Whb; lia).
    zstep. zstep. zstep. zstep. zstep. if_false.
    zs. zstep. zstep.
    rewrite (Z.shiftl_mul_pow2 (Z.land str (ds_w_mask s)) 1) by lia. change (2^1) with 2. rewrite (Z.mul_comm (Z.land str (ds_w_mask s)) 2).
    pose proof (land_upper_both str (ds_w_mask s) ltac:(lia) ltac:(lia)) as Rpi.
    remember (Z.land str (ds_w_mask s)) as pi eqn:Epi.
    zstep.
    zstep. zstep. zstep. zstep. if_false.

    clear Qsw Qsh. pose proof (lag_wp _ _ _ _ _ LAY) as Qwp. pose proof (lag_ph _ _ _ _ _ LAY) as Qph. unfold apart in Qwp, Qph.
    st16 Gprev (ds_prev s) wsG (dl_Ap L) pi (arr_get (ds_head s) h) ltac:(reflexivity).

    clear Qsp Qwp. pose proof (lag_sh _ _ _ _ _ LAY) as Qsh. pose proof (lag_wh _ _ _ _ _ LAY) as Qwh. unfold apart in Qsh, Qwh.
    st16 Ghead (ds_head s) hsG (dl_Ah L) h (wrap16 str) ltac:(apply le2_wz_mod; rewrite unsigned_lit by lia; rewrite wrap16_mod, Z.mod_mod by lia; reflexivity).
    clear Qwh Qph. pose proof (lag_sw _ _ _ _ _ LAY) as Qsw. pose proof (lag_sp _ _ _ _ _ LAY) as Qsp. unfold apart in Qsw, Qsp.

    zstep. zstep. if_false.
    zs. zs. zs. zs.
    name_mem m1.
    zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
    +
      replace (ds_lookahead s + (ds_insert s - 1) <? 3) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
      replace (wz (ds_insert s + -1)) with (wz (ds_insert (P.Zg_fw_insert.il_next s str))) by (unfold P.Zg_fw_insert.il_next; dsred; f_equal; lia).
      replace (wz (ds_hash_mask s)) with (wz (ds_hash_mask (P.Zg_fw_insert.il_next s str))) by (unfold P.Zg_fw_insert.il_next; dsred; reflexivity).
      replace (wz (ds_hash_shift s)) with (wz (ds_hash_shift (P.Zg_fw_insert.il_next s str))) by (unfold P.Zg_fw_insert.il_next; dsred; reflexivity).
      replace (wz (ds_lookahead s)) with (wz (ds_lookahead (P.Zg_fw_insert.il_next s str))) by (unfold P.Zg_fw_insert.il_next; dsred; reflexivity).
      eapply evt_mono.
      * eapply (IH (P.Zg_fw_insert.il_next s str) (str + 1) me m1).
        -- unfold P.Zg_fw_insert.il_next. dsred. lia.
        -- unfold P.Zg_fw_insert.il_next. rewrite <- Eh, <- Epi. destruct FW0; constructor; dsred; try assumption; try lia;
             first [ rewrite arr_len_set; assumption
                   | intros i Hi; rewrite arr_get_set; destruct (_ && _); first [apply wrap16_range| apply Whb; lia| apply Wpb; lia] ].
        -- lia.
        -- unfold P.Zg_fw_insert.il_next. dsred. lia.
        -- unfold P.Zg_fw_insert.il_next. dsred. lia.
        -- unfold P.Zg_fw_insert.il_next. dsred. lia.
        -- unfold P.Zg_fw_insert.il_next. dsred. rewrite <- Eh. lia.
        -- exact AM.
        -- exact MU.
        -- exact WM.
        -- assumption.
        -- unfold dsA_cells, P.Zg_fw_insert.il_next. dsred. rewrite <- Eh. close_cells GA.
        -- unfold dsD_cells, P.Zg_fw_insert.il_next. dsred. close_cells GD.
        -- unfold P.Zg_fw_insert.il_next. dsred. exact Gwin.
        -- unfold P.Zg_fw_insert.il_next. dsred. rewrite <- Eh, <- Epi. exact Gprev.
        -- unfold P.Zg_fw_insert.il_next. dsred. rewrite <- Eh. exact Ghead.
      * cbv beta. intros ms' (v5 & v6 & v7 & v10 & v11 & v15 & v28 & m2 & -> & MU2 & WM2 & MUe2 & WMe2 & MI2 & GA2 & GD2 & W2 & P2 & H2).
        unfold il_postA. exists v5, v6, v7, v10, v11, v15, v28, m2.
        split; [unfold P.Zg_fw_insert.il_next; dsred; reflexivity|].
        split; [eapply munch_trans; [exact MU0| exact MU2]|]. split; [eapply wmono_trans; [exact WM0| exact WM2]|].
        split; [exact MUe2|]. split; [exact WMe2|]. split; [exact MI2|]. split; [exact GA2|]. split; [exact GD2|]. split; [exact W2|]. split; [exact P2| exact H2].
    +
      replace (ds_lookahead s + (ds_insert s - 1) <? 3) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
      zstep. apply evt_done. unfold il_postA, FW_COND. do 7 eexists. exists m1.
      split; [unfold P.Zg_fw_insert.il_next; dsred; reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
      split; [unfold dsA_cells, P.Zg_fw_insert.il_next; dsred; rewrite <- Eh; close_cells GA|].
      split; [unfold dsD_cells, P.Zg_fw_insert.il_next; dsred; close_cells GD|].
      split; [unfold P.Zg_fw_insert.il_next; dsred; exact Gwin|].
      split; [unfold P.Zg_fw_insert.il_next; dsred; rewrite <- Eh, <- Epi; exact Gprev| unfold P.Zg_fw_insert.il_next; dsred; rewrite <- Eh; exact Ghead].
Qed.
End TL.
Arguments il_postA : clear implicits.

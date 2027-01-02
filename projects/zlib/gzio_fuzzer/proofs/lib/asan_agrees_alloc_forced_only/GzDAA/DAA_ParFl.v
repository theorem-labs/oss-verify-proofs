(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/X_close.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 189 of its 209 lines of code are new or changed and 241 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDAA/DAA_ParFl.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_defl_model Z_defl_path Zg_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA Zg_defl_ifaceA Zg_defl_iface2A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDAA Require Import DAA_Stmt4 DAA_ParModel DAA_ParDefs DAA_ParStmt DAA_ParKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_shlit ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation Box := P.Z_slow_kit.Box.
Notation unbox := P.Z_slow_kit.unbox.

Local Ltac land64 K :=
  try (change 18446744073709551615 with (Z.ones 64) in K; rewrite ?Z.land_ones in K by lia; try change (Z.ones 64) with 18446744073709551615 in K).

Section FLC.
Variables (L : dlay) (sp : Z) (gp tp s10 s11 : word) (lv strat : Z).

(** 0x8d414 .. 0x8d424: level and strategy into s7 / s8, a0 = strm, a1 = Z_BLOCK, the call *)
Lemma parA_fl_call : forall (x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x23 x24 x25 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  evt asegs (eq (MS (mkR (wz PA_FL_RA) (wz (sp + -96)) gp tp x5 x6 x7 (wz (dl_As L + 200)) (wz (dl_As L)) (wz (dl_S L)) (wz 5) (wz strat) x13 x14 x15 x16 x17
                         (wz (dl_As L + 196)) (wz (dl_S L)) (wz SHB) (wz (Z.shiftr (dl_As L + 200) 3 + SHB)) (wz (Z.shiftr (dl_As L + 196) 3)) (wz lv) (wz strat) x25
                         s10 s11 x28 x29 x30 x31)
                    F (wz ZA_DEFLATE) fc None m (seg_rom asegs)))
    (MS (parR L sp gp tp s10 s11 lv strat x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 (wz (dl_S L)) x23 x24 x25 x28 x29 x30 x31) F (wz PA_FL) fc None m (seg_rom asegs)).
Proof.
  intros. unfold parR, PA_FL, PA_FL_RA, ZA_DEFLATE. zstep. zstep. zstep. zstep. zstep. apply evt_done. reflexivity.
Qed.
End FLC.

Section FLP.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (lo sp : Z) (gp tp s10 s11 : word) (lv strat : Z) (m : mem) (X1 : deflate_state) (zp1 zp2 zp3 : list byte) (zresv : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis HA : ART RT Σ m.
Hypothesis MI : mem_inv asegs m.
Hypothesis ZSH : zsh asegs m (dl_S L) 14.
Hypothesis ST : DST haI asegs m L X1.
Hypothesis ZS : rw_cells asegs m (dl_S L) (zs_call_cells haI L (ds_strm X1) zp1 zp2 zp3 zresv).

(** 0x8d428 .. 0x8d4b0: deflate's code, then avail_in, then strstart - block_start + lookahead *)
Lemma parA_fl_post : forall (Q : machine_state -> Prop) (rc : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x25 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0),
  0 <= cs_avail_in (ds_strm X1) < 2^31 -> 0 <= ds_strstart X1 < 2^32 -> 0 <= ds_lookahead X1 < 2^32 -> - 2^62 <= ds_block_start X1 < 2^62 ->
  - 5 <= rc <= 1 -> 0 <= lv <= 9 -> 0 <= strat <= 4 ->
  (rc = -2 -> forall (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word),
     evt asegs Q (MS (parE sp gp tp s10 s11 (-2) y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31)
                     F (wz PA_EPI) fc None m (seg_rom asegs))) ->
  (rc <> -2 -> (cs_avail_in (ds_strm X1) <> 0 \/ (ds_strstart X1 - ds_block_start X1) + ds_lookahead X1 <> 0) ->
     forall (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word),
     evt asegs Q (MS (parE sp gp tp s10 s11 (-5) y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31)
                     F (wz PA_EPI) fc None m (seg_rom asegs))) ->
  (rc <> -2 -> cs_avail_in (ds_strm X1) = 0 -> (ds_strstart X1 - ds_block_start X1) + ds_lookahead X1 = 0 ->
     forall (y1 y5 y6 y7 y10 y13 y14 y15 y16 y17 y19 y23 y24 y25 y28 y29 y30 y31 : word),
     evt asegs Q (MS (parR L sp gp tp s10 s11 lv strat y1 y5 y6 y7 y10 y13 y14 y15 y16 y17 y19 y23 y24 y25 y28 y29 y30 y31)
                     F (wz PA_LV) fc None m (seg_rom asegs))) ->
  evt asegs Q (MS (mkR (wz PA_FL_RA) (wz (sp + -96)) gp tp t0 t1 t2 (wz (dl_As L + 200)) (wz (dl_As L)) (wz rc) a1 a2 a3 a4 a5 a6 a7
                      (wz (dl_As L + 196)) (wz (dl_S L)) (wz SHB) (wz (Z.shiftr (dl_As L + 200) 3 + SHB)) (wz (Z.shiftr (dl_As L + 196) 3)) (wz lv) (wz strat) x25
                      s10 s11 t3 t4 t5 t6)
                  F (wz PA_FL_RA) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV HA MI ZSH ST ZS.
  intros until fc. intros RAI1 RSS1 RLA1 RBS1 RRC RL9 RS4 K2 K5 KL.
  unfold parE, parR, PA_EPI, PA_LV in K2, K5, KL. unfold PA_FL_RA.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zS _ _ LAY) as SEPzS. pose proof (la_zs _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  pose proof ZS as ZS'. unfold zs_call_cells, zs_priv_cells in ZS'. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS'. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS'.
  pose proof (st_A _ _ _ _ _ _ ST) as GA. open_A GA.
  zhide.
  zstep. zstep. zstep. if_cases KRC; zify_cond KRC; land64 KRC.
  - (* Z_STREAM_ERROR from deflate *)
    assert (E2 : rc = -2) by (clear - KRC RRC; Z.div_mod_to_equations; lia).
    apply (K2 E2).
  - assert (N2 : rc <> -2) by (clear - KRC RRC; Z.div_mod_to_equations; lia).
    zstep. zstep. zstep. ck3. sl. zs. zstep. zstep. if_cases KAI; zify_cond KAI; land64 KAI; rewrite ?unsigned_lit in KAI by lia.
    + apply (K5 N2 ltac:(left; lia)).
    + zstep. ck3. sl.
      zstep. ck3. sl.
      zstep. zstep. zstep. zstep. zstep. zstep. sl. zs.
      zstep. zstep. zstep. if_cases KSUM; zify_cond KSUM; land64 KSUM; rewrite ?unsigned_lit in KSUM by lia.
      * apply (K5 N2 ltac:(right; clear - KSUM RSS1 RLA1 RBS1; first [lia | Z.div_mod_to_equations; lia])).
      * zstep. apply (KL N2 ltac:(lia) ltac:(clear - KSUM RSS1 RLA1 RBS1; first [lia | Z.div_mod_to_equations; lia])).
Qed.
End FLP.

Section FLG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HDEFL : deflate_in_cpsG4 RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_DPARAMS_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).

Local Notation PINVA' := (PINVA RT Σ0 L inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 me).
Local Notation PKLV' := (PKLV RT Σ0 PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation PKFL' := (PKFL RT Σ0 PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation PKE' := (PKE RT Σ0 PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Lemma stage_flA : forall (T : TSet) (Σc : rts RT) (k : Z) (lv strat : Z) (X : deflate_state),
  0 <= lv <= 9 -> 0 <= strat <= 4 ->
  defl_pathgA4 inp 5 (deflate_core X 5) X -> (cs_avail_in (ds_strm X) <> 0 -> 0 < zlength inp) ->
  ds_sym_end X = 49149 -> 0 <= ds_lookahead X ->
  0 <= ds_sym_next X -> 0 <= ds_match_available X -> ZA_DEFL_COSTG X 5 <= rt_credit RT Σc ->
  (length (cs_out_rev (ds_strm (fst (deflate_core X 5)))) <= length rest0)%nat ->
  (let X1 := fst (deflate_core X 5) in
   0 <= cs_avail_in (ds_strm X1) < 2^31 /\ 0 <= ds_strstart X1 < 2^32 /\ 0 <= ds_lookahead X1 < 2^32 /\ - 2^62 <= ds_block_start X1 < 2^62
   /\ - 5 <= snd (deflate_core X 5) <= 1) ->
  (forall Σ', snd (deflate_core X 5) = -2 ->
     PKE' T Σ' (k + za_wpost X (fst (deflate_core X 5)) (defl_forced_core X 5)) (-2) (fst (deflate_core X 5))) ->
  (forall Σ', snd (deflate_core X 5) <> -2 ->
     (cs_avail_in (ds_strm (fst (deflate_core X 5))) <> 0
      \/ (ds_strstart (fst (deflate_core X 5)) - ds_block_start (fst (deflate_core X 5))) + ds_lookahead (fst (deflate_core X 5)) <> 0) ->
     PKE' T Σ' (k + za_wpost X (fst (deflate_core X 5)) (defl_forced_core X 5)) (-5) (fst (deflate_core X 5))) ->
  (forall Σ', snd (deflate_core X 5) <> -2 -> cs_avail_in (ds_strm (fst (deflate_core X 5))) = 0 ->
     (ds_strstart (fst (deflate_core X 5)) - ds_block_start (fst (deflate_core X 5))) + ds_lookahead (fst (deflate_core X 5)) = 0 ->
     PKLV' T Σ' (k + za_wpost X (fst (deflate_core X 5)) (defl_forced_core X 5)) lv strat (fst (deflate_core X 5))) ->
  PKFL' T Σc k lv strat X.
Proof.
  intros T Σc k lv strat X RL9 RS4 PATH AVN SYE RLA SN0 MA0 CRc ROOMX FACTS K2 K5 KL.
  unfold PKFL. intros until c. intros SINV Hc. pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUTd & ROOMb & DIN).
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof LO as LO'. unfold ZA_DPARAMS_STACK, ZA_DEFL_STACK, RT_STACK in LO'.
  assert (EU96 : bv_unsigned (wz (sp_ + -96)) = sp_ + -96) by (apply unsigned_lit; lia).
  pose proof (io_no _ _ _ _ _ _ IO) as NO0.
  pose proof SAME as (EL & _).
  pose proof (parA_fl_call L sp_ gp (wz TP_A) s10 s11 lv strat x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x23 x24 x25 x28 x29 x30 x31 F fc m) as W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  apply (HDEFL Σc PMc (wz PA_FL_RA) (wz (sp_ + -96)) gp (wz TP_A) x5 x6 x7 (wz (dl_As L + 200)) (wz (dl_As L)) (wz (dl_S L)) (wz 5) (wz strat) x13 x14 x15 x16 x17
           (wz (dl_As L + 196)) (wz (dl_S L)) (wz SHB) (wz (Z.shiftr (dl_As L + 200) 3 + SHB)) (wz (Z.shiftr (dl_As L + 196) 3)) (wz lv) (wz strat) x25 s10 s11 x28 x29 x30 x31
           F fc m L X 5 inp rest0 lo FDO MST eq_refl eq_refl eq_refl).
  - split; [exists zp1, zp2, zp3, zresv; exact ZS| exact ST].
  - exact DIN.
  - exact OUTd.
  - rewrite EU96. exact ENV.
  - rewrite EU96. unfold ZA_DEFL_STACK, RT_STACK. lia.
  - exact CRc.
  - rewrite EU96. unfold dlay_below in *. lia.
  - eapply dio_sep_lower; [| exact IO]. rewrite EU96; lia.
  - eapply ino_same; [exact SAME| | exact INO]. rewrite EU96; lia.
  - rewrite EL. exact ONO.
  - unfold Z_BLOCK. lia.
  - exact SYE.
  - exact RLA.
  - exact SN0.
  - exact MA0.
  - exact PATH.
  - exact AVN.
  - exact ROOMX.
  - exact Hc1.
  - intros c2 (Σ' & Hc2 & SAME'). clear Hc1.
    destruct (ASTA_unpack RT Σ' _ _ c2 Hc2) as (ms2 & (v & m2 & RST & RA & PRESc & EV & DR2 & DOUT2) & Hc2'). clear Hc2.
    destruct RST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F2 & fc2 & ->).
    rewrite EU96 in RA, PRESc. unfold PA_FL_RA in Hc2'. rewrite (ret_pc_even 0x8e1b0) in Hc2' by lia.
    destruct DR2 as [ZS2 ST2]. destruct ZS2 as (zq1 & zq2 & zq3 & zqv & ZS2).
    pose proof (PINVA_callO RT AF Σ0 L inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 me LOS SPH LAY BEL IO INO Σc Σ' k
                  (za_wpost X (fst (deflate_core X 5)) (defl_forced_core X 5)) X
                  (fst (deflate_core X 5)) m m2 zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv j0 (slow_W L rest0 lo (sp_ + -96)) SINV RA SAME' PRESc
                  ltac:(intros x Hx; unfold slow_W in Hx |- *; cbn [outside] in Hx |- *; lia)
                  ltac:(intros x Hx; unfold slow_W; cbn [outside]; lia)
                  ST2 ZS2 DOUT2 (P.Z_slow_kit.box _ ROOMX)) as SINV2.
    subst v. rewrite Z_to_bv_mod64 in Hc2'.
    pose proof RA as (ART2 & MI2 & WM2 & STK2).
    pose proof SINV2 as (SAME2 & ENV2 & _).
    cbv zeta in FACTS. destruct FACTS as (RAI1 & RSS1 & RLA1 & RBS1 & RRC).
    revert RAI1 RSS1 RLA1 RBS1 RRC K2 K5 KL ST2 ZS2 SINV2 Hc2'. generalize (snd (deflate_core X 5)) as rc. generalize (fst (deflate_core X 5)) as X1.
    intros X1 rc RAI1 RSS1 RLA1 RBS1 RRC K2 K5 KL ST2 ZS2 SINV2 Hc2'.
    assert (LV2 : forall cc, In cc (dchunks L) -> In cc (rt_live RT Σ')) by exact (de_live _ _ _ _ _ _ ENV2).
    refine (KQP_close RT AF PMc MST T Σ' _ c2 _ Hc2').
    apply (parA_fl_post RT AF Σ' L lo sp_ gp (wz TP_A) s10 s11 lv strat m2 X1 zq1 zq2 zq3 zqv ltac:(lia) LOS SPH LAY BEL LV2 ART2 MI2
             (de_zsh _ _ _ _ _ _ ENV2) ST2 ZS2 _ rc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x25 t3 t4 t5 t6 F2 fc2 RAI1 RSS1 RLA1 RBS1 RRC RL9 RS4).
    + intros E2 y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31.
      apply evt_done. intros c3 Hc3.
      exact (K2 Σ' E2 y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 F2 fc2 m2 zq1 zq2 zq3 zqv j0 c3 SINV2 Hc3).
    + intros N2 HC y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31.
      apply evt_done. intros c3 Hc3.
      exact (K5 Σ' N2 HC y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 F2 fc2 m2 zq1 zq2 zq3 zqv j0 c3 SINV2 Hc3).
    + intros N2 A0 S0 y1 y5 y6 y7 y10 y13 y14 y15 y16 y17 y19 y23 y24 y25 y28 y29 y30 y31.
      apply evt_done. intros c3 Hc3.
      exact (KL Σ' N2 A0 S0 y1 y5 y6 y7 y10 y13 y14 y15 y16 y17 y19 y23 y24 y25 y28 y29 y30 y31 F2 fc2 m2 zq1 zq2 zq3 zqv j0 c3 SINV2 Hc3).
Qed.
End FLG.

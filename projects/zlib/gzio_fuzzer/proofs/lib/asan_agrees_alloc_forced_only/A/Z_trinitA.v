(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (STACK_SPAN as the guaranteed stack span). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_usage.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 149 of its 165 lines of code are new or changed and 373 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Z_trinitA.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit Zlib_iface D_libiface L_libA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit ZA_env Z_dimgA ZG_dkit ZA_trkit Z_trees_iface Z_trinitA_w.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import RetF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section TI.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.

Definition init_block_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (s : deflate_state) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = wz (dl_As L) -> tp = wz TP_A ->
  DST haI asegs m L s -> denvA RT Σ m L (bv_unsigned sp) lo -> lo + ZA_TRINIT_STACK <= bv_unsigned sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_INIT_BLOCK m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
            [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE)] 0 m
            (fun _ m' => DST haI asegs m' L (init_block s))).

Local Ltac ul := unfold ZA_TRINIT_STACK in *; unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Local Ltac agr_chunk AGR IN := cbn [cells_size csize Nat.add]; apply AGR; [intros x Hx; split; [right; right; left; apply (in_live_of _ _ _ _ IN); lia| lia]| ul| ul].

Lemma init_block_proofA : init_block_cpsA.
Proof using AF MSET.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L s lo FDO MST -> ETP ST ENV LOR.
  intros T c Hc Hk.
  destruct ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZS FRS LIBm].
  pose proof (st_lay _ _ _ _ _ _ ST) as LAY. pose proof (st_lens _ _ _ _ _ _ ST) as LENS.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. pose proof (af_sp0_win RT AF Σ m HA) as SPW.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 65536) (rt_live RT Σ)) by (apply LV; left; reflexivity).
  assert (INh : In (dl_Ah L, 65536) (rt_live RT Σ)) by (apply LV; right; left; reflexivity).
  assert (INp : In (dl_Ap L, 65536) (rt_live RT Σ)) by (apply LV; do 2 right; left; reflexivity).
  assert (INw : In (dl_Aw L, 65536) (rt_live RT Σ)) by (apply LV; do 3 right; left; reflexivity).
  pose proof (af_live_range RT AF Σ m _ _ HA INs) as (Ps & Bs & Ks).
  pose proof (la_sw _ _ LAY) as SEPw. pose proof (la_sp _ _ LAY) as SEPp. pose proof (la_sh _ _ LAY) as SEPh. pose proof (la_sb _ _ LAY) as SEPb.
  unfold apart in SEPw, SEPp, SEPh, SEPb.
  assert (LO16 : lo + 16 <= bv_unsigned sp) by ul.

  pose proof (ib_w1 RT AF Σ L LAY INs s lo ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                ST MI (af_client_consts RT AF Σ m HA) HA LOW LV STK LO16 TOP) as W.
  to_cps RT AF W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (u0 & u1 & u2 & ua3 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & j & h0 & h1 & h2 & h3 & h4 & m1 & -> & MU1 & WM1 & MI1 & ST1 & FR1
                                               & GA1 & GB1 & GC1 & Glt1 & Gdt1 & Gbt1 & Gblc1 & Gheap1 & Gdep1 & Gwin1 & Gprev1 & Ghead1 & Gpend1 & GD1 & WR2 & GD3) & Hc1'). clear Hc1.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 _ lo HA LOW MU1 WM1). apply wclient_cons; [intros x Hx; left; ul|].
    apply wclient_cons; [intros x Hx; right; right; left; exact (in_live_of _ _ _ _ INs Hx)| apply wclient_nil]. }
  assert (EU16 : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; ul).

  eapply (cps_realizes asegs _ _ T c1).
  { apply (MSET Σ PMc (wz IB_RET) (wz (bv_unsigned sp + -16)) gp (wz TP_A) u0 u1 u2 s0 s1 (wz (dl_As L + 5912)) (wz 0) (wz 20) ua3 (wz SHB) ua5 ua6 ua7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F fc m1 (dl_As L + 5912) 20 z8 lo FDO MST eq_refl eq_refl eq_refl); [ul| ul| | exact ART1| exact MI1|].
    - split; [intros _; split|split].
      + apply (acc_sub asegs m1 (dl_As L) 5968); [exact (proj2 (af_acc_live RT AF Σ m1 _ _ ART1 INs))| lia| lia].
      + left. exists (dl_As L), 5968. split; [exact INs| lia].
      + intros i Hi. right; right; left. apply (in_live_of _ _ _ _ INs). lia.
      + exact WR2.
    - unfold call_ok. rewrite EU16. split; [exact ST1|]. split; [exact LOW|]. split; [ul|]. split; [ul|].
      clear - AL LO16. Z.div_mod_to_equations. lia. }
  { rewrite <- ETP. exact Hc1'. }
  clear Hc1'. intros c2 Hc2. unfold icpt_post in Hc2.
  destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & ZB2) & Hc2'). clear Hc2.
  rewrite EU16 in ST2, PRES2.
  destruct RS2 as (v0 & v1 & v2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & F2 & ->).

  assert (AGR : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp + -16) x /\ ~ (dl_As L + 5912 <= x < dl_As L + 5912 + 20)) ->
                 0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m1 m2).
  { intros lo' hi' H Hl Hh. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp + -16) x /\ ~ (dl_As L + 5912 <= x < dl_As L + 5912 + 20)) m1 m2);
      [intros a (H1 & H2); exact (PRES2 a H1 H2)| exact Hl| exact Hh| exact H]. }
  apply (rw_cells_agree asegs m1 m2) in FR1; [| cbn [cells_size csize Nat.add]; apply AGR; [intros x Hx; split; [left; ul| ul]| ul| ul]].
  apply (dsA_agree asegs m1 m2 L s) in GA1; [| agr_chunk AGR INs].
  apply (dsB_agree haI asegs m1 m2 L s) in GB1; [| agr_chunk AGR INs].
  apply (dsC_agree asegs m1 m2 L s) in GC1; [| agr_chunk AGR INs].
  apply (dlt_agree asegs m1 m2 L (init_block s)) in Glt1; [| agr_chunk AGR INs].
  apply (ddt_agree asegs m1 m2 L (init_block s)) in Gdt1; [| agr_chunk AGR INs].
  apply (dbt_agree asegs m1 m2 L (init_block s)) in Gbt1; [| agr_chunk AGR INs].
  apply (dblc_agree asegs m1 m2 L s) in Gblc1; [| agr_chunk AGR INs].
  apply (dheap_agree asegs m1 m2 L s) in Gheap1; [| agr_chunk AGR INs].
  apply (ddep_agree asegs m1 m2 L s) in Gdep1; [| agr_chunk AGR INs].
  apply (dwin_agree asegs m1 m2 L s) in Gwin1; [| agr_chunk AGR INw].
  apply (dprev_agree asegs m1 m2 L s) in Gprev1; [| agr_chunk AGR INp].
  apply (dhead_agree asegs m1 m2 L s) in Ghead1; [| agr_chunk AGR INh].
  apply (dpend_agree asegs m1 m2 L s) in Gpend1; [| agr_chunk AGR INb].
  apply (rw_cells_agree asegs m1 m2) in GD1; [| agr_chunk AGR INs].
  apply (rw_cells_agree asegs m1 m2) in GD3; [| agr_chunk AGR INs].

  assert (GDm : rw_cells asegs m2 (dl_As L + 5912) [C8 (wz 0); C8 (wz 0); C4 (wz 0)]).
  { split; [split; [cbn; repeat split; exact I| exact ZB2]|]. cbn [cells_size csize Nat.add]. apply (wr_at_wmono' m1 m2 _ _ WR2 WM2). }
  assert (GD : rw_cells asegs m2 (dl_As L + 5881) (dsD_cells L (init_block s) h0 h1 h2 h3 h4)).
  { unfold dsD_cells, init_block, set_Freq, set_tree_fc, tree_fc; dsred.
    lazymatch goal with |- rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?rest) =>
      apply (proj2 (Zh_kit.rw_cells_app m2 (dl_As L + 5881) [c0; c1; c2; c3; c4; c5] (c6 :: c7 :: c8 :: rest))); split; [exact GD1|];
      cbn [cells_size csize Nat.add]; replace (dl_As L + 5881 + Z.of_nat 31) with (dl_As L + 5912) by lia;
      apply (proj2 (Zh_kit.rw_cells_app m2 (dl_As L + 5912) [c6; c7; c8] rest)); split; [exact GDm|];
      cbn [cells_size csize Nat.add]; replace (dl_As L + 5912 + Z.of_nat 20) with (dl_As L + 5932) by lia; exact GD3 end. }

  replace (ret_pc (wz IB_RET)) with (wz IB_RET) in Hc2' by (symmetry; apply ret_pc_even; [unfold IB_RET; lia| reflexivity]).
  assert (LOS : 0x7fff7f800000 <= lo) by ul.
  pose proof (ib_w2 lo j ra (wz IB_RET) sp gp (wz TP_A) v0 v1 v2 s0 s1 (wz (dl_As L + 5912)) w1 w2 w3 w4 w5 w6 w7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6 F2 fc m2
                FR1 ST2 MI2 LO16 TOP LOS) as W.
  to_cps RT AF W c2 Hc2' Σ MST. intros c3 Hc3.
  destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (-> & ST3) & Hc3'). clear Hc3.

  apply Hk. exists Σ. split; [| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity|]; lia]]]].
  eapply ASTA_conseq; [exact Hc3'|]. intros ms <-. exists (wz (dl_As L + 5912)), m2.
  split; [unfold ret_stF; rewrite ETP; do 16 eexists; reflexivity|].
  split; [split; [exact ART2| split; [exact MI2| split; [exact (wmono_trans asegs m m1 m2 WM1 WM2)| exact ST3]]]|].
  split.
  { intros a Ha Ho. cbn [outside] in Ho. rewrite (PRES2 a).
    - exact (MU1 a ltac:(cbn [outside]; lia)).
    - apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)); [exact Ha| auto| auto| lia].
    - lia. }
  constructor; [exact GA1| exact GB1| exact GC1| exists h0, h1, h2, h3, h4; exact GD| exact Glt1| exact Gdt1| exact Gbt1| exact Gblc1| exact Gheap1| exact Gdep1
               | exact Gwin1| exact Gprev1| exact Ghead1| exact Gpend1| close_lens_with LENS ltac:(unfold init_block, set_Freq, set_tree_fc, tree_fc)| exact LAY].
Qed.

Lemma denvA_munch : forall (Σ : rts RT) (m m' : mem) L sp lo W,
  denvA RT Σ m L sp lo -> dlay_okA haI L -> munch W m m' -> wmono asegs m m' -> mem_inv asegs m' -> stk asegs m' lo sp ->
  wclient W (rt_live RT Σ) (rt_frames RT Σ) lo -> disjoint_from W (shad (dl_S L)) 14 -> (forall x, in_ranges LIB_FP x -> outside W x) ->
  denvA RT Σ m' L sp lo.
Proof using AF.
  intros Σ m m' L sp lo W [HA MI STK LOW TOP AL SP0 LV FRM ZS FRS LIBm] LAY MU WM MI' STK' WC D DL.
  constructor; try assumption.
  - exact (ART_of_munch RT AF Σ m m' W lo HA LOW MU WM WC).
  - exact (zsh_munch asegs W m m' (dl_S L) 14 ZS MU D).
  - exact (LIB_A_of_munch m m' W LIBm MU DL).
Qed.

Theorem tr_init_proofA : init_block_cpsA -> tr_init_cpsA RT.
Proof using AF.
  intros IB Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L s lo FDO MST -> ETP ST ENV LOR.
  intros T c Hc Hk.
  pose proof ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZS FRS LIBm].
  assert (LAY : dlay_okA haI L) by (destruct ST; assumption).
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. pose proof (af_sp0_win RT AF Σ m HA) as SPW.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  pose proof (af_live_range RT AF Σ m _ _ HA INs) as (Ps & Bs & Ks).
  pose proof (la_zs _ _ LAY) as SHs. unfold sh_apart in SHs. pose proof (shad_range (dl_S L) ltac:(lia)) as SHR.
  assert (LO16 : lo + 16 <= bv_unsigned sp) by ul.

  pose proof (ti_w RT AF Σ L LAY INs s lo ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                ST MI (af_client_consts RT AF Σ m HA) HA LOW LV STK LO16 TOP) as W.
  unfold ZA_TR_INIT in Hc. change 636124 with Z_trinitA_w.ZA_TR_INIT in Hc.
  to_cps RT AF W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (b1 & b2 & b4 & b5 & m1 & -> & MU1 & WM1 & MI1 & ST1 & DST1) & Hc1'). clear Hc1.
  assert (ENV1 : denvA RT Σ m1 L (bv_unsigned sp) lo).
  { apply (denvA_munch Σ m m1 L (bv_unsigned sp) lo _ ENV LAY MU1 WM1 MI1 ST1).
    - apply wclient_cons; [intros x Hx; left; ul|]. apply wclient_cons; [intros x Hx; right; right; left; exact (in_live_of _ _ _ _ INs Hx)| apply wclient_nil].
    - cbn [disjoint_from]. unfold K_HIGH_SHADOW_hi in SHR. split; [left; ul| split; [lia| exact I]].
    - intros x Hx. pose proof (LIB_FP_range x Hx). cbn [outside]. unfold SEGTOP_A in *. lia. }

  eapply (cps_realizes asegs _ _ T c1).
  { apply (IB Σ PMc ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) b1 b2 (wz SHB) b4 b5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 L
             (set_bi_valid (set_bi_buf s 0) 0) lo FDO MST eq_refl ETP DST1 ENV1 LOR). }
  { exact Hc1'. }
  clear Hc1'. intros c2 (Σ' & Hc2 & SAME). apply Hk. exists Σ'. split; [| exact SAME].
  eapply ASTA_conseq; [exact Hc2|]. intros ms (v & m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & DST2). exists v, m2.
  split; [exact RS2|]. split; [split; [exact ART2| split; [exact MI2| split; [exact (wmono_trans asegs m m1 m2 WM1 WM2)| exact ST2]]]|].
  split; [| exact DST2].
  intros a Ha Ho. rewrite (PRES2 a Ha Ho). exact (MU1 a Ho).
Qed.
End TI.

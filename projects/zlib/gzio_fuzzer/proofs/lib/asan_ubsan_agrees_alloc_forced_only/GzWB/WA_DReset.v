(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the stack image is pimg under the run_ok premise, the auxv is the launch's pair list for either rseq case, and the stack region's lower bound is 4 MiB below the entry sp instead of 8 MiB; launch_auxv / vdso_text_base at the entry's stack pointer (LPS b84e73ef): the stack pieces and the auxv pair list are read at the section's own stack pointer; taken in part from projects/simdjson/fuzz_ondemand/proofs/lib/P/Drv_main_A.v, 90 lines within its lines 103-547. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_implementations/proofs/lib/P/Drv_main_A.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 274 of its 294 lines of code are new or changed and 590 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzWB/WA_DReset.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_adler32 ZG_dinit_kit Z_bkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import D_rlkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_dresetA Z_dresetA2 Z_dresetA3 Z_dresetA4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_dresetGA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzWB Require Import WA_RKeep WA_RKeep2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RetF.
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
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).

(** at wrap 2 / -2 the negation leaves wrap 2: [rk_wrap s] is [set_wrap s 2] *)
Lemma rk_wrap_gz_eq : forall s, ds_wrap s = 2 \/ ds_wrap s = -2 -> rk_wrap s = set_wrap s 2.
Proof.
  intros s [W|W]; unfold rk_wrap; rewrite W.
  - replace (2 <? 0) with false by reflexivity. destruct s; cbn in W; subst; reflexivity.
  - replace (-2 <? 0) with true by reflexivity. reflexivity.
Qed.

Section DR2GZ.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Hypothesis TRINIT : tr_init_cpsA RT.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Lemma stk_agree_pw : forall (m m' : mem) lo hi, stk bsegs m lo hi -> wmono bsegs m m' ->
  (forall x, lo <= x < hi -> m' (wa x) = m (wa x)) -> stk bsegs m' lo hi.
Proof.
  intros m m' lo hi (H1 & H2 & H) W P. split; [lia|]. split; [lia|]. intros a Ha.
  destruct (H a Ha) as [Hw (b & Hb)]. split; [apply W; exact Hw|]. exists b. unfold mrd in *. rewrite P by lia. exact Hb.
Qed.

Lemma dhead_set_matches : forall (m : mem) L Y v, dhead bsegs m L Y -> dhead bsegs m L (set_matches Y v).
Proof. intros m L Y v H. exact H. Qed.
Lemma dlens_set_matches : forall Y v, dlens Y -> dlens (set_matches Y v).
Proof. intros Y v H. destruct H. constructor; assumption. Qed.

(** 1.4: deflateReset's lm_init part also clears matches (0x86524), so the reset's state is [set_matches (LM X) 0];
    Z_dresetA4's [DST_LM] with that state *)
Lemma DST_LM14 : forall (m2 m5 : mem) L X k1 k2 k3 k4 k5 hd0 hd1 hd2 hd3 hd4,
  DST haI bsegs m2 L X -> (forall x, lm_keep L x -> m5 (wa x) = m2 (wa x)) ->
  rw_cells bsegs m5 (dl_As L) (dsA_cells L (set_matches (LM X) 0) k1 k2 k3 k4 k5) ->
  rw_cells bsegs m5 (dl_As L + 5881) (dsD_cells L (set_matches (LM X) 0) hd0 hd1 hd2 hd3 hd4) ->
  u8arr bsegs m5 (dl_Ah L) (repeat (Z_to_bv 8 0) (Z.to_nat 65534)) -> rw_cells bsegs m5 (dl_Ah L + 65534) [C2 (wz 0)] ->
  ds_hash_size X = 32768 -> DST haI bsegs m5 L (set_matches (LM X) 0).
Proof.
  intros m2 m5 L X k1 k2 k3 k4 k5 hd0 hd1 hd2 hd3 hd4 ST AG GA GD HZ HC EHX. open_DST ST.
  assert (G : forall lo hi, (forall x, lo <= x < hi -> lm_keep L x) -> agree_iv lo hi m2 m5) by (intros lo hi H a Ha; apply AG, H, Ha).
  constructor.
  - exists k1, k2, k3, k4, k5. exact GA.
  - apply (dsB_agree haI bsegs m2 m5 L); [exact GB| apply G; intros x Hx; unfold lm_keep; lia].
  - apply (dsC_agree bsegs m2 m5 L); [exact GC| apply G; intros x Hx; unfold lm_keep; lia].
  - exists hd0, hd1, hd2, hd3, hd4. exact GD.
  - apply (dlt_agree bsegs m2 m5 L); [exact Glt| apply G; intros x Hx; unfold lm_keep; lia].
  - apply (ddt_agree bsegs m2 m5 L); [exact Gdt| apply G; intros x Hx; unfold lm_keep; lia].
  - apply (dbt_agree bsegs m2 m5 L); [exact Gbt| apply G; intros x Hx; unfold lm_keep; lia].
  - apply (dblc_agree bsegs m2 m5 L); [exact Gblc| apply G; intros x Hx; unfold lm_keep; lia].
  - apply (dheap_agree bsegs m2 m5 L); [exact Gheap| apply G; intros x Hx; unfold lm_keep; lia].
  - apply (ddep_agree bsegs m2 m5 L); [exact Gdep| apply G; intros x Hx; unfold lm_keep; lia].
  - apply (dwin_agree bsegs m2 m5 L); [exact Gwin| apply G; intros x Hx; unfold lm_keep; lia].
  - apply (dprev_agree bsegs m2 m5 L); [exact Gprev| apply G; intros x Hx; unfold lm_keep; lia].
  - apply dhead_set_matches. exact (dhead_LM_cleared bsegs m5 L X EHX LENS HZ HC).
  - apply (dpend_agree bsegs m2 m5 L); [exact Gpend| apply G; intros x Hx; unfold lm_keep; lia].
  - apply dlens_set_matches. destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
    constructor; unfold LM, clear_hash; dsred; rewrite ?arr_len_fill, ?arr_len_set;
      [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| exact l11| exact l12| exact l13].
  - exact LAY.
Qed.

Theorem deflateReset_proofG_gz :
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (s : deflate_state)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (msg dt : word) (p3 : list byte) (adl resv : word) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = wz (dl_S L) -> tp = wz TP_A ->
  DSTi haI bsegs m L s -> rw_cells bsegs m (dl_S L) (zs_rawA (dl_As L) ni ai ti no ao to p1 p2 msg dt p3 adl resv) ->
  deflateStateCheck s = false -> (ds_wrap s = 2 \/ ds_wrap s = -2) -> 0 <= ds_level s <= 9 -> ds_w_size s = 32768 -> ds_hash_size s = 32768 ->
  denvA RT Σ m L (bv_unsigned sp) lo -> lo + ZA_DR_STACK <= bv_unsigned sp ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_DRESET m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (dr_W L lo (bv_unsigned sp)) 0 m
            (fun v m' => v = wz 0 /\ rw_cells bsegs m' (dl_S L) (zs_rawA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) (wz 2) p3 (wz 0) resv)
                         /\ DST haI bsegs m' L (set_matches (LM (rk14 (rk_wrap s))) 0))).
Proof.
  intros until lo. intros FDO MST -> -> ST0i ZS CHK WR HLV HW HH ENV DEPTH.
  intros T c Hc Hk.
  pose proof (denvA_geom RT AF Σ m L _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  pose proof ENV as ENV0. destruct ENV as [ART0 MI0 STK0 LOW TOP AL SP0 LV HOME ZSH FRM LIBm].
  unfold ZA_DR_STACK, RT_STACK in DEPTH.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (st_lay _ _ _ _ _ _ ST0i) as LAY. pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  destruct (la_s _ _ LAY) as (_ & _ & _ & HAs). destruct (la_h _ _ LAY) as (_ & _ & _ & HAh). cbn [di_top haI] in RS, HAs, HAh. unfold ZA_SEGTOP in RS, HAs, HAh.
  assert (G_LO : lo + 240 <= sp_) by lia.
  assert (BEL : dlay_below L lo sp_) by (unfold dlay_below; repeat split; lia).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (shome_range RT AF Σ m _ _ ART0 HOME) as (FR0 & FRr1).
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_Sh _ _ LAY) as SEP3. pose proof (la_sh _ _ LAY) as SEP2. pose proof (la_zS _ _ LAY) as SEP9.
  unfold apart, sh_apart in SEP1, SEP2, SEP3, SEP9.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  assert (INh : In (dl_Ah L, 65536) (rt_live RT Σ)) by (apply LV; right; left; reflexivity).
  assert (EU48 : bv_unsigned (wz (sp_ + -48)) = sp_ + -48) by (apply unsigned_lit; lia).
  assert (LIBR : forall x, in_ranges LIB_FP x -> 0x10000 <= x < SEGTOP_A) by (intros x Hx; exact (LIB_FP_range x Hx)). unfold SEGTOP_A in LIBR.

  pose proof (dr_w1 L lo sp_ gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m G_LO G_LOS G_SPH LAY
                ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc STK0 MI0 (af_client_consts RT AF Σ m ART0)) as W.
  rewrite <- ESP in W.
  walk_cps W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & x11 & -> & MU1 & WM1 & MI1 & ST1 & GAP1 & FR1) & Hc1'). clear Hc1.

  assert (WC1 : wclient [(lo, sp_)] (rt_live RT Σ) (rt_frames RT Σ) lo) by (apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia| apply wclient_nil]).
  pose proof (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1 WC1) as ART1.
  assert (ZS1 : rw_cells bsegs m1 (dl_S L) (zs_rawA (dl_As L) ni ai ti no ao to p1 p2 msg dt p3 adl resv)).
  { apply (rw_cells_agree bsegs m m1 _ _ ZS). apply (agree_iv_of_munch _ m m1 _ _ MU1); [lia| unfold zs_rawA, zs_pub; cbn [cells_size csize Nat.add app]; lia|].
    unfold zs_rawA, zs_pub. cbn [cells_size csize Nat.add app disjoint_from]. lia. }
  assert (DST1 : DSTi haI bsegs m1 L s).
  { apply (DSTi_agree haI bsegs m m1 L s ST0i). eapply (ag_blocks_munch haI); [exact LAY| exact MU1| ..]; cbn [disjoint_from]; lia. }
  assert (ZSH1 : zsh bsegs m1 (dl_S L) 14) by (apply (zsh_munch bsegs _ m m1 _ _ ZSH MU1); cbn [disjoint_from]; change (Z.of_nat 14) with 14; lia).
  assert (LIB1 : LIB_A m1) by (apply (LIB_A_of_munch m m1 _ LIBm MU1); intros x Hx; pose proof (LIBR x Hx); cbn [outside]; lia).
  assert (ENV1 : denvA RT Σ m1 L (bv_unsigned (wz (sp_ + -48))) lo).
  { rewrite EU48. constructor; try assumption.
    - unfold USTACK_TOP in *. lia.
    - clear - AL G_LO. subst sp_. Z.div_mod_to_equations. lia.
    - lia.
    }
  eapply (cps_realizes bsegs _ _ T c1).
  { apply (deflateResetKeep_proofA_gz RT AF TRINIT Σ PMc (wz 0x9c3f0) (wz (sp_ + -48)) gp (wz TP_A) t0 t1 t2 (wz (dl_S L)) (wz SHB) (wz (dl_S L)) x11 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 L s ni ai ti no ao to p1 p2 msg dt p3 adl resv lo FDO MST eq_refl eq_refl DST1 ZS1 CHK WR HLV ENV1).
    rewrite EU48. unfold ZA_RK_STACK, RT_STACK. lia. }
  { exact Hc1'. }
  clear Hc1'. intros c2 (Σ2 & Hc2 & SAME2).
  destruct (ASTA_unpack RT Σ2 _ _ c2 Hc2) as (ms2 & (v2 & m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & -> & ZS2 & DST2) & Hc2'). clear Hc2.
  destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & ->).
  rewrite EU48 in ST2, PRES2. rewrite (ret_pc_even 0x9c3f0) in Hc2' by lia.
  pose proof SAME2 as (LV2 & FRS2 & SP2 & CR2).
  rewrite (rk_wrap_gz_eq s WR) in *.
  set (X := rk14 (set_wrap s 2)) in *.
  assert (EWX : ds_w_size X = 32768) by (subst X; exact HW).
  assert (EHX : ds_hash_size X = 32768) by (subst X; exact HH).
  assert (RLX : 0 <= ds_level X <= 9) by (subst X; exact HLV).

  assert (PW2 : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -48) x /\ outside (rk_W L lo (sp_ + -48)) x) (bv_unsigned a) -> m2 a = m1 a)
    by (intros a [H1 H2]; exact (PRES2 a H1 H2)).
  assert (FR2 : rw_cells bsegs m2 (sp_ + -40) (drA_saved s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree bsegs m1 m2 _ _ FR1). apply (agree_iv_of_pw _ m1 m2 _ _ PW2); [lia| unfold drA_saved; cbn [cells_size csize Nat.add]; lia|].
    intros x Hx. unfold drA_saved in Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; unfold USTACK_TOP in *; lia| unfold rk_W; cbn [outside]; lia]. }
  assert (GAP2 : stk bsegs m2 (sp_ + -48) (sp_ + -40)).
  { apply (stk_agree_pw m1 m2 _ _ GAP1 WM2). intros x Hx. apply PW2. cbv beta. unfold wa. rewrite unsigned_lit by lia.
    split; [left; unfold USTACK_TOP in *; lia| unfold rk_W; cbn [outside]; lia]. }
  assert (ZSH2 : zsh bsegs m2 (dl_S L) 14).
  { eapply (shome_zsh_keep RT AF _ m1 m2 _ _ _ (dl_S L) HOME); [lia| exact ZSH1| eassumption| home_incl|]. intros a Ha Hfs.
    apply PRES2; unfold wa; rewrite unsigned_lit by lia.
    - right; right; right; right. exact Hfs.
    - pose proof (la_zs _ _ LAY) as Z1. unfold sh_apart in Z1. unfold rk_W. cbn [outside]. lia. }
  assert (LIB2 : LIB_A m2).
  { apply (LIB_A_loc m1 m2 LIB1). intros a Ha. apply PRES2; [right; left; exact (proj1 (LIB_img _ Ha))|].
    pose proof (LIBR _ Ha). unfold rk_W. cbn [outside]. lia. }
  clear PW2.

  assert (LVb : forall e, In e (dchunks L) -> In e (rt_live RT Σ2)) by (intros e He; rewrite LV2; apply LV; exact He).
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  assert (INs2 : In (dl_As L, 5968) (rt_live RT Σ2)) by (rewrite LV2; exact INs).
  assert (INh2 : In (dl_Ah L, 65536) (rt_live RT Σ2)) by (rewrite LV2; exact INh).
  assert (WC2 : wclient [(dl_As L, dl_As L + 212); (dl_Ah L + 65534, dl_Ah L + 65536)] (rt_live RT Σ2) (rt_frames RT Σ2) lo).
  { apply wclient_cons; [intros x Hx; right; right; left; exists (dl_As L), 5968; split; [exact INs2| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (dl_Ah L), 65536. split; [exact INh2| lia]. }
  assert (AM2 : forall m', munch [(dl_As L, dl_As L + 212); (dl_Ah L + 65534, dl_Ah L + 65536)] m2 m' -> wmono bsegs m2 m' -> ART RT Σ2 m')
    by (intros m' MU WM; exact (ART_of_munch RT AF Σ2 m2 m' _ lo ART2 LOW2 MU WM WC2)).
  pose proof DST2 as D2. destruct (st_A _ _ _ _ _ _ D2) as (h1 & h2 & h3 & h4 & h5 & GA2). pose proof (st_head _ _ _ _ _ _ D2) as Ghead2.
  destruct (st_D _ _ _ _ _ _ D2) as (hd0 & hd1 & hd2 & hd3 & hd4 & GD2). pose proof (st_lens _ _ _ _ _ _ D2) as LENS2. clear D2.
  pose proof (dr_w2 RT AF Σ2 L X lo sp_ gp (wz TP_A) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO G_LOS G_SPH LAY BEL LVb EWX EHX
                u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F2 fc2 m2 h1 h2 h3 h4 h5 MI2 AM2 ST2 ZSH2 (zs_rawA_state m2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ZS2) GA2 Ghead2) as W.
  unfold drR in W.
  walk_cps W c2 Hc2' Σ2 MST. intros c3 Hc3. clear Hc2'.
  destruct (ASTA_unpack RT Σ2 _ _ c3 Hc3) as (ms3 & (m3 & x13' & x14' & x15' & -> & MU3 & WM3 & MI3 & ST3 & GA3 & HB3 & HC3) & Hc3'). clear Hc3.

  pose proof (av16_zlength (ds_head X) 32768 ltac:(lia)) as LH.
  assert (LHB : Z.of_nat (length (firstn (Z.to_nat 65534) (u16s (av16 (ds_head X) 32768)))) = 65534) by (rewrite length_firstn, Nat.min_l by lia; lia).
  pose proof (AM2 m3 MU3 WM3) as ART3.
  apply (MSET Σ2 PMc (wz 0x9c4e8) (wz (sp_ + -48)) gp (wz TP_A) u0 u1 u2 (wz (dl_As L + 5928)) (wz SHB) (wz (dl_Ah L)) (wz 0) (wz 65534) x13' x14' x15' b6 b7
           (wz (dl_As L)) (wz 0) s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F2 fc2 m3 (dl_Ah L) 65534 (Z_to_bv 8 0) lo FDO MST).
  + reflexivity.
  + reflexivity.
  + reflexivity.
  + lia.
  + lia.
  + exact (checked_dst_live RT AF Σ2 m3 (wz (sp_ + -48)) (dl_Ah L) 65536 (dl_Ah L) 65534 ART3 INh2 ltac:(lia) ltac:(lia) ltac:(lia)).
  + exact ART3.
  + exact MI3.
  + unfold call_ok. rewrite EU48. split; [exact ST3|]. split; [exact LOW2|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
    clear - AL G_LO. subst sp_. Z.div_mod_to_equations. lia.
  + exact Hc3'.
  + intros c4 Hc4. clear Hc3'.
    destruct (ASTA_unpack RT Σ2 _ _ c4 Hc4) as (ms4 & (m4 & RS4 & (ART4 & MI4 & WM4 & ST4) & PRES4 & BZ4) & Hc4'). clear Hc4.
    (* the memset interceptor returns the caller's exact fcsr: 15 names, and the walk goes on with fc2 *)
    destruct RS4 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F4 & ->).
    rewrite EU48 in ST4, PRES4. rewrite (ret_pc_even 0x9c4e8) in Hc4' by lia.

    assert (PW4 : forall a : word, (fun x => aclient (rt_live RT Σ2) (rt_frames RT Σ2) (sp_ + -48) x /\ ~ (dl_Ah L <= x < dl_Ah L + 65534)) (bv_unsigned a) -> m4 a = m3 a)
      by (intros a [H1 H2]; exact (PRES4 a H1 H2)).
    assert (FR3 : rw_cells bsegs m3 (sp_ + -40) (drA_saved s3 s2 s1 s0 ra)).
    { apply (rw_cells_agree bsegs m2 m3 _ _ FR2). apply (agree_iv_of_munch _ m2 m3 _ _ MU3); [lia| unfold drA_saved; cbn [cells_size csize Nat.add]; lia|].
      unfold drA_saved. cbn [cells_size csize Nat.add disjoint_from]. lia. }
    assert (FR4 : rw_cells bsegs m4 (sp_ + -40) (drA_saved s3 s2 s1 s0 ra)).
    { apply (rw_cells_agree bsegs m3 m4 _ _ FR3). apply (agree_iv_of_pw _ m3 m4 _ _ PW4); [lia| unfold drA_saved; cbn [cells_size csize Nat.add]; lia|].
      intros x Hx. unfold drA_saved in Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; unfold USTACK_TOP in *; lia| lia]. }
    assert (GAP3 : stk bsegs m3 (sp_ + -48) (sp_ + -40)) by (apply (stk_transport_disjoint bsegs _ m2 m3 _ _ GAP2 MU3 WM3); cbn [disjoint_from]; lia).
    assert (GAP4 : stk bsegs m4 (sp_ + -48) (sp_ + -40)).
    { apply (stk_agree_pw m3 m4 _ _ GAP3 WM4). intros x Hx. apply PW4. cbv beta. unfold wa. rewrite unsigned_lit by lia.
      split; [left; unfold USTACK_TOP in *; lia| lia]. }
    assert (GA4 : rw_cells bsegs m4 (dl_As L) (dsA_cells L (set_window_size X 65536) h1 h2 h3 h4 h5)).
    { apply (rw_cells_agree bsegs m3 m4 _ _ GA3). apply (agree_iv_of_pw _ m3 m4 _ _ PW4); [lia| unfold dsA_cells; cbn [cells_size csize Nat.add]; lia|].
      intros x Hx. unfold dsA_cells in Hx. cbn [cells_size csize Nat.add] in Hx. split; [right; right; left; exists (dl_As L), 5968; split; [exact INs2| lia]| lia]. }
    assert (GD3 : rw_cells bsegs m3 (dl_As L + 5881) (dsD_cells L X hd0 hd1 hd2 hd3 hd4)).
    { apply (rw_cells_agree bsegs m2 m3 _ _ GD2). apply (agree_iv_of_munch _ m2 m3 _ _ MU3); [lia| unfold dsD_cells; cbn [cells_size csize Nat.add]; lia|].
      unfold dsD_cells. cbn [cells_size csize Nat.add disjoint_from]. lia. }
    assert (GD4 : rw_cells bsegs m4 (dl_As L + 5881) (dsD_cells L X hd0 hd1 hd2 hd3 hd4)).
    { apply (rw_cells_agree bsegs m3 m4 _ _ GD3). apply (agree_iv_of_pw _ m3 m4 _ _ PW4); [lia| unfold dsD_cells; cbn [cells_size csize Nat.add]; lia|].
      intros x Hx. unfold dsD_cells in Hx. cbn [cells_size csize Nat.add] in Hx. split; [right; right; left; exists (dl_As L), 5968; split; [exact INs2| lia]| lia]. }
    assert (HC4 : rw_cells bsegs m4 (dl_Ah L + 65534) [C2 (wz 0)]).
    { apply (rw_cells_agree bsegs m3 m4 _ _ HC3). apply (agree_iv_of_pw _ m3 m4 _ _ PW4); [lia| cbn [cells_size csize Nat.add]; lia|].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. split; [right; right; left; exists (dl_Ah L), 65536; split; [exact INh2| lia]| lia]. }
    assert (LIB4 : LIB_A m4).
    { apply (LIB_A_pres_ex _ _ _ _ _ m3 m4 (LIB_A_of_munch m2 m3 _ LIB2 MU3 ltac:(intros x Hx; pose proof (LIBR x Hx); cbn [outside]; lia)) PRES4).
      intros x Hx. pose proof (LIBR x Hx). lia. }

    assert (ZT4 : zsh bsegs m4 821088 20).
    { apply (zsh_of_acc m4 821088 20); [reflexivity| lia| cbn; lia|]. change (8 * Z.of_nat 20) with 160.
      apply (af_acc_static RT AF Σ2 m4 821088 160 ART4); [lia|]. intros i Hi. split; [apply client_static_intro; lia| lia]. }
    assert (WC4 : wclient [(dl_As L, dl_As L + 212); (dl_As L + 5928, dl_As L + 5936); (dl_As L + 5960, dl_As L + 5964)] (rt_live RT Σ2) (rt_frames RT Σ2) lo).
    { apply wclient_cons; [intros x Hx; right; right; left; exists (dl_As L), 5968; split; [exact INs2| lia]|].
      apply wclient_cons; [intros x Hx; right; right; left; exists (dl_As L), 5968; split; [exact INs2| lia]|].
      apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (dl_As L), 5968. split; [exact INs2| lia]. }
    assert (AM4 : forall m', munch [(dl_As L, dl_As L + 212); (dl_As L + 5928, dl_As L + 5936); (dl_As L + 5960, dl_As L + 5964)] m4 m' -> wmono bsegs m4 m' -> ART RT Σ2 m')
      by (intros m' MU WM; exact (ART_of_munch RT AF Σ2 m4 m' _ lo ART4 LOW2 MU WM WC4)).

    pose proof (dr_w3g RT AF AXF Σ2 L X lo sp_ gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO G_LOS G_SPH LAY BEL LVb RLX EWX EHX
                  w0 w1 w2 (wz (dl_Ah L)) d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 ra F4 fc2 m4 h1 h2 h3 h4 h5 hd0 hd1 hd2 hd3 hd4
                  MI4 AM4 FR4 ST4 GAP4 GA4 GD4 (LIB_A_configuration_table m4 LIB4) ZT4) as W.
    unfold drRg in W.
    walk_cps W c4 Hc4' Σ2 MST. intros c5 Hc5. clear Hc4'.
    apply Hk. exists Σ2. split; [| exact SAME2].
    eapply ASTA_conseq; [exact Hc5|]. intros ms (m5 & y11 & y12 & y13 & y14 & -> & MU5 & WM5 & MI5 & STK5 & (k1 & k2 & k3 & k4 & k5 & GA5) & (hd4' & GD5)).
    exists (wz 0), m5. split; [rewrite ESP; unfold ret_stF; do 16 eexists; reflexivity|].
    split.
    { split; [exact (AM4 m5 MU5 WM5)|]. split; [exact MI5|]. split; [| exact STK5].
      exact (wmono_trans _ _ _ _ WM1 (wmono_trans _ _ _ _ WM2 (wmono_trans _ _ _ _ WM3 (wmono_trans _ _ _ _ WM4 WM5)))). }
    split.
    { intros a Ha Ho. pose proof Ho as Ho'. unfold dr_W in Ho'. cbn [outside] in Ho'. destruct Ho' as (Ho1 & Ho2 & Ho3 & Ho4 & _).
      assert (Ha' : aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -48) (bv_unsigned a)) by (apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| auto| auto| lia]).
      assert (Ha2 : aclient (rt_live RT Σ2) (rt_frames RT Σ2) (sp_ + -48) (bv_unsigned a)) by (rewrite LV2, FRS2; exact Ha').
      rewrite (MU5 a) by (cbn [outside]; repeat split; lia).
      rewrite (PRES4 a); [| exact Ha2| lia].
      rewrite (MU3 a) by (cbn [outside]; repeat split; lia).
      rewrite (PRES2 a); [| exact Ha'| unfold rk_W; cbn [outside]; repeat split; lia].
      apply MU1. cbn [outside]. split; [lia| exact I]. }
    split; [reflexivity|].

    assert (ZS5 : rw_cells bsegs m5 (dl_S L) (zs_rawA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) (wz 2) p3 (wz 0) resv)).
    { apply (rw_cells_agree bsegs m2 m5 _ _ ZS2). intros x Hx. unfold zs_rawA, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
      unfold wa. rewrite (MU5 (wz x)) by (rewrite unsigned_lit by lia; cbn [outside]; repeat split; lia).
      rewrite (PRES4 (wz x)); [| rewrite unsigned_lit by lia; home_ac| rewrite unsigned_lit by lia; lia].
      apply MU3. rewrite unsigned_lit by lia. cbn [outside]. repeat split; lia. }
    split; [exact ZS5|].
    assert (HZ5 : u8arr bsegs m5 (dl_Ah L) (repeat (Z_to_bv 8 0) (Z.to_nat 65534))).
    { apply (u8arr_agree bsegs m4 m5).
      - split; [exact BZ4|]. rewrite repeat_length. replace (Z.of_nat (Z.to_nat 65534)) with 65534 by lia.
        apply (wr_at_transport bsegs m3 m4); [| exact WM4]. destruct HB3 as [_ HW3]. rewrite LHB in HW3. exact HW3.
      - rewrite repeat_length. apply (agree_iv_of_munch _ m4 m5 _ _ MU5); [lia| lia| cbn [disjoint_from]; lia]. }
    assert (HC5 : rw_cells bsegs m5 (dl_Ah L + 65534) [C2 (wz 0)]).
    { apply (rw_cells_agree bsegs m4 m5 _ _ HC4). apply (agree_iv_of_munch _ m4 m5 _ _ MU5); [lia| cbn [cells_size csize Nat.add]; lia| cbn [cells_size csize Nat.add disjoint_from]; lia]. }
    apply (DST_LM14 m2 m5 L X k1 k2 k3 k4 k5 hd0 hd1 hd2 hd3 hd4' DST2); [| exact GA5| exact GD5| exact HZ5| exact HC5| exact EHX].
    intros x Hx. unfold lm_keep in Hx.
    assert (EX : bv_unsigned (wa x) = x) by (unfold wa; apply unsigned_lit; lia).

    assert (STEP : forall p n, In (p, n) (rt_live RT Σ2) -> p <= x < p + n ->
                   (dl_As L + 212 <= x /\ (x < dl_As L + 5928 \/ dl_As L + 5936 <= x) /\ (x < dl_As L + 5960 \/ dl_As L + 5964 <= x) \/ x < dl_As L \/ dl_As L + 5968 <= x) ->
                   (x < dl_Ah L \/ dl_Ah L + 65536 <= x) -> m5 (wa x) = m2 (wa x)).
    { intros p n' INp Rx OA OH. clear Hx.
      rewrite (MU5 (wa x)) by (rewrite EX; cbn [outside]; repeat split; lia).
      rewrite (PRES4 (wa x)); [| rewrite EX; right; right; left; exists p, n'; split; [exact INp| lia]| rewrite EX; lia].
      apply MU3. rewrite EX. cbn [outside]. repeat split; lia. }
    destruct Hx as [Hx|[Hx|[Hx|Hx]]].
    - pose proof (la_sh _ _ LAY) as A1. unfold apart in A1. apply (STEP (dl_As L) 5968 INs2); lia.
    - pose proof (la_sw _ _ LAY) as A1. pose proof (la_wh _ _ LAY) as A2. unfold apart in A1, A2.
      apply (STEP (dl_Aw L) 65536 ltac:(apply LVb; do 3 right; left; reflexivity)); lia.
    - pose proof (la_sp _ _ LAY) as A1. pose proof (la_ph _ _ LAY) as A2. unfold apart in A1, A2.
      apply (STEP (dl_Ap L) 65536 ltac:(apply LVb; do 2 right; left; reflexivity)); lia.
    - pose proof (la_sb _ _ LAY) as A1. pose proof (la_hb _ _ LAY) as A2. unfold apart in A1, A2.
      apply (STEP (dl_Ab L) 65536 ltac:(apply LVb; left; reflexivity)); lia.
Qed.
End DR2GZ.

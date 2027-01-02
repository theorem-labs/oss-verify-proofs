(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/I_fprintf.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 113 of its 131 lines of code are new or changed and 1058 lines of the source are left out. *)
(* Modified by Theorem Labs, 2027-01: the faster step tactics of Lib/WalkMem.v are loaded. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_adler32 ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import D_rlkit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_dresetA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateReset14.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib Require Import asan_ubsan_halts_any_exit.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section RK2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRINIT : tr_init_cpsA RT.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Theorem deflateResetKeep_proofA :
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : dlay) (s : deflate_state)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (msg dt : word) (p3 : list byte) (adl resv : word) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = wz (dl_S L) -> tp = wz TP_A ->
  DSTi haI bsegs m L s -> rw_cells bsegs m (dl_S L) (zs_rawA (dl_As L) ni ai ti no ao to p1 p2 msg dt p3 adl resv) ->
  deflateStateCheck s = false -> 0 <= ds_wrap s <= 1 -> 0 <= ds_level s <= 9 ->
  denvA RT Σ m L (bv_unsigned sp) lo -> lo + ZA_RK_STACK <= bv_unsigned sp ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_DRESETKEEP m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (rk_W L lo (bv_unsigned sp)) 0 m
            (fun v m' => v = wz 0 /\ rw_cells bsegs m' (dl_S L) (zs_rawA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) (wz 2) p3 (wz 1) resv)
                         /\ DST haI bsegs m' L (rk14 s))).
Proof.
  intros until lo. intros FDO MST -> -> ST0i ZS CHK WR LVL ENV DEPTH. intros T c Hc Hk.
  pose proof (denvA_geom RT AF Σ m L _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  destruct ENV as [ART0 MI0 STK0 LOW TOP AL SP0 LV (f & k & INf & Ff1 & Ff2) ZSH FRM LIBm].
  unfold ZA_RK_STACK, RT_STACK in DEPTH.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (st_lay _ _ _ _ _ _ ST0i) as LAY. pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (G_LO : lo + 208 <= sp_) by lia.
  assert (BEL : dlay_below L lo sp_) by (unfold dlay_below; repeat split; lia).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_frames_range RT AF Σ m f k ART0 INf) as (FR0 & FRr1 & _). pose proof (fs_size_nonneg k) as FSZ.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zS _ _ LAY) as SEP9. unfold apart, sh_apart in SEP1, SEP9.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  assert (EU32 : bv_unsigned (wz (sp_ + -32)) = sp_ + -32) by (apply unsigned_lit; lia).

  assert (WC : wclient (rk_W L lo sp_) (rt_live RT Σ) (rt_frames RT Σ) lo).
  { unfold rk_W. apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
    apply wclient_cons; [intros x Hx; right; right; right; left; exists f, k; split; [exact INf| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (dl_As L), 5968. split; [exact INs| lia]. }
  assert (AM : forall m', munch (rk_W L lo sp_) m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU WM; exact (ART_of_munch RT AF Σ m m' _ lo ART0 LOW MU WM WC)).
  assert (LIBW : forall x, in_ranges LIB_FP x -> outside (rk_W L lo sp_) x).
  { intros x Hx. pose proof (LIB_FP_range x Hx). destruct (la_s _ _ LAY) as (_ & _ & _ & HAs). cbn [di_top haI] in RS, HAs.
    unfold rk_W. cbn [outside]. unfold SEGTOP_A, ZA_SEGTOP in *. repeat split; lia. }

  pose proof (rk_w1 RT AF Σ L s lo sp_ ni ai ti no ao to p1 p2 msg dt p3 adl resv gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m
                G_LO G_LOS G_SPH LAY BEL LOW LV AM CHK WR LVL ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
                STK0 MI0 (af_client_consts RT AF Σ m ART0) ST0i ZS ZSH) as W.
  rewrite <- ESP in W.
  walk_cps W c Hc Σ MST. intros c3 Hc3.
  destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m3 & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y28 & y29 & y30 & y31 & F3 & fc3 & -> & MU3 & WM3 & MI3 & ST3 & FR3 & ZS3 & ZSH3 & DST3 & MT3) & Hc3'). clear Hc3.

  assert (LIB3 : LIB_A m3).
  { apply (LIB_A_of_munch m m3 _ LIBm MU3). exact LIBW. }
  assert (ENV3 : denvA RT Σ m3 L (bv_unsigned (wz (sp_ + -32))) lo).
  { rewrite EU32. constructor; try assumption.
    - exact (AM m3 MU3 WM3).
    - unfold USTACK_TOP in *. lia.
    - clear - AL G_LO. subst sp_. Z.div_mod_to_equations. lia.
    - lia.
    - exists f, k. split; [exact INf| split; [exact Ff1| exact Ff2]]. }
  eapply (cps_realizes bsegs _ _ T c3).
  { apply (TRINIT Σ PMc (wz 0x8791c) (wz (sp_ + -32)) gp (wz TP_A) y5 y6 y7 (wz (dl_As L)) (wz SHB) (wz (dl_As L)) y11 y12 y13 y14 y15 y16 y17
             y18 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31 F3 fc3 m3 L (set_gzhead (RK0 s) 0) lo
             FDO MST eq_refl eq_refl DST3 ENV3). rewrite EU32. unfold ZA_TRINIT_STACK, RT_STACK. lia. }
  { exact Hc3'. }
  clear Hc3'. intros c4 (Σ4 & Hc4 & SAME4).
  destruct (ASTA_unpack RT Σ4 _ _ c4 Hc4) as (ms4 & (v4 & m4 & RS4 & (ART4 & MI4 & WM4 & ST4) & PRES4 & DST4) & Hc4'). clear Hc4.
  destruct RS4 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F4 & fc4 & ->).
  rewrite EU32 in ST4, PRES4. rewrite (ret_pc_even 0x8791c) in Hc4' by lia.
  pose proof SAME4 as (LV4 & FRS4 & SP4 & CR4).

  assert (PW4 : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -32) x /\ outside [(lo, sp_ + -32); (dl_As L, dl_As L + DS_SIZE)] x) (bv_unsigned a) -> m4 a = m3 a)
    by (intros a [H1 H2]; exact (PRES4 a H1 H2)).
  assert (FR4 : rw_cells bsegs m4 (sp_ + -32) (rkA_saved s2 s1 s0 ra)).
  { apply (rw_cells_agree bsegs m3 m4 _ _ FR3). apply (agree_iv_of_pw _ m3 m4 _ _ PW4); [lia| |].
    - unfold rkA_saved. cbn [cells_size csize Nat.add]. lia.
    - intros x Hx. unfold rkA_saved in Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; unfold USTACK_TOP in *; lia| cbn [outside]; lia]. }
  assert (ZS4 : rw_cells bsegs m4 (dl_S L) (zs_rawA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) (wz 2) p3 (wz 1) resv)).
  { apply (rw_cells_agree bsegs m3 m4 _ _ ZS3). apply (agree_iv_of_pw _ m3 m4 _ _ PW4); [lia| |].
    - unfold zs_rawA, zs_pub. cbn [cells_size csize Nat.add app]. lia.
    - intros x Hx. unfold zs_rawA, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
      split; [right; right; right; left; exists f, k; split; [exact INf| lia]| cbn [outside]; lia]. }

  (* the tail stores from _tr_init's return (0x87924) to the merge 0x879dc, at Σ4
     (TRINIT's same live list, frames and sp0) *)
  assert (LV4' : forall e, In e (dchunks L) -> In e (rt_live RT Σ4)) by (intros e He; rewrite LV4; apply LV; exact He).
  assert (LOW4 : rt_sp0 RT Σ4 - STACK_WIN <= lo) by (rewrite SP4; exact LOW).
  assert (WC4 : wclient (rk_W L lo sp_) (rt_live RT Σ4) (rt_frames RT Σ4) lo) by (rewrite LV4, FRS4; exact WC).
  assert (AM4 : forall m', munch (rk_W L lo sp_) m4 m' -> wmono bsegs m4 m' -> ART RT Σ4 m')
    by (intros m' MU WM; exact (ART_of_munch RT AF Σ4 m4 m' _ lo ART4 LOW4 MU WM WC4)).
  pose proof (rk_w2 RT AF Σ4 L lo sp_ gp (wz TP_A) s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO G_LOS G_SPH LAY BEL LOW4 LV4'
                (tr_init (set_gzhead (RK0 s) 0)) (if ds_level (RK0 s) =? 0 then ds_matches (RK0 s) else 0) y18
                w0 w1 w2 v4 d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 F4 fc4 m4 MI4 AM4 ST4 DST4 MT3) as W.
  walk_cps W c4 Hc4' Σ4 MST. intros c5 Hc5. clear Hc4'.
  destruct (ASTA_unpack RT Σ4 _ _ c5 Hc5) as (ms5 & (m5 & z10 & z12 & -> & MU5 & MUa5 & WM5 & MI5 & ST5 & DST5) & Hc5'). clear Hc5.
  pose proof (AM4 m5 MU5 WM5) as ART5.
  assert (FR5 : rw_cells bsegs m5 (sp_ + -32) (rkA_saved s2 s1 s0 ra)).
  { apply (rw_cells_agree bsegs m4 m5 _ _ FR4). apply (agree_iv_of_munch _ m4 m5 _ _ MUa5); [lia| unfold rkA_saved; cbn [cells_size csize Nat.add]; lia|].
    unfold rkA_saved. cbn [cells_size csize Nat.add disjoint_from]. lia. }
  assert (ZS5 : rw_cells bsegs m5 (dl_S L) (zs_rawA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) (wz 2) p3 (wz 1) resv)).
  { apply (rw_cells_agree bsegs m4 m5 _ _ ZS4). apply (agree_iv_of_munch _ m4 m5 _ _ MUa5); [lia| unfold zs_rawA, zs_pub; cbn [cells_size csize Nat.add app]; lia|].
    unfold zs_rawA, zs_pub. cbn [cells_size csize Nat.add app disjoint_from]. lia. }

  pose proof (rk_w3 lo sp_ gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO G_LOS G_SPH
                (wz 0x8791c) w0 w1 w2 (wz (dl_As L)) (wz SHB) z10 z12 d3 d4 d5 d6 d7 y18 w3 w4 w5 w6 ra F4 fc4 m5 MI5 FR5 ST5) as W.
  walk_cps W c5 Hc5' Σ4 MST. intros c6 Hc6. clear Hc5'.
  apply Hk. exists Σ4. split; [| exact SAME4].
  eapply ASTA_conseq; [exact Hc6|]. intros ms (e1 & e2 & e3 & e4 & e5 & e6 & e7 & -> & STK6).
  exists (wz 0), m5. split; [rewrite ESP; unfold ret_st; do 16 eexists; reflexivity|].
  split; [split; [exact ART5| split; [exact MI5| split; [exact (wmono_trans _ _ _ _ WM3 (wmono_trans _ _ _ _ WM4 WM5))| exact STK6]]]|].
  split.
  { intros a Ha Ho. pose proof Ho as Ho'. unfold rk_W in Ho'. cbn [outside] in Ho'. destruct Ho' as (Ho1 & Ho2 & Ho3 & _).
    assert (Ha' : aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -32) (bv_unsigned a)) by (apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| auto| auto| lia]).
    rewrite (MU5 a) by (cbn [outside]; repeat split; lia).
    rewrite (PRES4 a); [| exact Ha'| cbn [outside]; repeat split; lia].
    apply MU3. exact Ho. }
  split; [reflexivity|]. split; [exact ZS5| exact DST5].
Qed.
End RK2.

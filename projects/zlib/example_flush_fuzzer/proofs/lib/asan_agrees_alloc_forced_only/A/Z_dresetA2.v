(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: the faster step tactics of Lib/WalkMem.v are loaded; comments are brought up to
   date. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_adler32 ZG_dinit_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import D_rlkit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Z_dresetA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require DeflateReset14.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section RK2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Hypothesis TRINIT : tr_init_cpsA RT.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Lemma zeros16_cells : forall (m : mem) A, bytes_at asegs m A (repeat (Z_to_bv 8 0) (Z.to_nat 16)) -> wr_at asegs m A 16 ->
  rw_cells asegs m A [C8 (wz 0); C8 (wz 0)].
Proof.
  intros m A B W. apply (rw_cells_recast m A [CB 16 (repeat (Z_to_bv 8 0) 16)]).
  - split; [split; [cbn; split; [reflexivity| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; exact B]| cbn [cells_size csize]; exact W].
  - cbn. repeat split; reflexivity.
  - vm_compute. reflexivity.
Qed.

Theorem deflateResetKeep_proofA :
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : dlay) (s : deflate_state)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (msg dt : word) (p3 : list byte) (adl resv : word) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = wz (dl_S L) -> tp = wz TP_A ->
  DSTi haI asegs m L s -> rw_cells asegs m (dl_S L) (zs_rawA (dl_As L) ni ai ti no ao to p1 p2 msg dt p3 adl resv) ->
  deflateStateCheck s = false -> 0 <= ds_wrap s <= 1 -> 0 <= ds_level s <= 9 ->
  denvA RT Σ m L (bv_unsigned sp) lo -> lo + ZA_RK_STACK <= bv_unsigned sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_DRESETKEEP m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (rk_W L lo (bv_unsigned sp)) 0 m
            (fun v m' => v = wz 0 /\ rw_cells asegs m' (dl_S L) (zs_rawA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) (wz 2) p3 (wz 1) resv)
                         /\ DST haI asegs m' L (DeflateReset14.rk14 s))).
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
  assert (EU48 : bv_unsigned (wz (sp_ + -48)) = sp_ + -48) by (apply unsigned_lit; lia).

  assert (WC : wclient (rk_W L lo sp_) (rt_live RT Σ) (rt_frames RT Σ) lo).
  { unfold rk_W. apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
    apply wclient_cons; [intros x Hx; right; right; right; left; exists f, k; split; [exact INf| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (dl_As L), 5968. split; [exact INs| lia]. }
  assert (AM : forall m', munch (rk_W L lo sp_) m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU WM; exact (ART_of_munch RT AF Σ m m' _ lo ART0 LOW MU WM WC)).
  assert (LIBW : forall x, in_ranges LIB_FP x -> outside (rk_W L lo sp_) x).
  { intros x Hx. pose proof (LIB_FP_range x Hx). destruct (la_s _ _ LAY) as (_ & _ & _ & HAs). cbn [di_top haI] in RS, HAs.
    unfold rk_W. cbn [outside]. unfold SEGTOP_A, ZA_SEGTOP in *. repeat split; lia. }

  pose proof (rk_w1 RT AF Σ L s lo sp_ ni ai ti no ao to p1 p2 msg dt p3 adl resv gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m
                G_LO G_LOS G_SPH LAY BEL LOW LV AM CHK WR ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
                STK0 MI0 (af_client_consts RT AF Σ m ART0) ST0i ZS ZSH) as W.
  rewrite <- ESP in W.
  walk_cps W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & x13 & x14 & -> & MU1 & WM1 & MI1 & ST1 & FR1 & ZS1 & ZSH1 & DST1) & Hc1'). clear Hc1.

  assert (WRS1 : wr_at asegs m1 (dl_S L + 40) 16).
  { apply (wr_at_sub m1 (dl_S L) 112); [| lia| lia| lia]. apply (rw_cells_wr_at asegs m1 (dl_S L) _ 112 ZS1). unfold zs_rawA, zs_pub. cbn [cells_size csize app Nat.add]. lia. }
  apply (MSET Σ PMc (wz 0x873a8) (wz (sp_ + -48)) gp (wz TP_A) t0 t1 t2 (wz (dl_S L + 56)) (wz (dl_S L + 88))
           (wz (dl_S L + 40)) (wz 0) (wz 16) x13 x14 a5 a6 a7 (wz SHB) (wz (dl_S L)) (wz (Z.shiftr (dl_S L + 56) 3 + SHB)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m1 (dl_S L + 40) 16 (Z_to_bv 8 0) lo FDO MST).
  + reflexivity.
  + reflexivity.
  + reflexivity.
  + lia.
  + lia.
  + split; [| split].
    * intros _. split.
      -- apply (acc_sub asegs m1 (dl_S L) 112); [| lia| lia]. change 112 with (8 * Z.of_nat 14). apply (acc_of_zsh m1 (dl_S L) 14); [lia| lia| exact ZSH1].
      -- right; left. exists f, k. split; [exact INf| lia].
    * intros i Hi. rewrite EU48. right; right; right; left. exists f, k. split; [exact INf| lia].
    * exact WRS1.
  + exact (AM m1 MU1 WM1).
  + exact MI1.
  + unfold call_ok. rewrite EU48. split; [exact ST1|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
    clear - AL G_LO. subst sp_. Z.div_mod_to_equations. lia.
  + exact Hc1'.
  + intros c2 Hc2. clear Hc1'.
    destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & BZ2) & Hc2'). clear Hc2.
    destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & ->).
    rewrite EU48 in ST2, PRES2. rewrite (ret_pc_even 0x873a8) in Hc2' by lia.

    set (dd := dl_S L + 40) in *.
    assert (PW : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -48) x /\ ~ (dd <= x < dd + 16)) (bv_unsigned a) -> m2 a = m1 a)
      by (intros a [H1 H2]; exact (PRES2 a H1 H2)).
    assert (FR2 : rw_cells asegs m2 (sp_ + -48) (rkA_saved s4 s3 s2 s1 s0 ra)).
    { apply (rw_cells_agree asegs m1 m2 _ _ FR1). apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| |].
      - unfold rkA_saved. cbn [cells_size csize Nat.add]. lia.
      - intros x Hx. unfold rkA_saved in Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; unfold USTACK_TOP in *; lia| lia]. }
    assert (ZSH2 : zsh asegs m2 (dl_S L) 14).
    { apply (zsh_agree asegs m1 m2 (dl_S L) 14 ZSH1). intros a Ha. change (Z.of_nat 14) with 14 in Ha.
      apply PRES2; unfold wa; rewrite unsigned_lit by lia.
      - right; right; right; right. exists f, k. split; [exact INf|].
        pose proof (shad_mono f (dl_S L) Ff1). pose proof (shad_mono (dl_S L + 8 * 14) (f + fs_size k) ltac:(lia)) as M2.
        rewrite (shad_add8 (dl_S L) 14) in M2 by lia. lia.
      - lia. }
    assert (DST2 : DSTi haI asegs m2 L s).
    { apply (DSTi_agree haI asegs m1 m2 L s DST1). apply (ag_blocks_of_pw haI _ m1 m2 L LAY PW).
      intros x Hx. destruct (in_dchunks L x Hx) as (q & qn & INq & Rq). split.
      - right; right; left. exists q, qn. split; [apply LV; exact INq| exact Rq].
      - pose proof (la_Sw _ _ LAY) as S1. pose proof (la_Sp _ _ LAY) as S2. pose proof (la_Sh _ _ LAY) as S3. pose proof (la_Sb _ _ LAY) as S4.
        unfold apart in S1, S2, S3, S4. unfold in_dblocks in Hx. lia. }

    assert (ZS2 : rw_cells asegs m2 (dl_S L) (zs_rawA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) dt p3 adl resv)).
    { unfold zs_rawA, zs_pub in ZS1 |- *. cbn [app] in ZS1 |- *.
      lazymatch type of ZS1 with rw_cells _ _ _ (?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?c9 :: ?rest) =>
        change (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: rest) with ([c1; c2; c3; c4; c5; c6; c7] ++ [c8; c9] ++ rest) in ZS1 end.
      lazymatch goal with |- rw_cells _ _ _ (?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?c9 :: ?rest) =>
        change (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: rest) with ([c1; c2; c3; c4; c5; c6; c7] ++ [c8; c9] ++ rest) end.
      apply rw_cells_app in ZS1. destruct ZS1 as [Z1 Z23]. apply rw_cells_app in Z23. destruct Z23 as [_ Z3].
      cbn [cells_size csize Nat.add app] in Z3.
      apply rw_cells_app. split.
      { apply (rw_cells_agree asegs m1 m2 _ _ Z1). apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| cbn [cells_size csize Nat.add]; lia|].
        intros x Hx. cbn [cells_size csize Nat.add] in Hx. split; [right; right; right; left; exists f, k; split; [exact INf| lia]| lia]. }
      apply rw_cells_app. cbn [cells_size csize Nat.add app]. split.
      { replace (dl_S L + 40) with dd by reflexivity. apply zeros16_cells; [exact BZ2| exact (wr_at_transport asegs m1 m2 _ _ WRS1 WM2)]. }
      apply (rw_cells_agree asegs m1 m2 _ _ Z3). apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| cbn [cells_size csize Nat.add]; lia|].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. split; [right; right; right; left; exists f, k; split; [exact INf| lia]| lia]. }
    assert (LIB2 : LIB_A m2).
    { apply (LIB_A_pres_ex _ _ _ _ _ m1 m2 (LIB_A_of_munch m m1 _ LIBm MU1 LIBW) PRES2).
      intros x Hx. pose proof (LIB_FP_range x Hx). cbn [di_top haI] in RS. unfold SEGTOP_A, ZA_SEGTOP in *. lia. }
    clear PW WRS1 BZ2 FR1 ZS1 ZSH1 DST1.

    assert (WC2 : wclient [(lo, sp_ + -48); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968)] (rt_live RT Σ) (rt_frames RT Σ) lo).
    { apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
      apply wclient_cons; [intros x Hx; right; right; right; left; exists f, k; split; [exact INf| lia]|].
      apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (dl_As L), 5968. split; [exact INs| lia]. }
    assert (AM2 : forall m', munch [(lo, sp_ + -48); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968)] m2 m' -> wmono asegs m2 m' -> ART RT Σ m')
      by (intros m' MU WM; exact (ART_of_munch RT AF Σ m2 m' _ lo ART2 LOW MU WM WC2)).
    (* 1.4: to _tr_init's entry (gzhead := 0; s1 = the level-0 matches), TRINIT on that state, the 1.4 tail stores
       from its return (0x87540) to the merge 0x875f8, then the epilogue rk_w3 (wrap 0..1) *)
    pose proof (rk_w2 RT AF Σ L s lo sp_ ni ai no ao p1 p2 dt p3 adl resv gp (wz TP_A) s5 s6 s7 s8 s9 s10 s11 G_LO G_LOS G_SPH LAY BEL LOW LV CHK WR LVL
                  u0 u1 u2 (wz (dl_S L + 40)) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F2 fc2 m2 MI2 AM2 ST2 ZS2 ZSH2 DST2) as W. unfold rkR in W.
    walk_cps W c2 Hc2' Σ MST. intros c3 Hc3. clear Hc2'.
    destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m3 & y5 & y6 & y7 & y9 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & F3 & fc3 & -> & MU3 & WM3 & MI3 & ST3 & ZS3 & ZSH3 & DST3 & MT3) & Hc3'). clear Hc3.

    assert (LIB3 : LIB_A m3).
    { apply (LIB_A_of_munch m2 m3 _ LIB2 MU3). intros x Hx. pose proof (LIB_FP_range x Hx). destruct (la_s _ _ LAY) as (_ & _ & _ & HAs).
      cbn [di_top haI] in RS, HAs. cbn [outside]. unfold SEGTOP_A, ZA_SEGTOP in *. repeat split; lia. }
    assert (ENV3 : denvA RT Σ m3 L (bv_unsigned (wz (sp_ + -48))) lo).
    { rewrite EU48. constructor; try assumption.
      - exact (AM2 m3 MU3 WM3).
      - unfold USTACK_TOP in *. lia.
      - clear - AL G_LO. subst sp_. Z.div_mod_to_equations. lia.
      - lia.
      - exists f, k. split; [exact INf| split; [exact Ff1| exact Ff2]]. }
    eapply (cps_realizes asegs _ _ T c3).
    { apply (TRINIT Σ PMc (wz 0x87540) (wz (sp_ + -48)) gp (wz TP_A) y5 y6 y7 (wz (dl_As L)) y9 (wz (dl_As L)) y11 y12 y13 y14 y15 y16 y17
               (wz SHB) (wz (dl_S L)) (wz (Z.shiftr (dl_S L + 56) 3 + SHB)) s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31 F3 fc3 m3 L (set_gzhead (RK0 s) 0) lo
               FDO MST eq_refl eq_refl DST3 ENV3). rewrite EU48. unfold ZA_TRINIT_STACK, RT_STACK. lia. }
    { exact Hc3'. }
    clear Hc3'. intros c4 (Σ4 & Hc4 & SAME4).
    destruct (ASTA_unpack RT Σ4 _ _ c4 Hc4) as (ms4 & (v4 & m4 & RS4 & (ART4 & MI4 & WM4 & ST4) & PRES4 & DST4) & Hc4'). clear Hc4.
    destruct RS4 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F4 & fc4 & ->).
    rewrite EU48 in ST4, PRES4. rewrite (ret_pc_even 0x87540) in Hc4' by lia.
    pose proof SAME4 as (LV4 & FRS4 & SP4 & CR4).

    assert (FR3 : rw_cells asegs m3 (sp_ + -48) (rkA_saved s4 s3 s2 s1 s0 ra)).
    { apply (rw_cells_agree asegs m2 m3 _ _ FR2). apply (agree_iv_of_munch _ m2 m3 _ _ MU3); [lia| unfold rkA_saved; cbn [cells_size csize Nat.add]; lia|].
      unfold rkA_saved. cbn [cells_size csize Nat.add disjoint_from]. lia. }
    assert (PW4 : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -48) x /\ outside [(lo, sp_ + -48); (dl_As L, dl_As L + DS_SIZE)] x) (bv_unsigned a) -> m4 a = m3 a)
      by (intros a [H1 H2]; exact (PRES4 a H1 H2)).
    assert (FR4 : rw_cells asegs m4 (sp_ + -48) (rkA_saved s4 s3 s2 s1 s0 ra)).
    { apply (rw_cells_agree asegs m3 m4 _ _ FR3). apply (agree_iv_of_pw _ m3 m4 _ _ PW4); [lia| |].
      - unfold rkA_saved. cbn [cells_size csize Nat.add]. lia.
      - intros x Hx. unfold rkA_saved in Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; unfold USTACK_TOP in *; lia| cbn [outside]; lia]. }
    assert (ZS4 : rw_cells asegs m4 (dl_S L) (zs_rawA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) (wz 2) p3 (wz 1) resv)).
    { apply (rw_cells_agree asegs m3 m4 _ _ ZS3). apply (agree_iv_of_pw _ m3 m4 _ _ PW4); [lia| |].
      - unfold zs_rawA, zs_pub. cbn [cells_size csize Nat.add app]. lia.
      - intros x Hx. unfold zs_rawA, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
        split; [right; right; right; left; exists f, k; split; [exact INf| lia]| cbn [outside]; lia]. }

    (* 1.4: the tail, at Σ4 (TRINIT's same live list, frames and sp0) *)
    assert (LV4' : forall e, In e (dchunks L) -> In e (rt_live RT Σ4)) by (intros e He; rewrite LV4; apply LV; exact He).
    assert (LOW4 : rt_sp0 RT Σ4 - STACK_WIN <= lo) by (rewrite SP4; exact LOW).
    assert (WC4 : wclient [(lo, sp_ + -48); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968)] (rt_live RT Σ4) (rt_frames RT Σ4) lo).
    { rewrite LV4, FRS4.
      apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
      apply wclient_cons; [intros x Hx; right; right; right; left; exists f, k; split; [exact INf| lia]|].
      apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (dl_As L), 5968. split; [exact INs| lia]. }
    assert (AM4 : forall m', munch [(lo, sp_ + -48); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968)] m4 m' -> wmono asegs m4 m' -> ART RT Σ4 m')
      by (intros m' MU WM; exact (ART_of_munch RT AF Σ4 m4 m' _ lo ART4 LOW4 MU WM WC4)).
    pose proof (rk_w2_tail RT AF Σ4 L lo sp_ gp (wz TP_A) s5 s6 s7 s8 s9 s10 s11 G_LO G_LOS G_SPH LAY BEL LOW4 LV4'
                  (tr_init (set_gzhead (RK0 s) 0))
                  (if ds_level (RK0 s) =? 0 then ds_matches (RK0 s) else 0) y9
                  w0 w1 w2 v4 d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 F4 fc4 m4 MI4 AM4 ST4 DST4 MT3) as W. unfold rkR in W.
    walk_cps W c4 Hc4' Σ4 MST. intros c5 Hc5. clear Hc4'.
    destruct (ASTA_unpack RT Σ4 _ _ c5 Hc5) as (ms5 & (m5 & z11 & z12 & -> & MU5 & MUa5 & WM5 & MI5 & ST5 & DST5) & Hc5'). clear Hc5.
    pose proof (AM4 m5 MU5 WM5) as ART5.
    assert (FR5 : rw_cells asegs m5 (sp_ + -48) (rkA_saved s4 s3 s2 s1 s0 ra)).
    { apply (rw_cells_agree asegs m4 m5 _ _ FR4). apply (agree_iv_of_munch _ m4 m5 _ _ MUa5); [lia| unfold rkA_saved; cbn [cells_size csize Nat.add]; lia|].
      unfold rkA_saved. cbn [cells_size csize Nat.add disjoint_from]. lia. }
    assert (ZS5 : rw_cells asegs m5 (dl_S L) (zs_rawA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) (wz 2) p3 (wz 1) resv)).
    { apply (rw_cells_agree asegs m4 m5 _ _ ZS4). apply (agree_iv_of_munch _ m4 m5 _ _ MUa5); [lia| unfold zs_rawA, zs_pub; cbn [cells_size csize Nat.add app]; lia|].
      unfold zs_rawA, zs_pub. cbn [cells_size csize Nat.add app disjoint_from]. lia. }

    pose proof (rk_w3 L lo sp_ gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO G_LOS G_SPH
                  (wz 0x87540) w0 w1 w2 y9 (wz 0) z11 z12 d3 d4 d5 d6 d7 w3 w4 w5 w6 ra F4 fc4 m5 MI5 FR5 ST5) as W. unfold rkR in W.
    walk_cps W c5 Hc5' Σ4 MST. intros c6 Hc6. clear Hc5'.
    apply Hk. exists Σ4. split; [| exact SAME4].
    eapply ASTA_conseq; [exact Hc6|]. intros ms (e1 & e2 & e3 & e4 & e5 & e6 & e7 & -> & STK6).
    exists (wz 0), m5. split; [rewrite ESP; unfold ret_st; do 16 eexists; reflexivity|].
    split; [split; [exact ART5| split; [exact MI5| split; [exact (wmono_trans _ _ _ _ WM1 (wmono_trans _ _ _ _ WM2 (wmono_trans _ _ _ _ WM3 (wmono_trans _ _ _ _ WM4 WM5))))| exact STK6]]]|].
    split.
    { intros a Ha Ho. pose proof Ho as Ho'. unfold rk_W in Ho'. cbn [outside] in Ho'. destruct Ho' as (Ho1 & Ho2 & Ho3 & _).
      assert (Ha' : aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -48) (bv_unsigned a)) by (apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| auto| auto| lia]).
      rewrite (MU5 a) by (cbn [outside]; repeat split; lia).
      rewrite (PRES4 a); [| exact Ha'| cbn [outside]; repeat split; lia].
      rewrite (MU3 a) by (cbn [outside]; repeat split; lia).
      rewrite (PRES2 a); [| exact Ha'| lia].
      apply MU1. exact Ho. }
    split; [reflexivity|]. split; [exact ZS5| exact DST5].
Qed.
End RK2.

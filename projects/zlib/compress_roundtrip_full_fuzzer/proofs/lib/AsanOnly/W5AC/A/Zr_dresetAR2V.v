(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ASan 1.4 (                       ): from the w14a17rw copy.  1.4's deflateResetKeep (       ): the memset
   returns to        , _tr_init to        ; it clears gzhead (premise [ds_gzhead s = 0], ZAr_env.dresetAR_cps at 1.4)
   and keeps s->matches in s1 across _tr_init at level 0; after _tr_init it stores matches and the match fields
   (Zr_dresetAR.rkR_w3 at the runtime state _tr_init leaves).  The post's state is [set_matches (RK1R s) k] for some
   [k] (Zr_dresetAR.RK1R; deflateReset's lm_init rejoins the model, Zr_dresetAR.LM_RK1mR).  The live chunk is 5968. *)
(*                         (          s2, MR_fd option (i)): the V-CLASS COPY of                       (live md5                                 ),
   made by                    the class [fdfs_only PMc] -> [vmgrow_stable PMc], the memset interceptor at
   [memset_icontractV], _tr_init at [tr_init_cpsAGV], the V names; nothing else.  NEW. *)
(** * W5AR.A.Zr_dresetAR2 — deflateResetKeep's contract on the ASan round-trip image at every geometry and wrap
      (mmap-port,           ; the ASan carry's deflate gap classes 1 + 2, road (B), step 4)

    gzio's W5A/A/Z_dresetA2.deflateResetKeep_proofA over W5AR/A/ZG_drepG's rep: the walks W5AC/A/Zr_dresetAR
    (rkR_w1 / _w2 / _w3), the memset interceptor ([MSET]) and _tr_init at every geometry ([TRINITG],
    W5AC/A/ZAr_env.tr_init_cpsAG).  The stream's adler after it: 0 at the gzip wrap, 1 otherwise.  NEW. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_rlkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.A.ZAr_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.A.ZAr_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.A.ZAr_envV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.A.Zr_dresetAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma zeros16_cellsR : forall (m : mem) A, bytes_at asegs m A (repeat (Z_to_bv 8 0) (Z.to_nat 16)) -> wr_at asegs m A 16 ->
  rw_cells asegs m A [C8 (wz 0); C8 (wz 0)].
Proof.
  intros m A B W. apply (rw_cells_recast m A [CB 16 (repeat (Z_to_bv 8 0) 16)]).
  - split; [split; [cbn; split; [reflexivity| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; exact B]| cbn [cells_size csize]; exact W].
  - cbn. repeat split; reflexivity.
  - vm_compute. reflexivity.
Qed.

Section RK2R.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MSET : memset_icontractV RT e_asan_memset.
Hypothesis TRINITG : tr_init_cpsAGV RT.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Theorem deflateResetKeep_proofARV :
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (s : deflate_state)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (dt : word) (p3 : list byte) (adl resv : word) (lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> a0 = wz (dl_S L) -> tp = wz TP_A ->
  DSTiAG haG asegs m L s -> rw_cells asegs m (dl_S L) (zs_rawRA (dl_As L) ni ai ti no ao to p1 p2 dt p3 adl resv) ->
  deflateStateCheck s = false -> 0 <= ds_wrap s <= 2 -> ds_gzhead s = 0 ->
  denvAG RT Σ m L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s) (bv_unsigned sp) lo -> lo + ZA_RK_STACK_R <= bv_unsigned sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_DRESETKEEP_R m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (rkR_W L lo (bv_unsigned sp)) 0 m
            (fun v m' => v = wz 0
                         /\ rw_cells asegs m' (dl_S L) (zs_rawRA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 2) p3 (wz (if ds_wrap s =? 2 then 0 else 1)) resv)
                         /\ exists k, DSTAG haG asegs m' L (set_matches (RK1R s) k))).
Proof.
  intros until lo. intros FDO MST -> -> ST0i ZS CHK WR HGZ ENV DEPTH. intros T c Hc Hk.
  pose proof (denvAG_geom RT AF Σ m L _ _ _ _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  destruct ENV as [ART0 MI0 STK0 LOW TOP AL SP0 LV HOME ZSH FRM LIBm].
  unfold ZA_RK_STACK_R, RT_STACK in DEPTH.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (stag_lay _ _ _ _ _ _ ST0i) as LAY. pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb &
    RS).
  pose proof (stag_geo _ _ _ _ _ _ ST0i) as GEO0. geo_openAG GEO0.
  assert (G_LO : lo + 208 <= sp_) by lia.
  assert (BEL : dlay_belowAG L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s) lo sp_) by (unfold dlay_belowAG; repeat split; lia).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (shome_range RT AF Σ m _ _ ART0 HOME) as (FR0 & FRr1).
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEP1. pose proof (lag_zS _ _ _ _ _ LAY) as SEP9. unfold apart, sh_apart in SEP1, SEP9.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  assert (EU48 : bv_unsigned (wz (sp_ + -48)) = sp_ + -48) by (apply unsigned_lit; lia).

  assert (WC : wclient (rkR_W L lo sp_) (rt_live RT Σ) (rt_frames RT Σ) lo).
  { unfold rkR_W. apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
    apply wclient_cons; [intros x Hx; home_ac|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (dl_As L), 5968. split; [exact INs| lia]. }
  assert (AM : forall m', munch (rkR_W L lo sp_) m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU WM; exact (ART_of_munch RT AF Σ m m' _ lo ART0 LOW MU WM WC)).
  assert (LIBW : forall x, in_ranges LIB_FP x -> outside (rkR_W L lo sp_) x).
  { intros x Hx. pose proof (LIB_FP_range x Hx). destruct (lag_s _ _ _ _ _ LAY) as (_ & _ & _ & HAs). cbn [di_top haG]
    in RS, HAs.
    unfold rkR_W. cbn [outside]. unfold SEGTOP_A, ZA_SEGTOP in *. repeat split; lia. }

  pose proof (rkR_w1 RT AF Σ L s lo sp_ ni ai ti no ao to p1 p2 dt p3 adl resv gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m
                G_LO G_LOS G_SPH LAY BEL LOW LV AM CHK WR ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
                STK0 MI0 (af_client_consts RT AF Σ m ART0) ST0i ZS ZSH) as W.
  rewrite <- ESP in W.
  walk_cps W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & x13 & x14 & -> & MU1 & WM1 & MI1 & ST1 & FR1 & ZS1 & ZSH1 & DST1) & Hc1'). clear Hc1.

  assert (WRS1 : wr_at asegs m1 (dl_S L + 40) 16).
  { apply (wr_at_sub m1 (dl_S L) 112); [| lia| lia| lia]. apply (rw_cells_wr_at asegs m1 (dl_S L) _ 112 ZS1). unfold zs_rawRA, zs_pub. cbn [cells_size csize app Nat.add]. lia. }
  apply (MSET Σ PMc (wz (symaddr (Symbols.Asan.s_deflateResetKeep + 0x108)%Z)) (wz (sp_ + -48)) gp (wz TP_A) t0 t1 t2 (wz (dl_S L + 56)) (wz (dl_S L + 88))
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
      -- eapply shome_rng; [exact HOME| lia| lia].
    * intros i Hi. rewrite EU48. home_ac.
    * exact WRS1.
  + exact (AM m1 MU1 WM1).
  + exact MI1.
  + unfold call_ok. rewrite EU48. split; [exact ST1|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
    clear - AL G_LO. subst sp_. Z.div_mod_to_equations. lia.
  + exact Hc1'.
  + intros c2 Hc2. clear Hc1'.
    destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & BZ2) & Hc2'). clear Hc2.
    destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
    rewrite EU48 in ST2, PRES2. rewrite (ret_pc_even (symaddr (Symbols.Asan.s_deflateResetKeep + 0x108)%Z)) in Hc2' by lia.

    set (dd := dl_S L + 40) in *.
    assert (PW : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -48) x /\ ~ (dd <= x < dd + 16)) (bv_unsigned a) -> m2 a = m1 a)
      by (intros a [H1 H2]; exact (PRES2 a H1 H2)).
    assert (FR2 : rw_cells asegs m2 (sp_ + -48) (rkR_saved s4 s3 s2 s1 s0 ra)).
    { apply (rw_cells_agree asegs m1 m2 _ _ FR1). apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| |].
      - unfold rkR_saved. cbn [cells_size csize Nat.add]. lia.
      - intros x Hx. unfold rkR_saved in Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; unfold USTACK_TOP in *; lia| lia]. }
    assert (ZSH2 : zsh asegs m2 (dl_S L) 14).
    { eapply (shome_zsh_keep RT AF _ m1 m2 _ _ _ (dl_S L) HOME); [lia| exact ZSH1| eassumption| home_incl|]. intros a Ha Hfs.
      apply PRES2; unfold wa; rewrite unsigned_lit by lia.
      - right; right; right; right. exact Hfs.
      - lia. }
    assert (DST2 : DSTiAG haG asegs m2 L s).
    { apply (DSTiAG_agree haG asegs m1 m2 L s DST1). apply (ag_blocksAG_of_pw haG _ m1 m2 L s LAY PW).
      intros x Hx. destruct (in_dchunksAG L _ _ _ x Hx) as (q & qn & INq & Rq). split.
      - right; right; left. exists q, qn. split; [apply LV; exact INq| exact Rq].
      - pose proof (lag_Sw _ _ _ _ _ LAY) as S1. pose proof (lag_Sp _ _ _ _ _ LAY) as S2. pose proof (lag_Sh _ _ _ _ _ LAY) as S3. pose proof (lag_Sb _ _ _ _ _ LAY) as S4.
        unfold apart in S1, S2, S3, S4. unfold in_dblocksAG in Hx. lia. }

    assert (ZS2 : rw_cells asegs m2 (dl_S L) (zs_rawRA (dl_As L) ni ai 0 no ao 0 p1 p2 dt p3 adl resv)).
    { unfold zs_rawRA, zs_pub in ZS1 |- *. cbn [app] in ZS1 |- *.
      lazymatch type of ZS1 with rw_cells _ _ _ (?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?c9 :: ?rest) =>
        change (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: rest) with ([c1; c2; c3; c4; c5; c6; c7] ++ [c8; c9] ++ rest) in ZS1 end.
      lazymatch goal with |- rw_cells _ _ _ (?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?c9 :: ?rest) =>
        change (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: rest) with ([c1; c2; c3; c4; c5; c6; c7] ++ [c8; c9] ++ rest) end.
      apply rw_cells_app in ZS1. destruct ZS1 as [Z1 Z23]. apply rw_cells_app in Z23. destruct Z23 as [_ Z3].
      cbn [cells_size csize Nat.add app] in Z3.
      apply rw_cells_app. split.
      { apply (rw_cells_agree asegs m1 m2 _ _ Z1). apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| cbn [cells_size csize Nat.add]; lia|].
        intros x Hx. cbn [cells_size csize Nat.add] in Hx. split; [home_ac| lia]. }
      apply rw_cells_app. cbn [cells_size csize Nat.add app]. split.
      { replace (dl_S L + 40) with dd by reflexivity. apply zeros16_cellsR; [exact BZ2| exact (wr_at_transport asegs m1 m2 _ _ WRS1 WM2)]. }
      apply (rw_cells_agree asegs m1 m2 _ _ Z3). apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| cbn [cells_size csize Nat.add]; lia|].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. split; [home_ac| lia]. }
    assert (LIB2 : LIB_A m2).
    { apply (LIB_A_pres_ex _ _ _ _ _ m1 m2 (LIB_A_of_munch m m1 _ LIBm MU1 LIBW) PRES2).
      intros x Hx. pose proof (LIB_FP_range x Hx). cbn [di_top haG] in RS. unfold SEGTOP_A, ZA_SEGTOP in *. lia. }
    clear PW WRS1 BZ2 FR1 ZS1 ZSH1 DST1.

    assert (WC2 : wclient [(lo, sp_ + -48); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] (rt_live RT Σ) (rt_frames RT Σ) lo).
    { apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
      apply wclient_cons; [intros x Hx; home_ac|].
      apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (dl_As L), 5968. split; [exact INs| lia]. }
    assert (AM2 : forall m', munch [(lo, sp_ + -48); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] m2 m' -> wmono asegs m2 m' -> ART RT Σ m')
      by (intros m' MU WM; exact (ART_of_munch RT AF Σ m2 m' _ lo ART2 LOW MU WM WC2)).
    pose proof (rkR_w2 RT AF Σ L s lo sp_ ni ai no ao p1 p2 dt p3 adl resv gp (wz TP_A) s5 s6 s7 s8 s9 s10 s11 G_LO G_LOS G_SPH LAY BEL LOW LV CHK WR
                  u0 u1 u2 (wz (dl_S L + 40)) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F2 fc m2 MI2 AM2 ST2 ZS2 ZSH2 DST2 HGZ) as W. unfold rkRR in W.
    walk_cps W c2 Hc2' Σ MST. intros c3 Hc3. clear Hc2'.
    destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m3 & y5 & y6 & y7 & y9 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & F3 & fc3 & -> & MU3 & WM3 & MI3 & ST3 & ZS3 & ZSH3 & DST3) & Hc3'). clear Hc3.

    assert (LIB3 : LIB_A m3).
    { apply (LIB_A_of_munch m2 m3 _ LIB2 MU3). intros x Hx. pose proof (LIB_FP_range x Hx). destruct (lag_s _ _ _ _ _ LAY) as (_ & _ & _ & HAs).
      cbn [di_top haG] in RS, HAs. cbn [outside]. unfold SEGTOP_A, ZA_SEGTOP in *. repeat split; lia. }
    assert (ENV3 : denvAG RT Σ m3 L (ds_w_size (RK0 s)) (ds_hash_size (RK0 s)) (ds_lit_bufsize (RK0 s)) (bv_unsigned (wz (sp_ + -48))) lo).
    { rewrite EU48. constructor; try assumption.
      - exact (AM2 m3 MU3 WM3).
      - unfold USTACK_TOP in *. lia.
      - clear - AL G_LO. subst sp_. Z.div_mod_to_equations. lia.
      - unfold rt_ceil in *. lia.
      }
    eapply (cps_realizes asegs _ _ T c3).
    { apply (TRINITG Σ PMc (wz (symaddr (Symbols.Asan.s_deflateResetKeep + 0x2a0)%Z)) (wz (sp_ + -48)) gp (wz TP_A) y5 y6 y7 (wz (dl_As L)) y9 (wz (dl_As L)) y11 y12 y13 y14 y15 y16 y17
               (wz SHB) (wz (dl_S L)) (wz (Z.shiftr (dl_S L + 56) 3 + SHB)) s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31 F3 fc3 m3 L (RK0 s) lo
               FDO MST eq_refl eq_refl DST3 ENV3). rewrite EU48. unfold ZA_TRINIT_STACK_R, RT_STACK. lia. }
    { exact Hc3'. }
    clear Hc3'. intros c4 (Σ4 & Hc4 & SAME4).
    destruct (ASTA_unpack RT Σ4 _ _ c4 Hc4) as (ms4 & (v4 & m4 & RS4 & (ART4 & MI4 & WM4 & ST4) & PRES4 & DST4) & Hc4'). clear Hc4.
    destruct RS4 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F4 & fc4 & ->).
    rewrite EU48 in ST4, PRES4. rewrite (ret_pc_even (symaddr (Symbols.Asan.s_deflateResetKeep + 0x2a0)%Z)) in Hc4' by lia.
    pose proof SAME4 as (LV4 & FRS4 & SP4 & VSH4 & CR4).

    assert (FR3 : rw_cells asegs m3 (sp_ + -48) (rkR_saved s4 s3 s2 s1 s0 ra)).
    { apply (rw_cells_agree asegs m2 m3 _ _ FR2). apply (agree_iv_of_munch _ m2 m3 _ _ MU3); [lia| unfold rkR_saved; cbn [cells_size csize Nat.add]; lia|].
      unfold rkR_saved. cbn [cells_size csize Nat.add disjoint_from]. lia. }
    assert (PW4 : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -48) x /\ outside [(lo, sp_ + -48); (dl_As L, dl_As L + DS_SIZE)] x) (bv_unsigned a) -> m4 a = m3 a)
      by (intros a [H1 H2]; exact (PRES4 a H1 H2)).
    assert (FR4 : rw_cells asegs m4 (sp_ + -48) (rkR_saved s4 s3 s2 s1 s0 ra)).
    { apply (rw_cells_agree asegs m3 m4 _ _ FR3). apply (agree_iv_of_pw _ m3 m4 _ _ PW4); [lia| |].
      - unfold rkR_saved. cbn [cells_size csize Nat.add]. lia.
      - intros x Hx. unfold rkR_saved in Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; unfold USTACK_TOP in *; lia| cbn [outside]; lia]. }
    assert (ZS4 : rw_cells asegs m4 (dl_S L) (zs_rawRA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 2) p3 (wz (if ds_wrap s =? 2 then 0 else 1)) resv)).
    { apply (rw_cells_agree asegs m3 m4 _ _ ZS3). apply (agree_iv_of_pw _ m3 m4 _ _ PW4); [lia| |].
      - unfold zs_rawRA, zs_pub. cbn [cells_size csize Nat.add app]. lia.
      - intros x Hx. unfold zs_rawRA, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
        split; [home_ac| cbn [outside]; lia]. }

    (* 1.4: rkR_w3 stores into the state (matches, block_start, the match fields) at Σ4 *)
    assert (LV4' : forall c, In c (dchunksAG L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s)) -> In c (rt_live RT Σ4))
      by (intros c0 Hc0; rewrite LV4; exact (LV c0 Hc0)).
    assert (LOW4 : rt_sp0 RT Σ4 - STACK_WIN <= lo) by (rewrite SP4; exact LOW).
    assert (WC4 : wclient [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] (rt_live RT Σ4) (rt_frames RT Σ4) lo).
    { apply wclient_cons; [intros x Hx; right; right; left; exists (dl_As L), 5968; split; [rewrite LV4; exact INs| lia]|].
      apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (dl_As L), 5968. split; [rewrite LV4; exact INs| lia]. }
    assert (AM4 : forall m', munch [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m4 m' -> wmono asegs m4 m' -> ART RT Σ4 m')
      by (intros m' MU WM; exact (ART_of_munch RT AF Σ4 m4 m' _ lo ART4 LOW4 MU WM WC4)).
    pose proof (rkR_w3 RT AF Σ4 L s lo sp_ gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO G_LOS G_SPH LAY BEL LOW4 LV4'
                  w0 w1 w2 y9 v4 d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 ra F4 fc4 m4 (tr_init (RK0 s)) MI4 FR4 ST4 AM4 DST4) as W. unfold rkRR in W.
    walk_cps W c4 Hc4' Σ4 MST. intros c5 Hc5. clear Hc4'.
    apply Hk. exists Σ4. split; [| exact SAME4].
    eapply ASTA_conseq; [exact Hc5|]. intros ms (m5 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & k & -> & STK5 & MU5 & WM5 & MI5 & DST5).
    exists (wz 0), m5. split; [rewrite ESP; unfold ret_stF; do 16 eexists; reflexivity|].
    split; [split; [exact (AM4 m5 MU5 WM5)| split; [exact MI5| split; [exact (wmono_trans _ _ _ _ WM1 (wmono_trans _ _ _ _ WM2 (wmono_trans _ _ _ _ WM3 (wmono_trans _ _ _ _ WM4 WM5))))| exact STK5]]]|].
    split.
    { intros a Ha Ho. pose proof Ho as Ho'. unfold rkR_W in Ho'. cbn [outside] in Ho'. destruct Ho' as (Ho1 & Ho2 & Ho3 & _).
      assert (Ha' : aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -48) (bv_unsigned a)) by (apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| auto| auto| lia]).
      rewrite (MU5 a) by (cbn [outside]; repeat split; lia).
      rewrite (PRES4 a); [| exact Ha'| cbn [outside]; repeat split; lia].
      rewrite (MU3 a) by (cbn [outside]; repeat split; lia).
      rewrite (PRES2 a); [| exact Ha'| lia].
      apply MU1. exact Ho. }
    split; [reflexivity|]. split.
    { apply (rw_cells_agree asegs m4 m5 _ _ ZS4). apply (agree_iv_of_munch _ m4 m5 _ _ MU5); [lia| |].
      - unfold zs_rawRA, zs_pub. cbn [cells_size csize Nat.add app]. lia.
      - unfold zs_rawRA, zs_pub. cbn [cells_size csize Nat.add app disjoint_from]. lia. }
    exists k. unfold RK1R. exact DST5.
Qed.
End RK2R.

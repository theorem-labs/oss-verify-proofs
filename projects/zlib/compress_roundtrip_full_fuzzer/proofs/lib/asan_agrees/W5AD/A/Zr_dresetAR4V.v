(* W5AD clone (                         ,                      ): W5AR/A/Zr_dresetAR4V.v md5                                  re-imaged at zlib default allocator words (haI; ZA_ZCALLOC / ZA_ZCFREE for the harness rt_zalloc / rt_zfree) *)
(* ASan 1.4 (                       ): from the w14a17rw copy.  deflateReset at 1.4 (Zr_dresetAR3 at 1.4): a 48-byte
   frame, deflateResetKeep's return         (its contract Zr_dresetAR2V at 1.4: premise ds_gzhead s = 0, post at
   [set_matches (RK1R s) kk]), the CLEAR_HASH memset with s0 = s + 5928 and s2 = s, s3 = 0 (return        ), and
   lm_init's stores with matches := 0; the post rejoins [LM (tr_init (RK0 s))] by Zr_dresetAR.LM_RK1mR.  The
   statement is ZAr_envV.dresetAR_cpsV at 1.4 (gzhead premise, ZA_DR_STACK_R = 112 + RT_STACK). *)
(*                         (          s2, MR_fd option (i)): the V-CLASS COPY of                       (live md5                                 ),
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
   made by                    the class [fdfs_only PMc] -> [vmgrow_stable PMc], the memset interceptor at
   [memset_icontractV], _tr_init at [tr_init_cpsAGV], the V names; nothing else.  NEW. *)
(** * W5AR.A.Zr_dresetAR4 — deflateReset's contract on the ASan round-trip image at every geometry and wrap:
      W5AR/A/ZAr_env.dresetAR_cps PROVED (mmap-port,           ; the ASan carry's deflate gap classes 1 + 2,
      road (B), step 4)

    gzio's W5A/A/Zg_dresetGA.deflateReset_proofG (and Z_dresetA4's helpers) over W5AR/A/ZG_drepG's rep at the state's
    own sizes: the walks W5AR/A/Zr_dresetAR3 (drR_w1 / _w2 / _w3), deflateResetKeep's contract
    (W5AR/A/Zr_dresetAR2), the memset interceptor ([MSET]) and _tr_init at every geometry ([TRINITG]).
    The head-clearing facts at hash size HS (W5R/P/Z_dresetG's head_clearedG over [u8arr]).  NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_rlkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RetF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.A.ZAr_dinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.A.ZAr_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.A.ZAr_envV.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.A.Zr_trinitARV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.A.Zr_dinitAR_w6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.A.Zr_dresetAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.A.Zr_dresetAR2V.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.A.Zr_dresetAR3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation b0 := (Z_to_bv 8 0).

Local Ltac sp_c1 :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : ~ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         end.
Local Ltac sp_c2 :=
  repeat match goal with
         | H : _ <> _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : _ = _ \/ _ |- _ => clear H
         | H : _ \/ _ = _ |- _ => clear H
         end.
Local Ltac sp_l0 := solve [ sp_c1; Zify.zify; xlia Lia.zchecker ].
Local Ltac sp_d1 :=
  first [ sp_l0
        | match goal with
          | H : _ <= ?B \/ _ <= ?D |- ?G =>
              lazymatch G with context [B] => lazymatch G with context [D] =>
                solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ] end end
          end
        | match goal with
          | H : _ \/ _ \/ _ |- _ => solve [ let K := fresh "spK" in destruct H as [K|[K|K]]; sp_l0 ]
          | H : _ <= ?B \/ _ <= ?D |- ?G =>
              first [ lazymatch G with context [B] => idtac end | lazymatch G with context [D] => idtac end ];
              solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ]
          | H : _ \/ _ |- _ =>
              lazymatch type of H with _ <= _ \/ _ <= _ => fail | _ => idtac end;
              solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ]
          end ].
Local Ltac sp_cj :=
  idtac;
  lazymatch goal with
  | |- True => exact I
  | |- _ /\ _ => split; [ sp_d1 | sp_cj ]
  | |- _ => sp_d1
  end.
Local Ltac Lia.lia ::=
  idtac;
  lazymatch goal with
  | |- (_ \/ _) /\ _ => solve [ sp_cj ]
  | |- _ <= _ \/ _ <= _ => solve [ sp_cj ]
  | |- _ => first [ solve [ sp_cj ]
                  | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
                  | Zify.zify; xlia Lia.zchecker ]
  end.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.tlia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_clear_big;
  lazymatch goal with
  | |- (_ \/ _) /\ _ => first [ solve [ sp_cj ] | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_unhide; solve [ sp_cj ] ]
  | |- _ <= _ \/ _ <= _ => first [ solve [ sp_cj ] | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_unhide; solve [ sp_cj ] ]
  | |- _ =>
  first [ solve [ sp_cj ]
        | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
        | Zify.zify; xlia Lia.zchecker
        | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_unhide;
          first [ solve [ sp_cj ]
                | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
                | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.zify_prune_neg; Zify.zify; xlia Lia.zchecker
                | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.zify_prune_plain; Zify.zify; xlia Lia.zchecker
                | Zify.zify; xlia Lia.zchecker ] ]
  end.
Lemma zs_rawRA_state : forall (m : mem) S As ni ai ti no ao to p1 p2 dt p3 adl resv,
  rw_cells asegs m S (zs_rawRA As ni ai ti no ao to p1 p2 dt p3 adl resv) -> rw_cells asegs m (S + 56) [C8 (wz As)].
Proof.
  intros until resv. intros H. unfold zs_rawRA, zs_pub in H. cbn [app] in H.
  lazymatch type of H with rw_cells _ _ _ (?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?c9 :: ?c10 :: ?rest) =>
    change (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: c10 :: rest) with ([c1; c2; c3; c4; c5; c6; c7; c8; c9] ++ [c10] ++ rest) in H end.
  apply rw_cells_app in H. destruct H as [_ H]. apply rw_cells_app in H. destruct H as [H _]. cbn [cells_size csize Nat.add app] in H. exact H.
Qed.

Section Heads.
Variable segs : list Segment.
(** CLEAR_HASH at hash size [HS]: [2 * HS - 2] zero bytes, then the last entry NIL *)
Lemma head_clearedA : forall (m : mem) A (a : arr) HS, 1 <= HS ->
  u8arr segs m A (repeat (Z_to_bv 8 0) (Z.to_nat (2 * HS - 2))) ->
  rw_cells segs m (A + (2 * HS - 2)) [C2 (wz 0)] -> arr_len a = HS ->
  u16arr segs m A (av16 (arr_fill (arr_set a (HS - 1) DeflateState.NIL) 0 (HS - 1) 0) HS).
Proof.
  intros m A a HS HHS H1 H2 LEN. apply c2_u8arr in H2.
  unfold u16arr. rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_dinit_kit.av16_zero _ HS) by (first [lia | intros i Hi; apply RefDeflSafeI5b.cleared_get; [exact LEN| exact Hi]]).
  replace (repeat b0 (Z.to_nat (2 * HS))) with (repeat (Z_to_bv 8 0) (Z.to_nat (2 * HS - 2)) ++ le2 (wz 0)).
  - apply u8arr_app. split; [exact H1|]. rewrite repeat_length.
    replace (A + Z.of_nat (Z.to_nat (2 * HS - 2))) with (A + (2 * HS - 2)) by lia. exact H2.
  - change (le2 (wz 0)) with (repeat b0 2). rewrite <- repeat_app.
    replace (Z.to_nat (2 * HS)) with (Z.to_nat (2 * HS - 2) + 2)%nat by lia. reflexivity.
Qed.

Lemma dhead_LM_clearedA : forall (m : mem) L X, 1 <= ds_hash_size X -> dlensAG X ->
  u8arr segs m (dl_Ah L) (repeat (Z_to_bv 8 0) (Z.to_nat (2 * ds_hash_size X - 2))) ->
  rw_cells segs m (dl_Ah L + (2 * ds_hash_size X - 2)) [C2 (wz 0)] -> dheadG segs m L (RefDeflateInitLib.LM X).
Proof.
  intros m L X HHS LENS POST H2.
  unfold dheadG, RefDeflateInitLib.LM, DeflateLz.clear_hash. FillWinModel.dsred.
  apply head_clearedA; [exact HHS| exact POST| exact H2| exact (lnag_head _ LENS)].
Qed.
End Heads.

Definition lm_keepG (L : dlay) (WS LB : Z) (x : Z) : Prop :=
  dl_As L + 212 <= x < dl_As L + 5881 \/ dl_Aw L <= x < dl_Aw L + 2 * WS \/ dl_Ap L <= x < dl_Ap L + 2 * WS \/ dl_Ab L <= x < dl_Ab L + 4 * LB.

(** 1.4: deflateReset's lm_init also stores matches := 0, so the state after it is [LM (set_matches X 0)]; the tail
    has five junk groups *)
Lemma DST_LMG : forall (m2 m5 : mem) L X k1 k2 k3 k4 k5 hd0 hd1 hd2 hd3 hd4,
  DSTAG haI asegs m2 L X -> (forall x, lm_keepG L (ds_w_size X) (ds_lit_bufsize X) x -> m5 (wa x) = m2 (wa x)) ->
  rw_cells asegs m5 (dl_As L) (dsA_cells L (LM (set_matches X 0)) k1 k2 k3 k4 k5) ->
  rw_cells asegs m5 (dl_As L + 5881) (dsD_cells L (LM (set_matches X 0)) hd0 hd1 hd2 hd3 hd4) ->
  u8arr asegs m5 (dl_Ah L) (repeat (Z_to_bv 8 0) (Z.to_nat (2 * ds_hash_size X - 2))) ->
  rw_cells asegs m5 (dl_Ah L + (2 * ds_hash_size X - 2)) [C2 (wz 0)] ->
  DSTAG haI asegs m5 L (LM (set_matches X 0)).
Proof.
  intros m2 m5 L X k1 k2 k3 k4 k5 hd0 hd1 hd2 hd3 hd4 ST AG GA GD HZ HC. open_DSTAG ST. geo_openAG GEO.
  assert (EW : ds_w_size (LM (set_matches X 0)) = ds_w_size X) by reflexivity.
  assert (EL : ds_lit_bufsize (LM (set_matches X 0)) = ds_lit_bufsize X) by reflexivity.
  assert (EH : ds_hash_size (LM (set_matches X 0)) = ds_hash_size X) by reflexivity.
  assert (LENSm : dlensAG (set_matches X 0)) by (destruct LENS; constructor; assumption).
  assert (G : forall lo hi, (forall x, lo <= x < hi -> lm_keepG L (ds_w_size X) (ds_lit_bufsize X) x) -> agree_iv lo hi m2 m5) by (intros lo hi H a Ha; apply AG, H, Ha).
  constructor.
  - exists k1, k2, k3, k4, k5. exact GA.
  - apply (dsB_agree haI asegs m2 m5 L); [exact GB| apply G; intros x Hx; unfold lm_keepG; lia].
  - apply (dsC_agree asegs m2 m5 L); [exact GC| apply G; intros x Hx; unfold lm_keepG; lia].
  - exists hd0, hd1, hd2, hd3, hd4. exact GD.
  - apply (dlt_agree asegs m2 m5 L); [exact Glt| apply G; intros x Hx; unfold lm_keepG; lia].
  - apply (ddt_agree asegs m2 m5 L); [exact Gdt| apply G; intros x Hx; unfold lm_keepG; lia].
  - apply (dbt_agree asegs m2 m5 L); [exact Gbt| apply G; intros x Hx; unfold lm_keepG; lia].
  - apply (dblc_agree asegs m2 m5 L); [exact Gblc| apply G; intros x Hx; unfold lm_keepG; lia].
  - apply (dheap_agree asegs m2 m5 L); [exact Gheap| apply G; intros x Hx; unfold lm_keepG; lia].
  - apply (ddep_agree asegs m2 m5 L); [exact Gdep| apply G; intros x Hx; unfold lm_keepG; lia].
  - apply (dwinG_agree asegs m2 m5 L); [exact Gwin| apply G; rewrite ?EW, ?EL; intros x Hx; unfold lm_keepG; lia| rewrite ?EW, ?EL; lia].
  - apply (dprevG_agree asegs m2 m5 L); [exact Gprev| apply G; rewrite ?EW, ?EL; intros x Hx; unfold lm_keepG; lia| rewrite ?EW, ?EL; lia].
  - exact (dhead_LM_clearedA asegs m5 L (set_matches X 0) ltac:(change (ds_hash_size (set_matches X 0)) with (ds_hash_size X); lia) LENSm HZ HC).
  - apply (dpendG_agree asegs m2 m5 L); [exact Gpend| apply G; rewrite ?EW, ?EL; intros x Hx; unfold lm_keepG; lia| rewrite ?EW, ?EL; lia].
  - destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
    constructor; unfold LM, clear_hash; dsred; rewrite ?arr_len_fill, ?arr_len_set;
      [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| exact l11| exact l12| exact l13].
  - exact LAY.
  - exact GEO.
Qed.

Lemma pow2_mod4R : forall k, 2 <= k -> 2 ^ k mod 4 = 0.
Proof.
  intros k Hk. replace k with (2 + (k - 2)) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 2) with 4.
  rewrite Z.mul_comm. apply Z.mod_mul. lia.
Qed.

Section DR2R.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.
Hypothesis MSET : memset_icontractV RT e_asan_memset.
Hypothesis TRINITG : tr_init_cpsAGV RT.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Theorem dresetAR_proofV : dresetAR_cpsV RT.
Proof.
  unfold dresetAR_cpsV.
  intros until lo. intros FDO MST -> -> ST0i ZS CHK WR HLV HGZ ENV DEPTH. intros T c Hc Hk.
  pose proof (denvAG_geom RT AF Σ m L _ _ _ _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  pose proof ENV as ENV0. destruct ENV as [ART0 MI0 STK0 LOW TOP AL SP0 LV HOME ZSH FRM LIBm].
  unfold ZA_DR_STACK_R, RT_STACK in DEPTH.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (stag_lay _ _ _ _ _ _ ST0i) as LAY. pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (stag_geo _ _ _ _ _ _ ST0i) as GEO0. pose proof GEO0 as (GWB & GWS & GHB & GHS & GLB). geo_openAG GEO0.
  assert (HHM : ds_hash_size s mod 4 = 0) by (rewrite GHS; apply pow2_mod4R; lia).
  destruct (lag_s _ _ _ _ _ LAY) as (_ & _ & _ & HAs). destruct (lag_h _ _ _ _ _ LAY) as (_ & _ & _ & HAh). cbn [di_top haI] in RS, HAs, HAh. unfold ZA_SEGTOP in RS, HAs, HAh.
  assert (G_LO : lo + 256 <= sp_) by lia.
  assert (BEL : dlay_belowAG L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s) lo sp_) by (unfold dlay_belowAG; repeat split; lia).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (shome_range RT AF Σ m _ _ ART0 HOME) as (FR0 & FRr1).
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEP1. pose proof (lag_Sh _ _ _ _ _ LAY) as SEP3. pose proof (lag_sh _ _ _ _ _ LAY) as SEP2. pose proof (lag_zS _ _ _ _ _ LAY) as SEP9.
  unfold apart, sh_apart in SEP1, SEP2, SEP3, SEP9.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  assert (INh : In (dl_Ah L, 2 * ds_hash_size s) (rt_live RT Σ)) by (apply LV; right; left; reflexivity).
  assert (EU48 : bv_unsigned (wz (sp_ + -48)) = sp_ + -48) by (apply unsigned_lit; lia).
  assert (LIBR : forall x, in_ranges LIB_FP x -> 0x10000 <= x < SEGTOP_A) by (intros x Hx; exact (LIB_FP_range x Hx)). unfold SEGTOP_A in LIBR.

  pose proof (drR_w1 L s lo sp_ gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m G_LO G_LOS G_SPH LAY
                ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc STK0 MI0 (af_client_consts RT AF Σ m ART0)) as W.
  rewrite <- ESP in W.
  walk_cps W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & x11 & j0 & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1'). clear Hc1.

  assert (WC1 : wclient [(lo, sp_)] (rt_live RT Σ) (rt_frames RT Σ) lo) by (apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia| apply wclient_nil]).
  pose proof (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1 WC1) as ART1.
  assert (ZS1 : rw_cells asegs m1 (dl_S L) (zs_rawRA (dl_As L) ni ai ti no ao to p1 p2 dt p3 adl resv)).
  { apply (rw_cells_agree asegs m m1 _ _ ZS). apply (agree_iv_of_munch _ m m1 _ _ MU1); [lia| unfold zs_rawRA, zs_pub; cbn [cells_size csize Nat.add app]; lia|].
    unfold zs_rawRA, zs_pub. cbn [cells_size csize Nat.add app disjoint_from]. lia. }
  assert (DST1 : DSTiAG haI asegs m1 L s).
  { apply (DSTiAG_agree haI asegs m m1 L s ST0i). eapply (ag_blocksAG_munch haI); [exact LAY| exact MU1| ..]; cbn [disjoint_from]; lia. }
  assert (ZSH1 : zsh asegs m1 (dl_S L) 14) by (apply (zsh_munch asegs _ m m1 _ _ ZSH MU1); cbn [disjoint_from]; change (Z.of_nat 14) with 14; lia).
  assert (LIB1 : LIB_A m1) by (apply (LIB_A_of_munch m m1 _ LIBm MU1); intros x Hx; pose proof (LIBR x Hx); cbn [outside]; lia).
  assert (ENV1 : denvAG RT Σ m1 L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s) (bv_unsigned (wz (sp_ + -48))) lo).
  { rewrite EU48. constructor; try assumption.
    - unfold USTACK_TOP in *. lia.
    - clear - AL G_LO. subst sp_. Z.div_mod_to_equations. lia.
    - unfold rt_ceil in *. lia.
    }
  eapply (cps_realizes asegs _ _ T c1).
  { apply (deflateResetKeep_proofARV RT AF MSET TRINITG Σ PMc (wz (symaddr (Symbols.Asan.s_deflateReset + 0x2c)%Z)) (wz (sp_ + -48)) gp (wz TP_A) t0 t1 t2 (wz (dl_S L)) (wz SHB) (wz (dl_S L)) x11 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 L s ni ai ti no ao to p1 p2 dt p3 adl resv lo FDO MST eq_refl eq_refl DST1 ZS1 CHK WR HGZ ENV1).
    rewrite EU48. unfold ZA_RK_STACK_R, RT_STACK. lia. }
  { exact Hc1'. }
  clear Hc1'. intros c2 (Σ2 & Hc2 & SAME2).
  destruct (ASTA_unpack RT Σ2 _ _ c2 Hc2) as (ms2 & (v2 & m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & -> & ZS2 & (kk & DST2)) & Hc2'). clear Hc2.
  destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & ->).
  rewrite EU48 in ST2, PRES2. rewrite (ret_pc_even (symaddr (Symbols.Asan.s_deflateReset + 0x2c)%Z)) in Hc2' by lia.
  pose proof SAME2 as (LV2 & FRS2 & SP2 & VSH2 & CR2).
  (* 1.4: deflateResetKeep's state, Zr_dresetAR.RK1R with matches [kk] *)
  set (X := set_matches (RK1R s) kk) in *.
  assert (EWX : ds_w_size X = ds_w_size s) by reflexivity.
  assert (EHX : ds_hash_size X = ds_hash_size s) by reflexivity.
  assert (ELX : ds_lit_bufsize X = ds_lit_bufsize s) by reflexivity.
  assert (RLX : 0 <= ds_level X <= 9) by exact HLV.

  assert (PW2 : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -48) x /\ outside (rkR_W L lo (sp_ + -48)) x) (bv_unsigned a) -> m2 a = m1 a)
    by (intros a [H1 H2]; exact (PRES2 a H1 H2)).
  assert (FR2 : rw_cells asegs m2 (sp_ + -48) (drR_saved j0 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree asegs m1 m2 _ _ FR1). apply (agree_iv_of_pw _ m1 m2 _ _ PW2); [lia| unfold drR_saved; cbn [cells_size csize Nat.add]; lia|].
    intros x Hx. unfold drR_saved in Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; unfold USTACK_TOP in *; lia| unfold rkR_W; cbn [outside]; lia]. }
  assert (ZSH2 : zsh asegs m2 (dl_S L) 14).
  { eapply (shome_zsh_keep RT AF _ m1 m2 _ _ _ (dl_S L) HOME); [lia| exact ZSH1| eassumption| home_incl|]. intros a Ha Hfs.
    apply PRES2; unfold wa; rewrite unsigned_lit by lia.
    - right; right; right; right. exact Hfs.
    - pose proof (lag_zs _ _ _ _ _ LAY) as Z1. unfold sh_apart in Z1. unfold rkR_W. cbn [outside]. lia. }
  assert (LIB2 : LIB_A m2).
  { apply (LIB_A_loc m1 m2 LIB1). intros a Ha. apply PRES2; [right; left; exact (proj1 (LIB_img _ Ha))|].
    pose proof (LIBR _ Ha). unfold rkR_W. cbn [outside]. lia. }
  clear PW2.

  assert (LVb : forall e, In e (dchunksAG L (ds_w_size X) (ds_hash_size X) (ds_lit_bufsize X)) -> In e (rt_live RT Σ2))
    by (intros e He; rewrite LV2; apply LV; exact He).
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  assert (INs2 : In (dl_As L, 5968) (rt_live RT Σ2)) by (rewrite LV2; exact INs).
  assert (INh2 : In (dl_Ah L, 2 * ds_hash_size s) (rt_live RT Σ2)) by (rewrite LV2; exact INh).
  assert (WC2 : wclient [(dl_As L, dl_As L + 212); (dl_Ah L + (2 * ds_hash_size X - 2), dl_Ah L + 2 * ds_hash_size X)] (rt_live RT Σ2) (rt_frames RT Σ2) lo).
  { apply wclient_cons; [intros x Hx; right; right; left; exists (dl_As L), 5968; split; [exact INs2| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (dl_Ah L), (2 * ds_hash_size s). split; [exact INh2| lia]. }
  assert (AM2 : forall m', munch [(dl_As L, dl_As L + 212); (dl_Ah L + (2 * ds_hash_size X - 2), dl_Ah L + 2 * ds_hash_size X)] m2 m' -> wmono asegs m2 m' -> ART RT Σ2 m')
    by (intros m' MU WM; exact (ART_of_munch RT AF Σ2 m2 m' _ lo ART2 LOW2 MU WM WC2)).
  pose proof DST2 as D2. destruct (stag_A _ _ _ _ _ _ D2) as (h1 & h2 & h3 & h4 & h5 & GA2). pose proof (stag_head _ _ _ _ _ _ D2) as Ghead2.
  destruct (stag_D _ _ _ _ _ _ D2) as (hd0 & hd1 & hd2 & hd3 & hd4 & GD2). pose proof (stag_lens _ _ _ _ _ _ D2) as LENS2. clear D2.
  pose proof (drR_w2 RT AF Σ2 L X lo sp_ gp (wz TP_A) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO G_LOS G_SPH LAY BEL LVb ltac:(lia) ltac:(lia) HHM
                u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F2 fc2 m2 h1 h2 h3 h4 h5 MI2 AM2 ST2 ZSH2 (zs_rawRA_state m2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ZS2) GA2 Ghead2) as W.
  unfold drRR in W.
  walk_cps W c2 Hc2' Σ2 MST. intros c3 Hc3. clear Hc2'.
  destruct (ASTA_unpack RT Σ2 _ _ c3 Hc3) as (ms3 & (m3 & x13' & -> & MU3 & WM3 & MI3 & ST3 & GA3 & HB3 & HC3) & Hc3'). clear Hc3.
  pose proof (av16_zlength (ds_head X) (ds_hash_size X) ltac:(lia)) as LH.
  assert (LHB : Z.of_nat (length (firstn (Z.to_nat (2 * ds_hash_size X - 2)) (u16s (av16 (ds_head X) (ds_hash_size X))))) = 2 * ds_hash_size X - 2)
    by (rewrite length_firstn, Nat.min_l by lia; lia).
  pose proof (AM2 m3 MU3 WM3) as ART3.
  apply (MSET Σ2 PMc (wz (symaddr (Symbols.Asan.s_deflateReset + 0xf4)%Z)) (wz (sp_ + -48)) gp (wz TP_A) u0 u1 u2 (wz (dl_As L + 5928)) (wz SHB) (wz (dl_Ah L)) (wz 0) (wz (2 * ds_hash_size X - 2)) x13' b4 b5 b6 b7
           (wz (dl_As L)) (wz 0) s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F2 fc2 m3 (dl_Ah L) (2 * ds_hash_size X - 2) (Z_to_bv 8 0) lo FDO MST).
  + reflexivity.
  + reflexivity.
  + reflexivity.
  + lia.
  + lia.
  + exact (checked_dst_live RT AF Σ2 m3 (wz (sp_ + -48)) (dl_Ah L) (2 * ds_hash_size s) (dl_Ah L) (2 * ds_hash_size X - 2) ART3 INh2 ltac:(lia) ltac:(lia) ltac:(lia)).
  + exact ART3.
  + exact MI3.
  + unfold call_ok. rewrite EU48. split; [exact ST3|]. split; [exact LOW2|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
    clear - AL G_LO. subst sp_. Z.div_mod_to_equations. lia.
  + exact Hc3'.
  + intros c4 Hc4. clear Hc3'.
    destruct (ASTA_unpack RT Σ2 _ _ c4 Hc4) as (ms4 & (m4 & RS4 & (ART4 & MI4 & WM4 & ST4) & PRES4 & BZ4) & Hc4'). clear Hc4.
    destruct RS4 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F4 & ->).
    rewrite EU48 in ST4, PRES4. rewrite (ret_pc_even (symaddr (Symbols.Asan.s_deflateReset + 0xf4)%Z)) in Hc4' by lia.

    assert (PW4 : forall a : word, (fun x => aclient (rt_live RT Σ2) (rt_frames RT Σ2) (sp_ + -48) x /\ ~ (dl_Ah L <= x < dl_Ah L + (2 * ds_hash_size X - 2))) (bv_unsigned a) -> m4 a = m3 a)
      by (intros a [H1 H2]; exact (PRES4 a H1 H2)).
    assert (FR3 : rw_cells asegs m3 (sp_ + -48) (drR_saved j0 s3 s2 s1 s0 ra)).
    { apply (rw_cells_agree asegs m2 m3 _ _ FR2). apply (agree_iv_of_munch _ m2 m3 _ _ MU3); [lia| unfold drR_saved; cbn [cells_size csize Nat.add]; lia|].
      unfold drR_saved. cbn [cells_size csize Nat.add disjoint_from]. lia. }
    assert (FR4 : rw_cells asegs m4 (sp_ + -48) (drR_saved j0 s3 s2 s1 s0 ra)).
    { apply (rw_cells_agree asegs m3 m4 _ _ FR3). apply (agree_iv_of_pw _ m3 m4 _ _ PW4); [lia| unfold drR_saved; cbn [cells_size csize Nat.add]; lia|].
      intros x Hx. unfold drR_saved in Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; unfold USTACK_TOP in *; lia| lia]. }
    assert (GA4 : rw_cells asegs m4 (dl_As L) (dsA_cells L (set_window_size X (2 * ds_w_size X)) h1 h2 h3 h4 h5)).
    { apply (rw_cells_agree asegs m3 m4 _ _ GA3). apply (agree_iv_of_pw _ m3 m4 _ _ PW4); [lia| unfold dsA_cells; cbn [cells_size csize Nat.add]; lia|].
      intros x Hx. unfold dsA_cells in Hx. cbn [cells_size csize Nat.add] in Hx. split; [right; right; left; exists (dl_As L), 5968; split; [exact INs2| lia]| lia]. }
    assert (GD3 : rw_cells asegs m3 (dl_As L + 5881) (dsD_cells L X hd0 hd1 hd2 hd3 hd4)).
    { apply (rw_cells_agree asegs m2 m3 _ _ GD2). apply (agree_iv_of_munch _ m2 m3 _ _ MU3); [lia| unfold dsD_cells; cbn [cells_size csize Nat.add]; lia|].
      unfold dsD_cells. cbn [cells_size csize Nat.add disjoint_from]. lia. }
    assert (GD4 : rw_cells asegs m4 (dl_As L + 5881) (dsD_cells L X hd0 hd1 hd2 hd3 hd4)).
    { apply (rw_cells_agree asegs m3 m4 _ _ GD3). apply (agree_iv_of_pw _ m3 m4 _ _ PW4); [lia| unfold dsD_cells; cbn [cells_size csize Nat.add]; lia|].
      intros x Hx. unfold dsD_cells in Hx. cbn [cells_size csize Nat.add] in Hx. split; [right; right; left; exists (dl_As L), 5968; split; [exact INs2| lia]| lia]. }
    assert (HC4 : rw_cells asegs m4 (dl_Ah L + (2 * ds_hash_size X - 2)) [C2 (wz 0)]).
    { apply (rw_cells_agree asegs m3 m4 _ _ HC3). apply (agree_iv_of_pw _ m3 m4 _ _ PW4); [lia| cbn [cells_size csize Nat.add]; lia|].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. split; [right; right; left; exists (dl_Ah L), (2 * ds_hash_size s); split; [exact INh2| lia]| lia]. }
    assert (LIB4 : LIB_A m4).
    { apply (LIB_A_pres_ex _ _ _ _ _ m3 m4 (LIB_A_of_munch m2 m3 _ LIB2 MU3 ltac:(intros x Hx; pose proof (LIBR x Hx); cbn [outside]; lia)) PRES4).
      intros x Hx. pose proof (LIBR x Hx). lia. }

    assert (ZT4 : zsh asegs m4 778912 20).
    { apply (zsh_of_acc m4 778912 20); [reflexivity| lia| cbn; lia|]. change (8 * Z.of_nat 20) with 160.
      apply (af_acc_static RT AF Σ2 m4 778912 160 ART4); [lia|]. intros i Hi. split; [apply client_static_intro; lia| lia]. }
    assert (WC4 : wclient [(dl_As L, dl_As L + 212); (dl_As L + 5928, dl_As L + 5936); (dl_As L + 5960, dl_As L + 5964)] (rt_live RT Σ2) (rt_frames RT Σ2) lo).
    { apply wclient_cons; [intros x Hx; right; right; left; exists (dl_As L), 5968; split; [exact INs2| lia]|].
      apply wclient_cons; [intros x Hx; right; right; left; exists (dl_As L), 5968; split; [exact INs2| lia]|].
      apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (dl_As L), 5968. split; [exact INs2| lia]. }
    assert (AM4 : forall m', munch [(dl_As L, dl_As L + 212); (dl_As L + 5928, dl_As L + 5936); (dl_As L + 5960, dl_As L + 5964)] m4 m' -> wmono asegs m4 m' -> ART RT Σ2 m')
      by (intros m' MU WM; exact (ART_of_munch RT AF Σ2 m4 m' _ lo ART4 LOW2 MU WM WC4)).

    pose proof (drR_w3 RT AF AXF Σ2 L X lo sp_ gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO G_LOS G_SPH LAY BEL LVb ltac:(lia) ltac:(lia) HHM RLX
                  w0 w1 w2 (wz (dl_Ah L)) d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 ra F4 fc2 m4 j0 h1 h2 h3 h4 h5 hd0 hd1 hd2 hd3 hd4
                  MI4 AM4 FR4 ST4 GA4 GD4 (LIB_A_configuration_table m4 LIB4) ZT4) as W.
    unfold drRR in W.
    walk_cps W c4 Hc4' Σ2 MST. intros c5 Hc5. clear Hc4'.
    apply Hk. exists Σ2. split; [| exact SAME2].
    eapply ASTA_conseq; [exact Hc5|]. intros ms (m5 & y11 & y12 & y13 & y14 & -> & MU5 & WM5 & MI5 & STK5 & (k1 & k2 & k3 & k4 & k5 & GA5) & (k6 & GD5)).
    exists (wz 0), m5. split; [rewrite ESP; unfold ret_stF; do 16 eexists; reflexivity|].
    split.
    { split; [exact (AM4 m5 MU5 WM5)|]. split; [exact MI5|]. split; [| exact STK5].
      exact (wmono_trans _ _ _ _ WM1 (wmono_trans _ _ _ _ WM2 (wmono_trans _ _ _ _ WM3 (wmono_trans _ _ _ _ WM4 WM5)))). }
    split.
    { intros a Ha Ho. pose proof Ho as Ho'. unfold dr_WAG in Ho'. cbn [outside] in Ho'. destruct Ho' as (Ho1 & Ho2 & Ho3 & Ho4 & _).
      assert (Ha' : aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -48) (bv_unsigned a)) by (apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| auto| auto| lia]).
      assert (Ha2 : aclient (rt_live RT Σ2) (rt_frames RT Σ2) (sp_ + -48) (bv_unsigned a)) by (rewrite LV2, FRS2; exact Ha').
      rewrite (MU5 a) by (cbn [outside]; repeat split; lia).
      rewrite (PRES4 a); [| exact Ha2| lia].
      rewrite (MU3 a) by (cbn [outside]; repeat split; lia).
      rewrite (PRES2 a); [| exact Ha'| unfold rkR_W; cbn [outside]; repeat split; lia].
      apply MU1. cbn [outside]. split; [lia| exact I]. }
    split; [reflexivity|].

    assert (ZS5 : rw_cells asegs m5 (dl_S L) (zs_rawRA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 2) p3 (wz (if ds_wrap s =? 2 then 0 else 1)) resv)).
    { apply (rw_cells_agree asegs m2 m5 _ _ ZS2). intros x Hx. unfold zs_rawRA, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
      unfold wa. rewrite (MU5 (wz x)) by (rewrite unsigned_lit by lia; cbn [outside]; repeat split; lia).
      rewrite (PRES4 (wz x)); [| rewrite unsigned_lit by lia; home_ac| rewrite unsigned_lit by lia; lia].
      apply MU3. rewrite unsigned_lit by lia. cbn [outside]. repeat split; lia. }
    split; [exact ZS5|].
    assert (HZ5 : u8arr asegs m5 (dl_Ah L) (repeat (Z_to_bv 8 0) (Z.to_nat (2 * ds_hash_size X - 2)))).
    { apply (u8arr_agree asegs m4 m5).
      - split; [exact BZ4|]. rewrite repeat_length. replace (Z.of_nat (Z.to_nat (2 * ds_hash_size X - 2))) with (2 * ds_hash_size X - 2) by lia.
        apply (wr_at_transport asegs m3 m4); [| exact WM4]. destruct HB3 as [_ HW3]. rewrite LHB in HW3. exact HW3.
      - rewrite repeat_length. apply (agree_iv_of_munch _ m4 m5 _ _ MU5); [lia| lia| cbn [disjoint_from]; lia]. }
    assert (HC5 : rw_cells asegs m5 (dl_Ah L + (2 * ds_hash_size X - 2)) [C2 (wz 0)]).
    { apply (rw_cells_agree asegs m4 m5 _ _ HC4). apply (agree_iv_of_munch _ m4 m5 _ _ MU5); [lia| cbn [cells_size csize Nat.add]; lia| cbn [cells_size csize Nat.add disjoint_from]; lia]. }
    (* 1.4: lm_init rejoins the model (Zr_dresetAR.LM_RK1mR) *)
    rewrite (LM_RK1mR s kk).
    apply (DST_LMG m2 m5 L X k1 k2 k3 k4 k5 hd0 hd1 hd2 hd3 k6 DST2); [| exact GA5| exact GD5| exact HZ5| exact HC5].
    intros x Hx. unfold lm_keepG in Hx.
    assert (EX : bv_unsigned (wa x) = x) by (unfold wa; apply unsigned_lit; lia).

    assert (STEP : forall p n, In (p, n) (rt_live RT Σ2) -> p <= x < p + n ->
                   (dl_As L + 212 <= x /\ (x < dl_As L + 5928 \/ dl_As L + 5936 <= x) /\ (x < dl_As L + 5960 \/ dl_As L + 5964 <= x)
                    \/ x < dl_As L \/ dl_As L + 5968 <= x) ->
                   (x < dl_Ah L \/ dl_Ah L + 2 * ds_hash_size X <= x) -> m5 (wa x) = m2 (wa x)).
    { intros p n' INp Rx OA OH. clear Hx.
      rewrite (MU5 (wa x)) by (rewrite EX; cbn [outside]; repeat split; lia).
      rewrite (PRES4 (wa x)); [| rewrite EX; right; right; left; exists p, n'; split; [exact INp| lia]| rewrite EX; lia].
      apply MU3. rewrite EX. cbn [outside]. repeat split; lia. }
    destruct Hx as [Hx|[Hx|[Hx|Hx]]].
    - pose proof (lag_sh _ _ _ _ _ LAY) as A1. unfold apart in A1. apply (STEP (dl_As L) 5968 INs2); lia.
    - pose proof (lag_sw _ _ _ _ _ LAY) as A1. pose proof (lag_wh _ _ _ _ _ LAY) as A2. unfold apart in A1, A2.
      apply (STEP (dl_Aw L) (2 * ds_w_size X) ltac:(apply LVb; do 3 right; left; reflexivity)); lia.
    - pose proof (lag_sp _ _ _ _ _ LAY) as A1. pose proof (lag_ph _ _ _ _ _ LAY) as A2. unfold apart in A1, A2.
      apply (STEP (dl_Ap L) (2 * ds_w_size X) ltac:(apply LVb; do 2 right; left; reflexivity)); lia.
    - pose proof (lag_sb _ _ _ _ _ LAY) as A1. pose proof (lag_hb _ _ _ _ _ LAY) as A2. unfold apart in A1, A2.
      apply (STEP (dl_Ab L) (4 * ds_lit_bufsize X) ltac:(apply LVb; left; reflexivity)); lia.
Qed.
End DR2R.

(** the closed V form for g-residue's RtDinitJ (RESETR at the V class): _tr_init discharged by Zr_trinitARV *)
Theorem dresetAR_proofV_closed : forall RT, art_facts RT -> art_xfacts RT -> memset_icontractV RT e_asan_memset ->
  dresetAR_cpsV RT.
Proof.
  intros RT AF AXF MSET. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.A.Zr_trinitARV.tr_init_proofARV RT AF MSET) as TI.
  first [exact (dresetAR_proofV RT AF AXF MSET TI) | exact (dresetAR_proofV RT AF MSET TI)].
Qed.

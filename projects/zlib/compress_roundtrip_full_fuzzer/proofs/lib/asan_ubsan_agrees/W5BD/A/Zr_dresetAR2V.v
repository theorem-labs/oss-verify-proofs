(* W5BD clone (                         ,                       ): W5BR/A/Zr_dresetAR2V.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(*                         (          s2): the V-CLASS COPY at B of W5BR/A/Zr_dresetAR2.v (mmap-port's          , md5
                                   ), made by                           with my A generator's edits (                 ): the class
   [fdfs_only PMc] -> [vmgrow_stable PMc], the memset interceptor at [memset_icontractV], _tr_init at
   [tr_init_cpsAGV], the V names; nothing else.  NEW. *)
(* W5BR B port (mmap-port           ): B twin of                       md5                                 , re-composed
   on P4's W5B/A/Z_dresetA2 (deflateResetKeep_proofA: one walk, _tr_init, the return) *)
(* B14 combined 1.4 (                       ): from the b5 copy (md5                                 ), with the
   ASan 1.4 W5AR edition's edits.  1.4's deflateResetKeep (       ): _tr_init returns to        ; it clears gzhead
   (premise [ds_gzhead s = 0], ZAr_env.dresetAR_cps at 1.4) and keeps s->matches in s2 across _tr_init at level 0;
   after _tr_init it stores matches and the match fields (Zr_dresetAR.rkR_w3 at the runtime state _tr_init leaves).
   The post's state is [set_matches (RK1R s) k] for some [k] (Zr_dresetAR.RK1R; deflateReset's lm_init rejoins the
   model, Zr_dresetAR.LM_RK1mR).  The live chunk is 5968. *)
(** * W5BR.A.Zr_dresetAR2 — deflateResetKeep's contract on the RT-both round-trip image at every geometry and wrap
      (mmap-port,           ; the B twin of                    )

    P4's W5B/A/Z_dresetA2.deflateResetKeep_proofA over W5BR/A/ZG_drepG's rep: the walks W5BR/A/Zr_dresetAR (rkR_w1,
    entry -> _tr_init; rkR_w3, the return) and _tr_init at every geometry ([TRINITG], W5BR/A/ZAr_env.tr_init_cpsAG).
    On B deflateResetKeep zeroes pending / pending_out by stores, so the A twin's memset call (and its [MSET] step) is
    gone; [MSET] stays a hypothesis of the theorem so that                     reads the A twin's interface.
    The stream's adler after it: 0 at the gzip wrap, 1 otherwise. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_rlkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RetF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.A.ZAr_dinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.A.ZAr_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.A.ZAr_envV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.A.Zr_dresetAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section RK2R.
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
  DSTiAG haI asegs m L s -> rw_cells asegs m (dl_S L) (zs_rawRA (dl_As L) ni ai ti no ao to p1 p2 dt p3 adl resv) ->
  deflateStateCheck s = false -> 0 <= ds_wrap s <= 2 -> ds_gzhead s = 0 ->
  denvAG RT Σ m L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s) (bv_unsigned sp) lo -> lo + ZA_RK_STACK_R <= bv_unsigned sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_DRESETKEEP_R m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (rkR_W L lo (bv_unsigned sp)) 0 m
            (fun v m' => v = wz 0
                         /\ rw_cells asegs m' (dl_S L) (zs_rawRA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 2) p3 (wz (if ds_wrap s =? 2 then 0 else 1)) resv)
                         /\ exists k, DSTAG haI asegs m' L (set_matches (RK1R s) k))).
Proof using AF MSET TRINITG.
  intros until lo. intros FDO MST -> -> ST0i ZS CHK WR HGZ ENV DEPTH. intros T c Hc Hk.
  pose proof (denvAG_geom RT AF Σ m L _ _ _ _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  destruct ENV as [ART0 MI0 STK0 LOW TOP AL SP0 LV HOME ZSH FRM LIBm].
  unfold ZA_RK_STACK_R, RT_STACK in DEPTH.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (stag_lay _ _ _ _ _ _ ST0i) as LAY. pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (stag_geo _ _ _ _ _ _ ST0i) as GEO0. geo_openAG GEO0.
  assert (G_LO : lo + 208 <= sp_) by lia.
  assert (BEL : dlay_belowAG L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s) lo sp_) by (unfold dlay_belowAG; repeat split; lia).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (shome_range RT AF Σ m _ _ ART0 HOME) as (FR0 & FRr1).
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEP1. pose proof (lag_zS _ _ _ _ _ LAY) as SEP9. unfold apart, sh_apart in SEP1, SEP9.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  assert (EU32 : bv_unsigned (wz (sp_ + -32)) = sp_ + -32) by (apply unsigned_lit; lia).

  assert (WC : wclient (rkR_W L lo sp_) (rt_live RT Σ) (rt_frames RT Σ) lo).
  { unfold rkR_W. apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
    apply wclient_cons; [intros x Hx; home_ac|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (dl_As L), 5968. split; [exact INs| lia]. }
  assert (AM : forall m', munch (rkR_W L lo sp_) m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU WM; exact (ART_of_munch RT AF Σ m m' _ lo ART0 LOW MU WM WC)).
  assert (LIBW : forall x, in_ranges LIB_FP x -> outside (rkR_W L lo sp_) x).
  { intros x Hx. pose proof (LIB_FP_range x Hx). destruct (lag_s _ _ _ _ _ LAY) as (_ & _ & _ & HAs). cbn [di_top haI] in RS, HAs.
    unfold rkR_W. cbn [outside]. unfold SEGTOP_A, ZA_SEGTOP in *. repeat split; lia. }

  pose proof (rkR_w1 RT AF Σ L s lo sp_ ni ai ti no ao to p1 p2 dt p3 adl resv gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m
                G_LO G_LOS G_SPH LAY BEL LOW LV AM CHK WR ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
                STK0 MI0 (af_client_consts RT AF Σ m ART0) ST0i ZS ZSH HGZ) as W.
  rewrite <- ESP in W.
  walk_cps W c Hc Σ MST. intros c3 Hc3.
  destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m3 & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y28 & y29 & y30 & y31 & F3 & fc3 & -> & MU3 & WM3 & MI3 & ST3 & FR3 & ZS3 & ZSH3 & DST3) & Hc3'). clear Hc3.

  assert (LIB3 : LIB_A m3).
  { apply (LIB_A_of_munch m m3 _ LIBm MU3). exact LIBW. }
  assert (ENV3 : denvAG RT Σ m3 L (ds_w_size (RK0 s)) (ds_hash_size (RK0 s)) (ds_lit_bufsize (RK0 s)) (bv_unsigned (wz (sp_ + -32))) lo).
  { rewrite EU32. constructor; try assumption.
    - exact (AM m3 MU3 WM3).
    - unfold USTACK_TOP in *. lia.
    - clear - AL G_LO. subst sp_. Z.div_mod_to_equations. lia.
    - unfold rt_ceil in *. lia.
    }
  eapply (cps_realizes asegs _ _ T c3).
  { apply (TRINITG Σ PMc (wz (symaddr (Symbols.Asan.s_deflateResetKeep + 0x3d8)%Z)) (wz (sp_ + -32)) gp (wz TP_A) y5 y6 y7 (wz (dl_As L)) (wz SHB) (wz (dl_As L)) y11 y12 y13 y14 y15 y16 y17
             y18 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31 F3 fc3 m3 L (RK0 s) lo
             FDO MST eq_refl eq_refl DST3 ENV3). rewrite EU32. unfold ZA_TRINIT_STACK_R, RT_STACK. lia. }
  { exact Hc3'. }
  clear Hc3'. intros c4 (Σ4 & Hc4 & SAME4).
  destruct (ASTA_unpack RT Σ4 _ _ c4 Hc4) as (ms4 & (v4 & m4 & RS4 & (ART4 & MI4 & WM4 & ST4) & PRES4 & DST4) & Hc4'). clear Hc4.
  destruct RS4 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F4 & fc4 & ->).
  rewrite EU32 in ST4, PRES4. rewrite (ret_pc_even (symaddr (Symbols.Asan.s_deflateResetKeep + 0x3d8)%Z)) in Hc4' by lia.
  pose proof SAME4 as (LV4 & FRS4 & SP4 & VSH4 & CR4).

  assert (PW4 : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -32) x /\ outside [(lo, sp_ + -32); (dl_As L, dl_As L + DS_SIZE)] x) (bv_unsigned a) -> m4 a = m3 a)
    by (intros a [H1 H2]; exact (PRES4 a H1 H2)).
  assert (FR4 : rw_cells asegs m4 (sp_ + -32) (rkR_saved s2 s1 s0 ra)).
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
                w0 w1 w2 v4 d1 d2 d3 d4 d5 d6 d7 y18 w3 w4 w5 w6 ra F4 fc4 m4 (tr_init (RK0 s)) MI4 FR4 ST4 AM4 DST4) as W.
  walk_cps W c4 Hc4' Σ4 MST. intros c5 Hc5. clear Hc4'.
  apply Hk. exists Σ4. split; [| exact SAME4].
  eapply ASTA_conseq; [exact Hc5|]. intros ms (m5 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & k & -> & STK5 & MU5 & WM5 & MI5 & DST5).
  exists (wz 0), m5. split; [rewrite ESP; unfold ret_stF; do 16 eexists; reflexivity|].
  split; [split; [exact (AM4 m5 MU5 WM5)| split; [exact MI5| split; [exact (wmono_trans _ _ _ _ WM3 (wmono_trans _ _ _ _ WM4 WM5))| exact STK5]]]|].
  split.
  { intros a Ha Ho. pose proof Ho as Ho'. unfold rkR_W in Ho'. cbn [outside] in Ho'. destruct Ho' as (Ho1 & Ho2 & Ho3 & _).
    assert (Ha' : aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -32) (bv_unsigned a)) by (apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| auto| auto| lia]).
    rewrite (MU5 a) by (cbn [outside]; repeat split; lia).
    rewrite (PRES4 a); [| exact Ha'| cbn [outside]; repeat split; lia].
    apply MU3. exact Ho. }
  split; [reflexivity|]. split.
  { apply (rw_cells_agree asegs m4 m5 _ _ ZS4). apply (agree_iv_of_munch _ m4 m5 _ _ MU5); [lia| |].
    - unfold zs_rawRA, zs_pub. cbn [cells_size csize Nat.add app]. lia.
    - unfold zs_rawRA, zs_pub. cbn [cells_size csize Nat.add app disjoint_from]. lia. }
  exists k. unfold RK1R. exact DST5.
Qed.
End RK2R.

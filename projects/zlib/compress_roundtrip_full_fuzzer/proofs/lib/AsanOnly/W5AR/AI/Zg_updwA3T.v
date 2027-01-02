(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** updatewindow on a state that already has its window, with the transfer: the contract [updatewindow_cpsGT] is
    [updatewindow_cpsG] with the premise that the window exists, and its post also says that every model invariant of
    the start state holds at the end state.  [updatewindow_proofGT] proves it without an allocator contract: with a
    window, updatewindow does not allocate and ends in its start state.  NEW, beside the originals, which are
    unchanged. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_updwin_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_updwin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_updwin_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_updwin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefUpdWin1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_updwA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_updwA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_updwA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_updwA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.AI.ZAr_rtzalloc_ch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_trans.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
#[local] Existing Instance harness_allocator.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.AI.Zg_updwA3.

Section UPDWG3T.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.
Local Notation updw_tailG :=
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.AI.Zg_updwA3.updw_tailG RT AF MCPY).
Local Notation updw_tailGF :=
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.AI.Zg_updwA3.updw_tailGF RT AF MCPY).

Definition updatewindow_cpsGT : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : ilay) (s : inflate_state) (c : icall) (src : arr) (put copy E lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> tp = wz TP_A ->
  a0 = wz (il_S L) -> a1 = wz E -> a2 = wz copy ->
  IREP haII asegs m L s c -> ienvA RT Σ m L s (bv_unsigned sp) lo -> lo + ZA_UPDW_STACK <= bv_unsigned sp ->
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX -> mcost (iwsz s) <= rt_credit RT Σ ->
  ((exists ras, In (0x85234 :: ras) SITE_TRACES /\ za_chain m sp s0 ras)
   \/ unwind_wild m (stack_top_of (rt_sp0 RT Σ)) (Z_to_bv 64 0x85234) s0 sp) ->
  8 <= is_wbits s <= 15 -> 0 <= copy < 2^32 -> (is_wsize s <> 0 -> is_wsize s = iwsz s) -> 0 <= uw_wnext0 s < iwsz s -> 0 <= uw_whave0 s <= iwsz s ->
  bytes_at asegs m (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) ->

  (exists p k, ((In (p, k) (rt_live RT Σ) /\ ~ In (p, k) (ichunks L s))
                \/ ((exists f kf, In (f, kf) (rt_frames RT Σ) /\ f <= p /\ p + k <= f + fs_size kf - 8) /\ acc asegs m p k))
               /\ p <= E - copy /\ E <= p + k) ->
  is_window_blk s <> None ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_UPDATEWINDOW m)))
    (fun cf => exists (Σ' : rts RT) (Aw : Z) (sw : inflate_state),
       (forall mo, ARTM RT Σ mo -> ARTM RT Σ' mo) /\
       ASTA RT Σ' PMc (fun ms => exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz 0) m' ms
            /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (updw_W L Aw (iwsz s)) m m'
            /\ IREP haII asegs m' (il_setw L Aw) (updw_core sw src put copy) c) cf
       /\ match is_window_blk s with
          | Some _ => Aw = il_Aw L /\ sw = s /\ rt_live RT Σ' = rt_live RT Σ
          | None => (exists junk, Z.of_nat (length junk) = iwsz s /\ sw = s_fresh s 6%N junk) /\ rt_live RT Σ' = (Aw, iwsz s) :: rt_live RT Σ
          end
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ rt_credit RT Σ - match is_window_blk s with Some _ => 0 | None => mcost (iwsz s) end <= rt_credit RT Σ').

Theorem updatewindow_proofGT : updatewindow_cpsGT.
Proof.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L s c src put copy E lo.
  intros FDO MST -> -> -> -> IR EN LOR LVM CRED UW Hwb Hc Hws Hwn Hwh SRC SRCA HSOME. intros T cf Hcf Hk.

  destruct UW as [UW | (wras & WINT & _)];
    [| exfalso; rewrite unsigned_lit in WINT by lia; unfold WILD_SITES in WINT; cbn [In] in WINT;
       destruct WINT as [E0|[E0|[]]]; discriminate E0].
  pose proof IR as ((p1 & p2 & dt & p3 & resv & CELLS0) & ISTm). pose proof ISTm as [GA0 GT0 Gl0 Gw0 Gc0 GW0 ARR LAY].
  destruct EN as [ART0 MI0 ST0 LOW SPT SPA SP0 LVI FRM ZS0 FRS].
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP in Hcf.
  assert (SPR : 0 <= sp_ < 2^64) by (subst sp_; apply bv_unsigned_in_range).
  unfold ZA_UPDW_STACK, al_updw_stack, harness_allocator in LOR.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct FRM as (f & kf & INf & Hf1 & Hf2).
  pose proof (af_frames_range RT AF Σ m f kf ART0 INf) as (Ff0 & Ff1 & _ & FRL). pose proof (fs_size_nonneg kf) as FSZ.
  assert (INs : In (il_As L, 7176) (rt_live RT Σ)) by (apply LVI; apply ichunks_state).
  pose proof (af_live_range RT AF Σ m (il_As L) 7176 ART0 INs) as (_ & AsR & _).
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & _) & RW).
  assert (LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in *; lia).
  assert (SPH : sp_ + 16 <= 2^47) by (unfold USTACK_TOP in SPT; lia).
  assert (SLO : il_S L + 112 <= lo) by (unfold STACK_WIN in *; lia).
  assert (AsLO : il_As L + 7176 <= lo) by (unfold STACK_WIN in *; lia).
  assert (EU112 : bv_unsigned (wz (sp_ + -112)) = sp_ + -112) by (apply unsigned_lit; lia).
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.


  destruct SRCA as (p & k & [(INp & NIp) | ((g & kg & INg & Hgp1 & Hgp2) & ACCgp)] & Hp1 & Hp2).
  {
  pose proof (af_live_range RT AF Σ m p k ART0 INp) as (P0 & PR & _).
  assert (PLO : p + k <= lo) by (unfold STACK_WIN in *; lia).
  destruct (in_split _ _ INs) as (k1 & k2 & LVs).
  assert (NEs : (p, k) <> (il_As L, 7176)) by (intros E0; apply NIp; rewrite E0; apply ichunks_state).
  pose proof (af_live_disj RT AF Σ m (il_As L) 7176 p k k1 k2 ART0 LVs (in_split_other _ _ _ _ _ LVs INp NEs)) as APs.
  destruct (is_window_blk s) as [b|] eqn:HB.
  -
    specialize (RW ltac:(discriminate)). destruct RW as (Aw0 & Aw16 & AwH).
    assert (INw : In (il_Aw L, (iwsz s)) (rt_live RT Σ)) by (apply LVI; apply ichunks_window; rewrite HB; discriminate).
    pose proof (af_live_range RT AF Σ m (il_Aw L) (iwsz s) ART0 INw) as (_ & AwR & _).
    assert (AwLO : il_Aw L + (iwsz s) <= lo) by (unfold STACK_WIN in *; lia).
    destruct (in_split _ _ INw) as (l1 & l2 & LVw).
    assert (NEw : (p, k) <> (il_Aw L, (iwsz s))) by (intros E0; apply NIp; rewrite E0; apply ichunks_window; rewrite HB; discriminate).
    pose proof (in_split_other _ _ _ _ _ LVw INp NEw) as INp'.

    pose proof (updw_wa (ALLOC := harness_allocator) RT AF sp_ lo (il_S L) L s c gp (wz TP_A) p1 p2 p3 dt resv eq_refl
      ltac:(lia) LOS SPH LAY SLO AsLO Hwb
                  ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 E copy b Σ F fc m
                  ST0 (af_client_consts RT AF Σ m ART0) MI0 ART0 LOW INs CELLS0 ZS0 GA0 HB) as W.
    unfold ZA_UPDATEWINDOW in Hcf. change 675064 with
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_updwA.ZA_UPDATEWINDOW in Hcf.
    walk_cps W cf Hcf Σ MST. intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & x10 & x11 & x12 & x13 & j & -> & MU1 & WM1 & MI1 & ST1 & FR1 & CELLS1 & ZS1 & GA1) & Hc1'). clear Hc1.
    assert (IR1 : IREP haII asegs m1 L s c).
    { split; [exists p1, p2, dt, p3, resv; exact CELLS1|]. apply (IST_agree haII asegs m m1 L s ISTm).
      intros a Ha. apply MU1. unfold wa. destruct (in_ichunks L s a Ha) as (q & n & Hq & Hqa).
      destruct (ichunks_in L s q n Hq) as [E0|(_ & E0)]; injection E0 as -> ->; rewrite unsigned_lit by lia; cbn [outside]; (split; [lia| exact I]). }
    eapply (cps_realizes asegs _ _ T cf1); [| exact Hc1'|].
    { apply (updw_tailG Σ PMc ra t0 t1 t2 x10 x11 x12 x13 a4 a5 a6 a7 s4 s7 s9 s10 s11 t3 t4 t5 t6 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra j gp F fc m1
               sp_ lo L s c src put copy E b p k l1 l2 FDO MST ltac:(unfold ZA_UPDW_STACK, al_updw_stack,
                 harness_allocator; lia) LOS SPH SPA LAY SLO AsLO AwLO);
        [| exact MI1| exact LOW| exact ST1| exact INs| exact LVw| exists f, kf; split; [exact INf| split; [exact Hf1| exact Hf2]]
         | exact FR1| exact IR1| exact ZS1| exact HB| exact Hwb| exact Hc| exact Hws| exact Hwn| exact Hwh| | exact INp'| exact APs| exact Hp1| exact Hp2].
      - apply (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia.
      - apply (bytes_at_agree asegs m m1 _ _ SRC). rewrite length_map. unfold arr_slice. rewrite arr_slice_nat_length.
        apply (agree_iv_munch _ m m1 _ _ MU1); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I]. }
    intros cf7 Hc7. apply Hk. exists Σ, (il_Aw L), s. rewrite ?HB. split; [exact (fun _ h => h)|].
    split; [| split; [split; [reflexivity| split; reflexivity]| split; [reflexivity| split; [reflexivity| split; [reflexivity| unfold mcost; destruct ((iwsz s) <=? 64512); lia]]]]].
    eapply ASTA_conseq; [exact Hc7|]. intros ms (m7 & RS7 & (ART7 & MI7 & WM7 & ST7) & PRES7 & IR7 & ZS7).
    exists m7. split; [rewrite ESP; exact RS7|].
    split. { split; [exact ART7| split; [exact MI7| split; [exact (wmono_trans asegs m m1 m7 WM1 WM7)| exact ST7]]]. }
    split. { intros a Ha Ho. pose proof (aclient_low RT AF Σ m sp_ lo (bv_unsigned a) ART0 LOW Ha) as AL.
             rewrite (PRES7 a Ha Ho). apply MU1. cbn [outside]. split; [lia| exact I]. }
    replace (il_setw L (il_Aw L)) with L by (destruct L; reflexivity). exact IR7.
  -
    exfalso. congruence.
  }
  {

  assert (Hg1 : g <= E - copy) by lia.
  assert (Hg2 : E <= g + fs_size kg - 8) by lia.
  assert (ACCg : acc asegs m (E - copy) copy) by (apply (acc_sub asegs m p k); [exact ACCgp| lia| lia]).
  clear Hgp1 Hgp2 ACCgp Hp1 Hp2. clear p k.

  pose proof (af_frames_range RT AF Σ m g kg ART0 INg) as (P0 & PR & _ & FRLg). pose proof (fs_size_nonneg kg) as FSZg.
  assert (PLO : g + fs_size kg <= lo) by (unfold STACK_WIN in *; lia).
  pose proof (FRLg (il_As L) 7176 INs) as APs.
  pose proof (proj1 (af_fshadow_apart RT AF Σ m g kg ART0 INg) (il_As L) 7176 INs) as APSs.
  pose proof (shad_mono g (E - copy) Hg1) as SHg1.
  assert (SHg2 : shad (E - copy + copy - 1) + 1 <= shad (g + fs_size kg)).
  { unfold shad. replace (g + fs_size kg) with ((g + fs_size kg - 8) + 1 * 8) by lia. rewrite Z.div_add by lia.
    pose proof (Z.div_le_mono (E - copy + copy - 1) (g + fs_size kg - 8) 8 ltac:(lia) ltac:(lia)). lia. }
  pose proof (shad_mono (E - copy) (E - copy + copy - 1)) as SHm.
  destruct (is_window_blk s) as [b|] eqn:HB.
  -
    specialize (RW ltac:(discriminate)). destruct RW as (Aw0 & Aw16 & AwH).
    assert (INw : In (il_Aw L, (iwsz s)) (rt_live RT Σ)) by (apply LVI; apply ichunks_window; rewrite HB; discriminate).
    pose proof (af_live_range RT AF Σ m (il_Aw L) (iwsz s) ART0 INw) as (_ & AwR & _).
    assert (AwLO : il_Aw L + (iwsz s) <= lo) by (unfold STACK_WIN in *; lia).
    destruct (in_split _ _ INw) as (l1 & l2 & LVw).

    pose proof (updw_wa (ALLOC := harness_allocator) RT AF sp_ lo (il_S L) L s c gp (wz TP_A) p1 p2 p3 dt resv eq_refl
      ltac:(lia) LOS SPH LAY SLO AsLO Hwb
                  ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 E copy b Σ F fc m
                  ST0 (af_client_consts RT AF Σ m ART0) MI0 ART0 LOW INs CELLS0 ZS0 GA0 HB) as W.
    unfold ZA_UPDATEWINDOW in Hcf. change 675064 with
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_updwA.ZA_UPDATEWINDOW in Hcf.
    walk_cps W cf Hcf Σ MST. intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & x10 & x11 & x12 & x13 & j & -> & MU1 & WM1 & MI1 & ST1 & FR1 & CELLS1 & ZS1 & GA1) & Hc1'). clear Hc1.
    assert (IR1 : IREP haII asegs m1 L s c).
    { split; [exists p1, p2, dt, p3, resv; exact CELLS1|]. apply (IST_agree haII asegs m m1 L s ISTm).
      intros a Ha. apply MU1. unfold wa. destruct (in_ichunks L s a Ha) as (q & n & Hq & Hqa).
      destruct (ichunks_in L s q n Hq) as [E0|(_ & E0)]; injection E0 as -> ->; rewrite unsigned_lit by lia; cbn [outside]; (split; [lia| exact I]). }

    assert (ACC1 : acc asegs m1 (E - copy) copy).
    { destruct (Z_le_gt_dec copy 0) as [C0| C0]; [intros i Hi; lia|].
      apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_trans.acc_transport _ m m1 (E -
        copy) copy ACCg MU1 ltac:(lia)). cbn [disjoint_from].
      pose proof (SHm ltac:(lia)) as SHm'. pose proof (shad_range (g + fs_size kg) ltac:(unfold USTACK_TOP in *; lia)) as SRg.
      unfold SHB, K_HIGH_SHADOW_hi in SRg. split; [lia| exact I]. }
    eapply (cps_realizes asegs _ _ T cf1); [| exact Hc1'|].
    { apply (updw_tailGF Σ PMc ra t0 t1 t2 x10 x11 x12 x13 a4 a5 a6 a7 s4 s7 s9 s10 s11 t3 t4 t5 t6 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra j gp F fc m1
               sp_ lo L s c src put copy E b g kg l1 l2 FDO MST ltac:(unfold ZA_UPDW_STACK, al_updw_stack,
                 harness_allocator; lia) LOS SPH SPA LAY SLO AsLO AwLO);
        [| exact MI1| exact LOW| exact ST1| exact INs| exact LVw| exists f, kf; split; [exact INf| split; [exact Hf1| exact Hf2]]
         | exact FR1| exact IR1| exact ZS1| exact HB| exact Hwb| exact Hc| exact Hws| exact Hwn| exact Hwh| | exact INg| exact Hg1| exact Hg2| exact ACC1].
      - apply (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia.
      - apply (bytes_at_agree asegs m m1 _ _ SRC). rewrite length_map. unfold arr_slice. rewrite arr_slice_nat_length.
        apply (agree_iv_munch _ m m1 _ _ MU1); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I]. }
    intros cf7 Hc7. apply Hk. exists Σ, (il_Aw L), s. rewrite ?HB. split; [exact (fun _ h => h)|].
    split; [| split; [split; [reflexivity| split; reflexivity]| split; [reflexivity| split; [reflexivity| split; [reflexivity| unfold mcost; destruct ((iwsz s) <=? 64512); lia]]]]].
    eapply ASTA_conseq; [exact Hc7|]. intros ms (m7 & RS7 & (ART7 & MI7 & WM7 & ST7) & PRES7 & IR7 & ZS7).
    exists m7. split; [rewrite ESP; exact RS7|].
    split. { split; [exact ART7| split; [exact MI7| split; [exact (wmono_trans asegs m m1 m7 WM1 WM7)| exact ST7]]]. }
    split. { intros a Ha Ho. pose proof (aclient_low RT AF Σ m sp_ lo (bv_unsigned a) ART0 LOW Ha) as AL.
             rewrite (PRES7 a Ha Ho). apply MU1. cbn [outside]. split; [lia| exact I]. }
    replace (il_setw L (il_Aw L)) with L by (destruct L; reflexivity). exact IR7.
  -
    exfalso. congruence.
  }
Qed.
End UPDWG3T.

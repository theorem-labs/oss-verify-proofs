(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the syscall-return and channel-reader fields of the model's state). *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_atpointer/proofs/lib/A/X_open.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 328 of its 343 lines of code are new or changed and 214 lines of the source are left out. *)
(* Modified by Theorem Labs, 2027-01: the window of the new state is read by the new lemma win_set4; the faster step
   tactics of Lib/WalkMem.v are loaded. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure2 Z_updwin_pure.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_updwin Zg_updwin_pure Zg_updwin.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState RefUpdWin1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned R_unwind_chain RT_iface D_defs D_kit D_clx I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep ZG_irep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit ZA_ikit ZA_env ZA_ienv Z_dimgA Z_iimgA Z_updwA Z_updwA2 Zg_updwA Zg_updwA2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_zriA Z_infl_defsA Z_infl_c_kitA Zg_infl_defsA Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib Require Import asan_ubsan_halts_any_exit.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(* The window of the new state by a lemma: the kernel then has no need to compare whole states. *)
Local Lemma win_set4 : forall s w v n h, is_window (iset_whave (iset_wnext (iset_wsize (iset_window s w) v) n) h) = w.
Proof. reflexivity. Qed.

Section UPDWG3.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MALLOC : malloc_contract RT.
Hypothesis MCPY : memcpy_icontract RT e_asan_memcpy.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Lemma updw_tailG : forall (Σ : rts RT) PMc (x1 t0 t1 t2 x8 x10 x11 x12 x13 a4 a5 a6 a7 s4 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) (j : list byte) (gp : word) F fc (m : mem)
    (sp lo : Z) (L : ilay) (s : inflate_state) (c : icall) (src : arr) (put copy E : Z) (b : blk) (p k : Z) (l1 l2 : list (Z * Z)),
  fdfs_only PMc -> mat_stable PMc ->
  lo + ZA_UPDW_STACK <= sp -> 0x7fff7f800000 <= lo -> sp + 16 <= 2^47 -> sp mod 16 = 0 ->
  ilay_okA haII L s -> il_S L + 112 <= lo -> il_As L + 7176 <= lo -> il_Aw L + 32768 <= lo ->
  ART RT Σ m -> mem_inv bsegs m -> rt_sp0 RT Σ - STACK_WIN <= lo -> stk bsegs m lo (sp + -112) ->
  In (il_As L, 7176) (rt_live RT Σ) -> rt_live RT Σ = l1 ++ (il_Aw L, 32768) :: l2 ->
  (exists f kf, In (f, kf) (rt_frames RT Σ) /\ f <= il_S L /\ il_S L + 112 <= f + fs_size kf - 8) ->
  rw_cells bsegs m (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  IREP haII bsegs m L s c -> zsh bsegs m (il_S L) 14 -> is_window_blk s = Some b ->
  is_wbits s = 15 -> 0 <= copy < 2^32 -> (is_wsize s <> 0 -> is_wsize s = 32768) -> 0 <= uw_wnext0 s < 32768 -> 0 <= uw_whave0 s <= 32768 ->
  bytes_at bsegs m (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) ->
  In (p, k) (l1 ++ l2) -> (il_As L + 7176 <= p \/ p + k <= il_As L) -> p <= E - copy -> E <= p + k ->
  cps bsegs (ASTA RT Σ PMc (eq (MS (mkR x1 (wz (sp + -112)) gp (wz TP_A) t0 t1 t2 x8 (wz E) x10 x11 x12 x13 a4 a5 a6 a7
                                          (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (wz UPDW_J) fc None m (seg_rom bsegs))))
    (fun cf => ASTA RT Σ PMc (fun ms => exists m', ret_st cra (wz sp) gp (wz TP_A) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) m' ms
            /\ rt_after RT Σ sp lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) sp (updw_W L (il_Aw L)) m m'
            /\ IREP haII bsegs m' L (updw_core s src put copy) c /\ zsh bsegs m' (il_S L) 14) cf).
Proof.
  intros until l2. intros FDO MST LOR LOS SPT SPA LAY SLO AsLO AwLO ART0 MI0 LOW ST0 INs LV FRM FR0 IR ZS0 HB Hwb Hc Hws Hwn Hwh SRC INp APs Hp1 Hp2.
  intros T cf Hcf Hk. pose proof LOR as LOR0. unfold ZA_UPDW_STACK in LOR.
  pose proof IR as ((p1 & p2 & dt & p3 & resv & CELLS0) & ISTm). pose proof ISTm as [GA0 GT0 Gl0 Gw0 Gc0 GW0 ARR LAY'].
  assert (INw : In (il_Aw L, 32768) (rt_live RT Σ)) by (rewrite LV; apply in_or_app; right; left; reflexivity).
  assert (INp' : In (p, k) (rt_live RT Σ)) by (rewrite LV; apply in_app_or in INp; apply in_or_app; destruct INp as [H|H]; [left; exact H| right; right; exact H]).
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & _) & RW). specialize (RW ltac:(rewrite HB; discriminate)). destruct RW as (Aw0 & Aw16 & AwH).
  pose proof LAY as (_ & _ & AP & SHA & SHS & WAP). specialize (WAP ltac:(rewrite HB; discriminate)). destruct WAP as (_ & APw & APSw & SHw). unfold apart, sh_apart in AP, SHA, SHS, APw, APSw, SHw.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (af_live_range RT AF Σ m p k ART0 INp') as (P0 & P1 & _).
  assert (LW : arr_len (is_window s) = 32768) by (destruct ARR as (_ & _ & _ & AL); apply AL; rewrite HB; discriminate).
  assert (EU112 : bv_unsigned (wz (sp + -112)) = sp + -112) by (apply unsigned_lit; lia).

  set (wn := uw_wnext0 s) in *. set (wh := uw_whave0 s) in *.
  set (s1 := iset_whave (iset_wnext (iset_wsize s 32768) wn) wh).
  assert (ES1 : s1 = sA s) by (symmetry; apply sA_explicit; [exact Hwb| exact Hws]).
  assert (Hws1 : is_wsize s1 = 32768) by (subst s1; ired; reflexivity).
  assert (Hwn1 : 0 <= is_wnext s1 < 32768) by (subst s1; ired; exact Hwn).
  assert (Hwh1 : 0 <= is_whave s1 <= 32768) by (subst s1; ired; exact Hwh).
  assert (LW1 : arr_len (is_window s1) = 32768) by (subst s1; ired; exact LW).
  assert (HB1' : is_window_blk s1 = Some b) by (subst s1; ired; exact HB).

  pose proof (updw_wjG RT AF sp lo (il_S L) L s gp (wz TP_A) eq_refl ltac:(lia) LOS SPT LAY SLO AsLO Hwb
                x1 t0 t1 t2 x8 x10 x11 x12 x13 a4 a5 a6 a7 s4 s8 s9 s10 s11 t3 t4 t5 t6 E copy b Σ F fc m
                MI0 ART0 LOW INs GA0 HB Hws) as W.
  rewrite <- ES1 in W.
  walk_cps W cf Hcf Σ MST. intros cf3 Hc3. clear Hcf.
  destruct (ASTA_unpack RT Σ _ _ cf3 Hc3) as (ms3 & (m3 & x11' & -> & MU3 & WM3 & MI3 & GA3) & Hc3'). clear Hc3.
  assert (ART3 : ART RT Σ m3).
  { apply (ART_of_munch RT AF Σ m m3 _ lo ART0 LOW MU3 WM3). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
  pose proof (stk_wmono' m m3 _ _ ST0 WM3) as ST3.
  assert (FR3 : rw_cells bsegs m3 (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)).
  { apply (rw_cells_transport bsegs _ m m3 _ _ FR0 MU3 WM3). unfold updw_saved. cbn [cells_size csize Nat.add disjoint_from]. split; [lia| exact I]. }
  assert (GW3 : u8arr bsegs m3 (il_Aw L) (av8 (is_window s1) 32768)).
  { subst s1. ired. unfold iwin in GW0. rewrite HB in GW0. apply (u8arr_agree bsegs m m3 _ _ GW0). rewrite av8_length.
    apply (agree_iv_of_munch _ m m3 _ _ MU3); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I]. }
  assert (SRC3 : bytes_at bsegs m3 (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy))).
  { apply (bytes_at_agree bsegs m m3 _ _ SRC). rewrite len_sliceA.
    apply (agree_iv_of_munch _ m m3 _ _ MU3); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I]. }

  eapply (cps_realizes bsegs _ _ T cf3); [| exact Hc3'|].
  { destruct (Z_lt_le_dec copy 32768) as [CL|CG].
    - destruct (Z_le_gt_dec copy (32768 - is_wnext s1)) as [CD|CD].
      + apply (tailG_app RT AF MALLOC MCPY Σ PMc sp lo L s s1 c src put copy E b p k l1 l2 gp cra c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 j FDO MST LOR0 LOS SPT SPA LAY SLO AsLO AwLO LOW INs LV
                 HB Hwb Hc ES1 Hws1 Hwn1 Hwh1 LW1 INp APs Hp1 Hp2 x1 t0 t1 t2 x11' x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 F fc m3
                 ART3 MI3 ST3 FR3 GA3 GW3 SRC3 CL CD).
      + apply (tailG_wrap RT AF MALLOC MCPY Σ PMc sp lo L s s1 c src put copy E b p k l1 l2 gp cra c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 j FDO MST LOR0 LOS SPT SPA LAY SLO AsLO AwLO LOW INs LV
                 HB Hwb Hc ES1 Hws1 Hwn1 Hwh1 LW1 INp APs Hp1 Hp2 x1 t0 t1 t2 x11' x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 F fc m3
                 ART3 MI3 ST3 FR3 GA3 GW3 SRC3 CL ltac:(lia)).
    - apply (tailG_full RT AF MALLOC MCPY Σ PMc sp lo L s s1 c src put copy E b p k l1 l2 gp cra c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 j FDO MST LOR0 LOS SPT SPA LAY SLO AsLO AwLO LOW INs LV
               HB Hwb Hc ES1 Hws1 Hwn1 Hwh1 LW1 INp APs Hp1 Hp2 x1 t0 t1 t2 x11' x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 F fc m3
               ART3 MI3 ST3 FR3 GA3 GW3 SRC3 CG). }
  intros cf7 Hc7. apply Hk. unfold tailG_post in Hc7. eapply ASTA_conseq; [exact Hc7|].
  intros ms (m7 & RS7 & (ART7 & MI7 & WM7 & ST7) & PW & GA7 & GW7).
  exists m7. split; [exact RS7|].
  split. { split; [exact ART7| split; [exact MI7| split; [exact (wmono_trans bsegs m m3 m7 WM3 WM7)| exact ST7]]]. }
  split.
  {
    intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (Ho1 & Ho2 & _).
    pose proof (aclient_low RT AF Σ m sp lo (bv_unsigned a) ART0 LOW Ha) as AL.
    rewrite (PW a); [| destruct Ha as [H|H]; [left; lia| right; exact H]| lia| lia| lia].
    apply MU3. cbn [outside]. split; [lia| exact I]. }

  rewrite (updw_core_sA s src put copy Hwb). rewrite <- ES1.
  pose proof (updw_core_shape s1 src put copy) as SHP. cbv zeta in SHP.
  set (sw := updw_core s1 src put copy) in *.
  assert (LWs : arr_len (is_window sw) = 32768) by (subst sw; rewrite updw_core_wlen; exact LW1).
  assert (AG37 : forall lo' hi', il_As L + 88 <= lo' \/ hi' <= il_As L + 72 -> il_Aw L + 32768 <= lo' \/ hi' <= il_Aw L -> 0 <= lo' -> hi' <= 2^64 -> hi' <= lo ->
                 (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x) -> agree_iv lo' hi' m m7).
  { intros lo' hi' D1 D2 H0 H1 HLO HC. apply (agree_iv_trans lo' hi' m m3 m7).
    - apply (agree_iv_munch _ m m3 _ _ MU3); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I].
    - apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -112) x /\ ~ (il_As L + 72 <= x < il_As L + 88) /\ ~ (il_Aw L <= x < il_Aw L + 32768) /\ ~ (sp - 112 <= x < sp + -104)) m3 m7 lo' hi');
        [intros a (Ha & Hb0 & Hc0 & Hd0); exact (PW a Ha Hb0 Hc0 Hd0)| exact H0| exact H1|].
      intros x Hx. split; [apply HC; exact Hx|]. clear - D1 D2 Hx HLO LOR. lia. }
  destruct FRM as (f & kf & INf & Hf1 & Hf2).
  pose proof (af_frames_range RT AF Σ m f kf ART0 INf) as (Ff0 & Ff1 & _). pose proof (fs_size_nonneg kf) as FSZ.
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (SH14 : shad (il_S L) + 14 <= shad (f + fs_size kf)) by (rewrite <- (shad_add8 (il_S L) 14 S8); apply shad_mono; lia).
  pose proof (shad_mono f (il_S L) Hf1) as SHf.
  rewrite SHP. rewrite SHP in GA7, GW7. unfold uw_set in GA7, GW7 |- *. ired_in GA7. rewrite win_set4 in GW7.
  split.
  { split.
    -
      exists p1, p2, dt, p3, resv. apply (rw_cells_agree bsegs m m7 _ _ CELLS0). unfold izs_call_cells, izs_priv_cells. cbn [cells_size csize Nat.add app length].
      apply AG37; [lia| lia| lia| lia| lia|]. intros x Hx. right; right; right; left. exists f, kf. split; [exact INf| lia].
    - constructor.
      + unfold isA. exact GA7.
      + destruct GT0 as (pad & GT). exists pad. unfold isT_cells in *. subst s1. ired. apply (rw_cells_agree bsegs m m7 _ _ GT). cbn [cells_size csize Nat.add].
        apply AG37; [lia| lia| lia| lia| lia|]. intros x Hx. right; right; left. exists (il_As L), 7176. split; [exact INs| lia].
      + unfold ilens in *. subst s1. ired. apply (u16arr_agree bsegs m m7 _ _ Gl0). rewrite av16_length.
        apply AG37; [lia| lia| lia| lia| lia|]. intros x Hx. right; right; left. exists (il_As L), 7176. split; [exact INs| lia].
      + unfold iwork in *. subst s1. ired. apply (u16arr_agree bsegs m m7 _ _ Gw0). rewrite av16_length.
        apply AG37; [lia| lia| lia| lia| lia|]. intros x Hx. right; right; left. exists (il_As L), 7176. split; [exact INs| lia].
      + unfold icodes in *. subst s1. ired. apply (u32arr_agree bsegs m m7 _ _ Gc0). rewrite av32_length.
        apply AG37; [lia| lia| lia| lia| lia|]. intros x Hx. right; right; left. exists (il_As L), 7176. split; [exact INs| lia].
      + unfold iwin. ired. rewrite HB1'. exact GW7.
      + unfold iarrs in *. ired. subst s1. ired. destruct ARR as (R1 & R2 & R3 & _). split; [exact R1|]. split; [exact R2|]. split; [exact R3|].
        intros _. ired_in LWs. exact LWs.
      + apply (ilay_okA_wb haII L s); [subst s1; ired; reflexivity| exact LAY]. }
  apply (zsh_agree bsegs m m7 (il_S L) 14 ZS0). change (Z.of_nat 14) with 14. apply AG37; [lia| lia| lia| lia| lia|].
  intros x Hx. right; right; right; right. exists f, kf. split; [exact INf| lia].
Qed.

Theorem updatewindow_proofG : updatewindow_cpsG RT.
Proof.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L s c src put copy E lo.
  intros FDO MST -> -> -> -> IR EN LOR LVM CRED UW Hwb Hc Hws Hwn Hwh SRC (p & k & INp & NIp & Hp1 & Hp2). intros T cf Hcf Hk.
  pose proof IR as ((p1 & p2 & dt & p3 & resv & CELLS0) & ISTm). pose proof ISTm as [GA0 GT0 Gl0 Gw0 Gc0 GW0 ARR LAY].
  destruct EN as [ART0 MI0 ST0 LOW SPT SPA SP0 LVI FRM ZS0 FRS].
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP in Hcf.
  assert (SPR : 0 <= sp_ < 2^64) by (subst sp_; apply bv_unsigned_in_range).
  unfold ZA_UPDW_STACK in LOR.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct FRM as (f & kf & INf & Hf1 & Hf2).
  pose proof (af_frames_range RT AF Σ m f kf ART0 INf) as (Ff0 & Ff1 & _ & FRL). pose proof (fs_size_nonneg kf) as FSZ.
  assert (INs : In (il_As L, 7176) (rt_live RT Σ)) by (apply LVI; apply ichunks_state).
  pose proof (af_live_range RT AF Σ m (il_As L) 7176 ART0 INs) as (_ & AsR & _).
  pose proof (af_live_range RT AF Σ m p k ART0 INp) as (P0 & PR & _).
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & _) & RW).
  assert (LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in *; lia).
  assert (SPH : sp_ + 16 <= 2^47) by (unfold USTACK_TOP in SPT; lia).
  assert (SLO : il_S L + 112 <= lo) by (unfold STACK_WIN in *; lia).
  assert (AsLO : il_As L + 7176 <= lo) by (unfold STACK_WIN in *; lia).
  assert (PLO : p + k <= lo) by (unfold STACK_WIN in *; lia).
  assert (EU112 : bv_unsigned (wz (sp_ + -112)) = sp_ + -112) by (apply unsigned_lit; lia).
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.

  destruct (in_split _ _ INs) as (k1 & k2 & LVs).
  assert (NEs : (p, k) <> (il_As L, 7176)) by (intros E0; apply NIp; rewrite E0; apply ichunks_state).
  pose proof (af_live_disj RT AF Σ m (il_As L) 7176 p k k1 k2 ART0 LVs (in_split_other _ _ _ _ _ LVs INp NEs)) as APs.
  destruct (is_window_blk s) as [b|] eqn:HB.
  -
    specialize (RW ltac:(discriminate)). destruct RW as (Aw0 & Aw16 & AwH).
    assert (INw : In (il_Aw L, 32768) (rt_live RT Σ)) by (apply LVI; apply ichunks_window; rewrite HB; discriminate).
    pose proof (af_live_range RT AF Σ m (il_Aw L) 32768 ART0 INw) as (_ & AwR & _).
    assert (AwLO : il_Aw L + 32768 <= lo) by (unfold STACK_WIN in *; lia).
    destruct (in_split _ _ INw) as (l1 & l2 & LVw).
    assert (NEw : (p, k) <> (il_Aw L, 32768)) by (intros E0; apply NIp; rewrite E0; apply ichunks_window; rewrite HB; discriminate).
    pose proof (in_split_other _ _ _ _ _ LVw INp NEw) as INp'.

    pose proof (updw_wa RT AF sp_ lo (il_S L) L s c gp (wz TP_A) p1 p2 p3 dt resv eq_refl LOR LOS SPH LAY SLO AsLO Hwb
                  ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 E copy b Σ F fc m
                  ST0 (af_client_consts RT AF Σ m ART0) MI0 ART0 LOW INs CELLS0 ZS0 GA0 HB) as W.
    unfold ZA_UPDATEWINDOW in Hcf. change 673724 with Z_updwA.ZA_UPDATEWINDOW in Hcf.
    walk_cps W cf Hcf Σ MST. intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & x12 & j & -> & MU1 & WM1 & MI1 & ST1 & FR1 & CELLS1 & ZS1 & GA1) & Hc1'). clear Hc1.
    assert (IR1 : IREP haII bsegs m1 L s c).
    { split; [exists p1, p2, dt, p3, resv; exact CELLS1|]. apply (IST_agree haII bsegs m m1 L s ISTm).
      intros a Ha. apply MU1. unfold wa. destruct (in_ichunks L s a Ha) as (q & n & Hq & Hqa).
      destruct (ichunks_in L s q n Hq) as [E0|(_ & E0)]; injection E0 as -> ->; rewrite unsigned_lit by lia; cbn [outside]; (split; [lia| exact I]). }
    eapply (cps_realizes bsegs _ _ T cf1); [| exact Hc1'|].
    { apply (updw_tailG Σ PMc ra t0 t1 t2 s0 (wz (il_S L)) (wz (il_Aw L)) x12 a3 a4 a5 a6 a7 s4 s8 s9 s10 s11 t3 t4 t5 t6 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra j gp F fc m1
               sp_ lo L s c src put copy E b p k l1 l2 FDO MST ltac:(unfold ZA_UPDW_STACK; lia) LOS SPH SPA LAY SLO AsLO AwLO);
        [| exact MI1| exact LOW| exact ST1| exact INs| exact LVw| exists f, kf; split; [exact INf| split; [exact Hf1| exact Hf2]]
         | exact FR1| exact IR1| exact ZS1| exact HB| exact Hwb| exact Hc| exact Hws| exact Hwn| exact Hwh| | exact INp'| exact APs| exact Hp1| exact Hp2].
      - apply (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia.
      - apply (bytes_at_agree bsegs m m1 _ _ SRC). rewrite length_map. unfold arr_slice. rewrite arr_slice_nat_length.
        apply (agree_iv_munch _ m m1 _ _ MU1); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I]. }
    intros cf7 Hc7. apply Hk. exists Σ, (il_Aw L), s. rewrite ?HB.
    split; [| split; [split; [reflexivity| split; reflexivity]| split; [reflexivity| split; [reflexivity| unfold mcost; destruct (32768 <=? 64512); lia]]]].
    eapply ASTA_conseq; [exact Hc7|]. intros ms (m7 & RS7 & (ART7 & MI7 & WM7 & ST7) & PRES7 & IR7 & ZS7).
    exists m7. split; [rewrite ESP; exact RS7|].
    split. { split; [exact ART7| split; [exact MI7| split; [exact (wmono_trans bsegs m m1 m7 WM1 WM7)| exact ST7]]]. }
    split. { intros a Ha Ho. pose proof (aclient_low RT AF Σ m sp_ lo (bv_unsigned a) ART0 LOW Ha) as AL.
             rewrite (PRES7 a Ha Ho). apply MU1. cbn [outside]. split; [lia| exact I]. }
    replace (il_setw L (il_Aw L)) with L by (destruct L; reflexivity). exact IR7.
  -

    pose proof (updw_wm RT AF sp_ lo (il_S L) L s c gp (wz TP_A) p1 p2 p3 dt resv eq_refl LOR LOS SPH LAY SLO AsLO Hwb
                  ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 E copy Σ F fc m
                  ST0 (af_client_consts RT AF Σ m ART0) MI0 ART0 LOW INs CELLS0 ZS0 GA0 HB) as W.
    unfold ZA_UPDATEWINDOW in Hcf. change 673724 with Z_updwA.ZA_UPDATEWINDOW in Hcf.
    walk_cps W cf Hcf Σ MST. intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & j & -> & MU1 & WM1 & MI1 & ST1 & FR1 & CELLS1 & ZS1 & GA1) & Hc1'). clear Hc1.
    assert (ART1 : ART RT Σ m1).
    { apply (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros y Hy. left. unfold USTACK_TOP. lia. }

    eapply (cps_realizes bsegs _ _ T cf1).
    { apply (MALLOC Σ PMc (wz ZA_UPDW_RA) (wz (sp_ + -112)) gp (wz TP_A) t0 t1 t2 (wz 1) (wz E) (wz 32768) (wz 32768) (wz 1) (wz ZA_ZCALLOC) a4 a5 a6 a7
               (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 32768 lo FDO MST).
      - lia.
      - reflexivity.
      - reflexivity.
      - lia.
      - exact CRED.
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EU112. split; [exact ST1|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
        clear - SPA LOR. Z.div_mod_to_equations. lia.
      -
        apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU112, unsigned_lit by lia; lia].
        rewrite unsigned_lit by (unfold ZA_UPDW_RA; lia). unfold ZA_UPDW_RA, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]).     }
    { exact Hc1'. }
    clear Hc1'. intros cf2 (Σ1 & Aw & Hc2 & LV1 & FRS1 & SP1 & CR1 & Aw0 & Aw16 & AwTOP).
    destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & WA2 & ACC2) & Hc2'). clear Hc2.
    destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & ->).
    rewrite EU112 in ST2, PRES2.

    assert (INw : In (Aw, 32768) (rt_live RT Σ1)) by (rewrite LV1; left; reflexivity).
    assert (INs1 : In (il_As L, 7176) (rt_live RT Σ1)) by (rewrite LV1; right; exact INs).
    assert (INf1 : In (f, kf) (rt_frames RT Σ1)) by (rewrite FRS1; exact INf).
    assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
    pose proof (af_live_range RT AF Σ1 m2 Aw 32768 ART2 INw) as (_ & AwR & AwSEG). rewrite SP1 in AwR.
    assert (AwLO : Aw + 32768 <= lo) by lia.
    pose proof (af_live_disj RT AF Σ1 m2 Aw 32768 (il_As L) 7176 [] (rt_live RT Σ) ART2 LV1 INs) as APw.
    pose proof (af_live_disj RT AF Σ1 m2 Aw 32768 p k [] (rt_live RT Σ) ART2 LV1 INp) as APp.
    pose proof (af_frames_range RT AF Σ1 m2 f kf ART2 INf1) as (_ & _ & _ & FRL1). pose proof (FRL1 Aw 32768 INw) as APSw.
    pose proof (proj1 (af_fshadow_apart RT AF Σ1 m2 f kf ART2 INf1) Aw 32768 INw) as SHw0.
    assert (SH14 : shad (il_S L) + 14 <= shad (f + fs_size kf)) by (rewrite <- (shad_add8 (il_S L) 14 S8); apply shad_mono; lia).
    pose proof (shad_mono f (il_S L) Hf1) as SHf.
    destruct (wr_at_rw_CB m2 Aw 32768 WA2 ltac:(lia)) as (junk & WJ).
    assert (LJ : Z.of_nat (length junk) = 32768) by (destruct WJ as [[[LL _] _] _]; cbn [cells_wf cell_wf] in LL; lia).
    apply (u8arr_of_rw_cells bsegs m2 Aw (Z.to_nat 32768)) in WJ. rewrite <- (av8_junk junk 32768 LJ) in WJ.
    clear WA2 ACC2.

    assert (KEEP2 : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -112) x) -> 0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m1 m2).
    { intros lo' hi' HP H0 H1. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -112) x) m1 m2 lo' hi'); [exact PRES2| exact H0| exact H1| exact HP]. }
    assert (FR2 : rw_cells bsegs m2 (sp_ + -112) (CB 8 j :: updw_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
    { apply (rw_cells_agree bsegs m1 m2 _ _ FR1). apply KEEP2; [| lia| unfold updw_saved; cbn [cells_size csize Nat.add]; lia]. intros y Hy. unfold updw_saved in Hy. cbn [cells_size csize Nat.add] in Hy.
      left. unfold USTACK_TOP. lia. }
    assert (CELLS2 : rw_cells bsegs m2 (il_S L) (izs_call_cells haII L c p1 p2 dt p3 resv)).
    { unfold strm in CELLS1. apply (rw_cells_agree bsegs m1 m2 _ _ CELLS1). apply KEEP2; [| lia| unfold izs_call_cells, izs_priv_cells; cbn [cells_size csize Nat.add app length]; lia].
      intros y Hy. unfold izs_call_cells, izs_priv_cells in Hy. cbn [cells_size csize Nat.add app length] in Hy. right; right; right; left. exists f, kf. split; [exact INf| lia]. }
    assert (ZS2 : zsh bsegs m2 (il_S L) 14).
    { apply (zsh_agree bsegs m1 m2 (il_S L) 14 ZS1). change (Z.of_nat 14) with 14. apply KEEP2; [| lia| lia]. intros y Hy.
      right; right; right; right. exists f, kf. split; [exact INf| lia]. }
    assert (AGs : agree_iv (il_As L) (il_As L + 7176) m m2).
    { apply (agree_iv_trans _ _ m m1 m2).
      - apply (agree_iv_munch _ m m1 _ _ MU1); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I].
      - apply KEEP2; [| lia| lia]. intros y Hy. right; right; left. exists (il_As L), 7176. split; [exact INs| lia]. }
    assert (GA2 : rw_cells bsegs m2 (il_As L) (isA_cells haII L s)).
    { apply (rw_cells_agree bsegs m m2 _ _ GA0). unfold isA_cells. cbn [cells_size csize Nat.add]. eapply agree_iv_sub; [exact AGs| lia| lia]. }

    pose proof (updw_wr RT AF sp_ lo (il_S L) L s gp (wz TP_A) eq_refl LOR LOS SPH LAY SLO AsLO Hwb
                  u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 s4 s8 s9 s10 s11 u3 u4 u5 u6 E copy Aw Σ1 F2 fc2 m2 MI2 ART2 LOW1 INs1 GA2 HB ltac:(unfold USTACK_TOP in AwTOP; lia)) as W.
    walk_cps W cf2 Hc2' Σ1 MST. intros cf3 Hc3. clear Hc2'.
    destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (m3 & x11 & -> & MU3 & WM3 & MI3 & GA3) & Hc3'). clear Hc3.
    assert (ART3 : ART RT Σ1 m3).
    { apply (ART_of_munch RT AF Σ1 m2 m3 _ lo ART2 LOW1 MU3 WM3). apply wclient_cons; [| apply wclient_nil]. intros y Hy.
      right; right; left. exists (il_As L), 7176. split; [exact INs1| lia]. }
    pose proof (stk_wmono' m2 m3 _ _ ST2 WM3) as ST3.
    assert (AG23 : forall lo' hi', il_As L + 96 <= lo' \/ hi' <= il_As L + 88 -> 0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m2 m3).
    { intros lo' hi' D H0 H1. apply (agree_iv_munch _ m2 m3 _ _ MU3); [lia| lia|]. cbn [disjoint_from]. split; [lia| exact I]. }
    set (L' := Z_irep.mkIL (il_S L) (il_As L) Aw (il_NI L) (il_NO L)) in GA3.
    set (sw := s_fresh s 6%N junk).

    assert (LAY' : ilay_okA haII L' sw).
    { subst L' sw. unfold ilay_okA. cbn [Z_irep.il_S Z_irep.il_As Z_irep.il_Aw]. pose proof LAY as (C1 & C2 & C3 & C4 & C5 & _).
      split; [exact C1|]. split; [exact C2|]. split; [exact C3|]. split; [exact C4|]. split; [exact C5|]. intros _.
      unfold ichunk_ok, apart, sh_apart. cbn [ii_top haII]. unfold ZA_SEGTOP. unfold USTACK_TOP, SEGTOP_A in *.
      split; [repeat split; lia|]. split; [lia|]. split; [lia| lia]. }
    assert (IR3 : IREP haII bsegs m3 L' sw c).
    { subst L' sw. split.
      - exists p1, p2, dt, p3, resv. unfold izs_call_cells, izs_priv_cells in *. cbn [Z_irep.il_S Z_irep.il_As Z_irep.il_NI Z_irep.il_NO app] in *.
        apply (rw_cells_agree bsegs m2 m3 _ _ CELLS2). cbn [cells_size csize Nat.add app length]. pose proof LAY as (_ & _ & AP & _). unfold apart in AP. apply AG23; lia.
      - constructor.
        + unfold isA. unfold Z_updwin.s_fresh. unfold isA_cells in *. ired. ired_in GA3. exact GA3.
        + destruct GT0 as (pad & GT). exists pad. unfold isT_cells, Z_updwin.s_fresh in *. ired. cbn [Z_irep.il_As].
          apply (rw_cells_agree bsegs m m3 _ _ GT). cbn [cells_size csize Nat.add]. apply (agree_iv_trans _ _ m m2 m3); [eapply agree_iv_sub; [exact AGs| lia| lia]| apply AG23; lia].
        + unfold ilens, Z_updwin.s_fresh in *. ired. cbn [Z_irep.il_As]. apply (u16arr_agree bsegs m m3 _ _ Gl0). rewrite av16_length.
          apply (agree_iv_trans _ _ m m2 m3); [eapply agree_iv_sub; [exact AGs| lia| lia]| apply AG23; lia].
        + unfold iwork, Z_updwin.s_fresh in *. ired. cbn [Z_irep.il_As]. apply (u16arr_agree bsegs m m3 _ _ Gw0). rewrite av16_length.
          apply (agree_iv_trans _ _ m m2 m3); [eapply agree_iv_sub; [exact AGs| lia| lia]| apply AG23; lia].
        + unfold icodes, Z_updwin.s_fresh in *. ired. cbn [Z_irep.il_As]. apply (u32arr_agree bsegs m m3 _ _ Gc0). rewrite av32_length.
          apply (agree_iv_trans _ _ m m2 m3); [eapply agree_iv_sub; [exact AGs| lia| lia]| apply AG23; lia].
        + unfold iwin, Z_updwin.s_fresh. ired. cbn [Z_irep.il_Aw]. apply (u8arr_agree bsegs m2 m3 _ _ WJ). rewrite av8_length. apply AG23; lia.
        + unfold iarrs, Z_updwin.s_fresh in *. ired. destruct ARR as (R1 & R2 & R3 & _). split; [exact R1|]. split; [exact R2|]. split; [exact R3|].
          intros _. unfold iarr_u8_of. apply arr_len_init.
        + exact LAY'. }
    assert (FR3 : rw_cells bsegs m3 (sp_ + -112) (CB 8 j :: updw_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
    { apply (rw_cells_transport bsegs _ m2 m3 _ _ FR2 MU3 WM3). unfold updw_saved. cbn [cells_size csize Nat.add disjoint_from]. split; [lia| exact I]. }
    assert (ZS3 : zsh bsegs m3 (il_S L) 14).
    { pose proof LAY as (_ & _ & _ & SHA & _). unfold sh_apart in SHA. apply (zsh_munch bsegs _ m2 m3 (il_S L) 14 ZS2 MU3). cbn [disjoint_from]. change (Z.of_nat 14) with 14. split; [lia| exact I]. }
    assert (SRC3 : bytes_at bsegs m3 (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy))).
    { apply (bytes_at_agree bsegs m m3 _ _ SRC). rewrite length_map. unfold arr_slice. rewrite arr_slice_nat_length.
      apply (agree_iv_trans _ _ m m1 m3); [apply (agree_iv_munch _ m m1 _ _ MU1); [lia| lia| cbn [disjoint_from]; split; [lia| exact I]]|].
      apply (agree_iv_trans _ _ m1 m2 m3); [apply KEEP2; [| lia| lia]; intros y Hy; right; right; left; exists p, k; split; [exact INp| lia]|].
      apply AG23; lia. }
    eapply (cps_realizes bsegs _ _ T cf3); [| exact Hc3'|].
    { apply (updw_tailG Σ1 PMc (wz ZA_UPDW_RA) u0 u1 u2 (wz 1) (wz Aw) x11 b2 b3 b4 b5 b6 b7 s4 s8 s9 s10 s11 u3 u4 u5 u6 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra j gp F2 fc2 m3
               sp_ lo L' sw c src put copy E 6%N p k [] (rt_live RT Σ) FDO MST ltac:(unfold ZA_UPDW_STACK; lia) LOS SPH SPA LAY');
        [subst L'; cbn [Z_irep.il_S]; exact SLO| subst L'; cbn [Z_irep.il_As]; exact AsLO| subst L'; cbn [Z_irep.il_Aw]; exact AwLO
        | exact ART3| exact MI3| exact LOW1| exact ST3| subst L'; cbn [Z_irep.il_As]; exact INs1| subst L'; cbn [Z_irep.il_Aw app]; exact LV1
        | rewrite FRS1; subst L'; cbn [Z_irep.il_S]; exists f, kf; split; [exact INf| split; [exact Hf1| exact Hf2]]
        | exact FR3| exact IR3| subst L'; cbn [Z_irep.il_S]; exact ZS3
        | subst sw; unfold Z_updwin.s_fresh; ired; reflexivity
        | subst sw; unfold Z_updwin.s_fresh; ired; exact Hwb| exact Hc
        | subst sw; unfold Z_updwin.s_fresh; ired; exact Hws
        | subst sw; unfold uw_wnext0 in *; unfold Z_updwin.s_fresh; ired; exact Hwn
        | subst sw; unfold uw_whave0 in *; unfold Z_updwin.s_fresh; ired; exact Hwh
        | exact SRC3| exact INp| subst L'; cbn [Z_irep.il_As]; exact APs| exact Hp1| exact Hp2]. }
    intros cf7 Hc7. apply Hk. exists Σ1, Aw, sw. rewrite ?HB.
    split; [| split; [split; [exists junk; split; [exact LJ| reflexivity]| exact LV1]| split; [exact FRS1| split; [exact SP1| rewrite CR1; lia]]]].
    eapply ASTA_conseq; [exact Hc7|]. intros ms (m7 & RS7 & (ART7 & MI7 & WM7 & ST7) & PRES7 & IR7 & ZS7).
    exists m7. split; [rewrite ESP; exact RS7|].
    split. { split; [exact ART7| split; [exact MI7| split; [| exact ST7]]].
             apply (wmono_trans bsegs m m2 m7); [apply (wmono_trans bsegs m m1 m2); [exact WM1| exact WM2]| exact (wmono_trans bsegs m2 m3 m7 WM3 WM7)]. }
    split. { intros a Ha Ho. unfold updw_W in Ho, PRES7. subst L'. cbn [Z_irep.il_As Z_irep.il_Aw] in PRES7. cbn [outside] in Ho. destruct Ho as (Ho1 & Ho2 & _).
             pose proof (aclient_low RT AF Σ m sp_ lo (bv_unsigned a) ART0 LOW Ha) as AL.
             assert (Ha1 : aclient (rt_live RT Σ1) (rt_frames RT Σ1) sp_ (bv_unsigned a)).
             { rewrite LV1, FRS1. destruct Ha as [H|[H|[H|H]]]; [left; exact H| right; left; exact H| | right; right; right; exact H].
               right; right; left. destruct H as (q & n & Hin & Hq). exists q, n. split; [right; exact Hin| exact Hq]. }
             rewrite (PRES7 a Ha1) by (cbn [outside]; split; [exact Ho1| split; [exact Ho2| exact I]]).
             rewrite (MU3 a) by (cbn [outside]; split; [lia| exact I]).
             rewrite (PRES2 a) by (destruct Ha as [H|H]; [left; lia| right; exact H]).
             apply MU1. cbn [outside]. split; [lia| exact I]. }
    exact IR7.
Qed.
End UPDWG3.

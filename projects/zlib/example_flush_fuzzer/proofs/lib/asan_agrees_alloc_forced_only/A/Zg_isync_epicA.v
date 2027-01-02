(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit Z_dimgA Z_iimgA Z_infl_defsA Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zg_isync_defsA Zg_isync_epiA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section ISYEC.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable PMc : Model -> Prop.
Hypothesis MST : mat_stable PMc.

Lemma isy_epi_cps : forall (Σ : rts RT) (usp lo Fr : Z) (fr : list (Z * nat)) (h0 h22 h2 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (x1 x2 gp tp x5 x6 x7 x9 rcw x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x26 x27 x28 x29 x30 x31 : word) F fc (m : mem),
  rt_frames RT Σ = (Fr, 0%nat) :: fr ->
  ART RT Σ m -> mem_inv asegs m -> rt_sp0 RT Σ - STACK_WIN <= lo -> 0x7fff7f800000 <= lo -> lo + 240 <= usp -> usp < 2^63 ->
  0x61a000 <= Fr -> Fr mod 64 = 0 -> (Fr + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr) -> Fr + 64 < 2^47 -> Fr + 64 <= lo ->
  rw_cells asegs m (shad Fr) ifake_sh -> rw_cells asegs m Fr [C8 h0; C8 h22; C8 h2] ->
  rw_cells asegs m (usp - 104) (isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  cps asegs
    (ASTA RT Σ PMc (eq (MS (mkR x1 x2 gp tp x5 x6 x7 (wz usp) x9 (wz Fr) rcw x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                                (wz Fr) (wz (shad Fr)) x26 x27 x28 x29 x30 x31)
                           F (wz ISY_X) fc None m (seg_rom asegs))))
    (fun cf => exists Σ2 : rts RT,
       ASTA RT Σ2 PMc (fun ms => exists (m3 : mem) (fl : Z),
           (exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word,
              ms = MS (mkR ra (wz usp) gp tp t0 t1 t2 s0 s1 rcw a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (ret_pc ra) fc None m3 (seg_rom asegs))
           /\ ART RT Σ2 m3 /\ mem_inv asegs m3 /\ wmono asegs m m3
           /\ ~ aclient (rt_live RT Σ) (rt_frames RT Σ) USTACK_TOP fl /\ fl + 1 <= rt_sp0 RT Σ - STACK_WIN
           /\ munch [(shad Fr, shad Fr + 8); (Fr, Fr + 8); (fl, fl + 1)] m m3) cf
       /\ rt_frames RT Σ2 = fr /\ rt_live RT Σ2 = rt_live RT Σ /\ rt_sp0 RT Σ2 = rt_sp0 RT Σ /\ rt_credit RT Σ2 = rt_credit RT Σ).
Proof using AF MST.
  intros until m. intros FRS HA MI LOW LOS LOU USPH F0 F64 FHI FH FLO SHF HDR SAV.
  intros T cf Hcf Hk.
  assert (INF : In (Fr, 0%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  pose proof (shad_range Fr ltac:(lia)) as SRF. unfold SHB, K_HIGH_SHADOW_hi in SRF.
  (* leg 1a *)
  pose proof (isy_epi1a Fr h0 h22 h2 x1 x2 gp tp x5 x6 x7 (wz usp) x9 rcw x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x26 x27 x28 x29 x30 x31
                F fc m F0 F64 FHI FH SHF HDR MI) as W.
  eapply (cps_realizes asegs _ _ T cf (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : _ = ms0) => eq_ind _ (evt asegs _) W ms0 E)) Hcf).
  intros cf2 Hc2.
  destruct (ASTA_unpack RT Σ _ _ cf2 Hc2) as (ms2 & (m2 & y12 & -> & MU2 & WM2 & MI2 & SHF2 & HDR2) & Hc2'). clear Hc2 W.
  assert (ART2 : ART RT Σ m2).
  { apply (ART_of_munch RT AF Σ m m2 _ lo HA LOW MU2 WM2).
    apply wclient_cons; [intros x Hx; right; right; right; right; exists Fr, 0%nat; split; [exact INF|];
                         change (fs_size 0) with 64; rewrite (shad_add Fr 64) by (first [lia | (clear - F64; Z.div_mod_to_equations; lia)]);
                         change (64 / 8) with 8; lia|].
    apply wclient_cons; [intros x Hx; right; right; right; left; exists Fr, 0%nat; split; [exact INF| change (fs_size 0) with 64; lia]| apply wclient_nil]. }
  (* the runtime's frame release *)
  destruct (af_frame_release RT AF Σ m2 Fr 0%nat fr ART2 FRS) as (Σ2 & fl & FLC & FLN & FL0 & FLB & FLP & REL).
  change (fs_size 0) with 64 in FLP. replace (Fr + 64 - 8) with (Fr + 56) in FLP by lia.
  pose proof (af_sp0_range RT AF Σ m2 ART2) as SP0R. unfold SEGTOP_A, STACK_WIN, USTACK_TOP in SP0R.
  assert (FLR : 0 < fl < 2^47) by (unfold STACK_WIN in FLB; lia).
  (* leg 1b *)
  pose proof (isy_epi1b Fr fl (Z_to_bv 8 1) x1 x2 gp tp x5 x6 x7 (wz usp) x9 rcw y12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                (wz Fr) (wz (shad Fr)) x26 x27 x28 x29 x30 x31 F fc m2 ltac:(lia) FH FLR FLP FLC MI2) as W2.
  eapply (cps_realizes asegs _ _ T cf2 (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : _ = ms0) => eq_ind _ (evt asegs _) W2 ms0 E)) Hc2').
  intros cf3 Hc3.
  destruct (ASTA_unpack RT Σ _ _ cf3 Hc3) as (ms3 & (m3 & -> & MU3 & WM3 & MI3 & FLC3) & Hc3'). clear Hc3 W2.
  destruct (REL m3 MU3 WM3 FLC3) as (ART4 & FRS4 & LV4 & SP4 & CR4 & AL4 & ARTM4).
  (* the saved registers survive the epilogue's writes *)
  assert (SAV2 : rw_cells asegs m2 (usp - 104) (isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { eapply (rw_cells_transport asegs _ m m2); [exact SAV| exact MU2| exact WM2|]. unfold isaved_regs. cbn [cells_size csize Nat.add disjoint_from]. lia. }
  assert (SAV3 : rw_cells asegs m3 (usp - 104) (isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { eapply (rw_cells_transport asegs _ m2 m3); [exact SAV2| exact MU3| exact WM3|]. unfold isaved_regs. cbn [cells_size csize Nat.add disjoint_from].
    unfold STACK_WIN in FLB, LOW. lia. }
  (* leg 2 *)
  pose proof (isy_epi2 usp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x1 x2 gp tp x5 x6 x7 x9 (wz fl) rcw y12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                (wz Fr) (wz (shad Fr)) x26 x27 x28 x29 x30 x31 F fc m3 ltac:(lia) SAV3 MI3) as W3.
  eapply (cps_realizes asegs _ _ T cf3 (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : _ = ms0) => eq_ind _ (evt asegs _) W3 ms0 E)) Hc3').
  intros cf4 Hc4. apply Hk.
  exists Σ2. split; [| split; [exact FRS4| split; [exact LV4| split; [exact SP4| exact CR4]]]].
  eapply ASTA_conseq; [exact (ASTA_switch RT Σ Σ2 _ _ cf4 Hc4 AL4 ARTM4)|].
  intros ms (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->).
  exists m3, fl. split; [do 14 eexists; reflexivity|].
  split; [exact ART4|]. split; [exact MI3|]. split; [exact (wmono_trans asegs m m2 m3 WM2 WM3)|].
  split; [exact FLN|]. split; [exact FLB|].
  intros a Ha. cbn [outside] in Ha. destruct Ha as (O1 & O2 & O3 & _).
  rewrite (MU3 a), (MU2 a); [reflexivity| cbn [outside]; repeat split; assumption..].
Qed.

End ISYEC.

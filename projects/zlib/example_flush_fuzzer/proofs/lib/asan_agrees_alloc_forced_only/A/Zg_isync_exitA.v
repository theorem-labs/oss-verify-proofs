(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit Z_dimgA Z_iimgA Z_infl_defsA Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zg_isync_defsA Zg_isync_epiA Zg_isync_epicA Zg_isync_headA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section ISYX.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable PMc : Model -> Prop.
Hypothesis MST : mat_stable PMc.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Lemma isy_exit_cps : forall (Σ Σ1 : rts RT) (usp lo Fr : Z) (h0 h22 h2 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (x1 x2 gp tp x5 x6 x7 x9 rcw x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x26 x27 x28 x29 x30 x31 : word) F fc (m mX : mem),
  rt_frames RT Σ1 = (Fr, 0%nat) :: rt_frames RT Σ -> rt_live RT Σ1 = rt_live RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  ART RT Σ1 mX -> mem_inv asegs mX -> wmono asegs m mX -> stk asegs m lo usp ->
  rt_sp0 RT Σ - STACK_WIN <= lo -> 0x7fff7f800000 <= lo -> lo + 240 <= usp -> usp + 16 <= 2^47 ->
  rw_cells asegs mX (shad Fr) ifake_sh -> rw_cells asegs mX Fr [C8 h0; C8 h22; C8 h2] ->
  rw_cells asegs mX (usp + -104) (isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  cps asegs
    (ASTA RT Σ1 PMc (eq (MS (mkR x1 x2 gp tp x5 x6 x7 (wz usp) x9 (wz Fr) rcw x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                                 (wz Fr) (wz (shad Fr)) x26 x27 x28 x29 x30 x31)
                            F (wz ISY_X) fc None mX (seg_rom asegs))))
    (fun cf => exists Σ2 : rts RT,
       ASTA RT Σ2 PMc (fun ms => exists m3 : mem,
           ret_st ra (wz usp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rcw m3 ms
           /\ rt_after RT Σ2 usp lo m m3
           /\ agree_on (aclient (rt_live RT Σ) (rt_frames RT Σ) usp) mX m3) cf
       /\ rt_frames RT Σ2 = rt_frames RT Σ /\ rt_live RT Σ2 = rt_live RT Σ /\ rt_sp0 RT Σ2 = rt_sp0 RT Σ
       /\ rt_credit RT Σ2 = rt_credit RT Σ1).
Proof using AF MST.
  intros until mX. intros FRS1 LV1 SP1 HAX MIX WMX STK0 LOW LOS LOU USPH SHF HDR SAV.
  intros T cf Hcf Hk.
  assert (INF : In (Fr, 0%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
  pose proof (af_frames_range RT AF Σ1 mX Fr 0 HAX INF) as (_ & FR1' & _ & _). change (fs_size 0) with 64 in FR1'. rewrite SP1 in FR1'.
  pose proof (af_frames_align RT AF Σ1 mX Fr 0 HAX INF) as (F64 & FSEG).
  pose proof (af_frames_hi RT AF Σ1 mX Fr 0 HAX INF) as FPL. change (fs_size 0) with 64 in FPL.
  replace (usp + -104) with (usp - 104) in SAV by lia.
  eapply (cps_realizes asegs _ _ T cf).
  { exact (isy_epi_cps RT AF PMc MST Σ1 usp lo Fr (rt_frames RT Σ) h0 h22 h2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             x1 x2 gp tp x5 x6 x7 x9 rcw x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x26 x27 x28 x29 x30 x31 F fc mX
             FRS1 HAX MIX ltac:(rewrite SP1; exact LOW) LOS LOU ltac:(lia) ltac:(ul) F64 FPL ltac:(ul) ltac:(ul) SHF HDR SAV). }
  { exact Hcf. }
  intros cf2 (Σ2 & Hc2 & FRS2 & LV2 & SP2 & CR2).
  apply Hk. exists Σ2.
  split; [| split; [exact FRS2| split; [rewrite LV2; exact LV1| split; [rewrite SP2; exact SP1| exact CR2]]]].
  apply (ASTA_conseq RT Σ2 _ _ _ cf2 Hc2).
  intros ms (m3 & fl & (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->) & ART3 & MI3 & WM3 & FLN & FLB & MU3).
  exists m3.
  split; [unfold ret_st; do 16 eexists; reflexivity|].
  split.
  { unfold rt_after. split; [exact ART3|]. split; [exact MI3|].
    split; [exact (wmono_trans asegs m mX m3 WMX WM3)|].
    exact (stk_wmono' m m3 lo usp STK0 (wmono_trans asegs m mX m3 WMX WM3)). }
  (* every client address of the entry state is outside the epilogue's write set *)
  apply (agree_of_munch _ _ _ _ MU3). intros x Hx. cbn [outside].
  destruct (isy_fresh_frame_apart RT AF Σ Σ1 mX usp Fr x HAX FRS1 LV1 SP1 USPH ltac:(ul) Hx) as [N1 N2].
  split; [exact N2|]. split; [lia|]. split; [| exact I].
  intros Hfl. assert (E : x = fl) by lia. subst x. apply FLN.
  rewrite SP1 in FLB.
  destruct Hx as [H|[H|[(p & k & Hin & H)|[(f & k & Hin & H)|(f & k & Hin & H)]]]].
  - exfalso. ul.
  - right; left. exact H.
  - right; right; left. exists p, k. split; [rewrite LV1; exact Hin| exact H].
  - right; right; right; left. exists f, k. split; [rewrite FRS1; right; exact Hin| exact H].
  - right; right; right; right. exists f, k. split; [rewrite FRS1; right; exact Hin| exact H].
Qed.

End ISYX.

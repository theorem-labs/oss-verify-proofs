(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_both.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Frame ITree Nodes RzCPS ImageA Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBW Require Import GzWriteCallsB GzStrlenAF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBInst Require Import GzEnvB GzZrdB GzCalleesB GzCCalleesB.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section CCalleesAF.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis SLC : strlen_icontract RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variables (cpc_of cstack_of : gz_callee -> Z).
Hypothesis Hcpcl : cpc_of CStrlen = e_strlen.

Lemma gA_strlen_cspecAF :
  strlen_cspecAF gaddr genvA gframeA clA_live clA_frames RT nstep cpc_of cstack_of.
Proof.
  unfold strlen_cspecAF.
  intros O P fP kP bs HL ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m cl s lo Σ PMc cf HE HP HBS Hlo Hsp FRM FDO MST ART0 CALL HCEIL FRB CRB LVB HA.
  rewrite Hcpcl in HA.
  destruct HP as ((CB & CN) & IF & FP1 & FP2 & (slack0 & SB & SL) & E0).
  pose proof HE as (Henv & HTP & HLV & HCL & HCF & HBD).
  pose proof (gA_mem_inv _ _ _ _ _ _ _ Henv) as MI.
  pose proof CALL as (_ & CW & _).
  set (L := zlen bs) in *.
  set (k := (- (P + L + 1)) mod 8).
  assert (Hk : 0 <= k < 8) by (unfold k; apply Z.mod_pos_bound; lia).
  assert (Elen : Z.of_nat (length (gz_bytes bs)) = L) by (unfold gz_bytes, L, zlen; rewrite length_map; reflexivity).
  assert (Egz : gz_bytes (bs ++ [0]) = gz_bytes bs ++ [Z_to_bv 8 0]) by (unfold gz_bytes; rewrite map_app; reflexivity).
  rewrite Egz in CB.
  assert (Hlen : Z.of_nat (length (gz_bytes bs ++ [Z_to_bv 8 0])) = L + 1)
    by (rewrite length_app, Nat2Z.inj_add, Elen; reflexivity).
  pose proof (bytes_at_below bsegs m P _ MI CB ltac:(destruct (gz_bytes bs); discriminate)) as UB.
  rewrite Hlen in UB. unfold UTOP in UB.
  pose proof (bytes_at_bound bsegs m P _ CB) as (P0 & _).
  (* the slack: the readable tail of the NUL's aligned word *)
  set (slack := firstn (Z.to_nat k) slack0).
  assert (Hsl : Z.of_nat (length slack) = k) by (unfold slack; rewrite length_firstn; lia).
  assert (SB' : bytes_at bsegs m (P + L + 1) slack) by exact (bytes_at_firstn m _ _ _ SB).
  assert (BYTES : bytes_at bsegs m P (gz_bytes bs ++ Z_to_bv 8 0 :: slack)).
  { replace (gz_bytes bs ++ Z_to_bv 8 0 :: slack) with ((gz_bytes bs ++ [Z_to_bv 8 0]) ++ slack)
      by (rewrite <- app_assoc; reflexivity).
    apply bytes_at_app. split; [exact CB|]. rewrite Hlen. replace (P + (L + 1)) with (P + L + 1) by lia. exact SB'. }
  (* where the string lies: inside the client's frame, which is the runtime's, below rt_sp0 - STACK_WIN <= lo *)
  pose proof (af_frames_range RT AF Σ m fP kP ART0 (HCF _ IF)) as (F0 & F1 & _).
  assert (LROOM : P + L + 1 + k <= lo \/ bv_unsigned sp <= P) by (left; lia).
  assert (LIN : P + L + 1 <= lo \/ bv_unsigned sp <= P) by (left; lia).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  assert (CS : checked_src RT Σ m sp lo P (Z.of_nat (length (gz_bytes bs)) + 1)).
  { rewrite Elen. split; [intros H0; inversion HBS as [|? ? HB _]; exact (HB H0)|].
    replace (P + (L + 1)) with (P + L + 1) by lia. exact LIN. }
  eapply implMA_ret_cps with (P' := fun c' => icpt_post RT Σ (pin PMc (cfg_model cf)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6
                                              s7 s8 s9 s10 s11 (Z_to_bv 64 (Z.of_nat (length (gz_bytes bs)))) fc lo 0 0 m
                                              (fun _ => True) c').
  - eapply cps_conseq.
    + exact (SLC Σ (pin PMc (cfg_model cf)) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6 F fc m P (gz_bytes bs) slack lo (pin_fdfs_only PMc _ FDO) (pin_mat_stable PMc _ MST)
               E0 BYTES (no_nul_bytes bs CN) ltac:(lia) ltac:(rewrite Elen, Hsl; fold k; lia) ltac:(lia)
               ltac:(rewrite Elen, Hsl; exact LROOM) CS ART0 MI CALL).
    + intros c0 E. subst c0. exact HAp.
    + intros c' H. exact H.
  - intros c' HP'. unfold icpt_post in HP'.
    split; [exact (proj2 (asta_unpin RT Σ PMc (cfg_model cf) _ c' HP'))|].
    exists Σ. split.
    + eapply asta_true. eapply asta_mono; [exact HP'|].
      intros ms (m' & HR & (ART' & MI' & WM & ST') & PRES & _).
      destruct HR as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & ->).
      assert (KEEP : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       outside (fp_of gaddr O) (bv_unsigned a) -> m' a = m a)
        by (intros a H1 _ _; apply PRES; [exact H1 | lia]).
      destruct (gA_law_A_keep RT Σ Σ cl s m O sp tp lo s m m' O sp HE ART0 (Z.le_refl _) HE ART0 KEEP WM MI' ST')
        as [Henv' Hfr'].
      split; [| split; [exact ART'| split; [exact MI'| exact ST']]].
      unfold gz_post.
      exists u0, u1, u2, (Z_to_bv 64 (Z.of_nat (length (gz_bytes bs)))), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F',
        fc, m'.
      split; [reflexivity|]. split; [exact FRM|].
      split; [split; [exact Henv'| exact (conj HTP (conj HLV (conj HCL (conj HCF HBD))))]|].
      split; [exact Hfr'|].
      split.
      * intros x Hx. split; [| apply WM]. apply PRES; [exact (owned_aclient RT Σ O _ _ HLV Hx) | lia].
      * rewrite Elen. reflexivity.
    + split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia | exact (live_keep_refl _ _ _)].
Qed.

End CCalleesAF.

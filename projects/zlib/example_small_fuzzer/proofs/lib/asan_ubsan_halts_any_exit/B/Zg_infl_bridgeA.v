(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Common Require Import PropExec.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA MState Mem Frame RzCPS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs R_cache_defs R_sec_defs R_prim_defs Zlib_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Zg_infl_ifaceA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma bridge_rom_none : forall a : word,
  bv_unsigned a + 1 <= img_hull_lo \/ img_hull_hi <= bv_unsigned a -> seg_rom bsegs a = None.
Proof.
  intros a [Ha|Ha]; unfold seg_rom, memory_read; change (Z.of_N 1) with 1.
  - rewrite (find_segment_below bsegs (bv_unsigned a) (forallb_mono_bot bsegs (bv_unsigned a + 1) img_hull_lo Ha asegs_bot)).
    reflexivity.
  - pose proof (bv_unsigned_in_range _ a) as (RG & _).
    rewrite (find_segment_above bsegs (bv_unsigned a) RG (forallb_mono_top bsegs img_hull_hi (bv_unsigned a) Ha asegs_top)).
    reflexivity.
Qed.

Lemma bridge_mem_eq : forall (m m' : mem) (a : word) (b : option byte),
  seg_rom bsegs a = None -> mrd bsegs m a = b -> mrd bsegs m' a = b -> m' a = m a.
Proof.
  intros m m' a b HR H1 H2. unfold mrd in H1, H2. rewrite HR in H1, H2.
  destruct (m a) as [x|], (m' a) as [y|]; congruence.
Qed.

Section Bridge.
Variable RT : rt_sig.
Variable R : zrepsA.
Hypothesis AF : art_facts RT.

Lemma inflate_cpsA_of_G : Zg_infl_ifaceA.inflate_cpsG RT R -> inflate_cpsA RT R.
Proof.
  intros G. unfold inflate_cpsA.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S C cl U size As w
         base comprc uc is p1 p2 lo.
  intros FDO MST E0 E1 Etp PUB ZR LVE SOK ENV CH CBYT CRNG LCL C0 INC UBYT LUC U0 INU SEPCU TI TO.
  cbv zeta. intros FIT LVM CRED.
  pose proof ENV as (HA & _).
  pose proof INU as (pu & ku & INpu & PU1 & PU2).
  assert (INl : In (pu, ku) (rt_live RT Σ)) by (rewrite LVE; apply in_or_app; right; exact INpu).
  pose proof (af_live_range RT AF Σ m pu ku HA INl) as (LR1 & LR2 & LR3).
  pose proof (af_sp0_range RT AF Σ m HA) as (SP1 & SP2).
  assert (HB : i_total_out za is + 1 < 2^63) by (unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *; lia).
  pose proof (G Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S C cl U size
                As w base comprc uc is 1 (i_total_out za is) 1 p1 p2 lo
                FDO MST E0 E1 Etp PUB ZR LVE SOK ENV CH CBYT CRNG LCL C0 INC UBYT LUC U0 INU SEPCU) as HG.
  specialize (HG ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HB).
  cbv zeta in HG.
  specialize (HG LVM ltac:(unfold Zg_infl_ifaceA.ZA_INFLATE_COSTG; unfold ZA_INFLATE_COST in CRED; lia)).
  eapply cps_conseq; [exact HG| intros c Hc; exact Hc|].
  intros c Hc. cbv beta in Hc |- *.
  destruct Hc as (Σ' & w' & p1' & p2' & ni' & Hc). exists Σ', w', p1', p2', ni'.
  revert Hc. destruct (i_inflate za comprc is 1 1 true) as [[[[is' ai'] ao'] bs] rc] eqn:EI. intros Hc.
  cbv beta iota in Hc |- *.
  destruct Hc as (HA' & HW & HL & HF & HS & HC).
  assert (EWNT : Zg_infl_ifaceA.i_wantsGA comprc is 1 1 w
                 = (i_wants_window za comprc is && match w with None => true | Some _ => false end)) by reflexivity.
  rewrite EWNT in HW, HC.
  split; [| split; [exact HW| split; [exact HL| split; [exact HF| split; [exact HS|]]]]].
  2: { unfold Zg_infl_ifaceA.ZA_INFLATE_COSTG in HC. unfold ZA_INFLATE_COST. lia. }
  eapply ASTA_conseq; [exact HA'|].
  intros ms (m' & RS & RA & FP & PUB' & NI & ZR' & BY & LAW). exists m'.
  unfold Prelim.zlength, OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ZIface.zlength in *.
  split; [exact RS|]. split; [exact RA|].
  split.
  { unfold rt_pres_fp in FP |- *. intros a HAc HOut. cbn [outside app map fst snd] in HOut.
    destruct HOut as (O1 & O2 & O3).
    destruct (Z.eq_dec (bv_unsigned a) (U + i_total_out za is)) as [Ea|Na].
    - assert (Zb : length bs = 0%nat) by (rewrite Ea in O2; lia).
      destruct bs as [|b0 bs0]; [| cbn [length] in Zb; discriminate Zb].
      cbn [zstore] in BY.
      unfold bytes_at in BY, UBYT. destruct BY as (_ & _ & BY3). destruct UBYT as (_ & _ & UB3).
      assert (Li : (Z.to_nat (i_total_out za is) < length (to_bytes uc))%nat).
      { unfold to_bytes. rewrite length_map. unfold Prelim.zlength in LUC. lia. }
      pose proof (BY3 _ Li) as X1. pose proof (UB3 _ Li) as X2.
      assert (EA : wa (U + Z.of_nat (Z.to_nat (i_total_out za is))) = a).
      { rewrite Z2Nat.id by lia. rewrite <- Ea. unfold wa. apply Z_to_bv_bv_unsigned. }
      rewrite EA in X1, X2.
      apply (bridge_mem_eq m m' a _ ltac:(apply bridge_rom_none; unfold img_hull_lo, img_hull_hi, SEGTOP_A in *; lia) X2 X1).
    - apply FP; [exact HAc|]. cbn [outside app map fst snd]. split; [exact O1|]. split; [lia | exact O3]. }
  split.
  { replace (U + i_total_out za is') with (U + i_total_out za is + Z.of_nat (length bs)) by lia. exact PUB'. }
  split; [exact NI|]. split; [exact ZR'|]. exact BY.
Qed.
End Bridge.

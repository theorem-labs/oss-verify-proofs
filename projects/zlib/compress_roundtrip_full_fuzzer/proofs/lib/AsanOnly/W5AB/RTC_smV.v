(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5AB.RTC_smV — unit-d            (                  RTC, unit-d's piece).  NEW.
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
    The V-class stack_malloc contracts (RT_ifaceV.stack_malloc_contractV, k = 0, 1, 2) at       's RTC
    (W5AB/RTC_rec 42e38ab7): zlib's own class-0 / 1 / 2 fake frames pushed while the class-5 runtime is live.
    The A half is RT_stackmalloc's own machinery (sm_pre, stack_malloc_k_spec, push_post / push_f); the class-5 half is
    new: the routine's footprint sm_W (class k's hint word, one flag byte, one frame, its shadow, the routine's stack)
    misses every class-5 cell (hint at FSB + 40, the 512 flag bytes, the class-5 frames and their shadow), so ART_C's
    class-5 conjuncts and rt_pres over the class-5 frames carry across the push.  The rt_frames of the result are
    (f, k) :: A-frames ++ class-5 frames, i.e. (f, k) :: rt_frames RTC B. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.R_sizeclass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_glue_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_sec_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_depot_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_tlsgetaddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_intalloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_trans.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_facts0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_sep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_release.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_fs_ok.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_fs0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_fs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_fs1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_stackmalloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTC_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Open Scope Z_scope.

Local Ltac csz := repeat match goal with
  | |- context [Z.of_nat (cells_size ?cs)] =>
      let v := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with v
  end.

(** ** the class-5 cells, as one interval predicate *)
Definition cls5_cell (FSB a n : Z) : Prop :=
  (FSB + 40 <= a /\ a + n <= FSB + 48)
  \/ (FSB + 35840 <= a /\ a + n <= FSB + 36352)
  \/ (FSB + 0x509000 <= a /\ a + n <= FSB + 0x609000)
  (* 1.4 world carry (              ): reloc_lits had moved this FSB-relative shadow OFFSET         to         as
     if an address; RT_fsbmiss.fsb_box ends at shad FSB +         +         = +         (1.3.1 and 1.4) *)
  \/ (SHB + FSB / 8 + 0xa1200 <= a /\ a + n <= SHB + FSB / 8 + 0xc1200).

Lemma busy_from_lt : forall fl k p, In p (busy_from fl k) -> (k <= p < k + length fl)%nat.
Proof.
  induction fl as [|z r IH]; intros k p H; cbn [busy_from] in H; [destruct H|].
  cbn [length]. destruct (Z.eqb z 0).
  - destruct (IH (S k) p H) as (A & B). lia.
  - destruct H as [E|H]; [subst p; lia|]. destruct (IH (S k) p H) as (A & B). lia.
Qed.

(** ** a class-k push's footprint misses every class-5 cell *)
Lemma dsj_smW_cls5 : forall k FSB pos usp lo a n,
  (k = 0 \/ k = 2 \/ k = 1)%nat -> 0 <= pos < NF (Z.of_nat k) -> FSB_ok2 FSB ->
  FSB + kFakeStackSize <= lo -> 0x10007fff8000 <= lo -> lo + 208 <= usp -> 0 <= n ->
  cls5_cell FSB a n -> disjoint_from (sm_W (Z.of_nat k) FSB pos usp) a n.
Proof.
  intros k FSB pos usp lo a n Hk Hp (F1 & F2 & F3 & F4) HL1 HL2 Hu Hn HC.
  assert (EF8 : FSB = 8 * (FSB / 8)) by (clear - F4; Z.div_mod_to_equations; lia).
  unfold cls5_cell, kFakeStackSize, kHighShadowEnd, SHB in *. change (2 ^ 47) with 140737488355328 in F3.
  unfold sm_W, fl_base, flags_off.
  destruct Hk as [-> | [-> | ->]].
  - change (Z.of_nat 0) with 0 in *. change (NF 0) with 16384 in Hp.
    destruct (shad_cls_eq FSB pos F4 ltac:(lia)) as (S0 & _ & _). destruct (frame_cls_eq FSB pos) as (E0 & _ & _).
    rewrite S0, E0. unfold SHB. change (32768 - 2 ^ (15 - 0)) with 0. change (fsz 0) with 64. change (64 / 8) with 8.
    set (F8 := FSB / 8) in *. clearbody F8. cbn [disjoint_from]. repeat split; lia.
  - change (Z.of_nat 2) with 2 in *. change (NF 2) with 4096 in Hp.
    destruct (shad_cls_eq FSB pos F4 ltac:(lia)) as (_ & S2 & _). destruct (frame_cls_eq FSB pos) as (_ & E2 & _).
    rewrite S2, E2. unfold SHB. change (32768 - 2 ^ (15 - 2)) with 24576. change (fsz 2) with 256. change (256 / 8) with 32.
    set (F8 := FSB / 8) in *. clearbody F8. cbn [disjoint_from]. repeat split; lia.
  - change (Z.of_nat 1) with 1 in *. change (NF 1) with 8192 in Hp.
    destruct (shad_cls_eq FSB pos F4 ltac:(lia)) as (_ & _ & S1). destruct (frame_cls_eq FSB pos) as (_ & _ & E1).
    rewrite S1, E1. unfold SHB. change (32768 - 2 ^ (15 - 1)) with 16384. change (fsz 1) with 128. change (128 / 8) with 16.
    set (F8 := FSB / 8) in *. clearbody F8. cbn [disjoint_from]. repeat split; lia.
Qed.

(** ** ART_C's class-5 conjuncts carry across a write confined to a footprint that misses the class-5 cells *)
Lemma cls5_keep : forall (S S' : rtsA) (g5 : fsst) (m m' : mem) (W : list ivl),
  lay S' = lay S -> FSB_ok2 (l_FSB (lay S)) ->
  (forall a n, 0 <= n -> cls5_cell (l_FSB (lay S)) a n -> disjoint_from W a n) ->
  munch W m m' -> wmono asegs m m' ->
  fs_hintv (FSB_B (S, g5)) 5 m (fss_hint g5) -> fs_flags (FSB_B (S, g5)) 5 m (fss_flags g5) ->
  fs_free_frames (FSB_B (S, g5)) 5 m (fss_flags g5) -> flags_ok 5 (fss_flags g5) -> fs5_busy_rep (S, g5) m ->
  fs_hintv (FSB_B (S', g5)) 5 m' (fss_hint g5) /\ fs_flags (FSB_B (S', g5)) 5 m' (fss_flags g5)
  /\ fs_free_frames (FSB_B (S', g5)) 5 m' (fss_flags g5) /\ fs5_busy_rep (S', g5) m'.
Proof.
  intros S S' g5 m m' W EL FOK D MU WM HI FL FF OK BR.
  unfold FSB_B, fs5_busy_rep, FSB_B in *. cbn [fst snd] in *. rewrite EL.
  pose proof FOK as (_ & _ & _ & F4).
  pose proof OK as (OKL & _). change (NF 5) with 512 in OKL.
  split; [|split; [|split]].
  - unfold fs_hintv in *. apply (rw_cells_transport asegs W m m' _ _ HI MU WM). csz.
    apply D; [lia|]. left. lia.
  - unfold fs_flags in *. apply (u8arr_transport asegs W m m' _ _ FL MU WM). rewrite length_map, OKL.
    apply D; [lia|]. right; left. unfold fl_base, flags_off. change (32768 - 2 ^ (15 - 5)) with 31744. lia.
  - apply (fs_free_frames_transport (l_FSB (lay S)) 5 m m' (fss_flags g5) W FF MU WM).
    intros p Hp _. change (NF 5) with 512 in Hp. change (fsz 5) with 2048. change (2048 / 8) with 256.
    split; apply D.
    + lia.
    + right; right; left. rewrite fa5. lia.
    + lia.
    + right; right; right. rewrite sh5 by lia. lia.
  - rewrite Forall_forall in BR |- *. intros p Hp. destruct (BR p Hp) as (W1 & W2 & W3).
    pose proof (busy_from_lt _ _ _ Hp) as Lp.
    split; [exact (wr_at_wmono m m' _ _ W1 WM)|]. split; [exact (wr_at_wmono m m' _ _ W2 WM)|].
    apply (rw_cells_transport asegs W m m' _ _ W3 MU WM). csz.
    apply D; [lia|]. right; right; left. rewrite fa5. lia.
Qed.

(** ** rt_pres over the class-5 frames too *)
Lemma rt_pres_app5 : forall (live : list (Z * Z)) (fr : list (Z * nat)) (S : rtsA) (g5 : fsst) (usp : Z) (m m' : mem)
    (W : list ivl),
  rt_pres live fr usp m m' -> munch W m m' -> FSB_ok2 (l_FSB (lay S)) ->
  (forall a n, 0 <= n -> cls5_cell (l_FSB (lay S)) a n -> disjoint_from W a n) ->
  flags_ok 5 (fss_flags g5) ->
  rt_pres live (fr ++ frames_B (S, g5)) usp m m'.
Proof.
  intros live fr S g5 usp m m' W HP MU FOK D OK a Ha.
  pose proof FOK as (_ & _ & _ & F4). pose proof OK as (OKL & _). change (NF 5) with 512 in OKL.
  assert (C5 : forall f k, In (f, k) (frames_B (S, g5)) ->
                 k = 5%nat /\ exists p, 0 <= p < 512 /\ f = frame_addr (l_FSB (lay S)) 5 p).
  { intros f k Hin. unfold frames_B in Hin. apply in_map_iff in Hin as (p & E & Hp).
    injection E as E1 E2. subst f k. split; [reflexivity|].
    exists (Z.of_nat p). pose proof (busy_from_lt _ _ _ Hp) as Lp. unfold FSB_B. cbn [fst snd] in *.
    split; [lia | reflexivity]. }
  destruct Ha as [A|[A|[A|[A|A]]]].
  - apply HP. left. exact A.
  - apply HP. right; left. exact A.
  - apply HP. right; right; left. exact A.
  - destruct A as (f & k & Hin & Hx). apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    + apply HP. right; right; right; left. exists f, k. split; [exact Hin| exact Hx].
    + destruct (C5 f k Hin) as (Ek & p & Hp & Ef). subst k f. apply MU.
      apply (disjoint_outside W (frame_addr (l_FSB (lay S)) 5 p) 2040).
      * apply D; [lia|]. right; right; left. rewrite fa5. lia.
      * change (fs_size 5) with 2048 in Hx. lia.
  - destruct A as (f & k & Hin & Hx). apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    + apply HP. right; right; right; right. exists f, k. split; [exact Hin| exact Hx].
    + destruct (C5 f k Hin) as (Ek & p & Hp & Ef). subst k f. apply MU.
      apply (disjoint_outside W (shad (frame_addr (l_FSB (lay S)) 5 p)) 256).
      * apply D; [lia|]. right; right; right. rewrite sh5 by lia. lia.
      * change (fs_size 5) with 2048 in Hx.
        replace (frame_addr (l_FSB (lay S)) 5 p + 2048) with (frame_addr (l_FSB (lay S)) 5 p + 8 * 256) in Hx by lia.
        rewrite shad_add8 in Hx. lia.
Qed.

(** ** sm_finish_at at RTC: the RTA finish plus the class-5 half *)
Lemma sm_finish_C : forall (S : rtsA) (g5 : fsst) PMc (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32)
    (m : mem) (k : nat) (pos lo : Z) (Pm : machine_state -> Prop) c1,
  ART_C (S, g5) m -> (k = 0 \/ k = 2 \/ k = 1)%nat -> 0 <= pos < NF (Z.of_nat k) ->
  nth (Z.to_nat pos) (fss_flags (fs_of S k)) 1 = 0 ->
  1 <= credit S -> (length (frames S) < FRAMES_MAX)%nat ->
  rtA_sp0 S - STACK_WIN <= lo -> lo + RT_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  FSB_ok2 (l_FSB (lay S)) -> l_FSB (lay S) + kFakeStackSize <= lo -> 0x10007fff8000 <= lo ->
  AST SEGTOP_A (rtA_allow S) Pm (fun mo => ARTM_A S mo /\ PMc mo) c1 ->
  (forall ms, Pm ms -> exists m',
     ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (Z_to_bv 64 (frame_addr (l_FSB (lay S)) (Z.of_nat k) pos)) fc m' ms
     /\ munch (sm_W (Z.of_nat k) (l_FSB (lay S)) pos (bv_unsigned sp)) m m'
     /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp)
     /\ fs_hint (l_FSB (lay S)) (Z.of_nat k) m' 0 /\ fs_const (l_FSB (lay S)) m'
     /\ fs_flags (l_FSB (lay S)) (Z.of_nat k) m' (upd (fss_flags (fs_of S k)) (Z.to_nat pos) 1)
     /\ wr_at asegs m' (frame_addr (l_FSB (lay S)) (Z.of_nat k) pos) (fsz (Z.of_nat k))
     /\ rw_cells asegs m' (frame_addr (l_FSB (lay S)) (Z.of_nat k) pos + fsz (Z.of_nat k) - 8)
          [C8 (Z_to_bv 64 (fl_base (l_FSB (lay S)) (Z.of_nat k) + pos))]
     /\ wr_at asegs m' (shad (frame_addr (l_FSB (lay S)) (Z.of_nat k) pos)) (fsz (Z.of_nat k) / 8)
     /\ fs_free_frames (l_FSB (lay S)) (Z.of_nat k) m' (upd (fss_flags (fs_of S k)) (Z.to_nat pos) 1)) ->
  exists (Σ' : rts RTC) (f : Z),
       ASTA RTC Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 f) fc m' ms
         /\ rt_after RTC Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RTC (S, g5)) (rt_frames RTC (S, g5)) (bv_unsigned sp) m m'
         /\ wr_at asegs m' f (fs_size k - 8) /\ wr_at asegs m' (shad f) (fs_size k / 8)) c1
       /\ rt_frames RTC Σ' = (f, k) :: rt_frames RTC (S, g5) /\ rt_live RTC Σ' = rt_live RTC (S, g5)
       /\ rt_sp0 RTC Σ' = rt_sp0 RTC (S, g5) /\ rt_vsh RTC Σ' = rt_vsh RTC (S, g5)
       /\ rt_credit RTC Σ' = rt_credit RTC (S, g5) - 1 /\ 0 < f /\ f mod 64 = 0 /\ f + fs_size k < USTACK_TOP
       /\ (forall mo, ARTM RTC (S, g5) mo -> ARTM RTC Σ' mo).
Proof.
  intros S g5 PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m k pos lo Pm c1
    HC Hk Hpos Hfree Hcr Hlen LOW LOR SPT FSOK FSL HLO Hc Hcont.
  pose proof HC as (HA & HI5 & FL5 & FF5 & OK5 & HH5 & BR5).
  assert (NFP : 0 < NF (Z.of_nat k)) by (unfold NF; apply Z.pow_pos_nonneg; lia).
  pose (j := (pos - fss_hint (fs_of S k)) mod NF (Z.of_nat k)).
  assert (Hj : 0 <= j < NF (Z.of_nat k)) by (apply Z.mod_pos_bound; exact NFP).
  assert (Ej : (fss_hint (fs_of S k) + j) mod NF (Z.of_nat k) = pos).
  { unfold j. rewrite Zplus_mod_idemp_r.
    replace (fss_hint (fs_of S k) + (pos - fss_hint (fs_of S k))) with pos by ring.
    apply Z.mod_small. exact Hpos. }
  assert (D : forall a n, 0 <= n -> cls5_cell (l_FSB (lay S)) a n ->
              disjoint_from (sm_W (Z.of_nat k) (l_FSB (lay S)) pos (bv_unsigned sp)) a n).
  { intros a n Hn HC5. apply (dsj_smW_cls5 k (l_FSB (lay S)) pos (bv_unsigned sp) lo a n Hk Hpos FSOK FSL HLO);
      [unfold RT_STACK in LOR; lia | exact Hn | exact HC5]. }
  pose proof (push_f S m k j HA Hk) as PF0. rewrite Ej in PF0.
  exists (fs_push S k (mkFs (fss_hint (fs_of S k) + j + 1) (upd (fss_flags (fs_of S k)) (Z.to_nat pos) 1))
            (frame_addr (l_FSB (lay S)) (Z.of_nat k) pos), g5),
         (frame_addr (l_FSB (lay S)) (Z.of_nat k) pos).
  split.
  - unfold ASTA. eapply AST_conseq; [exact Hc | |].
    + intros ms HP. destruct (Hcont ms HP) as (m' & RS & MU & WM & MI & ST & PH & PC & PF & WR & LAST & SH & FFr).
      pose proof (push_post S m m' k j (bv_unsigned sp) lo HA Hk Hj) as PP. rewrite Ej in PP.
      specialize (PP Hfree Hcr Hlen LOW ltac:(unfold RT_STACK in LOR; lia) ltac:(lia) MU WM PH PC PF WR LAST SH FFr).
      destruct PP as (PA & PR & PW1 & PW2).
      destruct (cls5_keep S (fs_push S k (mkFs (fss_hint (fs_of S k) + j + 1) (upd (fss_flags (fs_of S k)) (Z.to_nat pos) 1))
                                (frame_addr (l_FSB (lay S)) (Z.of_nat k) pos)) g5 m m' _ eq_refl FSOK D MU WM HI5 FL5 FF5 OK5 BR5)
        as (HI' & FL' & FF' & BR').
      exists m'. split; [exact RS|]. split; [|split; [|split; [exact PW1| exact PW2]]].
      * split; [|split; [exact MI| split; [exact WM| exact ST]]].
        exact (conj PA (conj HI' (conj FL' (conj FF' (conj OK5 (conj HH5 BR')))))).
      * exact (rt_pres_app5 (live S) (frames S) S g5 (bv_unsigned sp) m m' _ PR MU FSOK D OK5).
    + intros mo HM. exact HM.
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    destruct PF0 as (PF1 & PF2 & PF3). split; [exact PF1|]. split; [exact PF2|].
    split; [exact PF3| intros mo HM; exact HM].
Qed.

(** ** the three contracts *)
Theorem rtc_stack_malloc_1V : stack_malloc_contractV RTC 1.
Proof.
  intros [S g5] PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
    FDO MST Hk -> Hlen Hcr ART0 MI0 CALL.
  intros T cf Hc Hkont.
  change (ART_C (S, g5) m) in ART0. pose proof ART0 as (HA & _).
  change (1 <= credit S) in Hcr.
  assert (Hlen' : (length (frames S) < FRAMES_MAX)%nat).
  { change (length (frames S ++ frames_B (S, g5)) < FRAMES_MAX)%nat in Hlen. rewrite length_app in Hlen. lia. }
  pose proof CALL as (ST & LOW & LOR & SPT & SPA).
  change (rtA_sp0 S - STACK_WIN <= lo) in LOW.
  destruct (sm_pre S m 1%nat lo HA ltac:(lia) LOW) as (FC & FH & FL & OK & NB & HH & FF & TLS & (dtvbeg & Hdb & TGA) & TC & (tb & te & TT)
    & M2S & FSOK & HLO & FSL & HD & HDL & HX & HXL & HT & HTL).
  destruct FH as [H0 FH0].
  set (H := bv_unsigned (Z_to_bv 64 H0)).
  assert (FH : fs_hintv (l_FSB (lay S)) (Z.of_nat 1) m H)
    by (unfold fs_hintv, H; rewrite Z_to_bv_bv_unsigned; exact FH0).
  assert (HH' : 0 <= H < 2 ^ 64) by (exact (bv_unsigned_in_range 64 (Z_to_bv 64 H0))).
  assert (W1 : evt asegs (sm1_post ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (l_FSB (lay S)) H
                            (fss_flags (fs_of S 1)) lo m)
                 (entry_st ra sp gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                    F fc (e_stack_malloc 1) m)).
  { unfold entry_st.
    exact (stack_malloc_1_spec ra sp gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
      (l_FSB (lay S)) H (fss_flags (fs_of S 1)) (l_DTV (lay S)) dtvbeg (l_TCX (lay S)) (l_T (lay S)) lo tb te
      FC FH FL OK ltac:(lia) HH' FF TLS TGA TC TT M2S FSOK HLO FSL HD HDL Hdb HX HXL HT HTL ST
      ltac:(unfold RT_STACK in *; lia) ltac:(unfold USTACK_TOP in *; lia) MI0). }
  lazymatch type of W1 with evt asegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes asegs _ _ _ cf (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow S) _ _ _ (sm_mat_stable S PMc MST) W1') Hc).
  intros c1 Hc1. apply Hkont. unfold sm1_post in Hc1.
  apply AST_exI in Hc1 as (jn & Hc2).
  assert (PURE : (jn < Z.to_nat 8192)%nat /\ nth (Z.to_nat ((H + Z.of_nat jn) mod 8192)) (fss_flags (fs_of S 1)) 1 = 0).
  { destruct Hc2 as (_ & HP & _).
    destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hj & Hfree & _).
    split; assumption. }
  destruct PURE as (Hj & Hfree).
  apply (sm_finish_C S g5 PMc ra sp gp (Z_to_bv 64 0x5fa550) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m 1%nat ((H + Z.of_nat jn) mod 8192) lo _ c1
           ART0 ltac:(lia) ltac:(change (NF (Z.of_nat 1)) with 8192; apply Z.mod_pos_bound; lia) Hfree Hcr Hlen' LOW LOR SPT
           FSOK FSL HLO Hc2).
  intros ms HP.
  destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & junk1 & junk2 & -> & MU & WM & MI
    & ST' & _ & _ & PH & PC & PF & FR & SH & PFr).
  exists m'. split; [exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST'|]. split; [exists (H + Z.of_nat jn + 1); exact PH|]. split; [exact PC|]. split; [exact PF|].
  split; [exact (rw_cells_wrat m' _ _ _ FR (Z.le_refl _))|].
  split; [exact (rw_cells_last m' _ 24 junk1 sp 88 junk2 _ (fsz (Z.of_nat 1)) eq_refl FR)|].
  split; [exact (rw_cells_wrat m' _ _ _ SH (Z.le_refl _)) | exact PFr].
Qed.

Theorem rtc_stack_malloc_2V : stack_malloc_contractV RTC 2.
Proof.
  intros [S g5] PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
    FDO MST Hk -> Hlen Hcr ART0 MI0 CALL.
  intros T cf Hc Hkont.
  change (ART_C (S, g5) m) in ART0. pose proof ART0 as (HA & _).
  change (1 <= credit S) in Hcr.
  assert (Hlen' : (length (frames S) < FRAMES_MAX)%nat).
  { change (length (frames S ++ frames_B (S, g5)) < FRAMES_MAX)%nat in Hlen. rewrite length_app in Hlen. lia. }
  pose proof CALL as (ST & LOW & LOR & SPT & SPA).
  change (rtA_sp0 S - STACK_WIN <= lo) in LOW.
  destruct (sm_pre S m 2%nat lo HA ltac:(lia) LOW) as (FC & FH & FL & OK & NB & HH & FF & TLS & (dtvbeg & Hdb & TGA) & TC & (tb & te & TT)
    & M2S & FSOK & HLO & FSL & HD & HDL & HX & HXL & HT & HTL).
  destruct FH as [H0 FH0].
  set (H := bv_unsigned (Z_to_bv 64 H0)).
  assert (FH : fs_hintv (l_FSB (lay S)) (Z.of_nat 2) m H)
    by (unfold fs_hintv, H; rewrite Z_to_bv_bv_unsigned; exact FH0).
  assert (HH' : 0 <= H < 2 ^ 64) by (exact (bv_unsigned_in_range 64 (Z_to_bv 64 H0))).
  assert (W1 : evt asegs (sm2_post ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (l_FSB (lay S)) H
                            (fss_flags (fs_of S 2)) lo m)
                 (entry_st ra sp gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                    F fc (e_stack_malloc 2) m)).
  { unfold entry_st.
    exact (stack_malloc_2_spec ra sp gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
      (l_FSB (lay S)) H (fss_flags (fs_of S 2)) (l_DTV (lay S)) dtvbeg (l_TCX (lay S)) (l_T (lay S)) lo tb te
      FC FH FL OK ltac:(lia) HH' FF TLS TGA TC TT M2S FSOK HLO FSL HD HDL Hdb HX HXL HT HTL ST
      ltac:(unfold RT_STACK in *; lia) ltac:(unfold USTACK_TOP in *; lia) MI0). }
  lazymatch type of W1 with evt asegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes asegs _ _ _ cf (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow S) _ _ _ (sm_mat_stable S PMc MST) W1') Hc).
  intros c1 Hc1. apply Hkont. unfold sm2_post in Hc1.
  apply AST_exI in Hc1 as (jn & Hc2).
  assert (PURE : (jn < 4096)%nat /\ nth (Z.to_nat ((H + Z.of_nat jn) mod 4096)) (fss_flags (fs_of S 2)) 1 = 0).
  { destruct Hc2 as (_ & HP & _).
    destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hj & Hfree & _).
    split; assumption. }
  destruct PURE as (Hj & Hfree).
  apply (sm_finish_C S g5 PMc ra sp gp (Z_to_bv 64 0x5fa550) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m 2%nat ((H + Z.of_nat jn) mod 4096) lo _ c1
           ART0 ltac:(lia) ltac:(change (NF (Z.of_nat 2)) with 4096; apply Z.mod_pos_bound; lia) Hfree Hcr Hlen' LOW LOR SPT
           FSOK FSL HLO Hc2).
  intros ms HP.
  destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & junk1 & junk2 & -> & MU & WM & MI
    & ST' & _ & _ & PH & PC & PF & FR & SH & PFr).
  exists m'. split; [exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST'|]. split; [exists (H + Z.of_nat jn + 1); exact PH|]. split; [exact PC|]. split; [exact PF|].
  split; [exact (rw_cells_wrat m' _ _ _ FR (Z.le_refl _))|].
  split; [exact (rw_cells_last m' _ 24 junk1 sp 216 junk2 _ (fsz (Z.of_nat 2)) eq_refl FR)|].
  split; [exact (rw_cells_wrat m' _ _ _ SH (Z.le_refl _)) | exact PFr].
Qed.

Theorem rtc_stack_malloc_0V : stack_malloc_contractV RTC 0.
Proof.
  intros [S g5] PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
    FDO MST Hk -> Hlen Hcr ART0 MI0 CALL.
  intros T cf Hc Hkont.
  change (ART_C (S, g5) m) in ART0. pose proof ART0 as (HA & _).
  change (1 <= credit S) in Hcr.
  assert (Hlen' : (length (frames S) < FRAMES_MAX)%nat).
  { change (length (frames S ++ frames_B (S, g5)) < FRAMES_MAX)%nat in Hlen. rewrite length_app in Hlen. lia. }
  pose proof CALL as (ST & LOW & LOR & SPT & SPA).
  change (rtA_sp0 S - STACK_WIN <= lo) in LOW.
  destruct (sm_pre S m 0%nat lo HA ltac:(lia) LOW) as (FC & FH & FL & OK & NB & HH & FF & TLS & (dtvbeg & Hdb & TGA) & TC & (tb & te & TT)
    & M2S & FSOK & HLO & FSL & HD & HDL & HX & HXL & HT & HTL).
  destruct FH as [H0 FH0].
  set (H := bv_unsigned (Z_to_bv 64 H0)).
  assert (FH : fs_hintv (l_FSB (lay S)) (Z.of_nat 0) m H)
    by (unfold fs_hintv, H; rewrite Z_to_bv_bv_unsigned; exact FH0).
  assert (HH' : 0 <= H < 2 ^ 64) by (exact (bv_unsigned_in_range 64 (Z_to_bv 64 H0))).
  assert (W1 : evt asegs (sm0_post ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (l_FSB (lay S)) H
                            (fss_flags (fs_of S 0)) lo m)
                 (entry_st ra sp gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                    F fc (e_stack_malloc 0) m)).
  { unfold entry_st.
    exact (stack_malloc_0_spec ra sp gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
      (l_FSB (lay S)) H (fss_flags (fs_of S 0)) (l_DTV (lay S)) dtvbeg (l_TCX (lay S)) (l_T (lay S)) lo tb te
      FC FH FL OK ltac:(lia) HH' FF TLS TGA TC TT M2S FSOK HLO FSL HD HDL Hdb HX HXL HT HTL ST
      ltac:(unfold RT_STACK in *; lia) ltac:(unfold USTACK_TOP in *; lia) MI0). }
  lazymatch type of W1 with evt asegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes asegs _ _ _ cf (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow S) _ _ _ (sm_mat_stable S PMc MST) W1') Hc).
  intros c1 Hc1. apply Hkont. unfold sm0_post in Hc1.
  apply AST_exI in Hc1 as (jn & Hc2).
  assert (PURE : Z.of_nat jn < 16384 /\ nth (Z.to_nat ((H + Z.of_nat jn) mod 16384)) (fss_flags (fs_of S 0)) 1 = 0).
  { destruct Hc2 as (_ & HP & _).
    destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hj & Hfree & _).
    split; assumption. }
  destruct PURE as (Hj & Hfree).
  apply (sm_finish_C S g5 PMc ra sp gp (Z_to_bv 64 0x5fa550) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m 0%nat ((H + Z.of_nat jn) mod 16384) lo _ c1
           ART0 ltac:(lia) ltac:(change (NF (Z.of_nat 0)) with 16384; apply Z.mod_pos_bound; lia) Hfree Hcr Hlen' LOW LOR SPT
           FSOK FSL HLO Hc2).
  intros ms HP.
  destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & junk1 & junk2 & -> & MU & WM & MI
    & ST' & _ & _ & PH & PC & PF & FR & SH & PFr).
  exists m'. split; [exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST'|]. split; [exists (H + Z.of_nat jn + 1); exact PH|]. split; [exact PC|]. split; [exact PF|].
  split; [exact (rw_cells_wrat m' _ _ _ FR (Z.le_refl _))|].
  split; [exact (rw_cells_last m' _ 24 junk1 sp 24 junk2 _ (fsz (Z.of_nat 0)) eq_refl FR)|].
  split; [exact (rw_cells_wrat m' _ _ _ SH (Z.le_refl _)) | exact PFr].
Qed.

(** ** a class-k push's footprint misses the static image and the low shadow (the driver cells' homes, RTCA) *)
Lemma dsj_smW_low : forall k FSB pos usp lo a n,
  (k = 0 \/ k = 2 \/ k = 1)%nat -> 0 <= pos < NF (Z.of_nat k) -> FSB_ok2 FSB ->
  FSB + kFakeStackSize <= lo -> 0x10007fff8000 <= lo -> lo + 208 <= usp -> 0 <= n ->
  (a + n <= 0x5fc000 \/ (SHB <= a /\ a + n <= SHB + (symaddr (Symbols.Asan.Sec.s_relro_padding + 0x4d0)%Z))) -> disjoint_from (sm_W (Z.of_nat k) FSB pos usp) a n.
Proof.
  intros k FSB pos usp lo a n Hk Hp (F1 & F2 & F3 & F4) HL1 HL2 Hu Hn HC.
  assert (EF8 : FSB = 8 * (FSB / 8)) by (clear - F4; Z.div_mod_to_equations; lia).
  unfold kFakeStackSize, kHighShadowEnd, SHB in *. change (2 ^ 47) with 140737488355328 in F3.
  unfold sm_W, fl_base, flags_off.
  destruct Hk as [-> | [-> | ->]].
  - change (Z.of_nat 0) with 0 in *. change (NF 0) with 16384 in Hp.
    destruct (shad_cls_eq FSB pos F4 ltac:(lia)) as (S0 & _ & _). destruct (frame_cls_eq FSB pos) as (E0 & _ & _).
    rewrite S0, E0. unfold SHB. change (32768 - 2 ^ (15 - 0)) with 0. change (fsz 0) with 64. change (64 / 8) with 8.
    set (F8 := FSB / 8) in *. clearbody F8. cbn [disjoint_from]. repeat split; lia.
  - change (Z.of_nat 2) with 2 in *. change (NF 2) with 4096 in Hp.
    destruct (shad_cls_eq FSB pos F4 ltac:(lia)) as (_ & S2 & _). destruct (frame_cls_eq FSB pos) as (_ & E2 & _).
    rewrite S2, E2. unfold SHB. change (32768 - 2 ^ (15 - 2)) with 24576. change (fsz 2) with 256. change (256 / 8) with 32.
    set (F8 := FSB / 8) in *. clearbody F8. cbn [disjoint_from]. repeat split; lia.
  - change (Z.of_nat 1) with 1 in *. change (NF 1) with 8192 in Hp.
    destruct (shad_cls_eq FSB pos F4 ltac:(lia)) as (_ & _ & S1). destruct (frame_cls_eq FSB pos) as (_ & _ & E1).
    rewrite S1, E1. unfold SHB. change (32768 - 2 ^ (15 - 1)) with 16384. change (fsz 1) with 128. change (128 / 8) with 16.
    set (F8 := FSB / 8) in *. clearbody F8. cbn [disjoint_from]. repeat split; lia.
Qed.

(** ** the same contracts at any RTC extension by an invariant XI kept across a fake-frame push
       (W5D/RtcSmA instantiates XI := lay_link /\ drv_consts, i.e.       's RTCA) *)
Section SmX.
Variable XI : rtsB -> mem -> Prop.
Hypothesis XI_keep : forall (S S' : rtsA) (g5 : fsst) (m m' : mem) (k : nat) (pos usp lo : Z),
  ART_A S m -> (k = 0 \/ k = 2 \/ k = 1)%nat -> 0 <= pos < NF (Z.of_nat k) -> FSB_ok2 (l_FSB (lay S)) ->
  l_FSB (lay S) + kFakeStackSize <= lo -> 0x10007fff8000 <= lo -> lo + 208 <= usp ->
  munch (sm_W (Z.of_nat k) (l_FSB (lay S)) pos usp) m m' -> wmono asegs m m' -> lay S' = lay S ->
  XI (S, g5) m -> XI (S', g5) m'.

Definition RTX : rt_sig :=
  mkRTS rtsB (fun B m => ART_C B m /\ XI B m) (fun B mo => ARTM_A (fst B) mo) live_B frames_C (fun B => rtA_allow (fst B))
    sp0_B (fun B => rtA_credit (fst B)) (fun B => l_vsh (lay (fst B))).

Lemma sm_finish_X : forall (S : rtsA) (g5 : fsst) PMc (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32)
    (m : mem) (k : nat) (pos lo : Z) (Pm : machine_state -> Prop) c1,
  ART_C (S, g5) m -> XI (S, g5) m -> (k = 0 \/ k = 2 \/ k = 1)%nat -> 0 <= pos < NF (Z.of_nat k) ->
  nth (Z.to_nat pos) (fss_flags (fs_of S k)) 1 = 0 ->
  1 <= credit S -> (length (frames S) < FRAMES_MAX)%nat ->
  rtA_sp0 S - STACK_WIN <= lo -> lo + RT_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  FSB_ok2 (l_FSB (lay S)) -> l_FSB (lay S) + kFakeStackSize <= lo -> 0x10007fff8000 <= lo ->
  AST SEGTOP_A (rtA_allow S) Pm (fun mo => ARTM_A S mo /\ PMc mo) c1 ->
  (forall ms, Pm ms -> exists m',
     ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (Z_to_bv 64 (frame_addr (l_FSB (lay S)) (Z.of_nat k) pos)) fc m' ms
     /\ munch (sm_W (Z.of_nat k) (l_FSB (lay S)) pos (bv_unsigned sp)) m m'
     /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp)
     /\ fs_hint (l_FSB (lay S)) (Z.of_nat k) m' 0 /\ fs_const (l_FSB (lay S)) m'
     /\ fs_flags (l_FSB (lay S)) (Z.of_nat k) m' (upd (fss_flags (fs_of S k)) (Z.to_nat pos) 1)
     /\ wr_at asegs m' (frame_addr (l_FSB (lay S)) (Z.of_nat k) pos) (fsz (Z.of_nat k))
     /\ rw_cells asegs m' (frame_addr (l_FSB (lay S)) (Z.of_nat k) pos + fsz (Z.of_nat k) - 8)
          [C8 (Z_to_bv 64 (fl_base (l_FSB (lay S)) (Z.of_nat k) + pos))]
     /\ wr_at asegs m' (shad (frame_addr (l_FSB (lay S)) (Z.of_nat k) pos)) (fsz (Z.of_nat k) / 8)
     /\ fs_free_frames (l_FSB (lay S)) (Z.of_nat k) m' (upd (fss_flags (fs_of S k)) (Z.to_nat pos) 1)) ->
  exists (Σ' : rts RTX) (f : Z),
       ASTA RTX Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 f) fc m' ms
         /\ rt_after RTX Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RTX (S, g5)) (rt_frames RTX (S, g5)) (bv_unsigned sp) m m'
         /\ wr_at asegs m' f (fs_size k - 8) /\ wr_at asegs m' (shad f) (fs_size k / 8)) c1
       /\ rt_frames RTX Σ' = (f, k) :: rt_frames RTX (S, g5) /\ rt_live RTX Σ' = rt_live RTX (S, g5)
       /\ rt_sp0 RTX Σ' = rt_sp0 RTX (S, g5) /\ rt_vsh RTX Σ' = rt_vsh RTX (S, g5)
       /\ rt_credit RTX Σ' = rt_credit RTX (S, g5) - 1 /\ 0 < f /\ f mod 64 = 0 /\ f + fs_size k < USTACK_TOP
       /\ (forall mo, ARTM RTX (S, g5) mo -> ARTM RTX Σ' mo).
Proof.
  intros S g5 PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m k pos lo Pm c1
    HC HX Hk Hpos Hfree Hcr Hlen LOW LOR SPT FSOK FSL HLO Hc Hcont.
  pose proof HC as (HA & HI5 & FL5 & FF5 & OK5 & HH5 & BR5).
  assert (NFP : 0 < NF (Z.of_nat k)) by (unfold NF; apply Z.pow_pos_nonneg; lia).
  pose (j := (pos - fss_hint (fs_of S k)) mod NF (Z.of_nat k)).
  assert (Hj : 0 <= j < NF (Z.of_nat k)) by (apply Z.mod_pos_bound; exact NFP).
  assert (Ej : (fss_hint (fs_of S k) + j) mod NF (Z.of_nat k) = pos).
  { unfold j. rewrite Zplus_mod_idemp_r.
    replace (fss_hint (fs_of S k) + (pos - fss_hint (fs_of S k))) with pos by ring.
    apply Z.mod_small. exact Hpos. }
  assert (D : forall a n, 0 <= n -> cls5_cell (l_FSB (lay S)) a n ->
              disjoint_from (sm_W (Z.of_nat k) (l_FSB (lay S)) pos (bv_unsigned sp)) a n).
  { intros a n Hn HC5. apply (dsj_smW_cls5 k (l_FSB (lay S)) pos (bv_unsigned sp) lo a n Hk Hpos FSOK FSL HLO);
      [unfold RT_STACK in LOR; lia | exact Hn | exact HC5]. }
  pose proof (push_f S m k j HA Hk) as PF0. rewrite Ej in PF0.
  exists (fs_push S k (mkFs (fss_hint (fs_of S k) + j + 1) (upd (fss_flags (fs_of S k)) (Z.to_nat pos) 1))
            (frame_addr (l_FSB (lay S)) (Z.of_nat k) pos), g5),
         (frame_addr (l_FSB (lay S)) (Z.of_nat k) pos).
  split.
  - unfold ASTA. eapply AST_conseq; [exact Hc | |].
    + intros ms HP. destruct (Hcont ms HP) as (m' & RS & MU & WM & MI & ST & PH & PC & PF & WR & LAST & SH & FFr).
      pose proof (push_post S m m' k j (bv_unsigned sp) lo HA Hk Hj) as PP. rewrite Ej in PP.
      specialize (PP Hfree Hcr Hlen LOW ltac:(unfold RT_STACK in LOR; lia) ltac:(lia) MU WM PH PC PF WR LAST SH FFr).
      destruct PP as (PA & PR & PW1 & PW2).
      destruct (cls5_keep S (fs_push S k (mkFs (fss_hint (fs_of S k) + j + 1) (upd (fss_flags (fs_of S k)) (Z.to_nat pos) 1))
                                (frame_addr (l_FSB (lay S)) (Z.of_nat k) pos)) g5 m m' _ eq_refl FSOK D MU WM HI5 FL5 FF5 OK5 BR5)
        as (HI' & FL' & FF' & BR').
      pose proof (XI_keep S (fs_push S k (mkFs (fss_hint (fs_of S k) + j + 1) (upd (fss_flags (fs_of S k)) (Z.to_nat pos) 1))
                                (frame_addr (l_FSB (lay S)) (Z.of_nat k) pos)) g5 m m' k pos (bv_unsigned sp) lo
                    HA Hk Hpos FSOK FSL HLO ltac:(unfold RT_STACK in LOR; lia) MU WM eq_refl HX) as HX'.
      exists m'. split; [exact RS|]. split; [|split; [|split; [exact PW1| exact PW2]]].
      * split; [|split; [exact MI| split; [exact WM| exact ST]]].
        exact (conj (conj PA (conj HI' (conj FL' (conj FF' (conj OK5 (conj HH5 BR')))))) HX').
      * exact (rt_pres_app5 (live S) (frames S) S g5 (bv_unsigned sp) m m' _ PR MU FSOK D OK5).
    + intros mo HM. exact HM.
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    destruct PF0 as (PF1 & PF2 & PF3). split; [exact PF1|]. split; [exact PF2|].
    split; [exact PF3| intros mo HM; exact HM].
Qed.

Local Ltac smx_head k :=
  intros [S g5] PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
    FDO MST Hk -> Hlen Hcr ART0 MI0 CALL;
  intros T cf Hc Hkont;
  change (ART_C (S, g5) m /\ XI (S, g5) m) in ART0; destruct ART0 as (ARTC & HX); pose proof ARTC as (HA & _);
  change (1 <= credit S) in Hcr;
  assert (Hlen' : (length (frames S) < FRAMES_MAX)%nat)
    by (change (length (frames S ++ frames_B (S, g5)) < FRAMES_MAX)%nat in Hlen; rewrite length_app in Hlen; lia);
  pose proof CALL as (ST & LOW & LOR & SPT & SPA);
  change (rtA_sp0 S - STACK_WIN <= lo) in LOW.

Theorem rtx_stack_malloc_1V : stack_malloc_contractV RTX 1.
Proof.
  smx_head 1%nat.
  destruct (sm_pre S m 1%nat lo HA ltac:(lia) LOW) as (FC & FH & FL & OK & NB & HH & FF & TLS & (dtvbeg & Hdb & TGA) & TC & (tb & te & TT)
    & M2S & FSOK & HLO & FSL & HD & HDL & HX0 & HXL & HT & HTL).
  destruct FH as [H0 FH0].
  set (H := bv_unsigned (Z_to_bv 64 H0)).
  assert (FH : fs_hintv (l_FSB (lay S)) (Z.of_nat 1) m H)
    by (unfold fs_hintv, H; rewrite Z_to_bv_bv_unsigned; exact FH0).
  assert (HH' : 0 <= H < 2 ^ 64) by (exact (bv_unsigned_in_range 64 (Z_to_bv 64 H0))).
  assert (W1 : evt asegs (sm1_post ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (l_FSB (lay S)) H
                            (fss_flags (fs_of S 1)) lo m)
                 (entry_st ra sp gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                    F fc (e_stack_malloc 1) m)).
  { unfold entry_st.
    exact (stack_malloc_1_spec ra sp gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
      (l_FSB (lay S)) H (fss_flags (fs_of S 1)) (l_DTV (lay S)) dtvbeg (l_TCX (lay S)) (l_T (lay S)) lo tb te
      FC FH FL OK ltac:(lia) HH' FF TLS TGA TC TT M2S FSOK HLO FSL HD HDL Hdb HX0 HXL HT HTL ST
      ltac:(unfold RT_STACK in *; lia) ltac:(unfold USTACK_TOP in *; lia) MI0). }
  lazymatch type of W1 with evt asegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes asegs _ _ _ cf (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow S) _ _ _ (sm_mat_stable S PMc MST) W1') Hc).
  intros c1 Hc1. apply Hkont. unfold sm1_post in Hc1.
  apply AST_exI in Hc1 as (jn & Hc2).
  assert (PURE : (jn < Z.to_nat 8192)%nat /\ nth (Z.to_nat ((H + Z.of_nat jn) mod 8192)) (fss_flags (fs_of S 1)) 1 = 0).
  { destruct Hc2 as (_ & HP & _).
    destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hj & Hfree & _).
    split; assumption. }
  destruct PURE as (Hj & Hfree).
  apply (sm_finish_X S g5 PMc ra sp gp (Z_to_bv 64 0x5fa550) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m 1%nat ((H + Z.of_nat jn) mod 8192) lo _ c1
           ARTC HX ltac:(lia) ltac:(change (NF (Z.of_nat 1)) with 8192; apply Z.mod_pos_bound; lia) Hfree Hcr Hlen' LOW LOR SPT
           FSOK FSL HLO Hc2).
  intros ms HP.
  destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & junk1 & junk2 & -> & MU & WM & MI
    & ST' & _ & _ & PH & PC & PF & FR & SH & PFr).
  exists m'. split; [exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST'|]. split; [exists (H + Z.of_nat jn + 1); exact PH|]. split; [exact PC|]. split; [exact PF|].
  split; [exact (rw_cells_wrat m' _ _ _ FR (Z.le_refl _))|].
  split; [exact (rw_cells_last m' _ 24 junk1 sp 88 junk2 _ (fsz (Z.of_nat 1)) eq_refl FR)|].
  split; [exact (rw_cells_wrat m' _ _ _ SH (Z.le_refl _)) | exact PFr].
Qed.

Theorem rtx_stack_malloc_2V : stack_malloc_contractV RTX 2.
Proof.
  smx_head 2%nat.
  destruct (sm_pre S m 2%nat lo HA ltac:(lia) LOW) as (FC & FH & FL & OK & NB & HH & FF & TLS & (dtvbeg & Hdb & TGA) & TC & (tb & te & TT)
    & M2S & FSOK & HLO & FSL & HD & HDL & HX0 & HXL & HT & HTL).
  destruct FH as [H0 FH0].
  set (H := bv_unsigned (Z_to_bv 64 H0)).
  assert (FH : fs_hintv (l_FSB (lay S)) (Z.of_nat 2) m H)
    by (unfold fs_hintv, H; rewrite Z_to_bv_bv_unsigned; exact FH0).
  assert (HH' : 0 <= H < 2 ^ 64) by (exact (bv_unsigned_in_range 64 (Z_to_bv 64 H0))).
  assert (W1 : evt asegs (sm2_post ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (l_FSB (lay S)) H
                            (fss_flags (fs_of S 2)) lo m)
                 (entry_st ra sp gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                    F fc (e_stack_malloc 2) m)).
  { unfold entry_st.
    exact (stack_malloc_2_spec ra sp gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
      (l_FSB (lay S)) H (fss_flags (fs_of S 2)) (l_DTV (lay S)) dtvbeg (l_TCX (lay S)) (l_T (lay S)) lo tb te
      FC FH FL OK ltac:(lia) HH' FF TLS TGA TC TT M2S FSOK HLO FSL HD HDL Hdb HX0 HXL HT HTL ST
      ltac:(unfold RT_STACK in *; lia) ltac:(unfold USTACK_TOP in *; lia) MI0). }
  lazymatch type of W1 with evt asegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes asegs _ _ _ cf (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow S) _ _ _ (sm_mat_stable S PMc MST) W1') Hc).
  intros c1 Hc1. apply Hkont. unfold sm2_post in Hc1.
  apply AST_exI in Hc1 as (jn & Hc2).
  assert (PURE : (jn < 4096)%nat /\ nth (Z.to_nat ((H + Z.of_nat jn) mod 4096)) (fss_flags (fs_of S 2)) 1 = 0).
  { destruct Hc2 as (_ & HP & _).
    destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hj & Hfree & _).
    split; assumption. }
  destruct PURE as (Hj & Hfree).
  apply (sm_finish_X S g5 PMc ra sp gp (Z_to_bv 64 0x5fa550) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m 2%nat ((H + Z.of_nat jn) mod 4096) lo _ c1
           ARTC HX ltac:(lia) ltac:(change (NF (Z.of_nat 2)) with 4096; apply Z.mod_pos_bound; lia) Hfree Hcr Hlen' LOW LOR SPT
           FSOK FSL HLO Hc2).
  intros ms HP.
  destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & junk1 & junk2 & -> & MU & WM & MI
    & ST' & _ & _ & PH & PC & PF & FR & SH & PFr).
  exists m'. split; [exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST'|]. split; [exists (H + Z.of_nat jn + 1); exact PH|]. split; [exact PC|]. split; [exact PF|].
  split; [exact (rw_cells_wrat m' _ _ _ FR (Z.le_refl _))|].
  split; [exact (rw_cells_last m' _ 24 junk1 sp 216 junk2 _ (fsz (Z.of_nat 2)) eq_refl FR)|].
  split; [exact (rw_cells_wrat m' _ _ _ SH (Z.le_refl _)) | exact PFr].
Qed.

Theorem rtx_stack_malloc_0V : stack_malloc_contractV RTX 0.
Proof.
  smx_head 0%nat.
  destruct (sm_pre S m 0%nat lo HA ltac:(lia) LOW) as (FC & FH & FL & OK & NB & HH & FF & TLS & (dtvbeg & Hdb & TGA) & TC & (tb & te & TT)
    & M2S & FSOK & HLO & FSL & HD & HDL & HX0 & HXL & HT & HTL).
  destruct FH as [H0 FH0].
  set (H := bv_unsigned (Z_to_bv 64 H0)).
  assert (FH : fs_hintv (l_FSB (lay S)) (Z.of_nat 0) m H)
    by (unfold fs_hintv, H; rewrite Z_to_bv_bv_unsigned; exact FH0).
  assert (HH' : 0 <= H < 2 ^ 64) by (exact (bv_unsigned_in_range 64 (Z_to_bv 64 H0))).
  assert (W1 : evt asegs (sm0_post ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (l_FSB (lay S)) H
                            (fss_flags (fs_of S 0)) lo m)
                 (entry_st ra sp gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                    F fc (e_stack_malloc 0) m)).
  { unfold entry_st.
    exact (stack_malloc_0_spec ra sp gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
      (l_FSB (lay S)) H (fss_flags (fs_of S 0)) (l_DTV (lay S)) dtvbeg (l_TCX (lay S)) (l_T (lay S)) lo tb te
      FC FH FL OK ltac:(lia) HH' FF TLS TGA TC TT M2S FSOK HLO FSL HD HDL Hdb HX0 HXL HT HTL ST
      ltac:(unfold RT_STACK in *; lia) ltac:(unfold USTACK_TOP in *; lia) MI0). }
  lazymatch type of W1 with evt asegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes asegs _ _ _ cf (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow S) _ _ _ (sm_mat_stable S PMc MST) W1') Hc).
  intros c1 Hc1. apply Hkont. unfold sm0_post in Hc1.
  apply AST_exI in Hc1 as (jn & Hc2).
  assert (PURE : Z.of_nat jn < 16384 /\ nth (Z.to_nat ((H + Z.of_nat jn) mod 16384)) (fss_flags (fs_of S 0)) 1 = 0).
  { destruct Hc2 as (_ & HP & _).
    destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hj & Hfree & _).
    split; assumption. }
  destruct PURE as (Hj & Hfree).
  apply (sm_finish_X S g5 PMc ra sp gp (Z_to_bv 64 0x5fa550) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m 0%nat ((H + Z.of_nat jn) mod 16384) lo _ c1
           ARTC HX ltac:(lia) ltac:(change (NF (Z.of_nat 0)) with 16384; apply Z.mod_pos_bound; lia) Hfree Hcr Hlen' LOW LOR SPT
           FSOK FSL HLO Hc2).
  intros ms HP.
  destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & junk1 & junk2 & -> & MU & WM & MI
    & ST' & _ & _ & PH & PC & PF & FR & SH & PFr).
  exists m'. split; [exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST'|]. split; [exists (H + Z.of_nat jn + 1); exact PH|]. split; [exact PC|]. split; [exact PF|].
  split; [exact (rw_cells_wrat m' _ _ _ FR (Z.le_refl _))|].
  split; [exact (rw_cells_last m' _ 24 junk1 sp 24 junk2 _ (fsz (Z.of_nat 0)) eq_refl FR)|].
  split; [exact (rw_cells_wrat m' _ _ _ SH (Z.le_refl _)) | exact PFr].
Qed.

End SmX.

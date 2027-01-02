(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/RT_free_fsb2.v, from W5A md5                                  *)
(*             ,                   (FREE RTB lift, the enqueue's footprint).  NEW.
   The enqueue paths' write sets miss the whole fake-stack grant and its shadow (fsb_miss_pair), from geo_ok alone:
   - fsb_slot: a range inside a primary slot [p_abeg SB c i, + ClassSize c) of a listed slot i;
   - fsb_Wa: app_enq_g's Wa (RT_freeV, Section AppG);
   - fsb_W_E: the new-batch enqueue's W_E (RT_freeC). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.R_sizeclass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_glue_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rfkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_refillstmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_geo0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freeC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbmiss.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbgeo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.

(** a write set above the allocation ceiling (a stack window) keeps the box *)
Lemma fsb_stk_pair : forall Σ W zlo, geo_ok Σ -> l_ACEIL (lay Σ) <= zlo -> Forall (fun iv => zlo <= fst iv) W ->
  fsb_miss_pair (lay Σ) W.
Proof.
  intros Σ W zlo (LO & _) Hz HW. induction HW as [|[lo hi] W' H1 _ IH]; [exact (fsb_miss_pair_nil _)|].
  cbn [fst] in H1. exact (fsb_stack (lay Σ) LO lo hi W' ltac:(lia) IH).
Qed.

Lemma fsb_keep_stk : forall Σ W (m m' : word -> option byte) zlo, geo_ok Σ -> l_ACEIL (lay Σ) <= zlo -> munch W m m' ->
  Forall (fun iv => zlo <= fst iv) W -> fsb_keep (lay Σ) m m'.
Proof.
  intros Σ W m m' zlo HG Hz MU HW.
  exact (fsb_keep_munch (lay Σ) W m m' MU (fsb_miss_of_pair _ _ (fsb_stk_pair Σ W zlo HG Hz HW))).
Qed.

(** the enqueue frame's 64-byte push below usp - 2208 (miss_front_g's step) *)
Lemma fsb_keep_stkq : forall Σ usp (m m' : word -> option byte), rt_wf0 Σ -> l_ACEIL (lay Σ) + 0x10000 <= usp ->
  munch [(usp + -2208 - 64, usp + -2208)] m m' -> fsb_keep (lay Σ) m m'.
Proof.
  intros Σ usp m m' HW Hsp MU.
  exact (fsb_keep_stk Σ _ m m' (usp + -2208 - 64) (geo_of_wf0 Σ HW) ltac:(lia) MU
           ltac:(repeat constructor; cbn [fst]; lia)).
Qed.

Lemma fsb_slot : forall Σ c i st lo hi W, geo_ok Σ -> 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some st ->
  p_abeg (l_SB (lay Σ)) c i <= lo -> hi <= p_abeg (l_SB (lay Σ)) c i + ClassSize c ->
  fsb_miss_pair (lay Σ) W -> fsb_miss_pair (lay Σ) ((lo, hi) :: W).
Proof.
  intros Σ c i st lo hi W (LO & (RG & _) & _) Hc Hi Hlo Hhi FM.
  pose proof (RG c Hc) as (U1 & _ & U3 & _).
  assert (Hil : (i < length (r_st (pr Σ c)))%nat) by (apply nth_error_Some; rewrite Hi; discriminate).
  pose proof (prb_region (lay Σ) LO c ltac:(lia)) as (R1 & R2). unfold rb in R1, R2.
  pose proof (ClassSize_range c Hc) as (HS & _).
  set (S := ClassSize c) in *. set (len := Z.of_nat (length (r_st (pr Σ c)))) in *.
  assert (Hi1 : Z.of_nat i + 1 <= len) by (unfold len; lia).
  assert (HAB0 : l_SB (lay Σ) + c * 2 ^ 32 <= p_abeg (l_SB (lay Σ)) c i) by (unfold p_abeg; nia).
  assert (HAB1 : p_abeg (l_SB (lay Σ)) c i + S <= l_SB (lay Σ) + c * 2 ^ 32 + kUserCap)
    by (unfold p_abeg, S, len in *; unfold kUserCap in *; nia).
  unfold kUserCap in HAB1.
  apply (fsb_prb (lay Σ) LO); [lia| lia| exact FM].
Qed.

Lemma fsb_Wa : forall Σ j0 usp, geo_ok Σ -> nth_error (r_st (pr Σ 24)) j0 = Some CkBatch ->
  l_ACEIL (lay Σ) + 0x10000 <= usp ->
  fsb_miss_pair (lay Σ) [(l_T (lay Σ) + 80, l_T (lay Σ) + 112);
                         (p_abeg (l_SB (lay Σ)) 24 j0, p_abeg (l_SB (lay Σ)) 24 j0 + 8192); (usp - 2400, usp)].
Proof.
  intros Σ j0 usp HG Hj0 Hsp. pose proof HG as (LO & _).
  assert (CS : ClassSize 24 = 8192) by reflexivity.
  apply (fsb_T (lay Σ) LO); [lia| lia|].
  apply (fsb_slot Σ 24 j0 CkBatch); [exact HG| lia| exact Hj0| lia| rewrite CS; lia|].
  apply (fsb_stack (lay Σ) LO); [lia|].
  exact (fsb_miss_pair_nil _).
Qed.

Lemma fsb_W_E : forall Σ j0 jB st0 stB usp, geo_ok Σ -> nth_error (r_st (pr Σ 24)) j0 = Some st0 ->
  nth_error (r_st (pr Σ 24)) jB = Some stB -> l_ACEIL (lay Σ) + 0x10000 <= usp ->
  fsb_miss_pair (lay Σ) (W_E (l_T (lay Σ)) (p_abeg (l_SB (lay Σ)) 24 j0) (p_abeg (l_SB (lay Σ)) 24 jB) usp).
Proof.
  intros Σ j0 jB st0 stB usp HG Hj0 HjB Hsp. pose proof HG as (LO & _).
  assert (CS : ClassSize 24 = 8192) by reflexivity.
  unfold W_E.
  apply (fsb_T (lay Σ) LO); [lia| lia|].
  apply (fsb_T (lay Σ) LO); [lia| lia|].
  apply (fsb_T (lay Σ) LO); [lia| lia|].
  apply (fsb_slot Σ 24 j0 st0); [exact HG| lia| exact Hj0| lia| rewrite CS; lia|].
  apply (fsb_slot Σ 24 jB stB); [exact HG| lia| exact HjB| lia| rewrite CS; lia|].
  apply (fsb_stack (lay Σ) LO); [lia|].
  exact (fsb_miss_pair_nil _).
Qed.

(** RT_freeY's ca_last, restated here (RT_freeY sits downstream of the enqueue files) *)
Lemma ca_last_fsb : forall (Σ : rtsA) cal a, rt_wf0 Σ -> ca Σ 24 = cal ++ [a] ->
  exists jB : nat, a = Z.of_nat jB /\ nth_error (r_st (pr Σ 24)) jB = Some CkIdle.
Proof.
  intros Σ cal a HW Hca.
  destruct HW as (_ & (_ & _ & HC & _) & _).
  destruct (HC 24 ltac:(lia)) as (_ & _ & HF).
  rewrite Hca in HF. rewrite Forall_app in HF. destruct HF as (_ & HF).
  inversion HF as [|x l (H1 & H2) _]; subst.
  exists (Z.to_nat a). rewrite Z2Nat.id by lia. split; [reflexivity | exact H2].
Qed.

(** new_enq_g's W (RT_freeW, Section NewE): jB is the class cache's last entry *)
Lemma fsb_W_E_ca : forall Σ cal j0 jB st0 usp, rt_wf0 Σ -> ca Σ 24 = cal ++ [Z.of_nat jB] ->
  nth_error (r_st (pr Σ 24)) j0 = Some st0 -> l_ACEIL (lay Σ) + 0x10000 <= usp ->
  fsb_miss_pair (lay Σ) (W_E (l_T (lay Σ)) (p_abeg (l_SB (lay Σ)) 24 j0) (p_abeg (l_SB (lay Σ)) 24 jB) usp).
Proof.
  intros Σ cal j0 jB st0 usp HW HCA Hj0 Hsp.
  destruct (ca_last_fsb Σ cal (Z.of_nat jB) HW HCA) as (jB' & E & HjB).
  apply Nat2Z.inj in E. subst jB'.
  exact (fsb_W_E Σ j0 jB st0 CkIdle usp (geo_of_wf0 Σ HW) Hj0 HjB Hsp).
Qed.

(** miss_enq_g (RT_freeX, Section MissG): the refill's class window W_R below the enqueue frame *)
Lemma fsb_W_R24 : forall Σ k usp, rt_wf0 Σ -> l_ACEIL (lay Σ) + 0x10000 <= usp ->
  fsb_miss_pair (lay Σ) (W_R (l_T (lay Σ)) (l_SB (lay Σ)) 24 (ClassSize 24 * Z.of_nat k) (usp + -2208 + -64)).
Proof.
  intros Σ k usp (LO & _) Hsp. pose proof (ClassSize_range 24 ltac:(lia)) as (HS & _).
  apply (fsb_W_R (lay Σ) LO); [lia| nia| lia].
Qed.

(** the enqueue's batch store (qcache, the class cache word, the alloc stat, the two batches, the 64-byte push) *)
Lemma fsb_W7_gen : forall Σ j0 jB st0 stB usp, geo_ok Σ -> nth_error (r_st (pr Σ 24)) j0 = Some st0 ->
  nth_error (r_st (pr Σ 24)) jB = Some stB -> l_ACEIL (lay Σ) + 0x10000 <= usp ->
  fsb_miss_pair (lay Σ)
    [(qcacheT (l_T (lay Σ)), qcacheT (l_T (lay Σ)) + 32); (pc_addr (l_T (lay Σ)) 24, pc_addr (l_T (lay Σ)) 24 + 4);
     (cstat_alloc (l_T (lay Σ)), cstat_alloc (l_T (lay Σ)) + 8);
     (p_abeg (l_SB (lay Σ)) 24 j0, p_abeg (l_SB (lay Σ)) 24 j0 + 8192);
     (p_abeg (l_SB (lay Σ)) 24 jB, p_abeg (l_SB (lay Σ)) 24 jB + 8192); (usp + -2208 - 64, usp + -2208)].
Proof.
  intros Σ j0 jB st0 stB usp HG Hj0 HjB Hsp. pose proof HG as (LO & _).
  assert (CS : ClassSize 24 = 8192) by reflexivity.
  unfold qcacheT, pc_addr, cstat_alloc.
  apply (fsb_T (lay Σ) LO); [lia| lia|].
  apply (fsb_T (lay Σ) LO); [lia| lia|].
  apply (fsb_T (lay Σ) LO); [lia| lia|].
  apply (fsb_slot Σ 24 j0 st0); [exact HG| lia| exact Hj0| lia| rewrite CS; lia|].
  apply (fsb_slot Σ 24 jB stB); [exact HG| lia| exact HjB| lia| rewrite CS; lia|].
  apply (fsb_stack (lay Σ) LO); [lia|].
  exact (fsb_miss_pair_nil _).
Qed.

(** new_enq_g's step (RT_freeW, Section NewE): jB is the class cache's last entry *)
Lemma fsb_W7_ca : forall Σ cal j0 jB st0 usp, rt_wf0 Σ -> ca Σ 24 = cal ++ [Z.of_nat jB] ->
  nth_error (r_st (pr Σ 24)) j0 = Some st0 -> l_ACEIL (lay Σ) + 0x10000 <= usp ->
  fsb_miss_pair (lay Σ)
    [(qcacheT (l_T (lay Σ)), qcacheT (l_T (lay Σ)) + 32); (pc_addr (l_T (lay Σ)) 24, pc_addr (l_T (lay Σ)) 24 + 4);
     (cstat_alloc (l_T (lay Σ)), cstat_alloc (l_T (lay Σ)) + 8);
     (p_abeg (l_SB (lay Σ)) 24 j0, p_abeg (l_SB (lay Σ)) 24 j0 + 8192);
     (p_abeg (l_SB (lay Σ)) 24 jB, p_abeg (l_SB (lay Σ)) 24 jB + 8192); (usp + -2208 - 64, usp + -2208)].
Proof.
  intros Σ cal j0 jB st0 usp HW HCA Hj0 Hsp.
  destruct (ca_last_fsb Σ cal (Z.of_nat jB) HW HCA) as (jB' & E & HjB).
  apply Nat2Z.inj in E. subst jB'.
  exact (fsb_W7_gen Σ j0 jB st0 CkIdle usp (geo_of_wf0 Σ HW) Hj0 HjB Hsp).
Qed.

(** miss_enq_g's last step (the batch store after the refill), over the refilled state's slots *)
Lemma fsb_W7 : forall Σ1 j0 jB st0 usp, rt_wf0 (refillΣ Σ1 24) -> refill_ca (pr Σ1 24) 24 = [Z.of_nat jB] ->
  nth_error (r_st (pr (refillΣ Σ1 24) 24)) j0 = Some st0 -> l_ACEIL (lay Σ1) + 0x10000 <= usp ->
  fsb_miss_pair (lay Σ1)
    [(qcacheT (l_T (lay Σ1)), qcacheT (l_T (lay Σ1)) + 32); (pc_addr (l_T (lay Σ1)) 24, pc_addr (l_T (lay Σ1)) 24 + 4);
     (cstat_alloc (l_T (lay Σ1)), cstat_alloc (l_T (lay Σ1)) + 8);
     (p_abeg (l_SB (lay Σ1)) 24 j0, p_abeg (l_SB (lay Σ1)) 24 j0 + 8192);
     (p_abeg (l_SB (lay Σ1)) 24 jB, p_abeg (l_SB (lay Σ1)) 24 jB + 8192); (usp + -2208 - 64, usp + -2208)].
Proof.
  intros Σ1 j0 jB st0 usp HWB HjB Hj0 Hsp.
  assert (HC : ca (refillΣ Σ1 24) 24 = [] ++ [Z.of_nat jB]) by exact HjB.
  destruct (ca_last_fsb (refillΣ Σ1 24) [] (Z.of_nat jB) HWB HC) as (jB' & E & HjBi).
  apply Nat2Z.inj in E. subst jB'.
  pose proof (geo_of_wf0 _ HWB) as HG. pose proof HG as (LO & _).
  change (lay (refillΣ Σ1 24)) with (lay Σ1) in *.
  assert (CS : ClassSize 24 = 8192) by reflexivity.
  unfold qcacheT, pc_addr, cstat_alloc.
  apply (fsb_T (lay Σ1) LO); [lia| lia|].
  apply (fsb_T (lay Σ1) LO); [lia| lia|].
  apply (fsb_T (lay Σ1) LO); [lia| lia|].
  apply (fsb_slot (refillΣ Σ1 24) 24 j0 st0); [exact HG| lia| exact Hj0| cbn [lay refillΣ]; lia| cbn [lay refillΣ]; rewrite CS; lia|].
  apply (fsb_slot (refillΣ Σ1 24) 24 jB CkIdle); [exact HG| lia| exact HjBi| cbn [lay refillΣ]; lia| cbn [lay refillΣ]; rewrite CS; lia|].
  apply (fsb_stack (lay Σ1) LO); [lia|].
  exact (fsb_miss_pair_nil _).
Qed.

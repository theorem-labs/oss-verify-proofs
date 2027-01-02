(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require Segs6a Callee6a CalleeSF6a AsanSetShF6a FrameA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_entryA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.



Definition RETIRED_MAGIC : Z := 1172321806.                           

 
Lemma outside_decA : forall W x, outside W x \/ exists lo hi, In (lo, hi) W /\ lo <= x < hi.
Proof.
  induction W as [|[lo hi] W IH]; intros x; cbn [outside]; [left; exact I|].
  destruct (IH x) as [O|(l & h & IN & R)].
  - destruct (Z.lt_ge_cases x lo); [left; split; [lia| exact O]|].
    destruct (Z.lt_ge_cases x hi); [right; exists lo, hi; split; [left; reflexivity| lia]| left; split; [lia| exact O]].
  - right. exists l, h. split; [right; exact IN| exact R].
Qed.

 
Lemma rw_cells_agreeA : forall (m m' : word -> option byte) A cs, rw_cells psegs m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (Mem.wa a) = m (Mem.wa a)) -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs [[Hwf (H0 & H1 & HB)] HW] EQ. pose proof (cells_bytes_length cs Hwf) as CL.
  split; [split; [exact Hwf|]|].
  - split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold mrd.
    rewrite EQ by (rewrite CL in Hi; lia). reflexivity.
  - destruct HW as (W0 & W1 & WW). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    assert (E : m' (Mem.wa (A + i)) = m (Mem.wa (A + i))) by (apply EQ; lia).
    specialize (WW i Hi). unfold wview in *. rewrite E. exact WW.
Qed.

 
Lemma cells_someA : forall (m : word -> option byte) A cs, rw_cells psegs m A cs -> AddrA.img_hi <= A ->
  forall x : word, A <= bv_unsigned x < A + Z.of_nat (cells_size cs) -> m x <> None.
Proof.
  intros m A cs [[Hwf (H0 & H1 & HB)] _] HA x Hx. pose proof (cells_bytes_length cs Hwf) as CL.
  pose proof (bv_unsigned_in_range 64 x) as XR.
  set (i := Z.to_nat (bv_unsigned x - A)).
  assert (Hi : (i < length (cells_bytes cs))%nat) by (subst i; rewrite CL; lia).
  pose proof (HB i Hi) as E.
  assert (Ex : Mem.wa (A + Z.of_nat i) = x).
  { apply bv_eq. rewrite Mem.wa_unsigned by (subst i; lia). subst i. rewrite Z2Nat.id by lia. lia. }
  rewrite Ex in E. rewrite ref_mrd_overlay in E by lia.
  destruct (nth_error (cells_bytes cs) i) eqn:EN; [| apply nth_error_None in EN; lia].
  rewrite E. discriminate.
Qed.

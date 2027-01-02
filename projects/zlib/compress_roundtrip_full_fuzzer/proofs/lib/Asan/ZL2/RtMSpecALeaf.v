(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtMSpecALeaf — the leaf-reachability       for A1 (          s2.2,        s4): a concrete GRANTED run of
      the ASan model's malloc(16) through one primary refill (the read-write MAP_FIXED user map) to an [Ok] leaf, at an
      lps start model.  The planted positive for "the model is not empty past a refill" (D1 made every granted
      refill end Unr before a1spec-r5b).                ,              NEW.  No axioms.

    - [leaf_mo0 inp]: lps's [init_model] with nothing mapped, the stack at 0x3fffffff0000, any process input.
    - [leaf_step]: lps answers the refill's map NMmap 0x10000000         PROT_READ|WRITE MAP_FIXED|PRIVATE|ANON with
      its success (return the address, zero-fill the range) under A4's granted relation [nstep_ok], and the map is
      then live.
    - [asan_leaf_refill]: the picks [1; 0; 0; 0; 0] (the user map only) then [0] give a granted path of
      [a_malloc_k 16] with no event, ending [Ok], whose end model holds that one map.
    r1 (          ): the refill maps inside the primary space, so the       runs at a concrete reservation
    instance [leaf_res] with the space at 0x10000000; the zero page pick is that address, the zero length pick one
    map unit, the same map as r0. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMSpec Asan.ZL2.RtPairA
  Asan.ZL2.RtMSpecA.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Local Open Scope Z_scope.

Section Leaf.
Context {CE__ : Ceiling}.
Local Notation St := Prog.PState.

Definition leaf_mo0 (inp : ProcInput) : Model :=
  init_model [] (Z_to_bv 64 0x10000) (Z_to_bv 64 0x200000000) (Z_to_bv 64 0x3fffffff0000) 0x40000000 inp.

Definition LEAF_A : Z := 0x10000000.
Definition LEAF_L : Z := 0x40000.

(** r1 (          ): the leaf's reservations, a concrete instance with the primary space at LEAF_A *)
Definition LEAF_PAB : Z := 0x20000000.
Lemma leaf_rb_rng : 0 < LEAF_A /\ LEAF_A + A_RSZ <= 2 ^ 47.
Proof. unfold LEAF_A, A_RSZ. lia. Qed.
Lemma leaf_pab_rng : 0 < LEAF_PAB /\ LEAF_PAB + A_PABSZ <= 2 ^ 47.
Proof. unfold LEAF_PAB, A_PABSZ. lia. Qed.
#[local] Instance leaf_res : AsanRes := mkAsanRes LEAF_A LEAF_PAB eq_refl leaf_rb_rng eq_refl leaf_pab_rng.

(** lps's success answer of the read-write MAP_FIXED map: return the address, zero-fill the range *)
Definition leaf_rsp : resp :=
  LinuxProcessSemantics.LinuxProcessSem.State.mkEffectU (Z_to_bv 64 LEAF_A) []
    [(Z_to_bv 64 LEAF_A, Z_to_bv 64 LEAF_L)] [] [] [].

Lemma leaf_step : forall inp, exists mo1,
  nstep_ok (NMmap LEAF_A LEAF_L A_PROT A_FIXED) (leaf_mo0 inp) leaf_rsp mo1 []
  /\ vm_maps (m_vmmaps mo1) = [(Z_to_bv 64 LEAF_A, Z_to_bv 64 LEAF_L)].
Proof.
  intros inp.
  let v := eval vm_compute in
    (check_mmap (Z_to_bv 64 LEAF_A) (Z_to_bv 64 LEAF_L) (Z_to_bv 64 A_PROT) (Z_to_bv 64 A_FIXED)
       (Z_to_bv 64 (-1)) (Z_to_bv 64 0) leaf_rsp (leaf_mo0 inp)) in
  match v with CheckOk ?m _ => exists m end.
  split; [split|].
  - cbn [nstep_rt]. refine (proj2 (nstep_mmap_iff LEAF_A LEAF_L A_PROT A_FIXED _ _ _ _ _) _); [reflexivity|].
    split.
    + vm_compute. reflexivity.
    + intros (_ & Hr & _). vm_compute in Hr. discriminate Hr.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

Lemma tpath_mbind_intro : forall {A B} (m : Monad.M St A) (k : A -> Monad.M St B) s mo a s1 mo1 r mo2,
  tpath nstep_ok (m s) mo [] (Ok (a, s1)) mo1 -> tpath nstep_ok (k a s1) mo1 [] r mo2 ->
  tpath nstep_ok (Monad.mbind m k s) mo [] r mo2.
Proof.
  intros A B m k s mo a s1 mo1 r mo2 H1 H2. unfold Monad.mbind. apply tpath_ebind. right.
  exists [], (a, s1), mo1, []. split; [exact H1|]. split; [exact H2| reflexivity].
Qed.

Lemma tpath_pick_intro : forall (n : Z) s mo bs, Monad.fit n bs = bs ->
  tpath nstep_ok (@Monad.mpick St n s) mo [] (Ok (bs, s)) mo.
Proof.
  intros n s mo bs E. unfold Monad.mpick. cbn [tpath]. exists bs. rewrite E. repeat split.
Qed.

Lemma tpath_ret_intro : forall {A} (a : A) (s : St) mo, tpath nstep_ok (@Monad.mret St A a s) mo [] (Ok (a, s)) mo.
Proof. intros A a s mo. unfold Monad.mret. cbn [tpath]. repeat split. Qed.

Lemma leaf_fixed : forall inp s, exists mo1,
  tpath nstep_ok (a_rmap 0 0 s) (leaf_mo0 inp) [] (Ok (tt, s)) mo1
  /\ vm_maps (m_vmmaps mo1) = [(Z_to_bv 64 LEAF_A, Z_to_bv 64 LEAF_L)].
Proof.
  intros inp s. destruct (leaf_step inp) as (mo1 & Hs & Hm). exists mo1. split; [| exact Hm].
  change (a_rmap 0 0) with (a_fixed LEAF_A LEAF_L).
  unfold a_fixed. apply tpath_mbind_intro with (a := Prog.FxDone) (s1 := s) (mo1 := mo1).
  - unfold Monad.msys. apply tpath_enode. exists leaf_rsp. split; [exact Hs| vm_compute; reflexivity].
  - cbv beta iota. apply tpath_ret_intro.
Qed.

Ltac odd_now :=
  repeat match goal with |- context [Z.odd ?x] =>
    let v := eval vm_compute in (Z.odd x) in change (Z.odd x) with v end;
  cbv beta iota.

Lemma leaf_refill : forall inp s, exists mo1,
  tpath nstep_ok (a_refill s) (leaf_mo0 inp) [] (Ok (tt, s)) mo1
  /\ vm_maps (m_vmmaps mo1) = [(Z_to_bv 64 LEAF_A, Z_to_bv 64 LEAF_L)].
Proof.
  intros inp s. destruct (leaf_fixed inp s) as (mo1 & Hf & Hm). exists mo1. split; [| exact Hm].
  unfold a_refill.
  apply tpath_mbind_intro with (a := [1; 0; 0; 0; 0]) (s1 := s) (mo1 := leaf_mo0 inp);
    [apply tpath_pick_intro; reflexivity|].
  cbv beta. cbn [nth]. odd_now.
  apply tpath_mbind_intro with (a := tt) (s1 := s) (mo1 := mo1); [exact Hf|].
  cbv beta. apply tpath_ret_intro.
Qed.

(** THE        a granted run of malloc(16) through a primary refill to an Ok leaf *)
Theorem asan_leaf_refill : forall inp s, exists p mo1,
  tpath nstep_ok (a_malloc_k 16 s) (leaf_mo0 inp) [] (Ok (p, s)) mo1
  /\ vm_maps (m_vmmaps mo1) = [(Z_to_bv 64 LEAF_A, Z_to_bv 64 LEAF_L)].
Proof.
  intros inp s. destruct (leaf_refill inp s) as (mo1 & Hr & Hm). exists (a_fit_user 0), mo1. split; [| exact Hm].
  unfold a_malloc_k. change (a_from_primary 16) with true. cbv beta iota.
  apply tpath_mbind_intro with (a := tt) (s1 := s) (mo1 := mo1); [exact Hr|].
  cbv beta. apply tpath_mbind_intro with (a := [0]) (s1 := s) (mo1 := mo1); [apply tpath_pick_intro; reflexivity|].
  cbv beta. apply tpath_ret_intro.
Qed.
End Leaf.

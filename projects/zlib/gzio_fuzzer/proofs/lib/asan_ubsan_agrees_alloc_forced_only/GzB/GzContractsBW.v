(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzWrite GzClose GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMAW.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section ContractsAW.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.

Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation owned := (GzContracts.owned dblocks iblocks).

(** [call_contract_A]'s text, refined by [implMAWk (kf cf)]. *)
Definition call_contract_AW {A : Type} (kf : config -> nat) (pc stk : Z) (fk : nat) (cr : Z) (lv : nat)
    (O : list (ptr * Z)) (act : @M St A) (X K : list (Z * Z)) (O' : A -> list (ptr * Z))
    (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (Bs : Cl -> St -> mem -> word -> list (Z * Z))
    (R : A -> St -> mem -> word -> Prop) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z)
         (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  envA Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) (Bs c s m sp) ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk <= FRAMES_MAX)%nat -> cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc pc m)) cf ->
  implMAWk bsegs nstep obsF (kf cf) act s
    (fun r s' cf' => exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (fun ms' => gz_post bsegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       c s m lo X K O' R r s' ms'
                     /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr <= rt_credit RT Σ' /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r))
    cf.

(** [call_contract_Ar]'s text (the refund [rf]), refined by [implMAWk (kf cf)]. *)
Definition call_contract_ArW {A : Type} (kf : config -> nat) (pc stk : Z) (fk : nat) (cr : Z) (rf : A -> Z)
    (lv : nat) (O : list (ptr * Z)) (act : @M St A) (X K : list (Z * Z)) (O' : A -> list (ptr * Z))
    (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (Bs : Cl -> St -> mem -> word -> list (Z * Z))
    (R : A -> St -> mem -> word -> Prop) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z)
         (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  envA Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) (Bs c s m sp) ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk <= FRAMES_MAX)%nat -> cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc pc m)) cf ->
  implMAWk bsegs nstep obsF (kf cf) act s
    (fun r s' cf' => exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (fun ms' => gz_post bsegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       c s m lo X K O' R r s' ms'
                     /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr + rf r <= rt_credit RT Σ'
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r))
    cf.

Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.

(** [gz_contract_A]'s text, at [call_contract_AW]. *)
Definition gz_contract_AW {A : Type} (kf : config -> nat) (fn : gz_fn) (f : option G) (act : @M St A)
    (X : list (Z * Z)) (hd : A -> option G)
    (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (Bs : Cl -> St -> mem -> word -> list (Z * Z))
    (R : A -> St -> mem -> word -> Prop) : Prop :=
  call_contract_AW kf (pc_of fn) (stack_of fn) (fk_of fn) (cr_of fn) (lv_of fn) (owned f) act X []
    (fun r => owned (hd r)) pre Bs R.

(** [gz_contract_Ac]'s text (the credit as an argument), at [call_contract_AW]. *)
Definition gz_contract_AcW {A : Type} (kf : config -> nat) (fn : gz_fn) (cr : Z) (f : option G) (act : @M St A)
    (X : list (Z * Z)) (hd : A -> option G)
    (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (Bs : Cl -> St -> mem -> word -> list (Z * Z))
    (R : A -> St -> mem -> word -> Prop) : Prop :=
  call_contract_AW kf (pc_of fn) (stack_of fn) (fk_of fn) cr (lv_of fn) (owned f) act X [] (fun r => owned (hd r))
    pre Bs R.

(** [gz_contract_Acr]'s text (the credit and the refund as arguments), at [call_contract_ArW]. *)
Definition gz_contract_AcrW {A : Type} (kf : config -> nat) (fn : gz_fn) (cr : Z) (rf : A -> Z) (f : option G)
    (act : @M St A) (X : list (Z * Z)) (hd : A -> option G)
    (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (Bs : Cl -> St -> mem -> word -> list (Z * Z))
    (R : A -> St -> mem -> word -> Prop) : Prop :=
  call_contract_ArW kf (pc_of fn) (stack_of fn) (fk_of fn) cr rf (lv_of fn) (owned f) act X []
    (fun r => owned (hd r)) pre Bs R.

End ContractsAW.

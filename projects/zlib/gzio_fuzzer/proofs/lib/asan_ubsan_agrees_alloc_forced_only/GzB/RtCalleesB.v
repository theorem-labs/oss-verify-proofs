(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require WalkB.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section RtCallees.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr DS IS.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
(** The callees' entries on the ASan image (the interceptor trampolines) and their stack budgets. *)
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.

Local Notation env_A := (env_A addr env cl_live cl_frames RT).

(** [call_contract_A] with the unwind premise first. *)
Definition call_contract_Au {A : Type} (pc stk : Z) (fk : nat) (cr : Z) (lv : nat) (O : list (ptr * Z))
    (act : @M St A) (X K : list (Z * Z)) (O' : A -> list (ptr * Z))
    (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (Bs : Cl -> St -> mem -> word -> list (Z * Z))
    (R : A -> St -> mem -> word -> Prop) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z)
         (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  unwind_ch m ra s0 sp ->
  env_A Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) (Bs c s m sp) ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk <= FRAMES_MAX)%nat -> cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc pc m)) cf ->
  implMA bsegs node nstep obsF act s
    (fun r s' cf' => exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (fun ms' => gz_post bsegs (env_A Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       c s m lo X K O' R r s' ms'
                     /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr <= rt_credit RT Σ' /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r))
    cf.

(** free(p) of a block the gz layer owns; it owns the rest ([GzCallees.free_spec]'s text). *)
Definition free_specA : Prop :=
  forall (O1 O2 : list (ptr * Z)) (p : ptr) (n : Z),
  call_contract_Au (cpc_of CFree) (cstack_of CFree) 0 0 0 (O1 ++ (p, n) :: O2) (gfree gops (Some p)) []
    (fp_of addr (O1 ++ O2)) (fun _ => O1 ++ O2)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = wz (addr p))
    (fun _ _ _ _ => [])
    (fun _ _ _ _ => True).

(** free(NULL) ([GzCallees.free_null_spec]'s text). *)
Definition free_null_specA : Prop :=
  forall (O : list (ptr * Z)),
  call_contract_Au (cpc_of CFree) (cstack_of CFree) 0 0 0 O (gfree gops None) [] (fp_of addr O)
    (fun _ => O) (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = wz 0)
    (fun _ _ _ _ => [])
    (fun _ _ _ _ => True).

Definition malloc_specA : Prop :=
  forall (O : list (ptr * Z)) (n : Z), 0 < n <= 65536 -> (length O <= 10)%nat ->
  call_contract_Au (cpc_of CMalloc) (cstack_of CMalloc) 0 (mcost n) 1 O (gmalloc gops n) [] (fp_of addr O)
    (fun r => match r with Some p => (p, n) :: O | None => O end)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = wz n)
    (fun _ _ _ _ => [])
    (fun r _ m' a0' =>
       exists p, r = Some p /\ a0' = wz (addr p) /\ 0 < addr p /\ addr p + n < 2 ^ 63 /\ wr_at bsegs m' (addr p) n
       /\ (exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at bsegs m' (addr p) bs)
       /\ Forall (fun iv => addr p + n <= fst iv \/ snd iv <= addr p) (fp_of addr O)).

(** The model learns a fresh block's n bytes ([GzCallees.gfresh_spec] under implMA): any n bytes answer the pick,
    with no step and no change of state; a walk picks the bytes the machine's memory holds. *)
Definition gfresh_specA : Prop :=
  forall (p : ptr) (n : Z) (s : St) (Q : list Z -> St -> config -> Prop) (cf : config) (bs : list Z),
  zlen bs = n -> Forall (fun b => 0 <= b < 256) bs -> Q bs s cf ->
  implMA bsegs node nstep obsF (gfresh gops p n) s Q cf.

End RtCallees.

Section CallAu.
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Context {St ptr Cl : Type}.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable addr : ptr -> Z.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).

(** A runtime callee by its [call_contract_Au], then the rest of the model action. *)
Lemma implMA_callAu : forall {A B : Type} (act : @M St A) (k : A -> @M St B) s Q pc stk fk cr lv O X K O' pre Bs R
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  call_contract_Au addr env frame cl_live cl_frames RT nstep pc stk fk cr lv O act X K O' pre Bs R ->
  unwind_ch m ra s0 sp ->
  env_A addr env cl_live cl_frames RT Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) (Bs c s m sp) ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk <= FRAMES_MAX)%nat -> cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc pc m)) cf ->
  (forall r s' cf', (exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8
                       s9 s10 s11 c s m lo X K O' R r s' ms'
                     /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr <= rt_credit RT Σ' /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r)) ->
     implMA bsegs node nstep obsF (k r) s' Q cf') ->
  implMA bsegs node nstep obsF (mbind act k) s Q cf.
Proof.
  intros A B act k s Q pc stk fk cr lv O X K O' pre Bs R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c lo Σ PMc cf HC Huw He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil
         Hfk Hcr Hlv HA Hk.
  eapply implMA_bind.
  all: first [ exact WalkB.obsF_sym' | exact WalkB.obsF_trans' | exact Hnobs
             | exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                         t3 t4 t5 t6 F fc m c s lo Σ PMc cf Huw He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr
                         Hlv HA)
             | exact Hk ].
Qed.

End CallAu.

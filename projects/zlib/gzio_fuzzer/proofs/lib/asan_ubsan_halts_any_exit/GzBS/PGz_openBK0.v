(* SPDX-License-Identifier: MIT *)
(** * GzBS.PGz_openBK0 — word-form call steps for gz_open on gzio's ASan image

    GzA/ImplMAW's pieces ([implMAWk k]: exactly [k] refusal bits) at gz_open's callees, as GzAH/HarnessWI's
    [implMAW_callA0] / [implMAW_callAW] are for a whole call:
    - [wk_bind0] / [wk_bindr]: a 0-bit piece then a [j]-bit one; a [k]-bit piece then a 0-bit one;
    - [implMA_keep]: an implMA stretch whose model paths keep [obsF] also keeps it from its entry config to every
      config it ends in (gz_open's two mallocs before its open: the open's bit is read at the entry's model);
    - [wk_callAu0] / [wk_callAu0k]: a runtime callee ([RtCalleesB.call_contract_Au]) whose action reads no bit, then a
      [j]-bit rest (the [k] variant carries [obsF] from the call's config);
    - [wk_callA0] / [wk_callA0k]: the same for a [call_contract_A] callee;
    - [wk_callAW]: a callee by its word-form [call_contract_AW kf], then a 0-bit rest. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB RtCalleesB. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import RzCPSI WPathA ImplMAW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsBW.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Lemma wk_obsF_fdfs : forall mo1 mo2, obsF mo1 mo2 -> m_fds mo1 = m_fds mo2 /\ m_fs mo1 = m_fs mo2.
Proof. intros mo1 mo2 H. exact H. Qed.

Lemma wk_obsF_refl : forall mo, obsF mo mo.
Proof. intros mo. split; reflexivity. Qed.

Section WK.
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Context {St ptr Cl : Type}.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable addr : ptr -> Z.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).

Local Notation implMAWk := (ImplMAW.implMAWk bsegs nstep obsF).

Local Ltac obs_laws := first [ exact wk_obsF_refl | exact obsF_sym' | exact obsF_trans' | exact Hnobs
                             | exact wk_obsF_fdfs ].

Lemma wk_bind0 : forall j {A B} (x : @M St A) (f : A -> @M St B) s (Q1 : A -> St -> config -> Prop)
    (Q : B -> St -> config -> Prop) c,
  implMAWk 0 x s Q1 c -> (forall a s' c', Q1 a s' c' -> implMAWk j (f a) s' Q c') -> implMAWk j (mbind x f) s Q c.
Proof.
  intros j A B x f s Q1 Q c Hx Hf. change j with (0 + j)%nat.
  exact (ImplMAW.implMAWk_bind bsegs nstep obsF obsF_sym' obsF_trans' Hnobs wk_obsF_fdfs 0 j x f s Q1 Q c Hx Hf).
Qed.

Lemma wk_bindr : forall k {A B} (x : @M St A) (f : A -> @M St B) s (Q1 : A -> St -> config -> Prop)
    (Q : B -> St -> config -> Prop) c,
  implMAWk k x s Q1 c -> (forall a s' c', Q1 a s' c' -> implMAWk 0 (f a) s' Q c') -> implMAWk k (mbind x f) s Q c.
Proof.
  intros k A B x f s Q1 Q c Hx Hf. rewrite <- (Nat.add_0_r k).
  exact (ImplMAW.implMAWk_bind bsegs nstep obsF obsF_sym' obsF_trans' Hnobs wk_obsF_fdfs k 0 x f s Q1 Q c Hx Hf).
Qed.

(** An implMA stretch whose model paths keep [obsF] keeps it from its entry config. *)
Lemma implMA_keep : forall {A} (x : @M St A) s (Q : A -> St -> config -> Prop) c,
  implMA bsegs node nstep obsF x s Q c ->
  (forall tr r mo', tpath nstep (x s) (cfg_model c) tr r mo' -> obsF (cfg_model c) mo') ->
  implMA bsegs node nstep obsF x s (fun a s' c' => Q a s' c' /\ obsF (cfg_model c) (cfg_model c')) c.
Proof.
  intros A x s Q c H Hk Hu. eapply cps_conseq; [exact (H Hu)| intros c0 E; exact E|].
  intros c' (a & s' & mo1 & Hp & Ho & Hq). exists a, s', mo1. split; [exact Hp|]. split; [exact Ho|].
  split; [exact Hq|]. exact (obsF_trans' _ _ _ (Hk _ _ _ Hp) Ho).
Qed.

(** A pure return's paths keep the model. *)
Lemma tpath_ret_keep : forall {X} (x : exc X) mo tr r mo', tpath nstep (Ret x) mo tr r mo' -> obsF mo mo'.
Proof. intros X x mo tr r mo' H. cbn in H. destruct H as (E1 & E2 & E3). subst. apply wk_obsF_refl. Qed.

(** The post of a call, as GzContractsB's call contracts give it. *)
Definition wk_post {A : Type} (Σ : rts RT) (cr : Z) (lv : nat) (O : list (ptr * Z)) (X K : list (Z * Z))
    (O' : A -> list (ptr * Z)) (R : A -> St -> mem -> word -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    (r : A) (s' : St) (cf' : config) : Prop :=
  exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                    s10 s11 c s m lo X K O' R r s' ms'
                  /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr <= rt_credit RT Σ' /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
    /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r).

(** A runtime callee whose action reads no bit and whose paths keep the model, then a [j]-bit rest; the rest sees
    [obsF] from the call's config. *)
Lemma wk_callAu0k : forall j {A B : Type} (act : @M St A) (k : A -> @M St B) s Q pc stk fk cr lv O X K O' pre Bs R
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  call_contract_Au addr env frame cl_live cl_frames RT nstep pc stk fk cr lv O act X K O' pre Bs R ->
  (forall mo, wnobits nstep (act s) mo) ->
  (forall mo tr r mo', tpath nstep (act s) mo tr r mo' -> obsF mo mo') ->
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
  (forall r s' cf', wk_post Σ cr lv O X K O' R ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo r s' cf' ->
     obsF (cfg_model cf) (cfg_model cf') -> implMAWk j (k r) s' Q cf') ->
  implMAWk j (mbind act k) s Q cf.
Proof.
  intros j A B act k s Q pc stk fk cr lv O X K O' pre Bs R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c lo Σ PMc cf HC NB KP Huw He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall
         Hceil Hfk Hcr Hlv HA Hk.
  refine (wk_bind0 j act k s _ Q cf _ (fun a s' c' H => Hk a s' c' (proj1 H) (proj2 H))).
  apply (implMAWk_of_implMA bsegs nstep obsF); [exact (NB _)|].
  apply implMA_keep; [| intros tr r mo' Hp'; exact (KP _ _ _ _ Hp')].
  exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
            Σ PMc cf Huw He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA).
Qed.

(** ... without [obsF] for the rest. *)
Lemma wk_callAu0 : forall j {A B : Type} (act : @M St A) (k : A -> @M St B) s Q pc stk fk cr lv O X K O' pre Bs R
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  call_contract_Au addr env frame cl_live cl_frames RT nstep pc stk fk cr lv O act X K O' pre Bs R ->
  (forall mo, wnobits nstep (act s) mo) ->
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
  (forall r s' cf', wk_post Σ cr lv O X K O' R ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo r s' cf' ->
     implMAWk j (k r) s' Q cf') ->
  implMAWk j (mbind act k) s Q cf.
Proof.
  intros j A B act k s Q pc stk fk cr lv O X K O' pre Bs R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c lo Σ PMc cf HC NB Huw He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall
         Hceil Hfk Hcr Hlv HA Hk.
  eapply wk_bind0; [| exact Hk].
  apply (implMAWk_of_implMA bsegs nstep obsF); [exact (NB _)|].
  exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
            Σ PMc cf Huw He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA).
Qed.

(** A [call_contract_A] callee whose action reads no bit and keeps the model, then a [j]-bit rest with [obsF]. *)
Lemma wk_callA0k : forall j {A B : Type} (act : @M St A) (k : A -> @M St B) s Q pc stk fk cr lv O X K O' pre Bs R
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  call_contract_A addr env frame cl_live cl_frames RT nstep pc stk fk cr lv O act X K O' pre Bs R ->
  (forall mo, wnobits nstep (act s) mo) ->
  (forall mo tr r mo', tpath nstep (act s) mo tr r mo' -> obsF mo mo') ->
  env_A addr env cl_live cl_frames RT Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) (Bs c s m sp) ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk <= FRAMES_MAX)%nat -> cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc pc m)) cf ->
  (forall r s' cf', wk_post Σ cr lv O X K O' R ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo r s' cf' ->
     obsF (cfg_model cf) (cfg_model cf') -> implMAWk j (k r) s' Q cf') ->
  implMAWk j (mbind act k) s Q cf.
Proof.
  intros j A B act k s Q pc stk fk cr lv O X K O' pre Bs R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c lo Σ PMc cf HC NB KP He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil
         Hfk Hcr Hlv HA Hk.
  refine (wk_bind0 j act k s _ Q cf _ (fun a s' c' H => Hk a s' c' (proj1 H) (proj2 H))).
  apply (implMAWk_of_implMA bsegs nstep obsF); [exact (NB _)|].
  apply implMA_keep; [| intros tr r mo' Hp'; exact (KP _ _ _ _ Hp')].
  exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
            Σ PMc cf He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA).
Qed.

(** ... without [obsF] for the rest. *)
Lemma wk_callA0 : forall j {A B : Type} (act : @M St A) (k : A -> @M St B) s Q pc stk fk cr lv O X K O' pre Bs R
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  call_contract_A addr env frame cl_live cl_frames RT nstep pc stk fk cr lv O act X K O' pre Bs R ->
  (forall mo, wnobits nstep (act s) mo) ->
  env_A addr env cl_live cl_frames RT Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) (Bs c s m sp) ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk <= FRAMES_MAX)%nat -> cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc pc m)) cf ->
  (forall r s' cf', wk_post Σ cr lv O X K O' R ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo r s' cf' ->
     implMAWk j (k r) s' Q cf') ->
  implMAWk j (mbind act k) s Q cf.
Proof.
  intros j A B act k s Q pc stk fk cr lv O X K O' pre Bs R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c lo Σ PMc cf HC NB He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil
         Hfk Hcr Hlv HA Hk.
  eapply wk_bind0; [| exact Hk].
  apply (implMAWk_of_implMA bsegs nstep obsF); [exact (NB _)|].
  exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
            Σ PMc cf He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA).
Qed.

(** A callee by its word-form [call_contract_AW kf], then a 0-bit rest. *)
Lemma wk_callAW : forall (kf : config -> nat) {A B : Type} (act : @M St A) (k : A -> @M St B) s Q pc stk fk cr lv O X
    K O' pre Bs R
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  call_contract_AW addr env frame cl_live cl_frames RT nstep kf pc stk fk cr lv O act X K O' pre Bs R ->
  env_A addr env cl_live cl_frames RT Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) (Bs c s m sp) ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk <= FRAMES_MAX)%nat -> cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc pc m)) cf ->
  (forall r s' cf', wk_post Σ cr lv O X K O' R ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo r s' cf' ->
     implMAWk 0 (k r) s' Q cf') ->
  implMAWk (kf cf) (mbind act k) s Q cf.
Proof.
  intros kf A B act k s Q pc stk fk cr lv O X K O' pre Bs R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c lo Σ PMc cf HC He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk
         Hcr Hlv HA Hk.
  eapply wk_bindr; [| exact Hk].
  exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
            Σ PMc cf He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA).
Qed.

End WK.

(** GzAH/HarnessWI's [implMAWk_rt] / [implMAWk_evt] / [implMAWk_ret_evt] (not on this bed), and an evt stretch whose
    continuation starts at one named machine state. *)
Section WKE.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Context {St : Type}.

Local Notation implMAWk := (ImplMAW.implMAWk bsegs nstep obsF).

Local Ltac obs_laws := first [ exact wk_obsF_refl | exact obsF_sym' | exact obsF_trans' | exact Hnobs
                             | exact wk_obsF_fdfs ].

Lemma wk_rt : forall k {A} (act : @M St A) s Q (P : config -> Prop) PMc mo0 c,
  P c -> cps bsegs P (fun c' => exists Σ' Pm', ASTA RT Σ' (pin PMc mo0) Pm' c' /\ implMAWk k act s Q c') ->
  obsF mo0 (cfg_model c) ->
  implMAWk k act s Q c.
Proof.
  intros k A act s Q P PMc mo0 c HP Hc Ho0.
  eapply (ImplMAW.implMAWk_cps bsegs nstep obsF); try obs_laws.
  - eapply cps_conseq; [exact Hc | intros c0 E; subst c0; exact HP | intros c' H; exact H].
  - intros c' (Σ' & Pm' & HA & Hi). split; [| exact Hi].
    destruct (asta_unpin RT Σ' PMc mo0 Pm' c' HA) as [_ Ho]. exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho0) Ho).
Qed.

Lemma wk_evt : forall k {A} (act : @M St A) s Q Σ PMc mo0 (Pm Pm' : machine_state -> Prop) c,
  mat_stable PMc -> ASTA RT Σ (pin PMc mo0) Pm c -> (forall ms, Pm ms -> evt bsegs Pm' ms) ->
  (forall c', ASTA RT Σ (pin PMc mo0) Pm' c' -> implMAWk k act s Q c') ->
  implMAWk k act s Q c.
Proof.
  intros k A act s Q Σ PMc mo0 Pm Pm' c HM HA Hw Hk.
  destruct (asta_unpin RT Σ PMc mo0 Pm c HA) as [_ Ho0].
  apply (wk_rt k act s Q (ASTA RT Σ (pin PMc mo0) Pm) PMc mo0 c HA); [| exact Ho0].
  eapply cps_conseq; [exact (asta_evt' RT AF Σ (pin PMc mo0) Pm Pm' (pin_mat_stable PMc mo0 HM) Hw)| |].
  - intros c0 H. exact H.
  - intros c' H. exists Σ, Pm'. split; [exact H| exact (Hk c' H)].
Qed.

(** ... the continuation at one named machine state. *)
Lemma wk_evt_eq : forall k {A} (act : @M St A) s Q Σ PMc mo0 (Pm Pm' : machine_state -> Prop) c,
  mat_stable PMc -> ASTA RT Σ (pin PMc mo0) Pm c -> (forall ms, Pm ms -> evt bsegs Pm' ms) ->
  (forall ms' c', Pm' ms' -> ASTA RT Σ (pin PMc mo0) (eq ms') c' -> implMAWk k act s Q c') ->
  implMAWk k act s Q c.
Proof.
  intros k A act s Q Σ PMc mo0 Pm Pm' c HM HA Hw Hk.
  apply (wk_evt k act s Q Σ PMc mo0 Pm Pm' c HM HA Hw).
  intros c' H. destruct H as (H1 & H2 & H3 & H4).
  apply (Hk _ c' H2). split; [exact H1|]. split; [reflexivity|]. split; [exact H3| exact H4].
Qed.

Lemma wk_ret_evt : forall {A} (a : A) (s : St) (Q : A -> St -> config -> Prop) Σ PMc mo0
    (Pm Pm' : machine_state -> Prop) c,
  mat_stable PMc -> ASTA RT Σ (pin PMc mo0) Pm c -> (forall ms, Pm ms -> evt bsegs Pm' ms) ->
  (forall c', ASTA RT Σ (pin PMc mo0) Pm' c' -> Q a s c') ->
  implMAWk 0 (mret a) s Q c.
Proof.
  intros A a s Q Σ PMc mo0 Pm Pm' c HM HA Hw Hk.
  apply (implMAWk_of_implMA bsegs nstep obsF).
  - intros tr r mo' H w. cbn in H |- *. destruct H as (E1 & E2 & E3). repeat split; assumption.
  - exact (implMA_ret_evt RT AF nstep a s Q Σ PMc mo0 Pm Pm' c HM HA Hw Hk).
Qed.

End WKE.

(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import RzCPSI WPathA ImplMAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsBW.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** obsF fixes the fd table and the file system (ImplMAW's [obs_fdfs] at obsF). *)
Lemma obsF_fdfs : forall mo1 mo2, obsF mo1 mo2 -> m_fds mo1 = m_fds mo2 /\ m_fs mo1 = m_fs mo2.
Proof. intros mo1 mo2 H. exact H. Qed.

Lemma obsF_refl' : forall mo, obsF mo mo.
Proof. intros mo. split; reflexivity. Qed.

Section WI.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Context {St : Type}.

Local Notation implMAW := (implMAW bsegs nstep obsF).
Local Notation implMAWk := (implMAWk bsegs nstep obsF).

Ltac obs_laws := first [ exact obsF_refl' | exact obsF_sym' | exact obsF_trans' | exact Hnobs | exact obsF_fdfs ].

(** A runtime contract in front (GzB/WalkB's [implMA_rt]). *)
Lemma implMAW_rt : forall {A} (act : @M St A) s Q (P : config -> Prop) PMc mo0 c,
  P c -> cps bsegs P (fun c' => exists Σ' Pm', ASTA RT Σ' (pin PMc mo0) Pm' c' /\ implMAW act s Q c') ->
  obsF mo0 (cfg_model c) ->
  implMAW act s Q c.
Proof.
  intros A act s Q P PMc mo0 c HP Hc Ho0.
  eapply (ImplMAW.implMAW_cps bsegs nstep obsF); try obs_laws.
  - eapply cps_conseq; [exact Hc | intros c0 E; subst c0; exact HP | intros c' H; exact H].
  - intros c' (Σ' & Pm' & HA & Hi). split; [| exact Hi].
    destruct (asta_unpin RT Σ' PMc mo0 Pm' c' HA) as [_ Ho]. exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho0) Ho).
Qed.


(** An evt stretch on the restricted machine state, in front (GzB/WalkB's [implMA_evt]). *)
Lemma implMAW_evt : forall {A} (act : @M St A) s Q Σ PMc mo0 (Pm Pm' : machine_state -> Prop) c,
  mat_stable PMc -> ASTA RT Σ (pin PMc mo0) Pm c -> (forall ms, Pm ms -> evt bsegs Pm' ms) ->
  (forall c', ASTA RT Σ (pin PMc mo0) Pm' c' -> implMAW act s Q c') ->
  implMAW act s Q c.
Proof.
  intros A act s Q Σ PMc mo0 Pm Pm' c HM HA Hw Hk.
  destruct (asta_unpin RT Σ PMc mo0 Pm c HA) as [_ Ho0].
  apply (implMAW_rt act s Q (ASTA RT Σ (pin PMc mo0) Pm) PMc mo0 c HA); [| exact Ho0].
  eapply cps_conseq; [exact (asta_evt' RT AF Σ (pin PMc mo0) Pm Pm' (pin_mat_stable PMc mo0 HM) Hw)| |].
  - intros c0 H. exact H.
  - intros c' H. exists Σ, Pm'. split; [exact H| exact (Hk c' H)].
Qed.


(** A pure return's tree reads no bit. *)
Lemma wnobits_ret : forall {X} (x : exc X) mo, wnobits nstep (Ret x) mo.
Proof. intros X x mo tr r mo' H w. cbn in H |- *. destruct H as (E1 & E2 & E3). repeat split; assumption. Qed.

(** The walk's last stretch: an evt from a pinned config to where the post holds (GzB/WalkB's [implMA_ret_evt]). *)

Context {ptr DS IS Cl : Type}.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable addr : ptr -> Z.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).

(** A gz callee by its single-T [call_contract_A], whose action reads no bit, then a whole call. *)
Lemma implMAW_callA0 : forall {A B : Type} (act : @M St A) (k : A -> @M St B) s Q pc stk fk cr lv O X K O' pre Bs R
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
  (forall r s' cf', (exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                       s10 s11 c s m lo X K O' R r s' ms'
                     /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr <= rt_credit RT Σ' /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r)) ->
     implMAW (k r) s' Q cf') ->
  implMAW (mbind act k) s Q cf.
Proof.
  intros A B act k s Q pc stk fk cr lv O X K O' pre Bs R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c lo Σ PMc cf HC NB He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk
         Hcr Hlv HA Hk.
  eapply (ImplMAW.implMAW_bind bsegs nstep obsF); try obs_laws; [| exact Hk].
  apply (implMAWk_of_implMA bsegs nstep obsF); [exact (NB _) |].
  exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
            Σ PMc cf He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA).
Qed.

(** A gz callee by its single-T refund-form [call_contract_Ar], whose action reads no bit, then a whole call. *)
Lemma implMAW_callAr0 : forall {A B : Type} (act : @M St A) (k : A -> @M St B) s Q pc stk fk cr (rf : A -> Z) lv O X K
    O' pre Bs R
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  call_contract_Ar addr env frame cl_live cl_frames RT nstep pc stk fk cr rf lv O act X K O' pre Bs R ->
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
  (forall r s' cf', (exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                       s10 s11 c s m lo X K O' R r s' ms'
                     /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr + rf r <= rt_credit RT Σ'
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r)) ->
     implMAW (k r) s' Q cf') ->
  implMAW (mbind act k) s Q cf.
Proof.
  intros A B act k s Q pc stk fk cr rf lv O X K O' pre Bs R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
         s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c lo Σ PMc cf HC NB He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil
         Hfk Hcr Hlv HA Hk.
  eapply (ImplMAW.implMAW_bind bsegs nstep obsF); try obs_laws; [| exact Hk].
  apply (implMAWk_of_implMA bsegs nstep obsF); [exact (NB _) |].
  exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
            Σ PMc cf He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA).
Qed.

(** A callee by its word-form [call_contract_AW kf], then a whole call. *)
Lemma implMAW_callAW : forall {A B : Type} (kf : config -> nat) (act : @M St A) (k : A -> @M St B) s Q pc stk fk cr lv O
    X K O' pre Bs R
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
  (forall r s' cf', (exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                       s10 s11 c s m lo X K O' R r s' ms'
                     /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr <= rt_credit RT Σ' /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r)) ->
     implMAW (k r) s' Q cf') ->
  implMAW (mbind act k) s Q cf.
Proof.
  intros A B kf act k s Q pc stk fk cr lv O X K O' pre Bs R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c lo Σ PMc cf HC He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk
         Hcr Hlv HA Hk.
  eapply (ImplMAW.implMAW_bind bsegs nstep obsF); try obs_laws; [| exact Hk].
  exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
            Σ PMc cf He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA).
Qed.

End WI.

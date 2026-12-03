(* SPDX-License-Identifier: MIT *)
(** * GzB.WalkB — composing a gz walk on the ASan image

    A walk under [GzContractsB.call_contract_A] is a chain of steps from the entry config, each keeping the
    fd table and the file system (the entry's are pinned into the model predicate, [pin]):
    - [implMA_evt]: an evt stretch on the restricted machine state ([A/I_lift.asta_evt']);
    - [implMA_rt]: a runtime contract (a [cps] of [ASTA]s, as [RT_iface]'s);
    - [implMA_callA]: a gz callee by its [call_contract_A], then the rest of the model action;
    - [implMA_ret_cps]: a model [ret] whose machine run is a cps step (the walk's last stretch).
    A callee's return carries no model predicate ([fun _ => True]): the walk re-pins there
    ([asta_pin] with [mat_stable_true]), and its own post forgets the predicate ([asta_true]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Lemma obsF_sym' : forall mo1 mo2, obsF mo1 mo2 -> obsF mo2 mo1.
Proof. intros mo1 mo2 [E1 E2]. split; symmetry; assumption. Qed.
Lemma obsF_trans' : forall mo1 mo2 mo3, obsF mo1 mo2 -> obsF mo2 mo3 -> obsF mo1 mo3.
Proof. intros mo1 mo2 mo3 [E1 E2] [E3 E4]. split; congruence. Qed.

(** The entry's fd table and file system, pinned into the model predicate. *)
Definition pin (PMc : Model -> Prop) (mo0 : Model) : Model -> Prop := fun mo => PMc mo /\ obsF mo0 mo.

Lemma pin_mat_stable : forall PMc mo0, mat_stable PMc -> mat_stable (pin PMc mo0).
Proof.
  intros PMc mo0 H. unfold pin, obsF. apply mat_stable_and; [exact H|].
  exact (mat_stable_obs (fun fds fs _ _ _ => m_fds mo0 = fds /\ m_fs mo0 = fs)).
Qed.

Lemma pin_fdfs_only : forall PMc mo0, fdfs_only PMc -> fdfs_only (pin PMc mo0).
Proof.
  intros PMc mo0 H mo mo' E1 E2 [HP [F1 F2]]. split; [exact (H mo mo' E1 E2 HP)|]. split; congruence.
Qed.

(** The model predicate a callee's return gives ([call_contract_A]'s post): none.  After a call the walk
    re-pins at the return config ([asta_pin] with [PMc := fun _ => True]). *)
Lemma mat_stable_true : mat_stable (fun _ : Model => True).
Proof. exact (mat_stable_obs (fun _ _ _ _ _ => True)). Qed.

Lemma fdfs_only_true : fdfs_only (fun _ : Model => True).
Proof. intros mo mo' _ _ _. exact I. Qed.

Section Walk.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
(** The instance's node law ([GzA.NodeObs.nstepF_obs] for gzio's file nodes). *)
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.

Lemma asta_pin : forall Σ PMc Pm cf, ASTA RT Σ PMc Pm cf -> ASTA RT Σ (pin PMc (cfg_model cf)) Pm cf.
Proof.
  intros Σ PMc Pm cf (H1 & H2 & (H3 & H4) & H5). unfold ASTA, AST. split; [exact H1|]. split; [exact H2|].
  split; [split; [exact H3| split; [exact H4| split; reflexivity]]| exact H5].
Qed.

Lemma asta_unpin : forall Σ PMc mo0 Pm c, ASTA RT Σ (pin PMc mo0) Pm c -> ASTA RT Σ PMc Pm c /\ obsF mo0 (cfg_model c).
Proof.
  intros Σ PMc mo0 Pm c (H1 & H2 & (H3 & H4 & H5) & H6). split; [| exact H5].
  unfold ASTA, AST. split; [exact H1|]. split; [exact H2|]. split; [split; [exact H3| exact H4]| exact H6].
Qed.

Lemma asta_mono : forall Σ PMc (Pm Pm' : machine_state -> Prop) c, ASTA RT Σ PMc Pm c -> (forall ms, Pm ms -> Pm' ms) ->
  ASTA RT Σ PMc Pm' c.
Proof.
  intros Σ PMc Pm Pm' c (H1 & H2 & H3 & H4) H. unfold ASTA, AST. split; [exact H1|]. split; [exact (H _ H2)|].
  split; [exact H3| exact H4].
Qed.

(** Forgetting the model predicate (a walk's last step, for [call_contract_A]'s post). *)
Lemma asta_true : forall Σ PMc Pm c, ASTA RT Σ PMc Pm c -> ASTA RT Σ (fun _ => True) Pm c.
Proof.
  intros Σ PMc Pm c (H1 & H2 & (H3 & _) & H5). unfold ASTA, AST. split; [exact H1|]. split; [exact H2|].
  split; [split; [exact H3| exact I]| exact H5].
Qed.

Context {St A : Type}.

(** A cps step that keeps the pinned fds/fs in front of a refinement. *)
Lemma implMA_rt : forall (act : @M St A) s Q (P : config -> Prop) PMc mo0 c,
  P c -> cps bsegs P (fun c' => exists Σ' Pm', ASTA RT Σ' (pin PMc mo0) Pm' c' /\ implMA bsegs node nstep obsF act s Q c') ->
  obsF mo0 (cfg_model c) ->
  implMA bsegs node nstep obsF act s Q c.
Proof.
  intros act s Q P PMc mo0 c HP Hc Ho0.
  eapply implMA_cps with
    (P' := fun c' => exists Σ' Pm', ASTA RT Σ' (pin PMc mo0) Pm' c' /\ implMA bsegs node nstep obsF act s Q c').
  all: first [ exact obsF_sym' | exact obsF_trans' | exact Hnobs
             | eapply cps_conseq; [exact Hc| intros c0 E; subst c0; exact HP| intros c' H; exact H]
             | idtac ].
  intros c' (Σ' & Pm' & HA & Hi). split; [| exact Hi].
  destruct (asta_unpin Σ' PMc mo0 Pm' c' HA) as [_ Ho]. exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho0) Ho).
Qed.

(** An evt stretch on the restricted machine state, in front of a refinement. *)
Lemma implMA_evt : forall (act : @M St A) s Q Σ PMc mo0 (Pm Pm' : machine_state -> Prop) c,
  mat_stable PMc -> ASTA RT Σ (pin PMc mo0) Pm c -> (forall ms, Pm ms -> evt bsegs Pm' ms) ->
  (forall c', ASTA RT Σ (pin PMc mo0) Pm' c' -> implMA bsegs node nstep obsF act s Q c') ->
  implMA bsegs node nstep obsF act s Q c.
Proof.
  intros act s Q Σ PMc mo0 Pm Pm' c HM HA Hw Hk.
  destruct (asta_unpin Σ PMc mo0 Pm c HA) as [_ Ho0].
  apply implMA_rt with (P := ASTA RT Σ (pin PMc mo0) Pm) (PMc := PMc) (mo0 := mo0); [exact HA| | exact Ho0].
  eapply cps_conseq; [exact (asta_evt' RT AF Σ (pin PMc mo0) Pm Pm' (pin_mat_stable PMc mo0 HM) Hw)| |].
  - intros c0 H. exact H.
  - intros c' H. exists Σ, Pm'. split; [exact H| exact (Hk c' H)].
Qed.

(** A model [ret] whose machine run is a cps step keeping the fd table and the file system. *)
Lemma implMA_ret_cps : forall (a : A) (s : St) (Q : A -> St -> config -> Prop) c (P' : config -> Prop),
  cps bsegs (eq c) P' -> (forall c', P' c' -> obsF (cfg_model c) (cfg_model c') /\ Q a s c') ->
  implMA bsegs node nstep obsF (mret a) s Q c.
Proof.
  intros a s Q c P' Hc Hk _. eapply cps_conseq; [exact Hc| intros c0 E; exact E|].
  intros c' HP. destruct (Hk c' HP) as [Ho Hq]. exists a, s, (cfg_model c).
  split; [cbn; repeat split| split; [exact Ho| exact Hq]].
Qed.

(** The walk's last stretch: an evt from a pinned config to where the post holds. *)
Lemma implMA_ret_evt : forall (a : A) (s : St) (Q : A -> St -> config -> Prop) Σ PMc mo0 (Pm Pm' : machine_state -> Prop) c,
  mat_stable PMc -> ASTA RT Σ (pin PMc mo0) Pm c -> (forall ms, Pm ms -> evt bsegs Pm' ms) ->
  (forall c', ASTA RT Σ (pin PMc mo0) Pm' c' -> Q a s c') ->
  implMA bsegs node nstep obsF (mret a) s Q c.
Proof.
  intros a s Q Σ PMc mo0 Pm Pm' c HM HA Hw Hk.
  destruct (asta_unpin Σ PMc mo0 Pm c HA) as [_ Ho0].
  apply implMA_ret_cps with (P' := ASTA RT Σ (pin PMc mo0) Pm').
  - eapply cps_conseq; [exact (asta_evt' RT AF Σ (pin PMc mo0) Pm Pm' (pin_mat_stable PMc mo0 HM) Hw)| |].
    + intros c0 E. subst c0. exact HA.
    + intros c' H. exact H.
  - intros c' H. split; [| exact (Hk c' H)].
    destruct (asta_unpin Σ PMc mo0 Pm' c' H) as [_ Ho]. exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho0) Ho).
Qed.

End Walk.

Section Call.
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Context {St ptr DS IS Cl : Type}.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable addr : ptr -> Z.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).

(** A gz callee by its [call_contract_A], then the rest of the model action. *)
Lemma implMA_callA : forall {A B : Type} (act : @M St A) (k : A -> @M St B) s Q pc stk fk cr lv O X K O' pre Bs R
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  call_contract_A addr env frame cl_live cl_frames RT nstep pc stk fk cr lv O act X K O' pre Bs R ->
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
     implMA bsegs node nstep obsF (k r) s' Q cf') ->
  implMA bsegs node nstep obsF (mbind act k) s Q cf.
Proof.
  intros A B act k s Q pc stk fk cr lv O X K O' pre Bs R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c lo Σ PMc cf HC He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk
         Hcr Hlv HA Hk.
  eapply implMA_bind.
  all: first [ exact obsF_sym' | exact obsF_trans' | exact Hnobs
             | exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                         t3 t4 t5 t6 F fc m c s lo Σ PMc cf He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv
                         HA)
             | exact Hk ].
Qed.

(** A gz callee by its [call_contract_Ar] (the refund variant), then the rest of the model action. *)
Lemma implMA_callAr : forall {A B : Type} (act : @M St A) (k : A -> @M St B) s Q pc stk fk cr (rf : A -> Z) lv O X K
    O' pre Bs R
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  call_contract_Ar addr env frame cl_live cl_frames RT nstep pc stk fk cr rf lv O act X K O' pre Bs R ->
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
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r)) ->
     implMA bsegs node nstep obsF (k r) s' Q cf') ->
  implMA bsegs node nstep obsF (mbind act k) s Q cf.
Proof.
  intros A B act k s Q pc stk fk cr rf lv O X K O' pre Bs R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
         s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c lo Σ PMc cf HC He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil
         Hfk Hcr Hlv HA Hk.
  eapply implMA_bind.
  all: first [ exact obsF_sym' | exact obsF_trans' | exact Hnobs
             | exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                         t3 t4 t5 t6 F fc m c s lo Σ PMc cf He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv
                         HA)
             | exact Hk ].
Qed.

End Call.

(** Kit (e2): the ceiling follows [rt_vsh], which every call's post keeps; so a walk's call at an sp at or below its
    entry's has the ceiling from the entry's. *)
Lemma rt_ceil_vsh : forall (RT : rt_sig) (Σ Σ' : rts RT), rt_vsh RT Σ' = rt_vsh RT Σ -> rt_ceil RT Σ' = rt_ceil RT Σ.
Proof. intros RT Σ Σ' E. unfold rt_ceil. rewrite E. reflexivity. Qed.

(** The model's [ret] and [bind] under implMA, with gzio's [obsF] laws supplied (for the model lemmas of a walk:
    the action unfolded to its path, one bind or ret at a time). *)
Section MonadA.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Context {St : Type}.

Lemma implMA_retF : forall {A : Type} (a : A) (s : St) (Q : A -> St -> config -> Prop) c,
  Q a s c -> implMA bsegs node nstep obsF (mret a) s Q c.
Proof. intros A a s Q c H. apply implMA_ret; try (intros mo; split; reflexivity). exact H. Qed.

Lemma implMA_bindK : forall {A B : Type} (x : @M St A) (f : A -> @M St B) s (Q : B -> St -> config -> Prop) c,
  implMA bsegs node nstep obsF x s (fun a s' c' => implMA bsegs node nstep obsF (f a) s' Q c') c ->
  implMA bsegs node nstep obsF (mbind x f) s Q c.
Proof.
  intros A B x f s Q c H. eapply implMA_bind.
  all: first [ exact obsF_sym' | exact obsF_trans' | exact Hnobs | exact H | intros a s' c' Ha; exact Ha ].
Qed.

End MonadA.


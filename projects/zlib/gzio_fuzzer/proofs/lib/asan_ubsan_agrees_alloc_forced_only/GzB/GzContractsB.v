(* SPDX-License-Identifier: MIT *)
                                                  
(** * GzB.GzContractsB — the gz contracts on gzio's ASan image
(* reloc_lits: moved to the unpatched link (gzio5a) *)

    [Gz.GzContracts]' statements with one change: [call_contract]'s refinement.  Plain's is
    [implM segs act s (gz_post ..) (MS ..)] (pure machine steps); here the call starts at a config whose
    restricted machine state is the entry state ([RT_iface.ASTA RT Σ PMc (eq (entry_st ..))]) and refines the
    model by [GzA.ImplMA.implMA], to a config where [gz_post] holds (same text, at [bsegs] and [env_A]) together
    with the runtime's [rt_after_f].  Each A statement is its plain statement's text with [gz_contract] renamed
    [gz_contract_A] (the pre, the post, the model action, X, K and the handle after are word for word), plus one
    argument, the caller buffers [Bs] after the pre.
    - [env_A Σ]: the instance's [env], with every owned block a live chunk of [Σ] (the shadow base cells and the
      chunks' shadow then come from [ART RT Σ m] by [RT_iface.af_client_consts] / [af_acc_live]);
    - [obsF]: the fd table and the file system, all the gz layer's nodes read and write. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzWrite GzClose GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Definition obsF (mo1 mo2 : Model) : Prop := m_fds mo1 = m_fds mo2 /\ m_fs mo1 = m_fs mo2.

Definition live_keep {ptr : Type} (addr : ptr -> Z) (L L' : list (Z * Z)) (O O' : list (ptr * Z)) : Prop :=
  forall p k, 0 < k -> In (p, k) L -> Forall (fun pn => addr (fst pn) <> p) O ->
    In (p, k) L' /\ Forall (fun pn => addr (fst pn) <> p) O'.

Lemma live_keep_refl : forall {ptr : Type} (addr : ptr -> Z) L O, live_keep addr L L O O.
Proof. intros ptr addr L O p k _ H1 H2. exact (conj H1 H2). Qed.

Lemma live_keep_trans : forall {ptr : Type} (addr : ptr -> Z) L1 L2 L3 O1 O2 O3,
  live_keep addr L1 L2 O1 O2 -> live_keep addr L2 L3 O2 O3 -> live_keep addr L1 L3 O1 O3.
Proof.
  intros ptr addr L1 L2 L3 O1 O2 O3 H12 H23 p k Hk H1 H2. destruct (H12 p k Hk H1 H2) as [H1' H2'].
  exact (H23 p k Hk H1' H2').
Qed.

(** The owned list after, up to a permutation. *)
Lemma live_keep_perm_r : forall {ptr : Type} (addr : ptr -> Z) L L' O O1 O2,
  Permutation O1 O2 -> live_keep addr L L' O O1 -> live_keep addr L L' O O2.
Proof.
  intros ptr addr L L' O O1 O2 HP H p k Hk H1 H2. destruct (H p k Hk H1 H2) as [H1' H2']. split; [exact H1'|].
  rewrite Forall_forall in H2' |- *. intros x Hx. apply H2'. eapply Permutation_in; [apply Permutation_sym; exact HP| exact Hx].
Qed.

(** The owned list before, up to a permutation. *)
Lemma live_keep_perm_l : forall {ptr : Type} (addr : ptr -> Z) L L' O1 O2 O',
  Permutation O1 O2 -> live_keep addr L L' O2 O' -> live_keep addr L L' O1 O'.
Proof.
  intros ptr addr L L' O1 O2 O' HP H p k Hk H1 H2. apply (H p k Hk H1).
  rewrite Forall_forall in H2 |- *. intros x Hx. apply H2. eapply Permutation_in; [apply Permutation_sym; exact HP| exact Hx].
Qed.

(** A live set that does not change, and the same owned list. *)
Lemma live_keep_eq : forall {ptr : Type} (addr : ptr -> Z) L L' O, L' = L -> live_keep addr L L' O O.
Proof. intros ptr addr L L' O ->. apply live_keep_refl. Qed.

Section ContractsA.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable cl_live : Cl -> list (Z * Z).
Variable cl_frames : Cl -> list (Z * nat).
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.

Local Notation ret := (gret gops).
Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation at_file := (GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_same := (GzContracts.res_same bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** The thread pointer of gzio's ASan image (its one thread; [RT_iface.stack_malloc_contract] asks for it). *)
Definition TP_A : Z := 0x604d18.

Definition env_A (Σ : rts RT) (c : Cl) (s : St) (m : mem) (O : list (ptr * Z)) (sp tp : word) (lo : Z) : Prop :=
  env c s m O sp tp lo /\ tp = wz TP_A /\ Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ)) O
  /\ incl (cl_live c) (rt_live RT Σ) /\ incl (cl_frames c) (rt_frames RT Σ)
  /\ (length (rt_live RT Σ) <= length (cl_live c) + length O)%nat.

(** The ASan instance's env law (beside [Gz.GzEnvLaws.env_laws]): what the runtime writes, and what a gz function
    writes in its own fake frame, that frame's shadow and its flag byte, lies outside the client's world.
    - Two runtime states: [Σ0] at a point where [env_A Σ0] and [ART Σ0] hold (a call's entry), and [Σc] at the
      current memory ([env_A Σc], [ART Σc m]).
    - A change of memory, at [Σ0]'s stack pointer or below, that keeps every byte that is client memory at both
      states ([aclient] at [Σ0] and at [Σc]) outside the owned blocks, keeps the free stack from [lo] and the
      memory invariant, keeps [env] and writes nothing of the caller's ([frame .. []]).
    - The instance proves it when its [env] reads only memory of the client's (its stack above [sp], its statics,
      its live chunks and fake frames, which the gz layer never frees: [aclient] at every state [ART] holds at)
      besides [stk] and the owned blocks' ownership.
    - A fake frame the gz function takes after [Σ0] is outside [aclient] at [Σ0] (B.Zh_kit.newframe_apart); the
      flag byte a frame's release clears is outside [aclient] at the releasing state ([af_frame_release]). *)
Definition law_A_keep : Prop :=
  forall (Σ0 Σc : rts RT) c s0 m0 O0 sp0 tp lo s m m' O sp,
  env_A Σ0 c s0 m0 O0 sp0 tp lo -> ART RT Σ0 m0 -> bv_unsigned sp <= bv_unsigned sp0 ->
  env_A Σc c s m O sp tp lo -> ART RT Σc m ->
  (forall a : word, aclient (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned sp) (bv_unsigned a) ->
     aclient (rt_live RT Σc) (rt_frames RT Σc) (bv_unsigned sp) (bv_unsigned a) ->
     outside (fp_of addr O) (bv_unsigned a) -> m' a = m a) ->
  wmono bsegs m m' -> mem_inv bsegs m' -> stk bsegs m' lo (bv_unsigned sp) ->
  env c s m' O sp tp lo /\ frame c s s m m' sp [].

Definition law_A_cl : Prop :=
  forall c s m O sp tp lo, env c s m O sp tp lo -> List.NoDup (cl_live c).

Definition law_A_client : Prop :=
  forall Σ c s m O sp tp lo E n x, env_A Σ c s m O sp tp lo -> client c s sp E n -> E <= x < E + n ->
  aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) x.

Definition call_contract_A {A : Type} (pc stk : Z) (fk : nat) (cr : Z) (lv : nat) (O : list (ptr * Z)) (act : @M St A)
    (X K : list (Z * Z)) (O' : A -> list (ptr * Z))
    (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (Bs : Cl -> St -> mem -> word -> list (Z * Z))
    (R : A -> St -> mem -> word -> Prop) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z)
         (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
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

Definition call_contract_Ar {A : Type} (pc stk : Z) (fk : nat) (cr : Z) (rf : A -> Z) (lv : nat)
    (O : list (ptr * Z)) (act : @M St A) (X K : list (Z * Z)) (O' : A -> list (ptr * Z))
    (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (Bs : Cl -> St -> mem -> word -> list (Z * Z))
    (R : A -> St -> mem -> word -> Prop) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z)
         (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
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
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr + rf r <= rt_credit RT Σ'
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r))
    cf.

Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.

Definition gz_contract_A {A : Type} (fn : gz_fn) (f : option G) (act : @M St A) (X : list (Z * Z))
    (hd : A -> option G)
    (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (Bs : Cl -> St -> mem -> word -> list (Z * Z))
    (R : A -> St -> mem -> word -> Prop) : Prop :=
  call_contract_A (pc_of fn) (stack_of fn) (fk_of fn) (cr_of fn) (lv_of fn) (owned f) act X [] (fun r => owned (hd r))
    pre Bs R.

Definition gz_contract_Ac {A : Type} (fn : gz_fn) (cr : Z) (f : option G) (act : @M St A) (X : list (Z * Z))
    (hd : A -> option G)
    (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (Bs : Cl -> St -> mem -> word -> list (Z * Z))
    (R : A -> St -> mem -> word -> Prop) : Prop :=
  call_contract_A (pc_of fn) (stack_of fn) (fk_of fn) cr (lv_of fn) (owned f) act X [] (fun r => owned (hd r))
    pre Bs R.


(** [gz_contract_Ac] with a refund ([call_contract_Ar]): the credit [cr] and the refund [rf] are arguments. *)
Definition gz_contract_Acr {A : Type} (fn : gz_fn) (cr : Z) (rf : A -> Z) (f : option G) (act : @M St A)
    (X : list (Z * Z)) (hd : A -> option G)
    (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (Bs : Cl -> St -> mem -> word -> list (Z * Z))
    (R : A -> St -> mem -> word -> Prop) : Prop :=
  call_contract_Ar (pc_of fn) (stack_of fn) (fk_of fn) cr rf (lv_of fn) (owned f) act X [] (fun r => owned (hd r))
    pre Bs R.

Definition gzeof_stmtA : Prop :=
  forall (f : option G) (file : Z), api_ok f ->
  gz_contract_A FGzeof f (ret (gzeof f)) [] (fun _ => f)
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file f file s m a0)
    (fun _ _ _ _ => [])
    (res_same f file).

End ContractsA.

Definition ERRNO_IV : list (Z * Z) := [(TP_A - 164, TP_A - 160)].

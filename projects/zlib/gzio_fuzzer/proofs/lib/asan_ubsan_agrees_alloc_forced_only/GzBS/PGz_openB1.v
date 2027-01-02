(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioNodes GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB RtCalleesB. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMAW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsBW GzOpenBW GzLibContractsB.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Definition law_client_accF {St Cl : Type} (frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop)
    (cl_frames : Cl -> list (Z * nat)) : Prop :=
  forall c s s' m m' sp X E n f k, frame c s s' m m' sp X ->
  In (f, k) (cl_frames c) -> 0 <= f -> f <= E -> E + n <= f + fs_size k - 8 ->
  (forall x, E <= x < E + n -> outside X (shad x)) ->
  acc bsegs m E n -> acc bsegs m' E n.

Section GoI.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.

Local Notation env_A := (env_A addr env cl_live cl_frames RT).

Definition open_cspecAW : Prop :=
  forall (O : list (ptr * Z)) (P : Z) (path : list Z) (md : Z) (cl ex nb : bool) (fP : Z) (kP : nat),
  (md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND) -> zlen path < 16 ->
  call_contract_AW addr env frame cl_live cl_frames RT nstep
    (fun cf => if fs_refusable (open_node (bytes_of path) (Z.lor (gz_oflag md cl ex nb) O_LARGEFILE)) (cfg_model cf)
               then 1%nat else 0%nat)
    (cpc_of COpen) (cstack_of COpen) 0 0 0 O
    (c_open gops path (gz_oflag md cl ex nb) 438) ERRNO_IV (fp_of addr O) (fun _ => O)
    (fun c s m sp a0 a1 a2 _ _ _ _ _ =>
       a0 = wz P /\ a1 = wz (gz_oflag md cl ex nb) /\ a2 = wz 438
       /\ cstr bsegs m P path /\ client c s sp P 16
       /\ In (fP, kP) (cl_frames c) /\ fP <= P /\ P + 16 <= fP + fs_size kP - 8 /\ P mod 8 = 0
       /\ errno_cellA m /\ (exists g, ro_cells bsegs m D_iface.SSP_GUARD [C8 g]))
    (fun _ _ _ _ => [])
    (fun r _ m' a0' => match r with inl fd => a0' = wz fd /\ 0 <= fd < 2 ^ 31 | inr _ => a0' = wz (-1) end
                       /\ errno_cellA m').

Definition open_cspecA : Prop :=
  forall (O : list (ptr * Z)) (P : Z) (path : list Z) (md : Z) (cl ex nb : bool) (fP : Z) (kP : nat),
  (md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND) -> zlen path < 16 ->
  call_contract_A addr env frame cl_live cl_frames RT nstep
    (cpc_of COpen) (cstack_of COpen) 0 0 0 O
    (c_open gops path (gz_oflag md cl ex nb) 438) ERRNO_IV (fp_of addr O) (fun _ => O)
    (fun c s m sp a0 a1 a2 _ _ _ _ _ =>
       a0 = wz P /\ a1 = wz (gz_oflag md cl ex nb) /\ a2 = wz 438
       /\ cstr bsegs m P path /\ client c s sp P 16
       /\ In (fP, kP) (cl_frames c) /\ fP <= P /\ P + 16 <= fP + fs_size kP - 8 /\ P mod 8 = 0
       /\ errno_cellA m /\ (exists g, ro_cells bsegs m D_iface.SSP_GUARD [C8 g]))
    (fun _ _ _ _ => [])
    (fun r _ m' a0' => match r with inl fd => a0' = wz fd /\ 0 <= fd < 2 ^ 31 | inr _ => a0' = wz (-1) end
                       /\ errno_cellA m').

Variables (c : Cl) (s0 : St) (m0 : mem) (Σ0 : rts RT) (usp lo : Z) (tp : word).

(** gz_open's world: the caller's at sp - 160 for what the gz layer owns ([O]), framed since the entry. *)
Definition goI (O : list (ptr * Z)) (Σ : rts RT) (st : St) (m1 : mem) : Prop :=
  env c st m1 O (wz (usp + -176)) tp lo /\ frame c s0 st m0 m1 (wz usp) ERRNO_IV
  /\ mem_inv bsegs m1 /\ ART RT Σ m1 /\ stk bsegs m1 lo (usp + -176)
  /\ Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ)) O
  /\ incl (cl_live c) (rt_live RT Σ) /\ incl (cl_frames c) (rt_frames RT Σ)
  /\ (length (rt_live RT Σ) <= length (cl_live c) + length O)%nat
  /\ rt_frames RT Σ = rt_frames RT Σ0 /\ rt_sp0 RT Σ = rt_sp0 RT Σ0 /\ rt_vsh RT Σ = rt_vsh RT Σ0
  /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ) [] O.

Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis USP : 176 <= usp < 2 ^ 63.
Hypothesis UTOP : usp + 16 <= USTACK_TOP.

Lemma goA_sp176 : bv_unsigned (wz (usp + -176)) = usp + -176.
Proof. apply unsigned_lit. lia. Qed.

(** At the frame push (no owned block at gzopen's entry). *)
Lemma goI_init : forall m1,
  env_A Σ0 c s0 m0 [] (wz usp) tp lo ->
  munch [(usp + -176, usp)] m0 m1 -> wmono bsegs m0 m1 -> mem_inv bsegs m1 -> ART RT Σ0 m1 ->
  stk bsegs m1 lo (usp + -176) -> lo + 176 <= usp ->
  goI [] Σ0 s0 m1.
Proof.
  intros m1 [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] MU WM Hmi HART Hst Hlo.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  assert (Eu : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as (Hlo0 & _ & _).
  assert (MUo : munch ((lo, bv_unsigned (wz usp)) :: fp_of addr []) m0 m1).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside fp_of map] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s0 m0 m1 [] (wz usp) (wz (usp + -176)) tp lo Henv
                ltac:(pose proof goA_sp176; lia) MUo WM Hmi) as Henv1.
  destruct (Lown c s0 m0 m1 [] (wz usp) tp lo Henv MUo WM Hmi) as [_ Hfr1].
  split; [exact Henv1|].
  split; [exact (Lmono _ _ _ _ _ (wz usp) _ [] ERRNO_IV Hfr1 (Z.le_refl _) (fun _ _ => I))|].
  split; [exact Hmi|]. split; [exact HART|]. split; [exact Hst|].
  split; [constructor|]. split; [exact Hcl|]. split; [exact Hcf|]. split; [cbn [length] in *; lia|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity| apply live_keep_refl].
Qed.

(** After stores into an owned block [A, A + n) (the state block). *)
Lemma goI_write : forall O Σ st m1 m2 A n,
  goI O Σ st m1 -> In (A, A + n) (fp_of addr O) -> In (A, n) (rt_live RT Σ) ->
  munch [(A, A + n)] m1 m2 -> wmono bsegs m1 m2 -> mem_inv bsegs m2 -> 0 < n ->
  rt_sp0 RT Σ - STACK_WIN <= lo -> lo + 176 <= usp ->
  goI O Σ st m2.
Proof.
  intros O Σ st m1 m2 A n (He & Hf & Hmi1 & HART & Hst & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk) Hin HinL MU WM
    Hmi Hn LOW Hlo.
  pose proof (af_live_range RT AF Σ m1 A n HART HinL) as (HA0 & HAe & _).
  assert (Eu : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ He) as (Hlo0 & _ & _).
  assert (MUw : munch ((lo, bv_unsigned (wz (usp + -176))) :: fp_of addr O) m1 m2).
  { eapply munch_weaken; [| exact MU]. intros x [_ Hx]. pose proof (outside_mem _ _ _ x Hin Hx) as H.
    cbn [outside]. split; [lia| exact I]. }
  destruct (Lown c st m1 m2 O _ tp lo He MUw WM Hmi) as [He' Hf'].
  split; [exact He'|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hf (Lmono _ _ _ _ _ (wz usp) _ [] ERRNO_IV Hf'
                                               ltac:(pose proof goA_sp176; lia)
                                               (fun _ _ => I)))|].
  split; [exact Hmi|].
  split.
  { apply (af_frame RT AF Σ m1 m2 (usp + -176) HART); [lia| | exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [| exact I]. intros Hr. apply Ha. right; right; left.
    exists A, n. split; [exact HinL| lia]. }
  split.
  { eapply (stk_transport_disjoint bsegs); [exact Hst| exact MU| exact WM|]. cbn [disjoint_from]. split; [| exact I].
    lia. }
  split; [exact Hl|]. split; [exact Hcl|]. split; [exact Hcf|]. split; [exact Hbd|].
  split; [exact Efr|]. split; [exact Esp|]. split; [exact Evsh| exact Hlk].
Qed.

(** After a callee's return at gz_open's frame (its client footprint inside errno's). *)
Lemma goI_call : forall O O' (Σ Σ' : rts RT) st st' m1 m2 X,
  goI O Σ st m1 ->
  env_A Σ' c st' m2 O' (wz (usp + -176)) tp lo -> frame c st st' m1 m2 (wz (usp + -176)) X ->
  (forall x, outside ERRNO_IV x -> outside X x) ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (usp + -176) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> rt_vsh RT Σ' = rt_vsh RT Σ ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ') O O' ->
  goI O' Σ' st' m2.
Proof.
  intros O O' Σ Σ' st st' m1 m2 X (He & Hf & Hmi1 & HART & Hst & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk)
    [He' [_ [Hl' [Hcl' [Hcf' Hbd']]]]] Hf' HX HART' Hmi' Hst' Efr' Esp' Evsh' Hlk'.
  assert (Eu : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  split; [exact He'|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hf (Lmono _ _ _ _ _ (wz usp) _ X ERRNO_IV Hf'
                                               ltac:(pose proof goA_sp176; lia) HX))|].
  split; [exact Hmi'|]. split; [exact HART'|]. split; [exact Hst'|].
  split; [exact Hl'|]. split; [exact Hcl'|]. split; [exact Hcf'|]. split; [exact Hbd'|].
  split; [rewrite Efr'; exact Efr|]. split; [rewrite Esp'; exact Esp|]. split; [rewrite Evsh'; exact Evsh|].
  exact (live_keep_trans _ _ _ _ _ _ _ Hlk Hlk').
Qed.

(** After stores into gz_open's own frame and an owned block [A, A + n): [env] back at the entry's sp (the frame is
    stack again), the stores as the free stack's, and pushed again. *)
Lemma goI_write2 : forall O Σ st m1 m2 A n O0,
  goI O Σ st m1 -> env c s0 m0 O0 (wz usp) tp lo -> In (A, A + n) (fp_of addr O) -> In (A, n) (rt_live RT Σ) ->
  stk bsegs m1 (usp + -176) usp ->
  munch [(usp - 176, usp); (A, A + n)] m1 m2 -> wmono bsegs m1 m2 -> mem_inv bsegs m2 -> 0 < n ->
  rt_sp0 RT Σ - STACK_WIN <= lo -> lo + 176 <= usp ->
  goI O Σ st m2.
Proof.
  intros O Σ st m1 m2 A n O0 (He & Hf & Hmi1 & HART & Hst & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk) Henv0 Hin
    HinL Hfr MU WM Hmi Hn LOW Hlo.
  pose proof (af_live_range RT AF Σ m1 A n HART HinL) as (HA0 & HAe & _).
  assert (Eu : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  pose proof goA_sp176 as E176.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  assert (HeU : env c st m1 O (wz usp) tp lo).
  { apply (Lpop c st m1 O (wz usp) (wz (usp + -176)) tp lo s0 m0 O0 He Henv0); rewrite E176, Eu; [lia| exact Hfr]. }
  assert (MUw : munch ((lo, bv_unsigned (wz usp)) :: fp_of addr O) m1 m2).
  { eapply munch_weaken; [| exact MU]. intros x [Hx1 Hx2]. pose proof (outside_mem _ _ _ x Hin Hx2) as H.
    cbn [outside] in Hx1 |- *. split; [lia| split; [lia| exact I]]. }
  destruct (Lown c st m1 m2 O _ tp lo HeU MUw WM Hmi) as [HeU2 Hf'].
  pose proof (Lpush c st m2 m2 O (wz usp) (wz (usp + -176)) tp lo HeU2 ltac:(rewrite E176, Eu; lia)
                (munch_refl _ m2) (wmono_refl bsegs m2) Hmi) as He2.
  split; [exact He2|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hf (Lmono _ _ _ _ _ (wz usp) _ [] ERRNO_IV Hf' (Z.le_refl _) (fun _ _ => I)))|].
  split; [exact Hmi|].
  split.
  { apply (af_frame RT AF Σ m1 m2 (usp + -176) HART); [lia| | exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [| split; [| exact I]].
    - intros Hr. apply Ha. left. pose proof UTOP. lia.
    - intros Hr. apply Ha. right; right; left. exists A, n. split; [exact HinL| lia]. }
  split.
  { eapply (stk_transport_disjoint bsegs); [exact Hst| exact MU| exact WM|]. cbn [disjoint_from].
    split; [lia|]. split; [lia| exact I]. }
  split; [exact Hl|]. split; [exact Hcl|]. split; [exact Hcf|]. split; [exact Hbd|].
  split; [exact Efr|]. split; [exact Esp|]. split; [exact Evsh| exact Hlk].
Qed.

(** The env_A a callee needs at gz_open's frame. *)
Lemma goI_envA : forall O Σ st m1, goI O Σ st m1 -> tp = wz TP_A -> env_A Σ c st m1 O (wz (usp + -176)) tp lo.
Proof.
  intros O Σ st m1 (He & _ & _ & _ & _ & Hl & Hcl & Hcf & Hbd & _) Htp.
  split; [exact He|]. split; [exact Htp|]. split; [exact Hl|]. split; [exact Hcl|]. split; [exact Hcf| exact Hbd].
Qed.

End GoI.

(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Logic.FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require Import A_hsiteS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require Import A_hsiteA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require Import ArmKit25A.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

 
 
Definition wbelow (W : list (Z * Z)) (lo hi : Z) : Prop := Forall (fun iv : Z * Z => lo <= fst iv /\ snd iv <= hi) W.

Lemma wbelow_disjoint : forall W lo hi A n, wbelow W lo hi -> (A + n <= lo \/ hi <= A) -> disjoint_from W A n.
Proof.
  intros W lo hi A n HW HA. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

Lemma wbelow_outside : forall W lo hi x, wbelow W lo hi -> (x < lo \/ hi <= x) -> outside W x.
Proof.
  intros W lo hi x HW Hx. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

Lemma wbelow_app : forall W1 W2 lo hi, wbelow W1 lo hi -> wbelow W2 lo hi -> wbelow (W1 ++ W2) lo hi.
Proof. intros. apply Forall_app. split; assumption. Qed.

Lemma wbelow_weaken : forall W lo hi lo' hi', wbelow W lo hi -> lo' <= lo -> hi <= hi' -> wbelow W lo' hi'.
Proof. intros W lo hi lo' hi' HW H1 H2. eapply Forall_impl; [| exact HW]. intros [l h] [F1 F2]; cbn in *; lia. Qed.
 
Lemma vnote_d_same : forall fold l (d : DS),
  d_arena (vnote_d fold l d) = d_arena d /\ d_h (vnote_d fold l d) = d_h d /\ d_t (vnote_d fold l d) = d_t d
  /\ d_blocks (vnote_d fold l d) = d_blocks d /\ d_prog (vnote_d fold l d) = d_prog d /\ d_cfg (vnote_d fold l d) = d_cfg d
  /\ d_sched32 (vnote_d fold l d) = d_sched32 d /\ d_alloc_n (vnote_d fold l d) = d_alloc_n d
  /\ d_pc (vnote_d fold l d) = d_pc d /\ d_fe (vnote_d fold l d) = d_fe d /\ d_live (vnote_d fold l d) = d_live d.
Proof.
  intros fold l d. unfold vnote_d. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; repeat split; reflexivity.
Qed.
 
  Definition u8f (d : DS) : Z * DS := if d_fe d <=? d_pc d then (0, d) else (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1)).
  Definition u16f (d : DS) : Z * DS := (fst (u8f d) + 256 * fst (u8f (snd (u8f d))), snd (u8f (snd (u8f d)))).
  Definition u32f (d : DS) : Z * DS := (fst (u16f d) + 65536 * fst (u16f (snd (u16f d))), snd (u16f (snd (u16f d)))).
  Definition u64f (d : DS) : Z * DS := (fst (u32f d) + 4294967296 * fst (u32f (snd (u32f d))), snd (u32f (snd (u32f d)))).

  #[local] Abbreviation MDB := (MD PStateA aptrA DslZlib.zt DslZlib.zobj).
 
  Lemma bindD_pure_eval : forall {A B} (h : DS -> A * DS) (f : A -> MDB B) d s, bindD (pureD h) f d s = f (fst (h d)) (snd (h d)) s.
  Proof. intros A B h f d s. unfold bindD, pureD. rewrite Monad.mbind_mret. destruct (h d); reflexivity. Qed.

   
  Lemma bindD_eval_pt : forall {A B} (m0 : MDB A) (f : A -> MDB B) (d : DS) s (p : A * DS),
    m0 d s = Monad.mret p s -> bindD m0 f d s = f (fst p) (snd p) s.
  Proof. intros A B m0 f d s p E. unfold bindD, Monad.mbind. cbv beta. rewrite E. reflexivity. Qed.

  Lemma dsl_u8_pure : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u8 PStateA aptrA DslZlib.zt DslZlib.zobj = pureD u8f.
  Proof. reflexivity. Qed.
  Lemma dsl_u8_eval : forall d s, @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u8 PStateA aptrA DslZlib.zt DslZlib.zobj d s = Monad.mret (u8f d) s.
  Proof. intros d s. reflexivity. Qed.
  Lemma dsl_u16_pure : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u16 PStateA aptrA DslZlib.zt DslZlib.zobj = pureD u16f.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u16. rewrite dsl_u8_pure. apply functional_extensionality. intros d. apply functional_extensionality. intros s.
    rewrite bindD_pure_eval. rewrite bindD_pure_eval. reflexivity.
  Qed.
  Lemma dsl_u16_eval : forall d s, @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u16 PStateA aptrA DslZlib.zt DslZlib.zobj d s = Monad.mret (u16f d) s.
  Proof.    
    intros d s. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u16. rewrite dsl_u8_pure. rewrite bindD_pure_eval. cbv beta.
    rewrite bindD_pure_eval. reflexivity.
  Qed.
  Lemma dsl_u32_pure : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u32 PStateA aptrA DslZlib.zt DslZlib.zobj = pureD u32f.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u32. rewrite dsl_u16_pure. apply functional_extensionality. intros d. apply functional_extensionality. intros s.
    rewrite bindD_pure_eval. rewrite bindD_pure_eval. reflexivity.
  Qed.
  Lemma dsl_u32_eval : forall d s, @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u32 PStateA aptrA DslZlib.zt DslZlib.zobj d s = Monad.mret (u32f d) s.
  Proof.    
    intros d s. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u32.
    rewrite (bindD_eval_pt _ _ d s (u16f d) (dsl_u16_eval d s)). cbv beta.
    rewrite (bindD_eval_pt _ _ (snd (u16f d)) s (u16f (snd (u16f d))) (dsl_u16_eval (snd (u16f d)) s)).
    reflexivity.
  Qed.
  Lemma dsl_u64_pure : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u64 PStateA aptrA DslZlib.zt DslZlib.zobj = pureD u64f.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u64. rewrite dsl_u32_pure. apply functional_extensionality. intros d. apply functional_extensionality. intros s.
    rewrite bindD_pure_eval. rewrite bindD_pure_eval. reflexivity.
  Qed.
  Lemma dsl_u64_eval : forall d s, @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u64 PStateA aptrA DslZlib.zt DslZlib.zobj d s = Monad.mret (u64f d) s.
  Proof.    
    intros d s. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u64.
    rewrite (bindD_eval_pt _ _ d s (u32f d) (dsl_u32_eval d s)). cbv beta.
    rewrite (bindD_eval_pt _ _ (snd (u32f d)) s (u32f (snd (u32f d))) (dsl_u32_eval (snd (u32f d)) s)).
    reflexivity.
  Qed.

  Lemma sd_pc_eta : forall (d : DS), sd_pc d (d_pc d) = d.
  Proof. intros d. destruct d. reflexivity. Qed.
  Lemma sd_pc_sd_pc : forall (d : DS) a b, sd_pc (sd_pc d a) b = sd_pc d b.
  Proof. intros d a b. destruct d; reflexivity. Qed.

  Lemma u8f_obyte : forall (d : DS), Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
    u8f d = (fst (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)), sd_pc d (snd (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)))).
  Proof.
    intros d FB PC. unfold u8f, obyte.
    destruct (Z.leb_spec (d_fe d) (d_pc d)); destruct (Z.ltb_spec (d_pc d) (d_fe d)); try lia; cbn [fst snd].
    - rewrite sd_pc_eta. reflexivity.
    - rewrite zbyte_at_to_bytesA by assumption. reflexivity.
  Qed.

   
  Lemma u8f_in : forall (d : DS), d_pc d < d_fe d -> u8f d = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1)).
  Proof. intros d LT. unfold u8f. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). reflexivity. Qed.

  Lemma u32f_sim : forall (d : DS), Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d <= d_fe d ->
    u32f d = (fst (u32_fun (d_fe d) (to_bytes (d_prog d)) (d_pc d)), sd_pc d (snd (u32_fun (d_fe d) (to_bytes (d_prog d)) (d_pc d)))).
  Proof.
    intros d FB PC. unfold u32f, u16f, u32_fun.
    pose proof (obyte_range (d_fe d) (to_bytes (d_prog d)) (d_pc d) ltac:(lia)) as [R1 P1].
    rewrite (u8f_obyte d) by (try assumption; lia). destruct (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)) as [a p1]. cbn [fst snd] in *.
    pose proof (obyte_range (d_fe d) (to_bytes (d_prog d)) p1 ltac:(lia)) as [R2 P2].
    rewrite (u8f_obyte (sd_pc d p1)) by (dvcbn; try assumption; lia). dvcbn. destruct (obyte (d_fe d) (to_bytes (d_prog d)) p1) as [b p2]. cbn [fst snd] in *.
    pose proof (obyte_range (d_fe d) (to_bytes (d_prog d)) p2 ltac:(lia)) as [R3 P3].
    rewrite (u8f_obyte (sd_pc (sd_pc d p1) p2)) by (dvcbn; try assumption; lia). dvcbn. destruct (obyte (d_fe d) (to_bytes (d_prog d)) p2) as [cc p3]. cbn [fst snd] in *.
    pose proof (obyte_range (d_fe d) (to_bytes (d_prog d)) p3 ltac:(lia)) as [R4 P4].
    rewrite (u8f_obyte (sd_pc (sd_pc (sd_pc d p1) p2) p3)) by (dvcbn; try assumption; lia). dvcbn. destruct (obyte (d_fe d) (to_bytes (d_prog d)) p3) as [dd p4]. cbn [fst snd] in *.
    f_equal. lia.
  Qed.

  Lemma u32f_range : forall (d : DS), Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d <= d_fe d ->
    0 <= fst (u32f d) < 2^32 /\ d_pc d <= d_pc (snd (u32f d)) <= d_fe d /\ snd (u32f d) = sd_pc d (d_pc (snd (u32f d))).
  Proof.
    intros d FB PC. rewrite u32f_sim by assumption. cbn [fst snd]. dvcbn.
    pose proof (u32_bounds (d_fe d) (to_bytes (d_prog d)) (d_pc d) ltac:(lia)) as [A B]. split; [exact A|]. split; [exact B| reflexivity].
  Qed.
 
 
Lemma u32_simA : forall hp PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
  fst (u32f d) = u32_val c (to_bytes (d_prog d))
  /\ vm_rel hp PAY CFG (snd (u32f d)) (set_pc c (u32_pc c (to_bytes (d_prog d)))) /\ vm_wf (snd (u32f d)) /\ dkeepA d (snd (u32f d))
  /\ prstep d (snd (u32f d)) /\ 0 <= fst (u32f d) < 2^32.
Proof.
  intros hp PAY CFG d c REL WF.
  pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest). pose proof (vw_cur _ WF) as (C1 & C2 & C3). pose proof (vw_prog _ WF) as FB.
  pose proof (u32f_range d FB ltac:(lia)) as (VR & PR & ES).
  pose proof (u32f_sim d FB ltac:(lia)) as EQ.
  split. { rewrite EQ. cbn [fst]. unfold u32_val. rewrite E3, E5. reflexivity. }
  split. { rewrite EQ. cbn [snd]. unfold u32_pc. rewrite E3, E5. vm_rel_from REL. }
  split. { rewrite ES. destruct WF; constructor; dvcbn; try assumption. rewrite ES in PR. dvcbn_in PR. lia. }
  split. { rewrite ES. repeat split; reflexivity. }
  split. { rewrite ES. exists (d_pc (snd (u32f d))), (d_rng d). split; [destruct d; reflexivity|]. split; [rewrite ES in PR; dvcbn_in PR; lia| tauto]. }
  exact VR.
Qed.
 
 
Lemma hstore_dinv : forall (d : DS) i kind (o' : zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply dinv_set_hA; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply Forall_set_nthA; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nthA; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nthA; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.
Lemma hstore_mf0 : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.
 
 
Lemma hs_rel_same13 : forall (hp : option DslZlib.zobj -> Z -> Prop) hs cs i e e',
  hs_rel hp hs cs -> (i < length hs)%nat -> nth i hs h_empty = e ->
  h_kind e' = h_kind e -> h_n e' = h_n e -> (forall pv, hp (h_p e) pv -> hp (h_p e') pv) ->
  hs_rel hp (set_nth i hs e') cs.
Proof.
  induction hs as [|x hs IH]; intros [|y cs] [|i] e e' R Hi E EK EN EP; cbn in R, Hi |- *; try contradiction; try lia.
  - destruct R as [R1 R']. subst e. split; [| exact R']. destruct y as [[k p] n]. cbn in R1 |- *. rewrite EK, EN. intuition auto.
  - destruct R as [R1 R']. split; [exact R1|]. eapply IH; eauto. lia.
Qed.

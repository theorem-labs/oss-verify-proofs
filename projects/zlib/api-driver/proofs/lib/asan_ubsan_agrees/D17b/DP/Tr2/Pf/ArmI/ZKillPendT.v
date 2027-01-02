(*                        a FUNEXT-FREE twin of the grants transport of                          (     , w2 text).
   ZKillPend.pend_ok states "runs the same with the grants carried along" as an EQUALITY of interaction trees, and its proofs
   compare continuations by functional_extensionality (ebind_ext, ebind_ret_r, implM_addnb): every leaf whose closure reaches
   Tr2/Sp/A_hputLP.pend_kill_def / pend_kill_inf (deflateInit2_siteF_r2_proof's pend_laws_librepPend) carried that axiom.
   Here the same statements hold up to [teq], the pointwise tree equivalence (Vis continuations related at every answer), and
   [impl] (so implM) respects [teq] by induction: no axiom. ZKillPend's own definitions (addnb, liftnb, avoids) and its
   funext-free lemmas are reused by name; every proof below is ZKillPend's script with ebind_ext / ebind_assoc replaced by the
   teq lemmas. The consumer lemma implM_addnbT has implM_addnb's statement word for word, with pend_okT for pend_ok. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Exec ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio Malloc PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZKillPend.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

(* ===================================================================== *)
(** ** Pointwise tree equivalence *)
(* ===================================================================== *)
Inductive teq {node R : Type} : itree node R -> itree node R -> Prop :=
| teq_ret : forall r, teq (Ret r) (Ret r)
| teq_vis : forall n k1 k2, (forall x, teq (k1 x) (k2 x)) -> teq (Vis n k1) (Vis n k2).

Lemma teq_refl : forall {node R} (t : itree node R), teq t t.
Proof. intros node R t. induction t as [r|n k IH]; constructor. intros x. apply IH. Qed.

Lemma teq_sym : forall {node R} (t1 t2 : itree node R), teq t1 t2 -> teq t2 t1.
Proof. intros node R t1 t2 H. induction H as [r|n k1 k2 Hk IH]; constructor. intros x. apply IH. Qed.

Lemma teq_trans : forall {node R} (t1 t2 t3 : itree node R), teq t1 t2 -> teq t2 t3 -> teq t1 t3.
Proof.
  intros node R t1 t2 t3 H. revert t3. induction H as [r|n k1 k2 Hk IH]; intros t3 H3.
  - exact H3.
  - inversion H3 as [|n0 k0 k3 Hk3]; subst. constructor. intros x. apply IH. apply Hk3.
Qed.

Lemma teq_ebind : forall {node A B} (t1 t2 : itree node (exc A)) (f g : A -> itree node (exc B)),
  teq t1 t2 -> (forall a, teq (f a) (g a)) -> teq (ebind t1 f) (ebind t2 g).
Proof.
  intros node A B t1 t2 f g H Hfg. induction H as [r|n k1 k2 Hk IH].
  - destruct r as [|a]; [rewrite !ebind_ret_unr; constructor| rewrite !ebind_ret_ok; apply Hfg].
  - rewrite !ebind_vis. constructor. intros x. apply IH.
Qed.

Lemma teq_ebind_assoc : forall {node A B C} (t : itree node (exc A)) (f : A -> itree node (exc B)) (g : B -> itree node (exc C)),
  teq (ebind (ebind t f) g) (ebind t (fun a => ebind (f a) g)).
Proof.
  intros node A B C t f g. induction t as [r|n k IH].
  - destruct r as [|a]; [rewrite !ebind_ret_unr; constructor| rewrite !ebind_ret_ok; apply teq_refl].
  - rewrite !ebind_vis. constructor. intros x. apply IH.
Qed.

(** [impl] (hence implM) reads a tree only through its nodes and leaves: it respects [teq] *)
Lemma impl_teq : forall {node} segs (at_node : node -> machine_state -> Prop) {R} (t1 t2 : itree node R),
  teq t1 t2 -> forall Q ms, impl segs at_node t1 Q ms -> impl segs at_node t2 Q ms.
Proof.
  intros node segs at_node R t1 t2 H. induction H as [r|n k1 k2 Hk IH]; intros Q ms Hi.
  - exact Hi.
  - cbn in Hi |- *. eapply evt_mono; [exact Hi|]. intros ms1 [Ha Hr]. split; [exact Ha|].
    intros rsp. apply IH. apply Hr.
Qed.

(* ===================================================================== *)
(** ** The pending prefix, up to teq (ZKillPend's Section Pend, its proofs over teq) *)
(* ===================================================================== *)
Section PendT.
  Variable nb : list (N * (bptr * Z)).

  Definition pend_okT {A} (m : MDP A) : Prop :=
    forall d st, teq (m (addnb nb d) st) (mbind (m d) (fun r => mret (liftnb nb r)) st).

  Lemma pend_retT : forall {A} (a : A), pend_okT (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret a).
  Proof. intros A a d st. apply teq_refl. Qed.

  Lemma pend_liftPT : forall {A} (m0 : Monad.M PState A), pend_okT (liftP (ptr:=bptr) (T:=zt) (H:=zobj) m0).
  Proof.
    intros A m0 d st. unfold liftP, mbind.
    eapply teq_trans; [| apply teq_sym; apply teq_ebind_assoc].
    apply teq_ebind; [apply teq_refl|]. intros [a s1]. apply teq_refl.
  Qed.

  Lemma pend_modifyT : forall (R : DS -> DS), (forall d, R (addnb nb d) = addnb nb (R d)) ->
    pend_okT (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify R).
  Proof.
    intros R HR d st. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify, modifyD, mbind, mret, liftnb.
    cbn [ebind OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.bind fst snd]. rewrite HR. apply teq_refl.
  Qed.

  Lemma pend_bindT : forall {A B} (m : MDP A) (g : A -> MDP B), pend_okT m -> (forall a, pend_okT (g a)) -> pend_okT (bindD m g).
  Proof.
    intros A B m g Hm Hg d st. unfold bindD, mbind.
    eapply teq_trans; [apply teq_ebind; [apply Hm| intros p; apply teq_refl]|].
    unfold mbind.
    eapply teq_trans; [apply teq_ebind_assoc|].
    eapply teq_trans; [| apply teq_sym; apply teq_ebind_assoc].
    apply teq_ebind; [apply teq_refl|]. intros [[a d1] s1]. exact (Hg a d1 s1).
  Qed.

  Lemma replayD_addnbT : forall l, avoids nb l -> pend_okT (replayD raw_malloc raw_free (T:=zt) (H:=zobj) l).
  Proof.
    induction l as [|e l IH]; intros AV.
    - intros d st. apply teq_refl.
    - apply Forall_cons_iff in AV as [He AV]. destruct e as [b r| tk| b]; [destruct He| exact (IH AV)|].
      intros d st. cbn [replayD]. rewrite !bindD_getD. rewrite d_blocks_addnb, (blk_lookup_app_notin nb b _ He).
      destruct (blk_lookup b (d_blocks d)) as [[p q]|]; [| exact (IH AV d st)].
      refine (pend_bindT _ _ (pend_liftPT _) (fun _ => pend_bindT _ _ (pend_modifyT _ _) (fun _ => IH AV)) d st).
      intros d0. rewrite d_blocks_addnb, (blk_remove_app_notin nb b _ He). destruct d0; reflexivity.
  Qed.

  Lemma zliftD_frees_addnbT : forall {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A),
    (forall t sc cf, exists a g', m (hooksD req garb) (mkG t sc cf []) = Prog.MRet (a, g') /\ zg_tick g' = t /\ avoids nb (rev (zg_log g'))) ->
    pend_okT (ZHooksD.zliftD raw_malloc raw_free (T:=zt) (H:=zobj) req garb m).
  Proof.
    intros A req garb m RUN d st. unfold ZHooksD.zliftD. rewrite !bindD_getD.
    replace (d_alloc_n (addnb nb d)) with (d_alloc_n d) by (destruct d; reflexivity).
    replace (d_sched32 (addnb nb d)) with (d_sched32 d) by (destruct d; reflexivity).
    replace (d_cfg (addnb nb d)) with (d_cfg d) by (destruct d; reflexivity).
    destruct (RUN (d_alloc_n d) (d_sched32 d) (d_cfg d)) as (a & g' & E & Htk & AV). rewrite E.
    refine (pend_bindT _ _ (replayD_addnbT _ AV) (fun _ => pend_bindT _ _ (pend_modifyT _ _) (fun _ => pend_retT a)) d st).
    intros d0. destruct d0; reflexivity.
  Qed.

  Lemma kill_tail_addnbT : forall {A} (Z : MDP A) d st, pend_okT Z ->
    teq (bindD Z (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret tt) (addnb nb d) st)
        (mbind (bindD Z (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret tt) d) (fun r => mret (liftnb nb r)) st).
  Proof.
    intros A Z d st PZ. exact (pend_bindT Z (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret tt) PZ (fun _ => pend_retT tt) d st).
  Qed.

  Theorem zkillD_def_addnbT : forall z ds, Forall (fun b => ~ In b (map fst nb)) (def_blks ds) -> pend_okT (zkillD_defP z ds).
  Proof.
    intros z ds HF d st. unfold zkillD_defP, zkillD_def. apply kill_tail_addnbT. apply zliftD_frees_addnbT. intros t sc cf.
    destruct (deflateEnd_log req_fa G0 ds (mkZCall [] 0 z) (mkG t sc cf [])) as [r Hr]. cbv beta. rewrite Hr.
    destruct (deflateStateCheck ds).
    - eexists _, _. split; [reflexivity|]. split; [reflexivity| constructor].
    - eexists _, _. split; [reflexivity|]. cbn [zg_tick zg_log]. split; [reflexivity|]. rewrite app_nil_r, rev_dend_frees.
      unfold avoids. apply Forall_map. apply Forall_rev. exact HF.
  Qed.
  Theorem zkillD_inf_addnbT : forall z st, Forall (fun b => ~ In b (map fst nb)) (inf_blks st) -> pend_okT (zkillD_infP z st).
  Proof.
    intros z st0 HF d st. unfold zkillD_infP, zkillD_inf. apply kill_tail_addnbT. apply zliftD_frees_addnbT. intros t sc cf.
    destruct (inflateEnd_log req_fa G0 st0 (mkZCall [] 0 z) (mkG t sc cf [])) as [r Hr]. cbv beta. rewrite Hr.
    destruct (inflateStateCheck st0).
    - eexists _, _. split; [reflexivity|]. split; [reflexivity| constructor].
    - eexists _, _. split; [reflexivity|]. cbn [zg_tick zg_log]. split; [reflexivity|]. rewrite app_nil_r, rev_iend_frees.
      unfold avoids. apply Forall_map. apply Forall_rev. exact HF.
  Qed.

  (** the machine-refinement transport (ZKillPend.implM_addnb's statement, with pend_okT): no axiom *)
  Theorem implM_addnbT : forall (segs : list Segment) {A} (m : MDP A) d (s : PState) (Q : A * DS -> PState -> machine_state -> Prop) ms,
    pend_okT m -> implM segs (m d) s Q ms ->
    implM segs (m (addnb nb d)) s (fun r s' ms' => exists r0, r = liftnb nb r0 /\ Q r0 s' ms') ms.
  Proof.
    intros segs A m d s Q ms PZ IM.
    assert (IB : implM segs (mbind (m d) (fun r => mret (liftnb nb r))) s (fun r s' ms' => exists r0, r = liftnb nb r0 /\ Q r0 s' ms') ms).
    { eapply implM_bind; [exact IM|]. intros r s' ms' HQ. apply implM_ret. apply Exec.evt_done. exists r. split; [reflexivity| exact HQ]. }
    unfold implM in IB |- *. eapply impl_teq; [apply teq_sym; apply PZ| exact IB].
  Qed.
End PendT.

(* [comment removed for export]







 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Exec ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio Malloc PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export ZArmsD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

(* ===================================================================== *)
(** ** The pending prefix *)
(* ===================================================================== *)
Section Pend.
  Variable nb : list (N * (bptr * Z)).
  Definition addnb (d : DS) : DS := sd_blocks d (nb ++ d_blocks d).
  Definition liftnb {A} (r : A * DS) : A * DS := (fst r, addnb (snd r)).
  (** "runs the same with the grants carried along" *)
  Definition pend_ok {A} (m : MDP A) : Prop := forall d st, m (addnb d) st = mbind (m d) (fun r => mret (liftnb r)) st.

  Lemma hclr_addnb : forall i d, hclr i (addnb d) = addnb (hclr i d).
  Proof. intros i d. destruct d; reflexivity. Qed.
  Lemma d_blocks_addnb d : d_blocks (addnb d) = nb ++ d_blocks d.  Proof. destruct d; reflexivity. Qed.
  Lemma d_h_addnb d : d_h (addnb d) = d_h d.  Proof. destruct d; reflexivity. Qed.

  (** an id NOT among the grants is looked up / removed behind the prefix *)
  Lemma blk_lookup_app_notin : forall b bs, ~ In b (map fst nb) -> blk_lookup b (nb ++ bs) = blk_lookup b bs.
  Proof.
    intros b bs Hn. induction nb as [|[b' pq] nb' IH]; cbn; [reflexivity|].
    cbn in Hn. destruct (N.eqb_spec b' b) as [->|NE]; [exfalso; apply Hn; left; reflexivity|]. apply IH. tauto.
  Qed.
  Lemma blk_remove_app_notin : forall b bs, ~ In b (map fst nb) -> blk_remove b (nb ++ bs) = nb ++ blk_remove b bs.
  Proof.
    intros b bs Hn. induction nb as [|[b' pq] nb' IH]; cbn; [reflexivity|].
    cbn in Hn. destruct (N.eqb_spec b' b) as [->|NE]; [exfalso; apply Hn; left; reflexivity|]. rewrite IH by tauto. reflexivity.
  Qed.

  (** the bind laws as tree equalities (Lib/ITree's bind is structural; continuations by functional extensionality) *)
  Lemma ebind_ext : forall {A B} (t : itree node (exc A)) (f g : A -> itree node (exc B)), (forall a, f a = g a) -> ebind t f = ebind t g.
  Proof. intros A B t f g H. replace g with f by (apply functional_extensionality; exact H). reflexivity. Qed.
  Lemma ebind_ret_r : forall {A} (t : itree node (exc A)), ebind t (fun a => Ret (Ok a)) = t.
  Proof.
    intros A t. unfold ebind. induction t as [r|n k IH]; cbn; [destruct r; reflexivity|].
    f_equal. apply functional_extensionality. intros x. apply IH.
  Qed.

  (** the compositional part: ret / liftP / modify (commuting) / bind carry the grants *)
  Lemma bindD_getD : forall {A} (f : DS -> MDP A) d, bindD getD f d = f d d.
  Proof. intros A f d. reflexivity. Qed.
  Lemma pend_ret : forall {A} (a : A), pend_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret a).
  Proof. intros A a d st. reflexivity. Qed.
  Lemma pend_liftP : forall {A} (m0 : Monad.M PState A), pend_ok (liftP (ptr:=bptr) (T:=zt) (H:=zobj) m0).
  Proof.
    intros A m0 d st. unfold liftP, mbind. rewrite ebind_assoc. apply ebind_ext. intros [a s1]. reflexivity.
  Qed.
  Lemma pend_modify : forall (R : DS -> DS), (forall d, R (addnb d) = addnb (R d)) -> pend_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify R).
  Proof. intros R HR d st. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify, modifyD, mbind, mret, liftnb. cbn [ebind OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.bind fst snd]. rewrite HR. reflexivity. Qed.
  Lemma pend_bind : forall {A B} (m : MDP A) (g : A -> MDP B), pend_ok m -> (forall a, pend_ok (g a)) -> pend_ok (bindD m g).
  Proof.
    intros A B m g Hm Hg d st. unfold bindD, mbind. rewrite (Hm d st). unfold mbind. rewrite !ebind_assoc.
    apply ebind_ext. intros [[a d1] s1]. cbn [fst snd]. unfold mret at 1. cbn [ebind OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.bind]. unfold liftnb at 1. cbn [fst snd]. apply Hg.
  Qed.

  (** the frees the destructors replay: victim ids only *)
  Definition avoids (l : list zev) : Prop := Forall (fun e => match e with ZF b => ~ In b (map fst nb) | ZA _ _ => False | ZD _ => True end) l.

  Lemma replayD_addnb : forall l, avoids l -> pend_ok (replayD raw_malloc raw_free (T:=zt) (H:=zobj) l).
  Proof.
    induction l as [|e l IH]; intros AV.
    - intros d st. reflexivity.
    - apply Forall_cons_iff in AV as [He AV]. destruct e as [b r| tk| b]; [destruct He| exact (IH AV)|].
      intros d st. cbn [replayD]. rewrite !bindD_getD. rewrite d_blocks_addnb, (blk_lookup_app_notin b _ He).
      destruct (blk_lookup b (d_blocks d)) as [[p q]|]; [| exact (IH AV d st)].
      refine (pend_bind _ _ (pend_liftP _) (fun _ => pend_bind _ _ (pend_modify _ _) (fun _ => IH AV)) d st).
      intros d0. rewrite d_blocks_addnb, (blk_remove_app_notin b _ He). destruct d0; reflexivity.
  Qed.

  (** zliftD of a frees-only entry point (no tick either) *)
  Lemma zliftD_frees_addnb : forall {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A),
    (forall t sc cf, exists a g', m (hooksD req garb) (mkG t sc cf []) = Prog.MRet (a, g') /\ zg_tick g' = t /\ avoids (rev (zg_log g'))) ->
    pend_ok (ZHooksD.zliftD raw_malloc raw_free (T:=zt) (H:=zobj) req garb m).
  Proof.
    intros A req garb m RUN d st. unfold ZHooksD.zliftD. rewrite !bindD_getD.
    replace (d_alloc_n (addnb d)) with (d_alloc_n d) by (destruct d; reflexivity).
    replace (d_sched32 (addnb d)) with (d_sched32 d) by (destruct d; reflexivity).
    replace (d_cfg (addnb d)) with (d_cfg d) by (destruct d; reflexivity).
    destruct (RUN (d_alloc_n d) (d_sched32 d) (d_cfg d)) as (a & g' & E & Htk & AV). rewrite E.
    refine (pend_bind _ _ (replayD_addnb _ AV) (fun _ => pend_bind _ _ (pend_modify _ _) (fun _ => pend_ret a)) d st).
    intros d0. destruct d0; reflexivity.
  Qed.

  (** the two destructors and the dispatch, at THE instance *)
  Lemma avoids_of_frees : forall (F : list N) l, rev l = map ZF (rev F) -> Forall (fun b => ~ In b (map fst nb)) F -> avoids (rev l).
  Proof.
    intros F l E HF. rewrite E. unfold avoids. apply Forall_map. apply Forall_rev. exact HF.
  Qed.

  Lemma kill_tail_addnb : forall {A} (Z : MDP A) d st, pend_ok Z ->
    bindD Z (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret tt) (addnb d) st = mbind (bindD Z (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret tt) d) (fun r => mret (liftnb r)) st.
  Proof.
    intros A Z d st PZ. unfold bindD, mbind. rewrite (PZ d st). unfold mbind. rewrite !ebind_assoc. apply ebind_ext. intros [[a d1] s1]. cbn [fst snd].
    unfold mret at 1. cbn [ebind OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.bind]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret, retD, mret, liftnb. cbn [ebind OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.bind fst snd]. reflexivity.
  Qed.

  Theorem zkillD_def_addnb : forall z ds, Forall (fun b => ~ In b (map fst nb)) (def_blks ds) -> pend_ok (zkillD_defP z ds).
  Proof.
    intros z ds HF d st. unfold zkillD_defP, zkillD_def. apply kill_tail_addnb. apply zliftD_frees_addnb. intros t sc cf.
    destruct (deflateEnd_log req_fa G0 ds (mkZCall [] 0 z) (mkG t sc cf [])) as [r Hr]. cbv beta. rewrite Hr.
    destruct (deflateStateCheck ds).
    - eexists _, _. split; [reflexivity|]. split; [reflexivity| constructor].
    - eexists _, _. split; [reflexivity|]. cbn [zg_tick zg_log]. split; [reflexivity|]. rewrite app_nil_r, rev_dend_frees.
      unfold avoids. apply Forall_map. apply Forall_rev. exact HF.
  Qed.
  Theorem zkillD_inf_addnb : forall z st, Forall (fun b => ~ In b (map fst nb)) (inf_blks st) -> pend_ok (zkillD_infP z st).
  Proof.
    intros z st0 HF d st. unfold zkillD_infP, zkillD_inf. apply kill_tail_addnb. apply zliftD_frees_addnb. intros t sc cf.
    destruct (inflateEnd_log req_fa G0 st0 (mkZCall [] 0 z) (mkG t sc cf [])) as [r Hr]. cbv beta. rewrite Hr.
    destruct (inflateStateCheck st0).
    - eexists _, _. split; [reflexivity|]. split; [reflexivity| constructor].
    - eexists _, _. split; [reflexivity|]. cbn [zg_tick zg_log]. split; [reflexivity|]. rewrite app_nil_r, rev_iend_frees.
      unfold avoids. apply Forall_map. apply Forall_rev. exact HF.
  Qed.
  (** the dispatch dsl_hclear / dsl_hput / keepD run *)
  Theorem z_killD_addnb : forall kind (o : option zobj) n, Forall (fun b => ~ In b (map fst nb)) (obj_blks o) ->
    pend_ok (z_killD zkillD_defP zkillD_infP kind o n).
  Proof.
    intros kind o n HF. unfold z_killD. destruct o as [[bs|bs|z ds|z st]|]; cbn [obj_blks] in HF;
      try (exact (zkillD_def_addnb z ds HF)); try (exact (zkillD_inf_addnb z st HF));
      intros d st; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret, retD, mbind, mret, liftnb; cbn [ebind OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.bind fst snd]; reflexivity.
  Qed.

  (** the machine-refinement transport: whatever refines the kill at [d] refines it at [addnb d], the grants carried in the result *)
  Theorem implM_addnb : forall (segs : list Segment) {A} (m : MDP A) d (s : PState) (Q : A * DS -> PState -> machine_state -> Prop) ms,
    pend_ok m -> implM segs (m d) s Q ms ->
    implM segs (m (addnb d)) s (fun r s' ms' => exists r0, r = liftnb r0 /\ Q r0 s' ms') ms.
  Proof.
    intros segs A m d s Q ms PZ IM.
    assert (E : m (addnb d) = mbind (m d) (fun r => mret (liftnb r))) by (apply functional_extensionality; intros st; apply PZ).
    rewrite E. eapply implM_bind; [exact IM|]. intros r s' ms' HQ. apply implM_ret. apply Exec.evt_done. exists r. split; [reflexivity| exact HQ].
  Qed.
End Pend.

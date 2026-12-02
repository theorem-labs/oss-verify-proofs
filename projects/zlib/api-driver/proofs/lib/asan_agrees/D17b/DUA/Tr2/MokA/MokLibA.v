(*         (MokTopA G-MISC, arms 1 / 2's library law; DEV r0           ,           's        design): [LIBF2 CAPS], the
   law the kit's one-shot library calls (compress2 / compress / uncompress2) need, and its proof at          's CAPS
   (MokCapsA r1) from ROOM_ok (under REQ_ROOM) and CAPS_VM_ok:
   - a LIFO-balanced log (allocations [es], then [frees_of es]) of at most 5 library-sized grants, from a state with the
     caps and tick room (no 32-bit wrap over 5 ticks), is LOGOK there;
   - after its replay (any pointers, as many as grants) and the tick write, the caps hold again: the replay of a LIFO
     log is the identity on d_blocks ([log_apply_lifo]), and the counter only grew ([ZLiftFacts.ticks_eq]). *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZLogCompress. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require CapsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require RSimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokLogicA MokCapsA MokPrimA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptr := AsanCtrl.aptr.
Local Notation DS := (dstate aptr zt zobj).

(* ================================================================================================================= *)
(** ** LIFO logs under MokLogicA.log_apply *)
(* ================================================================================================================= *)
Lemma nZA_same : forall l, MokLogicA.nZA l = ZLiftFacts.nZA l.
Proof. intros l. induction l as [|[b r|t|b] l IH]; cbn; congruence. Qed.

Lemma nZA_app : forall l1 l2, MokLogicA.nZA (l1 ++ l2) = (MokLogicA.nZA l1 + MokLogicA.nZA l2)%nat.
Proof. intros l1 l2. induction l1 as [|[b r|t|b] l1 IH]; cbn; congruence. Qed.

Lemma nZA_frees_of : forall es, MokLogicA.nZA (ZLogCompress.frees_of es) = 0%nat.
Proof.
  intros es. induction es as [|[b r|t|b] es IH]; cbn [ZLogCompress.frees_of]; [reflexivity| |exact IH| exact IH].
  rewrite nZA_app, IH. reflexivity.
Qed.

Lemma log_apply_lifo : forall es tail ps (bs : list (N * (aptr * Z))), ZLogCompress.allocs_only es ->
  (MokLogicA.nZA es <= length ps)%nat ->
  MokLogicA.log_apply (es ++ ZLogCompress.frees_of es ++ tail) ps bs
  = MokLogicA.log_apply tail (skipn (MokLogicA.nZA es) ps) bs.
Proof.
  induction es as [|e es IH]; intros tail ps bs HA Hn; cbn in *; [reflexivity|].
  apply Forall_cons_iff in HA as [He HA]. destruct e as [b r| tk'| b]; [| | destruct He].
  - destruct ps as [|p ps]; cbn in Hn; [lia|]. cbn. rewrite <- app_assoc. rewrite (IH ([ZHooksD.ZF b] ++ tail) ps) by (auto; lia).
    cbn. rewrite N.eqb_refl. reflexivity.
  - apply IH; [exact HA| exact Hn].
Qed.

Lemma log_apply_lifo_id : forall es ps (bs : list (N * (aptr * Z))), ZLogCompress.allocs_only es ->
  length ps = MokLogicA.nZA (es ++ ZLogCompress.frees_of es) ->
  MokLogicA.log_apply (es ++ ZLogCompress.frees_of es) ps bs = bs.
Proof.
  intros es ps bs HA Hl. rewrite nZA_app, nZA_frees_of, Nat.add_0_r in Hl.
  rewrite <- (app_nil_r (ZLogCompress.frees_of es)), (log_apply_lifo es [] ps bs HA ltac:(lia)).
  destruct (skipn (MokLogicA.nZA es) ps); reflexivity.
Qed.

Lemma sd_blocks_self : forall (d : DS), sd_blocks d (d_blocks d) = d.
Proof. intros d. destruct d; reflexivity. Qed.

(* ================================================================================================================= *)
(** ** LIBF2 *)
(* ================================================================================================================= *)
Section Lib.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
  Local Notation LOGOK := (MokCapsA.LOGOK REQOK).

  (** the law (MokPrimA r3's [LIBF2], for any CAPS) at MokCapsA's LOGOK *)
  Hypothesis HREQ : MokCapsA.REQ_ROOM REQOK.

  Lemma req_bounds_lifo : forall es, Forall ZLiftFacts.req_okT es ->
    Forall (fun e => match e with ZHooksD.ZA _ req => 1 <= req <= ArmSpec.LIBREQ_MAX | _ => True end)
           (es ++ ZLogCompress.frees_of es).
  Proof.
    intros es Hr. apply Forall_app. split.
    - eapply Forall_impl; [| exact Hr]. intros [b r|t|b]; cbn; tauto.
    - clear Hr. induction es as [|[b r|t|b] es IH]; cbn [ZLogCompress.frees_of]; [constructor| |exact IH| exact IH].
      apply Forall_app. split; [exact IH| repeat constructor].
  Qed.

  Theorem LIBF2_CAPS : MokPrimA.LIBF2 LOGOK MokCapsA.CAPS.
  Proof.
    intros Xdrv d es g k Hc H0 Hroom HA Hr Hn Hlog Htk Hk. rewrite Hlog. split.
    - apply (MokCapsA.ROOM_ok REQOK HREQ Xdrv [] d); [exact Hc| apply req_bounds_lifo; exact Hr|].
      pose proof (MokCapsA.capsp_blocks_len _ _ _ Hc) as Hbl. cbn [length] in Hbl.
      rewrite nZA_app, nZA_frees_of, nZA_same.
      unfold MokCapsA.LIBROOM, CapsD.LIB_CAP, RSimD.ARM_ROOM. lia.
    - intros ps Hlen. unfold MokPrimA.rplay. rewrite (log_apply_lifo_id es ps _ HA Hlen), sd_blocks_self.
      apply (MokCapsA.CAPS_VM_ok Xdrv [] d _ Hc); try reflexivity.
      (* MokPrimA's DS and MokCapsA's spell aptr differently: lia sees two d_alloc_n atoms, so close by unification *)
      cbn [d_alloc_n sd_alloc_n]. rewrite Htk, ZLiftFacts.ticks_eq by lia.
      match goal with |- ?a <= ?b + _ => assert (Eab : a = b) by reflexivity; try rewrite Eab; lia end.
  Qed.
End Lib.

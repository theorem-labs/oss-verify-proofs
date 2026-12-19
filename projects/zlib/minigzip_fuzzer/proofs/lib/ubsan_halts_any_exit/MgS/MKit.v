(** * MgS.MKit —         (minigzip S2, 2026-11-03): continuation-passing forms of [Spec.Monad]'s [implM] rules.

    A walk that meets a model [mbind m k] proves [m] with the post "the rest of the model from here", so the
    machine walk runs on through the call's continuation in one proof. *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Exec ITree Nodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
Import ITree.Exc.

Section MKit.
Context {St : Type}.
Variable segs : list Segment.

Lemma implM_bind_cps : forall {A B} (m : M St A) (k : A -> M St B) s Q ms,
  implM segs m s (fun a s' ms' => implM segs (k a) s' Q ms') ms -> implM segs (mbind m k) s Q ms.
Proof. intros A B m k s Q ms H. eapply implM_bind; [exact H | intros a s' ms' H'; exact H']. Qed.

Lemma implM_get_cps : forall {A} (k : St -> M St A) s Q ms,
  implM segs (k s) s Q ms -> implM segs (mbind mget k) s Q ms.
Proof. intros A k s Q ms H. unfold implM, mbind, mget in *. cbn [ebind bind]. exact H. Qed.

Lemma implM_put_cps : forall {A} (k : unit -> M St A) s s' Q ms,
  implM segs (k tt) s' Q ms -> implM segs (mbind (mput s') k) s Q ms.
Proof. intros A k s s' Q ms H. unfold implM, mbind, mput in *. cbn [ebind bind]. exact H. Qed.

Lemma implM_ret_cps : forall {A B} (a : A) (k : A -> M St B) s Q ms,
  implM segs (k a) s Q ms -> implM segs (mbind (mret a) k) s Q ms.
Proof. intros A B a k s Q ms H. unfold implM, mbind, mret in *. cbn [ebind bind]. exact H. Qed.

(** Step the machine while the model waits. *)
Lemma implM_steps : forall {A} (c : M St A) s Q ms,
  evt segs (fun ms' => implM segs c s Q ms') ms -> implM segs c s Q ms.
Proof. intros A c s Q ms H. eapply implM_evt; [exact H| intros ms' H'; exact H']. Qed.

Lemma implM_put_ret : forall s s' (Q : unit -> St -> machine_state -> Prop) ms,
  evt segs (Q tt s') ms -> implM segs (mput s') s Q ms.
Proof. intros s s' Q ms H. unfold implM, mput. apply impl_ret_ok. exact H. Qed.

End MKit.

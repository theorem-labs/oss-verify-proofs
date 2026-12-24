(* Experiment 15 (added to the exp14 layer): the abstract allocator path behind a successful allocation, exported by
   the allocation contracts so that the harness invariant (DrvBRes.RK, advanced by RK_malloc along a cpath of malloc)
   can be re-established after a contract call.
     mstep A p n A' : A' is well formed, reached from A by an abstract malloc n returning p, the block list split;
     mchain A l A'  : a sequence of such steps, l the blocks in allocation order. *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YM06 YM02 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YO02 YO0n YO0p YO03 YO0o.
Import ListNotations.
Open Scope Z_scope.
Section a. Context {fx : LinuxProcessSemantics.Common.PropExec.FPState} {rc : YM05.RunCeil}.
Definition mstep (A : astate) (p : sptr) (n : Z) (A' : astate) : Prop :=
  WF A' /\ (exists tr, cpath04 (malloc n A) tr (Some p, A')) /\
  exists l1 l2, user_blocks A' = l1 ++ (p, n) :: l2 /\ user_blocks A = l1 ++ l2.
Inductive mchain : astate -> list (sptr * Z) -> astate -> Prop :=
| mc_nil : forall A, mchain A [] A
| mc_cons : forall A p n A1 l A', mstep A p n A1 -> mchain A1 l A' -> mchain A ((p, n) :: l) A'.
Lemma mchain_app : forall A l1 A1 l2 A2, mchain A l1 A1 -> mchain A1 l2 A2 -> mchain A (l1 ++ l2) A2.
Proof. intros A l1 A1 l2 A2 H. induction H; intros H2; [exact H2|]. cbn [app]. eapply mc_cons; [eassumption|]. apply IHmchain. exact H2. Qed.
Lemma mchain_one : forall A p n A', mstep A p n A' -> mchain A [(p, n)] A'.
Proof. intros A p n A' H. eapply mc_cons; [exact H | apply mc_nil]. Qed.
End a.

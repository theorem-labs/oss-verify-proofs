(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require AFake_iface.
Local Open Scope Z_scope.

Section FakeOk.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

Definition fake_okA (L : ABase.alayout) (LB : list ABase.ablock) (r : Z * Z) : Prop :=
  fst r + snd r <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= fst r
  \/ (exists c A n, In (ABase.mkABlock (ABase.ABFake c) A n) LB
                    /\ A mod 64 = 0 /\ n mod 64 = 0 /\ ABase.al_fake L <= A /\ A + n <= ABase.al_fake L + AFake_iface.FAKESZ
                    /\ A <= fst r /\ fst r + snd r <= A + n).

 
Lemma fake_okA_sub : forall L LB a n a' n', fake_okA L LB (a, n) -> a <= a' -> a' + n' <= a + n -> 0 <= n' ->
  fake_okA L LB (a', n').
Proof.
  intros L LB a n a' n' H H1 H2 H3. unfold fake_okA in *. cbn [fst snd] in *.
  destruct H as [H|[H|(c & A & k & Hc & X1 & X2 & X3 & X4 & X5 & X6)]]; [left; lia| right; left; lia|].
  right; right. exists c, A, k. repeat split; try assumption; lia.
Qed.
End FakeOk.

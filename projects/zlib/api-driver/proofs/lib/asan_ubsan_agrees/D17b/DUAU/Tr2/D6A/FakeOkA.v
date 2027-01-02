(*            (shared C5               , rules                ):                            ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* unit-d            (F4,           /       ;          's        FIT of the narrow form): where a region a deflate()
   call writes may lie with respect to the fake stack: apart from the fake area, or inside a live fake frame of LB with
   the frame's place (AFake_iface.afake_lb's facts, which an abstract heap does not give). One definition below both
   DeflBlkApiF6a (lz_apart_fake, the z_stream's row) and TreesApiF6a (tr_flush_block_run6aF's strm->data_type row,
          's). NEW. *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
Local Open Scope Z_scope.

Section FakeOk.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

Definition fake_okA (L : ABase.alayout) (LB : list ABase.ablock) (r : Z * Z) : Prop :=
  fst r + snd r <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= fst r
  \/ (exists c A n, In (ABase.mkABlock (ABase.ABFake c) A n) LB
                    /\ A mod 64 = 0 /\ n mod 64 = 0 /\ ABase.al_fake L <= A /\ A + n <= ABase.al_fake L + AFake_iface.FAKESZ
                    /\ A <= fst r /\ fst r + snd r <= A + n).

(** a sub-range keeps it *)
Lemma fake_okA_sub : forall L LB a n a' n', fake_okA L LB (a, n) -> a <= a' -> a' + n' <= a + n -> 0 <= n' ->
  fake_okA L LB (a', n').
Proof.
  intros L LB a n a' n' H H1 H2 H3. unfold fake_okA in *. cbn [fst snd] in *.
  destruct H as [H|[H|(c & A & k & Hc & X1 & X2 & X3 & X4 & X5 & X6)]]; [left; lia| right; left; lia|].
  right; right. exists c, A, k. repeat split; try assumption; lia.
Qed.
End FakeOk.

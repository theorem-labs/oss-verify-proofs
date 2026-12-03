(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.

Local Open Scope Z_scope.
Section Shadow.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation mem := (word -> option byte).
  Definition covered a n :=
    forall i, 0 <= i < n -> exists app,
      ABase.in_ranges (AMalloc_iface.aci AI) app /\ a + i = AsanEmbed.shad app.

  Definition keep (m m' : mem) : Prop :=
    forall a n, Mem.wr_at psegsAUS m a n -> covered a n -> Mem.wr_at psegsAUS m' a n.

  Lemma keep_refl m : keep m m.
  Proof. intros a n w _. exact w. Qed.
  Lemma keep_trans m1 m2 m3 : keep m1 m2 -> keep m2 m3 -> keep m1 m3.
  Proof. intros left right a n before range. exact (right a n (left a n before range) range). Qed.
  Lemma keep_of_wmono m m' : wmono psegsAUS m m' -> keep m m'.
  Proof. intros mono a n before _. eapply wr_at_transport; eassumption. Qed.

  Lemma keep_of_clients blocks sp m m' :
    AMalloc_iface.aheap_pres (AMalloc_iface.aci AI) blocks sp m m' -> keep m m'.
  Proof.
    intros pres a n (lo & hi & before) range. split; [exact lo|]. split; [exact hi|].
    intros i valid. destruct (range i valid) as (app & member & loc).
    apply (proj2 (pres (a+i) ltac:(lia) (or_intror (or_intror (or_intror
      (ex_intro _ app (conj (or_intror (or_introl member)) loc))))))).
    exact (before i valid).
  Qed.
End Shadow.

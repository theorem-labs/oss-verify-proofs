(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require Import StartModel StartRanges.
Import ListNotations.
Local Open Scope Z_scope.

Lemma row_projection {E X} (project : E -> list X) (denote : X -> word * word)
    (holds : list E -> list (word * word) -> Prop)
    (head : forall e es maps, holds (e :: es) maps ->
      incl (map denote (project e)) maps /\
      exists tail, incl tail maps /\ holds es tail) :
  forall es maps, holds es maps -> incl (map denote (flat_map project es)) maps.
Proof.
  induction es as [|e es IH]; intros maps H; [intros x []|].
  destruct (head _ _ _ H) as (Hd & tail & T & Ht).
  cbn [flat_map]. rewrite map_app. apply incl_app; [exact Hd|].
  eapply incl_tran; [exact (IH _ Ht)|exact T].
Qed.

Ltac head_projection projector den zv :=
  intros [b sz kind|sz] es state_maps H;
  [ cbn [den] in H; destruct H as (tail & -> & T);
    split; [|exists tail; split; [intros x I; right; exact I|exact T]];
    destruct b as [a|k| |b c| |]; cbn [projector]; try solve [intros x []];
    first [ intros x [<-|[]]; left; reflexivity
          | destruct b as [a| | | | |], c as [|k| | | |]; cbn [projector]; try solve [intros x []];
            destruct (Z.eqb_spec a 4096) as [->|NE]; [|intros x []];
            intros x [<-|[]]; left; reflexivity ]
  | cbn [den] in H; split; [intros x []|];
    destruct H as [H|(iv & tail & -> & HS & H)];
      [exists state_maps; split; [apply incl_refl|exact H] |exists tail; split; [intros x I; right; exact I|exact H]] ].

Lemma start_addresses (V : nat -> Z) :
  4295491576 <= V 208%nat <= 34326181871 ->
  0 <= V 209%nat <= 15 ->
  0 < V 226%nat <= 2^48 ->
  0 < space_beg V /\ space_beg V + 33 * K_REGION < TWO64 - 4096 /\
  0 < ptr_array V /\ ptr_array V + K_PTRARR_RESERVE < TWO64 - 4096 /\ ptr_array V mod PG = 0.
Proof.
  unfold space_beg, ptr_array, K_REGION, TWO64, K_PTRARR_RESERVE, PG.
  intros. repeat split; lia.
Qed.

Ltac address_bounds lookup H :=
  let H208 := fresh in let H209 := fresh in let H226 := fresh in
  pose proof (H 208%nat) as H208; pose proof (H 209%nat) as H209; pose proof (H 226%nat) as H226;
  let bounds k file := let v := eval vm_compute in (lookup k) in change (lookup k) with v in file in
  bounds 208%nat H208; bounds 209%nat H209; bounds 226%nat H226;
  cbn [fst snd] in H208, H209, H226; apply start_addresses; lia.

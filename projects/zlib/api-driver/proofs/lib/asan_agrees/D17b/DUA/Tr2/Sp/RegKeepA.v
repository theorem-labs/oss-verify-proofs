(*                               the ASan home of D6S.CalleeKits6_free's register lemmas (donor-tied);                  
   (kit-statement review, option (b)). Lines 22-57 of D6S/CalleeKits6_free.v (      =        , md5                                 ),
   copied word for word: Section FXG with its Context, all_regs, reg_enum_nat, reg_enum, reg_in_true_In, frame_of_keeps;
   then End FXG. Imports only PropExec (getr, FPState) and E1/SymEx2Tac (reg_in), with no donor import and no address.
   The Zify hook line is the source's own (its importers had it from CalleeKits6_free). ASan users re-point
   CalleeKits6_free.X to RegKeepA.X and drop that Require (     the only ASan copy, names unchanged). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Tac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section FXG.
Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Definition all_regs : list reg :=
  [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
Lemma reg_enum_nat : forall k : nat, (k < 32)%nat -> In (Z_to_bv 5 (Z.of_nat k)) all_regs.
Proof.
  intros k Hk. unfold all_regs.
  do 32 (destruct k as [|k];
    [ cbn [In]; repeat first [ left; apply bv_eq; vm_compute; reflexivity | right ] | ]).
  lia.
Qed.
Lemma reg_enum : forall r : reg, In r all_regs.
Proof.
  intros r. rewrite <- (Z_to_bv_bv_unsigned 5 r).
  pose proof (bv_unsigned_in_range 5 r) as Hr. change (bv_modulus 5) with 32 in Hr.
  rewrite <- (Z2Nat.id (bv_unsigned r)) by lia. apply reg_enum_nat. lia.
Qed.
Lemma reg_in_true_In : forall (r : reg) l, reg_in r l = true -> In r l.
Proof.
  intros r l. induction l as [|x l IH]; cbn; [discriminate|].
  intros H. apply Bool.orb_true_iff in H. destruct H as [H|H].
  - left. symmetry. apply bv_eq. unfold bv_eqb in H. apply Z.eqb_eq in H. exact H.
  - right. exact (IH H).
Qed.
Lemma frame_of_keeps : forall (kept clob : list reg) (regs regs' : bvmap 5 word),
  (forall r : reg, In r kept -> getr regs' r = getr regs r) ->
  forallb (fun r : reg => reg_in r clob || bv_eqb r 0%bv || reg_in r kept) all_regs = true ->
  forall r : reg, reg_in r clob = false -> getr regs' r = getr regs r.
Proof.
  intros kept clob regs regs' Hk Hall r Hr.
  pose proof (proj1 (forallb_forall _ _) Hall r (reg_enum r)) as H. cbn beta in H.
  rewrite Hr in H. cbn [orb] in H.
  destruct (bv_eqb r 0%bv) eqn:E0.
  - unfold getr. rewrite E0. reflexivity.
  - cbn [orb] in H. apply Hk. apply reg_in_true_In. exact H.
Qed.
End FXG.

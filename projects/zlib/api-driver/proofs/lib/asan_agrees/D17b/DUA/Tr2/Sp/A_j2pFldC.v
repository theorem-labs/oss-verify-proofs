(* r2 edition (the rename map; T-path imports re-pointed to their placed Tr2 homes) of tree T's                         md5               *)
(*            (J2-P,           ): amain_preA's stack fields at main's entry from the start-up (A_j2pBase.j2at), at
   the floor lo = ATOP + 4096 (ATOP = usp - 8 MiB, RunConst.entry_atop) and the layout jL: amp_stk, amp_lo, amp_sp0,
   amp_shz, amp_shw, amp_usp, amp_argc. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require MainEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem Cells Step Frame Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA ShadowWrA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mainStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pBase A_j2pStk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** a pure fact, found by computation *)
Definition pfact_eqb (f g : pfact) : bool :=
  match f, g with
  | PVar n lo hi, PVar n' lo' hi' => Nat.eqb n n' && Z.eqb lo lo' && Z.eqb hi hi'
  | PRange e lo hi, PRange e' lo' hi' => zexp_eqb e e' && Z.eqb lo lo' && Z.eqb hi hi'
  | PDisj a n b k, PDisj a' n' b' k' => zexp_eqb a a' && Z.eqb n n' && zexp_eqb b b' && Z.eqb k k'
  | PDisjS a n b k, PDisjS a' n' b' k' => zexp_eqb a a' && zexp_eqb n n' && zexp_eqb b b' && zexp_eqb k k'
  | _, _ => false
  end.

Lemma pfact_eqb_eq : forall f g, pfact_eqb f g = true -> f = g.
Proof.
  intros f g H. destruct f, g; cbn in H; try discriminate;
    repeat match goal with K : (_ && _) = true |- _ => apply andb_prop in K as [? K] end;
    repeat match goal with
           | K : zexp_eqb _ _ = true |- _ => apply zexp_eqb_eq in K
           | K : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in K
           | K : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in K end; subst; reflexivity.
Qed.

Lemma pfact_find : forall V (l : list pfact) f, Forall (pfact_ok V) l -> existsb (pfact_eqb f) l = true -> pfact_ok V f.
Proof.
  intros V l f HF HE. apply existsb_exists in HE as (g & Hin & Hg). apply pfact_eqb_eq in Hg. subst g.
  exact (proj1 (Forall_forall _ _) HF f Hin).
Qed.

Section FldC.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.
  Variable U : list (list Z).

  Let usp := bv_unsigned (en_sp en).
  (** main's stack floor.                       (lps         ;                                   item 1): the launch
      maps zero stack only on [usp - A_STKW, usp), so the floor is usp - A_STKW (was ATOP + 4096 = usp - 8 MiB + 4096;
      amp_lo's range ATOP + 4096 <= lo still holds) *)
  Definition j_lo : Z := usp - MainEntry.A_STKW.

  Lemma j_pfc : Forall (pfact_ok V) asan_pure_facts.
  Proof. pose proof (j_pf _ _ _ _ _ _ J) as H. apply Forall_app in H. exact (proj1 H). Qed.

  Lemma j_amp_stk : stk psegs m j_lo (usp - 48).
  Proof. unfold j_lo, usp. apply (j_stk_main en inp w V m mo J). unfold MainEntry.A_STKW. lia. Qed.

  Lemma j_amp_lo : ATOP + 4096 <= j_lo /\ j_lo <= usp - 48 - A_mainStmt.MN_STACK_A.
  Proof.
    unfold j_lo, A_mainStmt.MN_STACK_A, A_mainStmt.A_MN_FRAME, SpineStmtA.TR_STACK_A, SpineStmtA.A_TR_FRAME,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.ARM_STACK_A, MainEntry.A_STKW.
    rewrite HAT. unfold usp. lia.
  Qed.

  Lemma j_amp_sp0 : usp - 48 - A_mainStmt.A_MN_FRAME + 128 = ABase.al_sp0 (jL usp V U).
  Proof.
    rewrite jL_sp0 by exact (proj2 (j_usp en inp w V m mo J)). unfold A_mainStmt.A_MN_FRAME. lia.
  Qed.

  Lemma j_amp_usp : usp mod 16 = 0 /\ HIGHMEM_LO <= j_lo.
  Proof.
    pose proof (j_usp en inp w V m mo J) as (R & M). split; [exact M|].
    unfold j_lo, HIGHMEM_LO, MainEntry.A_STKW. unfold usp in *. lia.
  Qed.

  (** the stack below main's entry sp: its shadow zero and writable *)
  Lemma j_amp_shz : stk_shz0 psegs m (usp - 48) A_mainStmt.MN_STACK_A.
  Proof.
    pose proof (j_usp en inp w V m mo J) as (R & M). pose proof (j_Vsp _ _ _ _ _ _ J) as SP.
    pose proof (j_V6 _ _ _ _ _ _ J) as E6. pose proof (Z.mod_pos_bound (bv_unsigned (en_sp en)) 4096 ltac:(lia)).
    unfold stk_shz0. apply (j_shz0 en inp w V m mo J);
      unfold A_mainStmt.MN_STACK_A, A_mainStmt.A_MN_FRAME, SpineStmtA.TR_STACK_A, SpineStmtA.A_TR_FRAME,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.ARM_STACK_A; unfold usp in *;
      [ |lia|lia].
    assert (16 * V 6%nat <= 4095) by (rewrite E6; Z.div_mod_to_equations; lia). lia.
  Qed.

  Lemma j_amp_shw : stk_shw psegs m (usp - 48) A_mainStmt.MN_STACK_A.
  Proof.
    pose proof (j_usp en inp w V m mo J) as (R & M). pose proof (j_Vsp _ _ _ _ _ _ J) as SP.
    pose proof (j_V6 _ _ _ _ _ _ J) as E6. pose proof (Z.mod_pos_bound (bv_unsigned (en_sp en)) 4096 ltac:(lia)).
    unfold stk_shw. apply (j_shw en inp w V m mo J);
      unfold A_mainStmt.MN_STACK_A, A_mainStmt.A_MN_FRAME, SpineStmtA.TR_STACK_A, SpineStmtA.A_TR_FRAME,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.ARM_STACK_A; unfold usp in *;
      [ |lia|lia].
    assert (16 * V 6%nat <= 4095) by (rewrite E6; Z.div_mod_to_equations; lia). lia.
  Qed.

  Lemma j_amp_argc : (length (in_argv inp) < 2 ^ 31)%nat.
  Proof.
    pose proof (pfact_find V _ (PVar 1 1 1024) j_pfc ltac:(vm_compute; reflexivity)) as H. cbn [pfact_ok] in H.
    rewrite (j_V1 _ _ _ _ _ _ J) in H.
    assert (Z.of_nat (length (in_argv inp)) < 2 ^ 31) by lia. lia.
  Qed.
End FldC.

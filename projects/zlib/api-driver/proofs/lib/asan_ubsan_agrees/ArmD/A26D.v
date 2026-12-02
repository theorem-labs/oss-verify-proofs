(* [comment removed for export]


 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslPrimD ZArmsD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section A26D.
  Context {St : Type}.
  #[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
  #[local] Abbreviation MDS := (MD St bptr DslZlib.zt DslZlib.zobj).
  Implicit Types (d : DS) (st : St).

  Ltac mrun := unfold bindD, pureD, retD, mbind, mret; cbn [ITree.ebind ITree.bind fst snd].

  Definition u8D d : Z * DS := if d_fe d <=? d_pc d then (0, d) else (znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1)).
  Lemma dsl_u8_run : forall d st, (DslPrimD.dsl_u8 : MDS Z) d st = mret (u8D d) st.
  Proof. intros. reflexivity. Qed.

  Definition choiceD (n : N) d : N * DS := let '(b, d1) := u8D d in ((if (n =? 0)%N then 0%N else (Z.to_N b mod n)%N), d1).
  Lemma dsl_choice_run : forall n d st, (DslPrimD.dsl_choice n : MDS N) d st = mret (choiceD n d) st.
  Proof.
    intros. unfold DslPrimD.dsl_choice, choiceD, DslPrimD.dsl_u8. change (pureD _) with (pureD (T:=DslZlib.zt) (H:=DslZlib.zobj) (St:=St) u8D).
    mrun. destruct (u8D d) as [b d1]. reflexivity.
  Qed.

  Definition u16D d : Z * DS := let '(a, d1) := u8D d in let '(b, d2) := u8D d1 in (a + 256 * b, d2).
  Lemma dsl_u16_run : forall d st, (DslPrimD.dsl_u16 : MDS Z) d st = mret (u16D d) st.
  Proof.
    intros. unfold DslPrimD.dsl_u16, u16D, DslPrimD.dsl_u8. change (pureD _) with (pureD (T:=DslZlib.zt) (H:=DslZlib.zobj) (St:=St) u8D).
    mrun. destruct (u8D d) as [a d1]. mrun. destruct (u8D d1) as [b d2]. reflexivity.
  Qed.

  Definition boundedD (cap : N) d : N * DS :=
    let '(x, d1) := u16D d in
    let cap' := if (DSL_BUF_MAX Lz <? cap)%N then DSL_BUF_MAX Lz else cap in ((Z.to_N x mod (cap' + 1))%N, d1).
  Lemma dsl_bounded_run : forall cap d st, (DslPrimD.dsl_bounded Lz cap : MDS N) d st = mret (boundedD cap d) st.
  Proof.
    intros. unfold DslPrimD.dsl_bounded, boundedD. unfold bindD, retD, mbind. rewrite dsl_u16_run. unfold mret. cbn [ITree.ebind ITree.bind fst snd].
    destruct (u16D d) as [x d1]. reflexivity.
  Qed.

  Definition takeD (cap : N) d : list Z * DS :=
    let '(want, d1) := boundedD cap d in
    let avail := d_fe d1 - d_pc d1 in
    let w := if avail <? Z.of_N want then avail else Z.of_N want in
    let w := if w <? 0 then 0 else w in
    (zslice (d_pc d1) (d_pc d1 + w) (d_prog d1), sd_pc d1 (d_pc d1 + w)).
  Lemma dsl_take_run : forall cap d st, (DslPrimD.dsl_take Lz cap : MDS (list Z)) d st = mret (takeD cap d) st.
  Proof.
    intros. unfold DslPrimD.dsl_take, takeD. unfold bindD, mbind. rewrite dsl_bounded_run. unfold pureD, mret. cbn [ITree.ebind ITree.bind fst snd].
    destruct (boundedD cap d) as [want d1]. reflexivity.
  Qed.

  Definition fillD (n : N) d : list Z * DS := let '(bs, x) := fill_bytes (N.to_nat n) (d_rng d) [] in (bs, sd_rng d x).
  Lemma dsl_fill_run : forall n d st, (DslPrimD.dsl_fill n : MDS (list Z)) d st = mret (fillD n d) st.
  Proof. intros. reflexivity. Qed.

  Definition hgetD (kind : Z) d : option (N * handle DslZlib.zobj) * DS :=
    let '(start, d1) := choiceD (DSL_HANDLES Lz) d in
    (match hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start kind (d_h d1) with
     | None => None
     | Some slot => Some (slot, nthN slot (d_h d1) h_empty)
     end, d1).
  Lemma dsl_hget_run : forall kind d st, (DslPrimD.dsl_hget Lz kind : MDS _) d st = mret (hgetD kind d) st.
  Proof.
    intros. unfold DslPrimD.dsl_hget, hgetD. unfold bindD, mbind. rewrite dsl_choice_run. unfold pureD, mret. cbn [ITree.ebind ITree.bind fst snd].
    destruct (choiceD (DSL_HANDLES Lz) d) as [start d1]. destruct (hscan _ _ _ _ _ _); reflexivity.
  Qed.

  (** gs's [stageD] (ZArmsD) as one state function *)
  Definition stageDf (cap : N) (kind : Z) d : list Z * DS :=
    let '(pick, d1) := choiceD 3 d in
    let '(r, d2) :=
      (if ((pick =? 0)%N && negb (kind =? 0))%bool then
         let '(g, d2) := hgetD kind d1 in
         (match g with
          | Some (_, e) => match h_p e with
                           | Some o => let hn := h_n e in let hn := if Z.of_N cap <? hn then Z.of_N cap else hn in Some (zfirstn hn (zobj_bytes o))
                           | None => None
                           end
          | None => None
          end, d2)
       else (None, d1)) in
    match r with
    | Some bs => (bs, d2)
    | None => if (pick =? 1)%N then takeD cap d2
              else let '(n, d3) := boundedD cap d2 in if (n =? 0)%N then ([], d3) else fillD n d3
    end.
  Lemma stageD_run : forall cap kind d st, (stageD cap kind : MDS (list Z)) d st = mret (stageDf cap kind d) st.
  Proof.
    intros. unfold stageD, stageDf.
    (* the tail after [r] is known: shared by three branches *)
    assert (TAIL : forall (pick : N) (d2 : DS) st2,
      (if (pick =? 1)%N then DslPrimD.dsl_take Lz cap
       else bindD (DslPrimD.dsl_bounded Lz cap) (fun n => if (n =? 0)%N then retD [] else DslPrimD.dsl_fill n)) d2 st2
      = mret (if (pick =? 1)%N then takeD cap d2 else let '(n, d3) := boundedD cap d2 in if (n =? 0)%N then ([], d3) else fillD n d3) st2).
    { intros pick d2 st2. destruct (pick =? 1)%N; [apply dsl_take_run|].
      unfold bindD, mbind. rewrite dsl_bounded_run. unfold mret. cbn [ITree.ebind ITree.bind fst snd].
      destruct (boundedD cap d2) as [n d3]. cbn [fst snd]. destruct (n =? 0)%N; [reflexivity| apply dsl_fill_run]. }
    unfold bindD at 1. unfold mbind at 1. rewrite dsl_choice_run. unfold mret at 1. cbn [ITree.ebind ITree.bind fst snd].
    destruct (choiceD 3 d) as [pick d1]. cbn [fst snd].
    unfold bindD at 1. unfold mbind at 1.
    destruct ((pick =? 0)%N && negb (kind =? 0))%bool.
    - unfold bindD at 1. unfold mbind at 1. rewrite dsl_hget_run. unfold mret at 1. cbn [ITree.ebind ITree.bind fst snd].
      destruct (hgetD kind d1) as [g d2]. cbn [fst snd].
      destruct g as [[slot e]|].
      + destruct (h_p e) as [o|]; unfold retD, mret at 1; cbn [ITree.ebind ITree.bind fst snd]; [reflexivity| apply TAIL].
      + unfold retD, mret at 1; cbn [ITree.ebind ITree.bind fst snd]. apply TAIL.
    - unfold retD, mret at 1; cbn [ITree.ebind ITree.bind fst snd]. apply TAIL.
  Qed.
End A26D.

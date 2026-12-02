(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzReadM GzBytesS GzReadFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLdModelU.
Import ListNotations.
Open Scope Z_scope.

Definition rngb (x : Z) : Prop := 0 <= x < 256.

Lemma Forall_firstn_r : forall (A : Type) (P : A -> Prop) (n : nat) (l : list A), Forall P l -> Forall P (firstn n l).
Proof.
  intros A P n. induction n as [|n IH]; intros l H; [constructor|].
  destruct l as [|a l]; [constructor|]. inversion H; subst. cbn. constructor; [assumption | apply IH; assumption].
Qed.

Lemma Forall_skipn_r : forall (A : Type) (P : A -> Prop) (n : nat) (l : list A), Forall P l -> Forall P (skipn n l).
Proof.
  intros A P n. induction n as [|n IH]; intros l H; [exact H|].
  destruct l as [|a l]; [constructor|]. inversion H; subst. cbn. apply IH; assumption.
Qed.

Lemma Forall_repeat0 : forall n : nat, Forall rngb (repeat 0 n).
Proof.
  induction n as [|n IH]; cbn; [constructor | constructor; [unfold rngb; lia | exact IH]].
Qed.

Lemma file_copy_out_rng : forall s pos n,
  Forall rngb (SysState.s_bytes s) -> Forall rngb (SysState.file_copy_out s pos n).
Proof.
  intros s pos n H. unfold SysState.file_copy_out, SysState.slice. apply Forall_app. split.
  - apply Forall_firstn_r. apply Forall_skipn_r. exact H.
  - apply Forall_repeat0.
Qed.

Lemma sys_read_keep : forall s e fd n bn,
  SysState.s_bytes (snd (SysState.sys_read s e fd n bn)) = SysState.s_bytes s
  /\ (Forall rngb (SysState.s_bytes s) -> Forall rngb (snd (fst (SysState.sys_read s e fd n bn)))).
Proof.
  intros s e fd n bn. unfold SysState.sys_read.
  destruct (SysState.tick s SysState.K_READ) as [en s1] eqn:T.
  assert (B1 : SysState.s_bytes s1 = SysState.s_bytes s).
  { unfold SysState.tick, SysState.with_counts in T. injection T as _ <-. reflexivity. }
  destruct (SysState.desc_of s1 fd) as [d|].
  2: { cbn [fst snd]. split; [exact B1 | intros _; constructor]. }
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    cbn [fst snd SysState.s_bytes SysState.set_slot SysState.with_fds];
    (split; [ first [ exact B1 | unfold SysState.set_slot, SysState.with_fds; cbn [SysState.s_bytes]; exact B1 ]
            | intros H; rewrite <- B1 in H; first [ constructor | apply file_copy_out_rng; exact H ] ]).
Qed.

Lemma load_pure_rng : forall f s e fd len acc,
  Forall rngb (SysState.s_bytes s) -> Forall rngb acc ->
  let '(_, bytes, s', _) := GzLdModelU.load_pure f s e fd len acc in
  Forall rngb bytes /\ SysState.s_bytes s' = SysState.s_bytes s.
Proof.
  induction f as [|f IH]; intros s e fd len acc HS HA; cbn [GzLdModelU.load_pure].
  - split; [exact HA | reflexivity].
  - pose proof (sys_read_keep s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false) as [K1 K2].
    destruct (SysState.sys_read s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false)
      as [[[r e'] bs] s'] eqn:RD.
    cbn [fst snd] in K1, K2.
    destruct (r <=? 0); [split; [exact HA | exact K1] |].
    destruct (Z.of_nat (length acc) + r <? len).
    + specialize (IH s' e' fd len (acc ++ bs) ltac:(rewrite K1; exact HS)
                    ltac:(apply Forall_app; split; [exact HA | exact (K2 HS)])).
      revert IH. destruct (GzLdModelU.load_pure f s' e' fd len (acc ++ bs)) as [[[r2 b2] s2] e2].
      intros [IH1 IH2]. split; [exact IH1 | rewrite IH2; exact K1].
    + split; [apply Forall_app; split; [exact HA | exact (K2 HS)] | exact K1].
Qed.

 
Lemma load_pure_bytes_wf : forall f s e fd len,
  SysState.sys_wf s ->
  let '(_, bytes, _, _) := GzLdModelU.load_pure f s e fd len [] in Forall rngb bytes.
Proof.
  intros f s e fd len WF. destruct WF as (_ & HB & _).
  pose proof (load_pure_rng f s e fd len [] HB (Forall_nil _)) as H.
  revert H. destruct (GzLdModelU.load_pure f s e fd len []) as [[[r b] s'] e']. intros [H _]. exact H.
Qed.

Ltac zbool_clean :=
  repeat match goal with
  | H : (_ && _)%bool = true |- _ => apply andb_prop in H; destruct H
  | H : (_ && _)%bool = false |- _ => clear H
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
  | H : (_ >? _) = true |- _ => rewrite Z.gtb_ltb in H
  | H : (_ >? _) = false |- _ => rewrite Z.gtb_ltb in H
  | H : (_ >=? _) = true |- _ => rewrite Z.geb_leb in H
  | H : (_ >=? _) = false |- _ => rewrite Z.geb_leb in H
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
  | H : negb _ = _ |- _ => clear H
  | H : SysState.nonblock _ = _ |- _ => clear H
  end.

Lemma short_count_pos : forall m arg, 2 <= m -> 1 <= SysState.short_count m arg.
Proof.
  intros m arg Hm. unfold SysState.short_count. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c eqn:? end; zbool_clean; lia.
Qed.

Lemma file_copy_out_zero : forall s pos k, 0 <= k -> k <= 0 -> SysState.file_copy_out s pos k = [].
Proof.
  intros s pos k H0 H1. assert (k = 0) as -> by lia.
  unfold SysState.file_copy_out, SysState.slice, SysState.zmin.
  destruct (pos <? SysState.FILE_MAX) eqn:E1; [| reflexivity].
  destruct (SysState.FILE_MAX - pos <? 0) eqn:E2; zbool_clean; [lia | reflexivity].
Qed.

 
Lemma sys_read_nonpos_nil : forall s e fd n bn, 0 <= n ->
  fst (fst (fst (SysState.sys_read s e fd n bn))) <= 0 -> snd (fst (SysState.sys_read s e fd n bn)) = [].
Proof.
  intros s e fd n bn Hn. unfold SysState.sys_read.
  destruct (SysState.tick s SysState.K_READ) as [en s1].
  destruct (SysState.desc_of s1 fd) as [d|]; [| intros _; reflexivity].
  cbv beta zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c eqn:? end;
    cbn [fst snd]; intros Hr; try reflexivity; zbool_clean.
  all: first [ match goal with Hr : SysState.short_count ?M ?A <= 0 |- _ =>
                 assert (HSC := short_count_pos M A ltac:(lia)); lia end
             | apply file_copy_out_zero; [lia | exact Hr]
             | unfold SysState.MAX_RW_COUNT in Hr; lia ].
Qed.

 
Lemma write_at_bytes_ok : forall (bi : N) (ii bs : list Z) (i : nat),
  GzBytesS.buf_bytes_ok (Some (bi, ii)) -> Forall rngb bs -> (i + length bs <= length ii)%nat ->
  GzBytesS.buf_bytes_ok (Some (bi, GzReadM.write_at ii i bs)).
Proof.
  intros bi ii bs i H1 H2 HL. cbn [GzBytesS.buf_bytes_ok] in *.
  rewrite (GzReadFacts.write_at_eq ii i bs HL).
  apply Forall_app; split; [apply Forall_firstn_r; exact H1|].
  apply Forall_app; split; [exact H2 | apply Forall_skipn_r; exact H1].
Qed.

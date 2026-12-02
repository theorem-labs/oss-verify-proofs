(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzReadM GzReadFacts GzBytesL GzReadRun ZHooksS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
Import ListNotations. Local Open Scope Z_scope.
Local Notation count b:=(Z.of_nat (length b)).
Definition contents g ii got:=GzReadM.write_at (GzReadFacts.gz_avail_ii g ii) (Z.to_nat (gz_avail_in g)) got.
Definition result_flag (again:bool) g bi ii r got:=gz_set_next_in (GpBuf 0) (gz_set_avail_in (gz_avail_in g+count got)
  (gz_set_in (Some (bi,contents g ii got)) (gz_set_eof (if r=?0 then 1 else 0) (gz_set_again (if again then 1 else 0) g)))).
Definition result := result_flag false.

Lemma run strerr garb g bi ii t sc cfg s e l r got sy er :
  let n:=gz_size g-gz_avail_in g in (gz_err g=0 \/ gz_err g= -5) -> gz_eof g=0 -> gz_in g=Some (bi,ii) ->
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] s 0=(r,got,sy,er) -> 0<=r ->
  GzReadM.gz_avail_m strerr (@GzErrorS.gz_error_h) (ZHooksS.hooksS garb) g (ZHooksS.mkGS t sc cfg s e l)
  =Prog.MRet ((0,result g bi ii r got),ZHooksS.mkGS t sc cfg sy er l).
Proof.
  intros n errors eof input eval nonneg.
  destruct (GzReadFacts.gz_avail_m_load strerr _ (ZHooksS.hooksS garb) g bi ii (ZHooksS.mkGS t sc cfg s e l)
     errors eof input) as (k & bind & tail). rewrite bind; fold n.
  set (gc:=gz_set_in (Some (bi,GzReadFacts.gz_avail_ii g ii)) g).
  destruct (Z.eq_dec r 0) as [zero|positive].
  - rewrite (GzLoadKitP.gz_load_m_run_eof strerr _ garb gc n t sc cfg s e l r got sy er eval zero).
    cbn [Prog.mbind];rewrite tail. unfold result,result_flag;subst r;reflexivity.
  - rewrite (GzLoadKitP.gz_load_m_run_ok strerr _ garb gc n t sc cfg s e l r got sy er eval ltac:(lia)).
    cbn [Prog.mbind];rewrite tail. unfold result,result_flag;rewrite (proj2 (Z.eqb_neq _ _) positive).
    destruct g;cbn in eof;subst;reflexivity.
Qed.

Definition accepted r er (got:list Z) := 0<=r \/ (r= -1 /\ er=11 /\ got<>[]).
Lemma run_accepted strerr garb g bi ii t sc cfg s e l r got sy er :
  let n:=gz_size g-gz_avail_in g in (gz_err g=0 \/ gz_err g= -5) -> gz_eof g=0 -> gz_in g=Some (bi,ii) ->
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] s 0=(r,got,sy,er) -> accepted r er got ->
  GzReadM.gz_avail_m strerr (@GzErrorS.gz_error_h) (ZHooksS.hooksS garb) g (ZHooksS.mkGS t sc cfg s e l)
  =Prog.MRet ((0,result_flag (r<?0) g bi ii r got),ZHooksS.mkGS t sc cfg sy er l).
Proof.
  intros n errors eof input eval [pos|(-> & -> & more)].
  - rewrite (proj2 (Z.ltb_ge r 0) pos);exact (run strerr garb g bi ii t sc cfg s e l r got sy er errors eof input eval pos).
  - destruct (GzReadFacts.gz_avail_m_load strerr _ (ZHooksS.hooksS garb) g bi ii (ZHooksS.mkGS t sc cfg s e l)
       errors eof input) as (k & bind & tail). rewrite bind;fold n.
    set (gc:=gz_set_in (Some (bi,GzReadFacts.gz_avail_ii g ii)) g).
    rewrite (GzLoadKitP.gz_load_m_run_again strerr _ garb gc n t sc cfg s e l (-1) got sy 11 eval ltac:(lia) eq_refl more).
    cbn [Prog.mbind];rewrite tail. destruct g;cbn in eof;subst;reflexivity.
Qed.

Lemma read_bounds fuel fd n acc s e r got sy er :
  0<=count acc<=n -> SysState.sys_wf s ->
  GzLoadKitP.load_run fuel fd n acc s e=(r,got,sy,er) -> Forall (fun b:Z=>0<=b<256) acc ->
  count got<=n /\ Forall (fun b:Z=>0<=b<256) got.
Proof.
  intros range wf eval bytes.
  pose proof (GzLoadKitP.gz_load_loop_run ZHooksD.G0 fuel fd n acc 0 0 [] s e []) as loop. rewrite eval in loop.
  split;[eapply GzReadFacts.gz_load_loop_len;[lia|exact (proj2 range)|exact loop]|].
  pose proof (GzBytesL.gbo_gz_load_loop (ZHooksS.hooksS ZHooksD.G0) _ (GzBytesL.hooksS_read_bytes ZHooksD.G0)
     fuel fd n acc bytes) as good.
  exact (proj1 (good (ZHooksS.mkGS 0 0 [] s e []) (r,got) _ (GzBytesL.sys_wf_s_bytes s wf) loop)).
Qed.

Lemma lengths g ii got: length (contents g ii got)=length ii.
Proof. unfold contents; rewrite GzReadFacts.write_at_length;apply GzReadFacts.gz_avail_ii_length. Qed.

Lemma ranges_flag (again:bool) g bi ii r got: gz_ranges g -> gz_in g=Some (bi,ii) ->
   0<=gz_avail_in g+count got<=gz_size g -> Forall (fun b:Z=>0<=b<256) got -> gz_ranges (result_flag again g bi ii r got).
Proof.
  intros old input size new. unfold gz_ranges in old |- *.
  destruct old as (? & ? & ? & ? & sized & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & bytes & ?).
  unfold gz_bytes_ok in bytes. destruct bytes as (path & msg & orig & out);rewrite input in orig.
  assert (all:Forall (fun b:Z=>0<=b<256) (contents g ii got)).
  { apply GzBytesL.ub_write_at;[|exact new]. unfold GzReadFacts.gz_avail_ii.
    destruct (gz_avail_in g=?0);[exact orig|]. destruct (gz_next_in g) as [q|x];try exact orig.
    destruct (q=?0);try exact orig. apply GzBytesL.ub_fwd_copy;exact orig. }
  unfold result_flag, gz_bytes_ok;cbn; repeat split;first [assumption|unfold gz_s32,gz_u32 in *;destruct (r=?0),again;lia|intuition].
  all: unfold gz_s64,gz_posbound in *;cbn;intuition lia.
Qed.

Lemma ranges g bi ii r got: gz_ranges g -> gz_in g=Some (bi,ii) ->
   0<=gz_avail_in g+count got<=gz_size g -> Forall (fun b:Z=>0<=b<256) got -> gz_ranges (result g bi ii r got).
Proof. apply (ranges_flag false). Qed.

Lemma live g bi ii r got: gz_in_live (result g bi ii r got)=(0,gz_avail_in g+count got).
Proof. unfold gz_in_live,result,result_flag;cbn. destruct (gz_avail_in g+count got=?0) eqn:e;[now apply Z.eqb_eq in e;rewrite e|reflexivity]. Qed.

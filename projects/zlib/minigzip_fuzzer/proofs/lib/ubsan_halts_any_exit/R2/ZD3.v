(** * R2.ZD3 — istep_ok and istep_prog for gz_look's sessions (pc-inflate, 2026-11-03; R2's D)

    [z_istep]: in a session from [i0 j p] whose codes so far are all Z_OK / Z_BUF_ERROR, the next call (room > 0)
    consumes 0 .. |unread ++ extra| bytes, writes at most the room, makes progress when it answers Z_OK, and answers
    Z_BUF_ERROR only with nothing to read. That is        's istep_fit and istep_prog (MgRInv) in ZRun's vocabulary.
    - [sess_inv]: such a session ends at a handle INV-related (Z5Sess) to some slow handle. Its run equals its granted
      twin (Z5Den.split_den), since a denied window answer that matters gives a code that is not Z_OK / Z_BUF_ERROR
      ([denied_not_okc], ZD2.den_rc); the granted run keeps INV ([run_inv], Z5Sess.step5 at every call).
    - [one_step]: the bounds are ZD2.zi_bounds; the progress is ZD2.zs_prog moved over by step5. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms Inflate
  HarnessFacts InflateInvCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.R2 Require Import ZSem ZS2Defs ZS2Defs3 ZS2Defs4 ZS2Defs5 ZS2iH ZS2m ZS2e ZRun
  ZRet ZB3Null Z5Dead Z5Leave Z5Sess Z5Den ZD2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.R2 Require ZS2n Z5Z1 Z5Fin Z5Close ZLeaveUI ZD0.
Import ListNotations.
Local Open Scope Z_scope.

(** Z5Sess's hypotheses, discharged:        's traversal facts *)
Lemma trav4_ok : ZS2n.T_GZ /\ ZS2n.T_PH /\ ZS2n.T_PHC /\ ZS2n.T_KEEP.
Proof.
  destruct Z5Close.TRAV14_ok as (T1 & T2 & T3 & _ & _ & _ & _ & _ & _ & T10 & _).
  split; [exact T1|]. split; [exact T2|]. split; [exact T3 | exact T10].
Qed.

Definition zokc (c : Z) : Prop := c = Z_OK \/ c = Z_BUF_ERROR.

Lemma zokc_not_rcode : forall c, zokc c -> ~ RCODE c.
Proof. intros c [-> | ->] [X | [X | X]]; cbv in X; discriminate X. Qed.

Lemma zokc_all : forall l, Forall zokc l -> Forall (fun c => ~ RCODE c) l.
Proof. intros l H. eapply Forall_impl; [| exact H]. exact zokc_not_rcode. Qed.

Check 7001%nat.

Section Sess.
Context {ptr : Type}.

Lemma step5' : forall (ir is : istate ptr) inb ao a ir1 ur or rcr mr is1 us os rcs ms, INV ir is -> a <> None ->
  zi_step ir inb ao a = (ir1, ur, or, rcr, mr) -> zs_step is inb ao a = (is1, us, os, rcs, ms) ->
  (RCODE rcs /\ rcr = rcs) \/ (ur = us /\ or = os /\ rcr = rcs /\ INV ir1 is1).
Proof.
  intros ir is inb ao a ir1 ur or rcr mr is1 us os rcs ms I Ha Er Es.
  destruct trav4_ok as (G & P & C & K).
  eapply step5;
    first [ exact ZLeaveUI.leave_ui | exact G | exact P | exact C | exact K | exact I | exact Ha | exact Er
          | exact Es ].
Qed.

Check 7002%nat.

Lemma inv_facts : forall (ir is : istate ptr), INV ir is ->
  UI (ii_x ir) /\ is_wbits (ii_x ir) = 15 /\ zsok (ii_z ir) /\ SIz (ii_x is) /\ zsok (ii_z is).
Proof.
  intros ir is ((D & Zm & _ & _) & SIs & UIr & ZSs).
  destruct (DDb_keep _ _ D) as (_ & Wb & _).
  pose proof SIs as (_ & _ & Ws).
  split; [exact UIr|]. split; [rewrite Wb; exact Ws|]. split; [exact (zsok_zsm _ _ Zm ZSs)|].
  split; [exact SIs | exact ZSs].
Qed.

(** INV along a granted run whose codes are not return codes *)
Lemma run_inv : forall ops (ir is : istate ptr) u ir' ur codes outs,
  INV ir is -> Forall (fun o => zop_alloc o <> None) ops ->
  zi_run ir u ops = (ir', ur, codes, outs) -> Forall (fun c => ~ RCODE c) codes ->
  exists is', INV ir' is'.
Proof.
  induction ops as [|o ops IH]; intros ir is u ir' ur codes outs I Ha Er Hc.
  - cbn in Er. injection Er as <- _ _ _. exists is. exact I.
  - cbn [zi_run] in Er. revert Er.
    destruct (zi_step ir (u ++ zop_extra o) (zop_ao o) (zop_alloc o)) as [[[[ir1 ur1] or1] rcr1] mr1] eqn:Sr.
    destruct (zs_step is (u ++ zop_extra o) (zop_ao o) (zop_alloc o)) as [[[[is1 us1] os1] rcs1] ms1] eqn:Ss.
    cbv beta iota.
    destruct (zi_run ir1 (skipn (Z.to_nat ur1) (u ++ zop_extra o)) ops) as [[[ir2 ur2] cr2] or2] eqn:Rr.
    cbv beta iota. intros Er. injection Er as <- _ <- _.
    inversion Ha as [|? ? Ha1 Ha2]; subst. inversion Hc as [|? ? Hc1 Hc2]; subst.
    destruct (step5' ir is _ _ _ ir1 ur1 or1 rcr1 mr1 is1 us1 os1 rcs1 ms1 I Ha1 Sr Ss) as [(R & E) | (_ & _ & _ & I1)].
    + exfalso. apply Hc1. rewrite E. exact R.
    + exact (IH ir1 is1 _ ir2 ur2 cr2 or2 I1 Ha2 Rr Hc2).
Qed.

Check 7003%nat.

(** A call that asks for the window and is told NULL answers Z_MEM_ERROR or a return code *)
Lemma denied_not_okc : forall (ir is : istate ptr) inb ao ir' used outb rc m, INV ir is -> ii_w ir = None ->
  (exists n, snd (inflate_p ivar_ref None (ii_x ir) (izc ir inb ao) Z_NO_FLUSH) = Some n) ->
  zi_step ir inb ao None = (ir', used, outb, rc, m) -> ~ zokc rc.
Proof.
  intros ir is inb ao ir' used outb rc m I W (n & A) E.
  destruct (inv_facts _ _ I) as (UIr & _).
  unfold zi_step in E. destruct (izc_ok inb ao) eqn:Hok; cbn [negb] in E.
  2: { injection E as _ _ _ <- _. intros [X | X]; cbv in X; discriminate X. }
  cbv zeta in E. rewrite W in E. rewrite A in E.
  pose proof (den_rc ivar_ref (ii_x ir) (izc ir inb ao) Z_NO_FLUSH (UI_chk_false _ UIr)) as D.
  unfold ifin in E. destruct (inflate_den ivar_ref (ii_x ir) (izc ir inb ao) Z_NO_FLUSH) as [s' zr] eqn:Ed.
  try rewrite Ed in D. cbn [snd] in D. cbv beta iota zeta in E. injection E as _ _ _ <- _.
  intros [X | X]; rewrite X in D; destruct D as [Y | [Y | [Y | Y]]]; cbv in Y; discriminate Y.
Qed.

Check 7004%nat.

(** One call from an INV handle with room > 0 *)
Theorem one_step : forall (ir is : istate ptr) inb ao a ir' used outb rc m, INV ir is -> 0 < ao ->
  zi_step ir inb ao a = (ir', used, outb, rc, m) ->
  (0 <= used <= zlength inb /\ zlength outb <= ao)
  /\ (rc = Z_OK -> 0 < used \/ 0 < zlength outb) /\ (rc = Z_BUF_ERROR -> inb = []).
Proof.
  intros ir is inb ao a ir' used outb rc m I Hao E.
  destruct (inv_facts _ _ I) as (UIr & Wb & ZSr & SIs & ZSs).
  split; [exact (zi_bounds ir inb ao a ir' used outb rc m UIr Wb ZSr ltac:(lia) E)|].
  assert (G : forall pw jw, zi_step ir inb ao (Some (pw, jw)) = (ir', used, outb, rc, m) ->
                (rc = Z_OK -> 0 < used \/ 0 < zlength outb) /\ (rc = Z_BUF_ERROR -> inb = [])).
  { intros pw jw E1.
    destruct (zs_step is inb ao (Some (pw, jw))) as [[[[is1 us] os] rcs] ms] eqn:Es.
    destruct (step5' ir is inb ao (Some (pw, jw)) ir' used outb rc m is1 us os rcs ms I ltac:(discriminate) E1 Es)
      as [(R & Erc) | (E2 & E3 & E4 & _)].
    - rewrite Erc. split; intros X; exfalso; rewrite X in R; destruct R as [Y | [Y | Y]]; cbv in Y; discriminate Y.
    - subst us os rcs. exact (zs_prog is inb ao pw jw is1 used outb rc ms SIs ZSs Hao Es). }
  destruct a as [[pw jw] |]; [exact (G pw jw E)|].
  destruct (ii_w ir) as [w |] eqn:W.
  { rewrite (zi_step_alloc_irrel ir inb ao None (Some (ii_s ir, [])) ltac:(left; rewrite W; discriminate)) in E.
    exact (G _ _ E). }
  destruct (snd (inflate_p ivar_ref None (ii_x ir) (izc ir inb ao) Z_NO_FLUSH)) as [n |] eqn:A.
  2: { rewrite (zi_step_alloc_irrel ir inb ao None (Some (ii_s ir, [])) (or_intror A)) in E. exact (G _ _ E). }
  pose proof (denied_not_okc ir is inb ao ir' used outb rc m I W (ex_intro _ n A) E) as N.
  split; intros X; exfalso; apply N; [left | right]; exact X.
Qed.

Check 7005%nat.

(** The session invariant on Z_OK / Z_BUF_ERROR sessions from gz_look's handle *)
Theorem sess_inv : forall j (p : ptr) ops i u codes outs,
  zi_run (i0 j p) [] ops = (i, u, codes, outs) -> Forall zokc codes -> exists is, INV i is.
Proof.
  intros j p ops i u codes outs E Hc.
  assert (I0 : INV (i0 j p) (i0 j p)) by (eapply Z5Z1.INV_i0; intros; apply ZD0.UI0_ok).
  destruct (split_den (p, []) ops (i0 j p) [])
    as [Eg | (ops1 & o & ops2 & n & i1 & u1 & c1 & o1 & -> & Al & R1 & R1g & W1 & A1)].
  - rewrite Eg in E.
    exact (run_inv _ _ _ _ _ _ _ _ I0 (grant_some _ _) E (zokc_all _ Hc)).
  - exfalso. rewrite zi_run_app, R1 in E. cbn [zi_run] in E. revert E.
    destruct (zi_step i1 (u1 ++ zop_extra o) (zop_ao o) (zop_alloc o)) as [[[[i2 us] ob] rc] m] eqn:S1.
    cbv beta iota.
    destruct (zi_run i2 (skipn (Z.to_nat us) (u1 ++ zop_extra o)) ops2) as [[[i3 u3] c3] o3].
    cbv beta iota. intros E. injection E as _ _ Ec _. subst codes.
    apply Forall_app in Hc as (Hc1 & Hc2). inversion Hc2 as [|? ? Hrc _]; subst.
    destruct (run_inv _ (i0 j p) (i0 j p) [] i1 u1 c1 o1 I0 (grant_some _ _) R1g (zokc_all _ Hc1)) as (is1 & I1).
    rewrite Al in S1.
    exact (denied_not_okc i1 is1 _ _ i2 us ob rc m I1 W1 (ex_intro _ n A1) S1 Hrc).
Qed.

Check 7006%nat.

(**        's istep_fit and istep_prog, in ZRun's words *)
Theorem z_istep : forall j (p : ptr) ops i u codes outs o i' used outb rc m,
  zi_run (i0 j p) [] ops = (i, u, codes, outs) -> 0 < zop_ao o -> Forall zokc codes ->
  zi_step i (u ++ zop_extra o) (zop_ao o) (zop_alloc o) = (i', used, outb, rc, m) ->
  (0 <= used <= zlength (u ++ zop_extra o) /\ zlength outb <= zop_ao o)
  /\ (rc = Z_OK -> 0 < used \/ 0 < zlength outb) /\ (rc = Z_BUF_ERROR -> u ++ zop_extra o = []).
Proof.
  intros j p ops i u codes outs o i' used outb rc m E Hao Hc S.
  destruct (sess_inv j p ops i u codes outs E Hc) as (is & I).
  exact (one_step i is _ _ _ i' used outb rc m I Hao S).
Qed.

End Sess.

Check 7007%nat.

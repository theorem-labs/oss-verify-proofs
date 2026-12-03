(* U twin of           (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZS2e — the slow machine's session, and S2 in Z1's form (pc-inflate,           ; Z1's S2, piece 4)

    [zs_step] / [zs_run] are ZRun's [zi_step] / [zi_run] with [ivar_slow] for [ivar_ref], word for word.
    [S2_stmt] is Z1's statement for them, for sessions whose window answers are all granted (a denied answer ends the
    session in MEM,        's ZB3Null; Z1's final step joins the two).
    [S2_of_step]: S2 follows from a per-call step lemma over a boundary invariant [CB] (the induction over the ops). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRun.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section Session.
Context {ptr : Type}.

Definition zs_step (i : istate ptr) (inb : list Z) (ao : Z) (a : option (ptr * list Z))
    : istate ptr * Z * list Z * Z * option (list Z) :=
  if negb (izc_ok inb ao) then (i, 0, [], Z_STREAM_ERROR, None) else
  let zc := izc i inb ao in
  let r0 := inflate_p ivar_slow None (ii_x i) zc Z_NO_FLUSH in
  match ii_w i with
  | Some _ => ifin i (ii_w i) (fst r0)
  | None =>
      match snd r0 with
      | Some n =>
          match a with
          | Some (pw, jw) => ifin i (Some pw) (fst (inflate_p ivar_slow (Some (IB_WINDOW, jorc jw)) (ii_x i) zc Z_NO_FLUSH))
          | None => ifin i None (inflate_den ivar_slow (ii_x i) zc Z_NO_FLUSH)
          end
      | None => ifin i None (fst r0)
      end
  end.

Fixpoint zs_run (i : istate ptr) (u : list Z) (ops : list (@ziop ptr)) : istate ptr * list Z * list Z * list Z :=
  match ops with
  | [] => (i, u, [], [])
  | o :: ops' =>
      let inb := u ++ zop_extra o in
      let '(i1, used, outb, rc, _) := zs_step i inb (zop_ao o) (zop_alloc o) in
      let '(i2, u2, codes, out) := zs_run i1 (skipn (Z.to_nat used) inb) ops' in
      (i2, u2, rc :: codes, outb ++ out)
  end.

(** The one slow call on all of F. *)
Definition zsdec31 (j : list Z) (p : ptr) (F x : list Z) : Prop :=
  forall a : ptr * list Z, exists i1 msg,
    zs_step (i0 j p) F (zlength x) (Some a) = (i1, zlength F, x, Z_STREAM_END, msg).

(** S2 in Z1's form, for sessions with every window answer granted. *)
Definition S2_stmt : Prop :=
  forall (F x : list Z) (j : list Z) (p : ptr) (ops : list ziop) (i' : istate ptr) (u codes outs : list Z),
    zsdec31 j p F x ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < 2 ^ 32 ->
    (exists rest, zi_fed ops ++ rest = F) ->
    Forall (fun o => 0 < zop_ao o < 2 ^ 32) ops ->
    Forall (fun o => zlength x + zop_ao o < 2 ^ 32) ops ->
    Forall (fun o => zop_alloc o <> None) ops ->
    zs_run (i0 j p) [] ops = (i', u, codes, outs) ->
    Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes
    /\ (exists y, outs ++ y = x)
    /\ (In Z_STREAM_END codes -> outs = x /\ u = [] /\ zi_fed ops = F)
    /\ (zi_fed ops = F -> u = [] -> In Z_STREAM_END codes).

(** ** The induction over the ops, from a per-call step *)

Section Induction.
  Variables (F x : list Z).
  (** [CB i u A B]: the session is at a call boundary with [A] bytes of F consumed, [u] the next unread bytes, and
      [B] bytes of x written. *)
  Variable CB : istate ptr -> list Z -> Z -> Z -> Prop.
  (** After the end the session stays ended: [CE i u] (state DONE, nothing unread). *)
  Variable CE : istate ptr -> list Z -> Prop.
  (** [AOk ao]: the rooms the session's calls may ask for (in S2: [0 < ao] and [|x| + ao] below the big room). *)
  Variable AOk : Z -> Prop.

  Definition next_of (A : Z) (u extra : list Z) : Prop :=
    0 <= A /\ A + zlength (u ++ extra) <= zlength F /\ firstn (length (u ++ extra)) (skipn (Z.to_nat A) F) = u ++ extra.

  Hypothesis STEP : forall i u A B extra ao pw jw,
    CB i u A B -> next_of A u extra -> AOk ao ->
    let '(i1, used, outb, rc, _) := zs_step i (u ++ extra) ao (Some (pw, jw)) in
    0 <= used <= zlength (u ++ extra)
    /\ firstn (length outb) (skipn (Z.to_nat B) x) = outb /\ B + zlength outb <= zlength x
    /\ ((rc = Z_OK \/ rc = Z_BUF_ERROR) /\ CB i1 (skipn (Z.to_nat used) (u ++ extra)) (A + used) (B + zlength outb)
        /\ (A + zlength (u ++ extra) = zlength F -> used = zlength (u ++ extra) -> False)
        \/ rc = Z_STREAM_END /\ A + used = zlength F /\ used = zlength (u ++ extra) /\ B + zlength outb = zlength x
           /\ CE i1 (skipn (Z.to_nat used) (u ++ extra))).
  Hypothesis STEP_END : forall i ao pw jw, CE i [] -> AOk ao ->
    let '(i1, used, outb, rc, _) := zs_step i [] ao (Some (pw, jw)) in
    used = 0 /\ outb = [] /\ rc = Z_STREAM_END /\ CE i1 [].
  Hypothesis CB_lt : forall i u A B, CB i u A B -> u = [] -> A < zlength F.

  Lemma zlength_skipn_le : forall (l : list Z) n, 0 <= n <= zlength l -> zlength (skipn (Z.to_nat n) l) = zlength l - n.
  Proof.
    intros l n Hn. unfold zlength in *. rewrite length_skipn. lia.
  Qed.

  (** After the end: every call answers the end, with nothing read or written. *)
  Lemma run_end : forall ops i i' u' codes outs, CE i [] -> Forall (fun o => zop_extra o = []) ops ->
    Forall (fun o => zop_alloc o <> None) ops -> Forall (fun o => AOk (zop_ao o)) ops ->
    zs_run i [] ops = (i', u', codes, outs) -> Forall (fun c => c = Z_STREAM_END) codes /\ outs = [] /\ u' = [].
  Proof.
    induction ops as [|o ops IH]; intros i i' u' codes outs C Hx Ha Hk E.
    - cbn [zs_run] in E. injection E as <- <- <- <-. split; [constructor | split; reflexivity].
    - inversion Hx as [|o' os' Ho Hos]; subst. inversion Ha as [|o' os' Hao Haos]; subst.
      inversion Hk as [|o' os' Hko Hkos]; subst.
      destruct (zop_alloc o) as [[pw jw]|] eqn:Al; [| contradiction].
      cbn [zs_run] in E. rewrite Ho, app_nil_r, Al in E.
      pose proof (STEP_END i (zop_ao o) pw jw C Hko) as SE.
      destruct (zs_step i [] (zop_ao o) (Some (pw, jw))) as [[[[i1 used] outb] rc] msg].
      destruct SE as (-> & -> & -> & C1).
      cbn -[zs_run zs_step] in E. change (skipn (Z.to_nat 0) (@nil Z)) with (@nil Z) in E.
      destruct (zs_run i1 [] ops) as [[[i2 u2] codes2] out2] eqn:E2.
      cbn -[zs_run zs_step] in E. injection E as <- <- <- <-.
      destruct (IH i1 i2 u2 codes2 out2 C1 Hos Haos Hkos E2) as (H1 & H2 & H3).
      split; [constructor; [reflexivity | exact H1]|]. split; [rewrite H2; reflexivity | exact H3].
  Qed.

  Hypothesis CB_B : forall i u A B, CB i u A B -> 0 <= B <= zlength x.

  (** List facts *)
  Lemma firstn_app_prefix : forall (l a b : list Z), firstn (length (a ++ b)) l = a ++ b -> firstn (length a) l = a.
  Proof.
    intros l a b H. assert (H' : firstn (length a) (firstn (length (a ++ b)) l) = firstn (length a) (a ++ b))
      by (rewrite H; reflexivity).
    rewrite firstn_firstn, length_app in H'. replace (Nat.min (length a) (length a + length b)) with (length a) in H' by lia.
    rewrite H'. rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity.
  Qed.

  Lemma firstn_skipn_shift : forall (l a b : list Z) n k, (k <= length a)%nat ->
    firstn (length (a ++ b)) (skipn n l) = a ++ b ->
    firstn (length (skipn k a ++ b)) (skipn (n + k) l) = skipn k a ++ b.
  Proof.
    intros l a b n k Hk H. replace (n + k)%nat with (k + n)%nat by lia. rewrite <- skipn_skipn.
    assert (E : skipn n l = (a ++ b) ++ skipn (length (a ++ b)) (skipn n l))
      by (rewrite <- H at 1; symmetry; apply firstn_skipn).
    rewrite E, <- app_assoc, skipn_app.
    replace (k - length a)%nat with O by lia. rewrite skipn_O.
    rewrite app_assoc, firstn_app, length_app, length_skipn.
    replace (length a - k + length b - (length a - k + length b))%nat with O by lia.
    rewrite firstn_O, app_nil_r, firstn_all2 by (rewrite length_app, length_skipn; lia). reflexivity.
  Qed.

  Lemma firstn_skipn_join : forall (l a b : list Z) n, firstn (length a) (skipn n l) = a ->
    firstn (length b) (skipn (n + length a) l) = b -> firstn (length (a ++ b)) (skipn n l) = a ++ b.
  Proof.
    intros l a b n Ha Hb.
    rewrite <- (firstn_skipn (length a) (skipn n l)). rewrite Ha, skipn_skipn.
    replace (length a + n)%nat with (n + length a)%nat by lia.
    rewrite length_app, firstn_app. replace (length a + length b - length a)%nat with (length b) by lia.
    rewrite Hb, firstn_all2 by lia. reflexivity.
  Qed.

  Lemma fed_nil : forall ops, zlength (zi_fed ops) = 0 -> Forall (fun o : @ziop ptr => zop_extra o = []) ops.
  Proof.
    induction ops as [|o ops IH]; intros H; [constructor|].
    unfold zi_fed in H. cbn [map concat] in H. rewrite zlength_app in H.
    pose proof (zlength_nonneg (zop_extra o)). pose proof (zlength_nonneg (concat (map zop_extra ops))).
    constructor.
    - destruct (zop_extra o) as [|b l] eqn:Eo; [reflexivity|]. rewrite zlength_cons in *. pose proof (zlength_nonneg l). lia.
    - apply IH. unfold zi_fed. lia.
  Qed.

  Theorem run_inv : forall ops i u A B i' u' codes outs,
    CB i u A B -> 0 <= A -> A + zlength u + zlength (zi_fed ops) <= zlength F ->
    firstn (length (u ++ zi_fed ops)) (skipn (Z.to_nat A) F) = u ++ zi_fed ops ->
    Forall (fun o => AOk (zop_ao o)) ops -> Forall (fun o => zop_alloc o <> None) ops ->
    zs_run i u ops = (i', u', codes, outs) ->
    Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes
    /\ firstn (length outs) (skipn (Z.to_nat B) x) = outs /\ B + zlength outs <= zlength x
    /\ (In Z_STREAM_END codes -> B + zlength outs = zlength x /\ u' = []
                                 /\ A + zlength u + zlength (zi_fed ops) = zlength F)
    /\ (A + zlength u + zlength (zi_fed ops) = zlength F -> u' = [] -> In Z_STREAM_END codes).
  Proof.
    induction ops as [|o ops IH]; intros i u A B i' u' codes outs C HA HL HP Hao Hal E.
    - cbn [zs_run] in E. injection E as <- <- <- <-. pose proof (CB_B i u A B C) as HB.
      split; [constructor|]. split; [reflexivity|]. split; [rewrite zlength_nil; lia|].
      split; [intros [] |]. intros H Hu. subst u. exfalso. pose proof (CB_lt i [] A B C eq_refl).
      unfold zi_fed in H. cbn in H. rewrite zlength_nil in H. lia.
    - inversion Hao as [|o' os' Hao1 Haos]; subst. inversion Hal as [|o' os' Hal1 Hals]; subst.
      destruct (zop_alloc o) as [[pw jw]|] eqn:Al; [| contradiction].
      assert (Hfed : zi_fed (o :: ops) = zop_extra o ++ zi_fed ops) by reflexivity.
      rewrite Hfed in HL, HP. rewrite zlength_app in HL.
      assert (NX : next_of A u (zop_extra o)).
      { split; [exact HA|]. split; [rewrite zlength_app; pose proof (zlength_nonneg (zi_fed ops)); lia|].
        rewrite app_assoc in HP. exact (firstn_app_prefix _ _ _ HP). }
      pose proof (STEP i u A B (zop_extra o) (zop_ao o) pw jw C NX Hao1) as ST.
      cbn [zs_run] in E. rewrite Al in E.
      destruct (zs_step i (u ++ zop_extra o) (zop_ao o) (Some (pw, jw))) as [[[[i1 used] outb] rc] msg].
      cbn -[zs_run zs_step] in E.
      destruct (zs_run i1 (skipn (Z.to_nat used) (u ++ zop_extra o)) ops) as [[[i2 u2] codes2] out2] eqn:E2.
      cbn -[zs_run zs_step] in E. injection E as <- <- <- <-.
      destruct ST as (Hu & Ho & HoB & [(Hrc & C1 & Hd) | (Hrc & HAu & Hus & HBx & CE1)]).
      + (* the call did not end *)
        set (inb := u ++ zop_extra o) in *.
        assert (Hinb : zlength inb = zlength u + zlength (zop_extra o)) by (unfold inb; apply zlength_app).
        assert (Hu1 : zlength (skipn (Z.to_nat used) inb) = zlength inb - used) by (apply zlength_skipn_le; lia).
        destruct (IH i1 (skipn (Z.to_nat used) inb) (A + used) (B + zlength outb) i2 u2 codes2 out2 C1
                    ltac:(lia) ltac:(rewrite Hu1; lia)
                    ltac:(replace (Z.to_nat (A + used)) with (Z.to_nat A + Z.to_nat used)%nat by lia;
                          apply firstn_skipn_shift; [unfold zlength in Hu; lia | rewrite app_assoc in HP; exact HP])
                    Haos Hals E2) as (I1 & I2 & I3 & I4 & I5).
        split; [constructor; [tauto | exact I1]|].
        split.
        { pose proof (CB_B i u A B C) as HB0. apply firstn_skipn_join; [exact Ho|].
          replace (Z.to_nat B + length outb)%nat with (Z.to_nat (B + zlength outb)) by (unfold zlength; lia). exact I2. }
        split; [rewrite zlength_app; lia|].
        split.
        * intros [Hr | Hr]; [exfalso; destruct Hrc as [Hrc | Hrc]; rewrite Hrc in Hr; cbv in Hr; discriminate Hr|].
          destruct (I4 Hr) as (J1 & J2 & J3). rewrite zlength_app. split; [lia|]. split; [exact J2|].
          rewrite Hfed, zlength_app. lia.
        * intros H Hu2. right. apply I5; [| exact Hu2]. rewrite Hfed, zlength_app in H. lia.
      + (* the call ended *)
        set (inb := u ++ zop_extra o) in *.
        assert (Hu1 : skipn (Z.to_nat used) inb = []) by (apply skipn_all2; unfold zlength in Hus; lia).
        rewrite Hu1 in E2.
        assert (Hf0 : zlength (zi_fed ops) = 0) by (unfold inb in Hus; rewrite zlength_app in Hus; pose proof (zlength_nonneg (zi_fed ops)); lia).
        destruct (run_end ops i1 i2 u2 codes2 out2 ltac:(rewrite <- Hu1; exact CE1) (fed_nil ops Hf0) Hals Haos E2)
          as (R1 & R2 & R3). subst out2 u2.
        split; [constructor; [tauto | eapply Forall_impl; [| exact R1]; intros c' Hc'; tauto]|]. rewrite app_nil_r.
        split; [exact Ho|]. split; [lia|].
        split.
        * intros _. split; [exact HBx|]. split; [reflexivity|].
          rewrite Hfed, zlength_app, Hf0. unfold inb in Hus. rewrite zlength_app in Hus. lia.
        * intros _ _. left. exact Hrc.
  Qed.

  (** S2's conclusions for a session from a boundary state with nothing consumed or written. *)
  Corollary S2_core : forall i0' ops i' u codes outs, CB i0' [] 0 0 ->
    (exists rest, zi_fed ops ++ rest = F) ->
    Forall (fun o => AOk (zop_ao o)) ops -> Forall (fun o => zop_alloc o <> None) ops ->
    zs_run i0' [] ops = (i', u, codes, outs) ->
    Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes
    /\ (exists y, outs ++ y = x)
    /\ (In Z_STREAM_END codes -> outs = x /\ u = [] /\ zi_fed ops = F)
    /\ (zi_fed ops = F -> u = [] -> In Z_STREAM_END codes).
  Proof.
    intros i0' ops i' u codes outs C (rest & Hr) Hao Hal E.
    assert (HL : 0 + zlength (@nil Z) + zlength (zi_fed ops) <= zlength F)
      by (rewrite <- Hr, zlength_app, (@zlength_nil Z); pose proof (zlength_nonneg rest); lia).
    assert (HP : firstn (length ([] ++ zi_fed ops)) (skipn (Z.to_nat 0) F) = [] ++ zi_fed ops).
    { change (Z.to_nat 0) with O. rewrite skipn_O, app_nil_l.
      rewrite <- Hr, firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity. }
    destruct (run_inv ops i0' [] 0 0 i' u codes outs C ltac:(lia) HL HP Hao Hal E) as (R1 & R2 & R3 & R4 & R5).
    change (Z.to_nat 0) with O in R2. rewrite skipn_O in R2.
    split; [exact R1|].
    split; [exists (skipn (length outs) x); rewrite <- R2 at 1; apply firstn_skipn|].
    split.
    - intros H. destruct (R4 H) as (J1 & J2 & J3). split; [| split; [exact J2|]].
      + rewrite <- R2. rewrite firstn_all2; [reflexivity|]. unfold zlength in J1. lia.
      + rewrite (@zlength_nil Z) in J3. rewrite <- Hr in J3. rewrite zlength_app in J3.
        assert (Hr0 : zlength rest = 0) by lia. destruct rest as [|r rs]; [rewrite app_nil_r in Hr; exact Hr|].
        rewrite zlength_cons in Hr0. pose proof (zlength_nonneg rs). lia.
    - intros Hf Hu. apply R5; [| exact Hu]. rewrite Hf, (@zlength_nil Z). lia.
  Qed.
End Induction.
End Session.

End RtBudS.

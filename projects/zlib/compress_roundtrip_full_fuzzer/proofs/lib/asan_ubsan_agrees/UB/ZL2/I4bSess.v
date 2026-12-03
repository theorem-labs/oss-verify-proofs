(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I4bSess — the session induction with a flush per call (pc-inflate,           ;        I4b)

    R2/ZS2e.Section Induction over ZL2/I4bRun's [zrun ivar_slow] (each op carries its flush [zf_fl]), word for word
    but for two things:
    - [STEP] / [STEP_END] take the op's flush, under a predicate [FlOk] on it;
    - the completion clause (all of F given and consumed -> Z_STREAM_END) and with it [CB_lt] and STEP's (d) are
      DROPPED: at Z_TREES a call may use all of F and stop at COPY_ or LEN_ before the end. IH2 asks for the three
      safety clauses only (codes, output a prefix of x, Z_STREAM_END only at the end). NEW. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bRun.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section InductionF.
  Context {ptr : Type}.
  Variables (F x : list Z).
  Variable CB : istate ptr -> list Z -> Z -> Z -> Prop.
  Variable CE : istate ptr -> list Z -> Prop.
  Variable AOk : Z -> Prop.
  (** the flushes the calls may pass *)
  Variable FlOk : Z -> Prop.

  Definition next_ofF (A : Z) (u extra : list Z) : Prop :=
    0 <= A /\ A + zlength (u ++ extra) <= zlength F /\ firstn (length (u ++ extra)) (skipn (Z.to_nat A) F) = u ++ extra.

  Hypothesis STEP : forall i u A B extra ao pw jw fl, FlOk fl ->
    CB i u A B -> next_ofF A u extra -> AOk ao ->
    let '(i1, used, outb, rc, _) := zstep ivar_slow i (u ++ extra) ao (Some (pw, jw)) fl in
    0 <= used <= zlength (u ++ extra)
    /\ firstn (length outb) (skipn (Z.to_nat B) x) = outb /\ B + zlength outb <= zlength x
    /\ ((rc = Z_OK \/ rc = Z_BUF_ERROR) /\ CB i1 (skipn (Z.to_nat used) (u ++ extra)) (A + used) (B + zlength outb)
        \/ rc = Z_STREAM_END /\ A + used = zlength F /\ used = zlength (u ++ extra) /\ B + zlength outb = zlength x
           /\ CE i1 (skipn (Z.to_nat used) (u ++ extra))).
  Hypothesis STEP_END : forall i ao pw jw fl, FlOk fl -> CE i [] -> AOk ao ->
    let '(i1, used, outb, rc, _) := zstep ivar_slow i [] ao (Some (pw, jw)) fl in
    used = 0 /\ outb = [] /\ rc = Z_STREAM_END /\ CE i1 [].
  Hypothesis CB_B : forall i u A B, CB i u A B -> 0 <= B <= zlength x.

  Lemma zlength_skipn_leF : forall (l : list Z) n, 0 <= n <= zlength l -> zlength (skipn (Z.to_nat n) l) = zlength l - n.
  Proof. intros l n Hn. unfold zlength in *. rewrite length_skipn. lia. Qed.

  Lemma run_endF : forall ops i i' u' codes outs, CE i [] -> Forall (fun o : @ziopF ptr => zf_extra o = []) ops ->
    Forall (fun o : @ziopF ptr => zf_alloc o <> None) ops -> Forall (fun o : @ziopF ptr => AOk (zf_ao o)) ops ->
    Forall (fun o : @ziopF ptr => FlOk (zf_fl o)) ops ->
    zrun ivar_slow i [] ops = (i', u', codes, outs) -> Forall (fun c => c = Z_STREAM_END) codes /\ outs = [] /\ u' = [].
  Proof.
    induction ops as [|o ops IH]; intros i i' u' codes outs C Hx Ha Hk Hf E.
    - cbn [zrun] in E. injection E as <- <- <- <-. split; [constructor | split; reflexivity].
    - inversion Hx as [|o' os' Ho Hos]; subst. inversion Ha as [|o' os' Hao Haos]; subst.
      inversion Hk as [|o' os' Hko Hkos]; subst. inversion Hf as [|o' os' Hfo Hfos]; subst.
      destruct (zf_alloc o) as [[pw jw]|] eqn:Al; [| contradiction].
      cbn [zrun] in E. rewrite Ho, app_nil_r, Al in E.
      pose proof (STEP_END i (zf_ao o) pw jw (zf_fl o) Hfo C Hko) as SE.
      destruct (zstep ivar_slow i [] (zf_ao o) (Some (pw, jw)) (zf_fl o)) as [[[[i1 used] outb] rc] msg].
      destruct SE as (-> & -> & -> & C1).
      cbn -[zrun zstep] in E. change (skipn (Z.to_nat 0) (@nil Z)) with (@nil Z) in E.
      destruct (zrun ivar_slow i1 [] ops) as [[[i2 u2] codes2] out2] eqn:E2.
      cbn -[zrun zstep] in E. injection E as <- <- <- <-.
      destruct (IH i1 i2 u2 codes2 out2 C1 Hos Haos Hkos Hfos E2) as (H1 & H2 & H3).
      split; [constructor; [reflexivity | exact H1]|]. split; [rewrite H2; reflexivity | exact H3].
  Qed.

  Lemma firstn_app_prefixF : forall (l a b : list Z), firstn (length (a ++ b)) l = a ++ b -> firstn (length a) l = a.
  Proof.
    intros l a b H. assert (H' : firstn (length a) (firstn (length (a ++ b)) l) = firstn (length a) (a ++ b))
      by (rewrite H; reflexivity).
    rewrite firstn_firstn, length_app in H'. replace (Nat.min (length a) (length a + length b)) with (length a) in H' by lia.
    rewrite H'. rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity.
  Qed.

  Lemma firstn_skipn_shiftF : forall (l a b : list Z) n k, (k <= length a)%nat ->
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

  Lemma firstn_skipn_joinF : forall (l a b : list Z) n, firstn (length a) (skipn n l) = a ->
    firstn (length b) (skipn (n + length a) l) = b -> firstn (length (a ++ b)) (skipn n l) = a ++ b.
  Proof.
    intros l a b n Ha Hb.
    rewrite <- (firstn_skipn (length a) (skipn n l)). rewrite Ha, skipn_skipn.
    replace (length a + n)%nat with (n + length a)%nat by lia.
    rewrite length_app, firstn_app. replace (length a + length b - length a)%nat with (length b) by lia.
    rewrite Hb, firstn_all2 by lia. reflexivity.
  Qed.

  Lemma fed_nilF : forall ops, zlength (zfed ops) = 0 -> Forall (fun o : @ziopF ptr => zf_extra o = []) ops.
  Proof.
    induction ops as [|o ops IH]; intros H; [constructor|].
    unfold zfed in H. cbn [map concat] in H. rewrite zlength_app in H.
    pose proof (zlength_nonneg (zf_extra o)). pose proof (zlength_nonneg (concat (map zf_extra ops))).
    constructor.
    - destruct (zf_extra o) as [|b l] eqn:Eo; [reflexivity|]. rewrite zlength_cons in *. pose proof (zlength_nonneg l). lia.
    - apply IH. unfold zfed. lia.
  Qed.

  Theorem run_invF : forall ops i u A B i' u' codes outs,
    CB i u A B -> 0 <= A -> A + zlength u + zlength (zfed ops) <= zlength F ->
    firstn (length (u ++ zfed ops)) (skipn (Z.to_nat A) F) = u ++ zfed ops ->
    Forall (fun o => AOk (zf_ao o)) ops -> Forall (fun o => zf_alloc o <> None) ops ->
    Forall (fun o => FlOk (zf_fl o)) ops ->
    zrun ivar_slow i u ops = (i', u', codes, outs) ->
    Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes
    /\ firstn (length outs) (skipn (Z.to_nat B) x) = outs /\ B + zlength outs <= zlength x
    /\ (In Z_STREAM_END codes -> B + zlength outs = zlength x /\ u' = []
                                 /\ A + zlength u + zlength (zfed ops) = zlength F).
  Proof.
    induction ops as [|o ops IH]; intros i u A B i' u' codes outs C HA HL HP Hao Hal Hfl E.
    - cbn [zrun] in E. injection E as <- <- <- <-. pose proof (CB_B i u A B C) as HB.
      split; [constructor|]. split; [reflexivity|]. split; [rewrite zlength_nil; lia|].
      intros [].
    - inversion Hao as [|o' os' Hao1 Haos]; subst. inversion Hal as [|o' os' Hal1 Hals]; subst.
      inversion Hfl as [|o' os' Hfl1 Hfls]; subst.
      destruct (zf_alloc o) as [[pw jw]|] eqn:Al; [| contradiction].
      assert (Hfed : zfed (o :: ops) = zf_extra o ++ zfed ops) by reflexivity.
      rewrite Hfed in HL, HP. rewrite zlength_app in HL.
      assert (NX : next_ofF A u (zf_extra o)).
      { split; [exact HA|]. split; [rewrite zlength_app; pose proof (zlength_nonneg (zfed ops)); lia|].
        rewrite app_assoc in HP. exact (firstn_app_prefixF _ _ _ HP). }
      pose proof (STEP i u A B (zf_extra o) (zf_ao o) pw jw (zf_fl o) Hfl1 C NX Hao1) as ST.
      cbn [zrun] in E. rewrite Al in E.
      destruct (zstep ivar_slow i (u ++ zf_extra o) (zf_ao o) (Some (pw, jw)) (zf_fl o)) as [[[[i1 used] outb] rc] msg].
      cbn -[zrun zstep] in E.
      destruct (zrun ivar_slow i1 (skipn (Z.to_nat used) (u ++ zf_extra o)) ops) as [[[i2 u2] codes2] out2] eqn:E2.
      cbn -[zrun zstep] in E. injection E as <- <- <- <-.
      destruct ST as (Hu & Ho & HoB & [(Hrc & C1) | (Hrc & HAu & Hus & HBx & CE1)]).
      + (* the call did not end *)
        set (inb := u ++ zf_extra o) in *.
        assert (Hinb : zlength inb = zlength u + zlength (zf_extra o)) by (unfold inb; apply zlength_app).
        assert (Hu1 : zlength (skipn (Z.to_nat used) inb) = zlength inb - used) by (apply zlength_skipn_leF; lia).
        destruct (IH i1 (skipn (Z.to_nat used) inb) (A + used) (B + zlength outb) i2 u2 codes2 out2 C1
                    ltac:(lia) ltac:(rewrite Hu1; lia)
                    ltac:(replace (Z.to_nat (A + used)) with (Z.to_nat A + Z.to_nat used)%nat by lia;
                          apply firstn_skipn_shiftF; [unfold zlength in Hu; lia | rewrite app_assoc in HP; exact HP])
                    Haos Hals Hfls E2) as (I1 & I2 & I3 & I4).
        split; [constructor; [tauto | exact I1]|].
        split.
        { pose proof (CB_B i u A B C) as HB0. apply firstn_skipn_joinF; [exact Ho|].
          replace (Z.to_nat B + length outb)%nat with (Z.to_nat (B + zlength outb)) by (unfold zlength; lia). exact I2. }
        split; [rewrite zlength_app; lia|].
        intros [Hr | Hr]; [exfalso; destruct Hrc as [Hrc | Hrc]; rewrite Hrc in Hr; cbv in Hr; discriminate Hr|].
        destruct (I4 Hr) as (J1 & J2 & J3). rewrite zlength_app. split; [lia|]. split; [exact J2|].
        rewrite Hfed, zlength_app. lia.
      + (* the call ended *)
        set (inb := u ++ zf_extra o) in *.
        assert (Hu1 : skipn (Z.to_nat used) inb = []) by (apply skipn_all2; unfold zlength in Hus; lia).
        rewrite Hu1 in E2.
        assert (Hf0 : zlength (zfed ops) = 0)
          by (unfold inb in Hus; rewrite zlength_app in Hus; pose proof (zlength_nonneg (zfed ops)); lia).
        destruct (run_endF ops i1 i2 u2 codes2 out2 ltac:(rewrite <- Hu1; exact CE1) (fed_nilF ops Hf0) Hals Haos Hfls E2)
          as (R1 & R2 & R3). subst out2 u2.
        split; [constructor; [tauto | eapply Forall_impl; [| exact R1]; intros c' Hc'; tauto]|]. rewrite app_nil_r.
        split; [exact Ho|]. split; [lia|].
        intros _. split; [exact HBx|]. split; [reflexivity|].
        rewrite Hfed, zlength_app, Hf0. unfold inb in Hus. rewrite zlength_app in Hus. lia.
  Qed.

  (** S2's three safety conclusions for a session from a boundary state with nothing consumed or written. *)
  Corollary S2_coreF : forall i0' ops i' u codes outs, CB i0' [] 0 0 ->
    (exists rest, zfed ops ++ rest = F) ->
    Forall (fun o => AOk (zf_ao o)) ops -> Forall (fun o => zf_alloc o <> None) ops ->
    Forall (fun o => FlOk (zf_fl o)) ops ->
    zrun ivar_slow i0' [] ops = (i', u, codes, outs) ->
    Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes
    /\ (exists y, outs ++ y = x)
    /\ (In Z_STREAM_END codes -> outs = x /\ u = [] /\ zfed ops = F).
  Proof.
    intros i0' ops i' u codes outs C (rest & Hr) Hao Hal Hfl E.
    assert (HL : 0 + zlength (@nil Z) + zlength (zfed ops) <= zlength F)
      by (rewrite <- Hr, zlength_app, (@zlength_nil Z); pose proof (zlength_nonneg rest); lia).
    assert (HP : firstn (length ([] ++ zfed ops)) (skipn (Z.to_nat 0) F) = [] ++ zfed ops).
    { change (Z.to_nat 0) with O. rewrite skipn_O, app_nil_l.
      rewrite <- Hr, firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity. }
    destruct (run_invF ops i0' [] 0 0 i' u codes outs C ltac:(lia) HL HP Hao Hal Hfl E) as (R1 & R2 & R3 & R4).
    change (Z.to_nat 0) with O in R2. rewrite skipn_O in R2.
    split; [exact R1|].
    split; [exists (skipn (length outs) x); rewrite <- R2 at 1; apply firstn_skipn|].
    intros H. destruct (R4 H) as (J1 & J2 & J3). split; [| split; [exact J2|]].
    - rewrite <- R2. rewrite firstn_all2; [reflexivity|]. unfold zlength in J1. lia.
    - rewrite (@zlength_nil Z) in J3. rewrite <- Hr in J3. rewrite zlength_app in J3.
      assert (Hr0 : zlength rest = 0) by lia. destruct rest as [|r rs]; [rewrite app_nil_r in Hr; exact Hr|].
      rewrite zlength_cons in Hr0. pose proof (zlength_nonneg rs). lia.
  Qed.
End InductionF.

End RtBudS.

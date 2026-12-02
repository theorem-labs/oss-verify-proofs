(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I4bSessC — IH3 (ii) / (iii) groundwork (pc-inflate,           , DRAFT r0): the boundary invariant CB of
    ZL2/I4bSess.Section InductionF holds at the END of a session that has not answered Z_STREAM_END, with the
    consumed / written counts. ZL2/I4bSess.run_invF states only the three safety clauses; IH3 needs the invariant
    itself, whose big twin run is the liveness the u = [] contexts use. Same section variables and hypotheses. NEW. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bSess.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section InductionC.
  Context {ptr : Type}.
  Variables (F x : list Z).
  Variable CB : istate ptr -> list Z -> Z -> Z -> Prop.
  Variable CE : istate ptr -> list Z -> Prop.
  Variable AOk : Z -> Prop.
  Variable FlOk : Z -> Prop.

  Hypothesis STEP : forall i u A B extra ao pw jw fl, FlOk fl ->
    CB i u A B -> next_ofF F A u extra -> AOk ao ->
    let '(i1, used, outb, rc, _) := zstep ivar_slow i (u ++ extra) ao (Some (pw, jw)) fl in
    0 <= used <= zlength (u ++ extra)
    /\ firstn (length outb) (skipn (Z.to_nat B) x) = outb /\ B + zlength outb <= zlength x
    /\ ((rc = Z_OK \/ rc = Z_BUF_ERROR) /\ CB i1 (skipn (Z.to_nat used) (u ++ extra)) (A + used) (B + zlength outb)
        \/ rc = Z_STREAM_END /\ A + used = zlength F /\ used = zlength (u ++ extra) /\ B + zlength outb = zlength x
           /\ CE i1 (skipn (Z.to_nat used) (u ++ extra))).

  Theorem run_cbF : forall ops i u A B i' u' codes outs,
    CB i u A B -> 0 <= A -> A + zlength u + zlength (zfed ops) <= zlength F ->
    firstn (length (u ++ zfed ops)) (skipn (Z.to_nat A) F) = u ++ zfed ops ->
    Forall (fun o => AOk (zf_ao o)) ops -> Forall (fun o => zf_alloc o <> None) ops ->
    Forall (fun o => FlOk (zf_fl o)) ops ->
    zrun ivar_slow i u ops = (i', u', codes, outs) -> ~ In Z_STREAM_END codes ->
    exists A' B', CB i' u' A' B' /\ A' + zlength u' = A + zlength u + zlength (zfed ops) /\ B' = B + zlength outs.
  Proof.
    induction ops as [|o ops IH]; intros i u A B i' u' codes outs C HA HL HP Hao Hal Hfl E NE.
    - cbn [zrun] in E. injection E as <- <- <- <-. exists A, B. split; [exact C|].
      cbn [zfed]. unfold zfed. cbn. rewrite zlength_nil. split; lia.
    - inversion Hao as [|o' os' Hao1 Haos]; subst. inversion Hal as [|o' os' Hal1 Hals]; subst.
      inversion Hfl as [|o' os' Hfl1 Hfls]; subst.
      destruct (zf_alloc o) as [[pw jw]|] eqn:Al; [| contradiction].
      assert (Hfed : zfed (o :: ops) = zf_extra o ++ zfed ops) by reflexivity.
      rewrite Hfed in HL, HP. rewrite zlength_app in HL.
      assert (NX : next_ofF F A u (zf_extra o)).
      { split; [exact HA|]. split; [rewrite zlength_app; pose proof (zlength_nonneg (zfed ops)); lia|].
        rewrite app_assoc in HP. exact (firstn_app_prefixF _ _ _ HP). }
      pose proof (STEP i u A B (zf_extra o) (zf_ao o) pw jw (zf_fl o) Hfl1 C NX Hao1) as ST.
      cbn [zrun] in E. rewrite Al in E.
      destruct (zstep ivar_slow i (u ++ zf_extra o) (zf_ao o) (Some (pw, jw)) (zf_fl o)) as [[[[i1 used] outb] rc] msg].
      cbn -[zrun zstep] in E.
      destruct (zrun ivar_slow i1 (skipn (Z.to_nat used) (u ++ zf_extra o)) ops) as [[[i2 u2] codes2] out2] eqn:E2.
      cbn -[zrun zstep] in E. injection E as <- <- <- <-.
      destruct ST as (Hu & Ho & HoB & [(Hrc & C1) | (Hrc & _)]).
      + set (inb := u ++ zf_extra o) in *.
        assert (Hinb : zlength inb = zlength u + zlength (zf_extra o)) by (unfold inb; apply zlength_app).
        assert (Hu1 : zlength (skipn (Z.to_nat used) inb) = zlength inb - used) by (apply zlength_skipn_leF; lia).
        destruct (IH i1 (skipn (Z.to_nat used) inb) (A + used) (B + zlength outb) i2 u2 codes2 out2 C1
                    ltac:(lia) ltac:(rewrite Hu1; lia)
                    ltac:(replace (Z.to_nat (A + used)) with (Z.to_nat A + Z.to_nat used)%nat by lia;
                          apply firstn_skipn_shiftF; [unfold zlength in Hu; lia | rewrite app_assoc in HP; exact HP])
                    Haos Hals Hfls E2 ltac:(intros X; apply NE; right; exact X)) as (A' & B' & C' & HA' & HB').
        exists A', B'. split; [exact C'|]. rewrite Hfed, zlength_app, zlength_app. split; [rewrite HA'; lia|].
        rewrite HB'. lia.
      + exfalso. apply NE. left. exact Hrc.
  Qed.

  (** From a boundary state with nothing consumed or written. *)
  Corollary S2_coreF_cb : forall i0' ops i' u codes outs, CB i0' [] 0 0 ->
    (exists rest, zfed ops ++ rest = F) ->
    Forall (fun o => AOk (zf_ao o)) ops -> Forall (fun o => zf_alloc o <> None) ops ->
    Forall (fun o => FlOk (zf_fl o)) ops ->
    zrun ivar_slow i0' [] ops = (i', u, codes, outs) -> ~ In Z_STREAM_END codes ->
    exists A' B', CB i' u A' B' /\ A' + zlength u = zlength (zfed ops) /\ B' = zlength outs.
  Proof.
    intros i0' ops i' u codes outs C (rest & Hr) Hao Hal Hfl E NE.
    assert (HL : 0 + zlength (@nil Z) + zlength (zfed ops) <= zlength F)
      by (rewrite <- Hr, zlength_app, (@zlength_nil Z); pose proof (zlength_nonneg rest); lia).
    assert (HP : firstn (length ([] ++ zfed ops)) (skipn (Z.to_nat 0) F) = [] ++ zfed ops).
    { change (Z.to_nat 0) with O. rewrite skipn_O, app_nil_l.
      rewrite <- Hr, firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity. }
    destruct (run_cbF ops i0' [] 0 0 i' u codes outs C ltac:(lia) HL HP Hao Hal Hfl E NE) as (A' & B' & C' & H1 & H2).
    exists A', B'. split; [exact C'|]. rewrite (@zlength_nil Z) in H1. split; lia.
  Qed.
End InductionC.

End RtBudS.

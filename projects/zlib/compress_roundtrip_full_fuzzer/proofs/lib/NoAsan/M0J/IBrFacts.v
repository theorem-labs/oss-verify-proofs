(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            (M0 inflate bridge): IBrRT.zfacts, the model facts of one rzc_spec inflate call at a grant, from
   spec/zmodel's call post (InflateCall.inflate_p_post: the sizes, the code set, and the totals except at Z_NEED_DICT /
   Z_MEM_ERROR / Z_STREAM_ERROR) and InflateResultR.infl_result_ok_uic (the code range, the output bytes). NEW file. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrLeave
  Core.M0J.TrCall Core.M0J.TrLoopI Core.M0J.IStepE NoAsan.M0J.IBrRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateResultR
  Core.ZlibSpec.zmodel.InflateCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2.RtMSpec.
(* the body that zify_convert_to_euclidean_division_equations_flag has here comes from
  Core/ZlibSpec/zmodel/InflateCall.v *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Import ListNotations.
Open Scope Z_scope.

Lemma iset_head_same : forall s, ubsan_halts.ZlibSpec.zmodel.InflateState.is_head s = 0 ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.iset_head s 0 = s.
Proof. intros [] H. cbn in H. subst. reflexivity. Qed.

Theorem zfacts_proof : zfacts.
Proof.
  intros i inb ao a fl x s_z HR HH HOK HA.
  pose proof HR as (_ & _ & _ & _ & (U & W & B) & ZRNG).
  destruct (izc_facts i inb ao HOK ZRNG) as [ZC N4].
  assert (UC : Core.ZlibSpec.zmodel.InflateInvC.UIc (IRealS.ii_x i)) by (destruct U as (U1 & U2 & _ & U4); exact (conj
    U1 (conj U2 (conj B U4)))).
  assert (UC0 : Core.ZlibSpec.zmodel.InflateInvC.UIc (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_head (IRealS.ii_x i)
    0)) by (rewrite (iset_head_same _ HH); exact UC).
  assert (KEY : forall ans w1,
    let '(i1, used, outb, rc, _) := IRealS.ifin i w1 (fst (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p
      ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref ans (IRealS.ii_x i) (IRealS.izc i inb ao) fl)) in
    - 2 ^ 31 <= rc < 2 ^ 31 /\ Forall (fun b => 0 <= b < 256) outb
    /\ 0 <= used <= rlen inb /\ rlen outb <= ao
    /\ (rc <> 2 -> rc <> -4 -> rc <> -2 -> IRealS.i_tout i1 = (IRealS.i_tout i + rlen outb) mod 2 ^ 64)
    /\ (rc <> 2 -> rc <> -4 -> rc <> -2 -> IRealS.i_tin i1 = (IRealS.i_tin i + used) mod 2 ^ 64)).
  { intros ans w1.
    pose proof (zmodel.InflateCall.inflate_p_post ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref ans (IRealS.ii_x i)
      (IRealS.izc i inb ao) fl U ZC W) as PP.
    pose proof (InflateResultR.infl_result_ok_uic ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref ans (IRealS.ii_x i)
      (IRealS.izc i inb ao) fl UC0 W ZC N4) as RR.
    cbv zeta in RR.
    destruct (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref ans
      (IRealS.ii_x i) (IRealS.izc i inb ao) fl) as [[s' zr] asked]. cbn [fst snd] in PP, RR |- *.
    destruct PP as [_ (_ & C1 & O1 & _ & TOT & _)].
    destruct RR as (_ & _ & _ & _ & RC & OB & _).
    unfold IRealS.ifin. cbn [IRealS.i_tout IRealS.i_tin IRealS.ii_z].
    assert (EL : ubsan_halts.ZlibSpec.zmodel.ZIface.zlength (ubsan_halts.ZlibSpec.zmodel.ZIface.zc_input (IRealS.izc i
      inb ao)) = rlen inb).
    { unfold IRealS.izc, ubsan_halts.ZlibSpec.zmodel.ZIface.zlength, rlen. cbn
      [ubsan_halts.ZlibSpec.zmodel.ZIface.zc_input]. rewrite length_map. reflexivity. }
    rewrite EL in C1. unfold IRealS.izc in O1, TOT. cbn [ubsan_halts.ZlibSpec.zmodel.ZIface.zc_avail_out
      ubsan_halts.ZlibSpec.zmodel.ZIface.zc_strm] in O1, TOT.
    split; [exact RC|]. split; [exact OB|]. split; [exact C1|]. split; [unfold rlen,
      ubsan_halts.ZlibSpec.zmodel.ZIface.zlength in *; lia|].
    unfold IRealS.i_tout, IRealS.i_tin.
    unfold ubsan_halts.ZlibSpec.zmodel.ZIface.Z_NEED_DICT, ubsan_halts.ZlibSpec.zmodel.ZIface.Z_MEM_ERROR,
      ubsan_halts.ZlibSpec.zmodel.ZIface.Z_STREAM_ERROR in TOT.
    destruct TOT as [[E|[E|E]]|(T1 & T2)].
    - split; intros N1; exfalso; lia.
    - split; intros N1 N2; exfalso; lia.
    - split; intros N1 N2 N3; exfalso; lia.
    - split; intros _ _ _.
      + rewrite T1, ubsan_halts.ZlibSpec.zmodel.ZIface.wrap64_mod. unfold rlen,
        ubsan_halts.ZlibSpec.zmodel.ZIface.zlength. reflexivity.
      + rewrite T2, ubsan_halts.ZlibSpec.zmodel.ZIface.wrap64_mod. reflexivity. }
  unfold zstepL. rewrite HOK. cbn [negb]. cbv zeta.
  destruct (IRealS.ii_w i) as [p|] eqn:EW.
  - apply KEY.
  - destruct (snd (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref
    None (IRealS.ii_x i) (IRealS.izc i inb ao) fl)) as [n|] eqn:EA.
    + destruct a as [[pw jw]|].
      * apply KEY.
      * exfalso. apply (HA eq_refl); [| reflexivity]. unfold iaskL. rewrite HOK, EW, EA. cbn [negb]. discriminate.
    + apply KEY.
Qed.

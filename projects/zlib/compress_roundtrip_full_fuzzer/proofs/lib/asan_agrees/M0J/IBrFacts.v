(* unit-d            (M0 inflate bridge): IBrRT.zfacts, the model facts of one rzc_spec inflate call at a grant, from
   spec/zmodel's call post (InflateCall.inflate_p_post: the sizes, the code set, and the totals except at Z_NEED_DICT /
   Z_MEM_ERROR / Z_STREAM_ERROR) and InflateResultR.infl_result_ok_uic (the code range, the output bytes). NEW file. *)
From Stdlib Require Import ZArith List Lia Bool.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrLeave
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrCall OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrLoopI OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.IStepE
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.IBrRT.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateResultR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtLoop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.
(* kitfix4 alias stage: Module SRR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateResultR expanded *)
(* kitfix4 alias stage: Module SCL := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateCall expanded *) Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Import ListNotations.
Open Scope Z_scope.

Lemma iset_head_same : forall s, SS.is_head s = 0 -> SS.iset_head s 0 = s.
Proof. intros [] H. cbn in H. subst. reflexivity. Qed.

Theorem zfacts_proof : zfacts.
Proof.
  intros i inb ao a fl x s_z HR HH HOK HA.
  pose proof HR as (_ & _ & _ & _ & (U & W & B) & ZRNG).
  destruct (izc_facts i inb ao HOK ZRNG) as [ZC N4].
  assert (UC : SV.UIc (GR.ii_x i)) by (destruct U as (U1 & U2 & _ & U4); exact (conj U1 (conj U2 (conj B U4)))).
  assert (UC0 : SV.UIc (SS.iset_head (GR.ii_x i) 0)) by (rewrite (iset_head_same _ HH); exact UC).
  assert (KEY : forall ans w1,
    let '(i1, used, outb, rc, _) := GR.ifin i w1 (fst (SH.inflate_p SS.ivar_ref ans (GR.ii_x i) (GR.izc i inb ao) fl)) in
    - 2 ^ 31 <= rc < 2 ^ 31 /\ Forall (fun b => 0 <= b < 256) outb
    /\ 0 <= used <= rlen inb /\ rlen outb <= ao
    /\ (rc <> 2 -> rc <> -4 -> rc <> -2 -> GR.i_tout i1 = (GR.i_tout i + rlen outb) mod 2 ^ 64)
    /\ (rc <> 2 -> rc <> -4 -> rc <> -2 -> GR.i_tin i1 = (GR.i_tin i + used) mod 2 ^ 64)).
  { intros ans w1.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateCall.inflate_p_post SS.ivar_ref ans (GR.ii_x i) (GR.izc i inb ao) fl U ZC W) as PP.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateResultR.infl_result_ok_uic SS.ivar_ref ans (GR.ii_x i) (GR.izc i inb ao) fl UC0 W ZC N4) as RR.
    cbv zeta in RR.
    destruct (SH.inflate_p SS.ivar_ref ans (GR.ii_x i) (GR.izc i inb ao) fl) as [[s' zr] asked]. cbn [fst snd] in PP, RR |- *.
    destruct PP as [_ (_ & C1 & O1 & _ & TOT & _)].
    destruct RR as (_ & _ & _ & _ & RC & OB & _).
    unfold GR.ifin. cbn [GR.i_tout GR.i_tin GR.ii_z].
    assert (EL : SI.zlength (SI.zc_input (GR.izc i inb ao)) = rlen inb).
    { unfold GR.izc, SI.zlength, rlen. cbn [SI.zc_input]. rewrite length_map. reflexivity. }
    rewrite EL in C1. unfold GR.izc in O1, TOT. cbn [SI.zc_avail_out SI.zc_strm] in O1, TOT.
    split; [exact RC|]. split; [exact OB|]. split; [exact C1|]. split; [unfold rlen, SI.zlength in *; lia|].
    unfold GR.i_tout, GR.i_tin.
    unfold SI.Z_NEED_DICT, SI.Z_MEM_ERROR, SI.Z_STREAM_ERROR in TOT.
    destruct TOT as [[E|[E|E]]|(T1 & T2)].
    - split; intros N1; exfalso; lia.
    - split; intros N1 N2; exfalso; lia.
    - split; intros N1 N2 N3; exfalso; lia.
    - split; intros _ _ _.
      + rewrite T1, SI.wrap64_mod. unfold rlen, SI.zlength. reflexivity.
      + rewrite T2, SI.wrap64_mod. reflexivity. }
  unfold zstepL. rewrite HOK. cbn [negb]. cbv zeta.
  destruct (GR.ii_w i) as [p|] eqn:EW.
  - apply KEY.
  - destruct (snd (SH.inflate_p SS.ivar_ref None (GR.ii_x i) (GR.izc i inb ao) fl)) as [n|] eqn:EA.
    + destruct a as [[pw jw]|].
      * apply KEY.
      * exfalso. apply (HA eq_refl); [| reflexivity]. unfold iaskL. rewrite HOK, EW, EA. cbn [negb]. discriminate.
    + apply KEY.
Qed.

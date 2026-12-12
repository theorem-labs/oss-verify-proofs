(** * ZL2.Z2IH17 — IH1 and IH7 at ZL2/Z2Inst.zo2 (pc-inflate,           ;           s2). NEW.

    [ih1_zo2]: inflateInit2 answers Z_OK at every harness window (from Z2Inst.zo2_i_init and Z2Glue.rt_iwb_ok_ok).
    [ih7_zo2]: inflateEnd answers Z_OK at every reached state, given the instance's [ie] does (IE_OK). The instance
    choice [ie := fun _ => RZ_OK] makes IE_OK hold by [eq_refl]; that choice is part of Z2Inst's co-sign with
              , since W7's inflateEnd walk must give the same answer. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtGlueIface ubsan_agrees.ZL2.DhRt asan_ubsan_agrees.ZL2.Z2Inst asan_ubsan_agrees.ZL2.Z2Glue.
Local Open Scope Z_scope.

Section S.
Context {ptr : Type}.
Variables (p : ptr) (junk : list Z) (grant : ptr * list Z) (ie : istate ptr -> Z).
Variable cu : list Z -> Z -> Z * list Z * Z.

Theorem ih1_zo2 : IH1 (zo2 p junk grant ie cu).
Proof.
  intros f w iwb Hw Hi.
  rewrite (zo2_i_init p junk grant ie cu iwb (rt_iwb_ok_ok f w iwb Hw Hi)). reflexivity.
Qed.

Definition IE_OK : Prop := forall s, ie s = RZ_OK.

Theorem ih7_zo2 : IE_OK -> IH7 (zo2 p junk grant ie cu).
Proof. intros He f w iwb s0 s _ _ _ _. exact (He s). Qed.

End S.

Lemma ie_ok_const : forall ptr, @IE_OK ptr (fun _ => RZ_OK).
Proof. intros ptr s. reflexivity. Qed.

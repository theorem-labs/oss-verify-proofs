(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsC.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Definition GZ_RHINV_REWIND (gz_rhinv : mem -> (N -> option block) -> Z -> gzst -> Prop) : Prop :=
  forall (m m' : mem) (L L' : N -> option block) (p : Z) (g g' : gzst),
    gz_rhinv m L p g -> gz_mode g = GZ_READ -> GzReadM.gz_rhinv g' ->
    (g' = g \/ g' = gz_reset_m g) ->
    gz_rhinv m' L' p g'.

 
Lemma gz_reset_m_strm : forall g, gz_strm (gz_reset_m g) = gz_strm g.
Proof. intros g. destruct g. reflexivity. Qed.
Lemma gz_reset_m_in : forall g, gz_in (gz_reset_m g) = gz_in g.
Proof. intros g. destruct g. reflexivity. Qed.
Lemma gz_reset_m_avail_in : forall g, gz_avail_in (gz_reset_m g) = 0.
Proof. intros g. destruct g. reflexivity. Qed.



Definition GZ_RHINV_MODEL (gz_rhinv : mem -> (N -> option block) -> Z -> gzst -> Prop) : Prop :=
  forall (m : mem) (L : N -> option block) (p : Z) (g : gzst), gz_rhinv m L p g -> GzReadM.gz_rhinv g.

 
Theorem gz_rhinv_modelC : GZ_RHINV_MODEL GzRepsC.gz_rhinvC.
Proof. intros m L p g H. exact (proj1 H). Qed.

Theorem gz_rhinv_rewindC : GZ_RHINV_REWIND GzRepsC.gz_rhinvC.
Proof.
  intros m m' L L' p g g' (RH & WQ0 & UI0 & WB0 & CP0 & SZ0 & EA0) MD RG [-> | ->].
  - exact (conj RG (conj WQ0 (conj UI0 (conj WB0 (conj CP0 (conj SZ0 EA0)))))).
  - unfold GzRepsC.gz_rhinvC, OIdef.WQ, OIdef.GzUI, OIdef.GzWB in *.
    rewrite gz_reset_m_strm, gz_reset_m_in, gz_reset_m_avail_in.
    refine (conj RG (conj WQ0 (conj UI0 (conj WB0 (conj (fun _ => eq_refl) (conj _ (fun _ _ => or_intror eq_refl))))))).
     
    intros _. unfold gz_reset_m. cbn [gz_how gz_again]. rewrite MD, Z.eqb_refl. split; reflexivity.
Qed.

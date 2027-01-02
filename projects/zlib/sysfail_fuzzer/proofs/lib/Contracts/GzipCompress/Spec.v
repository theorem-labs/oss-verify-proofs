(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzWrite_m GzErrorS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Hooked Resource Augment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Spec.
Module State := GzipState.Spec.
Local Open Scope Z_scope.

Record request := compress {
  handle : gzst;
  flush : Z;
  external : list Z
}.
Definition result := (Z * gzst * list Z)%type.
Definition program := ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS result.
Definition model (q : request) : program := fun hk =>
  GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m (handle q) (external q) (flush q).

Definition prefix (q : request) := GzWrite_m.zfirst (gz_avail_in (handle q)) (external q).
Definition source segs (check : Z -> Z -> assertion) q :=
  match gz_next_in (handle q) with
  | GpBuf _ => Resource.own emp
  | GpAt a =>
    if Z.ltb 0 (gz_avail_in (handle q)) then
      Resource.Build_resource (Resource.data (seg_rom segs) a (prefix q)) (check a (gz_avail_in (handle q)))
    else Resource.own emp
  end.

Definition base := @State.layout request program handle.
Definition machine (L : base) := State.machine handle L.
Definition extra L (check : Hooked.context (machine L) -> Z -> Z -> assertion) t :=
  source (State.image handle L) (check t) (Hooked.argument (machine L) t).
Record layout := bind {
  state : base;
  monitor : Hooked.context (machine state) -> Z -> Z -> assertion;
  access : forall t, Hooked.valid (machine state) t ->
    Augment.ready (State.ports handle state) (extra state monitor) t
}.
Definition ports (L : layout) :=
  Augment.ports (State.ports handle (state L)) (extra (state L) (monitor L)) (access L).
Definition contract L := Ports.contract (ports L) model.
Definition call L := Ports.call (ports L) model.
Definition shared {I : Type} (images : I -> layout) :=
  Ports.shared model (fun i => ports (images i)).

Lemma supplied segs m p q check :
  (forall a, gz_next_in (handle q) = GpAt a -> 0 < gz_avail_in (handle q) ->
    bytes_at segs m a (map (Z_to_bv 8) (prefix q)) /\
    GzWrite_m.byte_list (external q) /\
    holds (check a (gz_avail_in (handle q))) m /\
    (forall x, a <= x < a + gz_avail_in (handle q) -> ~ p <= x < p + 248)) ->
  apart (support (State.fields segs p (handle q))) (support (Resource.payload (source segs check q))) /\
  holds (Resource.footprint (source segs check q)) m.
Proof.
  intro Read. unfold source. destruct (gz_next_in (handle q)) as [b|a].
  - exact (conj (fun _ _ H => H) (conj I I)).
  - destruct (Z.ltb_spec 0 (gz_avail_in (handle q))) as [N|N].
    + destruct (Read a eq_refl N) as (Live & Bytes & Checked & Outside). split.
      * intros x Field Inp. apply (Outside (bv_unsigned x)).
        -- change (a <= bv_unsigned x < a + Z.of_nat (length (prefix q))) in Inp.
           unfold prefix, GzWrite_m.zfirst in Inp. rewrite length_firstn in Inp. lia.
        -- destruct Field as [Size|Mode].
           ++ change (p + 40 <= bv_unsigned x < p + 40 + 4) in Size. lia.
           ++ change (p + 24 <= bv_unsigned x < p + 24 + 4) in Mode. lia.
      * refine (conj (conj Live _) Checked).
        unfold GzWrite_m.byte_list in Bytes. unfold prefix, GzWrite_m.zfirst.
        rewrite <- (firstn_skipn (Z.to_nat (gz_avail_in (handle q))) (external q)) in Bytes.
        apply Forall_app in Bytes. exact (proj1 Bytes).
    + exact (conj (fun _ _ H => H) (conj I I)).
Qed.

Lemma take segs m a n (xs : list Z) :
  bytes_at segs m a (map (Z_to_bv 8) xs) ->
  bytes_at segs m a (map (Z_to_bv 8) (GzWrite_m.zfirst n xs)).
Proof.
  intro H. rewrite <- (firstn_skipn (Z.to_nat n) xs), map_app in H.
  exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) H)).
Qed.

Lemma readable L q (site : Ports.site (ports L) q) a :
  gz_next_in (handle q) = GpAt a -> 0 < gz_avail_in (handle q) ->
  let t := Ports.entry (ports L) q site in
  let m := Hooked.memory (machine (state L)) t in
  bytes_at (State.image handle (state L)) m a (map (Z_to_bv 8) (prefix q)) /\
  GzWrite_m.byte_list (prefix q) /\ holds (monitor L t a (gz_avail_in (handle q))) m.
Proof.
  intros At Nonempty. destruct site as [t F Eq Rest Dis Own].
  destruct (proj1 (Resource.combine _ _ _) Own) as [_ [Live _]].
  destruct (proj1 (Resource.combine _ _ _) Live) as [_ [_ Read]].
  change (holds (Resource.footprint (extra (state L) (monitor L) t))
    (Hooked.memory (machine (state L)) t)) in Read.
  change (Hooked.argument (machine (state L)) t = q) in Eq.
  unfold extra in Read. rewrite Eq in Read. unfold source in Read.
  rewrite At, (proj2 (Z.ltb_lt _ _) Nonempty) in Read.
  destruct Read as [[Data Bytes] Watch]. exact (conj Data (conj Bytes Watch)).
Qed.

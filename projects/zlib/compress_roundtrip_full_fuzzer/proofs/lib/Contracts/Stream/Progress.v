(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Import Spatial.
Local Open Scope Z_scope.

Definition fields := Z -> Z -> Z -> Z -> Z -> Z -> Prop.

Definition start (header : fields) (private : assertion) (m : heap)
    ni ai ti no ao total (reset : bool) :=
  header ni ai ti no ao total /\
  if reset then ti = 0 /\ total = 0 /\ holds private m else holds private m.

(* A successful return fixes both input cursors. Stream end still
   accounts for every output byte but need not consume the whole input.
   On allocation failure the state returned to the caller can differ
   from the one used to compute progress. *)
Definition inflate (header : fields) (private : assertion) (m : heap)
    (src len dst room ni ai ti previous total seen_in seen_out produced rc ok finish : Z)
    (written : list Z -> Prop) (store : list Z -> Z -> list Z -> list Z)
    (old bytes : list Z) :=
  header ni ai seen_in (dst + produced) (room - produced) seen_out /\
  (rc = ok -> ni = src + ti /\ ai = len - ti /\ 0 <= ti <= len) /\
  (rc = ok \/ rc = finish -> total = previous + produced) /\
  holds private m /\ written (store old 0 bytes).

Theorem accounted header private m src len dst room ni ai ti previous total seen_in seen_out produced
    rc ok finish written store old bytes :
  inflate header private m src len dst room ni ai ti previous total seen_in seen_out produced
    rc ok finish written store old bytes ->
  rc = ok -> ni + ai = src + len /\ total = previous + produced.
Proof.
  intros (_ & I & O & _) E. destruct (I E) as [-> [-> _]].
  split; [ring|exact (O (or_introl E))].
Qed.

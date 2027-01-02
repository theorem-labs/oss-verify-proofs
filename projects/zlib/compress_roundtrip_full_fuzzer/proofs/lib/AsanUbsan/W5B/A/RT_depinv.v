(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                              B twin (NEW): from                   md5           *)
(** * W5B.A.RT_depinv (              ,           ; ASan 1.4 depot, DEV).
    RT_state's dep_inv (1.4): conjunct 2 admits the hash of any T_MAIN_P trace (wild ones too), conjunct 4 is
    d_tot <= 31 d_n (a wild trace has at most 30 words).  One put keeps it:
    - [dep_inv_put_P]: for a T_MAIN_P trace of at most 30 words (the wild malloc path);
    - [dep_inv_put_main]: for a T_MAIN trace of at most 5 words, the statement RT_freestate's dep_inv_put has. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_depot_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_depcnt.
Import ListNotations.
Open Scope Z_scope.

Lemma dep_inv_put_P : forall D tr, dep_inv D -> T_MAIN_P tr -> (length tr <= 30)%nat -> dep_inv (fst (depot_put D tr)).
Proof.
  intros D tr (ND & HIN & H1 & HT) HP HL.
  pose proof (depot_put_nodup D tr ND) as N.
  pose proof (dep_tot_put 31 D tr HT ltac:(lia)) as T.
  destruct (Z.eqb_spec (find_of (d_hs D) (depot_hash tr)) 0) as [E|E].
  - rewrite (depot_put_miss D tr E) in N, T |- *. cbn [fst] in N, T |- *.
    unfold dep_inv. split; [exact N|]. split.
    + intros h Hh. cbn [d_hs] in Hh |- *. apply in_app_or in Hh as [Hh|[Eh|[]]].
      * destruct (HIN h Hh) as [Eh|X]; [left | right; exact X].
        rewrite hash_of_snoc_old by (unfold d_n in H1; lia). exact Eh.
      * right. exists tr. split; [exact HP | symmetry; exact Eh].
    + split; [| exact T]. unfold d_n in *. cbn [d_hs]. rewrite length_app. cbn [length]. lia.
  - rewrite (depot_put_hit D tr E). cbn [fst]. exact (conj ND (conj HIN (conj H1 HT))).
Qed.

Lemma dep_inv_put_main : forall D tr, dep_inv D -> In tr T_MAIN -> (length tr <= 5)%nat -> dep_inv (fst (depot_put D tr)).
Proof. intros D tr H I L. apply (dep_inv_put_P D tr H (T_MAIN_P_main tr I)). lia. Qed.

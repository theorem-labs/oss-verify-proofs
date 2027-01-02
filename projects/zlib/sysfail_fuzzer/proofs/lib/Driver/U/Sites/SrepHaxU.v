(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require HdNewTU.    
Open Scope Z_scope.

 
Lemma gzh_addr_monoSU : forall (HA HA' : Z -> option Z) id a, gzh_addr HA id a ->
  (forall x h, 0 < x -> HA x = Some h -> HA' x = Some h) -> gzh_addr HA' id a.
Proof.
  intros HA HA' id a G X. unfold gzh_addr in *. destruct (id =? 0); [exact G|].
  destruct G as (G1 & G2 & G3). exact (conj G1 (conj (X _ _ G1 G2) G3)).
Qed.

 
Lemma srep_def_hz_monoSU : forall za zf hdr m L (HA HA' : Z -> option Z) pv z ds,
  ZdRepU.srep_def_hz za zf hdr m L HA pv z ds -> (forall x h, 0 < x -> HA x = Some h -> HA' x = Some h) ->
  ZdRepU.srep_def_hz za zf hdr m L HA' pv z ds.
Proof.
  intros za zf hdr m L HA HA' pv z ds (ds' & EQ & (S & p & gh & (A1 & A2 & A3 & A4 & A5 & G & R)) & R4 & R5 & R6 & R7) X.
  exists ds'. split; [exact EQ|]. split; [| exact (conj R4 (conj R5 (conj R6 R7)))].
  exists S, p, gh. exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj (gzh_addr_monoSU _ _ _ _ G X) R)))))).
Qed.

 
Lemma srep_inf_hz_monoSU : forall za zf hdr m L (HA HA' : Z -> option Z) pv z st,
  ZiRepU.srep_inf_hz za zf hdr m L HA pv z st -> (forall x h, 0 < x -> HA x = Some h -> HA' x = Some h) ->
  ZiRepU.srep_inf_hz za zf hdr m L HA' pv z st.
Proof.
  intros za zf hdr m L HA HA' pv z st (s' & SQ & (S & W & h & (A1 & G & R))) X.
  exists s'. split; [exact SQ|]. exists S, W, h. exact (conj A1 (conj (gzh_addr_monoSU _ _ _ _ G X) R)).
Qed.

 
Theorem SREP_HAX_T_inst : HdNewTU.SREP_HAX_T ZdRepU.srep_def ZiRepU.srep_inf.
Proof.
  split.
  - intros m L HA HA' pv z ds H X. exact (srep_def_hz_monoSU _ _ _ m L HA HA' pv z ds H X).
  - intros m L HA HA' pv z st H X. exact (srep_inf_hz_monoSU _ _ _ m L HA HA' pv z st H X).
Qed.

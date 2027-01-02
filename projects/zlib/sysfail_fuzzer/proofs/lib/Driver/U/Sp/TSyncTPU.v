(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZtRepU ZtLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtLawsPfU ZtSyncU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require TSyncTU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Lemma obuf_cells_reloc : forall m m' LA LA' HA key o o',
    obuf_cells m LA HA key o -> buf_kept o o' -> obuf_cells m' LA' HA key o' -> obuf_cells m' LA HA key o'.
Proof.
  intros m m' LA LA' HA key o o' Old K New.
  destruct o' as [l'|]; [| exact I].
  destruct K as (l & -> & Len).
  destruct Old as (p & Hp & AR & _).
  destruct New as (p' & Hp' & _ & RW & Pos & Top & Small & Fa).
  rewrite Hp in Hp'. injection Hp' as <-.
  exists p. split; [exact Hp|]. split; [rewrite Len; exact AR|].
  split; [exact RW|]. split; [exact Pos|]. split; [exact Top|]. split; [exact Small| exact Fa].
Qed.

Lemma head_rep_reloc : forall m m' LA LA' HA id g g',
    head_rep m LA HA (id, g) -> bufs_kept g g' -> head_rep m' LA' HA (id, g') -> head_rep m' LA HA (id, g').
Proof.
  intros m m' LA LA' HA id g g' (Pid & (s & Hs & AR & _) & OE & ON & OC) (KE & KN & KC & _)
         (_ & (s' & Hs' & _ & GC) & NE & NN & NC).
  rewrite Hs in Hs'. injection Hs' as <-.
  split; [exact Pid|]. split; [exists s; split; [exact Hs| split; [exact AR| exact GC]]|].
  split; [exact (obuf_cells_reloc _ _ _ _ _ _ _ _ OE KE NE)|].
  split; [exact (obuf_cells_reloc _ _ _ _ _ _ _ _ ON KN NN)| exact (obuf_cells_reloc _ _ _ _ _ _ _ _ OC KC NC)].
Qed.

Theorem tsync_tU_ok : forall hrepH : mem -> (Z -> option Z) -> Z -> gz_header -> Prop,
    (forall m HA id g, hrepH m HA id g -> exists LA', head_rep m LA' HA (id, g)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.TSyncTU.TSYNC_TU trep tfp hrepH.
Proof.
  intros hrepH HH m m' t LA HA id g' TR IA Hin Hsync K Hr FR.
  destruct (HH _ _ _ _ Hr) as (LA' & HR').
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtSyncU.trep_head_put_sync_ok m m' t LA HA id g' TR IA Hin Hsync K);
    [| exact FR].
  exact (head_rep_reloc _ _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtLawsPfU.trep_head_read_ok m t LA HA id TR Hin)
           K HR').
Qed.

 
Corollary tsync_tU_head_rep : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.TSyncTU.TSYNC_TU trep tfp
    (fun m HA id g => exists LA', head_rep m LA' HA (id, g)).
Proof. apply tsync_tU_ok. intros m HA id g H. exact H. Qed.

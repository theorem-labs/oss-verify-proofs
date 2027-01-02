(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5E/MrsVmgrowA.v from W5D/MrsVmgrowA.v, stage md5                                  *)
(** * W5D.MrsVmgrowA —                   (          s2        (a) for the MR_clV fit gap;          's item 3).  NEW.
    W5D/JInstS.MRS is closed under an allocation-class step on the config side, at             's W5A/A/RT_vmgrow r2
    (vm_grow := rt_frame /\ vm_alloc /\ vm_shkeep):
    - rt_frame keeps every non-VM part and every VM scalar MRS compares;
    - vm_alloc's map list only grows at its head (the sub-map clause and the sub-multiset survive) and no old entry's
      charge falls (the per-entry charge clause survives; JInstS.ent_chg is RT_vmgrow.ent_charge by conversion);
    - vm_shkeep is SH1 / SH2 in MRS's own form (RT_vmgrow.vm_shadow is JInstS.shadow_map's body word for word).
    [MR_clV_MRS] is the glue premise MR_clV (RtDeflBXJK / RtGlueJB) at MR := MRS, word for word. *)
From Stdlib Require Import ZArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5D.JInstS.
Import ListNotations.
Open Scope Z_scope.

Theorem MRS_vmgrow : forall mm mo mo', MRS mm mo -> vm_grow mo mo' -> MRS mm mo'.
Proof.
  intros mm mo mo' H (F & A & K).
  destruct F as (Efd & Eio & Efs & Epr & Eli & Eti & Ers & Esb & Ebk & Elm & Emb & Eis).
  destruct A as ((l & Hl & _) & Hold).
  destruct K as (K1 & K2).
  destruct H as (F1 & F2 & Hfd & Hio & Hfs & Hpr & Hli & Hti & Hrs & Hsb & Hbk & Hlm & Hmb & His & Hinc & Hchg & Hmat
                 & SH1 & SH2 & Z0).
  destruct Hchg as (Hce & rest & Hperm).
  unfold MRS, m_fds. rewrite Efd, Eio, Efs, Epr, Eli, Eti, Ers, Esb, Ebk, Elm, Emb, Eis.
  split; [exact F1|]. split; [exact F2|].
  do 12 (split; [assumption|]).
  split.
  { intros e He. rewrite Hl. apply in_or_app. right. exact (Hinc e He). }
  split.
  { split.
    - intros e He. specialize (Hce e He). pose proof (Hold e (Hinc e He)) as Ho.
      unfold ent_chg, ent_charge in *. lia.
    - exists (rest ++ List.filter pos_ent l). rewrite Hl, filter_app.
      eapply Permutation_trans; [apply Permutation_app_comm|].
      rewrite app_assoc. apply Permutation_app_tail. exact Hperm. }
  split; [exact Hmat|].
  split.
  { intros e He Hs. apply SH1; [|exact Hs]. exact (K1 e He Hs). }
  split.
  { intros a n Hs Hr. apply SH2; [exact Hs|]. exact (K2 a n Hs Hr). }
  exact Z0.
Qed.

(** the glue class's premise at MR := MRS *)
Theorem MR_clV_MRS : forall mo0, vmgrow_stable (fun mo => forall mm, MRS mm mo0 -> MRS mm mo).
Proof. intros mo0 mo mo' G P mm H0. exact (MRS_vmgrow mm mo mo' (P mm H0) G). Qed.

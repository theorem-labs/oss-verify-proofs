(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.openssl.bndiv.lib.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS.
From OSSVerify.Proofs.openssl.bndiv.lib.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.openssl.bndiv.lib Require Import A.Layout A.Shadow A.RT_iface A.D_defs A.D_kit B.R_sizeclass A.R_cache_defs A.R_prim_defs
  A.R_thread A.R_m2s A.R_leaves A.R_poison A.R_setshadow A.R_glue_defs A.R_sec_defs A.R_depot_defs A.R_fs_defs A.R_tlsgetaddr A.R_intalloc
  A.R_quar_defs A.R_qput A.R_qenqueue A.R_asan_free A.R_prim_kit
  A.RT_state A.RT_rep A.RT_frame A.RT_trans A.RT_facts0 A.RT_sep A.RT_malstate A.RT_freelift A.RT_geo0 A.RT_fkit A.RT_freestate A.RT_freeA A.RT_freeA2
  A.RT_freestmt A.RT_freeC A.RT_freeD A.RT_freeF A.RT_freeG A.RT_freeE A.RT_freeH A.RT_refreekA A.RT_refreekC A.RT_refreekD A.RT_refreekL.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
Lemma aclient_split_r : forall (Σ : rtsA) (live0 : list (Z * Z)) usp x, geo_ok Σ -> l_ACEIL (lay Σ) + 0xFFB0 <= usp ->
  (forall p n, In (p, n) live0 ->
      (exists c i, 1 <= c <= 31 /\ nth_error (r_st (pr Σ c)) i = Some (CkAlloc n) /\ p = p_ubeg (l_SB (lay Σ)) c i n)
      \/ (exists k s, nth_error (sec Σ) k = Some s /\ s_quar s = false /\ s_n s = n /\ p = s_ubeg s)) ->
  aclient live0 (frames Σ) usp x -> outside [(l_ACEIL (lay Σ), usp)] x.
Proof.
  intros Σ live0 usp x HG Hsp HL Hx.
  pose proof (Z.le_refl (l_ACEIL (lay Σ))) as HR.
  apply (kv_client Σ [(l_ACEIL (lay Σ), usp)] [] [] [] usp HG (sk_img Σ _ usp HG HR) (sk_grant Σ _ usp HG HR)
           (sk_slot Σ _ usp HG HR) (sk_shad_app Σ _ usp HG HR) (sk_secmap Σ _ usp HG HR)
           ltac:(intros a n H1 H2; cbn [disjoint_from]; split; [lia | exact I]) ltac:(apply Forall_forall; intros; exact I) live0); [| exact Hx].
  - intros p n Hin. destruct (HL p n Hin) as [(c & i & Hc & Hn & ->)|(k & s & Hk & Hq & Hsn & ->)]; [left | right].
    + exists c, i. split; [exact Hc|]. split; [exact Hn|]. split; [reflexivity | intros []].
    + exists k, s. split; [exact Hk|]. split; [exact Hq|]. split; [exact Hsn|]. split; [reflexivity | intros []].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
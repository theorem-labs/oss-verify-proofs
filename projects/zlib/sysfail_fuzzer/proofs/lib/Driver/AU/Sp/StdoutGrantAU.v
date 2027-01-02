(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA ArmStmtSAU.
Local Open Scope Z_scope.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation CI := (AMalloc_iface.aci AI).
#[local] Abbreviation lo := (r_rlo RBstdout).
#[local] Abbreviation hi := (r_rhi RBstdout).
#[local] Abbreviation shadow := AsanEmbed.shad.

Lemma from_image_shadow {rc : runConstT} (m m' : mem) :
  (forall a, ABase.in_ranges CI a -> m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a)) /\
    (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) ->
  forall x, shadow lo <= x < shadow hi -> m' (Mem.wa x) = m (Mem.wa x) /\
    (wview psegsAUS m (Mem.wa x) <> None -> wview psegsAUS m' (Mem.wa x) <> None).
Proof.
  intros kept x range. set (a := 8 * (x - AsanEmbed.ASHOFF)).
  assert (bounds : lo = 8 * (shadow lo - AsanEmbed.ASHOFF) /\ hi = 8 * (shadow hi - AsanEmbed.ASHOFF))
    by (vm_compute;split;reflexivity).
  assert (range_a : lo <= a < hi) by (unfold a;lia).
  replace x with (shadow_of a).
  - apply kept. rewrite AInstanceFSAU.AI_SA_aci. eapply GlobalShadowAU.covb_in_ranges;[exact range_a|vm_compute;reflexivity].
  - unfold a,shadow_of,SHB. rewrite Z.shiftr_div_pow2 by lia. unfold AsanEmbed.ASHOFF. Z.div_mod_to_equations;lia.
Qed.

Lemma keep {rc : runConstT} F R st LA LBL m m' sp (X : Z -> Prop) :
  AMalloc_iface.AHEAP AI (ac_L F) R st (LBa F LA LBL) m ->
  (forall a, 0 <= a < 2^64 -> AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ X a ->
    m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)) ->
  (forall a, X a -> (exists b, In b (lib_arenaA LA) /\ ab3_addr b + 16 <= a < ab3_addr b + ab3_size b) \/ A_hookStmt.hook_XA a) ->
  forall x, shadow lo <= x < shadow hi -> m' (Mem.wa x) = m (Mem.wa x) /\
    (wview psegsAUS m (Mem.wa x) <> None -> wview psegsAUS m' (Mem.wa x) <> None).
Proof.
  intros heap kept loc x range.
  assert (facts : 0 <= shadow lo /\ shadow hi <= 2^64 /\ ABase.KLS <= shadow lo /\ shadow hi <= 0x10007fff8000 /\
    lo = 8 * (shadow lo - AsanEmbed.ASHOFF) /\ hi = 8 * (shadow hi - AsanEmbed.ASHOFF) /\
    PAEF_BLOCK + 12 <= shadow lo /\ AddrAUS.d_fa_n + 4 <= shadow lo) by (vm_compute; repeat split; congruence).
  apply kept; [lia| |].
  - right; right; right. exists (8 * (x - AsanEmbed.ASHOFF)). split; [right;left|symmetry;apply AMalloc_iface.shad_unshad].
    rewrite AInstanceFSAU.AI_SA_aci. eapply (GlobalShadowAU.covb_in_ranges _ _ lo hi); [lia|vm_compute;reflexivity].
  - intro HX. destruct (loc _ HX) as [(b & inside & cell)|hook]; [|unfold A_hookStmt.hook_XA in hook; lia].
    assert (inside' : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; now apply In_lib_arenaA).
    destruct (blkA_range AI _ _ _ F LA LBL m b heap inside') as [H _]. apply (ABase.ablk_clear_band _ _ x H); lia.
Qed.

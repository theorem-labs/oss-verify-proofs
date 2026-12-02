(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Image Frame Cells RunConst Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA RTlsA StdioFilesA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ArmLocalKitSA KeepDefsSAU ShzArithA SAU_fr_RK.
Import ListNotations.
Local Open Scope Z_scope.

Definition end_address := AddrAUS.d_sc_astr + 40001.

Lemma outside_writes W m m' :
  munch W m m' -> wmono psegsAUS m m' ->
  disjoint_from W AddrAUS.d_sc_astr 40001 ->
  KeepDefsSAU.astr_okSAU m -> KeepDefsSAU.astr_okSAU m'.
Proof.
  intros writes mono apart (bytes & cells & valid).
  exists bytes. split; [|exact valid].
  eapply rw_cells_transport; [exact cells|exact writes|exact mono|].
  exact apart.
Qed.

Lemma slot_bounds {rc:runConstT} FB :
  ABase.ablk FB (FB+1024) -> end_address <= FB /\ end_address <= shadow_of FB.
Proof.
  intros block. pose proof (ArmLocalKitSA.slot_bandsA FB block) as (frame & _ & image & shadow & _).
  assert (end_address <= ABase.AIMG_HI) by (apply Z.leb_le; vm_compute; reflexivity).
  lia.
Qed.

Lemma stack_bound {rc:runConstT} F :
  actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> end_address <= ac_s1 F - 16.
Proof.
  intros (_ & lo & depth & _) sp. pose proof (@ATOP_lo rc) as top.
  assert (end_address <= ATOP_MIN) by (apply Z.leb_le; vm_compute; reflexivity).
  unfold ARM_STACK_A, SAU_DS_FRAME, ATOP_MIN in *. lia.
Qed.

Lemma after_note {rc:runConstT} F FB m m' :
  actx_okA F ->
  munch (A_nsiteS.noteWA (arm_ctxA F FB) (ac_s1 F)) m m' -> wmono psegsAUS m m' ->
  KeepDefsSAU.astr_okSAU m -> KeepDefsSAU.astr_okSAU m'.
Proof.
  intros ok writes mono. eapply outside_writes; [exact writes|exact mono|].
  pose proof ok as (_ & lo & _ & _ & _ & _ & _ & _ & fake & _).
  assert (vm : AddrAUS.img_hi <= V_A F) by (unfold actx_okA in ok; tauto).
  assert (img : end_address <= AddrAUS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (floor : AddrAUS.img_hi <= ATOP_MIN) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (sh : end_address <= SHB) by (apply Z.leb_le; vm_compute; reflexivity).
  pose proof (@ATOP_lo rc) as top.
  pose proof (ABase.ablk_lin _ _ fake) as (_ & nonneg & _).
  assert (above : AddrAUS.img_hi <= ABase.al_fake (ac_L F)).
  { destruct fake as [[f _]|[f _]]; unfold ABase.AIMG_HI, ABase.KLS, HIGHMEM_LO in *; lia. }
  change (disjoint_from (A_nsiteS.noteWA F (ac_s1 F)) AddrAUS.d_sc_astr 40001).
  unfold A_nsiteS.noteWA. cbn [disjoint_from fst snd].
  fold end_address. rewrite !ShzArithA.shadow_of_div.
  repeat split; try exact I; try (left; lia);
    first [left; apply Z.leb_le; vm_compute; reflexivity|right; apply Z.leb_le; vm_compute; reflexivity].
Qed.

Lemma after_query_slot {rc:runConstT} F FB off m mx :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> ABase.ablk FB (FB+1024) -> 0<=off ->
  sbufs_cellsA mx ->
  munch [(FB+off,FB+(off+4));(shadow_of FB+off/8,shadow_of FB+(off/8+1));(ac_s1 F-16,ac_s1 F)] m mx ->
  KeepDefsSAU.astr_okSAU m -> KeepDefsSAU.astr_okSAU mx.
Proof.
  intros ok top block offset (_ & _ & (sa & _ & _ & _ & writable) & _) writes.
  change (forall i, 0<=i<40001 -> wview psegsAUS mx (wa (AddrAUS.d_sc_astr+i))<>None) in writable.
  pose proof (slot_bounds FB block) as (fb & sh). pose proof (stack_bound F ok top) as stack.
  unfold end_address in fb,sh,stack. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SAU_fr_RK.astr_ok_keepSAU.
  intros a inside. split.
  - apply writes;rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by lia.
    cbn [outside fst snd]. intuition lia.
  - intros _. replace a with (AddrAUS.d_sc_astr+(a-AddrAUS.d_sc_astr)) by lia. apply writable;lia.
Qed.

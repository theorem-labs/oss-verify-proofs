(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Frame Cells Mem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU.
Import ListNotations.
Local Open Scope Z_scope.

Lemma after_read {rc:runConstT} (F:actxA) depth m m' :
  actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> 0 <= depth <= 64 ->
  munch [(V_A F+16,V_A F+24);(ac_s1 F-depth,ac_s1 F)] m m' -> wmono psegsAUS m m' ->
  KeepDefsSAU.astr_okSAU m -> KeepDefsSAU.astr_okSAU m'.
Proof.
  intros ctx top dr writes mono (bytes & cell & valid).
  exists bytes. split; [|exact valid].
  assert (image : AddrAUS.img_hi <= V_A F) by (unfold actx_okA in ctx; tauto).
  assert (floor : AddrAUS.d_sc_astr + 40001 <= ATOP_MIN) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (range : AddrAUS.d_sc_astr + 40001 <= AddrAUS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
  pose proof (@ATOP_lo rc) as low. pose proof ctx as (_ & lo & space & _).
  eapply rw_cells_transport; [exact cell|exact writes|exact mono|].
  cbn [disjoint_from cells_size csize].
  change (Z.of_nat (40001+0)) with 40001. unfold ARM_STACK_A,SAU_DS_FRAME in *.
  repeat split; try exact I; left; lia.
Qed.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg ArmStmtSAU ArmStmtSAUx LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA KeepDefsSAU SAU_fr_RK PendingStreamA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrSerializationFrameAU.
Local Open Scope Z_scope.

Section Stream.
Context {rc:runConstT}.
Definition fixed HA := DriverAstrSerializationFrameAU.with_string (LibRepFullA.librepFullAH HA).
Definition pending o pv n nb := DriverAstrSerializationFrameAU.with_string (PendingStreamA.librepPendA o pv n nb).
Local Notation base := LibRepFullA.librepFullA.
Local Notation law := LibRepFullA.lib_lawsA_full.
Local Notation tab := LibRepFullA.lib_lawsAH_full.
Local Ltac field original with_string property :=
  let T := type of property in let abstracted := eval pattern original in T in
  lazymatch abstracted with ?body _ => exact (body with_string) end.

Definition arena_law : Prop := ltac:(field base DriverAstrRepAU.rep (LibRepA.ll_arenaA _ _ law)).
Lemma arena : arena_law.
Proof.
  intros m d ps LA LBL b p A n ar h t k [rep buffer]. split;[|exact buffer].
  eapply (LibRepA.ll_arenaA _ _ law);eassumption.
Qed.

Definition fixed_arena_law HA : Prop :=
  ltac:(field (LibRepFullA.librepFullAH HA) (fixed HA) (LibRepA.ll_arenaA _ _ (tab HA))).
Lemma fixed_arena HA : fixed_arena_law HA.
Proof.
  intros m d ps LA LBL b p A n ar h t k [rep buffer]. split;[|exact buffer].
  eapply (LibRepA.ll_arenaA _ _ (tab HA));eassumption.
Qed.

Definition fixed_vm_law HA : Prop :=
  ltac:(field (LibRepFullA.librepFullAH HA) (fixed HA) (LibRepA.ll_vmA _ _ (tab HA))).
Lemma fixed_vm HA : fixed_vm_law HA.
Proof.
  intros m d d' ps LA LBL [rep buffer] h t b ar. split;[|exact buffer].
  eapply (LibRepA.ll_vmA _ _ (tab HA));eassumption.
Qed.

Lemma frame_buffer m m' :
  (forall a, 0<=a<2^64 -> ArmStmtSAU.A_DSLC_LO<=a<ArmStmtSAU.A_DSLC_HI ->
    m' (Mem.wa a) = m (Mem.wa a) /\
    (RiscvSemantics.wview DAUSImg.psegsAUS m (Mem.wa a) <> None -> RiscvSemantics.wview DAUSImg.psegsAUS m' (Mem.wa a) <> None)) ->
  KeepDefsSAU.astr_okSAU m -> KeepDefsSAU.astr_okSAU m'.
Proof.
  intros same valid. eapply SAU_fr_RK.astr_ok_keepSAU;[|exact valid].
  intros a inside. apply same.
  all: change (AddrAUS.d_sc_astr<=a<AddrAUS.d_sc_astr+40001) in inside.
  - assert (0<=AddrAUS.d_sc_astr) by (apply Z.leb_le;reflexivity).
    assert (AddrAUS.d_sc_astr+40001<2^64) by (apply Z.ltb_lt;reflexivity). lia.
  - assert (ArmStmtSAU.A_DSLC_LO<=AddrAUS.d_sc_astr) by (apply Z.leb_le;reflexivity).
    assert (AddrAUS.d_sc_astr+40001<=ArmStmtSAU.A_DSLC_HI) by (apply Z.leb_le;reflexivity). lia.
Qed.

Definition fixed_frame_law HA : Prop :=
  ltac:(field (LibRepFullA.librepFullAH HA) (fixed HA) (LibRepA.ll_frameA _ _ (tab HA))).
Lemma fixed_frame HA : fixed_frame_law HA.
Proof.
  intros m m' d ps LA LBL [rep buffer] same allocated. split.
  - exact (LibRepA.ll_frameA _ _ (tab HA) _ _ _ _ _ _ rep same allocated).
  - apply (frame_buffer m m');[|exact buffer].
    intros a word inside. apply same;[exact word|right;right;left;exact inside].
Qed.

Definition pending_frame_law o pv n nb : Prop := ltac:(
  field (PendingStreamA.librepPendA o pv n nb) (pending o pv n nb) (PendingStreamA.PEND_FRAME_A_ok o pv n nb)).
Lemma pending_frame o pv n nb : pending_frame_law o pv n nb.
Proof.
  intros m m' d ps LA LBL [rep buffer] same arena. split.
  - exact (PendingStreamA.PEND_FRAME_A_ok o pv n nb _ _ _ _ _ _ rep same arena).
  - apply (frame_buffer m m');[|exact buffer].
    intros a word inside. apply same;[exact word|right;right;left;exact inside].
Qed.
Definition pending_vm_law o pv n nb : Prop := ltac:(
  field (PendingStreamA.librepPendA o pv n nb) (pending o pv n nb) (PendingStreamA.PEND_VM_A_ok o pv n nb)).
Lemma pending_vm o pv n nb : pending_vm_law o pv n nb.
Proof.
  intros m d d' ps LA LBL [rep buffer] handles model blocks arena. split;[|exact buffer].
  eapply (PendingStreamA.PEND_VM_A_ok o pv n nb);eassumption.
Qed.

Lemma closed library hp AI F R d st m c :
  ArmStmtSAU.MemInvAc (DriverAstrSerializationFrameAU.with_string library) hp AI F R d st m c <->
  ArmStmtSAU.MemInvAc library hp AI F R d st m c /\ KeepDefsSAU.astr_okSAU m.
Proof.
  split.
  - intros (la & lb & er & inv). apply DriverAstrSerializationFrameAU.opened in inv as [old buffer].
    split;[now exists la,lb,er|exact buffer].
  - intros [old buffer]. now apply DriverAstrSerializationFrameAU.cells.
Qed.
Lemma killing library hp AI F R i pv d st m c la lb :
  ArmStmtSAUx.MemInvKcA (DriverAstrSerializationFrameAU.with_string library) hp AI F R i pv d st m c la lb ->
  ArmStmtSAUx.MemInvKcA library hp AI F R i pv d st m c la lb.
Proof.
  intros (er & vat & rel & wf & chain & scratch & heap & [obj buffer] & rest).
  exists er. do 7 (split;[assumption|]). exact rest.
Qed.
End Stream.

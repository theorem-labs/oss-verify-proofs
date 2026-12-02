(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderNewTableA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
Import -(notations) DslZlib DslZlibS.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation ablk3 := (aptrA*Z*Z)%type.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
Local Notation z4bA := (repeat (Z_to_bv 8 0) 4).
Local Notation zeros n := (repeat (Z_to_bv 8 0) n).
Definition header_cells (h:gz_header) (ex nz cz:Z) : list cell :=
 [C4(wz(gzh_text h)); CB 4 z4bA; C8(wz(gzh_time h)); C4(wz(gzh_xflags h)); C4(wz(gzh_os h)); C8(wz ex);
  C4(wz(gzh_extra_len h)); C4(wz(gzh_extra_max h)); C8(wz nz); C4(wz(gzh_name_max h)); CB 4 z4bA; C8(wz cz);
  C4(wz(gzh_comm_max h)); C4(wz(gzh_hcrc h)); C4(wz(gzh_done h)); CB 4 z4bA].
Definition h18A_hcells (ex emx nz nmx cz cmx : Z) : list cell :=
  header_cells (mkGZH 0 0 0 0 None 0 emx None nmx None cmx 0 0) ex nz cz.
Lemma h18A_hcells_size : forall ex emx nz nmx cz cmx, Z.of_nat (cells_size (h18A_hcells ex emx nz nmx cz cmx)) = 80.
Proof. intros. reflexivity. Qed.
Section Cells.
  Context {rc : runConstT}.
  Lemma rw_cells_atA : forall m A cs, rw_cells psegsAUS m A cs -> forall k c rest, skipn k cs = c :: rest ->
    rw_cells psegsAUS m (A + Z.of_nat (cells_size (firstn k cs))) [c].
  Proof.
    intros m A cs H k c rest E. rewrite <- (firstn_skipn k cs), E in H.
    apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAUS _ _ _ _)) in H. destruct H as [_ H].
    apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAUS _ _ [c] rest)) in H.
    exact (proj1 H).
  Qed.
  Lemma h18A_fill_postA : forall m hb ep emx np nmx cp cmx,
    rw_cells psegsAUS m hb [CB 24 (zeros 24); C8 (wz ep); CB 4 (zeros 4); C4 (wz emx); C8 (wz np); C4 (wz nmx);
                         CB 4 (zeros 4); C8 (wz cp); C4 (wz cmx); CB 12 (zeros 12)] ->
    rw_cells psegsAUS m hb (h18A_hcells ep emx np nmx cp cmx).
  Proof.
    intros m hb ep emx np nmx cp cmx H. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.InitMem.rw_cells_recast; [exact H| | | reflexivity].
    - unfold h18A_hcells. cbn. repeat split; reflexivity.
    - unfold h18A_hcells. reflexivity.
  Qed.
  Lemma representation m HA id s (h:gz_header) ex nz cz :
    rw_cells psegsAUS m s (header_cells h ex nz cz) -> 0<s -> s mod 8=0 -> s+2^8<=2^64 ->
    ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA id 1) (gzh_extra h) ex ->
    ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA id 2) (gzh_name h) nz ->
    ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA id 3) (gzh_comment h) cz ->
    0<=gzh_time h<2^64 -> 0<=gzh_extra_len h<2^32 -> 0<=gzh_extra_max h<2^32 ->
    0<=gzh_name_max h<2^32 -> 0<=gzh_comm_max h<2^32 ->
    -2^31<=gzh_text h<2^31 -> -2^31<=gzh_xflags h<2^31 -> -2^31<=gzh_os h<2^31 ->
    -2^31<=gzh_hcrc h<2^31 -> -2^31<=gzh_done h<2^31 ->
    ZtRepA.gzh_cellsA m HA id s h.
  Proof.
    intros HF S0 S8 SB OE ON OC TM EL EM NM CM TX XF OS HC DN.
    unfold ZtRepA.gzh_cellsA.
    split; [lia|]. split; [lia|]. split; [lia|]. exists ex, nz, cz.
    split; [exact OE|]. split; [exact ON|]. split; [exact OC|].
    pose proof (rw_cells_atA _ _ _ HF 0 _ _ eq_refl) as F0. pose proof (rw_cells_atA _ _ _ HF 2 _ _ eq_refl) as F8.
    pose proof (rw_cells_atA _ _ _ HF 3 _ _ eq_refl) as F16. pose proof (rw_cells_atA _ _ _ HF 4 _ _ eq_refl) as F20.
    pose proof (rw_cells_atA _ _ _ HF 5 _ _ eq_refl) as F24. pose proof (rw_cells_atA _ _ _ HF 6 _ _ eq_refl) as F32.
    pose proof (rw_cells_atA _ _ _ HF 7 _ _ eq_refl) as F36. pose proof (rw_cells_atA _ _ _ HF 8 _ _ eq_refl) as F40.
    pose proof (rw_cells_atA _ _ _ HF 9 _ _ eq_refl) as F48. pose proof (rw_cells_atA _ _ _ HF 11 _ _ eq_refl) as F56.
    pose proof (rw_cells_atA _ _ _ HF 12 _ _ eq_refl) as F64. pose proof (rw_cells_atA _ _ _ HF 13 _ _ eq_refl) as F68.
    pose proof (rw_cells_atA _ _ _ HF 14 _ _ eq_refl) as F72.
    cbn [firstn header_cells cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in F0, F8, F16, F20, F24, F32, F36, F40,
      F48, F56, F64, F68, F72.
    split; [exact F0|]. split; [exact F8|]. split; [exact F16|]. split; [exact F20|]. split; [exact F24|].
    split; [exact F32|]. split; [exact F36|]. split; [exact F40|]. split; [exact F48|]. split; [exact F56|].
    split; [exact F64|]. split; [exact F68|]. split; [exact F72|].
    repeat split;lia.
  Qed.
  Lemma gzh_cellsA_H18 : forall m HA id s (ex emx nz nmx cz cmx : Z) (eo no co : option (list Z)),
    rw_cells psegsAUS m s (h18A_hcells ex emx nz nmx cz cmx) ->
    0 < s -> s mod 8 = 0 -> s + 2^8 <= 2^64 ->
    ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA id 1) eo ex -> ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA id 2) no nz ->
    ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA id 3) co cz ->
    0 <= emx < 2^32 -> 0 <= nmx < 2^32 -> 0 <= cmx < 2^32 ->
    ZtRepA.gzh_cellsA m HA id s (mkGZH 0 0 0 0 eo 0 emx no nmx co cmx 0 0).
  Proof.
    intros m HA id s ex emx nz nmx cz cmx eo no co cells lo align top e n c er nr cr.
    eapply (representation m HA id s _ ex nz cz);first [exact cells|exact lo|exact align|exact top|exact e|exact n|exact c|cbn;lia].
  Qed.
End Cells.

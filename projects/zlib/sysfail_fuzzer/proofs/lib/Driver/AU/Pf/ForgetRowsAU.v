(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA AZrunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import ForgetScanAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Arr.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HclearListS.
Open Scope Z_scope.
Lemma selected m V v i k p n : VAT psegsAUS m V v -> vmc_wf v -> 0<=i<16 ->
  nth_error (mv_h v) (Z.to_nat i)=Some(k,p,n) -> rw_cells psegsAUS m (V+24*i+192) (hcell(k,p,n)).
Proof.
  intros VAT0 WF IR NTH. destruct (proj1 (VAT_hsplit psegsAUS m V v (wf_h_len v WF)) VAT0) as (_ & H & _).
  destruct (nth_error_split _ _ _ NTH) as (l & r & E & LEN). rewrite E in H.
  destruct (proj1 (hcells_split3 psegsAUS m (V+192) l (k,p,n) r) H) as (_ & C & _).
  rewrite LEN,Z2Nat.id in C by lia. replace (V+24*i+192) with (V+192+24*i) by ring. exact C.
Qed.
Lemma clear_result m mx V v i k p n : VAT psegsAUS m V v -> vmc_wf v -> 0<=i<16 ->
  nth_error (mv_h v) (Z.to_nat i)=Some(k,p,n) -> munch [(V+24*i+192,V+24*i+192+24)] m mx -> wmono psegsAUS m mx ->
  rw_cells psegsAUS mx (V+24*i+192) (hcell hzero) -> VAT psegsAUS mx V (set_h v (hclear_list (mv_h v) (Z.to_nat i))).
Proof.
  intros V0 WF IR NTH MU WM W. pose proof (wf_h_len v WF) as LEN. unfold NHANDLES in LEN.
  destruct (proj1 (VAT_hsplit psegsAUS m V v LEN) V0) as (VL & VH & VR).
  destruct (nth_error_split _ _ _ NTH) as (pre & post & E & LPRE). rewrite E in VH.
  destruct (proj1 (hcells_split3 psegsAUS m (V+192) pre (k,p,n) post) VH) as (H1 & C & H2).
  assert (HC:hclear_list (mv_h v) (Z.to_nat i)=pre++hzero::post).
  { unfold hclear_list. rewrite E,firstn_app,LPRE,firstn_all2,Nat.sub_diag by lia.
    cbn [firstn]. rewrite app_nil_r,skipn_app,LPRE.
    replace (S (Z.to_nat i)-Z.to_nat i)%nat with 1%nat by lia. rewrite skipn_all2 by lia. reflexivity. }
  assert (HL:length (hclear_list (mv_h v) (Z.to_nat i))=NHANDLES) by (rewrite hclear_list_length;[exact LEN|lia]).
  apply (proj2 (VAT_hsplit psegsAUS mx V (set_h v (hclear_list (mv_h v) (Z.to_nat i))) HL)).
  cbn [mv_h set_h]. rewrite HC. split;[|split].
  - eapply rw_cells_transport;[exact VL|exact MU|exact WM|cbn;lia].
  - apply (proj2 (hcells_split3 psegsAUS mx (V+192) pre hzero post)). rewrite LPRE,Z2Nat.id by lia. split;[|split].
    + eapply rw_cells_transport;[exact H1|exact MU|exact WM|cbn;rewrite hcells_size,LPRE,Nat2Z.inj_mul,Z2Nat.id by lia;cbn;lia].
    + replace (V+192+24*i) with (V+24*i+192) by ring. exact W.
    + rewrite LPRE,Z2Nat.id in H2 by lia. eapply rw_cells_transport;[exact H2|exact MU|exact WM|cbn;lia].
  - eapply rw_cells_transport;[exact VR|exact MU|exact WM|cbn;lia].
Qed.

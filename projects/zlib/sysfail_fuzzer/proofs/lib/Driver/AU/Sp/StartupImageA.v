(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Uint63.
From Stdlib Require PrimString.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs.
Local Notation seg3 :=
  OSSVerify.zlib.sysfail_fuzzer.images.AsanUbsan.AsanUbsan_segment_003.

 
Definition s3z (a : Z) : bool :=
  match segment_byte_at (seg_bytes seg3) (Z.to_N (a - AddrAUS.seg3_lo)) with
  | Some b => Z.eqb (bv_unsigned b) 0
  | None => false
  end.
Lemma seg3_find : forall a, AddrAUS.seg3_lo <= a < AddrAUS.img_hi -> find_segment asegs a 1 = Some seg3.
Proof.
  intros a Ha. rewrite AImg.a_find_segment_1 by lia.
  rewrite (proj2 (Z.leb_gt (a + 1) AddrAUS.seg0_hi)) by lia.
  rewrite (proj2 (Z.leb_gt (a + 1) AddrAUS.seg1_hi)) by lia.
  rewrite (proj2 (Z.leb_gt (a + 1) AddrAUS.seg2_hi)) by lia.
  rewrite (proj2 (Z.leb_le AddrAUS.seg3_lo a)) by lia.
  rewrite (proj2 (Z.leb_le (a + 1) AddrAUS.img_hi)) by lia.
  rewrite !Bool.andb_false_r. reflexivity.
Qed.

Lemma seg3_rom : forall a, AddrAUS.seg3_lo <= a < AddrAUS.img_hi ->
  seg_rom asegs (wa a) = segment_byte_at (seg_bytes seg3) (Z.to_N (a - AddrAUS.seg3_lo)).
Proof.
  intros a Ha. unfold seg_rom, memory_read. rewrite wa_unsigned by lia. change (Z.of_N 1) with 1.
  rewrite (seg3_find a Ha).
  replace (seg_readable seg3) with true by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base seg3)) with AddrAUS.seg3_lo by (vm_compute; reflexivity).
  change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes].
  destruct (segment_byte_at _ _); reflexivity.
Qed.

Lemma seg3_wview : forall a, AddrAUS.seg3_lo <= a < AddrAUS.img_hi ->
  wview asegs (fun _ => None) (wa a) = segment_byte_at (seg_bytes seg3) (Z.to_N (a - AddrAUS.seg3_lo)).
Proof.
  intros a Ha. unfold wview. rewrite wa_unsigned by lia. rewrite (seg3_find a Ha).
  replace (seg_writable seg3) with true by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base seg3)) with AddrAUS.seg3_lo by (vm_compute; reflexivity).
  reflexivity.
Qed.

Lemma s3z_byte : forall a, s3z a = true -> AddrAUS.seg3_lo <= a < AddrAUS.img_hi ->
  seg_rom asegs (wa a) = Some (Z_to_bv 8 0) /\ wview asegs (fun _ => None) (wa a) <> None.
Proof.
  intros a H Ha. unfold s3z in H. rewrite (seg3_rom a Ha), (seg3_wview a Ha).
  destruct (segment_byte_at _ _) as [b|]; [|discriminate]. apply Z.eqb_eq in H.
  split; [|discriminate]. f_equal. apply bv_eq. rewrite Z_to_bv_unsigned, H. reflexivity.
Qed.

 
Module DSDflt.
  Import PrimString.
  Definition empty : PrimString.string := ""%pstring.
End DSDflt.
 
Definition chunk3 : PrimString.string := match seg_bytes seg3 with [c] => c | _ => DSDflt.empty end.
Lemma seg3_bytes : seg_bytes seg3 = [chunk3].
Proof. vm_compute. reflexivity. Qed.
Lemma chunk3_bytes : Z.to_N (Uint63.to_Z (PrimString.length chunk3) / 2) = Z.to_N (AddrAUS.img_hi - AddrAUS.seg3_lo).
Proof. vm_compute. reflexivity. Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require HexScanFast.
From Stdlib Require Uint63.

Definition zero_scan (lo len : Z) :=
  HexScanFast.scanP (HexScanFast.byte_zeroI chunk3) 64
    (Uint63.of_Z (lo - AddrAUS.seg3_lo)) (Uint63.of_Z len).

Local Opaque chunk3 HexScanFast.scanP HexScanFast.byte_zeroI.
Lemma zero_scan_ok : forall lo len,
  AddrAUS.seg3_lo <= lo -> lo + len <= AddrAUS.img_hi ->
  zero_scan lo (len) = true -> forall i, 0 <= i < len -> s3z (lo + i) = true.
Proof.
  intros lo len lower upper scan i hi.
  unfold zero_scan in scan.
  pose proof (HexScanFast.scanP_sound _ 64 _ _ scan) as checked.
  rewrite !Uint63.of_Z_spec, !Z.mod_small in checked by (change Uint63.wB with 9223372036854775808; lia).
  specialize (checked ltac:(change Uint63.wB with 9223372036854775808; lia) i hi).
  apply HexScanFast.byte_zeroI_sound in checked.
  rewrite Uint63.of_Z_spec, Z.mod_small in checked by (change Uint63.wB with 9223372036854775808; lia).
  unfold s3z. rewrite seg3_bytes. cbn [segment_byte_at]. rewrite chunk3_bytes.
  replace (lo + i - AddrAUS.seg3_lo) with (lo - AddrAUS.seg3_lo + i) by lia.
  rewrite (proj2 (N.ltb_lt _ _)) by lia. rewrite checked. reflexivity.
Qed.

Local Transparent chunk3 HexScanFast.scanP HexScanFast.byte_zeroI.
Lemma depot_scan : zero_scan AddrAUS.d__ZN11__sanitizerL8theDepotE (2^22) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma tab_img_zero : forall x, AddrAUS.d__ZN11__sanitizerL8theDepotE <= x < AddrAUS.d__ZN11__sanitizerL8theDepotE + 2^22 ->
  seg_rom asegs (wa x) = Some (Z_to_bv 8 0) /\ wview asegs (fun _ => None) (wa x) <> None.
Proof.
  intros x H. change (2^22) with 4194304 in H. apply s3z_byte; [|lia].
  replace x with (AddrAUS.d__ZN11__sanitizerL8theDepotE + (x - AddrAUS.d__ZN11__sanitizerL8theDepotE)) by ring.
  apply (zero_scan_ok AddrAUS.d__ZN11__sanitizerL8theDepotE 4194304 ltac:(lia) ltac:(lia) depot_scan). lia.
Qed.

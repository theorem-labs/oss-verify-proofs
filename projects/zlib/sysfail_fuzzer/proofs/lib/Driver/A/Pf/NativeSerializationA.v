(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerCallA SerializerRepresentationA
  SerializerRawA SerializerUnsupportedA NativeDescriptorA NativeGzipA NativeStreamsA
  SA_ser_callS SnapshotModelA ObjectA SnapshotA.

Section Image.
Context {rc:runConstT}.
Definition serializer : SnapshotModelA.serialize.
Proof.
 eapply SerializerCallA.ser_callSA. unfold SA_ser_callS.ser_lawsSA.
 refine (conj _ (conj _ (conj NativeStreamsA.deflate (conj NativeStreamsA.inflate
  (conj SerializerRawA.raw (conj SerializerRawA.zbuf (conj NativeGzipA.gzip
  (conj NativeDescriptorA.descriptor SerializerUnsupportedA.bad)))))))).
 - apply SerializerRepresentationA.LR_KINDS_lawSA_ok.
 - apply SerializerRepresentationA.lr_slotx_lawSA_ok.
Qed.
Definition object resv:=ObjectA.object serializer resv.
Definition snapshot resv:=SnapshotA.snapshot resv serializer.
End Image.

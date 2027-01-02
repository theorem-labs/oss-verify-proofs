(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.Z2IH64 — RtGlueIface r9's IH64 and IHL at ZL2/Z2Inst.zo2 (pc-inflate,           ;           s2). NEW.

    Assembly only: every piece is an existing theorem.
    - IH1, IH7: ZL2/Z2IH17 (ih1_zo2; ih7_zo2 under IE_OK ie, which ie_ok_const gives at ie := fun _ => RZ_OK);
    - IH2P / IH4P at enc64 and enclong: ZL2/Z2IH2All (ih2p_64_zo2, ih2p_long_zo2, ih4p_64_zo2, ih4p_long_zo2);
    - IH3P at enc64 and enclong: ZL2/Z2IH3All (ih3p_64_zo2, ih3p_long_zo2);
    - IHC: ZL2/Z2IHC (ihc_zo2);
    - IH6: ZL2/Z2IH6S (ih6_spec_cb), at cu := the Spec model's uncompress2 ZL2W/RtCuSpec.cu_spec only.
    [ihl_zo2] holds at every p junk grant ie cu; [ih64_zo2] at cu_spec under IE_OK ie; [ih64_zo2_ok] is the instance
    ie := fun _ => RZ_OK, with no premise. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtGlueIface
  NoAsan.ZL2.Z2Inst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2.Z2IH17 NoAsan.ZL2.Z2IH2All
  NoAsan.ZL2.Z2IH3All NoAsan.ZL2.Z2IHC NoAsan.ZL2.Z2IH6S.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtCuSpec.
Local Open Scope Z_scope.

Theorem ihl_zo2 : forall (ptr : Type) (p : ptr) junk grant ie cu, IHL (zo2 p junk grant ie cu).
Proof.
  intros ptr p junk grant ie cu. split; [| split].
  - exact (Z2IH2All.ih2p_long_zo2 ptr p junk grant ie cu).
  - exact (Z2IH3All.ih3p_long_zo2 ptr p junk grant ie cu).
  - exact (Z2IH2All.ih4p_long_zo2 ptr p junk grant ie cu).
Qed.

Theorem ih64_zo2 : forall (ptr : Type) (p : ptr) junk grant (ie : istate ptr -> Z), Z2IH17.IE_OK ie ->
  IH64 (zo2 p junk grant ie OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.cu_spec).
Proof.
  intros ptr p junk grant ie HE.
  split; [exact (Z2IH17.ih1_zo2 p junk grant ie _)|].
  split; [exact (Z2IH2All.ih2p_64_zo2 ptr p junk grant ie _)|].
  split; [exact (Z2IH3All.ih3p_64_zo2 ptr p junk grant ie _)|].
  split; [exact (Z2IH2All.ih4p_64_zo2 ptr p junk grant ie _)|].
  split; [exact (Z2IHC.ihc_zo2 p junk grant ie _)|].
  split; [| exact (Z2IH17.ih7_zo2 p junk grant ie _ HE)].
  intros c X HJ HX HB. exact (Z2IH6S.ih6_spec_cb ptr p junk grant ie c X HJ HX HB).
Qed.

Theorem ih64_zo2_ok : forall (ptr : Type) (p : ptr) junk grant,
  IH64 (zo2 p junk grant (fun _ => RZ_OK)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.cu_spec).
Proof. intros ptr p junk grant. apply ih64_zo2. apply Z2IH17.ie_ok_const. Qed.

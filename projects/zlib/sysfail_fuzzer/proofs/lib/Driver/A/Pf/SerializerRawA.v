(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA SerializerLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerOutputA SerializerPayloadA SerializerInvokeA SerializerContractA SerializerDispatchA SerializerBytesA SerializerPreparedA SerializerRegionA SA_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameEntSA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Opaque Z.to_nat.
Module G:=SerializerRegionA.
Module P:=SerializerPreparedA.
Section Bytes.
Context {rc:runConstT}.
Lemma bytes k : 1<=k<=2 -> SA_ser_callS.ser_stmtSA LR HP AI k SA_ser_callS.ser_bytes_streamfSA.
Proof.
 intros HK. unfold SA_ser_callS.ser_stmtSA;intros until m.
 intros CTX FP MC DI PS Z0 II SL SF SP GP TP RA A0 A1 A2 A3 FC. subst sp gp tp a0 a1 a2 a3.
 apply MemInvAc_iff in MC;destruct MC as (LA & LBL & errv & MO).
 destruct (SerializerPayloadA.model F RNG d st m c LA LBL errv i k n o stream MO DI II SL SF) as (BY & LN & LB0 & BC & q & a & t & BI & PE & PH).
 pose proof (proj1 CTX) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA & _).
 pose proof MO as (_ & _ & _ & _ & _ & HA0 & _).
 pose proof (ArmFrameEntSA.lb_ablk_LBa AI _ _ _ F LA LBL m HA0 FKA) as BK.
 pose proof FP as (_ & _ & RI & _).
 eapply SerializerInvokeA.invoke;[exact CTX|exact FP|exact MO|]. intros until y31. intros PF SH.
 pose proof PF as [PL HA KP WM MI ST SZ UZ REC WR TA SV].
 eapply SerializerDispatchA.valid;[lia|exact MI|exact RI|]. intros b0 b1 b6.
 unfold SerializerDispatchA.branch. rewrite (proj2 (Z.leb_le _ _) (proj2 HK)).
 destruct (SerializerOutputA.initial F K SPE CTX RNG _ m md FP KP PS Z0) as [SC SQ].
 destruct (SerializerOutputA.location F K SPE CTX RNG FP) as (S8 & HIGH & S47 & SEP & SLO & _ & RS & RQ & _).
 pose proof (@ATOP_hi rc) as AH.
 destruct (SerializerPayloadA.at_dispatch F RNG (psa_m st) _ _ fk loc sp _ m md _ n _ q a t PL HA KP BI PE PH LB0 BC) as (P0 & PHi & BB & ZB & RP & RZ).
 eapply (SerializerBytesA.ser_bytesA _ RNG (G.slot F) (shadow_of(G.slot F)) (nthN i (pws c) 0) n [] 0 (to_bytes stream));
  [exact S8|exact HIGH|exact S47|reflexivity|exact SEP|exact P0|lia|left;lia|exact LB0|change (0<=0<=4194304);lia|exact ZB|exact MI|exact BB|exact SQ|exact SC|exact RS|exact RQ|exact RP|exact RZ|].
 intros until y21. intros MU W NEW C. rewrite BY in C.
 pose proof (SerializerOutputA.frame F K SPE CTX RNG _ _ m (ser_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) fk loc sp live md m' BK eq_refl PF MU W NEW) as NPF.
 eapply SerializerContractA.supported;[exact CTX|exact FP|exact MO|exact NPF|exact FC| |].
 - unfold SA_ser_callS.PS_cellsNSA. eapply SerializerBytesA.ser_cells_conv0A_K;[apply Z2Nat.id;lia|exact LN|exact C].
 - eapply SerializerOutputA.dictionary;[exact CTX|eapply SerializerContractA.clean_dictionary;[exact CTX|exact MO|exact KP]|exact MU].
Qed.
Theorem raw : SA_ser_callS.ser_stmtSA LR HP AI K_RAW SA_ser_callS.ser_bytes_streamfSA.
Proof. apply bytes;change (1<=1<=2);lia. Qed.
Theorem zbuf : SA_ser_callS.ser_stmtSA LR HP AI K_ZBUF SA_ser_callS.ser_bytes_streamfSA.
Proof. apply bytes;change (1<=2<=2);lia. Qed.
End Bytes.

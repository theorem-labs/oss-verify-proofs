(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA SerializerLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerBodyA SerializerWritesA SerializerRegionA SerializerRangesA SerializerOutputA SerializerPreparedA SerializerLocalsA SerializerWordA SerializerDigestA StructuredStateA StructuredLayoutA DescriptorQueryA DescriptorStepsA DescriptorInlineA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require EntryKitA A_serU32A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DescriptorStream ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require H_serbytes.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Opaque Z.to_nat.
Module B:=SerializerBodyA.
Module G:=SerializerRegionA.
Module W:=SerializerWritesA.
Module D:=SerializerRangesA.
Module L:=StructuredLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerContractA SA_ser_callS.
Section Exit.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSA)(SPE:Z)(R:footprint)(d:DS)(st:PStateA)(m0:mem)(c:vmc)(LA LBL:list (AsanCtrl.aptr*Z*Z)%type)(errv:word).
Hypotheses (CTX:spctx_okSA F K SPE)(FP:fpA F R)(MO:MemInvAo LR HP AI F R d st m0 c LA LBL errv).
Variables (fk loc sp:Z)(live:list ABase.ablock)(ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word).
Let LB:=LBa F LA LBL. Let sav:=ser_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
Let body:=B.state F R (psa_m st) LB live m0 sav fk loc sp.
Definition post stream:=SA_ser_callS.ser_postSA LR HP AI F R m0 stream d st ra (wz(ac_sp F)) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
Lemma leave s m (y1 y2 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31:word)(FR:bvmap 5 word)(fc:bv 32) :
 body s m -> frm0 fc ->
 evtF psegsAS R (post s) (MS (mkR y1 y2 gp (wz RATP_A) y5 y6 y7 (wz(ac_sp F)) y9 (wz 0) y11 y12 y13 y14 y15 y16 y17 (wz fk) y19 y20 y21 y22 y23 y24 y25 (wz(shadow_of loc))(wz loc) y28 y29 y30 y31) FR (wz A_SER_REL) fc None m (seg_rom psegsAS)).
Proof.
 intros [PF SC _ BUF] FC. eapply SerializerContractA.supported;[exact CTX|exact FP|exact MO|exact PF|exact FC|exact SC|exact BUF].
Qed.
End Exit.

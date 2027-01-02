(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Frame Cells Step Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSeqAU GzDpostMonoAU GzCallInstSAU GzReadSAU GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadLoopAU.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipBulkReadLoopAU. Module F:=GzipAvailFrameAU. Module C:=GzCallInstSAU.
Local Notation img:=psegsAUS. Local Notation len xs:=(Z.of_nat (length xs)).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).

Lemma keep {rc:runConstT} resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp tp R m mf st d lib fc g acc :
  let q:=bv_unsigned sp-240 in let contents:=Loop.contents resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp tp in
  len acc<=n -> base+n<=q -> contents R m st d lib fc g acc ->
  F.post D sp tp L R lb lib fk (fun _=>False) lo m st d mf lib fc B R ->
  F.pre resv D (Loop.budget d0 d) L R mf st d lb lib fk ra sp tp fc lo B -> pin mf tp -> hand mf d lib p g ->
  munch [(q+132,q+136)] m mf -> wmono img m mf -> contents R mf st d lib fc g acc.
Proof.
  intros q contents size before (parent & pinned & held & file & flags & mode & skip & low & sum &
     prefix & (junk & tail) & past & lists & keep & maps & rest) effect pre1 pin1 hand1 wrote mono.
  assert (prefix1:GzReadSAU.buf_bytesA base acc mf).
  { eapply rw_cells_transport;[exact prefix|exact wrote|exact mono|]. cbn [disjoint_from cells_size csize];rewrite Nat.add_0_r;intuition lia. }
  assert (suffix:rw_cells img mf (base+len acc) [CB (Z.to_nat (n-len acc)) junk]).
  { eapply rw_cells_transport;[exact tail|exact wrote|exact mono|].
    cbn [disjoint_from cells_size csize];rewrite Nat.add_0_r,Z2Nat.id by lia;intuition lia. }
  unfold contents,Loop.contents;cbv zeta. do 9 (split;[assumption|]). split;[exact prefix1|]. split;[now exists junk|]. split.
  - eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA| |].
    + eapply GzDpostSeqAU.gz_call_post_transA;
        [apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|exact past|exact effect].
    + intros a [hit|impossible];tauto.
  - exact (conj lists (conj keep (conj maps rest))).
Qed.

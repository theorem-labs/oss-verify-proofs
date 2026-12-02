(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedRead GzipBulkBufferedModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAU GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadHeadAU GzipBulkReadDestinationAU GzipGetcCallerAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
Import ListNotations. Local Open Scope Z_scope.
Module M:=GzipBulkBufferedModel. Module Buf:=GzipBufferedRead.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pre:=GzipGetcCallerAU.pre. Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Definition abi m fc got (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word) ms :=
  exists i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr,
  ms=MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz got) y1 y2 y3 y4 y5 y6 y7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6)
      fr (ret_pc ra) fc None m (seg_rom img).
Definition result left k h:=if negb (left-k=?0) && negb (gz_eof h=?0) then gz_set_past 1 h else h.
Definition outcome R m d lib fc lo p dst got left g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms :=
  let k:=M.count left g in let h:=Buf.consumed g k in
  exists mf, GzReadSAU.buf_bytesA dst (Buf.bytes g k) mf /\
    munch [(dst,dst+k);(bv_unsigned sp-4368,bv_unsigned sp);(p,p+248)] m mf /\ wmono img m mf /\
    mem_inv img mf /\ stk img mf lo (bv_unsigned sp) /\
    if M.done left k g then
      hand mf d lib p (result left k h) /\ abi mf fc (got+k) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms
    else hand mf d lib p h /\ GzipBulkReadHeadAU.at_head R mf lo p (dst+k) (got+k) (left-k) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms.
Definition transfer {rc:runConstT} (resv:list (Z*Z)):Prop :=
  forall D T L R m st d lb lib fk ra sp gp tp fc lo B p g base n got k suffix s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms,
  let left:=n-got in let dst:=base+got in
  4368<=D -> 0<=got<n -> n<=32768 -> k=M.count left g -> 0<gz_have g -> gz_mode g=GZ_READ -> gz_skip g=0 ->
  -2^63<=gz_pos g -> gz_pos g+k<2^63 ->
  GzipBulkReadDestinationAU.placed m fk B base n -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  hand m d lib p g -> rw_cells img m dst [CB (Z.to_nat left) suffix] ->
  GzipBulkReadHeadAU.at_head R m lo p dst got left ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms ->
  evtF img R (outcome R m d lib fc lo p dst got left g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms.

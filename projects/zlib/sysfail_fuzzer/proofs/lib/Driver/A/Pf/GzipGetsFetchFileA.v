(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Cells Frame Walk SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipReadSmallCopyModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLdBytesU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchFileOrdinaryA GzipFetchCallerFrameA GzipFetchFileCallerA GzipFetchFileHandleA
  GzipFetchFileObjectA GzipFetchFileFiledA GzipFetchFileA GzipFetchFileStartA GzipReadFileStartFrameA GzipReadFileFrameA
  GzipReadFileHandleA GzipReadFrameA GzipRuntimePinA.
Import ListNotations. Local Open Scope Z_scope.
Module Call := GzipFetchFileCallerA.
Module FC := GzipFetchCallerFrameA.
Module C := GzCallInstSA.
Local Notation wz := (Z_to_bv 64).
Local Notation back := (wz (AddrAS.f_gzgets+884)).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation count bs := (Z.of_nat (length bs)).

Theorem run_with_eof {rc:runConstT} incoming resv D T L R m st d lb lib fk lo B p g n outer ra sp gp tp
    c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r bytes next errno :
  let SP:=bv_unsigned sp in let top:=SP + -176 in let cap:=2*gz_size g in let dx:=GzipReadFileFrameA.state d next errno in
  4528<=D -> 0<n<=32768 -> 0<cap -> gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> gz_eof g=incoming ->
  (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) -> GzipReadSmallCopyModel.ordinary r errno bytes -> GzipReadFileHandleA.room g (count bytes) ->
  GzLoadKitP.load_run (S (Z.to_nat cap)) (gz_fd g) cap [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,bytes,next,errno) ->
  GzipReadFileStartFrameA.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  FC.saved FC.gzgets p m R SP lo outer -> Z.of_nat (cells_size outer)=176 ->
  evtF psegsAS R (fun ms=>exists bo oo obj final original u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6,
    ms=MS (mkR back (wz top) gp tp u0 u1 u2 c0 c1 (wz 0) y1 y2 y3 y4 y5 y6 y7
      c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 u3 u4 u5 u6) fr back fc None final (seg_rom psegsAS) /\
    handle final dx lib p (GzipReadSmallCopyModel.fetched g bo oo r bytes) /\
    (forall old,rw_cells psegsAS m AddrAS.d_sc_io [CB 32769 old] -> rw_cells psegsAS final AddrAS.d_sc_io [CB 32769 old]) /\
    Call.filled_with_eof incoming FC.gzgets resv D T L R m st d lb lib fk lo B p g n outer ra sp tp fc r bytes next errno bo oo obj final original)
    (MS (mkR back (wz top) gp tp t0 t1 t2 c0 c1 (wz p) a1 a2 a3 a4 a5 a6 a7
      c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6) fr (wz AddrAS.f_gz_fetch) fc None m (seg_rom psegsAS)).
Proof.
  intros SP top cap dx depth width capacity mode how empty eof allowed ordinary space trace pre pinned hand caller size.
  pose proof (GzipFetchFileOrdinaryA.run incoming GzipFetchFileFramesA.gzgets back resv D T L R m st d lb lib fk lo B p g n outer ra sp gp tp
    c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r bytes next errno
    depth ltac:(lia) capacity mode how empty eof allowed ordinary space trace pre pinned hand caller size) as result.
  rewrite ret_pc_even in result by (first [split;apply Z.leb_le || apply Z.ltb_lt;reflexivity|reflexivity]). exact result.
Qed.

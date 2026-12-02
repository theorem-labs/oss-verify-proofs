(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzRdOpsNrLeafPfA.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipReadFrameA. Local Notation wz:=(Z_to_bv 64).
Definition at_head R m lo p dst got n ra (sp:word) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms :=
  let top:=bv_unsigned sp in
  exists j0 j8 j56 r2 r4 r9 link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
    ms=F.grd_ms2A (AddrAS.f_gz_read+848) p r2 (wz dst) r4 (wz n) (wz got) r9 link gp tp
      t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top /\
    F.grd_st_preA p m R top lo (F.grd_spill2A j0 j8 j56 p++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).

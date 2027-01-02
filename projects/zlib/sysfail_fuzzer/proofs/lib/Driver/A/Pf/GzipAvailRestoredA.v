(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Frame Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzOpenSA GzStateA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipAvailFrameA.
Local Open Scope Z_scope. Local Notation wz:=(Z_to_bv 64).
Local Notation rep:=(GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
Definition returned ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc m ms :=
  exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) f (ret_pc ra) fc None m (seg_rom psegsAS).
Definition outcome {rc:runConstT} D L R m d lb lib fk p g lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 h dx sx Rx ms :=
  let table:=bmapA (DState.d_blocks d) lib in let change:=GzOpenSA.gz_error_xA table p g in let final:=ms_mem ms in
  exists frx fcx libx,returned ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 frx fcx final ms /\
    GzipAvailFrameA.post D sp tp L R lb lib fk change lo m sx dx final libx fcx B Rx /\
    GzCallA.gz_bkeepA d dx lib change /\ GzCallA.gz_lkeepA d dx lib libx /\
    rep final (bmapA (DState.d_blocks dx) libx) p h /\ gz_in_heapA (bmapA (DState.d_blocks dx) libx) h libx /\
    GzOpenSA.gz_error_lookup_keepA g d dx.

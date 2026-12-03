(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg ZRepP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Definition gz_defrepC (m : mem) (L : N -> option block) (pv : Z) (z : ZIface.zstrm)
    (ds : DeflateState.deflate_state) : Prop :=
  exists HA : Z -> option Z, ZdRepP.srep_def_h ZRepP.HK_ZC m L HA pv z ds.

 
Definition gz_infrepC (m : mem) (L : N -> option block) (pv : Z) (z : ZIface.zstrm)
    (st : InflateState.inflate_state) : Prop :=
  exists HA : Z -> option Z, ZiRepP.srep_inf_h ZRepP.HK_ZC m L HA pv z st.

 
Definition gz_rhinvC (m : mem) (L : N -> option block) (p : Z) (g : gzst) : Prop :=
  GzReadM.gz_rhinv g /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.WQ g
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzUI g /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzWB g
  /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_how g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.COPY -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_avail_in g = 0)
   
  /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_size g = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_how g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.LOOK /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_again g = 0)
  /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_how g <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.COPY -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_eof g <> 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_again g = 0 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_avail_in g = 0).

 
Definition gz_whinvC (m : mem) (L : N -> option block) (p : Z) (g : gzst) : Prop :=
  GzCallP.gz_whinv DPSImg.psegsS m L p g.

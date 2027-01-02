(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.

 
Definition HKA_ZC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZRepA.hook_kindA :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZRepA.mkHKA
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.f_zcalloc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.f_zcfree 0.

 
Definition gz_defrepCA (m : mem) (L : N -> option ablk3) (pv : Z) (z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm)
    (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) : Prop :=
  exists HA : Z -> option Z,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.srep_defA_hz
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZRepA.hka_za HKA_ZC) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZRepA.hka_zf HKA_ZC)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZRepA.hka_hdr HKA_ZC) m L HA pv z ds.

 
Definition gz_infrepCA (m : mem) (L : N -> option ablk3) (pv : Z) (z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm)
    (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) : Prop :=
  exists HA : Z -> option Z,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.srep_infA_hz
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZRepA.hka_za HKA_ZC) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZRepA.hka_zf HKA_ZC)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZRepA.hka_hdr HKA_ZC) m L HA pv z st.

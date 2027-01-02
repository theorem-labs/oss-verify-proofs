(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushDriverA InflatePushOpenA
  DriverAstrRepAU DriverAstrSerializationFrameAU CoreCallsAU GzArmCallFsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SAU_fr_RK KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
Local Open Scope Z_scope.
Module Alloc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Hook := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.
Module Library := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.

Lemma string_kept {rc:runConstT} m mx :
  InflatePushOpenA.image_kept m mx -> KeepDefsSAU.astr_okSAU m -> KeepDefsSAU.astr_okSAU mx.
Proof.
  intros image. apply SAU_fr_RK.astr_ok_keepSAU. intros x inside. apply image.
  - assert (cell:exists iv, In iv (Alloc.aci AI) /\ fst iv<=A_DSLC_LO /\ A_DSLC_HI<=snd iv)
      by CoreCallsAU.operation_cell.
    destruct cell as (iv & listed & lo & hi). exists iv;split;[exact listed|].
    pose proof (GzArmCallFsAU.dslcb_ok AddrAUS.d_sc_astr 40001 x eq_refl inside). lia.
  - unfold Hook.hook_XA,PAEF_BLOCK. lia.
Qed.

Theorem returned {rc:runConstT} :
  ltac:(let T := type of (@InflatePushDriverA.returned rc) in
        let U := eval pattern Library.librepFullA in T in
        lazymatch U with ?body _ => exact (body DriverAstrRepAU.rep) end).
Proof.
  intros resv F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 R d s la lbl ha c slot z pv inp outp
    cap fl hp input st m er st' zr hd' d' s' R' ms' hd old
    native leaf site stack opened library invariant budget small selected word output address capacity head bytes size final.
  apply DriverAstrSerializationFrameAU.opened in opened as [ordinary before].
  destruct (InflatePushDriverA.returned resv F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    R d s la lbl ha c slot z pv inp outp cap fl hp input st m er st' zr hd' d' s' R' ms'
    native leaf site stack ordinary library invariant budget small selected word output address capacity head bytes size)
    as (kept & image & filed & nl & after & table). fold final in filed,after,table.
  split;[exact kept|]. split;[exact image|]. split;[exact filed|]. exists nl;split;[|exact table].
  apply DriverAstrSerializationFrameAU.opened. exact (conj after (string_kept _ _ image before)).
Qed.

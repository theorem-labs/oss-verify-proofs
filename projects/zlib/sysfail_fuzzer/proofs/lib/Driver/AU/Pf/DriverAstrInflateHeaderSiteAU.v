(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderFieldsAU DriverAstrInflateHeaderFiledAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU HeaderReadWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderFieldsAU DriverAstrInflateHeaderFiledAU HeaderSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Q := HeaderSpecAU.
Section Header.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
Local Notation ctx18 := (Q.ctx18 resv).
Local Notation H18 := DriverAstrInflateHeaderFieldsAU.filled.
Local Notation room18 := Q.room18.
Local Notation igh_post18 := (Q.igh_post18 AI DriverAstrInflateHeaderFiledAU.filed).
Definition native_site : Prop :=  forall (Q : machine_state -> Prop) (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA)
      (m : mem) (sv : list word) (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (pv hb pe pn pc me mn mc k : Z)
      (em nm cm : N) (eok nok cok : bool) (h : gz_header)
      (rcw t0 t1 t2 a2 a5 a6 a7 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx18 F FB sv -> H18 F FB RNG d s m sv slot hn z st pv hb pe pn pc me mn mc -> room18 d0 k d -> 0 <= k -> frm0 fc -> rw_cells psegsAUS m (ac_s1 F+88) [C8(wz(V_A F))] ->
    h = mkGZH 0 0 0 0 (if eok then Some (DslBytes.repeatN em 0) else None) 0 me
              (if nok then Some (DslBytes.repeatN nm 0) else None) mn
              (if cok then Some (DslBytes.repeatN cm 0) else None) mc 0 0 ->
    me = (if eok then Z.of_N em else 0) -> mn = (if nok then Z.of_N nm else 0) -> mc = (if cok then Z.of_N cm else 0) ->
    (eok = true -> 0 < pe < 2^64) -> (eok = false -> pe = 0) ->
    (nok = true -> 0 < pn < 2^64) -> (nok = false -> pn = 0) ->
    (cok = true -> 0 < pc < 2^64) -> (cok = false -> pc = 0) ->
    (forall ms' : machine_state,
       igh_post18 F FB RNG d0 k d s m sv slot hn z st hb pe pn pc me mn mc h rcw ms' -> evtFA psegsAUS RNG Q ms') ->
    evtFA psegsAUS RNG Q
      (MS (arm_regsSAU F FB rcw (wz header_ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz hb) a2 (wz pn) (wz pc)
             a5 a6 a7 (wz hb) (wz pc) (wz me) (wz mc) (wz SHB) (wz mn) t3 t4 t5 t6)
          FR (wz AddrAUS.f_inflateGetHeader) fc None m (seg_rom psegsAUS)).

End Header.

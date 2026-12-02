(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A18_wkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require HeaderAcquireA HeaderAllocateA HeaderBuffersA HeaderFieldsA HeaderFiledA HeaderFrameA HeaderReadA HeaderStoreA HeaderUpdateA HeaderNoteA HeaderScopeA SA_A18_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverCloseSiteA DriverOperationsA DriverDispatchA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module Q := SA_A18_proof.
Section Header.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
Local Notation ctx18 := (Q.ctx18 resv).
Local Notation H18 := HeaderFieldsA.filled.
Local Notation room18 := Q.room18.
Local Notation igh_post18 := (Q.igh_post18 AI HeaderFiledA.filed).
Definition native_site : Prop :=  forall (Q : machine_state -> Prop) (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA)
      (m : mem) (sv : list word) (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (pv hb pe pn pc me mn mc k : Z)
      (em nm cm : N) (eok nok cok : bool) (h : gz_header)
      (rcw t0 t1 t2 a2 a5 a6 a7 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx18 F FB sv -> H18 F FB RNG d s m sv slot hn z st pv hb pe pn pc me mn mc -> room18 d0 k d -> 0 <= k -> frm0 fc ->
    h = mkGZH 0 0 0 0 (if eok then Some (DslBytes.repeatN em 0) else None) 0 me
              (if nok then Some (DslBytes.repeatN nm 0) else None) mn
              (if cok then Some (DslBytes.repeatN cm 0) else None) mc 0 0 ->
    me = (if eok then Z.of_N em else 0) -> mn = (if nok then Z.of_N nm else 0) -> mc = (if cok then Z.of_N cm else 0) ->
    (eok = true -> 0 < pe < 2^64) -> (eok = false -> pe = 0) ->
    (nok = true -> 0 < pn < 2^64) -> (nok = false -> pn = 0) ->
    (cok = true -> 0 < pc < 2^64) -> (cok = false -> pc = 0) ->
    (forall ms' : machine_state,
       igh_post18 F FB RNG d0 k d s m sv slot hn z st hb pe pn pc me mn mc h rcw ms' -> evtFA psegsAS RNG Q ms') ->
    evtFA psegsAS RNG Q
      (MS (arm_regsSA F FB rcw (wz SA18_RET_IGH) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz hb) a2 (wz pe) (wz pc)
             a5 a6 a7 (wz hb) (wz pc) (wz me) (wz mc) (wz mn) (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_inflateGetHeader) fc None m (seg_rom psegsAS)).

Theorem operation_18_from_header :
 DriverCloseSiteA.close_spec resv -> native_site -> DriverOperationsA.operation resv 18%N.
Proof.
 intros close header. unfold DriverOperationsA.operation.
 eapply Q.SA_A18_proof with (G18:=HeaderScopeA.pending) (H18:=HeaderFieldsA.filled) (N18:=HeaderFiledA.filed) (kW:=21) (kN:=1).
 - reflexivity.
 - lia.
 - exact (HeaderFrameA.store resv).
 - exact (HeaderAcquireA.want resv close).
 - exact (HeaderAllocateA.node resv).
 - exact (HeaderReadA.bounded resv).
 - exact (HeaderBuffersA.buffer resv).
 - intros;now apply HeaderScopeA.absent.
 - exact (HeaderStoreA.extra resv).
 - exact (HeaderFieldsA.store resv).
 - exact header.
 - exact (HeaderNoteA.note resv).
 - exact (HeaderUpdateA.update resv).
 - exact DriverDispatchA.exit_kit_keep.
Qed.
End Header.

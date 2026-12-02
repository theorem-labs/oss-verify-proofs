(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderClearAU DriverAstrResetResultAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DefHeaderEntryA DriverAstrResetResultAU DriverAstrDefHeaderClearAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Section Rewind.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (F:actxA)(FB:Z)(R:footprint)(d0 d:DS)(s:PStateA)(m:mem)(c:vmc)
 (sv:list word)(hw:word)(slot:N)(hn:Z)(z:zstrm)(ds ds':deflate_state)(zr:ZRet)(pv:Z)
 (x8 x18 x19 x20 x24 x25:word)(fr:bvmap 5 word)(fc:bv 32).
Let success:=zr_rc zr=?0.
Let number:=if success then Z.land hn (-257) else hn.
Let next:=B.hs13 d slot (zr_strm zr) ds' number.
Let point:=DriverAstrDefHeaderClearAU.point F pv x8 x18 x19 x20 x24 x25 fr.
Definition post (ms:machine_state) :=
 exists fc' mx,(exists ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  ms=point fc' (if success then 1 else 0) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
   (if success then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEntryA.allocate else SAU_DEPI) mx) /\
 frm0 fc' /\ (exists cx,B.st13c LR HP AI F FB R next s mx cx sv hw /\ B.src13 next cx slot number (zr_strm zr) ds' pv (wz number)) /\
 presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\ B.room13 d0 21 next.
Lemma run t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
 B.ctx13 resv F FB sv -> B.st13c LR HP AI F FB R d s m c sv hw -> B.room13 d0 21 d ->
 frm0 fc -> B.src13 d c slot hn z ds pv hw ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.deflateReset14_m ds (mkZCall [] 0 z)=(ds',zr) ->
 evtFA psegsAUS R post (point fc 0 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEntryA.reset) t0 t1 t2 (wz pv) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 AddrAUS.f_deflateReset m).
Proof.
 intros ctx state room frm stream model. unfold point,DriverAstrDefHeaderClearAU.point. eapply ExecF.evtF_cut.
 - eapply DriverAstrResetResultAU.call_at;[exact ctx|exact state|exact room|vm_compute;reflexivity|exact frm|exact stream|exact model].
 - intros ms (fcx & mx & (b0 & b1 & b2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & w3 & w4 & w5 & w6 & ->) & frmx & bounds & pr & reset_state & src & roomx & _ & status).
   rewrite (MState.ret_pc_even OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEntryA.reset) by (vm_compute;intuition congruence).
   unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEntryA.reset. zstep. destruct (Z.eq_dec (zr_rc zr) 0) as [ok|failed].
   + rewrite ok. brF_t0 B0. eapply ExecF.evtF_mono.
     * eapply (DriverAstrDefHeaderClearAU.clear resv F FB R d0 d s mx c sv hw slot hn (zr_strm zr) ds' pv x8 x18 x19 x20 x24 x25 fr fcx);
        [exact ctx|exact reset_state|exact src|exact roomx|now apply status].
     * intros final (my & regs & cleared & keep & new_room). exists fcx,my. unfold next,number,success;rewrite ok. cbn.
       split;[exact regs|]. split;[exact frmx|]. split;[exact cleared|]. split;[eapply B.presFA_trans13;[exact pr|exact keep]|exact new_room].
   + brF_f_by B0 ltac:(first [lia|apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A13_walk.land64_nz13 (zr_rc zr));[lia|exact failed|first [exact B0|change 18446744073709551615 with (Z.ones 64);rewrite Z.land_ones by lia;exact B0]]]).
     try clear B0. zstep. apply ExecF.evtF_done.
     exists fcx,mx. unfold next,number,success. rewrite (proj2 (Z.eqb_neq _ _) failed).
     split;[unfold point,DriverAstrDefHeaderClearAU.point,SAU_DEPI;do 16 eexists;reflexivity|].
     split;[exact frmx|]. split;[|exact (conj pr roomx)]. exists c. split;[exact reset_state|].
     destruct stream as (_ & eqw & _). now rewrite <-eqw.
Qed.
End Rewind.

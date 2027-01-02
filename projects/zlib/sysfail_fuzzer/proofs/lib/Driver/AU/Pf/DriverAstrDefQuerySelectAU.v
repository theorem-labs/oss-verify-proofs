(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefQueryFinishAU DriverAstrDefQueryFoundAU DriverAstrDefQueryOpenAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrQueryPostAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import QueryContextA SA_A11_walk_1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require QueryWalkA QueryPostA DeflatePrimeBodyA DefQueryScopeA DefQueryFinishA DefQueryOpenA DefQueryFoundA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dbStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A11_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateApi2 DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
Module W:=QueryWalkA.
Module Q:=DeflatePrimeBodyA.
Module FPZ:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module I:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Local Open Scope Z_scope.
Definition after (w:option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.defh)(sl:Z): DS->Monad.M PStateA (Z*DS) :=
 let slen:=Z.land sl 1048575 in
 match w with
 | None=>retD 2
 | Some (_,n,_,ds)=>
   let '(prc,pend,bits):=DeflateApi2.deflatePending14_m ds in
   bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_get (DeflateState.ds_gzhead ds)) (fun header=>
   let line:=SU_A11_lib.query_line11 (DslZlib.WB_OF n) slen (DeflateApi2.deflateBound_gm header ds slen) (Deflate.compressBound_m slen) pend bits prc in
   bindD (znote psa_so set_so_psa line) (fun _=>retD (if prc=?0 then 0 else 1)))
 end.
Section Select.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (F:actxA)(FB:Z)(R0:footprint)(d0:DS)(m0:mem)(sv:list word).
#[local] Abbreviation G:=(arm_ctxA F FB).
#[local] Abbreviation final:=(DriverAstrQueryPostAU.final F FB R0 d0 m0 sv).
Variables (R:footprint)(d:DS)(s:PStateA)(m:mem)(c:vmc)(hw:word)(pv sl:Z).
Variables (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Theorem select w : Q.ctx09 resv F FB sv -> Q.st09c DriverAstrRepAU.rep HP AI F FB R d s m c sv hw ->
 FPZ.fpk (ac_L F) R0 R -> presFA AI G (winArmSAU F FB) m0 m -> Q.room09 d0 21 d -> Q.wres09 w d c pv hw ->
 d_pc d<=d_fe d -> d_out_bytes d+239<2^63 -> 0<=sl<2^32 -> frm0 fc ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (after w sl d) s final
  (W.state F FB m t0 t1 t2 a3 a4 a5 a6 a7 (wz (FB+512)) (wz pv) s8 s9 s10 t3 t4 t5 t6 fr fc
    (wz (FB+496)) ra (wz sl) a1 a2 (wz SA11_RET_U32)).
Proof.
 intros ctx old grow pres room source pc bytes slr f0. pose proof room as (_ & _ & mf & di).
 assert (pvr:0<=pv<2^64) by (destruct w as [[[[i n] z] ds]|];cbn [Q.wres09 Q.src09] in source;[destruct source as [h _]|];lia).
 apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
 eapply (DriverAstrDefQueryOpenAU.open_locals resv F FB R d s m c sv hw);[exact ctx|exact old|exact pvr|exact slr| |].
 - intros m1 (frame & keep) zero. destruct w as [[[[i n] z] ds]|].
   + destruct source as (pos & _);lia.
   + apply ExecF.evtF_done. apply I.implMDA_ret. eapply (DriverAstrDefQueryFinishAU.finish resv F FB R0 d0 m0 sv R d s m1 c hw (wz 0) (wz 0) 2 21);
        first [assumption|lia|eapply ASpPresSAU.presFA_trans;[exact pres|exact keep]].
 - intros m1 (frame & keep) nonzero. destruct w as [[[[i n] z] ds]|];[|contradiction].
   destruct (DeflateApi2.deflatePending14_m ds) as [[prc pend] bits] eqn:md.
   cbn [after]. rewrite md. apply ExecF.evtF_done.
   rewrite SU_A11_lib.wb_of_mod11 by (destruct source as (_ & _ & _ & h & _);lia).
   change 1048575 with (Z.ones 20);rewrite Z.land_ones by lia.
   eapply (DriverAstrDefQueryFoundAU.found resv F FB R0 d0 m0 sv R d s m1 c hw i n z ds pv (sl mod 2^20) prc pend bits);
      first [assumption|eapply ASpPresSAU.presFA_trans;[exact pres|exact keep]|apply Z.mod_pos_bound;lia].
Qed.
End Select.

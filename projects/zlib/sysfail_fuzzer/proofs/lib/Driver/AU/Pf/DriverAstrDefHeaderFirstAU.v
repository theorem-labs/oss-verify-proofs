(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderGrantAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderGrantAU DefHeaderEntryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Definition returned : Z := addr! (AddrAUS.f_dsl_step+0x2144).
Section First.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(R:footprint)(d:DS)(s:PStateA)(m:mem)(c:vmc)
 (la lb:list(aptrA*Z*Z))(er:word).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F.
Variables (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word)(fr:bvmap 5 word)(fc:bv 32).
Lemma allocate : x27=wz(V_A F) -> actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> fpA F R ->
 MemInvAo LR HP AI G R d s m c la lb er -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> dinv d ->
 implMDA R (DslPrimD.dsl_zalloc (amallocD resv) DslZlib.Lz 80 d) s
 (DriverAstrDefHeaderGrantAU.post F FB R d s m c la lb er 80 (wz returned) x8 (wz sp) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 fr fc)
 (MS (mkR x1 (wz sp) (wz(ac_gp F)) (wz RATP_A) x5 x6 x7 x8 (wz sp) x10 x11 x12 x13 x14 x15 x16 x17
      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) fr (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEntryA.allocate) fc None m (seg_rom psegsAUS)).
Proof.
 intros v ctx top fake fp opened reserve di;subst x27.
 apply B.implMDA_prefix13. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEntryA.allocate,returned in *. do 3 zstep. apply ExecF.evtF_done.
 eapply (DriverAstrDefHeaderGrantAU.call resv F FB R d s m c la lb er 80);first [exact ctx|exact top|exact fake|exact fp|exact opened|exact reserve|exact di|lia].
Qed.
End First.

(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCompressCallSiteAU DriverAstrCompressLiveAU DriverAstrCompressNativePostAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells AddrEval Step MState FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA LayoutA ShadowA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ArmLocalKitSA A_minvA GlobTabsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCompressLiveAU DriverAstrCompressCallSiteAU DriverAstrCompressNativePostAU CompressBranchAU CompressCallerAU UncompressArmAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientStmtAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Live := DriverAstrCompressLiveAU.
Module Call := DriverAstrCompressCallSiteAU.
Module Post := DriverAstrCompressNativePostAU.
Module Branch := CompressBranchAU.
Module Caller := CompressCallerAU.
Module Arm := UncompressArmAU.
Module C := CompressClientStmtAU.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module Opened := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.

Section Call.
Context {rc:runConstT}.
Variable reservations : list (Z*Z).
Variables (F:actxA) (fb:Z) (R:footprint) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32).
Variables ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 prior_status s10 s11 t3 t4 t5 t6 : word.
Variables (two:bool) (operand cap:Z) (input:list Z).
#[local] Abbreviation level := (operand mod 11-1).
#[local] Abbreviation native := (Branch.selected cap input operand two).
#[local] Abbreviation status := (wz operand).
#[local] Abbreviation entry_s8 := (wz (addr! (AddrAUS.d_sc_in - 1260))).
#[local] Abbreviation out_s8 := (if two then wz level else entry_s8).
#[local] Abbreviation ret := (if two then Caller.returned_level else Caller.returned_default).

Lemma call d0 d s sv :
  0 <= operand < 256 ->
  Arm.ctx02 reservations F fb sv -> Arm.room02 d0 8 d -> frm0 fc -> 0<=cap<=16384 ->
  Live.input F fb R d s m sv [C8 (wz cap)] input ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R
    (ZHooksS.zliftZC (amallocD reservations) afreeD req_zc G0 native d) s
    (fun r sx Rx ms => let '(v,dx):=r in let '(rcv,out,written):=v in
       -2^31<=rcv<2^31 /\ Live.resume F fb d0 R m 32 ret (wz rcv) (wz (zlength input)) status out_s8 (wz Caller.output_base) s10 s11
         (fun R' d' s' m' => Live.output F fb R' d' s' m' sv written out) dx sx Rx ms)
    (MS (arm_regsSAU F fb (wz (fb+320)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (Z.b2z two))
        a1 a2 a3 a4 a5 a6 a7 (wz (zlength input)) status entry_s8 (wz Caller.output_base) s10 s11 t3 t4 t5 t6)
      FR (wz (addr! (AddrAUS.f_dsl_step + 0x3680))) fc None m (seg_rom segs)).
Proof.
  intros side ctx room round bound ((kit & free & c & slot) & src & sr & cin & bytes & typed & bl).
  pose proof slot as (_ & (la & lbl & err & opened) & _).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply Call.at_flag with (src:=src) (la:=la) (lbl:=lbl) (err:=err) (d0:=d0) (sv:=sv);
      first [eassumption|split;[change (0<=Z.of_nat (length input));lia|exact bl]].
  - intros [[[rcv out] written] dx] sx Rx ms (dst & ticked & dr & cout & model & raw).
    cbn [fst snd] in model,raw. subst dx. unfold Call.returned in raw.
    destruct (Post.restore reservations F fb R m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cap dst d0 d s c sv la lbl err _
      ticked rcv out written sx Rx ms ctx room kit opened slot bound dr cout raw)
      as (grow & u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & frx & fx & mx &
          machine & rounding & slot' & kit' & pres & room' & cout' & output & bounded & signed & length_ok & enough).
    split;[exact signed|]. split;[exact grow|]. exists fx,mx. split.
    + unfold Arm.ret02. exists (wz ret),u0,u1,u2,v1,v2,v3,v4,v5,v6,v7,u3,u4,u5,u6,frx.
      rewrite ret_pc_even in machine by (destruct two;vm_compute;intuition congruence). exact machine.
    + split;[exact rounding|]. split.
      * split;[split;[exact kit'|split;[exact free|exists c;exact slot']]|]. exists dst.
        repeat first [assumption|split;[assumption|]|split;[lia|]|lia].
      * exact (conj pres room').
Qed.
End Call.

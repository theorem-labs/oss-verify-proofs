(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU DriverAstrWantSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require WantSlotA.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslPrimD KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA SAUSpFrame StdioFilesA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation LR := DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section Answer.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word) (lo mid:list BvBase.byte) (sv:list word).
#[local] Abbreviation G := (arm_ctxA F FB).
Definition handle (w:option ZArmsGen.infh) (pv:Z) (d:DS) (c:vmc) :=
  match w with
  | None => pv=0
  | Some (i,n,z,ds) => 0 < pv < 2^64 /\ (i<16)%N /\ 0<=n<2^64 /\
      nthN i (d_h d) h_empty = {|h_kind:=DslZlib.K_INF;h_p:=Some (ZO_inf z ds);h_n:=n|} /\ nthN i (pws c) 0=pv
  end.
Definition returned m pv t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (fr:bvmap 5 word) (fc:bv 32) :=
  MS (mkR ra (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None m (seg_rom psegsAUS).
Definition number (w:option ZArmsGen.infh) := match w with Some (_,n,_,_) => Some n | None => None end.
Definition post_at out k R d m (r:option ZArmsGen.infh*DS) s' R' ms' :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\ exists pv c' m' (fc':bv 32),
  (exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr, ms'=returned m' pv t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc') /\
  frm0 fc' /\ fpA F R' /\ MemInvAc LR HP AI G R' (snd r) s' m' c' /\ DriverAstrWantSlotAU.frame F FB lo mid sv out (number (fst r)) m' /\ dfkA FB m' /\
  presFA AI G (winArmSAU F FB) m m' /\ dinv (snd r) /\ mfSA k d (snd r) /\ handle (fst r) pv (snd r) c'.
Lemma extend_at out k0 k1 k R R1 R' d d1 m m1 r s' ms' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R1 -> presFA AI G (winArmSAU F FB) m m1 ->
  0<=k0 -> 0<=k1 -> k0+k1<=k -> mfSA k0 d d1 -> post_at out k1 R1 d1 m1 r s' R' ms' -> post_at out k R d m r s' R' ms'.
Proof.
  intros fp0 keep0 k0pos k1pos add mf0 (fp1 & pv & c' & m' & fc' & done & f0 & fp & inv & frame & fk & keep1 & di & mf1 & h).
  split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;[exact fp0|exact fp1]|]. exists pv,c',m',fc'.
  repeat first [assumption|split;[assumption|]|split;[eapply ASpPresSAU.presFA_trans;[exact keep0|exact keep1]|]
                |split;[eapply mf_monoA;[eapply mf_transA;[exact mf0|exact mf1|exact k0pos|exact k1pos]|exact add]|]].
Qed.
Definition post := post_at false.
Definition extend := extend_at false.
End Answer.

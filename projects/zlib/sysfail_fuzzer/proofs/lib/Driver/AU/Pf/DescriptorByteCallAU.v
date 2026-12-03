(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Walk Arr RunConst Frame Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
#[local] Abbreviation wz := (Z_to_bv 64).
Local Open Scope Z_scope.
Section Call.
  Context {rc:runConstT} (F:actxA) (R:footprint) (d:dstate AsanCtrl.aptr zt zobj) (c:vmc) (m:mem).
  #[local] Abbreviation v := (V_A F).
  #[local] Abbreviation sp := (ac_s1 F).
  #[local] Abbreviation payload := (to_bytes (d_prog d)).
  Lemma read (Q:machine_state->Prop) (ret x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) fr fc :
    ProgramInputA.facts LibRepA.hpA F R d m c -> ret_pc ret=ret ->
    (forall mx ra b1 b2 b3 b4 b5, VAT psegsAUS mx v (set_pc c (u8_pc c)) -> mem_inv psegsAUS mx ->
      munch [(v+16,v+24);(sp-16,sp)] m mx -> wmono psegsAUS m mx ->
      evtF psegsAUS R Q (MS (mkR ra (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (u8_val c payload)) b1 b2 b3 b4 b5 x16 x17
        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) fr ret fc None mx (seg_rom psegsAUS))) ->
    evtF psegsAUS R Q (MS (mkR ret (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz v) x11 x12 x13 x14 x15 x16 x17
      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) fr (wz AddrAUS.f_dsl_u8) fc None m (seg_rom psegsAUS)).
  Proof.
    intros facts even next. destruct facts as
      (vat & bytes & mi & pre & stk & room & top & apart & prog & len & shb & shv & shp & vr & pr & img & rs & ri & rv & rvs & rp & rps & _).
    eapply evtF_cut.
    - eapply (dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof R sp v c payload (ac_lo F) m);eassumption.
    - intros ms (ra & b1 & b2 & b3 & b4 & b5 & mx & -> & writes & mono & good & vm & _).
      rewrite even. eapply next;eassumption.
  Qed.
End Call.

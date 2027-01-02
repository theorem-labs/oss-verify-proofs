(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import Callee6ia.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

Section Rec.
  Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.

  Record itb_mem (L : ABase.alayout) (RNG : footprint) (st : AsanCtrl.astate) (LB : list ABase.ablock) (CSP : Z)
         (M : word -> option byte) : Prop := ITBM {
    im_heap : AHEAPa L RNG st LB M;

    im_tlb : shz s6a_segs M AddrAS.d_inflate_table__lbase 62;
    im_tle : shz s6a_segs M AddrAS.d_inflate_table__lext 62;
    im_tdb : shz0 s6a_segs M AddrAS.d_inflate_table__dbase 64;
    im_tde : shz0 s6a_segs M AddrAS.d_inflate_table__dext 64;
    im_stw : stk_shw s6a_segs M CSP ITSTK_a }.
End Rec.

Record itb_cst (L : ABase.alayout) (LB : list ABase.ablock) (CSP S : Z) (tp : word) : Prop := ITBC {
  ic_tp : tp = zw RATP_A;
  ic_lo : ATOP + 4096 + ITSTK_a <= CSP;
  ic_hi : CSP <= ABase.al_top L;
  ic_S : S + 7176 <= CSP - ITSTK_a;
  ic_lb : forall b, In b LB -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b);
  ic_fk : ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ);
  ic_Sb : exists b, In b LB /\ ABase.ab_addr b <= S /\ S + 7176 <= ABase.ab_addr b + ABase.ab_size b;
  ic_Sf : S + 7176 <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= S }.

Definition itb_fp (L : ABase.alayout) (RNG : footprint) : Prop := AFake_iface.afake_rng L RNG.
End FXG.

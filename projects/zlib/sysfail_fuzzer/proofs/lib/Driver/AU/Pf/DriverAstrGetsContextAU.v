(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame Walk Cells AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU.
Import ListNotations. Local Open Scope Z_scope.
Definition SA43_RET_GETS : Z := (addr! (AddrAUS.f_dsl_step+0x474)).
Definition SA43_RET_ERR : Z := (addr! (AddrAUS.f_dsl_step+0x494)).
Definition SA43_RET_EOF : Z := (addr! (AddrAUS.f_dsl_step+0x4a8)).
Definition SA43_RET_NOTE : Z := (addr! (AddrAUS.f_dsl_step+0x4c8)).
Definition SA43_RET_SL : Z := (addr! (AddrAUS.f_dsl_step+0x4d8)).
Definition SA43_RET_REP : Z := (addr! (AddrAUS.f_dsl_step+0x29e0)).
Definition SA43_FMT : Z := AddrAUS.d___str__98.
Definition SA43_LINE : Z := AddrAUS.d___str__99.
Local Notation io := AddrAUS.d_sc_io.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU.
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Section Caller.
Context {rc:runConstT}.
Definition ctx resv F FB (sv:list word) :=
  actx_okA F /\ ac_sp F=ac_s1 F+SAU_DS_FRAME /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) /\ length sv=13%nat /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv.
Definition state F FB R d s m c sv :=
  fpA F R /\ MemInvAc lr hp AI (arm_ctxA F FB) R d s m c /\ (exists lo mid,dframeA F FB lo mid sv m) /\ dfkA FB m.
Definition line m (out:option (list Z)) := out=Some [0] /\ rw_cells psegsAUS m io [C1 (Z_to_bv 8 0)].
Definition reported F FB R d0 k m sv ret rcw s6 s7 s8 s9 s10 s11 dx sx Rx ms :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx /\ exists a0 fc mx,
    BufferContractAU.ret37 F FB rcw ret a0 s6 s7 s8 s9 s10 s11 fc mx ms /\ frm0 fc /\
    (exists c,state F FB Rx dx sx mx c sv) /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\
    SA_A43_proof.room43 d0 (k+1) dx.
Definition noted_with (result_line:mem -> option (list Z) -> Prop) F FB R d0 k m sv rcw s6 s7 s8 s9 s10 s11 out dx sx Rx ms :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx /\ exists a0 fc mx,
    BufferContractAU.ret37 F FB rcw SA43_RET_NOTE a0 s6 s7 s8 s9 s10 s11 fc mx ms /\ frm0 fc /\
    (exists c,state F FB Rx dx sx mx c sv) /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\
    SA_A43_proof.room43 d0 (k+1) dx /\ result_line mx out.
Definition noted := noted_with line.
End Caller.

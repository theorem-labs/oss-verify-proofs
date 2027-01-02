(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Cells Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA GzCallInstSAU GzEntryKitAU GzWriteSAU GzRepsCAU LocPin0InstSAU PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA DriverRuntimeKitA GzRhinvCAU SAU_s0kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGetsContextAU GzipGetcCallerAU GzipGetsMemchrWindowAU GzipRuntimePinAU GzipLocaleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation ret := (wz DriverAstrGetsContextAU.SA43_RET_GETS).
Module C := GzCallInstSAU.

Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation thread := (wz RATP_A).
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).

Theorem ready {rc:runConstT} resv D F FB R d0 d s m c sv la lib er p g fc mx :
  let top:=ac_s1 F in let lo:=ac_lo F in
  4528<=D<=ARM_STACK_A-SAU_DS_FRAME -> DriverAstrGetsContextAU.ctx resv F FB sv -> fpA F R -> SA_A43_proof.room43 d0 0 d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib er -> handle m d lib p g -> frm0 fc ->
  (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m) ->
  munch [(top-144,top)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
  GzipGetcCallerAU.pre resv D 0 (ac_L F) R mx s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
    ret (wz top) thread fc lo (ac_ab F) /\ GzipRuntimePinAU.pin psegsAUS loc mx thread /\ handle mx d lib p g /\
  exists old,rw_cells psegsAUS m AddrAUS.d_sc_io [CB 32769 old] /\ rw_cells psegsAUS mx AddrAUS.d_sc_io [CB 32769 old].
Proof.
  intros top lo depth (ok & upper & fb & slen & reserved) fp ((arm & _) & _ & effect & inv) opened hand form runtime
    writes wm valid.
  assert (err:er=wz (DslZlibS.zt_errno (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;tauto). subst er.
  destruct arm as (_ & budget & _). pose proof (ArmKitPA.mf_alloc_nA _ _ _ effect) as used.
  destruct (GzipGetcCallerAU.ready resv F FB R d s m c la lib ret fc D 0 ok upper fp opened inv
    ltac:(lia) ltac:(unfold ARM_TICKS_MAX in budget;lia) form eq_refl reserved runtime) as (orig & _).
  pose proof ok as (_ & floor & room & ab & high & _). fold top in upper;fold lo in floor,room.
  unfold ARM_STACK_A,SAU_DS_FRAME in room,upper,depth. pose proof (@ATOP_lo rc).
  assert (topw:bv_unsigned (wz top)=top) by (apply unsigned_lit;lia).
  pose proof (GzEntryKitAU.gz_chg_of_munchA m mx lo top 144 ltac:(lia) ltac:(lia) writes wm) as edits.
  split.
  - eapply (C.gzc_pre_frameA AI atraces_okA (fun l=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok l resv) D 0
      (ac_L F) R m mx s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) ret (wz top) thread fc lo (ac_ab F));
      [exact orig|rewrite topw;lia|exact valid|rewrite topw;exact edits].
  - destruct runtime as (m0 & kit & kept).
    assert (env:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA R m) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;tauto).
    assert (pin:GzipRuntimePinAU.pin psegsAUS loc m thread).
    { apply GzipRuntimePinAU.make_pin.
      - exact (GzipLocaleAU.pin0_after (arm_ctxA F FB) (winArmSAU F FB) m0 m kept (proj1 kit)).
      - exact (proj1 (SAU_s0kit.pfx_of_penv R m (proj1 env) (proj2 env))).
      - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.arm_keep _ _ _ _ kept (proj2 kit)). }
    split.
    + eapply (GzipRuntimePinAU.across_stack C.gzc_RATPA loc
        ltac:(apply LocPin0InstSAU.gzc_locpin0_frameA;split;apply Z.leb_le;reflexivity) m mx lo top pin);[lia|exact edits].
    + split.
      * exact (proj2 (GzipGetsMemchrWindowAU.stack_preserves _ _ _ _ _ _ m mx d p g (top-144) top
          (GzipGetsMemchrWindowAU.opened_heap _ _ _ _ _ _ _ _ _ _ opened) hand ltac:(lia) ltac:(lia) writes wm)).
      * assert (buffers:sbufs_cellsA m) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;tauto).
        destruct buffers as ((old & before) & _). exists old. split;[exact before|].
        eapply rw_cells_transport;[exact before|exact writes|exact wm|].
        assert (AddrAUS.d_sc_io+32769<=ATOP_MIN) by (apply Z.leb_le;reflexivity).
        change (disjoint_from [(top-144,top)] AddrAUS.d_sc_io 32769). cbn [disjoint_from];intuition lia.
Qed.

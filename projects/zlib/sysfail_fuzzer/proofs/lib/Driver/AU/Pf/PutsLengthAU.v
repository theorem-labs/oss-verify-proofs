(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac MState Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_strlenA A_minvA ArmIcptKitSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU DriverAstrCallsAU DriverAstrRepAU GzErrorStrlenKitSAU
  DriverAstrPutsReportAU PutsDriverAU PutsDriverWalkAU.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation rep := (MemInvAc DriverAstrRepAU.rep hp AInstanceFSAU.AI_SA).

Section Caller.
Context {rc:runConstT}.
Local Lemma call F FB R d s m c lo mid sv a str slack
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) (Q:machine_state->Prop) :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  rep (arm_ctxA F FB) R d s m c -> length sv=13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_strlenA.strlen_okA R m (ac_s1 F) a str slack ->
  (forall i0 i1 i2 b1 b2 b3 b4 b5 b6 b7 i3 i4 i5 i6 mx,
    rep (arm_ctxA F FB) R d s mx c -> dframeA F FB lo mid sv mx -> dfkA FB mx ->
    presFA AInstanceFSAU.AI_SA (arm_ctxA F FB) (winArmSAU F FB) m mx ->
    evtF psegsAUS R Q (MS (mkR ra (wz (ac_s1 F)) gp tp i0 i1 i2 s0 s1 (wz (Z.of_nat (length str)))
        b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr (ret_pc ra) fc None mx (seg_rom psegsAUS))) ->
  evtF psegsAUS R Q (MS (mkR ra (wz (ac_s1 F)) gp tp t0 t1 t2 s0 s1 (wz a) a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f___interceptor_trampoline_strlen) fc None m (seg_rom psegsAUS)).
Proof.
  intros ok stack block mem count frame fake ready finish.
  assert (top:bv_unsigned (wz (ac_s1 F))=ac_s1 F).
  { apply unsigned_lit. destruct ok as (_ & low & deep & hi & bound & _). pose proof (@ATOP_lo rc).
    unfold ARM_STACK_A,SAU_DS_FRAME,ATOP_MIN in *;lia. }
  destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff DriverAstrRepAU.rep hp AInstanceFSAU.AI_SA _ _ _ _ _ _) mem)
    as (arena & library & er & opened).
  eapply GzErrorStrlenKitSAU.gea_strlen_callA with (s:=a) (str:=str) (slack:=slack);[rewrite top;exact ready|reflexivity|].
  intros i0 i1 i2 b1 b2 b3 b4 b5 b6 b7 i3 i4 i5 i6 mx kept. rewrite top in kept.
  destruct (ArmIcptKitSA.arm_close_icptSA DriverAstrRepAU.rep hp AInstanceFSAU.AI_SA
    ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame)
    ltac:(CoreCallsAU.operation_cell) ltac:(CoreCallsAU.operation_cell)
    F FB R d s m mx c arena library er lo mid sv ok stack block opened count frame fake kept)
    as (memory & frame' & fake' & preserved).
  exact (finish _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ memory frame' fake' preserved).
Qed.
Theorem length_call resv kC kP : PutsDriverAU.STRLEN47_stmt resv AInstanceFSAU.AI_SA DriverAstrPutsReportAU.filed kC kP.
Proof.
  intros Q F FB R d0 d s m sv i hn g p a cs r t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9 s10 t3 t4 t5 t6 fr fc
    (ok & top & block & align & nsv & reserved) (width & slack & ready)
    (valid & inside & ptr & selected & c & fp & mem & (lo & mid & frame) & fake & word_at) room form finish.
  unfold arm_regsSAU. eapply (call F FB R _ s m c lo mid sv a _ slack);try eassumption.
  intros i0 i1 i2 b1 b2 b3 b4 b5 b6 b7 i3 i4 i5 i6 mx mem' frame' fake' keep.
  apply finish;exists fc,mx. split.
  { exists (wz PutsDriverWalkAU.SA47_RET_STRLEN),i0,i1,i2,b1,b2,b3,b4,b5,b6,b7,i3,i4,i5,i6,fr.
    rewrite length_map. now replace (ret_pc (wz PutsDriverWalkAU.SA47_RET_STRLEN)) with (wz PutsDriverWalkAU.SA47_RET_STRLEN)
      by (apply bv_eq;vm_compute;reflexivity). }
  split;[exact form|]. split;[exact width|]. split;[exact keep|].
  split;[exact valid|]. split;[exact inside|]. split;[exact ptr|]. split;[exact selected|].
  exists c;split;[exact fp|]. split;[exact mem'|]. split;[now exists lo,mid|exact (conj fake' word_at)].
Qed.
End Caller.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Walk ZBridge Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipGetsRejected GzReadM DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsGuardAU GzipGetsOneWalkAU GzipGetsOneInputsAU
  GzipGetsOneFrameAU GzipReadFieldsAU GzRdOpsNrLeafPfAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation io := AddrAUS.d_sc_io.
Local Notation depth := 144 (only parsing).

Theorem run_at_for {rc:runConstT} (result:mem -> Prop) F FB R d s m c sv idx e g p len ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  let top:=ac_s1 F in let sp:=wz top in
  actx_okA F -> ac_sp F=top+SAU_DS_FRAME -> GzipGetsOneInputsAU.B.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m ->
  dinv d -> SA_A43_proof.hslot43 d c idx e p -> h_p e=Some (DslZlibS.ZO_gz g) ->
  0<=len<=32768 -> GzipGetsRejected.early len g ->
  (forall mx, MemInvAc lr hp AI (arm_ctxA F FB) R d s mx c -> munch [(top-depth,top)] m mx -> wmono psegsAUS m mx -> result mx) ->
  evtF psegsAUS R (fun ms=>exists b1 b2 b3 b4 mx,
    ms=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) b1 b2 b3 b4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (ret_pc ra) fc None mx (seg_rom psegsAUS) /\ result mx /\
    (exists lo mid,dframeA F FB lo mid sv mx) /\ dfkA FB mx /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\
    (gz_mode g=GZ_READ \/ gz_mode g=GZ_WRITE))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) (wz io) (wz len) a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_gzgets) fc None m (seg_rom psegsAUS)).
Proof.
  intros top sp ok upper block length fp mc frame fake inv slot payload width rejected restore.
  destruct (GzipGetsOneInputsAU.geometry F FB R d s m c sv idx e g p depth ltac:(unfold ARM_STACK_A,SAU_DS_FRAME;lia)
    ok upper block length fp mc frame fake inv slot payload) as
    (la & lib & er & opened & hand & ptr & above & handle & hfp & base & geo & footprint & apart & valid & stack & sp_eq).
  pose proof (proj1 (proj1 hand)) as rep.
  destruct (GzipReadFieldsAU.status_fields _ _ _ _ rep) as (ranges & _ & mode & errors & retry & have).
  pose proof (proj1 (proj2 (GzRdOpsNrLeafPfAU.gzrepA_mode_cellA _ _ _ _ _ _ rep))) as modes.
  assert (ul:bv_unsigned (wz len)=len) by (apply wa_unsigned;lia).
  assert (signed:bv_signed (wz len)=len).
  { rewrite zb_signed,ul. destruct (Z.ltb_spec len (2^63));lia. }
  pose proof (proj1 slot) as nonzero.
  set (raw:=fun ms=>exists b1 b2 b3 b4 mx,
    ms=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) b1 b2 b3 b4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (ret_pc ra) fc None mx (seg_rom psegsAUS) /\ munch [(bv_unsigned sp-depth,bv_unsigned sp)] m mx /\
    mem_inv psegsAUS mx /\ stk psegsAUS mx (ac_lo F) (bv_unsigned sp) /\ wmono psegsAUS m mx).
  assert (wrap:forall ms, GzipGetsGuardAU.returned ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    fr fc (wz len) a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 m (ac_lo F) ms -> raw ms).
  { intros ms (b1 & b3 & mx & regs & held & state & full & mono).
    exists b1,(wz len),b3,a4,mx;split;[exact regs|]. split;[|exact (conj state (conj full mono))].
    intros address away;apply held;cbn [outside] in away;intuition lia. }
  eapply evtF_mono with (P:=raw).
  - destruct (Z.eq_dec len 0) as [zero|positive].
    { eapply evtF_mono;[|exact wrap]. eapply GzipGetsGuardAU.invalid_args;first [eassumption|right;right;lia]. }
    destruct (Z.eq_dec (gz_mode g) GZ_READ) as [read|wrong].
    2:{ assert (dest:bv_unsigned (wz io)<>0) by (vm_compute;discriminate).
        eapply evtF_mono;[|exact wrap]. eapply GzipGetsGuardAU.wrong_mode with (g:=g)(p:=p);
          first [exact rep|eassumption|left;exact apart|lia]. }
    destruct rejected as [zero|[impossible|(bad & empty & stopped)]];try contradiction.
    unfold GzReadM.gz_serious in bad;apply Bool.negb_true_iff,Bool.orb_false_iff in bad as [error buffer].
    apply Z.eqb_neq in error,buffer. rewrite read in mode;rewrite empty in have;rewrite stopped in retry.
    pose proof ranges as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & err32 & _).
    apply GzipGetsOneWalkAU.serious with (p:=p)(lo:=ac_lo F)(err:=gz_err g);first [eassumption|lia].
  - intros ms (b1 & b2 & b3 & b4 & mx & regs & writes & state & full & mono).
    destruct frame as (lo & mid & saved). fold sp top in sp_eq;rewrite sp_eq in writes,full.
    assert (room:ac_lo F+4096<=top-depth) by
      (pose proof ok as (_ & _ & room & _);unfold ARM_STACK_A,SAU_DS_FRAME in room,upper;lia).
    destruct (GzipGetsOneFrameAU.stack_return F FB R d s m mx c lo mid sv depth ok upper block length fp mc saved fake
      ltac:(lia) room writes mono state full) as (after & saved' & fake' & keep).
    exists b1,b2,b3,b4,mx. exact (conj regs (conj (restore mx after writes mono) (conj (ex_intro _ lo (ex_intro _ mid saved')) (conj fake' (conj keep modes))))).
Qed.

Theorem run_at {rc:runConstT} F FB R d s m c sv idx e g p len ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  let top:=ac_s1 F in let sp:=wz top in
  actx_okA F -> ac_sp F=top+SAU_DS_FRAME -> GzipGetsOneInputsAU.B.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m ->
  dinv d -> SA_A43_proof.hslot43 d c idx e p -> h_p e=Some (DslZlibS.ZO_gz g) ->
  0<=len<=32768 -> GzipGetsRejected.early len g ->
  evtF psegsAUS R (fun ms=>exists b1 b2 b3 b4 mx,
    ms=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) b1 b2 b3 b4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (ret_pc ra) fc None mx (seg_rom psegsAUS) /\ MemInvAc lr hp AI (arm_ctxA F FB) R d s mx c /\
    (exists lo mid,dframeA F FB lo mid sv mx) /\ dfkA FB mx /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\
    (gz_mode g=GZ_READ \/ gz_mode g=GZ_WRITE))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) (wz io) (wz len) a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_gzgets) fc None m (seg_rom psegsAUS)).
Proof.
  intros top sp ok upper block saved fp mc real fake inv slot payload width guard.
  eapply run_at_for with (d:=d)(s:=s)(c:=c)(idx:=idx)(e:=e)(g:=g)(sv:=sv);try eassumption.
  intros mx after _ _;exact after.
Qed.

Theorem run {rc:runConstT} F FB R d s m c sv idx e g p len ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  let top:=ac_s1 F in let sp:=wz top in
  actx_okA F -> ac_sp F=top+SAU_DS_FRAME -> GzipGetsOneInputsAU.B.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m ->
  dinv d -> SA_A43_proof.hslot43 d c idx e p -> h_p e=Some (DslZlibS.ZO_gz g) ->
  0<=len<=32768 -> GzipGetsRejected.rejected g ->
  evtF psegsAUS R (fun ms=>exists b1 b2 b3 b4 mx,
    ms=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) b1 b2 b3 b4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (ret_pc ra) fc None mx (seg_rom psegsAUS) /\ MemInvAc lr hp AI (arm_ctxA F FB) R d s mx c /\
    (exists lo mid,dframeA F FB lo mid sv mx) /\ dfkA FB mx /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\
    (gz_mode g=GZ_READ \/ gz_mode g=GZ_WRITE))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) (wz io) (wz len) a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_gzgets) fc None m (seg_rom psegsAUS)).
Proof.
  intros top sp ok upper block length fp mc frame fake inv slot payload width bad.
  eapply run_at with (d:=d)(s:=s)(g:=g)(c:=c)(idx:=idx)(e:=e)(sv:=sv);first [eassumption|now right].
Qed.

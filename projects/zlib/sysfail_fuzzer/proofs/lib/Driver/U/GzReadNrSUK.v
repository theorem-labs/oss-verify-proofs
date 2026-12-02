(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP GzReadP GzReadPW2 GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS DUSImg GzHandleSU GzReadNrSU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsUS := DUSImg.psegsUS.

Section GzReadNrSUK.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable GZREADX_DEPTH_SU : Z.

  Local Notation rdoBKU := (@GzReadPW2.rdo_contractBK rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                              sched_fp rauxv_okS RATPS prelro0S rclientS bmapS gz_defrep gz_infrep _).
  Local Notation nrpostU := (@GzRdOpsP.rdo_nrpost psegsUS gz_defrep gz_infrep _).
  Local Notation strerr := StrError.strerror_m.
  Local Notation gzerr := (@GzErrorS.gz_error_h).

   
  Definition gzread_nr_stmtSUK : Prop :=
    forall p g b len,
      rdoBKU GZREADX_DEPTH_SU 0 AddrUS.f_gzread
        (fun hk => GzReadM.gzread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr 0) hk 0 0 0 len g)
        (fun r => fst (fst r)) p g
        (fun a0 a1 a2 _ => bv_unsigned a0 = p /\ bv_unsigned a1 = b /\ bv_unsigned a2 mod 4294967296 = len)
        (fun g => GzHandleSU.gz_ptrU p /\ gz_mode g <> GZ_READ) (fun _ _ _ => True) GzReadP.no_buf
        (nrpostU (-1, [], g) snd p g).

   
  Lemma gzread_nr_stmtSU_of_K : gzread_nr_stmtSUK ->
    @GzReadNrSU.gzread_nr_stmtSU rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS gz_defrep
      gz_infrep GZREADX_DEPTH_SU.
  Proof using Type.
    intros HK p g b len. unfold GzReadP.rdo_contract.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc lo B HA HP HR HH Hh Hx _.
    eapply implM_mono;
      [ exact (HK p g b len d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 F fc lo B HA HP HR HH Hh Hx (fun a W => False_ind _ W) (fun a W => False_ind _ W)) |].
    intros [res d'] st' ms'
      (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' & LBL' & E & P & _ & Q).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc', m', LBL'.
    exact (conj E (conj P Q)).
  Qed.
End GzReadNrSUK.

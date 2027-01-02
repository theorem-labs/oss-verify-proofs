(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes Frame FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ArmLocalKitSA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU GzipFinishAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Definition index (fd:bool) : Z := if fd then 100 else 96.
Definition site (fd:bool) := AddrAUS.f_dsl_step+(if fd then 0x3a3c else 0x3208).
Definition pair (z:Z) := [Z_to_bv 8 z; Z_to_bv 8 z].
Section Release.
Context {rc:runConstT}.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Context (fd:bool) (F:actxA) (fb:Z) (R:footprint).
#[local] Abbreviation j := (index fd).
#[local] Abbreviation sh := (shadow_of fb).
Lemma walk Q m regs0 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  0<=sh -> sh+j+2<2^47 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (sh+j) (map C1 (pair 0)) ->
  rng R (sh+j) 2 -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  (forall mx, rw_cells psegsAUS mx (sh+j) (map C1 (pair (-8))) -> munch [(sh+j,sh+j+2)] m mx ->
    wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
    evtF psegsAUS R Q (MS (arm_regsSAU F fb regs0 ra gp tp t0 t1 t2 (wz (-8)) a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz SAU_DEPI) fc None mx (seg_rom psegsAUS))) ->
  evtF psegsAUS R Q (MS (arm_regsSAU F fb regs0 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    fr (wz (site fd)) fc None m (seg_rom psegsAUS)).
Proof.
  intros low high inv old range image next.
  pose proof (munch_refl [(sh+j,sh+j+2)] m) as changes. pose proof (wmono_refl psegsAUS m) as mono.
  destruct fd;unfold index,site,arm_regsSAU,SAU_DEPI,pair in *;cbn [map] in *;zstep.
  all: let poison base offset := zstep;
      lazymatch goal with
      | |- evtF ?segs _ _ (MS _ _ _ _ _ (write_to_mem ?mm ?addr ?bs) _) =>
        let new := fresh "new" in let good := fresh "good" in
        pose proof (rw_cells_write segs mm base _ offset _ (C1 (Z_to_bv 8 (bv_unsigned (wz (-8))))) old eq_refl eq_refl I) as new;
        pose proof (rw_cells_store_ok segs mm base _ offset _ 1%nat old eq_refl eq_refl) as good;
        change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (wz (-8)))))) with bs in new;
        clear old;store_done;try clear good;cbn [cell_upd csize Nat.eqb Nat.sub] in new;
        replace (Z_to_bv 8 (bv_unsigned (wz (-8)))) with (Z_to_bv 8 (-8)) in new by (apply bv_eq;reflexivity);rename new into old
      | _ => idtac end in
    lazymatch type of old with rw_cells _ _ ?base _ => poison base 0%nat;poison base 1%nat end.
  all: zstep;eapply next;eassumption.
Qed.
Lemma exit_with_writes R0 d0 m0 d s m c sv cl ticks code ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
  s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> B.ablk fb (fb+1024) -> fb mod 64=0 -> length sv=13%nat ->
  cells_size cl=16%nat -> LK.arm_slotA LR HP AI F fb R d s m c sv (8*j) j cl (pair 0) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
  presFA AI (arm_ctxA F fb) (winArmSAU F fb) m0 m -> ArmKitPA.mfSA ticks d0 d -> 0<=ticks<=64 -> 0<=code<=2 -> frm0 fc ->
  evtF psegsAUS R (fun ms=>(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R /\ arm_postSAU LR HP AI F fb
    (if fd then 36%N else 35%N) d0 m0 sv gp tp (code,d) s R ms) /\
    munch [(sh+j,sh+j+2)] m (ms_mem ms) /\ wmono psegsAUS m (ms_mem ms))
    (MS (arm_regsSAU F fb (wz code) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz (site fd)) fc None m (seg_rom psegsAUS)).
Proof.
  intros ok stack fake align saves size slot grow before model budget status frm.
  destruct (LK.arm_slot_cellsA LR HP AI F fb R d s m c sv (8*j) j cl (pair 0) slot) as (fp & inv & mi & _ & _ & bytes).
  assert (span:LK.slot_okA (8*j) (Z.of_nat (cells_size cl)) j 2) by (rewrite size;destruct fd;vm_compute;intuition congruence).
  destruct (LK.arm_slot_rngA LR HP AI F fb R d s m c (8*j) _ j 2 span fp inv) as [_ range].
  pose proof (LK.arm_slot_numA fb fake) as (base & top & lower & upper).
  assert (shadow:0<=sh /\ sh+j+2<2^47).
  { pose proof (B.ablk_lin _ _ fake) as (_ & positive & _). destruct fd;unfold index,shadow_of,SHB;
    rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia. }
  eapply walk;[exact (proj1 shadow)|exact (proj2 shadow)|exact mi|exact bytes|exact range|exact (proj1 (proj2 (proj2 fp)))|].
  intros mx red changes mono mi'. apply evtF_done. split;[|exact (conj changes mono)].
  destruct (LK.arm_slot_shA LR HP AI ltac:(CoreCallsAU.operation_frame) ltac:(CoreCallsAU.operation_frame) ltac:(CoreCallsAU.operation_frame)
    ltac:(first [CoreCallsAU.operation_frame|CoreCallsAU.operation_cell]) ltac:(first [CoreCallsAU.operation_frame|CoreCallsAU.operation_cell])
    F fb R d s m mx c sv (8*j) j cl (pair 0) (pair (-8)) ok stack fake align saves span slot changes mono mi' red eq_refl) as (closed & pres).
  assert (pattern:pair (-8)=map (Z_to_bv 8) (firstn 2 (skipn (Z.to_nat j) SAU_DS_SHPAT))) by (destruct fd;vm_compute;reflexivity).
  rewrite pattern in closed. destruct (LK.arm_slot_closeA LR HP AI F fb R d s mx c sv (8*j) j cl 2 span closed)
    as (_ & inv' & frame & fake').
  eapply (GzipFinishAU.post _ _ _ _ _ _ _ _ _ _ _ ticks);first [eassumption|idtac].
  - exists c;exact inv'.
  - eapply ASpPresSAU.presFA_trans;[exact before|exact pres].
Qed.
Lemma exit_arm R0 d0 m0 d s m c sv cl ticks code ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
  s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> B.ablk fb (fb+1024) -> fb mod 64=0 -> length sv=13%nat ->
  cells_size cl=16%nat -> LK.arm_slotA LR HP AI F fb R d s m c sv (8*j) j cl (pair 0) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
  presFA AI (arm_ctxA F fb) (winArmSAU F fb) m0 m -> ArmKitPA.mfSA ticks d0 d -> 0<=ticks<=64 -> 0<=code<=2 -> frm0 fc ->
  evtF psegsAUS R (fun ms=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R /\ arm_postSAU LR HP AI F fb
    (if fd then 36%N else 35%N) d0 m0 sv gp tp (code,d) s R ms)
    (MS (arm_regsSAU F fb (wz code) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz (site fd)) fc None m (seg_rom psegsAUS)).
Proof.
  intros. eapply evtF_mono.
  - eapply exit_with_writes; eassumption.
  - intros ms [returned _];exact returned.
Qed.
End Release.

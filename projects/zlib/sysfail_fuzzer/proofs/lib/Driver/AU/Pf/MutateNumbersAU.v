(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MutateSourceAU MutateReadAU MutateSpillsAU InflateCopyBodyA
 RealOutFrameAU MutateInputWalkAU MutateInputWalkAU DeflateNewSpillAU FileHeapAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverSlotsA DriverCallerFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require MutateModel MutateOperands.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOperationsAU DriverAstrRepAU GzipPrintfPreservationAU.
Import ListNotations. Local Open Scope Z_scope.
Module Source := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.MutateSourceAU.
Module Read := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.MutateReadAU.
Module Spills := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.MutateSpillsAU.
Module Frame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.RealOutFrameAU.
Module Model := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.
Section Numbers.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation mutate := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_mutate (amallocD resv) afreeD psa_so set_so_psa).
Local Notation kept F FB := (presFA AI (arm_ctxA F FB) (winArmSAU F FB)).
Definition length_return : Z := addr! (AddrAUS.f_dsl_step+0x888).
Definition saved F (mx:mem) bit mode pv (off:Z) := Source.saved F mx bit mode pv /\ True.
Definition remaining := forall F FB sv R d0 dx d1 d2 s m mx cx bit mode (raw:Z) i e pv bs off len
    ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc,
  InflateCopyBodyA.ctx23 resv F FB sv -> fpA F R -> arm_roomA d0 -> gz_roomSAU d0 -> dinv d0 ->
  DriverRuntimeKitA.kit m -> DriverSlotsA.slot F -> DriverCallerFrameA.at_arm F sv m -> SysAbsentOk.sys_absent_ok (zt_sys (d_t d0)) ->
  MutateModel.source d0=(bit,mode,Some (i,e),dx) -> Model.u16DA dx=(off,d1) -> Model.u16DA d1=(len,d2) ->
  dinv d2 -> 0<=raw<256 -> mode=(Z.to_N raw mod 3)%N -> 0<=off<65536 -> 0<=len<65536 ->
  (i<16)%N -> e=nthN i (d_h d2) h_empty -> h_kind e=MutateModel.kind bit -> HP (h_p e) pv ->
  pv=nthN i (pws cx) 0 -> 0<pv<2^64 -> 0<h_n e<2^64 -> Source.payload R mx pv e bs ->
  MemInvAc LR HP AI (arm_ctxA F FB) R d2 s mx cx -> Frame.frame F FB sv mx (wz (h_n e)) -> dfkA FB mx ->
  kept F FB m mx -> saved F mx bit mode pv off -> frm0 fc ->
  implMDA R (mutate d0) s (fun r s' R' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R'
    /\ arm_postSAU LR HP AI F FB 27 d0 m sv (wz (ac_gp F)) (wz RATP_A) r s' R' ms')
    (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz len)
      a1 a2 a3 a4 a5 a6 a7 (wz off) (wz (h_n e)) (wz raw) (wz pv) (wz SHB) (wz (V_A F)) t3 t4 t5 t6) fr (wz length_return) fc None mx (seg_rom psegsAUS)).
Theorem through : remaining -> Source.remaining resv.
Proof.
  intros next F FB sv R d0 dx s m mx cx bit mode raw i e pv bs t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    ctx fp room gz valid kit slot caller extra selected valid0 raw_bound chosen small index tag hp addr positive size body
    current frame fake preserved spills round.
  pose proof ctx as (ok & top & block & len_sv & _).
  pose proof (MutateModel.source_frame d0 bit mode _ dx (proj1 (proj2 (vw_cur _ (di_wf _ valid)))) selected) as progress.
  assert (program:0<zlength (d_prog dx)) by (rewrite (ArmKitPA.mf_progA _ _ _ progress);exact (proj2 room)).
  apply InflateCopyBodyA.implMDA_prefix23.
  eapply (Read.short resv F FB sv R dx s mx cx) with (size:=wz (h_n e));[exact ctx|exact fp|exact current|exact frame|exact fake|exact valid0|exact program|].
  intros ra y1 y2 y3 y4 y5 y6 y7 m1 off pc1 operand1 range1 bounds1 valid1 current1 frame1 fake1 kept1 above1.
  replace (ret_pc (wz Source.offset_return)) with (wz Source.offset_return) by (apply bv_eq;vm_compute;reflexivity).
  pose proof (InflateCopyBodyA.minvc_meminv23 LR HP AI _ _ _ _ _ _ current1) as mi1.
  assert (saved1:Source.saved F m1 bit mode pv).
  { unfold Source.saved in *. apply above1;[lia|exact spills]. }
  pose proof ok as (_ & low & depth & _ & _ & _ & _ & ceiling & _).
  pose proof (@ATOP_lo rc) as atop. pose proof (InflateCopyBodyA.hn_num23 resv F FB sv ctx) as (_ & upper & _).
  assert (high:HIGHMEM_LO<=ac_s1 F) by (unfold HIGHMEM_LO,ATOP_MIN,ARM_STACK_A,SAU_DS_FRAME in *;lia).
  unfold arm_regsSAU.
  pose proof frame1 as (p & q & _ & size1 & _).
  pose proof (InflateCopyBodyA.rng_hn23 resv F FB sv R ctx fp) as rng_out.
  eapply MutateInputWalkAU.length_operand with (n:=h_n e);first [eassumption|lia|idtac].
  pose (m2:=m1). pose proof current1 as current2. pose proof frame1 as frame2.
  pose proof fake1 as fake2. pose proof kept1 as kept12.
  eapply (Read.short resv F FB sv R (sd_pc dx pc1) s m2 (set_pc cx pc1)) with (size:=wz (h_n e));
    [exact ctx|exact fp|exact current2|exact frame2|exact fake2|exact valid1|exact program|].
  intros rb z1 z2 z3 z4 z5 z6 z7 m3 len pc2 operand2 range2 bounds2 valid2 current3 frame3 fake3 kept3 above3.
  replace (ret_pc (wz length_return)) with (wz length_return) by (apply bv_eq;vm_compute;reflexivity).
  assert (saved3:saved F m3 bit mode pv off).
  { unfold saved,Source.saved in *. split;[apply above3;[lia|exact saved1]|exact I]. }
  set (d2:=sd_pc (sd_pc dx pc1) pc2) in *. set (c2:=set_pc (set_pc cx pc1) pc2) in *.
  destruct (FileHeapAU.bytes_in_handle F FB R d2 s m3 c2 pv i e ok top (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) current3)) valid2 small index
     ltac:(rewrite tag;destruct bit;[right|left];reflexivity) addr) as (o & bs' & obj & shape & count & bytes & limit & contents).
  destruct (contents m3 (munch_refl _ _) (wmono_refl _ _)) as (data & asan & _).
  assert (body3:Source.payload R m3 pv e bs').
  { split;[exists o;split;[exact obj|destruct shape as [->| ->];reflexivity]|].
    exact (conj count (conj bytes (conj limit (conj data asan)))). }
  apply ExecF.evtF_done.
  eapply (next F FB sv R d0 dx (sd_pc dx pc1) d2 s m m3 c2 bit mode raw i e pv bs' off len);
    first [eassumption|exact index|exact addr|eapply InflateCopyBodyA.presFA_trans23;[exact preserved|
      eapply InflateCopyBodyA.presFA_trans23;[exact kept12|exact kept3]]].
Qed.
End Numbers.

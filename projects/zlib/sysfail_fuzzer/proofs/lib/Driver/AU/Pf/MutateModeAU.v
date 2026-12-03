(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MutateEntryAU MutateLookupAU InflateCopyBodyA RealOutFrameAU MutateInputWalkAU ArmInputAU DriverAstrInflateCopyAcquireAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA DriverRuntimeKitA DriverSlotsA DriverCallerFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel MutateModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteSA A_hsiteS A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOperationsAU DriverAstrRepAU GzipPrintfPreservationAU.
Import ListNotations.
Open Scope Z_scope.
Module Entry := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.MutateEntryAU.
Module Lookup := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.MutateLookupAU.
Module Cell := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.RealOutFrameAU.
Module Read := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.
Section Mode.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition remaining := forall F FB sv R d0 d s m c bit mode (raw:Z) (s9:word),
   InflateCopyBodyA.ctx23 resv F FB sv -> fpA F R -> arm_roomA d0 -> gz_roomSAU d0 -> dinv d0 ->
   DriverRuntimeKitA.kit m -> DriverSlotsA.slot F -> DriverCallerFrameA.at_arm F sv m -> SysAbsentOk.sys_absent_ok (zt_sys (d_t d0)) ->
   0<=raw<256 -> mode=(Z.to_N raw mod 3)%N ->
   Lookup.live resv F FB sv R d0 d s m c bit mode (wz (MutateModel.kind bit)) (wz (Z.b2z bit)) (wz raw) s9 (wz SHB) (wz (V_A F)).
Local Lemma at_run (x y:Monad.M PStateA (Z*DS)) s R Q ms :
  x s=y s -> implMDA R y s Q ms -> implMDA R x s Q ms.
Proof. intros same run. unfold implMDA in *. rewrite same. exact run. Qed.
Theorem through : remaining -> Entry.remaining resv.
Proof.
  intros later F FB R d0 s m mx c0 lo mid sv ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9
    t3 t4 t5 t6 fr fc ok top block fp len room gz valid bits reserve kit slot caller extra current frame fake kept _ _ round.
  set (bit:=fst (FlagModel.flagD d0)) in *. set (d:=snd (FlagModel.flagD d0)) in *.
  assert (draw:FlagModel.flagD d0=(bit,d)) by (unfold bit,d;destruct (FlagModel.flagD d0);reflexivity).
  set (c:=dsl_flag_spec_r2.flag_vmc c0 (to_bytes (d_prog d0))) in *.
  pose proof (vw_cur _ (di_wf _ valid)) as (_ & bound & _).
  pose proof (FlagModel.flagD_mf d0 bound) as progress. fold d in progress.
  assert (program:0<zlength (d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ progress);exact (proj2 room)).
  pose proof (FlagModel.flagD_dinv d0 valid) as valid1. fold d in valid1.
  pose proof (Read.available LR HP AI F FB R d s mx c ok top block fp current program) as facts.
  destruct facts as (vat & bytes & mi & pre & stack & room_sp & floor & sep & below_prog & plen & sh & shv & shp &
     vr & pr & img & rngs & rngi & rngv & rngvs & rngp & rngps & rel & wf).
  pose proof (SA_A05_proof_2.cursor8_model05 HP _ _ d c rel wf) as [value range].
  set (raw:=U_u8.u8_val c (to_bytes (d_prog d))) in *. set (pc:=U_u8.u8_pc c) in *.
  change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA d=(raw,sd_pc d pc)) in value.
  set (mode:=(Z.to_N raw mod 3)%N).
  assert (chosen:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA 3 d=(mode,sd_pc d pc)) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA;rewrite value;reflexivity).
  pose proof (U_u8.u8_val_range c (to_bytes (d_prog d))) as raw_bound. fold raw in raw_bound.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hinsPfA.dinv_u8DA d valid1) as valid2. rewrite value in valid2. cbn [snd] in valid2.
  assert (ctx:InflateCopyBodyA.ctx23 resv F FB sv) by exact (conj ok (conj top (conj block (conj len reserve)))).
  pose proof (InflateCopyBodyA.rng_hn23 resv F FB sv R ctx fp) as rng_out.
  pose proof (InflateCopyBodyA.hn_num23 resv F FB sv ctx) as (low & high & align).
  lazymatch goal with |- _ _ _ _ ?Q ?ms =>
    apply (at_run _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_mutate (amallocD resv) afreeD psa_so set_so_psa d0) s R Q ms);
    [symmetry;apply MutateModel.flag|] end.
  apply InflateCopyBodyA.implMDA_prefix23. unfold arm_regsSAU,Entry.flag_return.
  assert (kind:MutateModel.kind bit=Z.b2z bit+1) by (destruct bit;reflexivity).
  eapply MutateInputWalkAU.mode with (mark:=bit).
  eapply ExecF.evtF_cut.
  { eapply (ArmInputAU.read_frame_writes false F FB R d s mx c sv lo mid);
    first [eassumption|exact (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) current))]. }
  intros ms (ret & y1 & y2 & y3 & y4 & y5 & y6 & y7 & m1 & -> & _ & _ & plain & df1 & fk1 & writes1 & mono1 & kept1).
  assert (current1:MemInvAc LR HP AI (arm_ctxA F FB) R (sd_pc d pc) s m1 (set_pc c pc)).
  { apply DriverAstrRepAU.cells;split;[exact plain|].
    eapply GzipPrintfPreservationAU.outside_writes;[exact writes1|exact mono1| |exact (proj2 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) current))].
    assert (vm:AddrAUS.img_hi<=V_A F) by (unfold actx_okA in ok;tauto).
    assert (img_end:GzipPrintfPreservationAU.end_address<=AddrAUS.img_hi) by (apply Z.leb_le;vm_compute;reflexivity).
    pose proof (GzipPrintfPreservationAU.stack_bound F ok top) as stk_end.
    cbn [disjoint_from fst snd]. unfold GzipPrintfPreservationAU.end_address in *.
    repeat split;try exact I;left;lia. }
  destruct (DriverAstrInflateCopyAcquireAU.store resv F FB R (sd_pc d pc) s m1 lo mid sv ctx fp (ex_intro _ _ current1) df1 fk1)
    as (old & cell1 & close).
  replace (ret_pc _) with (wz MutateInputWalkAU.mode_return) by (apply bv_eq;vm_compute;reflexivity).
  pose proof (InflateCopyBodyA.minvc_meminv23 LR HP AI _ _ _ _ _ _ current1) as mi1.
  eapply MutateInputWalkAU.lookup with (old:=old);[exact mi1|exact cell1| |lia|exact rng_out|].
  { pose proof ok as (_ & lo_bound & depth & _). pose proof (@ATOP_lo rc).
    unfold ARM_STACK_A,SAU_DS_FRAME,ATOP_MIN,HIGHMEM_LO in *;lia. }
  intros m2 mi2 zero writes2 mono2.
  destruct (close m2 writes2 mono2 mi2 zero) as ((c2 & fp2 & current2 & (frame2 & _) & fake2) & kept2).
  destruct (Cell.open_frame F FB sv m2 frame2) as (w & p & j & prefix & _ & suffix).
  assert (named:Cell.frame F FB sv m2 (wz 0)) by (exists p,j;exact (conj prefix (conj zero suffix))).
  apply ExecF.evtF_done. rewrite <-kind.
  eapply Lookup.run with (mode:=mode) (c:=c2) (d:=sd_pc d pc) (bit:=bit);
    first [exact ctx|exact fp|exact current2|exact named|exact fake2|unfold Lookup.saved;exact I
     |eapply InflateCopyBodyA.presFA_trans23;[exact kept|eapply InflateCopyBodyA.presFA_trans23;[exact kept1|exact kept2]]
     |exists d;exact (conj draw chosen)|exact valid2|exact bound|exact program|exact round|idtac].
  eapply (later F FB sv R d0 (sd_pc d pc) s m c2 bit mode raw s9);
    first [eassumption|exact ctx|reflexivity|lia].
Qed.
End Mode.

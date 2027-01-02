(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require MutateEntryA MutateLookupA InflateCopyBodyA RealOutFrameA SA_A27_s1 GzipFreadSpillA MutateModeFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ProgramInputA DriverRuntimeKitA DriverSlotsA DriverCallerFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel MutateModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteSA A_hsiteS A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverStackOperationA DriverSyncUnwindA.
Import ListNotations.
Open Scope Z_scope.
Module Entry := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.MutateEntryA.
Module Lookup := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.MutateLookupA.
Module Cell := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.RealOutFrameA.
Module Read := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ProgramInputA.
Section Mode.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition remaining := forall F FB sv R d0 d s m c bit mode (raw:Z) ,
   InflateCopyBodyA.ctx23 resv F FB sv -> fpA F R -> arm_roomA d0 -> gz_roomSA d0 -> dinv d0 ->
   DriverRuntimeKitA.kit m -> DriverSlotsA.slot F -> DriverCallerFrameA.at_arm F sv m -> DriverSyncUnwindA.ready AI F FB sv m ->
   0<=raw<256 -> mode=(Z.to_N raw mod 3)%N ->
   Lookup.live resv F FB sv R d0 d s m c bit mode (wz (Z.b2z bit)) (wz (shadow_of (V_A F+16))) (wz (shadow_of (V_A F+32))) (wz (V_A F+16)) (wz (V_A F+32)) (wz SHB).
Local Lemma at_run (x y:Monad.M PStateA (Z*DS)) s R Q ms :
  x s=y s -> implMDA R y s Q ms -> implMDA R x s Q ms.
Proof. intros same run. unfold implMDA in *. rewrite same. exact run. Qed.
Theorem through : remaining -> Entry.remaining resv.
Proof.
  intros later F FB R d0 s m mx c0 lo mid sv ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10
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
  apply InflateCopyBodyA.implMDA_prefix23. unfold arm_regsSA,Entry.flag_return.
  assert (st:GzipFreadSpillA.state F FB R d s mx c sv)
    by exact (conj fp (conj current (conj (ex_intro _ lo (ex_intro _ mid frame)) fake))).
  assert (ctx':GzipFreadSpillA.ctx F FB sv) by exact (conj ok (conj top (conj block len))).
  destruct (GzipFreadSpillA.cell F FB R d s mx c sv 72 ctx' st ltac:(lia)) as (_ & _ & _ & _ & _ & w72 & a72).
  destruct (GzipFreadSpillA.cell F FB R d s mx c sv 80 ctx' st ltac:(lia)) as (_ & _ & _ & _ & _ & w80 & a80).
  destruct (Cell.open_frame F FB sv mx (ex_intro _ lo (ex_intro _ mid frame))) as (w112 & p & j & _ & a112 & _).
  assert (cells:rw_cells psegsAS mx (ac_s1 F+72) [C8 w72; C8 w80]).
  { apply (proj2 (rw_cells_app _ _ _ [C8 w72] [C8 w80]));split;[exact a72|].
    replace (ac_s1 F+80) with (ac_s1 F+72+8) in a80 by lia;exact a80. }
  pose proof (ArmReadKitSA.v_belowA F (actx_okA_site F ok)) as below.
  pose proof ok as (_ & lo_bound & depth & _) . pose proof (@ATOP_lo rc) as floor_top.
  assert (ceiling:ac_sp F-32 <= ABase.al_top (ac_L F)) by (unfold actx_okA in ok;tauto).
  assert (rr:rng R (ac_s1 F+72) 48).
  { eapply ExecF.rng_sub';[exact (proj1 fp)|]. unfold ARM_STACK_A,SA_DS_FRAME in *;lia. }
  assert (num:Z.b2z bit=0 \/ Z.b2z bit=1) by (destruct bit;cbn;auto).
  eapply (SA_A27_s1.sa27_s1 _ R (ac_s1 F) (ac_s1 F) (V_A F) (Z.b2z bit) c (to_bytes (d_prog d)) mx fr fc w72 w80 w112);
    first [eassumption|unfold VSIZE,SA_V_SIZE,SA_DS_FRAME,HIGHMEM_LO,ATOP_MIN,ARM_STACK_A in *;lia|idtac].
  intros m2 vat2 _ mi2 _ _ _ nums zero writes mono.
  destruct (MutateModeFrameA.restore F FB sv R d s mx m2 c lo mid ok top block len current frame fake range
    vat2 mi2 zero writes mono) as (current2 & frame2 & fake2 & kept2).
  assert (numeric:Z.of_N mode=raw mod 3).
  { unfold mode. rewrite N2Z.inj_mod,Z2N.id by lia;reflexivity. }
  assert (kind:MutateModel.kind bit=Z.b2z bit+1) by (destruct bit;reflexivity).
  apply ExecF.evtF_done. rewrite <-kind.
  eapply Lookup.run with (mode:=mode) (c:=set_pc c pc) (d:=sd_pc d pc);
    first [exact ctx|exact fp|exact current2|exact frame2|exact fake2|eapply InflateCopyBodyA.presFA_trans23;[exact kept|exact kept2]
      |unfold Lookup.saved;rewrite numeric,kind;exact nums|exists d;exact (conj draw chosen)|exact valid2|exact bound|exact program|exact round|idtac].
  eapply (later F FB sv R d0 (sd_pc d pc) s m (set_pc c pc) bit mode raw);
    first [eassumption|exact ctx|reflexivity|lia].
Qed.
End Mode.

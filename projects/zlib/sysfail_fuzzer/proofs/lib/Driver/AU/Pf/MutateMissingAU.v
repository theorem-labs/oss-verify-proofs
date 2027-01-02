(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateCopyBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require MutateModel.

Import ListNotations.
Local Open Scope Z_scope.

Definition lookup_return : Z := addr! (AddrAUS.f_dsl_step + 0x844).
Section Missing.
Context {rc : runConstT} (resv : list (Z*Z)).
Local Notation mutate := (ZArmsGen.op_mutate (amallocD resv) afreeD psa_so set_so_psa).
Local Notation final F FB R d m sv gp tp :=
  (fun r s' R' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R'
      /\ arm_postSAU LR HP AI F FB 27 d m sv gp tp r s' R' ms').
Local Lemma finish F FB R d dx s (m mx:word->option byte) lo mid sv
   ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  ArmKitPA.mfSA 0 d dx -> MemInvA LR HP AI (arm_ctxA F FB) R dx s mx ->
  dframeA F FB lo mid sv mx -> dfkA FB mx -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx -> frm0 fc ->
  final F FB R d m sv gp tp (DSL_SKIP,dx) s R
    (MS (arm_regsSAU F FB (wz DSL_SKIP) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz SAU_DEPI) fc None mx (seg_rom psegsAUS)).
Proof.
  intros progress state frame fake kept round.
  split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
  exists ra,t0,t1,t2,a0,a1,a2,a3,a4,a5,a6,a7,s6,s7,s8,s9,s10,s11,t3,t4,t5,t6,fr,fc,mx,lo,mid.
  split;[reflexivity|]. split;[exact round|]. split;[unfold DSL_SKIP;lia|].
  split;[exact state|]. split;[exact frame|]. split;[exact fake|]. split;[exact kept|].
  exact (InflateCopyBodyA.mf_arm_frame23 0 d dx progress ltac:(lia)).
Qed.
Theorem skip F FB R (d dx : DS) s (m mx : word -> option byte) lo mid sv bit mode found
  ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  MutateModel.source d=(bit,mode,found,dx) -> MutateModel.inactive found -> d_pc d<=d_fe d ->
  MemInvA LR HP AI (arm_ctxA F FB) R dx s mx -> dframeA F FB lo mid sv mx -> dfkA FB mx ->
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx -> frm0 fc ->
  implMDA R (mutate d) s
     (final F FB R d m sv gp tp)
     (MS (arm_regsSAU F FB s5 ra gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         fr (wz lookup_return) fc None mx (seg_rom psegsAUS)).
Proof.
  intros selected absent bound state frame fake kept round.
  pose proof (MutateModel.source_frame d bit mode found dx bound selected) as progress.
  apply (InflateCopyBodyA.implMDA_run23 R mutate (fun _ : DS => (DSL_SKIP,dx))).
  { intros. exact (MutateModel.skipped resv d _ bit mode found dx selected absent). }
  unfold lookup_return,arm_regsSAU. do 2 zstep. brF_f B. zstep. apply ExecF.evtF_done.
  eapply finish;first [eassumption|reflexivity].
Qed.

Theorem empty F FB R (d dx:DS) s (m mx:word->option byte) c lo mid sv bit mode found payload
  ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  MutateModel.source d=(bit,mode,found,dx) -> MutateModel.inactive found -> d_pc d<=d_fe d ->
  InflateCopyBodyA.ctx23 resv F FB sv -> fpA F R -> MemInvAc LR HP AI (arm_ctxA F FB) R dx s mx c ->
  dframeA F FB lo mid sv mx -> dfkA FB mx -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx ->
  frm0 fc -> 0<payload<2^64 -> rw_cells psegsAUS mx (ac_s1 F+112) [C8 (wz 0)] ->
  implMDA R (mutate d) s (final F FB R d m sv gp tp)
     (MS (arm_regsSAU F FB s5 ra gp tp t0 t1 t2 (wz payload) a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         fr (wz lookup_return) fc None mx (seg_rom psegsAUS)).
Proof.
  intros selected absent bound ctx fp current frame fake kept round ptr size.
  pose proof (MutateModel.source_frame d bit mode found dx bound selected) as progress.
  pose proof (InflateCopyBodyA.hn_num23 resv F FB sv ctx) as (low & high & align).
  pose proof (InflateCopyBodyA.rng_hn23 resv F FB sv R ctx fp) as read_size.
  pose proof (InflateCopyBodyA.minvc_meminv23 LR HP AI _ _ _ _ _ _ current) as mi.
  apply (InflateCopyBodyA.implMDA_run23 R mutate (fun _ : DS => (DSL_SKIP,dx))).
  { intros. exact (MutateModel.skipped resv d _ bit mode found dx selected absent). }
  unfold lookup_return,arm_regsSAU. do 2 zstep. brF_t live.
  do 3 zstep. brF_f zero. zstep. apply ExecF.evtF_done.
  eapply finish;first [eassumption|exists c;exact current].
Qed.
End Missing.

(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InflateCopyBodyA MutateSourceA MutateMissingA RealOutFrameA BufferGrantA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA ZLiftSplitA DriverRuntimeKitA DriverSlotsA DriverCallerFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require MutateOperands MutateAllocationModel MutateModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverStackOperationA DriverSyncUnwindA.
Import ListNotations. Local Open Scope Z_scope.
Module Frame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.RealOutFrameA.
Module Grant := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.BufferGrantA.
Module Source := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.MutateSourceA.
Module Miss := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.MutateMissingA.
Module K := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflateCopyBodyA.
Module M := MutateAllocationModel.
Local Notation wz := (Z_to_bv 64).
Section Allocation.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation mutate := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_mutate (amallocD resv) afreeD psa_so set_so_psa).
Definition final F FB R d m sv r s' R' ms' := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) R R'
   /\ arm_postSA LR HP AI F FB 27 d m sv (wz (ac_gp F)) (wz RATP_A) r s' R' ms'.
Definition base F FB sv R d0 m := C.ctx23 resv F FB sv /\ fpA F R /\ arm_roomA d0 /\ gz_roomSA d0 /\ dinv d0 /\
 DriverRuntimeKitA.kit m /\ DriverSlotsA.slot F /\ DriverCallerFrameA.at_arm F sv m /\ DriverSyncUnwindA.ready AI F FB sv m.
Definition facts (d0 dy:DS) bit mode bs n off len mask :=
  (forall s,mutate d0 s=MutateOperands.after_draws resv bit mode bs n off len mask dy s) /\
  ArmKitPA.mfSA 0 d0 dy /\ dinv dy /\ zlength bs=n /\ Forall (fun b=>0<=b<256) bs /\
  0<n<2^64 /\ 0<=off<65536 /\ 0<=len<65536 /\ (mode<3)%N /\ (mask<255)%N.
Definition returned : Z := addr! (AddrAS.f_dsl_step+0x4a7c).
Definition saved F (m:mem) (bit:bool) (mode:N) (pv n len:Z) (mask:N) :=
  rw_cells psegsAS m (ac_s1 F+48) [C8 (wz pv)] /\ rw_cells psegsAS m (ac_s1 F+56) [C8 (wz (1+Z.of_N mask))] /\ rw_cells psegsAS m (ac_s1 F+64) [C8 (wz (Z.b2z bit))] /\ rw_cells psegsAS m (ac_s1 F+72) [C8 (wz (MutateModel.kind bit));C8 (wz (Z.of_N mode))].
Definition memory F FB sv R d0 dy s m0 mx cx bit mode bs n off len mask pv raw_mask :=
  base F FB sv R d0 m0 /\ facts d0 dy bit mode bs n off len mask /\
  0<=raw_mask<256 /\ mask=(Z.to_N raw_mask mod 255)%N /\
  (exists i e,(i<16)%N /\ e=nthN i (d_h dy) h_empty /\ h_kind e=MutateModel.kind bit /\ h_n e=n /\
      HP (h_p e) pv /\ 0<pv<2^64 /\ pv=nthN i (pws cx) 0 /\ Source.payload R mx pv e bs) /\
  MemInvAc LR HP AI (arm_ctxA F FB) R dy s mx cx /\ Frame.frame F FB sv mx (wz n) /\ dfkA FB mx /\
  presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 mx /\ saved F mx bit mode pv n len mask.
Definition site := forall F FB sv R d0 dy s m0 mx cx bit mode bs n off len mask pv raw_mask
    t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc,
    memory F FB sv R d0 dy s m0 mx cx bit mode bs n off len mask pv raw_mask -> M.requested mode off n<=65536 -> frm0 fc ->
    implMDA R (mutate d0) s (final F FB R d0 m0 sv)
     (MS (arm_regsSA F FB (wz 2) (wz returned) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F))
       (wz (M.requested mode off n)) a2 a3 a4 a5 a6 a7 (wz n) (wz len) (wz (off mod n)) (wz (M.requested mode off n)) (wz (Z.of_N mode)) (wz SHB) t3 t4 t5 t6) fr (wz AddrAS.f_dsl_zalloc) fc None mx (seg_rom psegsAS)).
Definition after_grant (ok:bool) := forall F FB sv R d0 dy s m0 mx cx bit mode bs n off len mask pv raw_mask fr fc la lb er
    dz sz Rz ms,
    memory F FB sv R d0 dy s m0 mx cx bit mode bs n off len mask pv raw_mask -> M.requested mode off n<=65536 -> frm0 fc ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo LR HP AI (arm_ctxA F FB) R dy s mx cx la lb er ->
    ITreeAU2.fp_le R Rz ->
    Grant.post F FB dy s mx cx (M.requested mode off n) 0 la lb er (wz returned) (wz (ac_sp F)) (wz (ac_s1 F))
       (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2) (wz n) (wz len) (wz (off mod n)) (wz (M.requested mode off n)) (wz (Z.of_N mode)) (wz SHB) fr fc (ok,dz) sz Rz ms ->
    implMDA Rz (M.copy_result resv bit mode bs n off len mask
       (if ok then Some (firstn (Z.to_nat (M.requested mode off n)) bs) else None) dz) sz (final F FB R d0 m0 sv) ms.
Definition remaining := forall ok,after_grant ok.
Theorem through : remaining -> site.
Proof.
  intros next F FB sv R d0 dy s m0 mx cx bit mode bs n off len mask pv raw_mask t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mem0 cap round.
  pose proof mem0 as ((ctx & fp & _) & (eval & _ & _ & size & bytes & pos & orng & _) & _ & _ & _ & (la & lb & er & opened) & _).
  pose proof ctx as (ok & top & block & count & reserved).
  pose proof (proj2 (M.bounds mode off n orng ltac:(lia))) as limits.
  unfold implMDA. rewrite eval. rewrite (M.allocate resv bit mode bs n off len mask size bytes ltac:(lia) cap).

  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ZLiftSplitA.implMDA_bindD_assoc_revA.
  eapply C.implMDA_bindD23.
  - unfold arm_regsSA. pose proof (Grant.call resv F FB R dy s mx cx (M.requested mode off n) 0 la lb er) as call.
    unfold Grant.post in call. rewrite !Z.sub_0_r in call.
    eapply call;first [exact ok|exact top|exact block|exact fp|exact opened|exact reserved|reflexivity|lia].
  - intros grant dz sz Rz ms [grown post].
    eapply (next grant F FB sv R d0 dy s m0 mx cx bit mode bs n off len mask pv raw_mask fr fc la lb er dz sz Rz ms);
      first [eassumption|unfold Grant.post;rewrite Z.sub_0_r;exact post].
Qed.
End Allocation.

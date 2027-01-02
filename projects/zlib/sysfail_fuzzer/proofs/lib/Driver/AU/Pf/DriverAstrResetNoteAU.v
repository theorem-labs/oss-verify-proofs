(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamSourceAU DeflateResetCallA DeflateTuneSuffixAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ASpPresSAU ArmFrameKitSA A_hsiteS LibRepAP BlkFactsKA ShadowKitA ShzArithA ArmHsetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflateReset_siteSA deflateReset_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StreamFields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ModelFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibLawsSlotA LibLawsSlotSetA A_nsiteS AFpZoneSAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A13_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Section Site.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
#[local] Abbreviation ctx13 := (B.ctx13 resv).
#[local] Abbreviation st13c := (B.st13c LR HP AI).
#[local] Abbreviation st13 := (B.st13 LR HP AI).
#[local] Abbreviation hs13 := B.hs13.
#[local] Abbreviation src13 := B.src13.
#[local] Abbreviation room13 := B.room13.
#[local] Abbreviation adl13 := B.adl13.
#[local] Abbreviation nt_post13 := (B.nt_post13 LR HP AI).
#[local] Abbreviation mNT13 := B.mNT13.
Theorem note : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem)
      (sv : list word) (hw : word) (rcv ad : Z)
      (t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx13 F FB sv -> st13 F FB RNG d s m sv hw -> room13 d0 21 d -> -2^31 <= rcv < 2^31 -> 0 <= ad < 2^64 -> frm0 fc ->
    implMDA RNG (mNT13 rcv ad d) s
      (fun r s' RNG' ms' =>
         nt_post13 F FB RNG d0 m sv (wz (if rcv =? 0 then 0 else 1)) s6 s7 s8 s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz (if rcv =? 0 then 0 else 1)) (wz SA13_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
             (wz (V_A F)) (wz SA13_FMT) (wz rcv) (wz ad) a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
Proof.
  intros F FB R d0 d s m sv hw r ad t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    (ok & top & bk & len & reserved) (c & fp & inv & ((lo & mid & df) & cell) & fk)
    (room & gz & mf & di) rr ar f0.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok bk) as (site & free0 & free3 & _).
  pose proof ok as (aligned & _). assert (sp16:ac_s1 F mod 16=0) by (unfold SAU_DS_FRAME in top;Z.div_mod_to_equations;lia).
  pose proof (ArmKitPA.mf_out_bytesA _ _ _ mf) as ob.
  pose proof room as ((_ & _ & ob0) & _). unfold ARM_OUT_MAX, ARM_NOTES_MAX in ob0.
  assert (bytes:d_out_bytes d+239<2^63) by lia.
  assert (apart:FB+1024<=V_A F \/ V_A F+SAU_V_SIZE<=FB).
  { destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) inv) as (LA & LBL & er & opened).
    exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA LR HP AI F FB R d s m c LA LBL er ok opened)). }
  unfold arm_regsSAU, B.mNT13. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { eapply (DriverAstrCallsAU.note (arm_ctxA F FB) R d s m c SU_A13_proof.ZF_def_resetSU13 (B.line13 r ad)
      [PA_i r;PA_lu ad] SA13_FMT (ac_s1 F) []);
      [exact site|exact fp|exact inv|exact free0|exact free3| | |exact sp16| | | | | | | |exact bytes|exact f0].
    - change (ac_sp F-ARM_STACK_A+A_nsiteS.NOTE_STACK_A<=ac_s1 F). unfold SAU_DS_FRAME in top. unfold ARM_STACK_A,A_nsiteS.NOTE_STACK_A;lia.
    - change (ac_s1 F+8*0<=ac_sp F-32). unfold SAU_DS_FRAME in top;lia.
    - cbn [u64s]. apply bytes_at_nil. pose proof ok as (_ & alo & floor & ceil & hi & _). pose proof (@ATOP_lo rc). unfold ARM_STACK_A,SAU_DS_FRAME in *;lia.
    - vm_compute;reflexivity.
    - cbn [A_nsiteS.args_staticA app]. split;[apply SU_A15_lib.arg_i_ofSU;exact rr|]. split;[apply SU_A13_proof.arg_lu_ofSU13;exact ar|exact I].
    - apply SU_A13_proof.zline_def_resetSU13;assumption.
    - vm_compute;reflexivity.
    - apply SU_A13_proof.reset_lineSU13_len.
    - apply SU_A13_proof.reset_lineSU13_bytes. }
  intros [u d'] s' R' ms (grown & post). unfold A_nsiteS.note_postA in post;cbn [snd] in post.
  destruct post as (y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fr' & fc' & m' & -> & f0' & -> & inv' & pr & mu & mono & same).
  unfold nt_post13. split;[exact grown|]. exists y10,fc',m',hw. split.
  { unfold B.ret13. rewrite (MState.ret_pc_even SA13_RET_NOTE) by (vm_compute;intuition congruence). do 16 eexists;reflexivity. }
  split;[exact f0'|]. destruct (DeflateTuneSuffixAU.tune_frames05 AI F FB lo mid sv m m' apart pr same df fk) as (df' & fk').
  assert (cell':rw_cells psegsAUS m' (ac_s1 F+112) [C8 hw]).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact cell|].
    pose proof (rw_cells_bound _ _ _ _ cell) as bounds. intros x hx;apply same;lia. }
  assert (fp':fpA (arm_ctxA F FB) R') by (eapply AFpZoneSAU.fpA_fpk_minvc;[exact site|exact inv|exact grown|exact fp]).
  split;[eexists;exact (conj fp' (conj inv' (conj (conj (ex_intro _ lo (ex_intro _ mid df')) cell') fk')))|].
  split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact pr];intros a h;right;exact h|].
  pose proof (SU_A13_proof.reset_lineSU13_len r ad) as ll.
  split;[exact room|]. split;[exact gz|]. split.
  - apply (ArmKitPA.mf_transA 21 1 _ d);[exact mf| |lia|lia]. apply SA_A05_proof_3.tune_mf_note05;[exact (proj2 ll)|].
    exact (ModelFrameA.mf_pcfeA _ _ _ mf).
  - apply ArmNoteRetSA.dinv_vnoteA;[unfold B.line13;lia|exact bytes|exact di].
Qed.
End Site.

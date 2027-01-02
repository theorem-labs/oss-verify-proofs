(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A09_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflatePrimeReadsA DeflatePrimeBodyA SA_A05_proof_1 SA_A05_proof_2 CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ProgramInputA LocalCursorA A_u16f A_zsiteSA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
Module Q := DeflatePrimeBodyA.
#[local] Abbreviation M := Q.mU16_09.
#[local] Abbreviation vset_pc := VmCells.set_pc.
#[local] Abbreviation amem_rng := LayoutA.amem_rng.
Section Read.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
#[local] Abbreviation defh := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.defh.
#[local] Abbreviation ctx09 := (Q.ctx09 resv).
#[local] Abbreviation st09c := (Q.st09c LR HP AI).
#[local] Abbreviation room09 := Q.room09.
#[local] Abbreviation u8D09 := Q.u8D09.
#[local] Abbreviation wres09 := Q.wres09.
#[local] Abbreviation mU16_09 := Q.mU16_09.
#[local] Abbreviation u16_post09 := (Q.u16_post09 LR HP AI).
Lemma short : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word) (w : option defh) (pv : Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx09 F FB sv -> st09c F FB RNG d s m c sv hw -> room09 d0 21 d -> wres09 w d c pv hw -> frm0 fc ->
    implMDA RNG (mU16_09 d) s
      (fun r s' RNG' ms' => u16_post09 F FB RNG d0 m sv hw w pv s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA9_RET_U16) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) a1
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS)).
Proof.
  intros F FB R d0 d s m c sv hw w pv t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc ctx state room wr frm.
  pose proof ctx as (ok & top & fake & len & reserve).
  pose proof state as (fp & inv & ((lo & mid & frame) & cell) & fk).
  pose proof room as ((_ & pos) & _ & mf & _).
  assert (live:0<zlength (d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ mf);exact pos).
  destruct (ProgramInputA.available LR HP AI F FB R d s m c ok top fake fp inv live) as
    (vat & data & mi & pre & stack & depth & high & apart & endp & plen & bound & shadow & psh & vr & pr & vi & sr & ir & vf & vs & pf & ps & rel & wf).
  set (prog:=to_bytes (d_prog d)) in *.
  destruct (SA_A05_proof_2.cursor16_model05 HP _ _ d c rel wf) as (model & bounds & value).
  fold prog in model,bounds,value. apply (Q.implMDA_run09 R _ A_vop_libA.u16DSA);[exact (A_vop_libA.dsl_u16_evalSA d)|].
  rewrite model. cbn [fst snd]. unfold arm_regsSA.
  eapply ExecF.evtF_cut.
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_u16f.dsl_u16_specA R (ac_s1 F) (V_A F) c prog (ac_lo F));assumption. }
  intros ms (r1 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & m' & -> & mu & wm & mi' & vat' & rest).
  rewrite (MState.ret_pc_even SA9_RET_U16) by (vm_compute;intuition congruence).
  destruct (LocalCursorA.advance LR HP AI ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)
     ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)
     F FB R d s m m' c sv lo mid (u16_pc c prog) 16 ok top fake len inv frame fk ltac:(lia) bounds vat' mu wm mi')
     as (inv' & frame' & fk' & kept).
  apply ExecF.evtF_done. split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_refl|].
  exists fc,m',(vset_pc c (u16_pc c prog)). split.
  { unfold Q.ret09. repeat eexists. }
  split;[exact frm|]. split.
  { refine (conj fp (conj inv' (conj (conj (ex_intro _ lo (ex_intro _ mid frame')) _) fk'))).
    eapply rw_cells_transport;[exact cell|exact mu|exact wm|].
    pose proof ok as (_ & LO & LS & SPAB & AB47 & _ & _ & _ & _ & _ & _ & _ & _ & _ & RV & IMG & _). unfold ARM_STACK_A,SA_DS_FRAME in *. destruct inv as (la & lbl & er & _ & _ & _ & _ & _ & heap & _).
      assert (VT:V_A F+SA_V_SIZE<=ATOP).
      { change (V_A (arm_ctxA F FB)+SA_V_SIZE<=ATOP). eapply A_zsiteSA.zV_topSA;[exact (proj1 (ArmFrameKitSA.arm_site_ofSA F FB ok fake))|exact heap]. } unfold SA_V_SIZE in *.
    cbn [disjoint_from cells_size csize]. repeat split;try exact I;lia. }
  split;[exact kept|]. split;[exact (DeflatePrimeReadsA.room_pc _ _ _ _ room bounds wf)|].
  split;[destruct w as [[[[slot n] z] ds]|];exact wr|exact value].
Qed.
End Read.

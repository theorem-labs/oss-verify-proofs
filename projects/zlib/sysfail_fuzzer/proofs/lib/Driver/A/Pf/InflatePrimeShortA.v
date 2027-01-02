(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A19_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InflatePrimeBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_2 CoreCallsA DeflatePrimeReadsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteSA ProgramInputA LocalCursorA A_u16f.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
Module Q := InflatePrimeBodyA.
Section Call.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Lemma short : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    (Q.ctx19 resv) F FB sv -> (Q.st19c LR HP AI) F FB RNG d s m c sv -> Q.room19 d0 21 d -> frm0 fc ->
    implMDA RNG (Q.mU16_19 d) s
      (fun r s' RNG' ms' => (Q.u16_post19 LR HP AI) F FB RNG d0 d c m sv s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA19_RET_U16) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) a1
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS)).
Proof.
  intros F FB R d0 d s m c sv t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc ctx state room frm.
  pose proof ctx as (ok & top & fake & len & reserve).
  pose proof state as (fp & inv & (lo & mid & frame) & fk).
  pose proof room as ((_ & pos) & _ & mf & _).
  assert (live:0<zlength (d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ mf);exact pos).
  destruct (ProgramInputA.available LR HP AI F FB R d s m c ok top fake fp inv live) as
    (vat & data & mi & pre & stack & depth & high & apart & endp & plen & bound & shadow & psh & vr & pr & vi & sr & ir & vf & vs & pf & ps & rel & wf).
  set (prog:=to_bytes (d_prog d)) in *.
  destruct (SA_A05_proof_2.cursor16_model05 HP _ _ d c rel wf) as (model & bounds & value).
  fold prog in model,bounds,value. apply (Q.implMDA_run19 R _ A_vop_libA.u16DSA);[exact (A_vop_libA.dsl_u16_evalSA d)|].
  rewrite model. cbn [fst snd]. unfold arm_regsSA.
  eapply ExecF.evtF_cut.
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_u16f.dsl_u16_specA R (ac_s1 F) (V_A F) c prog (ac_lo F));assumption. }
  intros ms (r1 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & m' & -> & mu & wm & mi' & vat' & rest).
  rewrite (MState.ret_pc_even SA19_RET_U16) by (vm_compute;intuition congruence).
  destruct (LocalCursorA.advance LR HP AI ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)
     ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)
     F FB R d s m m' c sv lo mid (u16_pc c prog) 16 ok top fake len inv frame fk ltac:(lia) bounds vat' mu wm mi')
     as (inv' & frame' & fk' & kept).
  apply ExecF.evtF_done. split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_refl|].
  exists fc,m',(VmCells.set_pc c (u16_pc c prog)). split.
  { unfold Q.ret19. repeat eexists. }
  split;[exact frm|]. split;[exact value|].
  split;[exact (conj fp (conj inv' (conj (ex_intro _ lo (ex_intro _ mid frame')) fk')))|].
  split;[exact kept|]. split;[exact (DeflatePrimeReadsA.room_pc _ _ _ _ room bounds wf)|].
  intros i n z ist pv h;exact h.
Qed.
End Call.

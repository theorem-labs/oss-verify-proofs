(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPrimeInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU InflatePrimeWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePrimeBodyA DriverAstrInputAU DriverAstrPrimeInputAU RealOutFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_vop_libA.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=InflatePrimeBodyA.
Section Input.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
#[local] Abbreviation room19 := Q.room19.
#[local] Abbreviation ctx19 := (Q.ctx19 resv).
#[local] Abbreviation st19c := (Q.st19c LR HP AI).

Lemma read (wide:bool) F FB R d0 d s m c sv
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  ctx19 F FB sv -> st19c F FB R d s m c sv -> room19 d0 21 d -> frm0 fc ->
  let bs:=to_bytes (d_prog d) in let ret:=if wide then SHORT else BYTE in
  let pc:=DriverAstrInputAU.cursor wide c bs in let v:=DriverAstrInputAU.value wide c bs in
  evtFA psegsAUS R (fun ms' => exists m',
       Q.ret19 F FB (wz 2) ret (wz v) s6 s7 s8 s9 s10 s11 fc m' ms' /\
       st19c F FB R (sd_pc d pc) s m' (VmCells.set_pc c pc) sv /\
       presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' /\
       room19 d0 21 (sd_pc d pc) /\ Q.src_keep19 d c (sd_pc d pc) (VmCells.set_pc c pc) /\
       0<=v<(if wide then 65536 else 256))
   (MS (arm_regsSAU F FB (wz 2) (wz ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F))
       a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz (DriverAstrInputAU.entry wide)) fc None m (seg_rom psegsAUS)).
Proof.
  intros (ok & top & fake & len & reserve) (fp & inv & frame & fk) rm f0.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.RealOutFrameAU.open_frame F FB sv m frame) as (hw & _ & _ & _ & cell & _). cbv zeta.
  pose proof rm as ((_ & pos) & gz & mf & di).
  assert (live:0<zlength (d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ mf);exact pos).
  eapply ExecF.evtF_mono.
  { unfold arm_regsSAU;eapply (DriverAstrInputAU.read wide F FB R d s m c sv hw);assumption. }
  intros ms (u1 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & mx & -> & pc & v & inv' & frame' & fk' & cell' & pr).
  exists mx. split.
  { unfold Q.ret19. rewrite MState.ret_pc_even by (destruct wide;vm_compute;intuition congruence). do 16 eexists;reflexivity. }
  split;[exact (conj fp (conj inv' (conj frame' fk')))|]. split;[exact pr|]. split.
  - eapply DriverAstrPrimeInputAU.room_pc;[exact rm|exact pc|exact (di_wf _ di)].
  - split;[intros i n z ist pv h;exact h|exact v].
Qed.
Lemma short : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    (Q.ctx19 resv) F FB sv -> (Q.st19c LR HP AI) F FB RNG d s m c sv -> Q.room19 d0 21 d -> frm0 fc ->
    implMDA RNG (Q.mU16_19 d) s
      (fun r s' RNG' ms' => (Q.u16_post19 LR HP AI) F FB RNG d0 d c m sv s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 2) (wz SHORT) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) a1
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_u16) fc None m (seg_rom psegsAUS)).
Proof.
  intros F FB R d0 d s m c sv t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc ctx state room frm.
  pose proof ctx as (ok & top & fake & len & reserve).
  pose proof state as (fp & inv & (lo & mid & frame) & fk).
  pose proof room as ((_ & pos) & _ & mf & _).
  assert (live:0<zlength (d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ mf);exact pos).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.available LR HP AI F FB R d s m c ok top fake fp inv live) as
    (vat & data & mi & pre & stack & depth & high & apart & endp & plen & bound & shadow & psh & vr & pr & vi & sr & ir & vf & vs & pf & ps & rel & wf).
  set (prog:=to_bytes (d_prog d)) in *.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A05_proof_2.cursor16_model05 HP _ _ d c rel wf) as (model & bounds & value).
  fold prog in model,bounds,value. apply (B.implMDA_run13 R _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_vop_libA.u16DSA);[exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_vop_libA.dsl_u16_evalSA d)|].
  rewrite model. cbn [fst snd].
  eapply ExecF.evtF_mono.
  { eapply (read true F FB R d0 d s m c sv);[exact ctx|exact state|exact room|exact frm]. }
  intros ms (mx & rt & st & kept & rm & src & v).
  split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
  exists fc,mx,(VmCells.set_pc c (u16_pc c prog)).
  exact (conj rt (conj frm (conj v (conj st (conj kept (conj rm src)))))).
Qed.
End Input.

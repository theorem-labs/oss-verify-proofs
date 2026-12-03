(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPrimeInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewSpillAU DriverAstrInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflatePrimeBodyA DriverAstrPrimeInputAU DriverAstrInputAU DriverAstrDeflateNewSpillAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import InitMem.
Import ListNotations. Local Open Scope Z_scope.
Module P := DeflatePrimeBodyA.
Module Slots := DriverAstrDeflateNewSpillAU.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
Section Inputs.
Context {rc : runConstT}.
Variable resv : list (Z*Z).
#[local] Abbreviation state := (P.st09c LR HP AI).
#[local] Abbreviation ctx := (P.ctx09 resv).
Lemma saved_vm F FB R d s m c sv hw :
  ctx F FB sv -> state F FB R d s m c sv hw ->
  let sp := ac_s1 F in let mx := write_to_mem m (wa (sp+88)) (le8 (wz (V_A F))) in
  0 <= sp < 2^47 /\ sp mod 8 = 0 /\ mem_inv psegsAUS m /\ wr_at psegsAUS m (sp+88) 8 /\ rng R (sp+88) 8 /\
  state F FB R d s mx c sv hw /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\ rw_cells psegsAUS mx (sp+88) [C8 (wz (V_A F))].
Proof.
  intros (ok & top & fake & len & reserved) (fp & inv & (df & hn) & fk). cbv zeta.
  assert (cx : Slots.ctx F FB sv) by exact (conj ok (conj top (conj fake len))).
  assert (st : Slots.state F FB R d s m c sv) by exact (conj fp (conj inv (conj df fk))).
  destruct (Slots.cell F FB R d s m c sv 88 cx st ltac:(lia)) as (low & align & mi & wr & range & old).
  destruct (Slots.store F FB R d s m c sv 88 (wz (V_A F)) cx st ltac:(lia)) as ((fp' & inv' & df' & fk') & pres & vm & mu & wm).
  do 5 (split;[assumption|]). split;[|exact (conj pres vm)].
  split;[exact fp'|]. split;[exact inv'|]. split;[|exact fk']. split;[exact df'|].
  eapply rw_cells_transport;[exact hn|exact mu|exact wm|]. cbn [disjoint_from cells_size csize]. split;[right;lia|exact I].
Qed.

Lemma choice F FB R d0 d s m c sv hw w pv (n:N) ret
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    (K:N -> MDA Z) (Q:Z*DS -> PStateA -> footprint -> machine_state -> Prop) :
  ctx F FB sv -> state F FB R d s m c sv hw -> P.room09 d0 21 d -> P.wres09 w d c pv hw -> dblk d ->
  (0<n)%N -> ret mod 2=0 -> 0<=ret<2^64 ->
  (forall v d' c' mx ms,
    P.ret09 F FB (wz 2) ret (wz v) s6 s7 s8 s9 s10 s11 fc mx ms ->
    state F FB R d' s mx c' sv hw -> P.room09 d0 21 d' -> P.wres09 w d' c' pv hw -> dblk d' ->
    0 <= v < 256 -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx ->
    (forall b cs, ac_s1 F<=b -> rw_cells psegsAUS m b cs -> rw_cells psegsAUS mx b cs) ->
    implMDA R (K (Z.to_N v mod n)%N d') s Q ms) ->
  implMDA R (bindD (dsl_choice n) K d) s Q
    (MS (arm_regsSAU F FB (wz 2) (wz ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) a1 a2 a3 a4 a5 a6 a7
        s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_u8) fc None m (seg_rom psegsAUS)).
Proof.
  intros (ok & top & fake & len & reserved) (fp & inv & ((lo & mid & df) & cell) & fk) room hit blk pos even addr done.
  pose proof room as ((_ & live) & _ & mf & di).
  rewrite <- (ArmKitPA.mf_progA _ _ _ mf) in live.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.available LR HP AI F FB R d s m c ok top fake fp inv live)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & rel & wf).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A05_proof_2.cursor8_model05 HP _ _ d c rel wf) as (read_model & pc).
  change (P.u8D09 d = (u8_val c (to_bytes (d_prog d)),sd_pc d (u8_pc c))) in read_model.
  eapply (B.implMDA_pure13 R _ (P.ch09 n));[intros s0;reflexivity|].
  unfold P.ch09. rewrite read_model, (proj2 (N.eqb_neq n 0) ltac:(lia)). cbn [fst snd].
  apply B.implMDA_prefix13. unfold arm_regsSAU.
  eapply ExecF.evtF_cut;[eapply (DriverAstrInputAU.read_frame false F FB R d s m c sv lo mid);eassumption|].
  intros ms (y1 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & mx & -> & bound & range & inv' & df' & fk' & kept & pr).
  apply ExecF.evtF_done. eapply (done _ _ _ mx).
  - unfold P.ret09. rewrite (MState.ret_pc_even ret) by intuition. do 16 eexists;reflexivity.
  - exact (conj fp (conj inv' (conj (conj (ex_intro _ lo (ex_intro _ mid df')) (kept (ac_s1 F+112) [C8 hw] ltac:(lia) cell)) fk'))).
  - eapply DriverAstrPrimeInputAU.room_pc;[exact room|exact bound|exact (di_wf _ di)].
  - destruct w as [[[[slot nr] z] ds]|];exact hit.
  - exact blk.
  - exact range.
  - exact pr.
  - exact kept.
Qed.
End Inputs.

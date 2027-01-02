(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError GzStrErrCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg StrErrorStmt F_strerror RoLitP GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP.
Import ListNotations.
Open Scope Z_scope.

 
Lemma image_bytes_len : forall n A bs, image_bytes DPSImg.psegsS A n = Some bs -> length bs = n.
Proof.
  induction n as [|n IH]; intros A bs H; cbn [image_bytes] in H; [injection H as <-; reflexivity|].
  destruct (seg_rom DPSImg.psegsS (wa A)) as [b|]; [| discriminate H].
  destruct (image_bytes DPSImg.psegsS (A + 1) n) as [bs'|] eqn:E; [| discriminate H].
  injection H as <-. cbn [length]. f_equal. exact (IH _ _ E).
Qed.

Lemma image_bytes_at : forall n A bs i, image_bytes DPSImg.psegsS A n = Some bs -> (i < n)%nat ->
  seg_rom DPSImg.psegsS (Z_to_bv 64 (A + Z.of_nat i)) = nth_error bs i.
Proof.
  induction n as [|n IH]; intros A bs i H Hi; [lia|]. cbn [image_bytes] in H.
  destruct (seg_rom DPSImg.psegsS (wa A)) as [b|] eqn:Eb; [| discriminate H].
  destruct (image_bytes DPSImg.psegsS (A + 1) n) as [bs'|] eqn:E; [| discriminate H].
  injection H as <-. destruct i as [|i].
  - cbn [nth_error]. replace (A + Z.of_nat 0) with A by lia. exact Eb.
  - cbn [nth_error]. replace (A + Z.of_nat (S i)) with (A + 1 + Z.of_nat i) by lia. apply IH; [exact E | lia].
Qed.

 
Lemma errmsgstr_bytes_some :
  match image_bytes DPSImg.psegsS AddrPS.d_errmsgstr (Z.to_nat (AddrPS.dz_errmsgstr + 7)) with
  | Some _ => true | None => false end = true.
Proof. vm_compute. reflexivity. Qed.

Lemma errmsgstr_rom : forall x, AddrPS.d_errmsgstr <= x < AddrPS.d_errmsgstr + AddrPS.dz_errmsgstr + 7 ->
  exists b, seg_rom DPSImg.psegsS (Z_to_bv 64 x) = Some b.
Proof.
  pose proof errmsgstr_bytes_some as HS.
  destruct (image_bytes DPSImg.psegsS AddrPS.d_errmsgstr (Z.to_nat (AddrPS.dz_errmsgstr + 7))) as [TB|] eqn:E;
    [clear HS | discriminate HS].
  intros x Hx.
  assert (Hi : (Z.to_nat (x - AddrPS.d_errmsgstr) < Z.to_nat (AddrPS.dz_errmsgstr + 7))%nat) by lia.
  pose proof (image_bytes_at _ _ _ _ E Hi) as H. rewrite Z2Nat.id in H by lia.
  replace (AddrPS.d_errmsgstr + (x - AddrPS.d_errmsgstr)) with x in H by lia.
  pose proof (image_bytes_len _ _ _ E) as L.
  destruct (nth_error TB (Z.to_nat (x - AddrPS.d_errmsgstr))) as [b|] eqn:N.
  - exists b. exact H.
  - apply nth_error_None in N. lia.
Qed.

 
Lemma strerror_m_len : forall e, Z.of_nat (length (StrError.strerror_m e)) <= 40.
Proof.
  assert (H : forallb (fun s => Nat.leb (length (StrError.bytes_of_string s)) 40) StrError.errmsg_strings = true)
    by (vm_compute; reflexivity).
  intros e. unfold StrError.strerror_m. rewrite forallb_forall in H.
  destruct (Nat.lt_ge_cases (Z.to_nat (StrError.strerror_idx e)) (length StrError.errmsg_strings)) as [LT|GE].
  - pose proof (H _ (nth_In _ String.EmptyString LT)) as H1. apply Nat.leb_le in H1. lia.
  - rewrite nth_overflow by exact GE. simpl. lia.
Qed.

Lemma nth_error_seq0 : forall n i, (i < n)%nat -> nth_error (seq 0 n) i = Some i.
Proof.
  intros n i Hi. rewrite (nth_error_nth' _ 0%nat) by (rewrite length_seq; exact Hi).
  rewrite seq_nth by exact Hi. reflexivity.
Qed.

 
Section StrErrP.
  Context {rc : runConstT}.

  Theorem strerror_gz_spec_S_P :
    GzStrErrCalleeS.strerror_gz_spec_S_stmt GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 AddrPS.f_strerror.
  Proof using.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL e lo B HA0 HE (DP & XP).
    destruct DP as (RH & LR & ND & RA & SPB & SYS & ERR & SCH & AT & BRK).
    destruct XP as (TP & SPA & RAA & FRM & B47 & PRE & LOC & S32 & AN & ANT & CFG & IDS).
    destruct LOC as (TP48 & L & c & RL & RC & _).
    destruct SYS as (SC & STK & LOD & MI & _).
    eapply Exec.evt_mono.
    { exact (F_strerror.strerror_spec ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 F fc m e L c HA0 HE TP48 RL RC MI). }
    intros ms' (a0' & a1' & a2' & EQ & LO & HI & BY).
    exists a0', a1', a2'. split; [exact EQ|]. split.
    -  
      split; [| split; [split; [exact FRM | exact BRK] | split; [exact ND | exact IDS]]].
      split; [exact MI|]. split; [exact STK|]. split; [exact RA|]. split; [exact RH|]. split; [exact LR|].
      split.
      { refine (GzCallConcP.gzc_rpres_stk _ lo _ _ _ _ AT _ (Frame.wmono_refl _ _) _).
        - intros k Hk. destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k RH Hk) as (_ & _ & H). exact H.
        - intros x _. reflexivity. }
      split; [exact SC|]. split; [exact (proj1 ERR)|]. split; [exact SCH|].
      intros k Hk. left. exact Hk.
    -  
      pose proof (strerror_m_len e) as LEN. pose proof (RoLitP.strerror_m_bytes e) as CH.
      unfold GzStrErrCalleeS.ro_cstr.
      split; [lia|]. split; [lia|]. split; [unfold GzStateP.zbytes; exact BY|]. split; [exact CH|].
      split; [exact LEN|]. split; [intros x Hx; apply RoLitP.errmsgstr_ro; lia|].
      set (A := bv_unsigned a0' + Z.of_nat (length (StrError.strerror_m e)) + 1).
      exists (map (fun i => match seg_rom DPSImg.psegsS (Z_to_bv 64 (A + Z.of_nat i)) with
                            | Some b => b | None => Z_to_bv 8 0 end) (seq 0 7)).
      rewrite length_map, length_seq. split.
      + unfold Mem.bytes_at. rewrite length_map, length_seq.
        split; [lia|]. split; [lia|].
        intros i Hi. rewrite nth_error_map, (nth_error_seq0 7 i Hi). cbn [option_map].
        assert (RX : AddrPS.d_errmsgstr <= A + Z.of_nat i < AddrPS.d_errmsgstr + AddrPS.dz_errmsgstr + 7) by lia.
        destruct (errmsgstr_rom _ RX) as (b & Hb).
        rewrite (RoLitP.ro_mrd_romP m _ MI (RoLitP.errmsgstr_ro _ RX)).
        unfold Mem.wa. rewrite Hb. reflexivity.
      + pose proof (Z.mod_pos_bound (- A) 8 ltac:(lia)). lia.
  Qed.
End StrErrP.

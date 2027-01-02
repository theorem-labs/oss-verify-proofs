(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError GzStrErrCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS DUSImg StrErrorStmtSU F_strerror RoLitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU.
Import ListNotations.
Open Scope Z_scope.

 
Lemma image_bytes_lenU : forall n A bs, image_bytes DUSImg.psegsUS A n = Some bs -> length bs = n.
Proof.
  induction n as [|n IH]; intros A bs H; cbn [image_bytes] in H; [injection H as <-; reflexivity|].
  destruct (seg_rom DUSImg.psegsUS (wa A)) as [b|]; [| discriminate H].
  destruct (image_bytes DUSImg.psegsUS (A + 1) n) as [bs'|] eqn:E; [| discriminate H].
  injection H as <-. cbn [length]. f_equal. exact (IH _ _ E).
Qed.

Lemma image_bytes_atU : forall n A bs i, image_bytes DUSImg.psegsUS A n = Some bs -> (i < n)%nat ->
  seg_rom DUSImg.psegsUS (Z_to_bv 64 (A + Z.of_nat i)) = nth_error bs i.
Proof.
  induction n as [|n IH]; intros A bs i H Hi; [lia|]. cbn [image_bytes] in H.
  destruct (seg_rom DUSImg.psegsUS (wa A)) as [b|] eqn:Eb; [| discriminate H].
  destruct (image_bytes DUSImg.psegsUS (A + 1) n) as [bs'|] eqn:E; [| discriminate H].
  injection H as <-. destruct i as [|i].
  - cbn [nth_error]. replace (A + Z.of_nat 0) with A by lia. exact Eb.
  - cbn [nth_error]. replace (A + Z.of_nat (S i)) with (A + 1 + Z.of_nat i) by lia. apply IH; [exact E | lia].
Qed.

 
Lemma errmsgstr_bytes_someU :
  match image_bytes DUSImg.psegsUS AddrUS.d_errmsgstr (Z.to_nat (AddrUS.dz_errmsgstr + 7)) with
  | Some _ => true | None => false end = true.
Proof. vm_compute. reflexivity. Qed.

Lemma errmsgstr_romU : forall x, AddrUS.d_errmsgstr <= x < AddrUS.d_errmsgstr + AddrUS.dz_errmsgstr + 7 ->
  exists b, seg_rom DUSImg.psegsUS (Z_to_bv 64 x) = Some b.
Proof.
  pose proof errmsgstr_bytes_someU as HS.
  destruct (image_bytes DUSImg.psegsUS AddrUS.d_errmsgstr (Z.to_nat (AddrUS.dz_errmsgstr + 7))) as [TB|] eqn:E;
    [clear HS | discriminate HS].
  intros x Hx.
  assert (Hi : (Z.to_nat (x - AddrUS.d_errmsgstr) < Z.to_nat (AddrUS.dz_errmsgstr + 7))%nat) by lia.
  pose proof (image_bytes_atU _ _ _ _ E Hi) as H. rewrite Z2Nat.id in H by lia.
  replace (AddrUS.d_errmsgstr + (x - AddrUS.d_errmsgstr)) with x in H by lia.
  pose proof (image_bytes_lenU _ _ _ E) as L.
  destruct (nth_error TB (Z.to_nat (x - AddrUS.d_errmsgstr))) as [b|] eqn:N.
  - exists b. exact H.
  - apply nth_error_None in N. lia.
Qed.

 
Lemma strerror_m_lenU : forall e, Z.of_nat (length (StrError.strerror_m e)) <= 40.
Proof.
  assert (H : forallb (fun s => Nat.leb (length (StrError.bytes_of_string s)) 40) StrError.errmsg_strings = true)
    by (vm_compute; reflexivity).
  intros e. unfold StrError.strerror_m. rewrite forallb_forall in H.
  destruct (Nat.lt_ge_cases (Z.to_nat (StrError.strerror_idx e)) (length StrError.errmsg_strings)) as [LT|GE].
  - pose proof (H _ (nth_In _ String.EmptyString LT)) as H1. apply Nat.leb_le in H1. lia.
  - rewrite nth_overflow by exact GE. simpl. lia.
Qed.

Lemma nth_error_seq0U : forall n i, (i < n)%nat -> nth_error (seq 0 n) i = Some i.
Proof.
  intros n i Hi. rewrite (nth_error_nth' _ 0%nat) by (rewrite length_seq; exact Hi).
  rewrite seq_nth by exact Hi. reflexivity.
Qed.

 
Section StrErrU.
  Context {rc : runConstT}.

  Theorem strerror_gz_spec_S_U :
    GzStrErrCalleeS.strerror_gz_spec_S_stmt GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
      GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U AddrUS.f_strerror.
  Proof using.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL e lo B HA0 HE (DP & XP).
    destruct DP as (RH & LR & ND & RA & SPB & SYS & ERR & SCH & AT & BRK).
    destruct XP as (TP & SPA & RAA & FRM & B47 & PRE & LOC & S32 & AN & ANT & CFG & IDS).
    destruct LOC as (TP48 & L & c & RL & RC & _).
    destruct SYS as (SC & STK & LOD & MI & _).
    eapply Exec.evt_mono.
    { exact (F_strerror.strerrorSU_spec ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
               s11 t3 t4 t5 t6 F fc m e L c HA0 HE TP48 RL RC MI). }
    intros ms' (a0' & a1' & a2' & EQ & LO & HI & BY).
    exists a0', a1', a2'. split; [exact EQ|]. split.
    -  
      split; [| split; [split; [exact FRM | exact BRK] | split; [exact ND | exact IDS]]].
      split; [exact MI|]. split; [exact STK|]. split; [exact RA|]. split; [exact RH|]. split; [exact LR|].
      split.
      { refine (GzCallConcU.gzc_rpres_stkU _ lo _ _ _ _ AT _ (Frame.wmono_refl _ _) _).
        - intros k Hk. destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k RH Hk) as (_ & _ & H). exact H.
        - intros x _. reflexivity. }
      split; [exact SC|]. split; [exact (proj1 ERR)|]. split; [exact SCH|].
      intros k Hk. left. exact Hk.
    -  
      pose proof (strerror_m_lenU e) as LEN. pose proof (RoLitU.strerror_m_bytes e) as CH.
      unfold GzStrErrCalleeS.ro_cstr.
      split; [lia|]. split; [lia|]. split; [unfold GzStateP.zbytes; exact BY|]. split; [exact CH|].
      split; [exact LEN|]. split; [intros x Hx; apply RoLitU.errmsgstr_ro; lia|].
      set (A := bv_unsigned a0' + Z.of_nat (length (StrError.strerror_m e)) + 1).
      exists (map (fun i => match seg_rom DUSImg.psegsUS (Z_to_bv 64 (A + Z.of_nat i)) with
                            | Some b => b | None => Z_to_bv 8 0 end) (seq 0 7)).
      rewrite length_map, length_seq. split.
      + unfold Mem.bytes_at. rewrite length_map, length_seq.
        split; [lia|]. split; [lia|].
        intros i Hi. rewrite nth_error_map, (nth_error_seq0U 7 i Hi). cbn [option_map].
        assert (RX : AddrUS.d_errmsgstr <= A + Z.of_nat i < AddrUS.d_errmsgstr + AddrUS.dz_errmsgstr + 7) by lia.
        destruct (errmsgstr_romU _ RX) as (b & Hb).
        rewrite (RoLitU.ro_mrd_romU m _ MI (RoLitU.errmsgstr_ro _ RX)).
        unfold Mem.wa. rewrite Hb. reflexivity.
      + pose proof (Z.mod_pos_bound (- A) 8 ltac:(lia)). lia.
  Qed.
End StrErrU.

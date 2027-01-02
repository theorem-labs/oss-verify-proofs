(* SPDX-License-Identifier: MIT *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Command Require Reader.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import KitA ImplMA GzContractsA WalkA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require Import HarnessA HarnessProP HarnessDefsP HarnessLoopP HarnessAfterP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section LoopX.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable hops : h_ops (@M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable cl_push : Cl -> Z * nat -> Cl.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable cr_of : gz_fn -> Z.
(** The open handle's potential (HarnessDefsP's [hpot]). *)
Variable hpot : option (gzst ptr DS IS) -> Z.
Hypothesis GBIND : forall A B (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Hypothesis Hlaws : env_laws asegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law asegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law asegs addr zri iblocks.
Hypothesis Hpush : cl_push_laws addr env frame client cl_live cl_frames cl_push.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation hworldA_j :=
  (hworldA_j addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).

(** The loop's exit: [epi_stmtA_j]'s premises for the handle and stop flag [y], with the model predicate dropped. *)
Definition exitA (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word) (sp1 f : Z) (vsh : list byte)
    (y : option G * bool) (s : St) (cf : config) : Prop :=
  exists (i : nat) (fs : list gz_fn) (m : mem) (Σ : rts RT) (file dp : Z) (rest : list Z) (j80 : list byte)
         (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32),
    hworldA_j (CB 8 j80) i fs c s0st m00 Σ0 lo usp tp
      (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) sp1 f vsh s m Σ (fst y) file dp rest
    /\ frm0 fc /\ gz_room (fst y) 0 /\ (i <= 2)%nat
    /\ ASTA RT Σ (fun _ => True)
         (eq (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                      s2v (wz (f ≫ 3 + 2147450880)) s4v s5v s6v s7v s8v (wz (if snd y then -1 else 0)) (wz file)
                      (wz 2147450880) t3 t4 t5 t6)
                 F (wz loopP_exit) fc None m (seg_rom asegs))) cf.

Lemma exitA_intro : forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (gp tp : word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (fx : option G) (file dp : Z)
    (rest : list Z) (stop : bool) (j80 : list byte) (ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s4v s5v s6v s7v s8v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (cf : config),
  hworldA_j (CB 8 j80) i fs c s0st m00 Σ0 lo usp tp
    (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) sp1 f vsh s m Σ fx file dp rest ->
  frm0 fc -> gz_room fx 0 -> (i <= 2)%nat ->
  ASTA RT Σ (fun _ => True)
    (eq (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                 s2v (wz (f ≫ 3 + 2147450880)) s4v s5v s6v s7v s8v (wz (if stop then -1 else 0)) (wz file)
                 (wz 2147450880) t3 t4 t5 t6)
            F (wz loopP_exit) fc None m (seg_rom asegs))) cf ->
  exitA c s0st m00 Σ0 lo usp gp tp ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o sp1 f vsh (fx, stop) s cf.
Proof.
  intros until cf. intros HW FRM ROOM HI HA.
  exists i, fs, m, Σ, file, dp, rest, j80, ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s2v, (wz 0), s4v, s5v, s6v,
    s7v, s8v, t3, t4, t5, t6, F, fc.
  split; [exact HW|]. split; [exact FRM|]. split; [exact ROOM|]. split; [exact HI| exact HA].
Qed.

Hypothesis CASES : forall cs, 0 <= cs < 26 ->
  case_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
    cl_push RT nstep cr_of hpot cs.

(** [lh0A] to the exit. *)
Lemma lh0X : forall (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word) (sp1 f : Z) (vsh : list byte)
    (s : St) (m : mem) (Σ : rts RT) (r : option G) (file dp b : Z) (d' : list Z)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s7v s9v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  hworldA 1 fs c s0st m00 Σ0 lo usp tp (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) sp1 f vsh
    s m Σ r file dp (b :: d') ->
  frm0 fc -> croomP 0 r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc
    (eq (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                 s2v (wz (f ≫ 3 + 2147450880)) (wz 0) (wz (zlen (b :: d'))) (wz JT_P) s7v (wz dp) s9v (wz file)
                 (wz 2147450880) t3 t4 t5 t6)
            F (wz loopP_head) fc None m (seg_rom asegs))) cf ->
  implMA asegs node nstep obsF (run_ops_p gops hops gfuel r (ops_kP 0 (b :: d'))) s
    (exitA c s0st m00 Σ0 lo usp gp tp ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o sp1 f vsh) cf.
Proof.
  intros until cf. intros HW FRM ROOM FDO MST HA.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & _ & DATA & DRNG & ACC & _ & DPOS & DLO & DLEN & _ & _ & _ & LOU & UT
                    & _ & _ & _ & _ & _ & MI & _).
  destruct (Command.Reader.checked CASES (seg_rom asegs) m dp b d' DATA DRNG SHB ACC)
    as (Selected & BR & BY & bsh & SHB0 & SHOK).
  assert (ZL : 1 <= zlen (b :: d')) by (rewrite zlen_consP; unfold zlen; lia).
  unfold FUZZ_STACK_GZ, USTACK_TOP in LOU, UT.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
  { intros ms <-. apply (hwp_disp usp sp1 dp b 0 d' bsh); try assumption; lia. }
  intros c1 Hc1. destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (a0' & a1' & a2' & ->) & Hc1'). clear Hc1.
  rewrite ops_kP0_cons. cbn [run_ops_p].
  eapply (igbA gops nstep Hnobs GBIND).
  { eapply (Selected 0%nat fs c s0st m00 Σ0 lo usp gp tp _ sp1 f vsh s m Σ
              r file dp b d') with (PMc := pin PMc (cfg_model cf)) (cf := c1).
    - lia.
    - reflexivity.
    - exact HW.
    - exact FRM.
    - exact ROOM.
    - exact (pin_fdfs_only PMc _ FDO).
    - exact (pin_mat_stable PMc _ MST).
    - exact Hc1'. }
  intros [f' stop] s' cf' J.
  destruct J as (file' & Σ' & ra' & t0' & t1' & t2' & a0'' & a1'' & a2'' & a3' & a4' & a5' & a6' & a7' & s2' & s3' & s4'
                 & s5' & s6' & s7' & s8' & s9' & t3' & t4' & t5' & t6' & F' & fc' & m' & HW' & FRM' & ROOM' & HA').
  cbn [fst snd] in HW', ROOM', HA'.
  pose proof (hroomP0_room f' ROOM') as ROOM0.
  destruct stop.
  - rewrite GRET. apply (implMA_retF nstep).
    eapply (exitA_intro 2%nat);
      [eapply hworldA_j_of; exact HW' | exact FRM' | exact ROOM0 | lia | exact HA'].
  - cbn [run_ops_p]. rewrite GRET.
    change (Z.of_nat 0) with 0 in HA'.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' (fun _ => True) (cfg_model cf'));
      [exact mat_stable_true| exact (asta_pin RT Σ' _ _ cf' HA')| intros ms <-; apply hwp_join0|].
    intros c2 Hc2. destruct (asta_unpin RT Σ' _ _ _ c2 Hc2) as [Hc2' _].
    apply (implMA_retF nstep).
    eapply (exitA_intro 2%nat);
      [eapply hworldA_j_of; exact HW' | exact FRM' | exact ROOM0 | lia | exact Hc2'].
Qed.

(** [lh1A] to the exit. *)
Lemma lh1X : forall (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word) (sp1 f : Z) (vsh : list byte)
    (s : St) (m : mem) (Σ : rts RT) (r : option G) (file dp b : Z) (d' : list Z)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s7v s9v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  hworldA 0 fs c s0st m00 Σ0 lo usp tp (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) sp1 f vsh
    s m Σ r file dp (b :: d') ->
  frm0 fc -> hroomP 2 r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc
    (eq (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                 s2v (wz (f ≫ 3 + 2147450880)) (wz 1) (wz (zlen (b :: d'))) (wz JT_P) s7v (wz dp) s9v (wz file)
                 (wz 2147450880) t3 t4 t5 t6)
            F (wz loopP_head) fc None m (seg_rom asegs))) cf ->
  implMA asegs node nstep obsF (run_ops_p gops hops gfuel r (ops_kP 1 (b :: d'))) s
    (exitA c s0st m00 Σ0 lo usp gp tp ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o sp1 f vsh) cf.
Proof.
  intros until cf. intros HW FRM ROOM FDO MST HA.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & _ & DATA & DRNG & ACC & _ & DPOS & DLO & DLEN & _ & _ & _ & LOU & UT
                    & _ & _ & _ & _ & _ & MI & _).
  destruct (Command.Reader.checked CASES (seg_rom asegs) m dp b d' DATA DRNG SHB ACC)
    as (Selected & BR & BY & bsh & SHB0 & SHOK).
  assert (ZL : 1 <= zlen (b :: d')) by (rewrite zlen_consP; unfold zlen; lia).
  unfold FUZZ_STACK_GZ, USTACK_TOP in LOU, UT.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
  { intros ms <-. apply (hwp_disp usp sp1 dp b 1 d' bsh); try assumption; lia. }
  intros c1 Hc1. destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (a0' & a1' & a2' & ->) & Hc1'). clear Hc1.
  rewrite ops_kP1_cons. cbn [run_ops_p].
  eapply (igbA gops nstep Hnobs GBIND).
  { eapply (Selected 1%nat fs c s0st m00 Σ0 lo usp gp tp _ sp1 f vsh s m Σ
              r file dp b d') with (PMc := pin PMc (cfg_model cf)) (cf := c1).
    - lia.
    - reflexivity.
    - exact HW.
    - exact FRM.
    - exact (croomP_of_hroomP 1 r ROOM ltac:(lia)).
    - exact (pin_fdfs_only PMc _ FDO).
    - exact (pin_mat_stable PMc _ MST).
    - exact Hc1'. }
  intros [f' stop] s' cf' J.
  destruct J as (file' & Σ' & ra' & t0' & t1' & t2' & a0'' & a1'' & a2'' & a3' & a4' & a5' & a6' & a7' & s2' & s3' & s4'
                 & s5' & s6' & s7' & s8' & s9' & t3' & t4' & t5' & t6' & F' & fc' & m' & HW' & FRM' & ROOM' & HA').
  cbn [fst snd] in HW', ROOM', HA'.
  assert (ROOM0 : gz_room f' 0).
  { destruct ROOM' as [U _]. intros g Hg. specialize (U g Hg).
    assert (E : Z.of_nat 1 * 2 ^ 61 = 2305843009213693952) by reflexivity. lia. }
  destruct stop.
  - rewrite GRET. apply (implMA_retF nstep).
    eapply (exitA_intro 1%nat);
      [eapply hworldA_j_of; exact HW' | exact FRM' | exact ROOM0 | lia | exact HA'].
  - set (rest' := snd (dec_op_body (b mod 26) d')) in *. clearbody rest'.
    set (dp' := dp + zlen (b :: d') - zlen rest') in *. clearbody dp'.
    pose proof HW' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DPOS' & DLO' & DLEN' & _ & _ & _ & LOU' & UT'
                       & _).
    unfold FUZZ_STACK_GZ, USTACK_TOP in LOU', UT'.
    change (Z.of_nat 1) with 1 in HA'.
    destruct rest' as [|b2 d2].
    + cbn [ops_kP dec_op run_ops_p]. rewrite GRET.
      change (zlen (@nil Z)) with 0 in HA', DLO'.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' (fun _ => True) (cfg_model cf'));
        [exact mat_stable_true| exact (asta_pin RT Σ' _ _ cf' HA')| intros ms <-; apply hwp_join1e; lia|].
      intros c2 Hc2. destruct (asta_unpin RT Σ' _ _ _ c2 Hc2) as [Hc2' _].
      apply (implMA_retF nstep).
      eapply (exitA_intro 1%nat);
        [eapply hworldA_j_of; exact HW' | exact FRM' | exact ROOM0 | lia | exact Hc2'].
    + assert (ZL2 : 1 <= zlen (b2 :: d2)) by (rewrite zlen_consP; unfold zlen; lia).
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' (fun _ => True) (cfg_model cf'));
        [exact mat_stable_true| exact (asta_pin RT Σ' _ _ cf' HA')| intros ms <-; apply hwp_join1; lia|].
      intros c2 Hc2. destruct (asta_unpin RT Σ' _ _ _ c2 Hc2) as [Hc2' _].
      eapply (lh0X _ c s0st m00 Σ0 lo usp gp tp ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o sp1 f vsh
                s' m' Σ' f' file' dp' b2 d2)
        with (PMc := fun _ => True) (cf := c2);
        [exact HW' | exact FRM' | exact (croomP_of_hroomP 0 f' ROOM' ltac:(lia)) | exact fdfs_only_true
        | exact mat_stable_true | exact Hc2'].
Qed.

(** [afterA] to the exit: gzopen's return, the handle kept in s10, then the loop's first iteration (the shadow base
    stored), or the exit for an input with no operation byte. *)
Lemma afterX : forall (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word) (sp1 f : Z) (vsh : list byte)
    (s : St) (m : mem) (Σ : rts RT) (r : option G) (file dp msz : Z) (rest : list Z) (j80 : list byte)
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  hworldA_j (CB 8 j80) 0 fs c s0st m00 Σ0 lo usp tp (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o)
    sp1 f vsh s m Σ r file dp rest ->
  frm0 fc -> open_ok r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc
    (eq (MS (mkR ra (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) a1 a2 a3 a4 a5 a6 a7
                 (wz (msz - 1)) (wz (f ≫ 3 + 2147450880)) (wz sp1) (wz (zlen rest)) (wz msz) (wz (sp1 + -64)) (wz dp)
                 (wz (f + 32)) s10 (wz 2147450880) t3 t4 t5 t6)
            F (wz HW_RA_GO) fc None m (seg_rom asegs))) cf ->
  implMA asegs node nstep obsF (run_ops_p gops hops gfuel r (ops_kP 1 rest)) s
    (exitA c s0st m00 Σ0 lo usp gp tp ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o sp1 f vsh) cf.
Proof.
  intros until cf. intros HW FRM OPEN FDO MST HA.
  pose proof OPEN as [_ USED].
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & ((j0 & j1 & j2 & FR) & REST) & _ & _ & _ & _ & _ & _ & DLEN
                    & HSP & S32 & _ & LOU & UT & _ & _ & _ & _ & ARTm & MI & _ & _ & SP0 & _ & _ & _ & BSP & _).
  pose proof (af_sp0_win RT AF Σ m ARTm) as SPW.
  assert (SPB : usp - 272 <= sp1 <= usp - 256) by (destruct HSP; lia).
  assert (LOU' : lo + 262144 <= usp) by exact LOU.
  assert (UT' : usp + 16 <= 140737488355328) by exact UT.
  assert (LOB : 0x7fff7f800000 <= lo) by (pose proof BSP as B; unfold STACK_WIN in B; lia).
  pose proof (hwa_frame1_split m sp1 (hwa_pA sp1 f j0) [CB 8 j2; CB 32 j1; C8 (wz f)] (CB 8 j80) eq_refl eq_refl FR)
    as (_ & F80 & _).
  (* gzopen's handle: position 0, no seek pending, so both rooms are whole *)
  assert (ROOM : hroomP 2 r).
  { assert (E : Z.of_nat 2 * 2 ^ 61 = POS_MAX) by reflexivity.
    split; intros g Hg; specialize (USED g Hg); unfold gz_used in USED; rewrite E; lia. }
  destruct rest as [|b d'].
  - change (zlen (@nil Z)) with 0 in HA.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
    { intros ms <-. apply (hwp_after_e usp sp1 f dp msz file ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6 F fc
                             m); lia. }
    intros c1 Hc1. destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & <- & Hc1'). clear Hc1.
    assert (ROOM0 : gz_room r 0).
    { destruct ROOM as [U _]. intros g Hg. specialize (U g Hg).
      assert (E : Z.of_nat 2 * 2 ^ 61 = 4611686018427387904) by reflexivity. lia. }
    cbn [ops_kP dec_op run_ops_p]. rewrite GRET. apply (implMA_retF nstep).
    eapply (exitA_intro 0%nat);
      [exact HW | exact FRM | exact ROOM0 | lia | exact (asta_true RT _ _ _ _ Hc1')].
  - assert (ZL : 1 <= zlen (b :: d')) by (rewrite zlen_consP; unfold zlen; lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
    { intros ms <-. apply (hwp_after usp sp1 f (zlen (b :: d')) dp msz file ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s10 t3
                             t4 t5 t6 F fc m j80); try assumption; lia. }
    intros c1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m' & a0' & -> & MU & WM & MI' & C80) & Hc1').
    clear Hc1.
    assert (HW' : hworldA 0 fs c s0st m00 Σ0 lo usp tp
                    (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) sp1 f vsh s m' Σ r file dp (b :: d')).
    { eapply hworldA_of_go; eassumption. }
    eapply (lh1X fs c s0st m00 Σ0 lo usp gp tp ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o sp1 f vsh s m' Σ r
              file dp b d')
      with (PMc := pin PMc (cfg_model cf)) (cf := c1);
      [exact HW' | exact FRM | exact ROOM | exact (pin_fdfs_only PMc _ FDO) | exact (pin_mat_stable PMc _ MST)
      | exact Hc1'].
Qed.

End LoopX.

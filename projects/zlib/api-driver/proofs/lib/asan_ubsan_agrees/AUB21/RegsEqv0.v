(*                    (ASan (A) conversions,          's plan         bridge first). The REGISTER-FORM half of the
   bridge from a harness kit's contract (evtF over a state MS (mkR ra sp .. t6) ..) to a Part D call contract (msteps
   over mkst regs ..): Lib/RegsEquiv's register-map equivalence, here
   - blind to x0 (the ISA core reads x0 through rget, which forces 0, and rset drops writes to x0; a Part D register
     map may carry anything at key 0, while mkR leaves that slot empty), and
   - EXACT on the FP register file and the other fields (Lib/RegsEquiv keeps the FP file up to equivalence only; a
     Part D post names the final state as mkst r pc m rom, whose FP file is the context's fp_regs exactly).
   Ends in mstepsF_eqv0 (a kit run from one state gives a Part D msteps run from an equivalent one) and the two state
   conversions mkst_eqv0_MS / eqv0_MS_mkst.          's AUB/StepBridge.v (evtF -> msteps on the SAME state) is the
   case of equal states. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Frame RegsEquiv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require CatSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

(* ================================================================= *)
(* Register maps equal at every register but x0                      *)
(* ================================================================= *)
Definition regs_eqv0 (R R' : bvmap 5 word) : Prop := forall r : reg, is_x0 r = false -> reg_get R r = reg_get R' r.

Lemma regs_eqv0_refl : forall R, regs_eqv0 R R.
Proof. intros R r _. reflexivity. Qed.
Lemma regs_eqv0_sym : forall R R', regs_eqv0 R R' -> regs_eqv0 R' R.
Proof. intros R R' H r Hr. symmetry. apply H. exact Hr. Qed.
Lemma regs_eqv0_trans : forall R1 R2 R3, regs_eqv0 R1 R2 -> regs_eqv0 R2 R3 -> regs_eqv0 R1 R3.
Proof. intros R1 R2 R3 H1 H2 r Hr. etransitivity; [apply H1 | apply H2]; exact Hr. Qed.

Lemma regs_eqv0_set : forall R R' (k : reg) v,
  regs_eqv0 R R' -> regs_eqv0 (bvmap_set k v R) (bvmap_set k v R').
Proof. intros R R' k v H r Hr. rewrite !reg_get_set. destruct (bv_eqb k r); [reflexivity | apply H; exact Hr]. Qed.

Lemma rget_eqv0 : forall R R' F pc fc rv, regs_eqv0 R R' ->
  forall r, rget (Core R F pc fc rv) r = rget (Core R' F pc fc rv) r.
Proof. intros R R' F pc fc rv H r. unfold rget. cbn [c_regs]. destruct (is_x0 r) eqn:E; [reflexivity | apply H; exact E]. Qed.

(* ================================================================= *)
(* Cores: integer registers up to x0, everything else exactly        *)
(* ================================================================= *)
Definition core_eqv0 (c c' : core) : Prop :=
  regs_eqv0 (c_regs c) (c_regs c') /\ c_fregs c = c_fregs c' /\
  c_pc c = c_pc c' /\ c_fcsr c = c_fcsr c' /\ c_resv c = c_resv c'.

Inductive eff_eqv0 : eff -> eff -> Prop :=
| Eqv0Done : forall c c', core_eqv0 c c' -> eff_eqv0 (EDone c) (EDone c')
| Eqv0Illegal : forall c c', eff_eqv0 (EIllegal c) (EIllegal c')
| Eqv0DefIllegal : forall c c', eff_eqv0 (EDefinedIllegal c) (EDefinedIllegal c')
| Eqv0Ecall : forall c c', eff_eqv0 (EEcall c) (EEcall c')
| Eqv0Ebreak : forall c c', eff_eqv0 (EEbreak c) (EEbreak c')
| Eqv0Fault : forall c c', eff_eqv0 (EFault c) (EFault c')
| Eqv0Load : forall n a k k', (forall v, eff_eqv0 (k v) (k' v)) -> eff_eqv0 (ELoad n a k) (ELoad n a k')
| Eqv0Store : forall n a v k k', eff_eqv0 k k' -> eff_eqv0 (EStore n a v k) (EStore n a v k').

Lemma core_eqv0_mk : forall R R' F pc fc rv, regs_eqv0 R R' -> core_eqv0 (Core R F pc fc rv) (Core R' F pc fc rv).
Proof. intros. repeat split; assumption. Qed.

Local Ltac core_tac0 :=
  unfold core_eqv0, rset, fset, with_regs, with_fregs, with_pc, with_fcsr, with_resv,
         accrue, fwrite, inval_resv in *; simpl in *.

Lemma core_eqv0_rset : forall r v c c', core_eqv0 c c' -> core_eqv0 (rset r v c) (rset r v c').
Proof.
  intros r v [R F p f s] [R' F' p' f' s'] H. core_tac0. destruct H as (HR & -> & -> & -> & ->).
  destruct (is_x0 r); simpl; repeat split; auto using regs_eqv0_set.
Qed.
Lemma core_eqv0_fset : forall r v c c', core_eqv0 c c' -> core_eqv0 (fset r v c) (fset r v c').
Proof.
  intros r v [R F p f s] [R' F' p' f' s'] H. core_tac0. destruct H as (HR & -> & -> & -> & ->).
  repeat split; auto.
Qed.
Lemma core_eqv0_with_pc : forall v c c', core_eqv0 c c' -> core_eqv0 (with_pc v c) (with_pc v c').
Proof. intros v [R F p f s] [R' F' p' f' s'] H. core_tac0. destruct H as (HR & -> & -> & -> & ->). repeat split; auto. Qed.
Lemma core_eqv0_with_fcsr : forall v c c', core_eqv0 c c' -> core_eqv0 (with_fcsr v c) (with_fcsr v c').
Proof. intros v [R F p f s] [R' F' p' f' s'] H. core_tac0. destruct H as (HR & -> & -> & -> & ->). repeat split; auto. Qed.
Lemma core_eqv0_with_resv : forall v c c', core_eqv0 c c' -> core_eqv0 (with_resv v c) (with_resv v c').
Proof. intros v [R F p f s] [R' F' p' f' s'] H. core_tac0. destruct H as (HR & -> & -> & -> & ->). repeat split; auto. Qed.
Lemma core_eqv0_accrue : forall fl c c', core_eqv0 c c' -> core_eqv0 (accrue fl c) (accrue fl c').
Proof. intros fl [R F p f s] [R' F' p' f' s'] H. core_tac0. destruct H as (HR & -> & -> & -> & ->). repeat split; auto. Qed.
Lemma core_eqv0_fwrite : forall fmt r v c c', core_eqv0 c c' -> core_eqv0 (fwrite fmt r v c) (fwrite fmt r v c').
Proof. intros fmt r v c c' H. destruct fmt; apply core_eqv0_fset; exact H. Qed.
Lemma core_eqv0_inval_resv : forall a c c', core_eqv0 c c' -> core_eqv0 (inval_resv a c) (inval_resv a c').
Proof.
  intros a [R F p f s] [R' F' p' f' s'] H. core_tac0. destruct H as (HR & -> & -> & -> & ->).
  destruct s' as [r|]; [destruct (Z.eqb _ _)|]; simpl; repeat split; auto.
Qed.
Lemma core_eqv0_if : forall (b : bool) c1 c1' c2 c2',
  core_eqv0 c1 c1' -> core_eqv0 c2 c2' -> core_eqv0 (if b then c1 else c2) (if b then c1' else c2').
Proof. intros [] c1 c1' c2 c2' H1 H2; assumption. Qed.

Local Ltac solve_core0 HR :=
  repeat first [ apply core_eqv0_rset | apply core_eqv0_fset | apply core_eqv0_with_pc
               | apply core_eqv0_with_fcsr | apply core_eqv0_with_resv | apply core_eqv0_accrue
               | apply core_eqv0_fwrite | apply core_eqv0_inval_resv | apply core_eqv0_if
               | match goal with |- core_eqv0 (match ?X with _ => _ end) _ => destruct X end ];
  apply (core_eqv0_mk _ _ _ _ _ _ HR).

Local Ltac eqv_struct0 HR :=
  repeat first
    [ apply Eqv0Done; solve_core0 HR
    | apply Eqv0Illegal | apply Eqv0DefIllegal | apply Eqv0Ecall | apply Eqv0Ebreak | apply Eqv0Fault
    | apply Eqv0Load; intros ?
    | apply Eqv0Store
    | match goal with |- eff_eqv0 (match ?X with _ => _ end) _ => destruct X end
    | match goal with |- eff_eqv0 (match ?X with _ => _ end _) _ => destruct X end ].

(* exec with rget kept FOLDED: every integer read is `rget (Core R F ..) r`, rewritten by rget_eqv0 *)
Local Ltac unfold_exec0 :=
  cbv beta iota zeta delta [exec fget fread c_regs c_fregs c_pc c_fcsr c_resv
                            with_pc load_val store_val exec_csr resolve_rm frm_of].

Lemma exec_eqv0_core : forall R R' F pc fc rv sz i,
  regs_eqv0 R R' -> eff_eqv0 (exec sz i (Core R F pc fc rv)) (exec sz i (Core R' F pc fc rv)).
Proof.
  intros R R' F pc fc rv sz i HR. pose proof (rget_eqv0 R R' F pc fc rv HR) as HG.
  destruct i; unfold_exec0; rewrite ?HG; eqv_struct0 HR.
Qed.

(* ================================================================= *)
(* Machine states and one step                                       *)
(* ================================================================= *)
Definition ms_eqv0 (ms ms' : machine_state) : Prop :=
  regs_eqv0 (ms_regs ms) (ms_regs ms') /\ ms_fregs ms = ms_fregs ms' /\
  ms_pc_val ms = ms_pc_val ms' /\ ms_svc_pending ms = ms_svc_pending ms' /\
  ms_resv ms = ms_resv ms' /\ ms_fcsr ms = ms_fcsr ms' /\
  ms_mem ms = ms_mem ms' /\ ms_rom ms = ms_rom ms'.

Definition res_eqv0 (r r' : machine_result (access_report machine_state)) : Prop :=
  match r, r' with
  | MachineOk a, MachineOk b => ms_eqv0 (access_value _ a) (access_value _ b) /\ accessed_ranges _ a = accessed_ranges _ b
  | MachineFault, MachineFault => True
  | MachineUnmodeled, MachineUnmodeled => True
  | _, _ => False
  end.

Section WithSegs.
Variable segs : list Segment.

Lemma interp_eff_accesses_eqv0 : forall t t', eff_eqv0 t t' -> forall m,
  match interp_eff_accesses segs t m, interp_eff_accesses segs t' m with
  | MachineOk r, MachineOk r' =>
      core_eqv0 (fst (access_value _ r)) (fst (access_value _ r')) /\ snd (access_value _ r) = snd (access_value _ r')
      /\ accessed_ranges _ r = accessed_ranges _ r'
  | MachineFault, MachineFault => True
  | MachineUnmodeled, MachineUnmodeled => True
  | _, _ => False
  end.
Proof.
  intros t t' H. induction H; intros m; cbn [interp_eff_accesses access_value accessed_ranges fst snd]; auto.
  - destruct (ov_read_bytes segs m a (width_bytes n)) as [bs|];
      [|destruct (range_meets_vvar segs a (width_bytes n)); exact I].
    specialize (H0 (bv_extract 0 n (le_bytes_to_word bs)) m).
    destruct (interp_eff_accesses segs (k _) m) as [r| |]; destruct (interp_eff_accesses segs (k' _) m) as [r'| |];
      cbn [access_value accessed_ranges] in *; try exact H0; try contradiction.
    destruct H0 as (H1 & H2 & H3). rewrite H3. auto.
  - destruct (store_ok segs m a (width_bytes n)); [|exact I].
    specialize (IHeff_eqv0 (write_to_mem m a (Z_to_le_bytes (width_bytes n) (bv_unsigned v)))).
    destruct (interp_eff_accesses segs k _) as [r| |]; destruct (interp_eff_accesses segs k' _) as [r'| |];
      cbn [access_value accessed_ranges] in *; try exact IHeff_eqv0; try contradiction.
    destruct IHeff_eqv0 as (H1 & H2 & H3). rewrite H3. auto.
Qed.

Lemma ms_reg_eqv0 : forall ms ms' r, ms_eqv0 ms ms' -> ms_reg ms r = ms_reg ms' r.
Proof.
  intros ms ms' r (HR & _). unfold ms_reg. destruct (bv_eqb r 0) eqn:E; [reflexivity|].
  apply HR. unfold is_x0. exact E.
Qed.

Lemma decode_exec_accesses_eqv0 : forall ms ms' w, ms_eqv0 ms ms' ->
  res_eqv0 (decode_exec_accesses segs ms w) (decode_exec_accesses segs ms' w).
Proof.
  intros ms ms' w Heqv. pose proof (ms_reg_eqv0 ms ms' 17 Heqv) as H17.
  destruct ms as [R F pc svc rv fc m ro], ms' as [R' F' pc' svc' rv' fc' m' ro'].
  destruct Heqv as (HR & HF & Hpc & Hsvc & Hrv & Hfc & Hm & Hro); simpl in *; subst.
  unfold decode_exec_accesses. destruct (is_ecall w).
  - simpl. rewrite H17. repeat split; first [assumption | reflexivity].
  - destruct (decode_any w) as [[i isz]|]; [| destruct (is_defined_illegal w); exact I]. simpl.
    pose proof (interp_eff_accesses_eqv0 _ _ (exec_eqv0_core R R' F' pc' fc' rv' (Z_to_bv 64 isz) i HR) m') as K.
    destruct (interp_eff_accesses segs (exec _ i (Core R F' pc' fc' rv')) m') as [[[c m1] acc]| |];
    destruct (interp_eff_accesses segs (exec _ i (Core R' F' pc' fc' rv')) m') as [[[c' m1'] acc']| |];
    simpl in *; try exact K; try contradiction.
    destruct K as ((H1 & H2 & H3 & H4 & H5) & -> & ->). repeat split; simpl; auto.
Qed.

Lemma step_accesses_eqv0 : forall ms ms', ms_eqv0 ms ms' ->
  res_eqv0 (RiscvSemantics.step_accesses segs ms) (RiscvSemantics.step_accesses segs ms').
Proof.
  intros ms ms' Heqv. pose proof Heqv as (_ & _ & Hpc & _ & _ & _ & Hm & _).
  unfold RiscvSemantics.step_accesses, ms_pc. rewrite <- Hpc, <- Hm.
  destruct (fetch_word segs (ms_pc_val ms)); [apply decode_exec_accesses_eqv0; exact Heqv|].
  destruct (fetch_word_ov segs (ms_mem ms) (ms_pc_val ms)); [apply decode_exec_accesses_eqv0; exact Heqv|].
  destruct (fetch_tail_any segs (ms_mem ms) (ms_pc_val ms)); [apply decode_exec_accesses_eqv0; exact Heqv|].
  (*            (e8396b0b): fetch_failure is now one test (vdso_text_at): split every test it holds *)
  unfold fetch_failure. repeat match goal with |- context [if ?b then _ else _] => destruct b end; exact I.
Qed.

(* ================================================================= *)
(* Runs: a kit run (mstepsF) from ms1 gives a Part D run (msteps) from any ms2 equivalent to it *)
(* ================================================================= *)
Lemma mstepsF_eqv0 : forall RNG ms1 ms1', mstepsF segs RNG ms1 ms1' ->
  forall ms2, ms_eqv0 ms1 ms2 -> exists ms2', CatSim.msteps segs ms2 ms2' /\ ms_eqv0 ms1' ms2'.
Proof.
  intros RNG ms1 ms1' H. induction H as [x0 | x x1 x2 [Hsvc (accs & Hst & _)] _ IH]; intros y E.
  - exists y. split; [constructor | exact E].
  - pose proof (step_accesses_eqv0 x y E) as K. rewrite Hst in K.
    destruct (RiscvSemantics.step_accesses segs y) as [b| |] eqn:Hst'; cbn [res_eqv0] in K; try contradiction.
    destruct K as [K _]. cbn [access_value] in K.
    destruct (IH (access_value _ b) K) as (y2 & R & E2).
    exists y2. split; [|exact E2].
    pose proof E as (_ & _ & _ & Hsvc' & _). rewrite Hsvc in Hsvc'.
    eapply CatSim.mst_step; [symmetry; exact Hsvc' | | exact R].
    unfold RiscvSemantics.step. rewrite Hst'. reflexivity.
Qed.

Lemma evtF_eqv0 : forall RNG (Q : machine_state -> Prop) ms1 ms2, evtF segs RNG Q ms1 -> ms_eqv0 ms1 ms2 ->
  exists ms1' ms2', Q ms1' /\ CatSim.msteps segs ms2 ms2' /\ ms_eqv0 ms1' ms2'.
Proof.
  intros RNG Q ms1 ms2 (ms1' & H & HQ) E. destruct (mstepsF_eqv0 RNG ms1 ms1' H ms2 E) as (ms2' & R & E2).
  exists ms1', ms2'. split; [exact HQ | split; [exact R | exact E2]].
Qed.
End WithSegs.

(* ================================================================= *)
(* The two state forms                                               *)
(* ================================================================= *)
(* a Part D state is equivalent to the kit's MS (mkR ..) of its own register values *)
Definition all_regs0 : list reg :=
  [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

Lemma reg_enum0_nat : forall k : nat, (k < 32)%nat -> In (Z_to_bv 5 (Z.of_nat k)) all_regs0.
Proof.
  intros k Hk. unfold all_regs0.
  do 32 (destruct k as [|k];
    [ cbn [In]; repeat first [ left; apply bv_eq; vm_compute; reflexivity | right ] | ]).
  lia.
Qed.

Lemma reg_enum0 : forall r : reg, In r all_regs0.
Proof.
  intros r. rewrite <- (stdpp.bitvector.definitions.Z_to_bv_bv_unsigned 5 r).   (* Lib.MState shadows the name *)
  pose proof (bv_unsigned_in_range 5 r) as Hr. change (bv_modulus 5) with 32%Z in Hr.
  rewrite <- (Z2Nat.id (bv_unsigned r)) by lia. apply reg_enum0_nat. lia.
Qed.

Lemma mkR_regs_eqv0 : forall R,
  regs_eqv0 (mkR (reg_get R 1) (reg_get R 2) (reg_get R 3) (reg_get R 4) (reg_get R 5) (reg_get R 6) (reg_get R 7)
                 (reg_get R 8) (reg_get R 9) (reg_get R 10) (reg_get R 11) (reg_get R 12) (reg_get R 13) (reg_get R 14)
                 (reg_get R 15) (reg_get R 16) (reg_get R 17) (reg_get R 18) (reg_get R 19) (reg_get R 20) (reg_get R 21)
                 (reg_get R 22) (reg_get R 23) (reg_get R 24) (reg_get R 25) (reg_get R 26) (reg_get R 27) (reg_get R 28)
                 (reg_get R 29) (reg_get R 30) (reg_get R 31)) R.
Proof.
  intros R r Hr. pose proof (reg_enum0 r) as HI. unfold all_regs0 in HI. cbn [In] in HI.
  repeat (destruct HI as [<- | HI]; [first [reflexivity | exfalso; vm_compute in Hr; discriminate Hr] |]). destruct HI.
Qed.

Lemma mkst_eqv0_MS : forall (fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState) R pc m ro,
  ms_eqv0 (MS (mkR (reg_get R 1) (reg_get R 2) (reg_get R 3) (reg_get R 4) (reg_get R 5) (reg_get R 6) (reg_get R 7)
                   (reg_get R 8) (reg_get R 9) (reg_get R 10) (reg_get R 11) (reg_get R 12) (reg_get R 13) (reg_get R 14)
                   (reg_get R 15) (reg_get R 16) (reg_get R 17) (reg_get R 18) (reg_get R 19) (reg_get R 20) (reg_get R 21)
                   (reg_get R 22) (reg_get R 23) (reg_get R 24) (reg_get R 25) (reg_get R 26) (reg_get R 27) (reg_get R 28)
                   (reg_get R 29) (reg_get R 30) (reg_get R 31))
              (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.fp_regs fx) pc
              (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.fp_csr fx) None m ro)
          (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst fx R pc m ro).
Proof. intros. split; [exact (mkR_regs_eqv0 R) | repeat split]. Qed.

(* a state equivalent to the kit's final MS (..) IS a Part D mkst state, with its own register map *)
Lemma eqv0_MS_mkst : forall (fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState) R pc m ro ms2,
  ms_eqv0 (MS R (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.fp_regs fx) pc
              (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.fp_csr fx) None m ro) ms2 ->
  ms2 = @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst fx (ms_regs ms2) pc m ro.
Proof.
  intros fx R pc m ro [R2 F2 pc2 svc2 rv2 fc2 m2 ro2] (_ & HF & Hpc & Hsvc & Hrv & Hfc & Hm & Hro).
  cbn in *. subst. reflexivity.
Qed.

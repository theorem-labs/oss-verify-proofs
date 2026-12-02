(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate MatOverlay to the zlib scripted driver library from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Lib/RegsEquiv.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Exec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section MatOverlay.
Variable segs : list Segment.
Variables lo n : Z.

 

Definition inR (a : word) : bool := (lo <=? bv_unsigned a) && (bv_unsigned a <? lo + n).

 
Definition segb (a : word) : option byte := wview segs (fun _ => None) a.

 
Definition materialize (m : word -> option byte) : word -> option byte :=
  fun a => if inR a then wview segs m a else m a.

Definition memR (m m' : word -> option byte) : Prop :=
  forall a, m' a = m a \/ (inR a = true /\ m a = None /\ m' a = segb a).

Definition memR_ms (s s' : machine_state) : Prop :=
  ms_regs s' = ms_regs s /\ ms_fregs s' = ms_fregs s /\ ms_pc_val s' = ms_pc_val s /\
  ms_svc_pending s' = ms_svc_pending s /\ ms_resv s' = ms_resv s /\ ms_fcsr s' = ms_fcsr s /\
  ms_rom s' = ms_rom s /\ memR (ms_mem s) (ms_mem s').

 
Definition RW_R : Prop := forall a, inR a = true -> forall seg,
  find_segment segs (bv_unsigned a) 1 = Some seg -> seg_writable seg = true -> seg_readable seg = true.

 
Definition X_APART : Prop := forall seg, In seg segs -> seg_executable seg = true ->
  Z.of_N (seg_base seg) + Z.of_N (seg_size seg) <= 2^64 /\
  (Z.of_N (seg_base seg) + Z.of_N (seg_size seg) <= lo \/ lo + n <= Z.of_N (seg_base seg)).

Definition MAT_OK : Prop := RW_R /\ X_APART.

Definition WR_SEGS : Prop := forall seg, In seg segs -> seg_writable seg = true -> seg_readable seg = true.

Definition res_memR (r r' : machine_result machine_state) : Prop :=
  match r, r' with
  | MachineOk s, MachineOk s' => memR_ms s s'
  | MachineFault, MachineFault => True
  | MachineUnmodeled, MachineUnmodeled => True
  | _, _ => False
  end.

 

Lemma find_segment_spec : forall sg addr k seg, find_segment sg addr k = Some seg ->
  In seg sg /\ Z.of_N (seg_base seg) <= addr /\ addr + k <= Z.of_N (seg_base seg) + Z.of_N (seg_size seg).
Proof.
  induction sg as [|s0 sg IH]; intros addr k seg H; cbn in H; [discriminate|].
  destruct (Z.leb (Z.of_N (seg_base s0)) addr && Z.leb (addr + k) (Z.of_N (seg_base s0) + Z.of_N (seg_size s0))) eqn:E.
  - inversion H; subst. apply andb_prop in E as [E1 E2]. apply Z.leb_le in E1. apply Z.leb_le in E2.
    split; [left; reflexivity|]. lia.
  - destruct (IH _ _ _ H) as (Hi & H1 & H2). split; [right; exact Hi|]. lia.
Qed.

Lemma RW_R_of_segs : WR_SEGS -> RW_R.
Proof.
  intros H a _ seg F W. destruct (find_segment_spec _ _ _ _ F) as (Hi & _ & _). exact (H seg Hi W).
Qed.

Lemma wr_segs_b_ok : forallb (fun seg => negb (seg_writable seg) || seg_readable seg) segs = true -> WR_SEGS.
Proof.
  intros H seg Hi W. rewrite forallb_forall in H. specialize (H seg Hi). rewrite W in H. exact H.
Qed.

Lemma x_apart_b_ok : forall L H, L <= lo -> lo + n <= H ->
  forallb (fun seg => negb (seg_executable seg) || ((Z.of_N (seg_base seg) + Z.of_N (seg_size seg) <=? 2^64)
             && ((Z.of_N (seg_base seg) + Z.of_N (seg_size seg) <=? L) || (H <=? Z.of_N (seg_base seg))))) segs = true ->
  X_APART.
Proof.
  intros L H HL HH C seg Hi X. rewrite forallb_forall in C. specialize (C seg Hi). rewrite X in C. cbn [negb orb] in C.
  apply andb_prop in C as [C1 C2]. apply Z.leb_le in C1. split; [exact C1|].
  apply orb_prop in C2 as [C2|C2]; apply Z.leb_le in C2; [left|right]; lia.
Qed.

 

Lemma wview_none : forall m a, m a = None -> wview segs m a = segb a.
Proof. intros m a H. unfold segb, wview. rewrite H. reflexivity. Qed.

Lemma materialize_memR : forall m, memR m (materialize m).
Proof.
  intros m a. unfold materialize. destruct (inR a) eqn:E; [|left; reflexivity].
  destruct (m a) as [b|] eqn:Hm.
  - left. unfold wview. rewrite Hm. reflexivity.
  - right. split; [reflexivity|]. split; [reflexivity|]. apply wview_none. exact Hm.
Qed.

Lemma materialize_val : forall m a, inR a = true -> m a = None -> materialize m a = segb a.
Proof. intros m a E H. unfold materialize. rewrite E. apply wview_none. exact H. Qed.

Lemma materialize_out : forall m a, inR a = false -> materialize m a = m a.
Proof. intros m a E. unfold materialize. rewrite E. reflexivity. Qed.

Lemma materialize_mapped : forall m a, inR a = true -> wview segs m a <> None -> materialize m a <> None.
Proof. intros m a E H. unfold materialize. rewrite E. exact H. Qed.

Lemma mem_inv_materialize : forall m, mem_inv segs m -> mem_inv segs (materialize m).
Proof.
  intros m H a b E. unfold materialize in E. destruct (inR a); [|exact (H a b E)].
  unfold wview in E. destruct (m a) as [b'|] eqn:Hm; [exact (H a b' Hm)|].
  unfold ro_addr. destruct (find_segment segs (bv_unsigned a) 1) as [seg|]; [|reflexivity].
  destruct (seg_writable seg); [reflexivity|discriminate].
Qed.

 

Lemma memR_refl : forall m, memR m m.
Proof. intros m a. left. reflexivity. Qed.

Lemma memR_ms_refl : forall s, memR_ms s s.
Proof. intros s. repeat split; try reflexivity. apply memR_refl. Qed.

Lemma wview_memR : forall m m', memR m m' -> forall a, wview segs m' a = wview segs m a.
Proof.
  intros m m' H a. destruct (H a) as [E|(_ & E1 & E2)].
  - unfold wview. rewrite E. reflexivity.
  - rewrite (wview_none m a E1). unfold wview. rewrite E2. unfold segb, wview.
    destruct (find_segment segs (bv_unsigned a) 1) as [seg|]; [|reflexivity].
    destruct (seg_writable seg); [|reflexivity].
    destruct (segment_byte_at (seg_bytes seg) (Z.to_N (bv_unsigned a - Z.of_N (seg_base seg)))); reflexivity.
Qed.

 
Definition obyte (m : word -> option byte) (a : word) : option byte :=
  match m a with
  | Some b => Some b
  | None => match memory_read segs a 1 with Some (b :: _) => Some b | _ => None end
  end.

Lemma obyte_memR : RW_R -> forall m m', memR m m' -> forall a, obyte m' a = obyte m a.
Proof.
  intros RW m m' H a. destruct (H a) as [E|(Hin & E1 & E2)].
  - unfold obyte. rewrite E. reflexivity.
  - unfold obyte. rewrite E1, E2. unfold segb, wview.
    destruct (find_segment segs (bv_unsigned a) 1) as [seg|] eqn:F; [|reflexivity].
    destruct (seg_writable seg) eqn:W; [|reflexivity].
    pose proof (RW a Hin seg F W) as Rd.
    unfold memory_read. change (Z.of_N 1) with 1. rewrite F, Rd. change (N.to_nat 1) with 1%nat.
    cbn [segment_read_bytes].
    destruct (segment_byte_at (seg_bytes seg) (Z.to_N (bv_unsigned a - Z.of_N (seg_base seg)))); reflexivity.
Qed.

Lemma mrd_obyte : forall m a, mrd segs m a = obyte m a.
Proof. intros m a. reflexivity. Qed.

Lemma mrd_memR : RW_R -> forall m m', memR m m' -> forall a, mrd segs m' a = mrd segs m a.
Proof. intros RW m m' H a. rewrite !mrd_obyte. apply obyte_memR; assumption. Qed.

Lemma ov_read_bytes_memR : RW_R -> forall m m', memR m m' ->
  forall a k, ov_read_bytes segs m' a k = ov_read_bytes segs m a k.
Proof.
  intros RW m m' H a k. revert a. induction k as [|k IH]; intros a; [reflexivity|].
  cbn [ov_read_bytes]. change (match m' a with Some b => Some b | None => match memory_read segs a 1 with
                                 Some (b :: _) => Some b | _ => None end end) with (obyte m' a).
  change (match m a with Some b => Some b | None => match memory_read segs a 1 with
            Some (b :: _) => Some b | _ => None end end) with (obyte m a).
  rewrite (obyte_memR RW m m' H a). rewrite IH. reflexivity.
Qed.

Lemma store_ok_memR : forall m m', memR m m' -> forall a k, store_ok segs m' a k = store_ok segs m a k.
Proof.
  intros m m' H a k. revert a. induction k as [|k IH]; intros a; [reflexivity|].
  cbn [store_ok]. rewrite (wview_memR m m' H a). rewrite IH. reflexivity.
Qed.

Lemma bv_succ_unsigned : forall a : word, bv_unsigned a + 1 < 2^64 -> bv_unsigned (a + 1)%bv = bv_unsigned a + 1.
Proof.
  intros a Ha. rewrite bv_add_unsigned. change (bv_unsigned (1 : word)) with 1.
  unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  pose proof (bv_unsigned_in_range 64 a) as R. unfold bv_modulus in R.
  rewrite Z.mod_small; lia.
Qed.

Lemma seg_ov_memR : forall m m', memR m m' -> forall seg k a,
  Z.of_N (seg_base seg) <= bv_unsigned a ->
  bv_unsigned a + Z.of_nat k <= Z.of_N (seg_base seg) + Z.of_N (seg_size seg) ->
  Z.of_N (seg_base seg) + Z.of_N (seg_size seg) <= 2^64 ->
  (Z.of_N (seg_base seg) + Z.of_N (seg_size seg) <= lo \/ lo + n <= Z.of_N (seg_base seg)) ->
  seg_ov_read_bytes m' seg a k = seg_ov_read_bytes m seg a k.
Proof.
  intros m m' H seg k. induction k as [|k IH]; intros a B1 B2 B3 B4; [reflexivity|].
  cbn [seg_ov_read_bytes].
  assert (E : m' a = m a).
  { destruct (H a) as [E|(Hin & _ & _)]; [exact E|]. exfalso. unfold inR in Hin.
    apply andb_prop in Hin as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia. }
  rewrite E. destruct k as [|k].
  - cbn [seg_ov_read_bytes]. reflexivity.
  - assert (U : bv_unsigned (a + 1)%bv = bv_unsigned a + 1) by (apply bv_succ_unsigned; lia).
    rewrite (IH (a + 1)%bv) by lia. reflexivity.
Qed.

Lemma code_read_ov_memR : X_APART -> forall m m', memR m m' ->
  forall a k, code_read_ov segs m' a k = code_read_ov segs m a k.
Proof.
  intros XA m m' H a k. unfold code_read_ov.
  destruct (find_segment segs (bv_unsigned a) (Z.of_N k)) as [seg|] eqn:F; [|reflexivity].
  destruct (seg_executable seg && seg_writable seg) eqn:XW; [|reflexivity].
  apply andb_prop in XW as [X _]. destruct (find_segment_spec _ _ _ _ F) as (Hi & B1 & B2).
  destruct (XA seg Hi X) as (B3 & B4).
  apply (seg_ov_memR m m' H); try assumption. rewrite N_nat_Z. exact B2.
Qed.

Lemma memR_write : forall bs m m' a, memR m m' -> memR (write_to_mem m a bs) (write_to_mem m' a bs).
Proof.
  induction bs as [|b bs IH]; intros m m' a H; [exact H|]. cbn [write_to_mem]. apply IH.
  intros x. destruct (bv_eqb x a); [left; reflexivity| exact (H x)].
Qed.

 

Lemma fetch_word_ov_memR : X_APART -> forall m m', memR m m' -> forall a,
  fetch_word_ov segs m' a = fetch_word_ov segs m a.
Proof. intros XA m m' H a. unfold fetch_word_ov. rewrite (code_read_ov_memR XA m m' H). reflexivity. Qed.

Lemma fetch_half_any_memR : X_APART -> forall m m', memR m m' -> forall a,
  fetch_half_any segs m' a = fetch_half_any segs m a.
Proof.
  intros XA m m' H a. unfold fetch_half_any, fetch_half_ov. rewrite (code_read_ov_memR XA m m' H). reflexivity.
Qed.

Lemma fetch_tail_any_memR : X_APART -> forall m m', memR m m' -> forall a,
  fetch_tail_any segs m' a = fetch_tail_any segs m a.
Proof. intros XA m m' H a. unfold fetch_tail_any. rewrite !(fetch_half_any_memR XA m m' H). reflexivity. Qed.

Lemma fetch_failure_memR : X_APART -> forall m m', memR m m' -> forall a,
  fetch_failure segs m' a = fetch_failure segs m a.
Proof. intros XA m m' H a. unfold fetch_failure. rewrite (fetch_half_any_memR XA m m' H). reflexivity. Qed.

 

Lemma interp_memR : RW_R -> forall t m m', memR m m' ->
  match interp_eff_accesses segs t m, interp_eff_accesses segs t m' with
  | MachineOk r, MachineOk r' =>
      fst (@access_value _ r') = fst (@access_value _ r) /\ memR (snd (@access_value _ r)) (snd (@access_value _ r'))
      /\ @accessed_ranges _ r' = @accessed_ranges _ r
  | MachineFault, MachineFault => True
  | MachineUnmodeled, MachineUnmodeled => True
  | _, _ => False
  end.
Proof.
  intros RW t. induction t as [c|c|c|c|c|c|nb a k IH|nb a v k IH]; intros m m' H; cbn [interp_eff_accesses];
    try exact I.
  - cbn. split; [reflexivity|]. split; [exact H|reflexivity].
  - rewrite (ov_read_bytes_memR RW m m' H a (width_bytes nb)).
    destruct (ov_read_bytes segs m a (width_bytes nb)) as [bs|].
    + match goal with |- context [interp_eff_accesses _ (k ?x) m] =>
        specialize (IH x m m' H);
        destruct (interp_eff_accesses segs (k x) m) as [r1| |];
        destruct (interp_eff_accesses segs (k x) m') as [r2| |]; try contradiction; try exact I end.
      destruct IH as (I1 & I2 & I3). cbn. split; [exact I1|]. split; [exact I2|]. rewrite I3. reflexivity.
    + destruct (range_meets_vvar segs a (width_bytes nb)); exact I.
  - rewrite (store_ok_memR m m' H a (width_bytes nb)).
    destruct (store_ok segs m a (width_bytes nb)); [|exact I].
    specialize (IH _ _ (memR_write (Z_to_le_bytes (width_bytes nb) (bv_unsigned v)) m m' a H)).
    destruct (interp_eff_accesses segs k (write_to_mem m a (Z_to_le_bytes (width_bytes nb) (bv_unsigned v))))
      as [r1| |];
    destruct (interp_eff_accesses segs k (write_to_mem m' a (Z_to_le_bytes (width_bytes nb) (bv_unsigned v))))
      as [r2| |]; try contradiction; try exact I.
    destruct IH as (I1 & I2 & I3). cbn. split; [exact I1|]. split; [exact I2|]. rewrite I3. reflexivity.
Qed.

 

Lemma decode_exec_memR : RW_R -> forall r f pc sv rs fc rom m m' w, memR m m' ->
  res_memR (decode_exec segs (Build_machine_state r f pc sv rs fc m rom) w)
           (decode_exec segs (Build_machine_state r f pc sv rs fc m' rom) w).
Proof.
  intros RW r f pc sv rs fc rom m m' w H. unfold decode_exec, drop_access_report, decode_exec_accesses.
  cbn [ms_mem ms_regs ms_fregs ms_pc_val ms_fcsr ms_resv ms_rom ms_svc_pending].
  destruct (is_ecall w).
  - cbn. repeat split; try reflexivity. exact H.
  - destruct (decode_any w) as [[i isz]|].
    + match goal with |- context [interp_eff_accesses segs ?t m] =>
        pose proof (interp_memR RW t m m' H) as IH;
        destruct (interp_eff_accesses segs t m) as [r1| |];
        destruct (interp_eff_accesses segs t m') as [r2| |]; try contradiction; try exact I end.
      destruct IH as (I1 & I2 & _). destruct (@access_value _ r1) as [c1 m1]. destruct (@access_value _ r2) as [c2 m2].
      cbn in I1, I2. subst c2. cbn. repeat split; try reflexivity. exact I2.
    + destruct (is_defined_illegal w); exact I.
Qed.

Lemma step_memR : MAT_OK -> forall s s', memR_ms s s' ->
  res_memR (RiscvSemantics.step segs s) (RiscvSemantics.step segs s').
Proof.
  intros [RW XA] s s' H.
  destruct s as [r f pc sv rs fc m rom], s' as [r' f' pc' sv' rs' fc' m' rom'].
  destruct H as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & HM). cbn in E1, E2, E3, E4, E5, E6, E7, HM. subst.
  unfold RiscvSemantics.step, step_accesses. cbn [ms_pc ms_mem ms_pc_val].
  rewrite (fetch_word_ov_memR XA m m' HM), (fetch_tail_any_memR XA m m' HM), (fetch_failure_memR XA m m' HM).
  destruct (fetch_word segs pc) as [w|].
  { exact (decode_exec_memR RW r f pc sv rs fc rom m m' w HM). }
  destruct (fetch_word_ov segs m pc) as [w|].
  { exact (decode_exec_memR RW r f pc sv rs fc rom m m' w HM). }
  destruct (fetch_tail_any segs m pc) as [w|].
  { exact (decode_exec_memR RW r f pc sv rs fc rom m m' w HM). }
  destruct (fetch_failure segs m pc) as [st'| |]; cbn; [apply memR_ms_refl|exact I|exact I].
Qed.

Lemma mstep_memR_back : MAT_OK -> forall s s' s1', memR_ms s s' -> mstep segs s' s1' ->
  exists s1, mstep segs s s1 /\ memR_ms s1 s1'.
Proof.
  intros OK s s' s1' H [Hsv Hst]. pose proof (step_memR OK s s' H) as R. rewrite Hst in R.
  destruct (RiscvSemantics.step segs s) as [s1| |] eqn:E; try contradiction.
  exists s1. split; [|exact R]. split; [|exact E].
  destruct H as (_ & _ & _ & E4 & _). rewrite <- E4. exact Hsv.
Qed.

Lemma msteps_memR_back : MAT_OK -> forall s' u', msteps segs s' u' -> forall s, memR_ms s s' ->
  exists u, msteps segs s u /\ memR_ms u u'.
Proof.
  intros OK s' u' HS. induction HS as [x|x x1 x2 Hx _ IH]; intros s H.
  - exists s. split; [apply msteps_refl|exact H].
  - destruct (mstep_memR_back OK s x x1 H Hx) as (s1 & Hs1 & H1).
    destruct (IH s1 H1) as (u & Hu & Hr). exists u. split; [eapply msteps_cons; eassumption|exact Hr].
Qed.

Lemma evt_memR_back : MAT_OK -> forall (Q Q' : machine_state -> Prop) s s',
  memR_ms s s' -> evt segs Q' s' -> (forall u u', memR_ms u u' -> Q' u' -> Q u) -> evt segs Q s.
Proof.
  intros OK Q Q' s s' H (u' & Hs & Hq) T. destruct (msteps_memR_back OK s' u' Hs s H) as (u & Hu & Hr).
  exists u. split; [exact Hu|]. exact (T u u' Hr Hq).
Qed.

End MatOverlay.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
Definition S_O_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x6d0)).         
Definition S_O_RET_OPEN : Z := (addr! (AddrPS.f_dsl_step + 0x20ec)).     
Definition S_O_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x2114)).     
Definition S_O_RET_NOTE_E : Z := (addr! (AddrPS.f_dsl_step + 0x26b4)).   
Definition S_O_RET_HPUT : Z := (addr! (AddrPS.f_dsl_step + 0x35e8)).     
Definition S_FMT_OPEN : Z := AddrPS.a_dsl_step_50.    
#[local] Abbreviation RERRNO := RMallocRep.RERRNO (only parsing).
#[local] Abbreviation RATP := RMallocRep.RATP (only parsing).

Lemma S_O_ENTRY_arm : S_O_ENTRY = S_ARM_ENTRY 33.
Proof. vm_compute. reflexivity. Qed.

 
Definition oflags33 (b acc : Z) : Z := SysArmsS.fd_open_flags acc (Z.land b 63).

 
 
 
Lemma s33_ok : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= r < 2^31 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_O_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S_FMT_OPEN) x9 x18 (Z_to_bv 64 r)
                   (Z_to_bv 64 0) x16 x17 x18 (Z_to_bv 64 r) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_O_RET_OPEN) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros R K. unfold S_O_RET_OPEN, S_O_RET_NOTE, S_FMT_OPEN in *.
  zstep. zstep. br_f G0. clear G0.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma s33_err : forall (Q : machine_state -> Prop) (r e : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= r < 0 -> 0 <= e < 2^31 ->
  rw_cells psegsS m RERRNO [C4 (Z_to_bv 64 e)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_O_RET_NOTE_E) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S_FMT_OPEN) x9 x18 (Z_to_bv 64 r)
                   (Z_to_bv 64 e) x16 x17 x18 (Z_to_bv 64 r) (Z_to_bv 64 RERRNO) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 RERRNO) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_O_RET_OPEN) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros R E CE K. unfold S_O_RET_OPEN, S_O_RET_NOTE_E, S_FMT_OPEN in *. unfold RERRNO in *.
  zstep. zstep.
   
  lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    replace c with true
      by (symmetry; rewrite bv_lts_zero_r; apply Z.leb_le; rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
          change (2 ^ Z.of_N 64) with 18446744073709551616; Z.div_mod_to_equations; lia)
  end.
  zstep. rewrite (sx32_small e) by lia.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma s33_hput : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= r < 2^31 - 1 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_O_RET_HPUT) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 6) (Z_to_bv 64 (r + 1)) (Z_to_bv 64 r)
                   x14 x15 x16 x17 x18 (Z_to_bv 64 r) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_hput) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 r) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_O_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros R K. unfold S_O_RET_NOTE, S_O_RET_HPUT in *.
  zstep. rewrite (swrap32_id (r + 1)) by lia.
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma s33_done : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_O_RET_HPUT) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_DEPI, S_O_RET_HPUT in *.
  zstep. zstep. exact K.
Qed.

 
 
 
Lemma s33_errdone : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 1) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_O_RET_NOTE_E) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_DEPI, S_O_RET_NOTE_E in *.
  zstep. zstep. zstep. exact K.
Qed.

 
 
 
 
Fixpoint checkN33 (k : nat) (f : Z -> bool) : bool :=
  match k with O => true | Datatypes.S k' => f (Z.of_nat k') && checkN33 k' f end.
Lemma checkN33_sound : forall k f, checkN33 k f = true -> forall b, 0 <= b < Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros f H b Hb; [cbn in Hb; lia|].
  cbn [checkN33] in H. apply andb_true_iff in H as [H1 H2].
  destruct (Z.eq_dec b (Z.of_nat k)) as [->|NE]; [exact H1|].
  apply IH; [exact H2| lia].
Qed.

 
Local Ltac rdbyteS33 payload prog pc PB :=
  let bb := fresh "bb" in let NB := fresh "NB" in let ZB := fresh "ZB" in let RD := fresh "RD" in
  destruct (nth_error_in payload pc ltac:(lia) ltac:(lia)) as (bb & NB & ZB);
  pose proof (u8ro_read psegsS _ prog payload pc bb (wa (prog + pc)) PB NB ltac:(lia) eq_refl) as RD;
  pose proof (zbyte_at_range payload pc);
  zstep; cbn beta; rewrite <- ZB; clear RD NB ZB bb.

Lemma set_pc_same33 : forall v, set_pc v (mv_pc v) = v.
Proof. intros v. destruct v. reflexivity. Qed.
Lemma pc_set33 : forall v x, mv_pc (set_pc v x) = x.
Proof. intros v x. destruct v. reflexivity. Qed.
Lemma fe_set33 : forall v x, mv_frame_end (set_pc v x) = mv_frame_end v.
Proof. intros v x. destruct v. reflexivity. Qed.

 
Lemma oflags33_0 : forall ac, oflags33 0 ac = ac.
Proof.
  intros ac. unfold oflags33, SysArmsS.fd_open_flags. change (Z.land 0 63) with 0. cbn [Z.testbit].
  rewrite !Z.lor_0_r. reflexivity.
Qed.

 
Lemma checkN33_2 : forall (f : Z -> Z -> bool),
  checkN33 256 (fun x => checkN33 3 (fun y => f x y)) = true -> forall b a, 0 <= b < 256 -> 0 <= a < 3 -> f b a = true.
Proof.
  intros f H b a Hb Ha. pose proof (checkN33_sound 256 _ H b Hb) as H1. cbv beta in H1.
  exact (checkN33_sound 3 _ H1 a Ha).
Qed.



Lemma s33_s0 : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (e0 : word)
    (x1 x2 x3 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= vA ->
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre vA v P ->
  rw_cells psegsS m RERRNO [C4 e0] ->
  (forall (m' : word -> option byte) (z11 z12 z13 z14 : word),
     VAT psegsS m' vA (set_pc v (u8_pc (set_pc v (u8_pc v)))) -> mem_inv psegsS m' ->
     rw_cells psegsS m' RERRNO [C4 (Z_to_bv 64 0)] ->
     munch [(vA + 16, vA + 24); (RERRNO, RERRNO + 4)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_O_RET_OPEN) x2 x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 vA)
                           (Z_to_bv 64 (u8_val v P mod 3))
                           (Z_to_bv 64 (oflags33 (u8_val (set_pc v (u8_pc v)) P) (u8_val v P mod 3)))
                           z11 z12 z13 z14 x15 x16 x17
                           (Z_to_bv 64 (Z.land (u8_val (set_pc v (u8_pc v)) P) 63))
                           (Z_to_bv 64 (oflags33 (u8_val (set_pc v (u8_pc v)) P) (u8_val v P mod 3)))
                           (Z_to_bv 64 RERRNO) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 AddrPS.f_tramp_sysm_open) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 vA) x9 x10 x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S_O_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros VHI V PB MI PRE CE K. unfold S_O_ENTRY, S_O_RET_OPEN in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
  unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24); (RERRNO, RERRNO + 4)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  unfold RERRNO, RATP in *.
  vat_open V.
   
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  2: {  
    br_f B1. try clear B1.
    zstep. zstep. zstep. br_t B2. try clear B2.
    zstep. do 10 zstep.
    

    do 8 zstep.
    assert (U1 : u8_pc v = mv_pc v) by (unfold u8_pc; rewrite (proj2 (Z.ltb_ge _ _) GE1); reflexivity).
    assert (W1 : u8_val v P = 0) by (unfold u8_val; rewrite (proj2 (Z.ltb_ge _ _) GE1); reflexivity).
    assert (U2 : u8_pc (set_pc v (u8_pc v)) = mv_pc v)
      by (rewrite U1, set_pc_same33; unfold u8_pc; rewrite (proj2 (Z.ltb_ge _ _) GE1); reflexivity).
    assert (W2 : u8_val (set_pc v (u8_pc v)) P = 0)
      by (rewrite U1, set_pc_same33; exact W1).
    rewrite U2, W2, W1 in K. rewrite oflags33_0 in K. change (0 mod 3) with 0 in K. change (Z.land 0 63) with 0 in K.
    eapply K; [ rewrite set_pc_same33; vat_close; exact V | eassumption | eassumption | eassumption | eassumption ]. }
  br_t B1. try clear B1.
   
  zstep. zstep. zstep. zstep. rdbyteS33 P (mv_prog v) (mv_pc v) PB.
   
  do 8 zstep.
  set (bt := zbyte_at P (mv_pc v)) in *.
  assert (BTR : 0 <= bt < 256) by (unfold bt; apply zbyte_at_range).
  lazymatch goal with |- context [Z.land ?ee 255] =>
    let G := eval pattern bt in (Z.land ee 255) in
    lazymatch G with ?Fn bt =>
      assert (E3 : Fn bt = bt mod 3)
        by (apply Z.eqb_eq; refine (checkN33_sound 256 (fun x => Fn x =? x mod 3) _ bt BTR); vm_compute; reflexivity);
      cbv beta in E3; rewrite E3
    end
  end.
  assert (U1 : u8_pc v = mv_pc v + 1) by (unfold u8_pc; rewrite (proj2 (Z.ltb_lt _ _) LT1); reflexivity).
  assert (W1 : u8_val v P = bt) by (unfold u8_val, bt; rewrite (proj2 (Z.ltb_lt _ _) LT1); reflexivity).
  rewrite W1 in K.
   
  zstep.
  destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT2|GE2].
  2: {  
    br_t B2. try clear B2.
    zstep. do 10 zstep.
    do 8 zstep.
    assert (U2 : u8_pc (set_pc v (u8_pc v)) = mv_pc v + 1)
      by (rewrite U1; unfold u8_pc; rewrite pc_set33, fe_set33, (proj2 (Z.ltb_ge _ _) GE2); reflexivity).
    assert (W2 : u8_val (set_pc v (u8_pc v)) P = 0)
      by (rewrite U1; unfold u8_val; rewrite pc_set33, fe_set33, (proj2 (Z.ltb_ge _ _) GE2); reflexivity).
    rewrite U2, W2 in K. rewrite oflags33_0 in K. change (Z.land 0 63) with 0 in K.
    rewrite ?Z.lor_0_l.
    eapply K; [ unfold set_pc; vat_close; exact V | eassumption | eassumption | eassumption | eassumption ]. }
  br_f B2. try clear B2.
   
  zstep. zstep. zstep. zstep. rdbyteS33 P (mv_prog v) (mv_pc v + 1) PB.
  zstep.
   
  do 10 zstep.
   
  do 8 zstep.
  set (b2 := zbyte_at P (mv_pc v + 1)) in *.
  assert (B2R : 0 <= b2 < 256) by (unfold b2; apply zbyte_at_range).
  assert (U2 : u8_pc (set_pc v (u8_pc v)) = mv_pc v + 2)
    by (rewrite U1; unfold u8_pc; rewrite pc_set33, fe_set33, (proj2 (Z.ltb_lt _ _) LT2); lia).
  assert (W2 : u8_val (set_pc v (u8_pc v)) P = b2)
    by (rewrite U1; unfold u8_val, b2; rewrite pc_set33, fe_set33, (proj2 (Z.ltb_lt _ _) LT2); reflexivity).
  rewrite U2, W2 in K.
  set (ac := bt mod 3) in *.
  assert (ACR : 0 <= ac < 3) by (unfold ac; apply Z.mod_pos_bound; lia).
  lazymatch goal with |- context [Z.lor (Z.lor (Z.lor ?e1 ?e2) ?e3) ac] =>
    let G := eval pattern b2, ac in (Z.lor (Z.lor (Z.lor e1 e2) e3) ac) in
    lazymatch G with ?Fn b2 ac =>
      assert (EF : Fn b2 ac = oflags33 b2 ac)
        by (apply Z.eqb_eq; refine (checkN33_2 (fun x y => Fn x y =? oflags33 x y) _ b2 ac B2R ACR);
            vm_compute; reflexivity);
      cbv beta in EF; rewrite EF
    end
  end.
  eapply K; [ unfold set_pc; vat_close; exact V | eassumption | eassumption | eassumption | eassumption ].
Qed.

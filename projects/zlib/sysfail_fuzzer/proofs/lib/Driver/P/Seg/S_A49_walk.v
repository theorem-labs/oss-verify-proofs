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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_Agzq_walk S_Agzq_walk2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
Definition S49_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x938)).        
Definition S49_RET_HGET : Z := (addr! (AddrPS.f_dsl_step + 0x948)).     
Definition S49_RET_FL : Z := (addr! (AddrPS.f_dsl_step + 0x2184)).      
Definition S49_RET_ERR : Z := (addr! (AddrPS.f_dsl_step + 0x2198)).     
Definition S49_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x2a1c)).    
Definition S_GQ_FLUSH : Z := AddrPS.f_gzflush.
Definition S_FMT_GZ_FLUSH : Z := AddrPS.a_dsl_step_51.                  

Lemma S49_ENTRY_arm : S49_ENTRY = S_ARM_ENTRY 49.
Proof. vm_compute. reflexivity. Qed.

 
Local Ltac rdbyteS49 payload prog pc PB :=
  let bb := fresh "bb" in let NB := fresh "NB" in let ZB := fresh "ZB" in let RD := fresh "RD" in
  destruct (nth_error_in payload pc ltac:(lia) ltac:(lia)) as (bb & NB & ZB);
  pose proof (u8ro_read psegsS _ prog payload pc bb (wa (prog + pc)) PB NB ltac:(lia) eq_refl) as RD;
  pose proof (zbyte_at_range payload pc);
  zstep; cbn beta; rewrite <- ZB; clear RD NB ZB bb.

Lemma set_pc_same49 : forall v, set_pc v (mv_pc v) = v.
Proof. intros v. destruct v. reflexivity. Qed.

 
Fixpoint checkN49 (k : nat) (f : Z -> bool) : bool :=
  match k with O => true | Datatypes.S k' => f (Z.of_nat k') && checkN49 k' f end.
Lemma checkN49_sound : forall k f, checkN49 k f = true -> forall b, 0 <= b < Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros f H b Hb; [cbn in Hb; lia|].
  cbn [checkN49] in H. apply andb_true_iff in H as [H1 H2].
  destruct (Z.eq_dec b (Z.of_nat k)) as [->|NE]; [exact H1|].
  apply IH; [exact H2| lia].
Qed.

 
Definition fl49 (v : vmc) (P : list byte) : Z := u8_val v P mod 9 - 1.

 
Lemma s49_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S49_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 0) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_HGET) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S49_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S49_ENTRY, S49_RET_HGET, S_GQ_HGET in *.
  zstep. zstep. zstep. zstep. exact K.
Qed.



Lemma s49_s1 : forall (Q : machine_state -> Prop) (pv vA : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre vA v P ->
  (pv = 0 -> forall (m' : word -> option byte) (z10 z11 z12 : word),
     VAT psegsS m' vA (set_pc v (u8_pc v)) -> mem_inv psegsS m' -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 z10 z11 z12 x13 x14 x15 x16 x17
                           (Z_to_bv 64 pv) (Z_to_bv 64 (fl49 v P)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 S_DEPI) fc None m' (seg_rom psegsS))) ->
  (pv <> 0 -> forall (m' : word -> option byte) (z12 : word),
     VAT psegsS m' vA (set_pc v (u8_pc v)) -> mem_inv psegsS m' -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S49_RET_FL) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 pv)
                           (Z_to_bv 64 (fl49 v P)) z12 x13 x14 x15 x16 x17
                           (Z_to_bv 64 pv) (Z_to_bv 64 (fl49 v P)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 S_GQ_FLUSH) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S49_RET_HGET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR V PB MI PRE KS KC. unfold S49_RET_HGET, S49_RET_FL, S_GQ_FLUSH, S_DEPI, fl49 in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
  unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  vat_open V.
   
  zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  2: {  
    br_f B1. try clear B1.
     
    zstep. zstep. zstep.
    assert (EV : u8_val v P = 0)
      by (unfold u8_val; rewrite (proj2 (Z.ltb_ge (mv_pc v) (mv_frame_end v)) GE1); reflexivity).
    assert (EPC : set_pc v (u8_pc v) = v)
      by (unfold u8_pc; rewrite (proj2 (Z.ltb_ge (mv_pc v) (mv_frame_end v)) GE1); apply set_pc_same49).
    rewrite EV, EPC in KS, KC.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. br_f B2. try clear B2.
       
      zstep. eapply (KS eq_refl); [vat_close; exact V| exact MI| exact MU| exact WM].
    - br_t B2. try clear B2.
       
      zstep. zstep. zstep. eapply (KC PNZ); [vat_close; exact V| exact MI| exact MU| exact WM]. }
  br_t B1. try clear B1.
   
  zstep. zstep. zstep. zstep. rdbyteS49 P (mv_prog v) (mv_pc v) PB.
   
  do 9 zstep. zstep.
  set (bt := zbyte_at P (mv_pc v)) in *.
  assert (BTR : 0 <= bt < 256) by (unfold bt; apply zbyte_at_range).
  lazymatch goal with |- context [Z.land ?ee 255] =>
    let G := eval pattern bt in (Z.land ee 255) in
    lazymatch G with ?Fn bt =>
      assert (E9 : Fn bt = bt mod 9)
        by (apply Z.eqb_eq; refine (checkN49_sound 256 (fun x => Fn x =? x mod 9) _ bt BTR); vm_compute; reflexivity);
      cbv beta in E9; rewrite E9
    end
  end.
  assert (EV : u8_val v P = bt)
    by (unfold u8_val, bt; rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1); reflexivity).
  assert (EPC : u8_pc v = mv_pc v + 1)
    by (unfold u8_pc; rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1); reflexivity).
  rewrite EV, EPC in KS, KC.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B2. try clear B2.
    zstep. eapply (KS eq_refl); [unfold set_pc; vat_close; exact V| exact MI| exact MU| exact WM].
  - br_t B2. try clear B2.
    zstep. zstep. zstep. eapply (KC PNZ); [unfold set_pc; vat_close; exact V| exact MI| exact MU| exact WM].
Qed.

 
Lemma s49_s2 : forall (Q : machine_state -> Prop) (sp : Z) (w r : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m (sp + 112) [C4 w] -> mem_inv psegsS m ->
  (forall m' : word -> option byte,
     rw_cells psegsS m' (sp + 112) [C4 (Z_to_bv 64 0)] -> munch [(sp + 112, sp + 116)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S49_RET_ERR) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 r x18 (Z_to_bv 64 (sp + 112))
                      x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_GQ_ERR) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S49_RET_FL) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros CQ MI K. unfold S49_RET_FL, S49_RET_ERR, S_GQ_ERR in *.
  pose proof (munch_refl [(sp + 112, sp + 116)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?m2 _) => specialize (K m2 ltac:(first [exact CQ| eassumption]) MU WM MI) end.
   
  zstep. zstep. zstep. exact K.
Qed.



Lemma s49_s3 : forall (Q : machine_state -> Prop) (q : word) (sp e : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  - 2 ^ 31 <= e < 2 ^ 31 -> rw_cells psegsS m (sp + 112) [C4 (Z_to_bv 64 e)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S49_RET_NOTE) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S_FMT_GZ_FLUSH) x19 x9
                   (Z_to_bv 64 e) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 q x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S49_RET_ERR) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros IE CQ K. unfold S49_RET_ERR, S49_RET_NOTE, S_GQ_NOTE, S_FMT_GZ_FLUSH in *.
   
  zstep. rewrite (sx32_s32W e IE).
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma s49_s4 : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  - 2 ^ 63 <= r < 2 ^ 63 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if r =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S49_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RR K. unfold S49_RET_NOTE, S_DEPI in *.
   
  zstep. zstep.
  lazymatch goal with |- context [Z.b2z (0 <? r mod ?M)] =>
    assert (ES : Z.b2z (0 <? r mod M) = (if r =? 0 then 0 else 1));
    [ change M with (2 ^ 64);
      destruct (Z.eqb_spec r 0) as [R0|RN];
      [ subst r; reflexivity
      | assert (RP : 0 < r mod 2 ^ 64)
          by (pose proof (Z.mod_pos_bound r (2 ^ 64) ltac:(lia)) as MB;
              destruct (Z.eq_dec (r mod 2 ^ 64) 0) as [E|E]; [| lia];
              apply Z.mod_divide in E; [destruct E as [k E]; lia| lia]);
        rewrite (proj2 (Z.ltb_lt 0 (r mod 2 ^ 64)) RP); reflexivity ]
    | rewrite ES ]
  end.
  exact K.
Qed.

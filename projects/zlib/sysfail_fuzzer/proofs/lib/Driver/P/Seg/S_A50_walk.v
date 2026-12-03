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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
Definition S50_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x118)).         
Definition S50_RET_HGET : Z := (addr! (AddrPS.f_dsl_step + 0x12c)).      
Definition S50_C6 : Z := (addr! (AddrPS.f_dsl_step + 0x1ea0)).           
Definition S50_RET_U16 : Z := (addr! (AddrPS.f_dsl_step + 0x1ee8)).      
Definition S50_TAB3 : Z := (addr! (AddrPS.f_dsl_step + 0x3118)).         
Definition S50_RET_TELL : Z := (addr! (AddrPS.f_dsl_step + 0x3128)).     
Definition S50_SEEK : Z := (addr! (AddrPS.f_dsl_step + 0x3140)).         
Definition S50_RET_SEEK : Z := (addr! (AddrPS.f_dsl_step + 0x3150)).     
Definition S50_RET_ERR : Z := (addr! (AddrPS.f_dsl_step + 0x3164)).      
Definition S50_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x3184)).     
Definition S_FMT_GZ_SEEK : Z := AddrPS.a_dsl_step_80.    

Lemma S50_ENTRY_arm : S50_ENTRY = S_ARM_ENTRY 50.
Proof. vm_compute. reflexivity. Qed.

 
Local Ltac rdbyte50 payload prog pc PB :=
  let bb := fresh "bb" in let NB := fresh "NB" in let ZB := fresh "ZB" in let RD := fresh "RD" in
  destruct (nth_error_in payload pc ltac:(lia) ltac:(lia)) as (bb & NB & ZB);
  pose proof (u8ro_read psegsS _ prog payload pc bb (wa (prog + pc)) PB NB ltac:(lia) eq_refl) as RD;
  pose proof (zbyte_at_range payload pc);
  zstep; cbn beta; rewrite <- ZB; clear RD NB ZB bb.

Lemma set_pc_same50 : forall v, set_pc v (mv_pc v) = v.
Proof. intros v. destruct v. reflexivity. Qed.

 
Lemma choice6_val : forall x, 0 <= x < 256 ->
  Z.land ((x + bv_swrap 32 (((x * 171) ≫ 10) ≪ 1 mod 18446744073709551616 -
                            ((x * 171) ≫ 10) ≪ 3 mod 18446744073709551616)) mod 18446744073709551616) 255 = x mod 6.
Proof.
  intros x X.
  assert (H : forallb (fun y => Z.eqb (Z.land ((y + bv_swrap 32 (((y * 171) ≫ 10) ≪ 1 mod 18446744073709551616 -
                                       ((y * 171) ≫ 10) ≪ 3 mod 18446744073709551616)) mod 18446744073709551616) 255)
                                     (y mod 6))
                      (map Z.of_nat (seq 0 256)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. apply Z.eqb_eq. apply H.
  apply in_map_iff. exists (Z.to_nat x). split; [lia| apply in_seq; lia].
Qed.

 
Definition S50_os (n c6 : Z) : Z := if (n =? 2) && (4 <=? c6) then c6 - 4 else c6.

Lemma S50_os_range : forall n c6, 0 <= c6 < 6 -> 0 <= S50_os n c6 < 6.
Proof.
  intros n c6 C. unfold S50_os.
  destruct (n =? 2); destruct (4 <=? c6) eqn:E; cbn [andb]; try apply Z.leb_le in E; lia.
Qed.

 
Lemma fold_val : forall n c6, 0 <= n < 2^64 -> 0 <= c6 < 6 ->
  bv_swrap 32 (c6 + Z.land ((bv_swrap 32 (0 - Z.land (Z.b2z ((n + -2) mod 18446744073709551616 <? 1))
                                                    (Z.lxor (Z.b2z (c6 <? 4)) 1))) mod 18446744073709551616)
                           18446744073709551612) = S50_os n c6.
Proof.
  intros n c6 NR CR. unfold S50_os.
  assert (HC : c6 = 0 \/ c6 = 1 \/ c6 = 2 \/ c6 = 3 \/ c6 = 4 \/ c6 = 5) by lia.
  destruct (Z.eq_dec n 2) as [->|NE].
  - destruct HC as [ -> | [ -> | [ -> | [ -> | [ -> | -> ] ] ] ] ]; vm_compute; reflexivity.
  - assert (E : (n + -2) mod 18446744073709551616 <? 1 = false).
    { apply Z.ltb_ge. Z.div_mod_to_equations. lia. }
    rewrite E, (proj2 (Z.eqb_neq n 2) NE). cbn [andb].
    destruct HC as [ -> | [ -> | [ -> | [ -> | [ -> | -> ] ] ] ] ]; vm_compute; reflexivity.
Qed.

 
Definition S50_off (os mag : Z) : Z :=
  if os =? 0 then mag else if os =? 1 then - mag else if os =? 2 then - 2^63 else if os =? 3 then mag
  else if os =? 4 then 16 * mag else - (16 * mag).

Local Ltac solve_off50 :=
  apply Z_to_bv_eqm; unfold S50_off; cbn [Z.eqb Pos.eqb]; rewrite ?Z.shiftl_mul_pow2 by lia;
  Z.div_mod_to_equations; lia.

 
 
 
 
Lemma s50_s0 : forall (Q : machine_state -> Prop) (sp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (u : word)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= sp -> sp + 336 < 2^64 ->
  rw_cells psegsS m (sp + 112) [C8 u] -> mem_inv psegsS m ->
  (forall m' : word -> option byte,
     rw_cells psegsS m' (sp + 112) [C8 (Z_to_bv 64 0)] -> munch [(sp + 112, sp + 120)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S50_RET_HGET) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x8
                      (Z_to_bv 64 5) (Z_to_bv 64 (sp + 112)) x13 x14 x15 x16 x17 x18 x19
                      x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_dsl_hget) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S50_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SPL SPH C0 MI K. unfold S50_ENTRY, S50_RET_HGET in *.
  pose proof (munch_refl [(sp + 112, sp + 120)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.



Lemma s50_c4 : forall (Q : machine_state -> Prop) (pv vA : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre vA v P ->
  (forall (m' : word -> option byte) (z12 : word),
     VAT psegsS m' vA (set_pc v (u8_pc v)) -> mem_inv psegsS m' -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     u8ro psegsS m' (mv_prog v) P ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 pv)
                           (Z_to_bv 64 (u8_pc v)) (Z_to_bv 64 (mv_frame_end v)) z12 x13 x14 x15
                           x16 x17 (Z_to_bv 64 (u8_val v P mod 4)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 S50_C6) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17 x18 x19
                        x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S50_RET_HGET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR V PB MI PRE K. unfold S50_RET_HGET, S50_C6 in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
  unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  vat_open V.
   
  zstep. zstep. zstep. zstep.
  destruct (Z_lt_le_dec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  - br_t B1. try clear B1.
     
    zstep. zstep. zstep. zstep. rdbyte50 P (mv_prog v) (mv_pc v) PB.
     
    zstep. zstep.
    replace (Z.land (zbyte_at P (mv_pc v)) 3) with (zbyte_at P (mv_pc v) mod 4)
      by (change 3 with (Z.ones 2); rewrite Z.land_ones by lia; reflexivity).
    assert (UV : u8_val v P = zbyte_at P (mv_pc v))
      by (unfold u8_val; rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1); reflexivity).
    assert (UP : u8_pc v = mv_pc v + 1) by (unfold u8_pc; rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1); reflexivity).
    rewrite UV, UP in K.
    eapply K; [unfold set_pc; vat_close; exact V| exact MI| exact MU| exact WM| exact PB].
  - br_f B1. try clear B1.
     
    zstep. zstep.
    assert (UV : u8_val v P = 0)
      by (unfold u8_val; rewrite (proj2 (Z.ltb_ge (mv_pc v) (mv_frame_end v)) GE1); reflexivity).
    assert (UP : u8_pc v = mv_pc v) by (unfold u8_pc; rewrite (proj2 (Z.ltb_ge (mv_pc v) (mv_frame_end v)) GE1); reflexivity).
    rewrite UV, UP in K. rewrite set_pc_same50 in K. change (0 mod 4) with 0 in K.
    eapply K; [vat_close; exact V| exact MI| exact MU| exact WM| exact PB].
Qed.

 
Lemma s50_c6 : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre vA v P ->
  (forall (m' : word -> option byte) (z11 z12 : word),
     VAT psegsS m' vA (set_pc v (u8_pc v)) -> mem_inv psegsS m' -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     u8ro psegsS m' (mv_prog v) P ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S50_RET_U16) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9
                           (Z_to_bv 64 vA) z11 z12 x13 x14 x15
                           x16 x17 x18 x19 (Z_to_bv 64 (u8_val v P mod 6)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 AddrPS.f_dsl_u16) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_frame_end v))
                        x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S50_C6) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V PB MI PRE K. unfold S50_C6, S50_RET_U16 in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
  unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  vat_open V.
   
  zstep.
  destruct (Z_lt_le_dec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  - br_f B1. try clear B1.
     
    zstep. zstep. zstep. zstep. rdbyte50 P (mv_prog v) (mv_pc v) PB.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (choice6_val (zbyte_at P (mv_pc v))) by (apply zbyte_at_range).
     
    zstep. zstep.
    assert (UV : u8_val v P = zbyte_at P (mv_pc v))
      by (unfold u8_val; rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1); reflexivity).
    assert (UP : u8_pc v = mv_pc v + 1) by (unfold u8_pc; rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1); reflexivity).
    rewrite UV, UP in K.
    eapply K; [unfold set_pc; vat_close; exact V| exact MI| exact MU| exact WM| exact PB].
  - br_t B1. try clear B1.
     
    zstep. zstep. zstep.
    assert (UV : u8_val v P = 0)
      by (unfold u8_val; rewrite (proj2 (Z.ltb_ge (mv_pc v) (mv_frame_end v)) GE1); reflexivity).
    assert (UP : u8_pc v = mv_pc v) by (unfold u8_pc; rewrite (proj2 (Z.ltb_ge (mv_pc v) (mv_frame_end v)) GE1); reflexivity).
    rewrite UV, UP in K. rewrite set_pc_same50 in K. change (0 mod 6) with 0 in K.
    eapply K; [vat_close; exact V| exact MI| exact MU| exact WM| exact PB].
Qed.

 
 
 
 
Lemma s50_null : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S50_RET_U16) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_DEPI, S50_RET_U16 in *.
   
  zstep. br_f G0. try clear G0. zstep. zstep. zstep. exact K.
Qed.

 
Lemma s50_sel : forall (Q : machine_state -> Prop) (sp pv mag n c6 : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pv < 2^64 -> 0 <= mag < 65536 -> 0 <= c6 < 6 -> 0 <= n < 2^64 ->
  rw_cells psegsS m (sp + 112) [C8 (Z_to_bv 64 n)] -> mem_inv psegsS m ->
  (S50_os n c6 <> 3 -> forall z10 z11 z19 : word, z19 = Z_to_bv 64 (S50_off (S50_os n c6) mag) ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) z10 z11 x12 x13 x14 x15 x16 x17
                      x18 z19 (Z_to_bv 64 c6) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S50_SEEK) fc None m (seg_rom psegsS))) ->
  (S50_os n c6 = 3 -> forall z10 z11 : word,
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) z10 z11 x12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 mag) (Z_to_bv 64 c6) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S50_TAB3) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) (Z_to_bv 64 mag) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 c6) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S50_RET_U16) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR MR CR NR CN MI KS K3. unfold S50_RET_U16, S50_SEEK, S50_TAB3 in *.
   
  zstep. br_t G0. try clear G0.
  

  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  match goal with |- context [Z_to_bv 64 (bv_swrap 32 (c6 + ?X))] =>
    replace (Z_to_bv 64 (bv_swrap 32 (c6 + X))) with (Z_to_bv 64 (S50_os n c6))
      by (rewrite <- (fold_val n c6 NR CR); reflexivity) end.
  pose proof (S50_os_range n c6 CR) as OR.
  assert (HO : S50_os n c6 = 0 \/ S50_os n c6 = 1 \/ S50_os n c6 = 2 \/ S50_os n c6 = 3 \/ S50_os n c6 = 4 \/
               S50_os n c6 = 5) by lia.
  destruct HO as [E|[E|[E|[E|[E|E]]]]]; rewrite E in *.
  -  
    br_t B. try clear B. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply (KS ltac:(lia)). solve_off50.
  -  
    br_t B. try clear B. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply (KS ltac:(lia)). solve_off50.
  -  
    br_t B. try clear B. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply (KS ltac:(lia)). solve_off50.
  -  
    br_t B. try clear B. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply (K3 eq_refl).
  -  
    br_t B. try clear B. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply (KS ltac:(lia)). solve_off50.
  -  
    br_f B. try clear B. zstep. zstep. zstep.
    eapply (KS ltac:(lia)). solve_off50.
Qed.

 
 
 
 
Lemma s50_tab3 : forall (Q : machine_state -> Prop) (wh : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= wh < 4 ->
  (wh <> 1 -> forall z10 : word,
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 z10 x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 wh) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S50_SEEK) fc None m (seg_rom psegsS))) ->
  (wh = 1 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S50_RET_TELL) x2 x3 x4 x5 x6 x7 x8 x9 x9 x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 1) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_gztell) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 wh) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S50_TAB3) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros WR KS KT. unfold S50_TAB3, S50_SEEK, S50_RET_TELL in *.
   
  zstep. zstep.
  destruct (Z.eq_dec wh 1) as [->|NE].
  - br_f B. try clear B.
     
    zstep. zstep. exact (KT eq_refl).
  - br_t B. try clear B. eapply (KS NE).
Qed.

 
Lemma s50_tell : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^63 <= r < 2^63 ->
  (r <= 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S50_SEEK) fc None m (seg_rom psegsS))) ->
  (0 < r -> forall z10 z19 : word, z19 = Z_to_bv 64 (2^63 - 1) ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 z10 x11 x12 x13 x14 x15 x16 x17
                      x18 z19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S50_SEEK) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S50_RET_TELL) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RR KN KP. unfold S50_RET_TELL, S50_SEEK in *.
   
  zstep.
  destruct (Z_le_gt_dec r 0) as [LE|GT].
  - br_t B. try clear B. exact (KN LE).
  - br_f B. try clear B.
     
    zstep. zstep. zstep.
    eapply (KP ltac:(lia)). apply Z_to_bv_eqm. vm_compute. reflexivity.
Qed.

 
Lemma s50_seek : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S50_RET_SEEK) x2 x3 x4 x5 x6 x7 x8 x9 x9 x19 x18 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_gzseek) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S50_SEEK) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S50_SEEK, S50_RET_SEEK in *.
   
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma s50_err : forall (Q : machine_state -> Prop) (sp : Z) (w : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m (sp + 64) [C4 w] -> mem_inv psegsS m ->
  (forall m' : word -> option byte,
     rw_cells psegsS m' (sp + 64) [C4 (Z_to_bv 64 0)] -> munch [(sp + 64, sp + 68)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S50_RET_ERR) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x9 (Z_to_bv 64 (sp + 64))
                      x12 x13 x14 x15 x16 x17 x18 x19 x10 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_gzerror) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S50_RET_SEEK) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros CQ MI K. unfold S50_RET_SEEK, S50_RET_ERR in *.
  pose proof (munch_refl [(sp + 64, sp + 68)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?m2 _) => specialize (K m2 ltac:(first [exact CQ| eassumption]) MU WM MI) end.
   
  zstep. zstep. zstep. exact K.
Qed.



Lemma s50_note : forall (Q : machine_state -> Prop) (q : word) (sp e : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  - 2 ^ 31 <= e < 2 ^ 31 -> rw_cells psegsS m (sp + 64) [C4 (Z_to_bv 64 e)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S50_RET_NOTE) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S_FMT_GZ_SEEK)
                   x18 x19 x20 (Z_to_bv 64 e) x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 q x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S50_RET_ERR) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros IE CQ K. unfold S50_RET_ERR, S50_RET_NOTE, S_FMT_GZ_SEEK in *.
   
  zstep. rewrite (sx32_s32W e IE).
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma s50_rc : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^63 <= r < 2^63 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if r <? 0 then 1 else 0)) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 r) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 r) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S50_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RR K. unfold S_DEPI, S50_RET_NOTE in *.
   
  zstep.
  first [ rewrite (srl63_sign r RR)
        | match goal with |- context [Z.shiftr ?t 63] =>
            replace (Z.shiftr t 63) with (if r <? 0 then 1 else 0)
              by (rewrite <- (srl63_sign r RR); f_equal;
                  first [ reflexivity
                        | change 18446744073709551616 with (2^64); reflexivity
                        | change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; reflexivity ])
          end ].
   
  zstep. exact K.
Qed.

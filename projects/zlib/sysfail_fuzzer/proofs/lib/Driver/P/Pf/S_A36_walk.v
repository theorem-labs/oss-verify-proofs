(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From Stdlib Require Import Strings.String.    
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg SSpFrame ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_model.            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Pf_iface.            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.       
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition S36_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x488)).
Definition S36_SRC0 : Z := (addr! (AddrPS.f_dsl_step + 0x4c0)).        
Definition S36_RET_HGET : Z := (addr! (AddrPS.f_dsl_step + 0x4d4)).    
Definition S36_SRC1 : Z := (addr! (AddrPS.f_dsl_step + 0x3050)).       
Definition S36_SRC3 : Z := (addr! (AddrPS.f_dsl_step + 0x3080)).       
Definition S36_JOIN : Z := (addr! (AddrPS.f_dsl_step + 0x3374)).       
Definition S36_RET_BM : Z := (addr! (AddrPS.f_dsl_step + 0x3384)).     
Definition S36_RET_GZD : Z := (addr! (AddrPS.f_dsl_step + 0x3390)).    
Definition S36_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x33b4)).   
Definition S36_RET_HPUT : Z := (addr! (AddrPS.f_dsl_step + 0x35e8)).   
Definition S36_FMT : Z := AddrPS.a_dsl_step_86.    

 
Definition fd_src1 (b : Z) : Z := if b mod 16 <? 3 then b mod 16 + 67 else b mod 16.
Definition fd_src3 (b : Z) : Z := b mod 64 + 3.

 
 
 
Ltac rdbyte36 payload prog pc PB :=
  let bb := fresh "bb" in let NB := fresh "NB" in let ZB := fresh "ZB" in let RD := fresh "RD" in
  destruct (nth_error_in payload pc ltac:(lia) ltac:(lia)) as (bb & NB & ZB);
  pose proof (u8ro_read psegsS _ prog payload pc bb (wa (prog + pc)) PB NB ltac:(lia) eq_refl) as RD;
  pose proof (zbyte_at_range payload pc);
  zstep; cbn beta; rewrite <- ZB; clear RD NB ZB bb.

Lemma set_pc_same36 : forall v, set_pc v (mv_pc v) = v.
Proof. intros v. destruct v. reflexivity. Qed.

 
Local Ltac brtac36 := Z.div_mod_to_equations; lia.

 


 
Lemma seg36_c : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (P : list byte) (m : mem) (FR : bvmap 5 word)
    (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre vA v P ->
  (forall (m' : mem) (z10 z11 z12 z13 z14 z15 : word), u8_val v P mod 4 = 0 ->
     VAT psegsS m' vA (set_pc v (u8_pc v)) -> mem_inv psegsS m' -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 z10 z11 z12 z13 z14 z15 x16 x17 x18 x19 x20 x21 x22 x23
                           x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 S36_SRC0) fc None m' (seg_rom psegsS))) ->
  (forall (m' : mem) (z14 z15 : word), u8_val v P mod 4 = 1 ->
     VAT psegsS m' vA (set_pc v (u8_pc v)) -> mem_inv psegsS m' -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 (u8_pc v - 1)) (Z_to_bv 64 (mv_prog v))
                           (Z_to_bv 64 (u8_pc v)) (Z_to_bv 64 (mv_frame_end v)) z14 z15 x16 x17 x18 x19 x20 x21 x22 x23
                           x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 S36_SRC1) fc None m' (seg_rom psegsS))) ->
  (forall (m' : mem) (z10 z11 z12 z13 z14 z15 : word), u8_val v P mod 4 = 2 ->
     VAT psegsS m' vA (set_pc v (u8_pc v)) -> mem_inv psegsS m' -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 2) z10 z11 z12 z13 z14 z15 x16 x17
                           (Z_to_bv 64 (-1)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 S36_JOIN) fc None m' (seg_rom psegsS))) ->
  (forall (m' : mem) (z14 z15 : word), u8_val v P mod 4 = 3 ->
     VAT psegsS m' vA (set_pc v (u8_pc v)) -> mem_inv psegsS m' -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 (u8_pc v - 1)) (Z_to_bv 64 (mv_prog v))
                           (Z_to_bv 64 (u8_pc v)) (Z_to_bv 64 (mv_frame_end v)) z14 z15 x16 x17 x18 x19 x20 x21 x22 x23
                           x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 S36_SRC3) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S36_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V PB MI PRE K0 K1 K2 K3.
  unfold S36_ENTRY, S36_SRC0, S36_SRC1, S36_SRC3, S36_JOIN in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
  unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  vat_open V.
   
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  2: {  
    br_t B1. try clear B1.
    assert (E0 : u8_val v P mod 4 = 0) by (unfold u8_val; rewrite (proj2 (Z.ltb_ge _ _) GE1); reflexivity).
    assert (EV : set_pc v (u8_pc v) = v) by (unfold u8_pc; rewrite (proj2 (Z.ltb_ge _ _) GE1); apply set_pc_same36).
    rewrite EV in K0.
    eapply K0; [exact E0 | vat_close; exact V | exact MI | exact MU | exact WM]. }
  br_f B1. try clear B1.
   
  zstep. zstep. zstep. zstep. rdbyte36 P (mv_prog v) (mv_pc v) PB.
  assert (UV : u8_val v P = zbyte_at P (mv_pc v)) by (unfold u8_val; rewrite (proj2 (Z.ltb_lt _ _) LT1); reflexivity).
  assert (UP : u8_pc v = mv_pc v + 1) by (unfold u8_pc; rewrite (proj2 (Z.ltb_lt _ _) LT1); reflexivity).
  rewrite UV, UP in K0, K1, K2, K3.
  replace (mv_pc v + 1 - 1) with (mv_pc v) in K1, K3 by lia.
  pose proof (zbyte_at_range P (mv_pc v)) as BR.
  set (b := zbyte_at P (mv_pc v)) in *.
   
  zstep.
  replace (Z.land b 3) with (b mod 4) by (change 3 with (Z.ones 2); rewrite Z.land_ones by lia; reflexivity).
  zstep. zstep.
  assert (S4 : b mod 4 = 0 \/ b mod 4 = 1 \/ b mod 4 = 2 \/ b mod 4 = 3) by (pose proof (Z.mod_pos_bound b 4); lia).
  destruct S4 as [E|[E|[E|E]]]; rewrite E.
  -  
    br_t Bg. try clear Bg. zstep. br_t Bz. try clear Bz.
    eapply K0; [exact E | vat_close; exact V | exact MI | exact MU | exact WM].
  -  
    br_t Bg. try clear Bg. zstep. br_f Bz. try clear Bz. zstep.
    eapply K1; [exact E | vat_close; exact V | exact MI | exact MU | exact WM].
  -  
    br_f Bg. try clear Bg. zstep. zstep. zstep. br_f Bn. try clear Bn. zstep. zstep. zstep.
    eapply K2; [exact E | vat_close; exact V | exact MI | exact MU | exact WM].
  -  
    br_f Bg. try clear Bg. zstep. zstep. zstep. br_t Bn. try clear Bn.
    eapply K3; [exact E | vat_close; exact V | exact MI | exact MU | exact WM].
Qed.

 
Ltac byte_eq36 b :=
  lazymatch goal with |- ?l = ?r =>
    let F := eval pattern b in l in
    let G := eval pattern b in r in
    lazymatch F with ?f b => lazymatch G with ?g b =>
      apply Z.eqb_eq; exact (byte_cases (fun x => Z.eqb (f x) (g x)) ltac:(vm_compute; reflexivity) b ltac:(lia))
    end end
  end.

 


 
Lemma seg36_c1 : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (P : list byte) (m : mem) (FR : bvmap 5 word)
    (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre vA v P ->
  (forall (m' : mem) (z10 z11 z12 z13 y18 : word), y18 = Z_to_bv 64 (fd_src1 (u8_val v P)) ->
     VAT psegsS m' vA (set_pc v (u8_pc v)) -> mem_inv psegsS m' -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 1) z10 z11 z12 z13 x14 x15 x16 x17
                           y18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 S36_JOIN) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 (mv_pc v - 1)) (Z_to_bv 64 (mv_prog v))
                        (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_frame_end v)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S36_SRC1) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V PB MI PRE K.
  unfold S36_SRC1, S36_JOIN in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
  unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  vat_open V.
   
  zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  2: {  
    br_t B1. try clear B1. zstep. zstep.
    assert (E0 : u8_val v P = 0) by (unfold u8_val; rewrite (proj2 (Z.ltb_ge _ _) GE1); reflexivity).
    assert (EV : set_pc v (u8_pc v) = v) by (unfold u8_pc; rewrite (proj2 (Z.ltb_ge _ _) GE1); apply set_pc_same36).
    rewrite EV, E0 in K.
    eapply K; [reflexivity | vat_close; exact V | exact MI | exact MU | exact WM]. }
  br_f B1. try clear B1.
   
  zstep.
  replace (mv_pc v - 1 + 2) with (mv_pc v + 1) by lia.
  zstep. zstep. rdbyte36 P (mv_prog v) (mv_pc v) PB.
  assert (UV : u8_val v P = zbyte_at P (mv_pc v)) by (unfold u8_val; rewrite (proj2 (Z.ltb_lt _ _) LT1); reflexivity).
  assert (UP : u8_pc v = mv_pc v + 1) by (unfold u8_pc; rewrite (proj2 (Z.ltb_lt _ _) LT1); reflexivity).
  rewrite UV, UP in K.
  pose proof (zbyte_at_range P (mv_pc v)) as BR.
  set (b := zbyte_at P (mv_pc v)) in *.
   
  do 6 zstep.
  eapply K; [| vat_close; exact V | exact MI | exact MU | exact WM].
  f_equal. unfold fd_src1. byte_eq36 b.
Qed.

 


 
Lemma seg36_c3 : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (P : list byte) (m : mem) (FR : bvmap 5 word)
    (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre vA v P ->
  (forall (m' : mem) (z10 z11 z12 z13 y18 : word), y18 = Z_to_bv 64 (fd_src3 (u8_val v P)) ->
     VAT psegsS m' vA (set_pc v (u8_pc v)) -> mem_inv psegsS m' -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 3) z10 z11 z12 z13 x14 x15 x16 x17
                           y18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 S36_JOIN) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 (mv_pc v - 1)) (Z_to_bv 64 (mv_prog v))
                        (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_frame_end v)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S36_SRC3) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V PB MI PRE K.
  unfold S36_SRC3, S36_JOIN in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
  unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  vat_open V.
   
  zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  2: {  
    br_t B1. try clear B1. zstep.
    assert (E0 : u8_val v P = 0) by (unfold u8_val; rewrite (proj2 (Z.ltb_ge _ _) GE1); reflexivity).
    assert (EV : set_pc v (u8_pc v) = v) by (unfold u8_pc; rewrite (proj2 (Z.ltb_ge _ _) GE1); apply set_pc_same36).
    rewrite EV, E0 in K.
    eapply K; [reflexivity | vat_close; exact V | exact MI | exact MU | exact WM]. }
  br_f B1. try clear B1.
   
  zstep.
  replace (mv_pc v - 1 + 2) with (mv_pc v + 1) by lia.
  zstep. zstep. rdbyte36 P (mv_prog v) (mv_pc v) PB.
  assert (UV : u8_val v P = zbyte_at P (mv_pc v)) by (unfold u8_val; rewrite (proj2 (Z.ltb_lt _ _) LT1); reflexivity).
  assert (UP : u8_pc v = mv_pc v + 1) by (unfold u8_pc; rewrite (proj2 (Z.ltb_lt _ _) LT1); reflexivity).
  rewrite UV, UP in K.
  pose proof (zbyte_at_range P (mv_pc v)) as BR.
  set (b := zbyte_at P (mv_pc v)) in *.
   
  do 3 zstep.
  eapply K; [| vat_close; exact V | exact MI | exact MU | exact WM].
  f_equal. unfold fd_src3. byte_eq36 b.
Qed.

 
 
 
Lemma seg36_h0 : forall (Q : machine_state -> Prop) (SP : Z) (w : word) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsS m -> rw_cells psegsS m (SP + 64) [C8 w] ->
  (forall m' : mem,
     rw_cells psegsS m' (SP + 64) [C8 (Z_to_bv 64 0)] -> munch [(SP + 64, SP + 72)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S36_RET_HGET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 6)
                           (Z_to_bv 64 (SP + 64)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 AddrPS.f_dsl_hget) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S36_SRC0) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros MI CW K. unfold S36_SRC0, S36_RET_HGET in *.
  pose proof (munch_refl [(SP + 64, SP + 72)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  do 5 zstep.
  match goal with |- context [MS _ _ _ _ None ?m0 _] => exact (K m0 CW MU WM MI) end.
Qed.

 


 
Lemma seg36_h : forall (Q : machine_state -> Prop) (SP r fd : Z) (hi : word) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= r < 2^64 -> -2^31 <= fd < 2^31 -> mem_inv psegsS m ->
  rw_cells psegsS m (SP + 64) [C4 (Z_to_bv 64 fd); C4 hi] ->
  (r = 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (r <> 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 fd) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 S36_JOIN) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       FR (Z_to_bv 64 S36_RET_HGET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RR FR' MI CF KS KF. unfold S36_RET_HGET, S_DEPI, S36_JOIN in *.
  zstep.
  destruct (Z.eq_dec r 0) as [RZ|RNZ].
  - subst r. br_t Br. do 2 zstep. exact (KS eq_refl).
  - br_f_by Br ltac:(brtac36).
    zstep. rewrite (sx32_small fd FR'). do 2 zstep. exact (KF RNZ).
Qed.

 
 
 
Lemma seg36_j : forall (Q : machine_state -> Prop) (SP : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S36_RET_BM) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 (SP + 112))
                    (Z_to_bv 64 (SP + 228)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       FR (Z_to_bv 64 AddrPS.f_build_mode) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       FR (Z_to_bv 64 S36_JOIN) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S36_JOIN, S36_RET_BM in *.
  do 4 zstep. exact K.
Qed.

 
 
 
Lemma seg36_bm : forall (Q : machine_state -> Prop) (SP : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S36_RET_GZD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x18 (Z_to_bv 64 (SP + 112))
                    x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       FR (Z_to_bv 64 AddrPS.f_gzdopen) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       FR (Z_to_bv 64 S36_RET_BM) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S36_RET_BM, S36_RET_GZD in *.
  do 3 zstep. exact K.
Qed.

 


 
Lemma seg36_gd : forall (Q : machine_state -> Prop) (SP p : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= p < 2^64 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S36_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S36_FMT) x9 x18
                    (Z_to_bv 64 (SP + 112)) (Z_to_bv 64 (Z.b2z (0 <? p))) x16 x17
                    x18 (Z_to_bv 64 p) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       FR (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       FR (Z_to_bv 64 S36_RET_GZD) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PR K. unfold S36_RET_GZD, S36_RET_NOTE, S36_FMT in *.
  do 9 zstep. exact K.
Qed.

 


 
Lemma seg36_n : forall (Q : machine_state -> Prop) (SP p rw : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= p < 2^64 -> 0 <= rw < 2^31 -> mem_inv psegsS m -> rw_cells psegsS m (SP + 228) [C4 (Z_to_bv 64 rw)] ->
  (p = 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 1) x10 x11 x12 x13 x14 x15 x16 x17
                       x18 (Z_to_bv 64 p) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (p <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S36_RET_HPUT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 p)
                       (Z_to_bv 64 (rw + Z.b2z (rw <? 1))) x14 x15 x16 x17
                       x18 (Z_to_bv 64 p) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 AddrPS.f_dsl_hput) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 p) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       FR (Z_to_bv 64 S36_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PR RW MI CR KL KH. unfold S36_RET_NOTE, S_DEPI, S36_RET_HPUT in *.
  zstep.
  destruct (Z.eq_dec p 0) as [PZ|PNZ].
  - subst p. br_t Br. do 2 zstep. exact (KL eq_refl).
  - br_f_by Br ltac:(brtac36).
    zstep. rewrite (sx32_small rw ltac:(lia)).
    do 7 zstep. exact (KH PNZ).
Qed.

 
 
 
Lemma seg36_hp : forall (Q : machine_state -> Prop) (SP : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       FR (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       FR (Z_to_bv 64 S36_RET_HPUT) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S36_RET_HPUT, S_DEPI in *.
  do 2 zstep. exact K.
Qed.

 


 
Definition ZF_gz_dopen36 : list Z := str "gz_dopen src=%u fd=%d mode=%s ok=%d" ++ [10] ++ [0].

 
Definition gd36_line (src : N) (fd : Z) (mode : list Z) (ok : Z) : list Z :=
  s"gz_dopen src=" ++ udecN src ++ s" fd=" ++ sdecZ fd ++ s" mode=" ++ mode ++ s" ok=" ++ sdecZ ok ++ [10].

Lemma gd36_line_len : forall src fd mode ok, zlength mode <= 100 -> 1 <= zlength (gd36_line src fd mode ok) <= 239.
Proof.
  intros src fd mode ok LM. unfold gd36_line, zlength in *. cbv delta [DslBytes.byte] in *.
  pose proof (PA_model.udecZ_length (Z.of_N src)) as L1. pose proof (PA_model.sdecZ_length fd) as L2.
  pose proof (PA_model.sdecZ_length ok) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  change (udecN src) with (udecZ (Z.of_N src)).
  generalize dependent (udecZ (Z.of_N src)). generalize dependent (sdecZ fd). generalize dependent (sdecZ ok). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma gd36_line_bytes : forall src fd mode ok, Forall (fun ch => 0 <= ch < 256) mode ->
  Forall (fun ch => 0 <= ch < 256) (gd36_line src fd mode ok).
Proof.
  intros src fd mode ok BM. unfold gd36_line. change (udecN src) with (udecZ (Z.of_N src)).
  repeat first [exact BM| apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

 
Definition gd36_args (src : N) (fd : Z) (mode : list Z) (ok : Z) : list parg :=
  [PA_u (Z.of_N src); PA_i fd; PA_s mode; PA_i ok].

Lemma gd36_renders_args : forall src fd mode ok, (src < 4)%N -> -2^31 <= fd < 2^31 -> -2^31 <= ok < 2^31 ->
  zlength mode <= 100 ->
  renders ZF_gz_dopen36 (gd36_args src fd mode ok) (gd36_line src fd mode ok).
Proof.
  intros src fd mode ok HS HF HO HL. unfold gd36_line, gd36_args, ZF_gz_dopen36. change (udecN src) with (udecZ (Z.of_N src)).
  assert (HS' : 0 <= Z.of_N src < 2^32) by lia. pose proof (zlength_nonneg' mode).
  pp_bounds. eapply renders_intro.
  - pp_fuel. repeat pp_step. reflexivity.
  - pp_concat.
Qed.

Lemma gd36_fmt_static : Pf_iface.fmt_static S36_FMT ZF_gz_dopen36 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma gd36_fp_calls_args : forall src fd mode ok,
  fp_calls (length ZF_gz_dopen36) ZF_gz_dopen36 (gd36_args src fd mode ok) = [].
Proof. intros. vm_compute. reflexivity. Qed.

 
Lemma mod64_mod32_36n : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma arg_i36 : forall i, -2^31 <= i < 2^31 -> Pf_iface.arg_static (Z_to_bv 64 i) (PA_i i).
Proof.
  intros i H. cbn [Pf_iface.arg_static]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32_36n.
Qed.
Lemma arg_u36 : forall u, 0 <= u < 2^32 -> Pf_iface.arg_static (Z_to_bv 64 u) (PA_u u).
Proof.
  intros u H. cbn [Pf_iface.arg_static]. split; [exact H|].
  rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). rewrite mod64_mod32_36n. apply Z.mod_small. exact H.
Qed.

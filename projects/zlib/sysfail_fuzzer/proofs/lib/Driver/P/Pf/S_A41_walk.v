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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg SSpFrame ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import HStoreKitS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Ltac rdbyte41 payload prog pc PB :=
  let bb := fresh "bb" in let NB := fresh "NB" in let ZB := fresh "ZB" in let RD := fresh "RD" in
  destruct (nth_error_in payload pc ltac:(lia) ltac:(lia)) as (bb & NB & ZB);
  pose proof (u8ro_read psegsS _ prog payload pc bb (wa (prog + pc)) PB NB ltac:(lia) eq_refl) as RD;
  pose proof (zbyte_at_range payload pc);
  zstep; cbn beta; rewrite <- ZB; clear RD NB ZB bb.

 
Local Ltac brtac41 := Z.div_mod_to_equations; lia.

Lemma set_pc_same41 : forall v, set_pc v (mv_pc v) = v.
Proof. intros v. destruct v. reflexivity. Qed.

 
Lemma land1_mod2_41 : forall b, Z.land b 1 = b mod 2.
Proof. intros b. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity. Qed.

 
 
 
Lemma seg41_c : forall (Q : machine_state -> Prop) (vA s2v : Z) (v : vmc) (P : list byte) (m : mem) (FR : bvmap 5 word)
    (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre vA v P -> 0 <= s2v < 2^64 ->
  (forall (m' : mem) (z10 z11 z12 : word),
     VAT psegsS m' vA (set_pc v (u8_pc v)) -> mem_inv psegsS m' -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     (s2v = 0 ->
        evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 z10 z11 z12 x13 x14 x15 x16 x17 (Z_to_bv 64 s2v)
                              x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (Z_to_bv 64 S_DEPI) fc None m' (seg_rom psegsS)))
     /\ (s2v <> 0 -> u8_val v P mod 2 = 1 ->
        evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 z10 z11 z12 x13 x14 x15 x16 x17 (Z_to_bv 64 s2v)
                              x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xfcc))) fc None m' (seg_rom psegsS)))
     /\ (s2v <> 0 -> u8_val v P mod 2 = 0 ->
        evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 z10 z11 z12 x13 x14 x15 x16 x17 (Z_to_bv 64 s2v)
                              x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x24c0))) fc None m' (seg_rom psegsS)))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 s2v) x11 x12 x13 x14 x15 x16 x17 x18
                        x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xf90))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V PB MI PRE S2R K.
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
    br_f_by B1 ltac:(brtac41). zstep. zstep.
    unfold u8_pc, u8_val in K. rewrite (proj2 (Z.ltb_ge (mv_pc v) (mv_frame_end v)) GE1) in K.
    rewrite set_pc_same41 in K. cbn [Z.modulo] in K.
    destruct (Z.eqb_spec s2v 0) as [E|E].
    - subst s2v. br_f B2. zstep.
      eapply (proj1 (K _ _ _ _ ltac:(vat_close; exact V) MI MU WM)). reflexivity.
    - br_t_by B2 ltac:(brtac41).
      eapply (proj2 (proj2 (K _ _ _ _ ltac:(vat_close; exact V) MI MU WM))); [exact E | reflexivity]. }
  br_t_by B1 ltac:(brtac41).
   
  zstep. zstep. zstep. zstep.
  unfold u8_pc, u8_val in K. rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1) in K.
  destruct (Z.eqb_spec s2v 0) as [E|E].
  {  
    subst s2v. br_f B2. zstep.
    eapply (proj1 (K _ _ _ _ ltac:(unfold set_pc; vat_close; exact V) MI MU WM)). reflexivity. }
  br_t_by B2 ltac:(brtac41).
   
  zstep. rdbyte41 P (mv_prog v) (mv_pc v) PB. zstep. zstep.
  rewrite land1_mod2_41.
  pose proof (Z.mod_pos_bound (zbyte_at P (mv_pc v)) 2 ltac:(lia)) as MB.
  destruct (Z.eqb_spec (zbyte_at P (mv_pc v) mod 2) 0) as [E0|E1].
  -  
    rewrite E0. br_f B3. zstep.
    eapply (proj2 (proj2 (K _ _ _ _ ltac:(unfold set_pc; vat_close; exact V) MI MU WM))); [exact E | exact E0].
  -  
    assert (E1' : zbyte_at P (mv_pc v) mod 2 = 1) by lia. rewrite E1'. br_t_by B3 ltac:(brtac41).
    eapply (proj1 (proj2 (K _ _ _ _ ltac:(unfold set_pc; vat_close; exact V) MI MU WM))); [exact E | exact E1'].
Qed.

 
Definition mac41_mem (m : mem) (p hv nx ps : Z) : mem :=
  write_to_mem (write_to_mem (write_to_mem m (wa p) (cbytes (C4 (Z_to_bv 64 (hv - 1)))))
                             (wa (p + 8)) (cbytes (C8 (Z_to_bv 64 (nx + 1)))))
               (wa (p + 16)) (cbytes (C8 (Z_to_bv 64 (ps + 1)))).

 


 
Lemma seg41_mac : forall (Q : machine_state -> Prop) (p hv nx ps : Z) (bb : byte) (m : mem) (FR : bvmap 5 word)
    (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m p [C4 (Z_to_bv 64 hv)] -> rw_cells psegsS m (p + 8) [C8 (Z_to_bv 64 nx)] ->
  rw_cells psegsS m (p + 16) [C8 (Z_to_bv 64 ps)] -> rw_cells psegsS m nx [CB 1 [bb]] ->
  (nx + 1 <= p \/ p + 24 <= nx) -> 0 <= hv < 2^31 -> mem_inv psegsS m ->
  (hv = 0 -> forall z10 : word,
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 z10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 p) x19 x20 x21
                           x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2cdc))) fc None m (seg_rom psegsS))) ->
  (hv <> 0 -> forall (m' : mem) (z10 z11 z12 z13 : word),
     rw_cells psegsS m' p [C4 (Z_to_bv 64 (hv + -1))] -> rw_cells psegsS m' (p + 8) [C8 (Z_to_bv 64 (nx + 1))] ->
     rw_cells psegsS m' (p + 16) [C8 (Z_to_bv 64 (ps + 1))] ->
     munch [(p, p + 4); (p + 8, p + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (bv_unsigned bb)) z10 z11 z12 z13 x14 x15 x16 x17
                           (Z_to_bv 64 p) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2ce8))) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 p) x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x24c0))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RH RN RP RB DJ HR MI K0 K1.
  pose proof (rw_cells_bound _ _ _ _ RH) as BH. pose proof (rw_cells_bound _ _ _ _ RP) as BP.
  pose proof (rw_cells_bound _ _ _ _ RB) as BB. cbn [cells_size csize] in BH, BP, BB.
  pose proof (munch_refl [(p, p + 4); (p + 8, p + 24)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep.
  rewrite (sx32_small hv) by lia.
  destruct (Z.eqb_spec hv 0) as [E|E].
  - subst hv. br_t B1. eapply K0; reflexivity.
  - br_f_by B1 ltac:(brtac41).
     
    zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep.
     
    zstep. zstep.
    eapply K1; [exact E | exact RH | exact RN | exact RP | exact MU | exact WM | exact MI].
Qed.

 
Lemma seg41_mac0 : forall (Q : machine_state -> Prop) (p : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m p [C4 (Z_to_bv 64 0)] ->
  (forall z10 : word,
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 z10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 p) x19 x20 x21
                           x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2cdc))) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 p) x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x24c0))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RH K0.
  zstep. zstep.
  rewrite (sx32_small 0) by lia.
  br_t B1. apply K0.
Qed.

 


 
Lemma seg41_r1 : forall (Q : machine_state -> Prop) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x10 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 1) x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2cec))) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xfd4))) fc None m (seg_rom psegsS)).
Proof. intros until x31. intros K. zstep. zstep. zstep. exact K. Qed.

Lemma seg41_r0 : forall (Q : machine_state -> Prop) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x10 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2ce8))) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2ce4))) fc None m (seg_rom psegsS)).
Proof. intros until x31. intros K. zstep. exact K. Qed.

 
 
 
Lemma seg41_call1 : forall (Q : machine_state -> Prop) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xfd4))) x2 x3 x4 x5 x6 x7 x8 x9 x18 x11 x12 x13 x14 x15
                        x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 AddrPS.f_gzgetc) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xfcc))) fc None m (seg_rom psegsS)).
Proof. intros until x31. intros K. zstep. zstep. exact K. Qed.

Lemma seg41_call0 : forall (Q : machine_state -> Prop) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2ce4))) x2 x3 x4 x5 x6 x7 x8 x9 x18 x11 x12 x13 x14 x15
                        x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 AddrPS.f_gzgetc) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2cdc))) fc None m (seg_rom psegsS)).
Proof. intros until x31. intros K. zstep. zstep. exact K. Qed.

Lemma seg41_s3z : forall (Q : machine_state -> Prop) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 0) x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2cec))) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2ce8))) fc None m (seg_rom psegsS)).
Proof. intros until x31. intros K. zstep. exact K. Qed.

 
 
 
Lemma seg41_err : forall (Q : machine_state -> Prop) (SP : Z) (loc : list byte) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m SP [CB 232 loc] -> mem_inv psegsS m ->
  (forall m' : mem,
     rw_cells psegsS m' SP [CB 112 (firstn 112 loc); C4 (Z_to_bv 64 0); CB 116 (skipn 116 loc)] ->
     rw_cells psegsS m' (SP + 112) [C4 (Z_to_bv 64 0)] ->
     munch [(SP + 112, SP + 116)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2cfc))) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x18
                           (Z_to_bv 64 (SP + 112)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
                           x30 x31)
                      FR (Z_to_bv 64 AddrPS.f_gzerror) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2cec))) fc None m (seg_rom psegsS)).
Proof.
  intros Q SP loc m FR fc x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    x28 x29 x30 x31 LOC MI K.
  pose proof (munch_refl [(SP + 112, SP + 116)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  zstep. zstep. zstep. zstep.
  pose proof (rw_cells_mid37 _ _ [CB 112 (firstn 112 loc)] (C4 (Z_to_bv 64 0)) [CB 116 (skipn 116 loc)] LOC) as C112.
  cbn [cells_size csize] in C112.
  eapply K; [exact LOC | exact C112 | exact MU | exact WM | exact MI].
Qed.

 
 
 
Lemma seg41_eof : forall (Q : machine_state -> Prop) (SP e : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m (SP + 112) [C4 (Z_to_bv 64 e)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2d08))) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x18
                        x11 x12 x13 x14 x15 x16 x17 x18 x19 (sx32 (Z_to_bv 64 e)) x21 x22 x23 x24 x25 x26 x27 x28 x29
                        x30 x31)
                   FR (Z_to_bv 64 AddrPS.f_gzeof) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2cfc))) fc None m (seg_rom psegsS)).
Proof.
  intros Q SP e m FR fc x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    x28 x29 x30 x31 C K.
  zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma seg41_note : forall (Q : machine_state -> Prop) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2d28))) x2 x3 x4 x5 x6 x7 x8 x9 x8
                        (Z_to_bv 64 AddrPS.a_dsl_step_74) x19 x9 x20 x10 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
                   FR (Z_to_bv 64 P_vnote.P_DSL_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2d08))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  exact K.
Qed.

 
 
 
Lemma seg41_tail : forall (Q : machine_state -> Prop) (c : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= c < 2^31 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if c <? 0 then 1 else 0)) x10 x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 c) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2d28))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros R K.
  zstep. zstep.
  assert (W : bv_wrap 32 (Z.land c 18446744073709551615) = c mod 2^32).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with (2^32). Z.div_mod_to_equations; lia. }
  rewrite W, Z.shiftr_div_pow2 by lia.
  assert (D : (c mod 2^32) / 2^31 = if c <? 0 then 1 else 0)
    by (destruct (Z.ltb_spec c 0); Z.div_mod_to_equations; lia).
  rewrite D. destruct (c <? 0); exact K.
Qed.

 
 
 
Module Fmt41.
  Import Strings.String.
  Open Scope string_scope.
  Definition FMT41 : list Z := str "gz_getc v=%u c=%d err=%d eof=%d" ++ [10; 0].
  Definition line41 (v : N) (c er ef : Z) : list Z :=
    s"gz_getc v=" ++ udecN v ++ s" c=" ++ sdecZ c ++ s" err=" ++ sdecZ er ++ s" eof=" ++ sdecZ ef ++ [10].
  Lemma line41_renders : forall (v : N) (c er ef : Z), Z.of_N v < 2^31 -> -2^31 <= c < 2^31 -> -2^31 <= er < 2^31 ->
    -2^31 <= ef < 2^31 -> renders FMT41 [PA_u (Z.of_N v); PA_i c; PA_i er; PA_i ef] (line41 v c er ef).
  Proof. intros v c er ef V C E F. unfold FMT41, line41. pp_line. Qed.
End Fmt41.

Lemma line41_len : forall v c er ef, (1 <= length (udecN v) <= 20)%nat -> 1 <= zlength (Fmt41.line41 v c er ef) <= 239.
Proof.
  intros v c er ef LU. unfold Fmt41.line41, zlength. cbv delta [DslBytes.byte] in *.
  pose proof (PA_model.sdecZ_length c) as L1. pose proof (PA_model.sdecZ_length er) as L2.
  pose proof (PA_model.sdecZ_length ef) as L3. cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (udecN v). generalize dependent (sdecZ c). generalize dependent (sdecZ er).
  generalize dependent (sdecZ ef). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma line41_bytes : forall v c er ef, Forall (fun ch => 0 <= ch < 256) (udecN v) ->
  Forall (fun ch => 0 <= ch < 256) (Fmt41.line41 v c er ef).
Proof.
  intros v c er ef BU. unfold Fmt41.line41.
  repeat first [exact BU| apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

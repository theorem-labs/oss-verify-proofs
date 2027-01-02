(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation wz z := (Z_to_bv 64 z).

 
Definition S46_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x1de4)).       
Definition S46_RET_HGET : Z := (addr! (AddrPS.f_dsl_step + 0x1df4)).    
Definition S46_RET_U16 : Z := (addr! (AddrPS.f_dsl_step + 0x1e00)).     
Definition S46_RET_PUTC : Z := (addr! (AddrPS.f_dsl_step + 0x1e18)).    
Definition S46_RET_GZERR : Z := (addr! (AddrPS.f_dsl_step + 0x1e2c)).   
Definition S_T46_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x1e40)).     
Definition S_T46_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x1e48)).  
Definition S_DEPI46 : Z := (addr! (AddrPS.f_dsl_step + 0x37a4)).        
Definition S46_FMT : Z := AddrPS.a_dsl_step_46.    

 
Lemma srlw31_sign : forall r, -2^31 <= r < 2^31 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 (r mod 18446744073709551616)) 31) = (if r <? 0 then 1 else 0).
Proof.
  intros r Hr. unfold bv_wrap at 1.
  destruct (Z.ltb_spec r 0) as [Hn|Hp].
  - assert (E : (r mod 18446744073709551616) mod bv_modulus 32 = r + 4294967296).
    { unfold bv_modulus. cbn. Z.div_mod_to_equations. lia. }
    rewrite E, Z.shiftr_div_pow2 by lia.
    replace ((r + 4294967296) / 2 ^ 31) with 1 by (Z.div_mod_to_equations; lia).
    vm_compute. reflexivity.
  - assert (E : (r mod 18446744073709551616) mod bv_modulus 32 = r).
    { unfold bv_modulus. cbn. Z.div_mod_to_equations. lia. }
    rewrite E, Z.shiftr_div_pow2 by lia.
    replace (r / 2 ^ 31) with 0 by (Z.div_mod_to_equations; lia).
    vm_compute. reflexivity.
Qed.

 
Lemma s_a46_c0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (wz S46_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 x8 (wz 5) (wz 0) x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (wz AddrPS.f_dsl_hget) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
         F (wz S46_ENTRY) fc None m (seg_rom psegsS)).
Proof. intros until x31. intros K. unfold S46_ENTRY, S46_RET_HGET in *. do 4 zstep. exact K. Qed.

 
Lemma s_a46_c1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (wz S46_RET_U16) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                        x18 x10 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (wz AddrPS.f_dsl_u16) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
         F (wz S46_RET_HGET) fc None m (seg_rom psegsS)).
Proof. intros until x31. intros K. unfold S46_RET_HGET, S46_RET_U16 in *. do 3 zstep. exact K. Qed.

 
Lemma s_a46_c2n : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz 0) x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
         F (wz S_DEPI46) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz 0) x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
         F (wz S46_RET_U16) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S46_RET_U16, S_DEPI46 in *.
  zstep. first [br_f G; try clear G | if_false]. zstep. exact K.
Qed.

 
Lemma s_a46_c2c : forall (Q : machine_state -> Prop) (f : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < f < 2^64 ->
  evt psegsS Q (MS (mkR (wz S46_RET_PUTC) x2 x3 x4 x5 x6 x7 x8 x9 (wz f) x10 x12 x13 x14 x15 x16 x17 x10 (wz f) x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
         F (wz AddrPS.f_gzputc) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz f) x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
         F (wz S46_RET_U16) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros FR K. unfold S46_RET_U16, S46_RET_PUTC in *.
  zstep. first [br_t G; try clear G | if_true]. do 4 zstep. exact K.
Qed.

 
Lemma s_t46_t1 : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= r < 2^31 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (if r <? 0 then 1 else 0)) x10 x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (wz S_DEPI46) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz r) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                        x27 x28 x29 x30 x31)
         F (wz S_T46_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RR K. unfold S_T46_RET_NOTE, S_DEPI46 in *.
  do 3 zstep. rewrite (srlw31_sign r RR). exact K.
Qed.

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From Stdlib Require Import Strings.String.
From Stdlib Require Import List.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_vnote.             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_model.            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.       
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import HStoreKitS.   
Import ListNotations.
Open Scope Z_scope.

Lemma S_DEPI46_eq : S_DEPI46 = S_DEPI.
Proof. vm_compute. reflexivity. Qed.



Lemma seg46_err : forall (Q : machine_state -> Prop) (SP : Z) (loc : list BvBase.byte) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m SP [CB 232 loc] -> mem_inv psegsS m ->
  (forall m' : mem,
     rw_cells psegsS m' SP [CB 112 (firstn 112 loc); C4 (Z_to_bv 64 0); CB 116 (skipn 116 loc)] ->
     rw_cells psegsS m' (SP + 112) [C4 (Z_to_bv 64 0)] ->
     munch [(SP + 112, SP + 116)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S46_RET_GZERR) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x10 x19
                           (Z_to_bv 64 (SP + 112)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
                           x30 x31)
                      FR (Z_to_bv 64 AddrPS.f_gzerror) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S46_RET_PUTC) fc None m (seg_rom psegsS)).
Proof.
  intros Q SP loc m FR fc x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    x28 x29 x30 x31 LOC MI K.
  unfold S46_RET_PUTC, S46_RET_GZERR in *.
  pose proof (munch_refl [(SP + 112, SP + 116)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  zstep. zstep. zstep. zstep. zstep.
  pose proof (rw_cells_mid37 _ _ [CB 112 (firstn 112 loc)] (C4 (Z_to_bv 64 0)) [CB 116 (skipn 116 loc)] LOC) as C112.
  cbn [cells_size csize] in C112.
  eapply K; [exact LOC | exact C112 | exact MU | exact WM | exact MI].
Qed.



Lemma seg46_note : forall (Q : machine_state -> Prop) (SP e : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m (SP + 112) [C4 (Z_to_bv 64 e)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_T46_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8
                        (Z_to_bv 64 S46_FMT) x18 x9 (sx32 (Z_to_bv 64 e)) x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 P_vnote.P_DSL_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S46_RET_GZERR) fc None m (seg_rom psegsS)).
Proof.
  intros Q SP e m FR fc x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    x28 x29 x30 x31 C K.
  unfold S46_RET_GZERR, S_T46_RET_NOTE, S46_FMT in *.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  exact K.
Qed.

 
Definition FMT46 : list Z := str "gz_putc c=%d rc=%d err=%d" ++ [10; 0].
Definition line46 (cv rv er : Z) : list Z :=
  s"gz_putc c=" ++ sdecZ cv ++ s" rc=" ++ sdecZ rv ++ s" err=" ++ sdecZ er ++ [10].
Lemma line46_renders : forall cv rv er, -2^31 <= cv < 2^31 -> -2^31 <= rv < 2^31 -> -2^31 <= er < 2^31 ->
  renders FMT46 [PA_i cv; PA_i rv; PA_i er] (line46 cv rv er).
Proof. intros cv rv er R1 R2 R3. unfold FMT46, line46. pp_line. Qed.
Lemma line46_len : forall cv rv er, 1 <= zlength (line46 cv rv er) <= 239.
Proof.
  intros cv rv er. unfold line46, zlength. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length cv) as L1. pose proof (PA_model.sdecZ_length rv) as L2.
  pose proof (PA_model.sdecZ_length er) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (sdecZ cv). generalize dependent (sdecZ rv). generalize dependent (sdecZ er). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma line46_bytes : forall cv rv er, Forall (fun ch => 0 <= ch < 256) (line46 cv rv er).
Proof.
  intros. unfold line46.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

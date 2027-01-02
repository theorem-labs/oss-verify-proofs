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

 
 
 
Ltac rdbyte38 payload prog pc PB :=
  let bb := fresh "bb" in let NB := fresh "NB" in let ZB := fresh "ZB" in let RD := fresh "RD" in
  destruct (nth_error_in payload pc ltac:(lia) ltac:(lia)) as (bb & NB & ZB);
  pose proof (u8ro_read psegsS _ prog payload pc bb (wa (prog + pc)) PB NB ltac:(lia) eq_refl) as RD;
  pose proof (zbyte_at_range payload pc);
  zstep; cbn beta; rewrite <- ZB; clear RD NB ZB bb.
 
Ltac modn38_byte b n :=
  match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
    let Fb := (eval pattern b in (Z.land e 255)) in
    lazymatch Fb with (fun _ => ?c) _ => fail | _ => idtac end;
    lazymatch Fb with ?f _ =>
      let E := fresh "EMOD" in
      pose proof (byte_cases (fun x => Z.eqb (f x) (x mod n)) ltac:(vm_compute; reflexivity) b ltac:(lia)) as E;
      cbv beta in E; apply Z.eqb_eq in E; rewrite E; clear E
    end
  end.

Lemma set_pc_same38 : forall v, set_pc v (mv_pc v) = v.
Proof. intros v. destruct v. reflexivity. Qed.

 
 
 
Lemma seg38_c1 : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (P : list byte) (m : mem) (FR : bvmap 5 word)
    (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre vA v P ->
  (forall (m' : mem) (z12 z13 z14 : word),
     VAT psegsS m' vA (set_pc v (u8_pc v)) -> mem_inv psegsS m' -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (u8_pc v))
                           z12 z13 z14 x15 x16 x17 x10 (Z_to_bv 64 (-2)) (Z_to_bv 64 (u8_val v P mod 14 - 2)) x21 x22 x23
                           x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x260c))) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x1a8c))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V PB MI PRE K.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
  unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  vat_open V.
   
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  2: {  
    br_t B1. try clear B1. zstep.
    unfold u8_pc, u8_val in K. rewrite (proj2 (Z.ltb_ge (mv_pc v) (mv_frame_end v)) GE1) in K.
    rewrite set_pc_same38 in K. cbn [Z.modulo] in K.
    eapply K; [vat_close; exact V| exact MI| exact MU| exact WM]. }
  br_f B1. try clear B1.
   
  zstep. zstep. zstep. zstep. rdbyte38 P (mv_prog v) (mv_pc v) PB.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  modn38_byte (zbyte_at P (mv_pc v)) 14.
   
  zstep. zstep.
  unfold u8_pc, u8_val in K. rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1) in K.
  eapply K; [unfold set_pc; vat_close; exact V| exact MI| exact MU| exact WM].
Qed.

 
 
 
Lemma seg38_c2 : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (P : list byte) (m : mem) (FR : bvmap 5 word)
    (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre vA v P ->
  (forall (m' : mem) (z10 z11 z12 : word),
     VAT psegsS m' vA (set_pc v (u8_pc v)) -> mem_inv psegsS m' -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 z10 z11 z12 x13 x14 x15 x16 x17 x18
                           (Z_to_bv 64 (u8_val v P mod 9 - 2)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2644))) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v)) x12
                        x13 x14 x15 x16 x17 x18 (Z_to_bv 64 (-2)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x260c))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V PB MI PRE K.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
  unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  vat_open V.
   
  zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  2: {  
    br_t B1. try clear B1.
    unfold u8_pc, u8_val in K. rewrite (proj2 (Z.ltb_ge (mv_pc v) (mv_frame_end v)) GE1) in K.
    rewrite set_pc_same38 in K. cbn [Z.modulo] in K.
    eapply K; [vat_close; exact V| exact MI| exact MU| exact WM]. }
  br_f B1. try clear B1.
   
  zstep. zstep. zstep. zstep. rdbyte38 P (mv_prog v) (mv_pc v) PB.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  modn38_byte (zbyte_at P (mv_pc v)) 9.
   
  zstep.
  unfold u8_pc, u8_val in K. rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1) in K.
  eapply K; [unfold set_pc; vat_close; exact V| exact MI| exact MU| exact WM].
Qed.

 
Local Ltac brtac38 := Z.div_mod_to_equations; lia.

 
 
 
Lemma seg38_br : forall (Q : machine_state -> Prop) (s2v : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= s2v < 2^64 ->
  (s2v = 0 -> evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 s2v) x19 x20 x21
                                    x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                               FR (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (s2v <> 0 -> evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 s2v) x19 x20 x21
                                     x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                                FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x264c))) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 s2v) x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2644))) fc None m (seg_rom psegsS)).
Proof.
  intros Q s2v m FR fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
    x29 x30 x31 R K0 K1.
  zstep.
  destruct (Z.eqb_spec s2v 0) as [E|E].
  - subst s2v. br_f B. zstep. apply K0. reflexivity.
  - br_t_by B ltac:(brtac38). apply K1. exact E.
Qed.

 
 
 
Lemma seg38_call : forall (Q : machine_state -> Prop) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x265c))) x2 x3 x4 x5 x6 x7 x8 x9 x18 x20 x19 x13 x14 x15
                        x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 AddrPS.f_gzsetparams) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x264c))) fc None m (seg_rom psegsS)).
Proof.
  intros Q m FR fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
    x29 x30 x31 K.
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma seg38_err : forall (Q : machine_state -> Prop) (SP : Z) (loc : list byte) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m SP [CB 232 loc] -> mem_inv psegsS m ->
  (forall m' : mem,
     rw_cells psegsS m' SP [CB 112 (firstn 112 loc); C4 (Z_to_bv 64 0); CB 116 (skipn 116 loc)] ->
     rw_cells psegsS m' (SP + 112) [C4 (Z_to_bv 64 0)] ->
     munch [(SP + 112, SP + 116)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2670))) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x10 x18
                           (Z_to_bv 64 (SP + 112)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
                           x30 x31)
                      FR (Z_to_bv 64 AddrPS.f_gzerror) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x265c))) fc None m (seg_rom psegsS)).
Proof.
  intros Q SP loc m FR fc x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    x28 x29 x30 x31 LOC MI K.
  pose proof (munch_refl [(SP + 112, SP + 116)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  zstep. zstep. zstep. zstep. zstep.
  pose proof (rw_cells_mid37 _ _ [CB 112 (firstn 112 loc)] (C4 (Z_to_bv 64 0)) [CB 116 (skipn 116 loc)] LOC) as C112.
  cbn [cells_size csize] in C112.
  eapply K; [exact LOC | exact C112 | exact MU | exact WM | exact MI].
Qed.

 
 
 
Lemma seg38_note : forall (Q : machine_state -> Prop) (SP e : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m (SP + 112) [C4 (Z_to_bv 64 e)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2690))) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8
                        (Z_to_bv 64 AddrPS.a_dsl_step_60) x20 x19 x9 (sx32 (Z_to_bv 64 e)) x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 P_vnote.P_DSL_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2670))) fc None m (seg_rom psegsS)).
Proof.
  intros Q SP e m FR fc x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    x28 x29 x30 x31 C K.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  exact K.
Qed.

 
 
 
Lemma seg38_tail : forall (Q : machine_state -> Prop) (rv : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^63 <= rv < 2^63 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rv =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17 x18
                        x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rv) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2690))) fc None m (seg_rom psegsS)).
Proof.
  intros Q rv m FR fc x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
    x29 x30 x31 R K.
  zstep. zstep.
   
  replace (Z.b2z (0 <? Z.land rv 18446744073709551615)) with (if rv =? 0 then 0 else 1); [exact K|].
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.eqb_spec rv 0) as [->|E]; [reflexivity|].
  assert (P0 : 0 < rv mod 2^64) by (Z.div_mod_to_equations; lia).
  destruct (Z.ltb_spec 0 (rv mod 2^64)); [reflexivity| lia].
Qed.

 
 
 
Definition FMT38 : list Z := str "gz_setparams lvl=%d st=%d rc=%d err=%d" ++ [10; 0].
Definition line38 (lv st rv er : Z) : list Z :=
  s"gz_setparams lvl=" ++ sdecZ lv ++ s" st=" ++ sdecZ st ++ s" rc=" ++ sdecZ rv ++ s" err=" ++ sdecZ er ++ [10].
Lemma line38_renders : forall lv st rv er, -2^31 <= lv < 2^31 -> -2^31 <= st < 2^31 -> -2^31 <= rv < 2^31 ->
  -2^31 <= er < 2^31 -> renders FMT38 [PA_i lv; PA_i st; PA_i rv; PA_i er] (line38 lv st rv er).
Proof. intros lv st rv er R1 R2 R3 R4. unfold FMT38, line38. pp_line. Qed.
Lemma line38_len : forall lv st rv er, 1 <= zlength (line38 lv st rv er) <= 239.
Proof.
  intros lv st rv er. unfold line38, zlength. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length lv) as L1. pose proof (PA_model.sdecZ_length st) as L2.
  pose proof (PA_model.sdecZ_length rv) as L3. pose proof (PA_model.sdecZ_length er) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (sdecZ lv). generalize dependent (sdecZ st). generalize dependent (sdecZ rv).
  generalize dependent (sdecZ er). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma line38_bytes : forall lv st rv er, Forall (fun ch => 0 <= ch < 256) (line38 lv st rv er).
Proof.
  intros. unfold line38.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

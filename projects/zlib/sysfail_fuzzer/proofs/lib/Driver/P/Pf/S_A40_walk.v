(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
Import -(notations) GzStateS.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzqStmtPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS hget0_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import HStoreKitS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
Ltac rdbyteS40 payload prog pc PB :=
  let bb := fresh "bb" in let NB := fresh "NB" in let ZB := fresh "ZB" in let RD := fresh "RD" in
  destruct (nth_error_in payload pc ltac:(lia) ltac:(lia)) as (bb & NB & ZB);
  pose proof (u8ro_read psegsS _ prog payload pc bb (wa (prog + pc)) PB NB ltac:(lia) eq_refl) as RD;
  pose proof (zbyte_at_range payload pc);
  zstep; cbn beta; rewrite <- ZB; clear RD NB ZB bb.
 
Ltac mod17_byte b :=
  match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
    let Fb := (eval pattern b in (Z.land e 255)) in
    lazymatch Fb with (fun _ => ?c) _ => fail | _ => idtac end;
    lazymatch Fb with ?f _ =>
      let E := fresh "E17" in
      pose proof (byte_cases (fun x => Z.eqb (f x) (x mod 17)) ltac:(vm_compute; reflexivity) b ltac:(lia)) as E;
      cbv beta in E; apply Z.eqb_eq in E; rewrite E; clear E
    end
  end.

Lemma set_pc_same40 : forall v, set_pc v (mv_pc v) = v.
Proof. intros v. destruct v. reflexivity. Qed.

 
Lemma seg40_choice : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (P : list byte) (m : mem) (FR : bvmap 5 word)
    (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre vA v P ->
  (forall (m' : mem) (z10 z11 z12 : word),
     VAT psegsS m' vA (set_pc v (u8_pc v)) -> mem_inv psegsS m' -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 z10 z11 z12 x13 x14 x15 x16 x17 x10 x19
                           (Z_to_bv 64 (u8_val v P mod 17)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xa58))) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xa14))) fc None m (seg_rom psegsS)).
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
    br_t B1. try clear B1.
    replace (Z_to_bv 64 0) with (Z_to_bv 64 (u8_val v P mod 17))
      by (unfold u8_val; rewrite (proj2 (Z.ltb_ge (mv_pc v) (mv_frame_end v)) GE1); reflexivity).
    eapply K.
    - unfold u8_pc. rewrite (proj2 (Z.ltb_ge (mv_pc v) (mv_frame_end v)) GE1). rewrite set_pc_same40. vat_close. exact V.
    - exact MI.
    - exact MU.
    - exact WM. }
  br_f B1. try clear B1.
   
  zstep. zstep. zstep. zstep. rdbyteS40 P (mv_prog v) (mv_pc v) PB.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  mod17_byte (zbyte_at P (mv_pc v)).
  replace (zbyte_at P (mv_pc v) mod 17) with (u8_val v P mod 17)
    by (unfold u8_val; rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1); reflexivity).
  eapply K.
  - unfold u8_pc. rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1). unfold set_pc. vat_close. exact V.
  - exact MI.
  - exact MU.
  - exact WM.
Qed.

 
Local Ltac brtac40 := Z.div_mod_to_equations; lia.

 
Lemma seg40_u16 : forall (Q : machine_state -> Prop) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xa60))) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16
                        x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 AddrPS.f_dsl_u16) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xa58))) fc None m (seg_rom psegsS)).
Proof. intros until x31. intros K. zstep. zstep. exact K. Qed.

 
Lemma seg40_flag : forall (Q : machine_state -> Prop) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xa6c))) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16
                        x17 x18 x19 x20 x10 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 AddrPS.f_dsl_flag) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xa60))) fc None m (seg_rom psegsS)).
Proof. intros until x31. intros K. zstep. zstep. zstep. exact K. Qed.

 
Lemma seg40_null : forall (Q : machine_state -> Prop) (s2v : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= s2v < 2^64 ->
  (s2v = 0 -> evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 s2v) x19 x20 x21
                                    x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                               FR (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (s2v <> 0 -> evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 s2v) x19 x20 x21
                                     x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                                FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xa74))) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 s2v) x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xa6c))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros R K0 K1.
  zstep.
  destruct (Z.eqb_spec s2v 0) as [E|E].
  - subst s2v. br_f B. zstep. apply K0. reflexivity.
  - br_t_by B ltac:(brtac40). apply K1. exact E.
Qed.



Lemma seg40_ov : forall (Q : machine_state -> Prop) (fv : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  fv = 0 \/ fv = 1 ->
  (fv = 0 -> evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fv) x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 fv)
                                   x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                              FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2928))) fc None m (seg_rom psegsS))) ->
  (fv = 1 -> evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) (Z_to_bv 64 fv) x11 x12 x13 x14 x15 x16 x17 x18
                                   (Z_to_bv 64 fv) (Z_to_bv 64 0) (Z_to_bv 64 (2^32 + 1)) (Z_to_bv 64 (2^32)) x23 x24 x25 x26
                                   x27 x28 x29 x30 x31)
                              FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31b8))) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fv) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xa74))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros R K0 K1.
  zstep. zstep.
  destruct R as [-> | ->].
  - br_f B. zstep. apply K0. reflexivity.
  - br_t_by B ltac:(brtac40). zstep. zstep. zstep. zstep. zstep. zstep. apply K1. reflexivity.
Qed.

 
Lemma seg40_fread : forall (Q : machine_state -> Prop) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31d0))) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 AddrPS.d_sc_io)
                        x21 x22 x18 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 AddrPS.f_gzfread) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31b8))) fc None m (seg_rom psegsS)).
Proof. intros until x31. intros K. zstep. zstep. zstep. zstep. zstep. zstep. exact K. Qed.

 
Lemma seg40_err : forall (Q : machine_state -> Prop) (SP : Z) (loc : list byte) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m SP [CB 232 loc] -> mem_inv psegsS m ->
  (forall m' : mem,
     rw_cells psegsS m' SP [CB 112 (firstn 112 loc); C4 (Z_to_bv 64 0); CB 116 (skipn 116 loc)] ->
     rw_cells psegsS m' (SP + 112) [C4 (Z_to_bv 64 0)] ->
     munch [(SP + 112, SP + 116)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31e4))) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x18
                           (Z_to_bv 64 (SP + 112)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x10 x25 x26 x27 x28 x29
                           x30 x31)
                      FR (Z_to_bv 64 AddrPS.f_gzerror) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31d0))) fc None m (seg_rom psegsS)).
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

 
Lemma seg40_eof : forall (Q : machine_state -> Prop) (SP e : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m (SP + 112) [C4 (Z_to_bv 64 e)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31f0))) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x18 x11 x12
                        x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (sx32 (Z_to_bv 64 e)) x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 AddrPS.f_gzeof) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31e4))) fc None m (seg_rom psegsS)).
Proof.
  intros Q SP e m FR fc x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    x28 x29 x30 x31 C K.
  zstep. zstep. zstep. exact K.
Qed.



Lemma seg40_note : forall (Q : machine_state -> Prop) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x3218))) x2 x3 x4 x5 x6 x7 x8 x9 x8
                        (Z_to_bv 64 AddrPS.a_dsl_step_81) x20 x9 x19 x24 x23 x10 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                        x29 x30 x31)
                   FR (Z_to_bv 64 P_vnote.P_DSL_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31f0))) fc None m (seg_rom psegsS)).
Proof. intros until x31. intros K. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K. Qed.



Lemma q4097 : forall u, 0 <= u < 65536 ->
  Z.shiftr (Z.land (Z.shiftr (Z.land (Z.shiftl u 48) 18446744073709551615 * 4293984256) 64) 18446744073709551615) 28
  = u / 4097.
Proof.
  intros u R.
  change 18446744073709551615 with (Z.ones 64).
  rewrite Z.shiftl_mul_pow2 by lia.
  rewrite !Z.land_ones by lia.
  rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ 48) with 281474976710656. change (2 ^ 64) with 18446744073709551616. change (2 ^ 28) with 268435456.
  rewrite (Z.mod_small (u * 281474976710656)) by lia.
  replace (u * 281474976710656 * 4293984256 / 18446744073709551616) with (u * 65521).
  2: { replace (u * 281474976710656 * 4293984256) with (u * 65521 * 18446744073709551616) by ring.
       rewrite Z.div_mul by lia. reflexivity. }
  rewrite (Z.mod_small (u * 65521)) by lia.
  Z.div_mod_to_equations. lia.
Qed.

Lemma lor4097 : forall q, 0 <= q < 16 -> Z.lor (Z.land (Z.shiftl q 12) 18446744073709551615) q = q * 4097.
Proof.
  intros q R.
  assert (H : q = 0 \/ q = 1 \/ q = 2 \/ q = 3 \/ q = 4 \/ q = 5 \/ q = 6 \/ q = 7 \/ q = 8 \/ q = 9 \/ q = 10 \/ q = 11
              \/ q = 12 \/ q = 13 \/ q = 14 \/ q = 15) by lia.
  repeat (destruct H as [-> | H]; [reflexivity |]). subst q. reflexivity.
Qed.

Lemma low4097 : forall u, 0 <= u < 65536 ->
  Z.land (Z.land (u + - (u / 4097 * 4097)) 18446744073709551615) 65535 = u mod 4097.
Proof.
  intros u R.
  replace (u + - (u / 4097 * 4097)) with (u mod 4097) by (rewrite (Z.mod_eq u 4097) by lia; ring).
  pose proof (Z.mod_pos_bound u 4097 ltac:(lia)) as B.
  change 18446744073709551615 with (Z.ones 64). change 65535 with (Z.ones 16).
  rewrite !Z.land_ones by lia.
  change (2 ^ 64) with 18446744073709551616. change (2 ^ 16) with 65536.
  rewrite (Z.mod_small (u mod 4097) 18446744073709551616) by lia.
  rewrite (Z.mod_small (u mod 4097) 65536) by lia.
  reflexivity.
Qed.

 
Lemma divuw32768 : forall c, 1 <= c < 17 -> v_divuw (Z_to_bv 64 32768) (Z_to_bv 64 c) = Z_to_bv 64 (32768 / c).
Proof.
  intros c R.
  assert (H : c = 1 \/ c = 2 \/ c = 3 \/ c = 4 \/ c = 5 \/ c = 6 \/ c = 7 \/ c = 8 \/ c = 9 \/ c = 10 \/ c = 11 \/ c = 12
              \/ c = 13 \/ c = 14 \/ c = 15 \/ c = 16) by lia.
  repeat (destruct H as [-> | H]; [vm_compute; reflexivity |]). subst c. vm_compute. reflexivity.
Qed.



Definition clamp40 (u c : Z) : Z :=
  let n := u mod 4097 in if c =? 0 then n else if n * c <? 32769 then n else 32768 / c.



Lemma seg40_clamp : forall (Q : machine_state -> Prop) (u c : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= u < 65536 -> 0 <= c < 17 ->
  (forall z10 z11 z12 : word,
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (clamp40 u c)) z10 z11 z12 x13 x14 x15 x16 x17 x18 x19
                           (Z_to_bv 64 c) (Z_to_bv 64 c) (Z_to_bv 64 (clamp40 u c)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31b8))) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 c) (Z_to_bv 64 u)
                        x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2928))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RU RC K.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (q4097 u RU).
  rewrite (lor4097 (u / 4097)) by (Z.div_mod_to_equations; lia).
  rewrite (low4097 u RU).
  pose proof (Z.mod_pos_bound u 4097 ltac:(lia)) as NB.
  zstep.
  destruct (Z.eqb_spec c 0) as [E|E].
  -  
    subst c. br_t B. zstep. zstep. exact (K _ _ _).
  - br_f_by B ltac:(brtac40).
     
    zstep. zstep. zstep.
    assert (PB : 0 <= u mod 4097 * c < 4097 * 17) by nia.
    destruct (Z.ltb_spec (u mod 4097 * c) 32769) as [LT|GE].
    + assert (CL : clamp40 u c = u mod 4097)
        by (unfold clamp40; rewrite (proj2 (Z.eqb_neq c 0) E), (proj2 (Z.ltb_lt _ _) LT); reflexivity).
      rewrite CL in K.
      set (p := u mod 4097 * c) in *.
      zstep. br_t_by B2 ltac:(brtac40).
       
      zstep. zstep. zstep. exact (K _ _ _).
    + assert (CL : clamp40 u c = 32768 / c)
        by (unfold clamp40; rewrite (proj2 (Z.eqb_neq c 0) E), (proj2 (Z.ltb_ge _ _) GE); reflexivity).
      rewrite CL in K.
      set (p := u mod 4097 * c) in *.
      zstep. br_f_by B2 ltac:(brtac40).
       
      zstep. rewrite (divuw32768 c ltac:(lia)).
      zstep. zstep. zstep. exact (K _ _ _).
Qed.



Lemma seg40_rep : forall (Q : machine_state -> Prop) (fv rv s5v : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= fv < 2^64 -> 0 <= rv < 2^64 -> 0 <= s5v < 2^64 ->
  ((fv <> 0 \/ rv = 0) ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 fv) x20
                           (Z_to_bv 64 s5v) x22 x23 (Z_to_bv 64 rv) x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x3244))) fc None m (seg_rom psegsS))) ->
  (fv = 0 -> rv <> 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 AddrPS.a_dsl_step_34) (Z_to_bv 64 0)
                           (Z_to_bv 64 AddrPS.d_sc_io) (Z_to_bv 64 (rv * s5v)) x15 x16 x17 x18 (Z_to_bv 64 fv) x20
                           (Z_to_bv 64 s5v) x22 x23 (Z_to_bv 64 rv) x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x323c))) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 fv) x20 (Z_to_bv 64 s5v)
                        x22 x23 (Z_to_bv 64 rv) x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x3218))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RF RR R5 KS KR.
  zstep.
  destruct (Z.eqb_spec fv 0) as [EF|EF].
  2: { br_t_by B ltac:(brtac40). apply KS. left. exact EF. }
  subst fv. br_f B. zstep.
  destruct (Z.eqb_spec rv 0) as [ER|ER].
  - subst rv. br_t B2. apply KS. right. reflexivity.
  - br_f_by B2 ltac:(brtac40).
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    exact (KR eq_refl ER).
Qed.

 
Lemma eqb_ev0 : forall ev, -2^31 <= ev < 2^31 -> bv_eqb (Z_to_bv 64 ev) (Z_to_bv 64 0) = (ev =? 0).
Proof.
  intros ev R. unfold bv_eqb. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616.
  destruct (Z.eqb_spec ev 0) as [-> | NE]; [reflexivity |].
  apply Z.eqb_neq. rewrite Zmod_0_l. Z.div_mod_to_equations. lia.
Qed.

 
Lemma snez5 : forall ev, -2^31 <= ev < 2^31 ->
  Z.b2z (0 <? Z.land (ev + 5) 18446744073709551615) = (if ev =? -5 then 0 else 1).
Proof.
  intros ev R.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  change (2 ^ 64) with 18446744073709551616.
  destruct (Z.eqb_spec ev (-5)) as [-> | NE]; [reflexivity |].
  assert (P : 0 < (ev + 5) mod 18446744073709551616) by (Z.div_mod_to_equations; lia).
  rewrite (proj2 (Z.ltb_lt _ _) P). reflexivity.
Qed.



Definition rc40 (fv rv ev s5v s6v : Z) : Z :=
  if negb (rv =? 0) then 0
  else if fv =? 0 then (if (s6v =? 0) || (s5v =? 0) || (ev =? 0) then 0 else if ev =? -5 then 0 else 1)
  else (if ev =? 0 then 0 else if ev =? -5 then 0 else 1).

 
Lemma seg40_rc : forall (Q : machine_state -> Prop) (fv rv ev s5v s6v : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= fv < 2^64 -> 0 <= rv < 2^64 -> -2^31 <= ev < 2^31 -> 0 <= s5v < 2^64 -> 0 <= s6v < 2^64 ->
  (forall z23 : word,
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (rc40 fv rv ev s5v s6v)) x10 x11 x12 x13 x14 x15 x16 x17 x18
                           (Z_to_bv 64 fv) x20 (Z_to_bv 64 s5v) (Z_to_bv 64 s6v) z23 (Z_to_bv 64 rv) x25 x26 x27 x28 x29
                           x30 x31)
                      FR (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 fv) x20 (Z_to_bv 64 s5v)
                        (Z_to_bv 64 s6v) (Z_to_bv 64 ev) (Z_to_bv 64 rv) x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x3244))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RF RR RE R5 R6 K.
  zstep.
  destruct (Z.eqb_spec rv 0) as [ER|ER].
  2: {  
       br_t_by B ltac:(brtac40). zstep. zstep.
       assert (C : rc40 fv rv ev s5v s6v = 0) by (unfold rc40; rewrite (proj2 (Z.eqb_neq rv 0) ER); reflexivity).
       rewrite C in K. exact (K _). }
  subst rv. br_f B. zstep.
  destruct (Z.eqb_spec fv 0) as [EF|EF].
  -  
    subst fv. br_t B2. zstep. zstep.
    destruct (Z.eqb_spec s6v 0) as [E6|E6].
    + subst s6v. br_t B3. exact (K _).
    + br_f_by B3 ltac:(brtac40). zstep.
      destruct (Z.eqb_spec s5v 0) as [E5|E5].
      * subst s5v. br_t B4.
        assert (C : rc40 0 0 ev 0 s6v = 0) by (unfold rc40; rewrite (proj2 (Z.eqb_neq s6v 0) E6); reflexivity).
        rewrite C in K. exact (K _).
      * br_f_by B4 ltac:(brtac40). zstep.
        destruct (Z.eqb_spec ev 0) as [E7|E7].
        -- subst ev. br_t B5.
           assert (C : rc40 0 0 0 s5v s6v = 0)
             by (unfold rc40; rewrite (proj2 (Z.eqb_neq s6v 0) E6), (proj2 (Z.eqb_neq s5v 0) E5); reflexivity).
           rewrite C in K. exact (K _).
        -- destruct (bv_eqb (Z_to_bv 64 ev) (Z_to_bv 64 0)) eqn:B5.
           { exfalso. rewrite (eqb_ev0 ev RE) in B5. apply Z.eqb_eq in B5. exact (E7 B5). }
            
           zstep. zstep. zstep.
           rewrite (snez5 ev RE).
           assert (C : rc40 0 0 ev s5v s6v = (if ev =? -5 then 0 else 1))
             by (unfold rc40; rewrite (proj2 (Z.eqb_neq s6v 0) E6), (proj2 (Z.eqb_neq s5v 0) E5),
                   (proj2 (Z.eqb_neq ev 0) E7); reflexivity).
           rewrite C in K. exact (K _).
  -  
    br_f_by B2 ltac:(brtac40). zstep.
    destruct (Z.eqb_spec ev 0) as [E7|E7].
    + subst ev. br_t B3. zstep. zstep.
      assert (C : rc40 fv 0 0 s5v s6v = 0) by (unfold rc40; rewrite (proj2 (Z.eqb_neq fv 0) EF); reflexivity).
      rewrite C in K. exact (K _).
    + destruct (bv_eqb (Z_to_bv 64 ev) (Z_to_bv 64 0)) eqn:B3.
      { exfalso. rewrite (eqb_ev0 ev RE) in B3. apply Z.eqb_eq in B3. exact (E7 B3). }
       
      zstep. zstep. zstep. zstep.
      rewrite (snez5 ev RE).
      assert (C : rc40 fv 0 ev s5v s6v = (if ev =? -5 then 0 else 1))
        by (unfold rc40; rewrite (proj2 (Z.eqb_neq fv 0) EF), (proj2 (Z.eqb_neq ev 0) E7); reflexivity).
      rewrite C in K. exact (K _).
Qed.

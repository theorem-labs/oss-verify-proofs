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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).

 
Definition JT48 : list byte :=
  Eval vm_compute in
    map (fun i => match seg_rom psegsS (wa (AddrPS.a_dsl_step_14 + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end)
        (seq 0 32).
Lemma jt48_bytes : forall m, mem_inv psegsS m -> bytes_at psegsS m AddrPS.a_dsl_step_14 JT48.
Proof.
  intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.
Lemma jt48_read : forall m (k : Z), mem_inv psegsS m -> 0 <= k < 8 ->
  ov_read_bytes psegsS m (wa (AddrPS.a_dsl_step_14 + 4 * k)) 4 = Some (firstn 4 (skipn (Z.to_nat (4 * k)) JT48)).
Proof.
  intros m k MI Hk.
  pose proof (bytes_at_ov_read psegsS m AddrPS.a_dsl_step_14 JT48 (Z.to_nat (4 * k)) 4 (jt48_bytes m MI)) as R.
  rewrite Z2Nat.id in R by lia. apply R. cbn [length JT48]. lia.
Qed.

Definition S48_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x714)).
Definition S48_RET_HGET : Z := (addr! (AddrPS.f_dsl_step + 0x724)).
Definition S48_RET_U32 : Z := (addr! (AddrPS.f_dsl_step + 0x770)).
Definition S48_RET_CSTR : Z := (addr! (AddrPS.f_dsl_step + 0x780)).
Definition S48_RET_U16 : Z := (addr! (AddrPS.f_dsl_step + 0x78c)).
Definition S48_RET_MEMSET : Z := (addr! (AddrPS.f_dsl_step + 0x7d8)).
Definition S48_SW : Z := (addr! (AddrPS.f_dsl_step + 0x7e0)).
Definition S48_RET_PFA : Z := (addr! (AddrPS.f_dsl_step + 0x3480)).
Definition S48_RET_PFB : Z := (addr! (AddrPS.f_dsl_step + 0x34a4)).
Definition S48_RET_PF : Z := (addr! (AddrPS.f_dsl_step + 0x34dc)).
Definition S48_RET_GZERR : Z := (addr! (AddrPS.f_dsl_step + 0x34f0)).
Definition S48_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x3510)).
Definition S48_ASTR : Z := AddrPS.d_sc_astr.
Definition S48_JT : Z := AddrPS.a_dsl_step_14.
Definition S48_NFMT : Z := AddrPS.a_dsl_step_95.    

Lemma s48_entry_arm : S48_ENTRY = S_ARM_ENTRY 48.
Proof. vm_compute. reflexivity. Qed.

Lemma set_pc_same48 : forall v, set_pc v (mv_pc v) = v.
Proof. intros v. destruct v. reflexivity. Qed.

Ltac rdbyte48 payload prog pc PB :=
  let bb := fresh "bb" in let NB := fresh "NB" in let ZB := fresh "ZB" in let RD := fresh "RD" in
  destruct (nth_error_in payload pc ltac:(lia) ltac:(lia)) as (bb & NB & ZB);
  pose proof (u8ro_read psegsS _ prog payload pc bb (wa (prog + pc)) PB NB ltac:(lia) eq_refl) as RD;
  pose proof (zbyte_at_range payload pc);
  zstep; cbn beta; rewrite <- ZB; clear RD NB ZB bb.
Ltac modn48_byte b n :=
  match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
    let Fb := (eval pattern b in (Z.land e 255)) in
    lazymatch Fb with (fun _ => ?c) _ => fail | _ => idtac end;
    lazymatch Fb with ?f _ =>
      let E := fresh "EMOD" in
      pose proof (byte_cases (fun x => Z.eqb (f x) (x mod n)) ltac:(vm_compute; reflexivity) b ltac:(lia)) as E;
      cbv beta in E; apply Z.eqb_eq in E; rewrite E; clear E
    end
  end.

 
Lemma s48_s0 : forall (Q : machine_state -> Prop) (vA : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S48_RET_HGET) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 vA) (Z_to_bv 64 5)
                        (Z_to_bv 64 0) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 AddrPS.f_dsl_hget) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S48_ENTRY, S48_RET_HGET in *.
   
  do 4 zstep. exact K.
Qed.

 
Lemma s48_s1 : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (P : list byte) (m : mem) (FR : bvmap 5 word)
    (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre vA v P ->
  (forall (m' : mem) (z11 z12 : word),
     VAT psegsS m' vA (set_pc v (u8_pc v)) -> mem_inv psegsS m' -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S48_RET_U32) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 vA) z11 z12 x13 x14 x15
                           x16 x17 x10 (Z_to_bv 64 (u8_val v P mod 9)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 AddrPS.f_dsl_u32) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_RET_HGET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V PB MI PRE K. unfold S48_RET_HGET, S48_RET_U32 in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
  unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  vat_open V.
   
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  2: { br_t B1. try clear B1.
     
    zstep. zstep.
    unfold u8_pc, u8_val in K. rewrite (proj2 (Z.ltb_ge (mv_pc v) (mv_frame_end v)) GE1) in K.
    rewrite set_pc_same48 in K. cbn [Z.modulo] in K.
    eapply K; [vat_close; exact V| exact MI| exact MU| exact WM]. }
  br_f B1. try clear B1.
   
  zstep. zstep. zstep. zstep. rdbyte48 P (mv_prog v) (mv_pc v) PB.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  modn48_byte (zbyte_at P (mv_pc v)) 9.
   
  zstep. zstep.
  unfold u8_pc, u8_val in K. rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1) in K.
  eapply K; [unfold set_pc; vat_close; exact V| exact MI| exact MU| exact WM].
Qed.

 
Lemma s48_s2 : forall (Q : machine_state -> Prop) (vA : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S48_RET_CSTR) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 vA) (Z_to_bv 64 255) x12 x13 x14 x15 x16 x17 x18 x19 x20 x10 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 AddrPS.f_dsl_cstr) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_RET_U32) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S48_RET_U32, S48_RET_CSTR in *.
   
  do 4 zstep. exact K.
Qed.

 
Lemma s48_s3 : forall (Q : machine_state -> Prop) (vA : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S48_RET_U16) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x10 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 AddrPS.f_dsl_u16) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_RET_CSTR) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S48_RET_CSTR, S48_RET_U16 in *.
   
  do 3 zstep. exact K.
Qed.

Lemma unsigned_lit8 : forall b, 0 <= b < 256 -> bv_unsigned (Z_to_bv 8 b) = b.
Proof. intros b B. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Z.mod_small. change (2 ^ Z.of_N 8) with 256. lia. Qed.

Lemma bv_ltu_lit48 : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> bv_ltu (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof. intros a b A B. unfold bv_ltu. rewrite !unsigned_lit by lia. reflexivity. Qed.



Lemma s48_s4 : forall (Q : machine_state -> Prop) (hv cs u b0 : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= hv < 2^64 -> 0 <= cs < 2^64 -> 0 <= u < 2^64 -> 0 <= b0 < 256 -> mem_inv psegsS m ->
  rw_cells psegsS m S48_ASTR [C1 (Z_to_bv 8 b0)] ->
  (hv = 0 -> evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 u) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 hv) x19 x20 x21 (Z_to_bv 64 cs) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (hv <> 0 -> cs = 0 -> evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 u) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 hv) x19 x20 x21 (Z_to_bv 64 cs) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (hv <> 0 -> cs <> 0 -> b0 = 65 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S48_ASTR) (Z_to_bv 64 b0) (Z_to_bv 64 65) x12 x13 x14 x15 x16 x17 (Z_to_bv 64 hv) x19 (Z_to_bv 64 (Z.min u 40000)) x21 (Z_to_bv 64 cs) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_SW) fc None m (seg_rom psegsS))) ->
  (hv <> 0 -> cs <> 0 -> b0 <> 65 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S48_RET_MEMSET) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S48_ASTR) (Z_to_bv 64 S48_ASTR) (Z_to_bv 64 65) (Z_to_bv 64 40000) x13 x14 x15 x16 x17 (Z_to_bv 64 hv) x19 (Z_to_bv 64 (Z.min u 40000)) x21 (Z_to_bv 64 cs) (Z_to_bv 64 40960) x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 AddrPS.f_memset) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 u) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 hv) x19 x20 x21 (Z_to_bv 64 cs) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_RET_U16) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros HR CR UR BR MI CA K0 K1 KA KM.
  unfold S48_RET_U16, S48_SW, S48_RET_MEMSET, S48_ASTR, S_DEPI in *.
   
  zstep.
  destruct (Z.eq_dec hv 0) as [HZ|HNZ].
  - subst hv. br_f B0. try clear B0. zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0.
     
    zstep.
    destruct (Z.eq_dec cs 0) as [CZ|CNZ].
    + subst cs. br_f B1. try clear B1. zstep. exact (K1 HNZ eq_refl).
    + br_t B1. try clear B1.
       
      do 4 zstep.
      match goal with |- context [bv_ltu (Z_to_bv 64 u) (Z_to_bv 64 ?k)] =>
        replace k with 40000 by (vm_compute; reflexivity) end.
      rewrite (bv_ltu_lit48 u 40000) by lia.
      destruct (Z.ltb_spec u 40000) as [LT|GE].
      * rewrite Z.min_l in KA, KM by lia. cbn [negb].
         
        do 5 zstep. rewrite (unsigned_lit8 b0 BR).
        destruct (Z.eq_dec b0 65) as [E|E].
        -- subst b0. br_t B2. try clear B2. exact (KA HNZ CNZ eq_refl).
        -- br_f B2. try clear B2.
            
           do 5 zstep. exact (KM HNZ CNZ E).
      * rewrite Z.min_r in KA, KM by lia. cbn [negb].
         
        zstep.
        do 5 zstep. rewrite (unsigned_lit8 b0 BR).
        destruct (Z.eq_dec b0 65) as [E|E].
        -- subst b0. br_t B2. try clear B2. exact (KA HNZ CNZ eq_refl).
        -- br_f B2. try clear B2.
           do 5 zstep. exact (KM HNZ CNZ E).
Qed.

 
Lemma s48_s5 : forall (Q : machine_state -> Prop) (w : bv 8) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsS m -> rw_cells psegsS m (S48_ASTR + 40000) [C1 w] ->
  (forall m', munch [(S48_ASTR + 40000, S48_ASTR + 40001)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' (S48_ASTR + 40000) [C1 (Z_to_bv 8 0)] ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (S48_ASTR + 40960)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 40960) x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_SW) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S48_ASTR) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 40960) x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_RET_MEMSET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros MI C K. unfold S48_RET_MEMSET, S48_SW, S48_ASTR in *.
  assert (EA : AddrPS.d_sc_astr + 40000 = (addr! (AddrPS.d_sc_astr + 40000))) by reflexivity.
  assert (EA1 : AddrPS.d_sc_astr + 40001 = (addr! (AddrPS.d_sc_astr + 40001))) by reflexivity.
  rewrite EA in C, K. rewrite EA1 in K.
  pose proof (munch_refl [((addr! (AddrPS.d_sc_astr + 40000)), (addr! (AddrPS.d_sc_astr + 40001)))] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
   
  do 2 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegsS mx _ [C1 _] |- _ => rename H into C1 end | idtac "noC"];
    first [lazymatch goal with H : mem_inv psegsS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; eassumption.
Qed.
Definition S48_F0 : Z := (addr! (AddrPS.f_dsl_step + 0x808)).
Definition S48_F1 : Z := (addr! (AddrPS.f_dsl_step + 0x346c)).
Definition S48_F2 : Z := (addr! (AddrPS.f_dsl_step + 0x3430)).
Definition S48_F3 : Z := (addr! (AddrPS.f_dsl_step + 0x3440)).
Definition S48_F4 : Z := (addr! (AddrPS.f_dsl_step + 0x3420)).
Definition S48_F5 : Z := (addr! (AddrPS.f_dsl_step + 0x3484)).
Definition S48_F6 : Z := (addr! (AddrPS.f_dsl_step + 0x34a8)).
Definition S48_F7 : Z := (addr! (AddrPS.f_dsl_step + 0x3454)).
Definition S48_F8 : Z := (addr! (AddrPS.f_dsl_step + 0x34c4)).

Ltac swk48 m MI k Kk :=
  let B := fresh "B" in br_t B; try clear B;
  let RD := fresh "RD" in pose proof (jt48_read m k MI ltac:(lia)) as RD; vm_compute in RD;
  do 7 zstep; apply Kk; reflexivity.

 
Lemma s48_sw : forall (Q : machine_state -> Prop) (f : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= f < 9 -> mem_inv psegsS m ->
  (f = 0 -> forall y10 y11 : word,
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 f) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_F0) fc None m (seg_rom psegsS))) ->
  (f = 1 -> forall y10 y11 : word,
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 f) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_F1) fc None m (seg_rom psegsS))) ->
  (f = 2 -> forall y10 y11 : word,
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 f) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_F2) fc None m (seg_rom psegsS))) ->
  (f = 3 -> forall y10 y11 : word,
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 f) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_F3) fc None m (seg_rom psegsS))) ->
  (f = 4 -> forall y10 y11 : word,
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 f) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_F4) fc None m (seg_rom psegsS))) ->
  (f = 5 -> forall y10 y11 : word,
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 f) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_F5) fc None m (seg_rom psegsS))) ->
  (f = 6 -> forall y10 y11 : word,
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 f) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_F6) fc None m (seg_rom psegsS))) ->
  (f = 7 -> forall y10 y11 : word,
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 f) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_F7) fc None m (seg_rom psegsS))) ->
  (f = 8 -> evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 7) x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 f) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_F8) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 f) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_SW) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros FR9 MI K0 K1 K2 K3 K4 K5 K6 K7 K8.
  unfold S48_SW, S48_F0, S48_F1, S48_F2, S48_F3, S48_F4, S48_F5, S48_F6, S48_F7, S48_F8 in *.
   
  zstep. zstep.
  assert (FC : f = 0 \/ f = 1 \/ f = 2 \/ f = 3 \/ f = 4 \/ f = 5 \/ f = 6 \/ f = 7 \/ f = 8) by lia.
   
  destruct FC as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]].
  - swk48 m MI 0 K0.
  - swk48 m MI 1 K1.
  - swk48 m MI 2 K2.
  - swk48 m MI 3 K3.
  - swk48 m MI 4 K4.
  - swk48 m MI 5 K5.
  - swk48 m MI 6 K6.
  - swk48 m MI 7 K7.
  - br_f B; try clear B. zstep. exact (K8 eq_refl).
Qed.

Lemma land255 : forall n, 0 <= n -> Z.land n 255 = n mod 256.
Proof. intros n H. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma byte1_48 : forall n, 0 <= n < 2^32 ->
  Z.shiftr (Z.land (Z.shiftl n 48) 18446744073709551615) 56 = Z.shiftr n 8 mod 256.
Proof.
  intros n R. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite !Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
  change (2 ^ 48) with 281474976710656. change (2 ^ 56) with 72057594037927936. change (2 ^ 8) with 256.
  change (2 ^ 64) with 18446744073709551616.
  Z.div_mod_to_equations. nia.
Qed.

Lemma lxor63_48 : forall a, 0 <= a < 2^63 -> Z.lxor a 9223372036854775808 = a + 9223372036854775808.
Proof.
  intros a A.
  assert (E : Z.land a (Z.ones 63) = a) by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  assert (L : Z.land a 9223372036854775808 = 0).
  { rewrite <- E, <- Z.land_assoc. replace (Z.land (Z.ones 63) 9223372036854775808) with 0 by reflexivity.
    apply Z.land_0_r. }
  rewrite (Z.add_nocarry_lxor a 9223372036854775808 L). reflexivity.
Qed.

Lemma lxor63s_48 : forall a, -2^63 <= a < 2^63 ->
  Z.lxor (a mod 18446744073709551616) 9223372036854775808 = a + 9223372036854775808.
Proof.
  intros a A. destruct (Z_le_gt_dec 0 a) as [H|H].
  - rewrite Z.mod_small by lia. apply lxor63_48. lia.
  - set (y := a + 9223372036854775808).
    assert (Y : 0 <= y < 9223372036854775808) by (unfold y; lia).
    assert (E : a mod 18446744073709551616 = y + 9223372036854775808).
    { replace a with ((y + 9223372036854775808) + (-1) * 18446744073709551616) by (unfold y; lia).
      rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
    rewrite E, <- (lxor63_48 y Y), Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r. unfold y. reflexivity.
Qed.

Lemma slti1_48 : forall r, -2^31 <= r < 2^31 ->
  Z.b2z (Z.lxor (Z.land r 18446744073709551615) 9223372036854775808 <? 9223372036854775809) = if r <? 1 then 1 else 0.
Proof.
  intros r R. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  change (2 ^ 64) with 18446744073709551616. rewrite (lxor63s_48 r) by lia.
  destruct (Z.ltb_spec r 1); destruct (Z.ltb_spec (r + 9223372036854775808) 9223372036854775809); cbn; lia.
Qed.

 
Lemma s48_f0 : forall (Q : machine_state -> Prop) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= n < 2^32 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S48_RET_PFA) x2 x3 x4 x5 x6 x7 x8 x9 x18 (Z_to_bv 64 AddrPS.a_dsl_step_15) (Z_to_bv 64 (bv_swrap 32 n)) x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 AddrPS.f_gzprintf) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_F0) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros NR K. unfold S48_F0, S48_RET_PFA in *.
  do 6 zstep.
  repeat rewrite Z.add_0_r.
  first [exact K | idtac "F0GOAL"; match goal with |- ?G => idtac G end; fail 1].
Qed.

 
Lemma s48_f1 : forall (Q : machine_state -> Prop) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= n < 2^32 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S48_RET_PFA) x2 x3 x4 x5 x6 x7 x8 x9 x18 (Z_to_bv 64 AddrPS.a_dsl_step_91) (Z_to_bv 64 (bv_swrap 32 n)) x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 AddrPS.f_gzprintf) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_F1) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros NR K. unfold S48_F1, S48_RET_PFA in *.
  do 5 zstep.
  repeat rewrite Z.add_0_r.
  first [exact K | idtac "F1GOAL"; match goal with |- ?G => idtac G end; fail 1].
Qed.

 
Lemma s48_f2 : forall (Q : machine_state -> Prop) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= n < 2^32 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S48_RET_PFA) x2 x3 x4 x5 x6 x7 x8 x9 x18 (Z_to_bv 64 AddrPS.a_dsl_step_88) (Z_to_bv 64 (bv_swrap 32 n)) x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 AddrPS.f_gzprintf) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_F2) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros NR K. unfold S48_F2, S48_RET_PFA in *.
  do 6 zstep.
  repeat rewrite Z.add_0_r.
  first [exact K | idtac "F2GOAL"; match goal with |- ?G => idtac G end; fail 1].
Qed.

 
Lemma s48_f3 : forall (Q : machine_state -> Prop) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= n < 2^32 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S48_RET_PFA) x2 x3 x4 x5 x6 x7 x8 x9 x18 (Z_to_bv 64 AddrPS.a_dsl_step_89) x22 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 AddrPS.f_gzprintf) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_F3) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros NR K. unfold S48_F3, S48_RET_PFA in *.
  do 6 zstep.
  repeat rewrite Z.add_0_r.
  first [exact K | idtac "F3GOAL"; match goal with |- ?G => idtac G end; fail 1].
Qed.

 
Lemma s48_f4 : forall (Q : machine_state -> Prop) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= n < 2^32 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S48_RET_PFA) x2 x3 x4 x5 x6 x7 x8 x9 x18 (Z_to_bv 64 AddrPS.a_dsl_step_87) (Z_to_bv 64 (n mod 256)) x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 AddrPS.f_gzprintf) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_F4) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros NR K. unfold S48_F4, S48_RET_PFA in *.
  do 6 zstep.
  repeat rewrite Z.add_0_r.
  rewrite (land255 n) by lia.
  first [exact K | idtac "F4GOAL"; match goal with |- ?G => idtac G end; fail 1].
Qed.

 
Lemma s48_f5 : forall (Q : machine_state -> Prop) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= n < 2^32 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S48_RET_PFB) x2 x3 x4 x5 x6 x7 x8 x9 x18 (Z_to_bv 64 AddrPS.a_dsl_step_92) (Z_to_bv 64 (bv_swrap 32 n)) (Z_to_bv 64 (Z.shiftr n 8 mod 256)) (Z_to_bv 64 (Z.shiftr n 16)) x15 x16 x17 x18 x19 x20 (Z_to_bv 64 n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 AddrPS.f_gzprintf) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_F5) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros NR K. unfold S48_F5, S48_RET_PFB in *.
  do 8 zstep.
  repeat rewrite Z.add_0_r.
  rewrite (byte1_48 n NR).
  first [exact K | idtac "F5GOAL"; match goal with |- ?G => idtac G end; fail 1].
Qed.

 
Lemma s48_f6 : forall (Q : machine_state -> Prop) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= n < 2^32 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S48_RET_PF) x2 x3 x4 x5 x6 x7 x8 x9 x18 (Z_to_bv 64 AddrPS.a_dsl_step_93) x20 (Z_to_bv 64 S48_ASTR) x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 AddrPS.f_gzprintf) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_F6) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros NR K. unfold S48_F6, S48_RET_PF in *.
  do 8 zstep.
  repeat rewrite Z.add_0_r.
  first [exact K | idtac "F6GOAL"; match goal with |- ?G => idtac G end; fail 1].
Qed.

 
Lemma s48_f7 : forall (Q : machine_state -> Prop) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= n < 2^32 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S48_RET_PF) x2 x3 x4 x5 x6 x7 x8 x9 x18 (Z_to_bv 64 AddrPS.a_dsl_step_90) x22 x22 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 AddrPS.f_gzprintf) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_F7) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros NR K. unfold S48_F7, S48_RET_PF in *.
  do 7 zstep.
  repeat rewrite Z.add_0_r.
  first [exact K | idtac "F7GOAL"; match goal with |- ?G => idtac G end; fail 1].
Qed.

 
Lemma s48_f8 : forall (Q : machine_state -> Prop) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= n < 2^32 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S48_RET_PF) x2 x3 x4 x5 x6 x7 x8 x9 x18 (Z_to_bv 64 AddrPS.a_dsl_step_94) (Z_to_bv 64 (bv_swrap 32 n)) (Z_to_bv 64 (bv_swrap 32 n)) x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 AddrPS.f_gzprintf) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_F8) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros NR K. unfold S48_F8, S48_RET_PF in *.
  do 6 zstep.
  repeat rewrite Z.add_0_r.
  first [exact K | idtac "F8GOAL"; match goal with |- ?G => idtac G end; fail 1].
Qed.

 
Lemma s48_j1 : forall (Q : machine_state -> Prop) (m : mem) (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_RET_PF) fc None m (seg_rom psegsS)) -> evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_RET_PFA) fc None m (seg_rom psegsS)).
Proof. intros until x31. intros K. unfold S48_RET_PFA, S48_RET_PF in *. zstep. exact K. Qed.
Lemma s48_j2 : forall (Q : machine_state -> Prop) (m : mem) (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_RET_PF) fc None m (seg_rom psegsS)) -> evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_RET_PFB) fc None m (seg_rom psegsS)).
Proof. intros until x31. intros K. unfold S48_RET_PFB, S48_RET_PF in *. zstep. exact K. Qed.

 
Lemma s48_err : forall (Q : machine_state -> Prop) (SP : Z) (w : word) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsS m -> rw_cells psegsS m (SP + 112) [C4 w] ->
  (forall m', munch [(SP + 112, SP + 116)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' (SP + 112) [C4 (Z_to_bv 64 0)] ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S48_RET_GZERR) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x10 x18 (Z_to_bv 64 (SP + 112)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 AddrPS.f_gzerror) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_RET_PF) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI C K. unfold S48_RET_PF, S48_RET_GZERR in *.
  pose proof (munch_refl [(SP + 112, SP + 116)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  do 5 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegsS mx (SP + 112) _ |- _ => rename H into C1 end | idtac "noC"];
    first [lazymatch goal with H : mem_inv psegsS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; [exact MU1| exact WM1| exact MI1| exact C1].
Qed.

 
Lemma s48_note : forall (Q : machine_state -> Prop) (SP vA e : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= e < 2^31 -> rw_cells psegsS m (SP + 112) [C4 (Z_to_bv 64 e)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S48_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 vA) (Z_to_bv 64 S48_NFMT) x19 x20 x9 (Z_to_bv 64 e) x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_RET_GZERR) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros ER C K. unfold S48_RET_GZERR, S48_RET_NOTE, S48_NFMT in *.
   
  do 8 zstep.
  first [rewrite (sx32_small e) by lia | idtac].
  first [exact K | idtac "NOTEGOAL"; match goal with |- ?G => idtac G end; fail 1].
Qed.

 
Lemma s48_tail : forall (Q : machine_state -> Prop) (rcz : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz <? 1 then 1 else 0)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S48_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RC K. unfold S48_RET_NOTE, S_DEPI in *.
   
  do 2 zstep.
  rewrite (slti1_48 rcz RC).
  first [exact K | idtac "TAILGOAL"; match goal with |- ?G => idtac G end; fail 1].
Qed.

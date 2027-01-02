(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A10_lbl.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Ltac nameMIs m MI1 MU1 WM1 :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.

 
 
 
Lemma dw_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsS m -> rw_cells psegsS m (SP + S_DP_HN_OFF) [C8 w0] ->
  (forall m', munch [(SP + S_DP_HN_OFF, SP + S_DP_HN_OFF + 8)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' (SP + S_DP_HN_OFF) [C8 (Z_to_bv 64 0)] ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_DP_RET_WANT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 (SP + S_DP_HN_OFF))
                           x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 AddrPS.f_want_def) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_DP_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI FR K. unfold S_DP_ENTRY, S_DP_RET_WANT, S_DP_HN_OFF in *.
  pose proof (munch_refl [(SP + 112, SP + 112 + 8)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegsS mx (SP + 112) _ |- _ => rename H into FR1 end | idtac "noFR"]
  end.
  nameMIs m MI1 MU1 WM1.
  eapply K; [exact MU1| exact WM1| exact MI1| exact FR1].
Qed.

 


 
Lemma dw_s1 : forall (Q : machine_state -> Prop) (SP pv sin sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m (S_DP_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegsS m (S_DP_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (pv = 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                           x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DP_EXIT) fc None m (seg_rom psegsS))) ->
  (pv <> 0 -> sin = 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 (S_DP_STATICS + 1404)) (Z_to_bv 64 sin)
                           x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 x20 x21 x22 (Z_to_bv 64 S_DP_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DP_EXIT) fc None m (seg_rom psegsS))) ->
  (pv <> 0 -> sin <> 0 -> sout = 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 sout) (Z_to_bv 64 sin)
                           x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 x20 x21 x22 (Z_to_bv 64 S_DP_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DP_EXIT) fc None m (seg_rom psegsS))) ->
  (pv <> 0 -> sin <> 0 -> sout <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_DP_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) x8 (Z_to_bv 64 sin)
                           (Z_to_bv 64 S_DP_SC_IN) (Z_to_bv 64 S_DP_K_RAW) x14 x15 x16 x17
                           (Z_to_bv 64 pv) x19 x20 x21 x22 (Z_to_bv 64 S_DP_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 AddrPS.f_stage_bytes) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_DP_RET_WANT) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR SIR SOR MI SI SO KS0 KS1 KS2 KC.
  unfold S_DP_RET_WANT, S_DP_RET_STAGE, S_DP_EXIT, S_DP_STATICS, S_DP_SC_IN, S_DP_K_RAW in *.
  replace (AddrPS.d_dsl_alloc_armed + 8) with AddrPS.d_sc_in in SI by reflexivity.
  replace (AddrPS.d_dsl_alloc_armed + 16) with AddrPS.d_sc_out in SO by reflexivity.
   
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.   zstep. exact (KS0 eq_refl).
  - br_t B0. try clear B0.
     
    zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec sin 0) as [IZ|INZ].
    + subst sin. br_f B1. try clear B1.   zstep. exact (KS1 PNZ eq_refl).
    + br_t B1. try clear B1.
       
      zstep. zstep.
      destruct (Z.eq_dec sout 0) as [OZ|ONZ].
      * subst sout. br_f B2. try clear B2.   zstep. exact (KS2 PNZ INZ eq_refl).
      * br_t B2. try clear B2.
         
        zstep. zstep. zstep. zstep. exact (KC PNZ INZ ONZ).
Qed.

 
 
 
Lemma dw_s2 : forall (Q : machine_state -> Prop) (SP n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_DP_RET_U16) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) x8 x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrPS.f_dsl_u16) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_DP_RET_STAGE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_DP_RET_STAGE, S_DP_RET_U16 in *.
   
  zstep. zstep. zstep. exact K.
Qed.

 


 
Fixpoint allb_belowS (f : Z -> bool) (n : nat) (z : Z) : bool :=
  match n with O => true | S n' => f z && allb_belowS f n' (z + 1) end.
Lemma allb_belowS_ok : forall f n z u, allb_belowS f n z = true -> z <= u < z + Z.of_nat n -> f u = true.
Proof.
  intros f n. induction n as [|n IH]; intros z u H R; [lia|].
  cbn [allb_belowS] in H. apply andb_prop in H as [H0 H1].
  destruct (Z.eq_dec u z) as [->|NE]; [exact H0|]. apply (IH (z + 1) u H1). lia.
Qed.

Definition mod16385_machS (u : Z) : Z :=
  Z.land
    ((u -
      Z.lor
        ((((u ≪ 48 mod 18446744073709551616 * 4294770688) ≫ 64 mod 18446744073709551616) ≫ 30) ≪ 14 mod 18446744073709551616)
        (((u ≪ 48 mod 18446744073709551616 * 4294770688) ≫ 64 mod 18446744073709551616) ≫ 30))
     mod 18446744073709551616)
    65535.
Definition m16385S_chk (x : Z) : bool := Z.eqb (mod16385_machS x) (x mod 16385).
Lemma m16385S_c0 : allb_belowS m16385S_chk 4096 0 = true. Proof. vm_compute. reflexivity. Qed.
Lemma m16385S_c1 : allb_belowS m16385S_chk 4096 4096 = true. Proof. vm_compute. reflexivity. Qed.
Lemma m16385S_c2 : allb_belowS m16385S_chk 4096 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma m16385S_c3 : allb_belowS m16385S_chk 4096 12288 = true. Proof. vm_compute. reflexivity. Qed.
Lemma m16385S_c4 : allb_belowS m16385S_chk 4096 16384 = true. Proof. vm_compute. reflexivity. Qed.
Lemma m16385S_c5 : allb_belowS m16385S_chk 4096 20480 = true. Proof. vm_compute. reflexivity. Qed.
Lemma m16385S_c6 : allb_belowS m16385S_chk 4096 24576 = true. Proof. vm_compute. reflexivity. Qed.
Lemma m16385S_c7 : allb_belowS m16385S_chk 4096 28672 = true. Proof. vm_compute. reflexivity. Qed.
Lemma m16385S_c8 : allb_belowS m16385S_chk 4096 32768 = true. Proof. vm_compute. reflexivity. Qed.
Lemma m16385S_c9 : allb_belowS m16385S_chk 4096 36864 = true. Proof. vm_compute. reflexivity. Qed.
Lemma m16385S_c10 : allb_belowS m16385S_chk 4096 40960 = true. Proof. vm_compute. reflexivity. Qed.
Lemma m16385S_c11 : allb_belowS m16385S_chk 4096 45056 = true. Proof. vm_compute. reflexivity. Qed.
Lemma m16385S_c12 : allb_belowS m16385S_chk 4096 49152 = true. Proof. vm_compute. reflexivity. Qed.
Lemma m16385S_c13 : allb_belowS m16385S_chk 4096 53248 = true. Proof. vm_compute. reflexivity. Qed.
Lemma m16385S_c14 : allb_belowS m16385S_chk 4096 57344 = true. Proof. vm_compute. reflexivity. Qed.
Lemma m16385S_c15 : allb_belowS m16385S_chk 4096 61440 = true. Proof. vm_compute. reflexivity. Qed.

Lemma mod16385_machS_ok : forall u, 0 <= u < 2^16 -> mod16385_machS u = u mod 16385.
Proof.
  intros u R. apply Z.eqb_eq. change (m16385S_chk u = true).
  assert (C : (0 <= u < 4096) \/ (4096 <= u < 8192) \/ (8192 <= u < 12288) \/ (12288 <= u < 16384)
              \/ (16384 <= u < 20480) \/ (20480 <= u < 24576) \/ (24576 <= u < 28672) \/ (28672 <= u < 32768)
              \/ (32768 <= u < 36864) \/ (36864 <= u < 40960) \/ (40960 <= u < 45056) \/ (45056 <= u < 49152)
              \/ (49152 <= u < 53248) \/ (53248 <= u < 57344) \/ (57344 <= u < 61440) \/ (61440 <= u < 2^16)) by lia.
  destruct C as [C|[C|[C|[C|[C|[C|[C|[C|[C|[C|[C|[C|[C|[C|[C|C]]]]]]]]]]]]]]];
    [ apply (allb_belowS_ok _ 4096 0 u m16385S_c0)
    | apply (allb_belowS_ok _ 4096 4096 u m16385S_c1)
    | apply (allb_belowS_ok _ 4096 8192 u m16385S_c2)
    | apply (allb_belowS_ok _ 4096 12288 u m16385S_c3)
    | apply (allb_belowS_ok _ 4096 16384 u m16385S_c4)
    | apply (allb_belowS_ok _ 4096 20480 u m16385S_c5)
    | apply (allb_belowS_ok _ 4096 24576 u m16385S_c6)
    | apply (allb_belowS_ok _ 4096 28672 u m16385S_c7)
    | apply (allb_belowS_ok _ 4096 32768 u m16385S_c8)
    | apply (allb_belowS_ok _ 4096 36864 u m16385S_c9)
    | apply (allb_belowS_ok _ 4096 40960 u m16385S_c10)
    | apply (allb_belowS_ok _ 4096 45056 u m16385S_c11)
    | apply (allb_belowS_ok _ 4096 49152 u m16385S_c12)
    | apply (allb_belowS_ok _ 4096 53248 u m16385S_c13)
    | apply (allb_belowS_ok _ 4096 57344 u m16385S_c14)
    | apply (allb_belowS_ok _ 4096 61440 u m16385S_c15) ];
    change (Z.of_nat 4096) with 4096; lia.
Qed.

 
Lemma mod16385_okS : forall u, 0 <= u < 2^16 ->
  Z.land
    ((u -
      Z.lor
        ((((u ≪ 48 mod 18446744073709551616 * 4294770688) ≫ 64 mod 18446744073709551616) ≫ 30) ≪ 14 mod 18446744073709551616)
        (((u ≪ 48 mod 18446744073709551616 * 4294770688) ≫ 64 mod 18446744073709551616) ≫ 30))
     mod 18446744073709551616)
    65535 = u mod 16385.
Proof. exact mod16385_machS_ok. Qed.

 


 
Lemma dw_s3m : forall (Q : machine_state -> Prop) (V u pc fe : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= u < 2^16 -> 0 <= V -> V + 648 <= 2^64 -> 0 <= pc < 2^64 -> 0 <= fe < 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m (V + 16) [C8 (Z_to_bv 64 pc)] -> rw_cells psegsS m (V + 32) [C8 (Z_to_bv 64 fe)] ->
  (pc < fe -> forall (y10 y12 : word),
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 y10 (Z_to_bv 64 pc) y12 (Z_to_bv 64 fe) x14 x15 x16 x17
                           x18 x19 (Z_to_bv 64 (u mod 16385)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DP_CHOICE) fc None m (seg_rom psegsS))) ->
  (fe <= pc -> forall (y10 y12 : word),
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 y10 (Z_to_bv 64 pc) y12 (Z_to_bv 64 fe) x14 x15 x16 x17
                           x18 x19 (Z_to_bv 64 (u mod 16385)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DP_NOBYTE) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 u) x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_DP_RET_U16) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros UR V0 VB PCR FER MI PC FE KB KN. unfold S_DP_RET_U16, S_DP_CHOICE, S_DP_NOBYTE in *.
   
  do 13 zstep.
  rewrite (mod16385_okS u UR).
   
  zstep.
  destruct (Z.ltb_spec pc fe) as [LT|GE].
  - br_t B. try clear B. eapply KB; exact LT.
  - br_f B. try clear B.   zstep. eapply KN; exact GE.
Qed.



Ltac mod7S bb BR :=
  match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
    lazymatch e with context [bb] => idtac end;
    let Fb := (eval pattern bb in (Z.land e 255)) in
    lazymatch Fb with ?f _ =>
      let E := fresh "E7" in
      pose proof (byte_cases (fun x => Z.eqb (f x) (x mod 7)) ltac:(vm_compute; reflexivity) bb BR) as E;
      cbv beta in E; apply Z.eqb_eq in E; rewrite E; clear E
    end
  end.

 


 
Lemma dw_s3c : forall (Q : machine_state -> Prop) (V prog pc : Z) (P : list byte) (b : byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= V -> V + 648 <= 2^64 -> 0 <= prog -> 0 <= pc -> prog + Z.of_nat (length P) <= V ->
  mem_inv psegsS m -> rw_cells psegsS m V [C8 (Z_to_bv 64 prog)] -> rw_cells psegsS m (V + 16) [C8 (Z_to_bv 64 pc)] ->
  u8ro psegsS m prog P -> nth_error P (Z.to_nat pc) = Some b ->
  (forall (m' : word -> option byte) (y11 y12 : word),
     munch [(V + 16, V + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' V [C8 (Z_to_bv 64 prog)] -> rw_cells psegsS m' (V + 16) [C8 (Z_to_bv 64 (pc + 1))] -> u8ro psegsS m' prog P ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 (bv_unsigned b mod 7)) y11 y12 x13 x14 x15 x16 x17
                           x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DP_J) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 x10 (Z_to_bv 64 pc) x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_DP_CHOICE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros VLO VB PG0 PC0 PLO MI CP CPC PB NB K. unfold S_DP_CHOICE, S_DP_J in *.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(V + 16, V + 24)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegsS _ prog P pc b (wa (prog + pc)) PB NB ltac:(lia) eq_refl) as RD.
   
  zstep. pose proof (bv_unsigned_in_range 8 b) as RB. unfold bv_modulus in RB. cbn in RB.
   
  do 13 zstep.
  mod7S (bv_unsigned b) RB.
  eapply K; eassumption.
Qed.

 
 
 
Lemma dw_s3n : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_DP_J) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_DP_NOBYTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_DP_NOBYTE, S_DP_J in *.
   
  zstep. exact K.
Qed.

 


 
Lemma dw_s3b : forall (Q : machine_state -> Prop) (SP pv n cap fl sin sout : Z) (w0 w8 w24 w32 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pv -> pv + 40 <= 2^64 -> 0 <= fl < 7 -> 0 <= cap < 2^32 -> mem_inv psegsS m ->
  (pv + 40 <= S_DP_STATICS \/ S_DP_STATICS + 88 <= pv) ->
  0 <= sin < 2^64 -> 0 <= sout < 2^64 -> 0 <= n < 2^64 ->
  rw_cells psegsS m (S_DP_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegsS m (S_DP_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  rw_cells psegsS m pv [C8 w0] -> rw_cells psegsS m (pv + 8) [C4 w8] -> rw_cells psegsS m (pv + 24) [C8 w24] ->
  rw_cells psegsS m (pv + 32) [C4 w32] ->
  (forall (m' : word -> option byte),
     munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' pv [C8 (Z_to_bv 64 sin)] -> rw_cells psegsS m' (pv + 8) [C4 (Z_to_bv 64 n)] ->
     rw_cells psegsS m' (pv + 24) [C8 (Z_to_bv 64 sout)] -> rw_cells psegsS m' (pv + 32) [C4 (Z_to_bv 64 cap)] ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_DP_RET_DEFL) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 pv) (Z_to_bv 64 fl)
                           x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 (Z_to_bv 64 cap) (Z_to_bv 64 fl) x22
                           (Z_to_bv 64 S_DP_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 AddrPS.f_deflate) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 fl) x11 x12 x13 x14 x15 x16 x17
                        (Z_to_bv 64 pv) x19 (Z_to_bv 64 cap) x21 x22 (Z_to_bv 64 S_DP_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_DP_J) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros P0 PB FLR CR MI PST SIR SOR NR SI SO C0 C8' C24 C32 K.
  unfold S_DP_J, S_DP_RET_DEFL, S_DP_STATICS in *.
  replace (AddrPS.d_dsl_alloc_armed + 8) with AddrPS.d_sc_in in SI by reflexivity.
  replace (AddrPS.d_dsl_alloc_armed + 16) with AddrPS.d_sc_out in SO by reflexivity.
  pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  

  do 10 zstep.
   
  assert (FLC : fl = 0 \/ fl = 1 \/ fl = 2 \/ fl = 3 \/ fl = 4 \/ fl = 5 \/ fl = 6) by lia.
  destruct FLC as [->|[->|[->|[->|[->|[->| ->]]]]]]; zstep; zstep; zstep; zstep;
  (lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
     first [lazymatch goal with H : rw_cells psegsS mx pv _ |- _ => rename H into D0 end | idtac "noD0"];
     first [lazymatch goal with H : rw_cells psegsS mx (pv + 8) _ |- _ => rename H into D8 end | idtac "noD8"];
     first [lazymatch goal with H : rw_cells psegsS mx (pv + 24) _ |- _ => rename H into D24 end | idtac "noD24"];
     first [lazymatch goal with H : rw_cells psegsS mx (pv + 32) _ |- _ => rename H into D32 end | idtac "noD32"];
     first [lazymatch goal with H : mem_inv psegsS mx |- _ => rename H into MI1 end | idtac "noMI"];
     first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
     first [lazymatch goal with H : wmono psegsS m mx |- _ => rename H into WM1 end | idtac "noWM"]
   end);
  (eapply K; [exact MU1| exact WM1| exact MI1| exact D0| exact D8| exact D24| exact D32]).
Qed.

 
 
 
Lemma dw_s4 : forall (Q : machine_state -> Prop) (SP V hn : Z) (rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> 0 <= hn < 2^64 -> 0 <= V -> V + 648 <= 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m (SP + S_DP_HN_OFF) [C8 (Z_to_bv 64 hn)] ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 hn) (Z_to_bv 64 (V + 208))
                        (Z_to_bv 64 (Z.lor hn 256)) (Z_to_bv 64 16) (Z_to_bv 64 3) x15 x16 x17
                        x18 rc x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_DP_SCAN) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 rc x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_DP_RET_DEFL) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB HR V0 VB MI HC K. unfold S_DP_RET_DEFL, S_DP_SCAN, S_DP_HN_OFF in *.
   
  do 6 zstep.
  exact K.
Qed.

 
 
 
Lemma swrap32_modS : forall z, bv_swrap 32 z mod 2^32 = z mod 2^32.
Proof.
  intros z. unfold bv_swrap, bv_wrap, bv_modulus. change (bv_half_modulus 32) with (2^31). change (2 ^ Z.of_N 32) with (2^32).
  rewrite Zminus_mod, Z.mod_mod by lia. rewrite <- Zminus_mod. f_equal. lia.
Qed.

Lemma zx32_smallS : forall v, 0 <= v < 2^32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof. intros v Hv. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

 
Lemma produced_eqS : forall cap ao, 0 <= ao <= cap -> cap < 2^32 ->
  (bv_swrap 32 (cap - bv_unsigned (sx32 (Z_to_bv 64 ao))) mod 18446744073709551616) mod 4294967296 = cap - ao.
Proof.
  intros cap ao H1 H2.
  set (u := bv_unsigned (sx32 (Z_to_bv 64 ao))).
  assert (U : u mod 2^32 = ao).
  { subst u. unfold sx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
    rewrite unsigned_lit by lia. rewrite <- Znumtheory.Zmod_div_mod by (try lia; exists (2^32); reflexivity).
    rewrite swrap32_modS. apply Z.mod_small. lia. }
  change 18446744073709551616 with (2^64). change 4294967296 with (2^32).
  rewrite <- Znumtheory.Zmod_div_mod by (try lia; exists (2^32); reflexivity).
  rewrite swrap32_modS. rewrite Zminus_mod, U. rewrite (Z.mod_small cap) by lia. apply Z.mod_small. lia.
Qed.

 
Definition push_resS (rcz : Z) : Z := if ((rcz =? 0) || (rcz =? 1))%bool then 0 else 1.

 
Lemma exit_hiS : forall r, -2^31 <= r < 2^31 -> (r < -5 \/ 1 < r) ->
  bv_ltu (Z_to_bv 64 6) (Z_to_bv 64 (bv_swrap 32 (r mod 18446744073709551616 + 5))) = true.
Proof.
  intros r R H. unfold bv_ltu. apply Z.ltb_lt. rewrite !Z_to_bv_unsigned.
  change 18446744073709551616 with (2^64).
  unfold bv_swrap, bv_wrap, bv_modulus. change (bv_half_modulus 32) with (2^31). change (2 ^ Z.of_N 32) with (2^32).
  change (2 ^ Z.of_N 64) with (2^64).
  Z.div_mod_to_equations. lia.
Qed.

Ltac br_concreteS :=
  lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    let b := eval vm_compute in c in change c with b; cbv iota
  end.

 
 
 
Lemma dw_s5 : forall (Q : machine_state -> Prop) (SP V nin cap pv hn rcz ai ao flush : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= hn < 2^64 -> -2^31 <= rcz < 2^31 -> mem_inv psegsS m ->
  0 < pv -> pv + 40 <= 2^64 -> 0 <= ao <= cap -> cap < 2^32 -> 0 <= ai < 2^32 -> 0 <= nin < 2^64 ->
  rw_cells psegsS m (pv + 8) [C4 (Z_to_bv 64 ai)] -> rw_cells psegsS m (pv + 32) [C4 (Z_to_bv 64 ao)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_DP_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 nin)
                        (Z_to_bv 64 V) (Z_to_bv 64 S_FMT_DP_PUSH) (Z_to_bv 64 (Z.land hn 255 - 64)) (Z_to_bv 64 flush)
                        (Z_to_bv 64 nin) (Z_to_bv 64 cap) (Z_to_bv 64 rcz) (Z_to_bv 64 ai)
                        (Z_to_bv 64 pv) (Z_to_bv 64 rcz) (Z_to_bv 64 cap) (Z_to_bv 64 flush) (Z_to_bv 64 (cap - ao))
                        x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 nin) (Z_to_bv 64 hn) x11 x12 x13 x14 x15 x16 x17
                        (Z_to_bv 64 pv) (Z_to_bv 64 rcz) (Z_to_bv 64 cap) (Z_to_bv 64 flush) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_DP_MISS) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros HR RCR MI P0 PB AOR CPR AIR NIR AIC AOC K.
  unfold S_DP_MISS, S_DP_RET_NOTE, S_FMT_DP_PUSH in *.
  

  do 15 zstep.
  rewrite (zx32_smallS ai AIR), (produced_eqS cap ao AOR CPR).
  apply K.
Qed.

 
 
 
Lemma dw_s6 : forall (Q : machine_state -> Prop) (SP V rcz sout pr : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= sout < 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m (S_DP_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_DP_RET_REPORT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 V)
                        (Z_to_bv 64 S_DP_NAME) (Z_to_bv 64 rcz) (Z_to_bv 64 sout) (Z_to_bv 64 pr) x15 x16 x17
                        x18 (Z_to_bv 64 rcz) x20 x21 (Z_to_bv 64 pr) (Z_to_bv 64 S_DP_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrPS.f_dsl_report) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 x10 x11 x12 x13 x14 x15 x16 x17
                        x18 (Z_to_bv 64 rcz) x20 x21 (Z_to_bv 64 pr) (Z_to_bv 64 S_DP_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_DP_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SOR MI SO K. unfold S_DP_RET_NOTE, S_DP_RET_REPORT, S_DP_NAME, S_DP_STATICS in *.
  replace (AddrPS.d_dsl_alloc_armed + 16) with AddrPS.d_sc_out in SO by reflexivity.
   
  do 7 zstep. exact K.
Qed.

 
 
 
Lemma dw_s7 : forall (Q : machine_state -> Prop) (SP V pv tin tout dt ad : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= tin < 2^64 -> 0 <= tout < 2^64 -> 0 <= ad < 2^64 -> -2^31 <= dt < 2^31 -> mem_inv psegsS m ->
  rw_cells psegsS m (pv + 16) [C8 (Z_to_bv 64 tin)] -> rw_cells psegsS m (pv + 40) [C8 (Z_to_bv 64 tout)] ->
  rw_cells psegsS m (pv + 88) [C4 (Z_to_bv 64 dt)] -> rw_cells psegsS m (pv + 96) [C8 (Z_to_bv 64 ad)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_DP_RET_NOTE2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 V)
                        (Z_to_bv 64 S_FMT_DP_CNT) (Z_to_bv 64 tin) (Z_to_bv 64 tout) (Z_to_bv 64 ad) (Z_to_bv 64 dt) x16 x17
                        (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 x10 x11 x12 x13 x14 x15 x16 x17
                        (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_DP_RET_REPORT) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros TIR TOR ADR DTR MI CTI CTO CDT CAD K.
  unfold S_DP_RET_REPORT, S_DP_RET_NOTE2, S_FMT_DP_CNT in *.
   
  do 8 zstep.
  rewrite (sx32_small dt) by lia.
  exact K.
Qed.

 
 
 
Lemma dw_s8 : forall (Q : machine_state -> Prop) (SP V pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_DP_RET_NMSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 V) (Z_to_bv 64 pv)
                        x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrPS.f_note_msg) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 x10 x11 x12 x13 x14 x15 x16 x17
                        (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_DP_RET_NOTE2) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_DP_RET_NOTE2, S_DP_RET_NMSG in *.
   
  zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma dw_s9 : forall (Q : machine_state -> Prop) (SP V sout pr : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= sout < 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m (S_DP_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_DP_RET_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 V)
                        (Z_to_bv 64 S_DP_K_ZBUF) (Z_to_bv 64 sout) (Z_to_bv 64 pr) x14 x15 x16 x17
                        x18 x19 x20 x21 (Z_to_bv 64 pr) (Z_to_bv 64 S_DP_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrPS.f_keep) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 x10 x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 (Z_to_bv 64 pr) (Z_to_bv 64 S_DP_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_DP_RET_NMSG) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SOR MI SO K. unfold S_DP_RET_NMSG, S_DP_RET_KEEP, S_DP_K_ZBUF, S_DP_STATICS in *.
  replace (AddrPS.d_dsl_alloc_armed + 16) with AddrPS.d_sc_out in SO by reflexivity.
   
  do 5 zstep. exact K.
Qed.

 


 
Lemma dw_s10 : forall (Q : machine_state -> Prop) (SP V rcz pv : Z) (w0 w8 w24 w32 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> 0 < pv -> pv + 40 <= 2^64 -> -2^31 <= rcz < 2^31 -> mem_inv psegsS m ->
  rw_cells psegsS m pv [C8 w0] -> rw_cells psegsS m (pv + 8) [C4 w8] -> rw_cells psegsS m (pv + 24) [C8 w24] ->
  rw_cells psegsS m (pv + 32) [C4 w32] ->
  (forall (m' : word -> option byte) (y10 y19 : word),
     munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' pv [C8 (Z_to_bv 64 0)] -> rw_cells psegsS m' (pv + 8) [C4 (Z_to_bv 64 0)] ->
     rw_cells psegsS m' (pv + 24) [C8 (Z_to_bv 64 0)] -> rw_cells psegsS m' (pv + 32) [C4 (Z_to_bv 64 0)] ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 (push_resS rcz)) y10 x11 x12 x13 x14 x15 x16 x17
                           (Z_to_bv 64 pv) y19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DP_EXIT) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 x10 x11 x12 x13 x14 x15 x16 x17
                        (Z_to_bv 64 pv) (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_DP_RET_KEEP) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB P0 PB RCR MI C0 C8' C24 C32 K. unfold S_DP_RET_KEEP, S_DP_EXIT in *.
  pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  do 7 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
     first [lazymatch goal with H : rw_cells psegsS mx pv _ |- _ => rename H into D0 end | idtac "noD0"];
     first [lazymatch goal with H : rw_cells psegsS mx (pv + 8) _ |- _ => rename H into D8 end | idtac "noD8"];
     first [lazymatch goal with H : rw_cells psegsS mx (pv + 24) _ |- _ => rename H into D24 end | idtac "noD24"];
     first [lazymatch goal with H : rw_cells psegsS mx (pv + 32) _ |- _ => rename H into D32 end | idtac "noD32"];
     first [lazymatch goal with H : mem_inv psegsS mx |- _ => rename H into MI1 end | idtac "noMI"];
     first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
     first [lazymatch goal with H : wmono psegsS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  assert (CS : rcz = -5 \/ rcz = -4 \/ rcz = -3 \/ rcz = -2 \/ rcz = -1 \/ rcz = 0 \/ rcz = 1 \/ (rcz < -5 \/ 1 < rcz)) by lia.
  destruct CS as [->|[->|[->|[->|[->|[->|[->|HI]]]]]]];
    [ .. |  
           rewrite (exit_hiS rcz RCR HI); cbv iota; do 2 zstep;
           assert (PR1 : push_resS rcz = 1)
             by (unfold push_resS; replace (rcz =? 0) with false by (symmetry; apply Z.eqb_neq; lia);
                 replace (rcz =? 1) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity);
           rewrite PR1 in K;
           eapply K; [exact MU1| exact WM1| exact MI1| exact D0| exact D8| exact D24| exact D32] ].
   
  all: br_concreteS; do 6 zstep; eapply K; [exact MU1| exact WM1| exact MI1| exact D0| exact D8| exact D24| exact D32].
Qed.

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import H_hsetS.           

 
 
 
Section Site_287c.
  

  Lemma hsetS_287c_loop : forall (k j : nat) (Q : machine_state -> Prop) (vA : Z) (v : vmc) (old n : Z) (m : word -> option BvBase.byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (16 - j = k)%nat -> (j < 16)%nat -> vmc_wf v -> hset_updS (firstn j (mv_h v)) 3 old old n = None ->
    rw_cells psegsS m vA (vcells_lo v) -> rw_cells psegsS m (vA + 192) (hcells (mv_h v)) -> rw_cells psegsS m (vA + 576) (vcells_hi v) ->
    mem_inv psegsS m -> 0 <= old < 2^64 -> 0 <= n < 2^64 -> 0 < vA -> vA + VSIZE <= 2^64 ->
    (forall (y11 y13 y15 : word) (m' : word -> option BvBase.byte),
       munch [(vA + 192, vA + 576)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> VAT psegsS m' vA (hset_vmcS v 3 old old n) ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 y11 (Z_to_bv 64 n) y13 (Z_to_bv 64 3) y15 x16 x17
                             (Z_to_bv 64 old) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (Z_to_bv 64 S_DP_MISS) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (vA + 208 + 24 * Z.of_nat j)) (Z_to_bv 64 n)
                          (Z_to_bv 64 (16 - Z.of_nat j)) (Z_to_bv 64 3) x15 x16 x17
                          (Z_to_bv 64 old) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 S_DP_SCAN) fc None m (seg_rom psegsS)).
  Proof.
    induction k as [|k IH]; intros j Q vA v old n m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      Hk Hj WF NONE VLO VH VHI MI HO HN VP VB K; [lia|].
    unfold S_DP_SCAN, S_DP_MISS in *. unfold VSIZE in VB.
    pose proof (wmono_refl psegsS m) as WM.
    destruct (hslot_openS psegsS m vA v j WF Hj VH) as (pre & post & kj & pj & nj & SPLIT & LPRE & Wk & Wp & Wn & VPRE & VE & VPOST).
    destruct (firstn_split_atS (mv_h v) pre post (kj, pj, nj) SPLIT) as [FJ FJ1]. rewrite LPRE in FJ, FJ1. rewrite FJ in NONE.
    remember (vA + 192 + 24 * Z.of_nat j) as hA eqn:EhA.
    replace (vA + 208 + 24 * Z.of_nat j) with (hA + 16) by lia.
    pose proof (munch_refl [(hA + 16, hA + 24)] m) as MU.
     
    assert (NEXT : forall x15' : word, ((kj =? 3) && (pj =? old))%bool = false ->
      evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (hA + 16)) (Z_to_bv 64 n) (Z_to_bv 64 (16 - Z.of_nat j))
                            (Z_to_bv 64 3) x15' x16 x17 (Z_to_bv 64 old) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                       F (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x288c))) fc None m (seg_rom psegsS))).
    { intros x15' MISS.
      pose proof (hset_updS_snoc_none pre (kj, pj, nj) 3 old old n NONE MISS) as NONE1. rewrite <- FJ1 in NONE1.
       
      zstep. zstep. zstep.
      destruct (Nat.eq_dec j 15) as [J15|JLT].
      - br_f K9. try clear K9.   zstep.
        apply K; [apply munch_refl| exact WM| exact MI|].
        eapply (hslot_close_missS psegsS); [exact WF| rewrite J15 in NONE1; exact NONE1| exact VLO| exact VH| exact VHI].
      - br_t K9. try clear K9.
        try replace (hA + 40) with (vA + 208 + 24 * Z.of_nat (S j)) by lia.
        try replace (hA + 16 + 24) with (vA + 208 + 24 * Z.of_nat (S j)) by lia.
        replace (16 - Z.of_nat j + -1) with (16 - Z.of_nat (S j)) by lia.
        eapply (IH (S j)); try first [exact WF| exact NONE1| exact VLO| exact VH| exact VHI| exact MI| exact K| lia| unfold VSIZE; lia]. }
     
    zstep. rewrite (sx32_small kj) by lia.
    zstep.
    destruct (Z.eq_dec kj 3) as [EK|NK].
    2: { br_t K1. try clear K1. apply NEXT. replace (kj =? 3) with false by (symmetry; apply Z.eqb_neq; exact NK). reflexivity. }
    br_f K1. try clear K1.
     
    zstep. zstep.
    destruct (Z.eq_dec pj old) as [EP|NP].
    2: { br_f K2. try clear K2. apply NEXT. replace (pj =? old) with false by (symmetry; apply Z.eqb_neq; exact NP).
         rewrite Bool.andb_false_r. reflexivity. }
    br_t K2. try clear K2. subst kj pj.
     
    pose proof (conj VLO (conj VPRE (conj VPOST VHI))) as KEEP. clear VLO VPRE VPOST VHI VH.
    zstep.
    destruct KEEP as (VLO & VPRE & VPOST & VHI).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsS mx hA _ |- _ => rename H into VE' end | idtac "noVE"];
      first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU' end | idtac "noMU"];
      first [lazymatch goal with H : wmono psegsS m mx |- _ => rename H into WM' end | idtac "noWM"];
      first [lazymatch goal with H : mem_inv psegsS mx |- _ => rename H into MI' end | idtac "noMI"]
    end.
    apply K; [eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia| exact WM'| exact MI'|].
    subst hA. eapply (hslot_close_hitS psegsS m _ vA v j pre post 3 old n nj); try eassumption.
    all: try (unfold VSIZE; lia).
    all: eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia.
  Qed.

   
  Lemma hsetS_287c : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (old n : Z) (m : word -> option BvBase.byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsS m vA v -> vmc_wf v -> mem_inv psegsS m -> 0 <= old < 2^64 -> 0 <= n < 2^64 -> 0 < vA -> vA + VSIZE <= 2^64 ->
    (forall (y11 y13 y15 : word) (m' : word -> option BvBase.byte),
       munch [(vA + 192, vA + 576)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> VAT psegsS m' vA (hset_vmcS v 3 old old n) ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 y11 (Z_to_bv 64 n) y13 (Z_to_bv 64 3) y15 x16 x17
                             (Z_to_bv 64 old) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (Z_to_bv 64 S_DP_MISS) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (vA + 208)) (Z_to_bv 64 n) (Z_to_bv 64 16) (Z_to_bv 64 3) x15 x16 x17
                          (Z_to_bv 64 old) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 S_DP_SCAN) fc None m (seg_rom psegsS)).
  Proof.
    intros Q vA v old n m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      V WF MI HO HN VP VB K.
    destruct (proj1 (VAT_hsplit psegsS m vA v (wf_h_len v WF)) V) as (VLO & VH & VHI).
    replace (vA + 208) with (vA + 208 + 24 * Z.of_nat 0) by lia.
    change (Z_to_bv 64 16) with (Z_to_bv 64 (16 - Z.of_nat 0)).
    apply (hsetS_287c_loop 16 0 Q vA v old n m F fc);
      [reflexivity| lia| exact WF| reflexivity| exact VLO| exact VH| exact VHI| exact MI| exact HO| exact HN| exact VP| exact VB| exact K].
  Qed.
End Site_287c.

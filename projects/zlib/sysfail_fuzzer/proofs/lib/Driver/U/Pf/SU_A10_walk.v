(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition SU_DP_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x1694)).
Definition SU_DP_RET_WANT : Z := (addr! (AddrUS.f_dsl_step + 0x16a4)).     
Definition SU_DP_RET_STAGE : Z := (addr! (AddrUS.f_dsl_step + 0x16e4)).    
Definition SU_DP_RET_BND : Z := (addr! (AddrUS.f_dsl_step + 0x16f4)).      
Definition SU_DP_RET_U8 : Z := (addr! (AddrUS.f_dsl_step + 0x1700)).       
Definition SU_DP_RET_DEFL : Z := (addr! (AddrUS.f_dsl_step + 0x1780)).     
Definition SU_DP_RET_HSET : Z := (addr! (AddrUS.f_dsl_step + 0x17a0)).     
Definition SU_DP_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x17e4)).     
Definition SU_DP_RET_REPORT : Z := (addr! (AddrUS.f_dsl_step + 0x1800)).   
Definition SU_DP_RET_CNT : Z := (addr! (AddrUS.f_dsl_step + 0x180c)).      
Definition SU_DP_RET_NMSG : Z := (addr! (AddrUS.f_dsl_step + 0x1818)).     
Definition SU_DP_RET_KEEP : Z := (addr! (AddrUS.f_dsl_step + 0x182c)).     
Definition SU_DP_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).         
Definition SU_DP_TRAP : Z := (addr! (AddrUS.f_dsl_step + 0x3110)).         
 
Definition SU_DP_STATICS : Z := AddrUS.d_dsl_alloc_armed.     
Definition SU_DP_FLUSHES : Z := AddrUS.d_dsl_step__flushes.   
Definition SU_FMT_DP_PUSH : Z := AddrUS.a_dsl_step_39.        
Definition SU_DP_NAME : Z := AddrUS.a_dsl_step_40.            
 
Definition SU_DP_HN_OFF : Z := 128.    

 
Ltac nameMIsU m MI1 MU1 WM1 :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsUS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsUS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.

 
Lemma su10_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + SU_DP_HN_OFF) [C8 w0] ->
  (forall m', munch [(SP + SU_DP_HN_OFF, SP + SU_DP_HN_OFF + 8)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (SP + SU_DP_HN_OFF) [C8 (Z_to_bv 64 0)] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_DP_RET_WANT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 (SP + SU_DP_HN_OFF))
                           x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 AddrUS.f_want_def) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 SU_DP_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI FR K. unfold SU_DP_ENTRY, SU_DP_RET_WANT, SU_DP_HN_OFF in *.
  pose proof (munch_refl [(SP + 128, SP + 128 + 8)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegsUS mx (SP + 128) _ |- _ => rename H into FR1 end | idtac "noFR"]
  end.
  nameMIsU m MI1 MU1 WM1.
  eapply K; [exact MU1| exact WM1| exact MI1| exact FR1].
Qed.



Lemma su10_s1 : forall (Q : machine_state -> Prop) (SP pv sin sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SU_DP_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegsUS m (SU_DP_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                           x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DP_EXIT) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> sin = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 (SU_DP_STATICS + 1112)) (Z_to_bv 64 sin)
                           x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 x20 x21 x22 (Z_to_bv 64 SU_DP_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DP_EXIT) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> sin <> 0 -> sout = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 sout) (Z_to_bv 64 sin)
                           x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 x20 x21 x22 (Z_to_bv 64 SU_DP_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DP_EXIT) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> sin <> 0 -> sout <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_DP_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) x8 (Z_to_bv 64 sin)
                           (Z_to_bv 64 8192) (Z_to_bv 64 1) x14 x15 x16 x17
                           (Z_to_bv 64 pv) x19 x20 x21 x22 (Z_to_bv 64 SU_DP_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 AddrUS.f_stage_bytes) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 SU_DP_RET_WANT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PVR SIR SOR MI SI SO KS0 KS1 KS2 KC.
  unfold SU_DP_RET_WANT, SU_DP_RET_STAGE, SU_DP_EXIT, SU_DP_STATICS in *.
  replace (AddrUS.d_dsl_alloc_armed + 8) with AddrUS.d_sc_in in SI by reflexivity.
  replace (AddrUS.d_dsl_alloc_armed + 16) with AddrUS.d_sc_out in SO by reflexivity.
   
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

 
Lemma su10_s2 : forall (Q : machine_state -> Prop) (SP : Z) (n : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_DP_RET_BND) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 n x8 (Z_to_bv 64 16384) x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrUS.f_dsl_bounded) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 n x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 SU_DP_RET_STAGE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU_DP_RET_STAGE, SU_DP_RET_BND in *.
   
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma su10_s3 : forall (Q : machine_state -> Prop) (SP : Z) (cap : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_DP_RET_U8) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                        x18 cap x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrUS.f_dsl_u8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 cap x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 SU_DP_RET_BND) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU_DP_RET_BND, SU_DP_RET_U8 in *.
   
  zstep. zstep. zstep. exact K.
Qed.



Ltac mod7U bb BR :=
  match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
    lazymatch e with context [bb] => idtac end;
    let Fb := (eval pattern bb in (Z.land e 255)) in
    lazymatch Fb with ?f _ =>
      let E := fresh "E7" in
      pose proof (byte_cases (fun x => Z.eqb (f x) (x mod 7)) ltac:(vm_compute; reflexivity) bb BR) as E;
      cbv beta in E; apply Z.eqb_eq in E; rewrite E; clear E
    end
  end.



Ltac su10_s4_tail m pv K :=
  zstep; zstep; zstep; zstep; zstep;
  (let B2 := fresh "B2" in br_t B2);
  zstep; zstep; zstep; zstep;
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    lazymatch goal with
    | D0 : rw_cells psegsUS mx pv _, D8 : rw_cells psegsUS mx (pv + 8) _, D24 : rw_cells psegsUS mx (pv + 24) _,
      D32 : rw_cells psegsUS mx (pv + 32) _, MI1 : mem_inv psegsUS mx, MU1 : munch _ m mx, WM1 : wmono psegsUS m mx |- _ =>
        eapply K; [exact MU1| exact WM1| exact MI1| exact D0| exact D8| exact D24| exact D32|
                   first [vm_compute; discriminate | idtac "Y22"; match goal with |- ?G => idtac G end; fail 1]]
    end
  end.



Lemma su10_s4 : forall (Q : machine_state -> Prop) (SP pv n cap b sin sout : Z) (w0 w8 w24 w32 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pv -> pv + 40 <= 2^64 -> pv mod 8 = 0 -> 0 <= b < 256 -> 0 <= cap < 2^32 -> 0 <= n < 2^64 -> mem_inv psegsUS m ->
  (pv + 40 <= SU_DP_STATICS \/ SU_DP_STATICS + 88 <= pv) ->
  0 <= sin < 2^64 -> 0 <= sout < 2^64 ->
  rw_cells psegsUS m (SU_DP_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegsUS m (SU_DP_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  rw_cells psegsUS m pv [C8 w0] -> rw_cells psegsUS m (pv + 8) [C4 w8] -> rw_cells psegsUS m (pv + 24) [C8 w24] ->
  rw_cells psegsUS m (pv + 32) [C4 w32] ->
  (forall (m' : word -> option byte) (y12 y13 y22 : word),
     munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' pv [C8 (Z_to_bv 64 sin)] -> rw_cells psegsUS m' (pv + 8) [C4 (Z_to_bv 64 n)] ->
     rw_cells psegsUS m' (pv + 24) [C8 (Z_to_bv 64 sout)] -> rw_cells psegsUS m' (pv + 32) [C4 (Z_to_bv 64 cap)] ->
     bv_unsigned y22 <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_DP_RET_DEFL) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 pv)
                           (Z_to_bv 64 (b mod 7)) y12 y13 x14 x15 x16 x17 (Z_to_bv 64 pv) (Z_to_bv 64 cap) x20
                           (Z_to_bv 64 (b mod 7)) y22 (Z_to_bv 64 SU_DP_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 AddrUS.f_deflate) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
                        (Z_to_bv 64 pv) (Z_to_bv 64 cap) x20 x21 x22 (Z_to_bv 64 SU_DP_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 SU_DP_RET_U8) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros P0 PB P8 BR CR NR MI PST SIR SOR SI SO C0 C8' C24 C32 K.
  unfold SU_DP_RET_U8, SU_DP_RET_DEFL, SU_DP_STATICS in *.
  replace (AddrUS.d_dsl_alloc_armed + 8) with AddrUS.d_sc_in in SI by reflexivity.
  replace (AddrUS.d_dsl_alloc_armed + 16) with AddrUS.d_sc_out in SO by reflexivity.
  pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep.
  assert (L7 : Z.land pv 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact P8).
  br_t_by B ltac:(lia). try clear B.
  

  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  mod7U b BR.
  assert (FLC : b mod 7 = 0 \/ b mod 7 = 1 \/ b mod 7 = 2 \/ b mod 7 = 3 \/ b mod 7 = 4 \/ b mod 7 = 5 \/ b mod 7 = 6)
    by (pose proof (Z.mod_pos_bound b 7 ltac:(lia)); lia).
  

  destruct FLC as [E|[E|[E|[E|[E|[E|E]]]]]]; rewrite E in *.
  1: su10_s4_tail m pv K. 1: su10_s4_tail m pv K. 1: su10_s4_tail m pv K. 1: su10_s4_tail m pv K.
  1: su10_s4_tail m pv K. 1: su10_s4_tail m pv K. 1: su10_s4_tail m pv K.
Qed.

 
Lemma su10_s5 : forall (Q : machine_state -> Prop) (SP V pv hn : Z) (rc : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> 0 <= hn < 2^64 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SP + SU_DP_HN_OFF) [C8 (Z_to_bv 64 hn)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_DP_RET_HSET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 V)
                        (Z_to_bv 64 3) (Z_to_bv 64 pv) (Z_to_bv 64 pv) (Z_to_bv 64 (Z.lor hn 256)) x15 x16 x17
                        (Z_to_bv 64 pv) x19 rc x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrUS.f_dsl_hset) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 rc x11 x12 x13 x14 x15 x16 x17
                        (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 SU_DP_RET_DEFL) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB HR MI HC K. unfold SU_DP_RET_DEFL, SU_DP_RET_HSET, SU_DP_HN_OFF in *.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  first [ exact K | idtac "S5GOAL"; match goal with |- ?G => idtac G end; fail 1 ].
Qed.

 
Lemma swrap32_modU : forall z, bv_swrap 32 z mod 2^32 = z mod 2^32.
Proof.
  intros z. unfold bv_swrap, bv_wrap, bv_modulus. change (bv_half_modulus 32) with (2^31). change (2 ^ Z.of_N 32) with (2^32).
  rewrite Zminus_mod, Z.mod_mod by lia. rewrite <- Zminus_mod. f_equal. lia.
Qed.
Lemma zx32_smallU : forall v, 0 <= v < 2^32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof. intros v Hv. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.
Lemma produced_eqU : forall cap ao, 0 <= ao <= cap -> cap < 2^32 ->
  (bv_swrap 32 (cap - bv_unsigned (sx32 (Z_to_bv 64 ao))) mod 18446744073709551616) mod 4294967296 = cap - ao.
Proof.
  intros cap ao H1 H2.
  set (u := bv_unsigned (sx32 (Z_to_bv 64 ao))).
  assert (U : u mod 2^32 = ao).
  { subst u. unfold sx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
    rewrite unsigned_lit by lia. rewrite <- Znumtheory.Zmod_div_mod by (try lia; exists (2^32); reflexivity).
    rewrite swrap32_modU. apply Z.mod_small. lia. }
  change 18446744073709551616 with (2^64). change 4294967296 with (2^32).
  rewrite <- Znumtheory.Zmod_div_mod by (try lia; exists (2^32); reflexivity).
  rewrite swrap32_modU. rewrite Zminus_mod, U. rewrite (Z.mod_small cap) by lia. apply Z.mod_small. lia.
Qed.



Lemma su10_s6 : forall (Q : machine_state -> Prop) (SP V pv hn nin cap fl ao ai : Z) (rc y22 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  bv_unsigned y22 <> 0 -> AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> mem_inv psegsUS m ->
  0 < pv -> pv + 40 <= 2^64 -> 0 <= ao <= cap -> cap < 2^32 -> 0 <= ai < 2^32 ->
  rw_cells psegsUS m (SP + SU_DP_HN_OFF) [C8 (Z_to_bv 64 hn)] ->
  rw_cells psegsUS m (pv + 8) [C4 (Z_to_bv 64 ai)] -> rw_cells psegsUS m (pv + 32) [C4 (Z_to_bv 64 ao)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_DP_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 nin)
                        (Z_to_bv 64 V) (Z_to_bv 64 SU_FMT_DP_PUSH)
                        (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_walk.wbSU hn))
                        (Z_to_bv 64 fl) (Z_to_bv 64 nin) (Z_to_bv 64 cap) rc (Z_to_bv 64 ai)
                        (Z_to_bv 64 pv) (Z_to_bv 64 cap) rc (Z_to_bv 64 fl) (Z_to_bv 64 (cap - ao))
                        x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 nin) x10 x11 x12 x13 x14 x15 x16 x17
                        (Z_to_bv 64 pv) (Z_to_bv 64 cap) rc (Z_to_bv 64 fl) y22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 SU_DP_RET_HSET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros Y22 SP0 SPB MI P0 PB AOR CPR AIR HC AIC AOC K.
  unfold SU_DP_RET_HSET, SU_DP_RET_NOTE, SU_FMT_DP_PUSH, SU_DP_HN_OFF in *.
   
  zstep.
  br_t_by B ltac:(lia). try clear B.
   
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_walk.rw_cells_C8_loSU _ _ _ HC) as HC1.
  zstep.
  

  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (zx32_smallU ai AIR), (produced_eqU cap ao AOR CPR).
  first [ rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_walk.wb_lbu64SU
        | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_walk.wb_lbu64SUm ].
  first [ exact K | idtac "S6GOAL"; match goal with |- ?G => idtac G end; fail 1 ].
Qed.

 
Lemma su10_s7 : forall (Q : machine_state -> Prop) (SP V rcz sout pr : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= sout < 2^64 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SU_DP_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_DP_RET_REPORT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 V)
                        (Z_to_bv 64 SU_DP_NAME) (Z_to_bv 64 rcz) (Z_to_bv 64 sout) (Z_to_bv 64 pr) x15 x16 x17
                        x18 x19 (Z_to_bv 64 rcz) x21 (Z_to_bv 64 pr) (Z_to_bv 64 SU_DP_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrUS.f_dsl_report) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 x10 x11 x12 x13 x14 x15 x16 x17
                        x18 x19 (Z_to_bv 64 rcz) x21 (Z_to_bv 64 pr) (Z_to_bv 64 SU_DP_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 SU_DP_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SOR MI SO K. unfold SU_DP_RET_NOTE, SU_DP_RET_REPORT, SU_DP_NAME, SU_DP_STATICS in *.
  replace (AddrUS.d_dsl_alloc_armed + 16) with AddrUS.d_sc_out in SO by reflexivity.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  first [ exact K | idtac "S7GOAL"; match goal with |- ?G => idtac G end; fail 1 ].
Qed.

 
Lemma su10_s8 : forall (Q : machine_state -> Prop) (SP V pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_DP_RET_CNT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 V) (Z_to_bv 64 pv)
                        x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrUS.f_note_counters) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 x10 x11 x12 x13 x14 x15 x16 x17
                        (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 SU_DP_RET_REPORT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU_DP_RET_REPORT, SU_DP_RET_CNT in *.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma su10_s9 : forall (Q : machine_state -> Prop) (SP V pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_DP_RET_NMSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 V) (Z_to_bv 64 pv)
                        x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrUS.f_note_msg) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 x10 x11 x12 x13 x14 x15 x16 x17
                        (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 SU_DP_RET_CNT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU_DP_RET_CNT, SU_DP_RET_NMSG in *.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma su10_s10 : forall (Q : machine_state -> Prop) (SP V sout pr : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= sout < 2^64 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SU_DP_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_DP_RET_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 V)
                        (Z_to_bv 64 2) (Z_to_bv 64 sout) (Z_to_bv 64 pr) x14 x15 x16 x17
                        x18 x19 x20 x21 (Z_to_bv 64 pr) (Z_to_bv 64 SU_DP_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrUS.f_keep) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 x10 x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 (Z_to_bv 64 pr) (Z_to_bv 64 SU_DP_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 SU_DP_RET_NMSG) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SOR MI SO K. unfold SU_DP_RET_NMSG, SU_DP_RET_KEEP, SU_DP_STATICS in *.
  replace (AddrUS.d_dsl_alloc_armed + 16) with AddrUS.d_sc_out in SO by reflexivity.
   
  zstep. zstep. zstep. zstep. zstep.
  first [ exact K | idtac "S10GOAL"; match goal with |- ?G => idtac G end; fail 1 ].
Qed.

 
Definition push_resU (rcz : Z) : Z := if ((rcz =? 0) || (rcz =? 1))%bool then 0 else 1.

 
Lemma rc_resU : forall r, -2^31 <= r < 2^31 -> Z.lxor (Z.b2z (r mod 18446744073709551616 <? 2)) 1 = push_resU r.
Proof.
  intros r R. unfold push_resU.
  destruct (Z.eqb_spec r 0) as [->|N0]; [reflexivity|].
  destruct (Z.eqb_spec r 1) as [->|N1]; [reflexivity|].
  cbn [orb].
  assert (G : 2 <= r mod 18446744073709551616).
  { Z.div_mod_to_equations. lia. }
  replace (r mod 18446744073709551616 <? 2) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

 
Lemma su10_s11 : forall (Q : machine_state -> Prop) (SP V rcz pv : Z) (w0 w8 w24 w32 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pv -> pv + 40 <= 2^64 -> -2^31 <= rcz < 2^31 -> mem_inv psegsUS m ->
  rw_cells psegsUS m pv [C8 w0] -> rw_cells psegsUS m (pv + 8) [C4 w8] -> rw_cells psegsUS m (pv + 24) [C8 w24] ->
  rw_cells psegsUS m (pv + 32) [C4 w32] ->
  (forall (m' : word -> option byte) (y10 : word),
     munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' pv [C8 (Z_to_bv 64 0)] -> rw_cells psegsUS m' (pv + 8) [C4 (Z_to_bv 64 0)] ->
     rw_cells psegsUS m' (pv + 24) [C8 (Z_to_bv 64 0)] -> rw_cells psegsUS m' (pv + 32) [C4 (Z_to_bv 64 0)] ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 (push_resU rcz)) y10 x11 x12 x13 x14
                           x15 x16 x17 (Z_to_bv 64 pv) x19 (Z_to_bv 64 rcz) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DP_EXIT) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 x10 x11 x12 x13 x14 x15 x16 x17
                        (Z_to_bv 64 pv) x19 (Z_to_bv 64 rcz) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 SU_DP_RET_KEEP) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros P0 PB RCR MI C0 C8' C24 C32 K. unfold SU_DP_RET_KEEP, SU_DP_EXIT in *.
  pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (rc_resU rcz RCR).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    lazymatch goal with
    | D0 : rw_cells psegsUS mx pv _, D8 : rw_cells psegsUS mx (pv + 8) _, D24 : rw_cells psegsUS mx (pv + 24) _,
      D32 : rw_cells psegsUS mx (pv + 32) _, MI1 : mem_inv psegsUS mx, MU1 : munch _ m mx, WM1 : wmono psegsUS m mx |- _ =>
        eapply K; [exact MU1| exact WM1| exact MI1| exact D0| exact D8| exact D24| exact D32]
    end
  end.
Qed.

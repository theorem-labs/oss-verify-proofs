(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition S40_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0xc80)).
Definition S40_RET_HGET : Z := (addr! (AddrUS.f_dsl_step + 0xc90)).     
Definition S40_RET_U8 : Z := (addr! (AddrUS.f_dsl_step + 0xc9c)).       
Definition S40_RET_BND : Z := (addr! (AddrUS.f_dsl_step + 0xcac)).      
Definition S40_RET_FLAG : Z := (addr! (AddrUS.f_dsl_step + 0xcb8)).     
Definition S40_CLAMP : Z := (addr! (AddrUS.f_dsl_step + 0x279c)).       
Definition S40_CALL : Z := (addr! (AddrUS.f_dsl_step + 0x2dd8)).        
Definition S40_RET_GZFR : Z := (addr! (AddrUS.f_dsl_step + 0x2df0)).    
Definition S40_RET_GZERR : Z := (addr! (AddrUS.f_dsl_step + 0x2e04)).   
Definition S40_RET_GZEOF : Z := (addr! (AddrUS.f_dsl_step + 0x2e10)).   
Definition S40_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x2e38)).    
Definition S40_RCB : Z := (addr! (AddrUS.f_dsl_step + 0x2e60)).         
Definition S40_RET_REPORT : Z := (addr! (AddrUS.f_dsl_step + 0x1f50)).  
Definition S40_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).        
Definition S40_SCIO : Z := AddrUS.d_sc_io.           
Definition S40_FMT : Z := AddrUS.a_dsl_step_80.      
Definition S40_WHAT : Z := AddrUS.a_dsl_step_48.     
Definition S40_K17 : Z := AddrUS.a_dsl_step_45.      
Definition S40_K17V : Z := (2^64 + 16) / 17.         

 
Lemma k17_cell40 : forall m, mem_inv psegsUS m -> ro_cells psegsUS m S40_K17 [C8 (Z_to_bv 64 S40_K17V)].
Proof.
  intros m MI. unfold S40_K17, S40_K17V.
  split; [cbn; repeat split; try reflexivity; try exact I; try lia
         | cbn [cells_bytes cbytes]; rewrite ?app_nil_r;
           apply ro_bytes_at; [exact MI | lia | vm_compute; congruence | apply ro_bytes_b_sound; vm_compute; reflexivity]].
Qed.

 
Lemma z256_check40 : forall (f g : Z -> Z), forallb (fun b => f b =? g b) (map Z.of_nat (seq 0 256)) = true ->
  forall b, 0 <= b < 256 -> f b = g b.
Proof.
  intros f g H b R. apply Z.eqb_eq. rewrite forallb_forall in H. apply H.
  apply in_map_iff. exists (Z.to_nat b). split; [lia|]. apply in_seq. lia.
Qed.

 
Lemma ss40_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S40_RET_HGET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 0) x13 x14
                    x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_hget) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S40_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S40_ENTRY, S40_RET_HGET in *.
  do 4 zstep. exact K.
Qed.

 
Lemma ss40_s1 : forall (Q : machine_state -> Prop) (SP : Z) (pv : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S40_RET_U8) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 pv x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_u8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pv x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S40_RET_HGET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S40_RET_HGET, S40_RET_U8 in *.
  do 3 zstep. exact K.
Qed.

 
Lemma ss40_s2 : forall (Q : machine_state -> Prop) (SP : Z) (bw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S40_RET_BND) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 4096) x12 x13 x14 x15
                    x16 x17 x18 x19 x20 bw x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_bounded) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 bw x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S40_RET_U8) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S40_RET_U8, S40_RET_BND in *.
  do 4 zstep. exact K.
Qed.

 
Lemma ss40_s3 : forall (Q : machine_state -> Prop) (SP : Z) (nw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S40_RET_FLAG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 nw x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_flag) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 nw x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S40_RET_BND) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S40_RET_BND, S40_RET_FLAG in *.
  do 3 zstep. exact K.
Qed.



Lemma ss40_s4 : forall (Q : machine_state -> Prop) (SP pv f : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= f <= 1 ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 f) x11 x12 x13 x14 x15 x16 x17
                       x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S40_EXIT) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> f = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 f) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 f) (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S40_CLAMP) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> f = 1 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) (Z_to_bv 64 f) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 f) (Z_to_bv 64 pv) (Z_to_bv 64 0) (Z_to_bv 64 4294967297) (Z_to_bv 64 4294967296)
                       x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S40_CALL) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 f) x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S40_RET_FLAG) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PV FB K0 KC KF. unfold S40_RET_FLAG, S40_EXIT, S40_CLAMP, S40_CALL in *.
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f Bp. zstep. exact (K0 eq_refl).
  - br_t_by Bp ltac:(Z.div_mod_to_equations; lia).
    do 2 zstep.
    destruct (Z.eq_dec f 0) as [FZ|FNZ].
    + subst f. br_f Bf. zstep. exact (KC PNZ eq_refl).
    + assert (F1 : f = 1) by lia. subst f.
      br_t_by Bf ltac:(Z.div_mod_to_equations; lia). do 6 zstep. exact (KF PNZ eq_refl).
Qed.



Definition clamp40U (n c : Z) : Z := if c =? 0 then n else if n * c <? 32769 then n else 32768 / c.

 
Lemma land255_small40 : forall x, 0 <= x < 256 -> Z.land x 255 = x.
Proof.
  intros x R. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. change (2 ^ 8) with 256. lia.
Qed.

 
Lemma divuw32768_40 : forall c, 1 <= c < 17 -> v_divuw (Z_to_bv 64 32768) (Z_to_bv 64 c) = Z_to_bv 64 (32768 / c).
Proof.
  intros c R.
  assert (H : c = 1 \/ c = 2 \/ c = 3 \/ c = 4 \/ c = 5 \/ c = 6 \/ c = 7 \/ c = 8 \/ c = 9 \/ c = 10 \/ c = 11 \/ c = 12
              \/ c = 13 \/ c = 14 \/ c = 15 \/ c = 16) by lia.
  repeat (destruct H as [-> | H]; [vm_compute; reflexivity |]). subst c. vm_compute. reflexivity.
Qed.



Lemma ss40_clamp : forall (Q : machine_state -> Prop) (SP b n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= b < 256 -> 0 <= n < 2^32 -> mem_inv psegsUS m -> ro_cells psegsUS m S40_K17 [C8 (Z_to_bv 64 S40_K17V)] ->
  (forall y10 y11 y12 : word,
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (b mod 17)) y10 y11 y12 x13 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 (clamp40U n (b mod 17))) (Z_to_bv 64 (b mod 17))
                       (Z_to_bv 64 (clamp40U n (b mod 17))) x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S40_CALL) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 n) (Z_to_bv 64 b) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S40_CLAMP) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros B NB MI CK K. unfold S40_CLAMP, S40_CALL, S40_K17, S40_K17V in *.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  match goal with |- context [Z_to_bv 64 (Z.land b 255 - ?r)] =>
    let e := constr:(Z.land b 255 - r) in
    let P := eval pattern b in e in
    lazymatch P with ?f b =>
      let E := fresh "E" in
      assert (E : forall x, 0 <= x < 256 -> f x = x mod 17) by (apply z256_check40; vm_compute; reflexivity);
      replace e with (b mod 17) by (symmetry; exact (E b B)); clear E
    end
  end.
  pose proof (Z.mod_pos_bound b 17 ltac:(lia)) as CB.
  zstep.
  destruct (Z.eq_dec (b mod 17) 0) as [CZ|CNZ].
  -  
    rewrite CZ in *. br_t Bc. do 2 zstep.
    assert (CL : clamp40U n 0 = n) by reflexivity. rewrite CL in K.
    exact (K _ _ _).
  - br_f_by Bc ltac:(Z.div_mod_to_equations; lia).
     
    assert (PB : 0 <= n * (b mod 17) < 2 ^ 32 * 17) by nia.
    do 3 zstep.
    destruct (Z.ltb_spec (n * (b mod 17)) 32769) as [LT|GE].
    + assert (CL : clamp40U n (b mod 17) = n)
        by (unfold clamp40U; rewrite (proj2 (Z.eqb_neq _ 0) CNZ), (proj2 (Z.ltb_lt _ _) LT); reflexivity).
      rewrite CL in K.
      zstep. br_t_by B2 ltac:(Z.div_mod_to_equations; lia).
       
      do 3 zstep. exact (K _ _ _).
    + assert (CL : clamp40U n (b mod 17) = 32768 / (b mod 17))
        by (unfold clamp40U; rewrite (proj2 (Z.eqb_neq _ 0) CNZ), (proj2 (Z.ltb_ge _ _) GE); reflexivity).
      rewrite CL in K.
      zstep. br_f_by B2 ltac:(Z.div_mod_to_equations; lia).
       
      zstep. rewrite ?(land255_small40 (b mod 17)) by lia.
      zstep. rewrite (divuw32768_40 (b mod 17)) by lia.
      do 3 zstep. exact (K _ _ _).
Qed.

 
Lemma ss40_s5 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S40_RET_GZFR) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 S40_SCIO) x21 x22 x19
                    x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_gzfread) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S40_CALL) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S40_CALL, S40_RET_GZFR, S40_SCIO in *.
  do 6 zstep. exact K.
Qed.



Lemma ss40_s6 : forall (Q : machine_state -> Prop) (SP : Z) (rv pv w : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C4 w] ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (SP + 128) [C4 (Z_to_bv 64 0)] -> munch [(SP + 128, SP + 132)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S40_RET_GZERR) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pv (Z_to_bv 64 (SP + 128))
                       x12 x13 x14 x15 x16 x17 x18 pv x20 x21 x22 x23 rv x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzerror) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 rv x11 x12 x13 x14 x15 x16 x17
                    x18 pv x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S40_RET_GZFR) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MI CW K. unfold S40_RET_GZFR, S40_RET_GZERR in *.
  pose proof (munch_refl [(SP + 128, SP + 132)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  do 5 zstep.
  match goal with |- context [MS _ _ _ _ None ?m0 _] => exact (K m0 CW MU WM MI) end.
Qed.

 
Lemma ss40_s7 : forall (Q : machine_state -> Prop) (SP e : Z) (pv r : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= e < 2^31 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C4 (Z_to_bv 64 e)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S40_RET_GZEOF) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pv x11 x12 x13 x14 x15 x16 x17
                    x18 pv x20 x21 x22 (Z_to_bv 64 e) x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_gzeof) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                    x18 pv x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S40_RET_GZERR) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros ER MI CE K. unfold S40_RET_GZERR, S40_RET_GZEOF in *.
  zstep. rewrite (sx32_small e ER).
  do 2 zstep. exact K.
Qed.



Lemma ss40_s8 : forall (Q : machine_state -> Prop) (SP : Z) (eo : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S40_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S40_FMT) x9 x20 x18
                    x24 x23 eo x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 eo x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S40_RET_GZEOF) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S40_RET_GZEOF, S40_RET_NOTE, S40_FMT in *.
  do 10 zstep. exact K.
Qed.



Lemma ss40_s9 : forall (Q : machine_state -> Prop) (SP fv rv s5v : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= fv < 2^64 -> 0 <= rv < 2^64 -> 0 <= s5v < 2^64 ->
  ((fv <> 0 \/ rv = 0) ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 fv) x19 x20 (Z_to_bv 64 s5v) x22 x23 (Z_to_bv 64 rv) x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S40_RCB) fc None m (seg_rom psegsUS))) ->
  (fv = 0 -> rv <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S40_RET_REPORT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S40_WHAT)
                       (Z_to_bv 64 0) (Z_to_bv 64 S40_SCIO) (Z_to_bv 64 (rv * s5v)) x15 x16 x17
                       (Z_to_bv 64 fv) x19 x20 (Z_to_bv 64 s5v) x22 x23 (Z_to_bv 64 rv) x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_dsl_report) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 fv) x19 x20 (Z_to_bv 64 s5v) x22 x23 (Z_to_bv 64 rv) x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S40_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RF RR R5 KS KR. unfold S40_RET_NOTE, S40_RCB, S40_RET_REPORT, S40_WHAT, S40_SCIO in *.
  zstep.
  destruct (Z.eq_dec fv 0) as [EF|EF].
  2: { br_t_by B ltac:(Z.div_mod_to_equations; lia). apply KS. left. exact EF. }
  subst fv. br_f B. zstep.
  destruct (Z.eq_dec rv 0) as [ER|ER].
  - subst rv. br_t B2. apply KS. right. reflexivity.
  - br_f_by B2 ltac:(Z.div_mod_to_equations; lia).
    do 9 zstep. rewrite ?(Z.mod_small s5v 18446744073709551616), ?(Z.mod_small rv 18446744073709551616) by lia.
    exact (KR eq_refl ER).
Qed.

 
Lemma ss40_s10 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15
                    x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S40_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S40_RET_REPORT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S40_RET_REPORT, S40_EXIT in *.
  do 3 zstep. exact K.
Qed.

 
Lemma eqb_ev0_40 : forall ev, -2^31 <= ev < 2^31 -> bv_eqb (Z_to_bv 64 ev) (Z_to_bv 64 0) = (ev =? 0).
Proof.
  intros ev R. unfold bv_eqb. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616.
  destruct (Z.eqb_spec ev 0) as [-> | NE]; [reflexivity |].
  apply Z.eqb_neq. rewrite Zmod_0_l. Z.div_mod_to_equations. lia.
Qed.

 
Lemma snez5_40 : forall ev, -2^31 <= ev < 2^31 ->
  Z.b2z (0 <? (ev + 5) mod 18446744073709551616) = (if ev =? -5 then 0 else 1).
Proof.
  intros ev R.
  destruct (Z.eqb_spec ev (-5)) as [-> | NE]; [reflexivity |].
  assert (P : 0 < (ev + 5) mod 18446744073709551616) by (Z.div_mod_to_equations; lia).
  rewrite (proj2 (Z.ltb_lt _ _) P). reflexivity.
Qed.



Definition rc40U (fv rv ev s5v s6v : Z) : Z :=
  if negb (rv =? 0) then 0
  else if fv =? 0 then (if (s6v =? 0) || (s5v =? 0) || (ev =? 0) then 0 else if ev =? -5 then 0 else 1)
  else (if ev =? 0 then 0 else if ev =? -5 then 0 else 1).

 
Local Ltac ev_ne0_40 B ev RE E7 :=
  first [ br_f_by B ltac:(Z.div_mod_to_equations; lia)
        | destruct (bv_eqb (Z_to_bv 64 ev) (Z_to_bv 64 0)) eqn:B;
          [exfalso; rewrite (eqb_ev0_40 ev RE) in B; apply Z.eqb_eq in B; exact (E7 B)|] ].

 
Lemma ss40_rc : forall (Q : machine_state -> Prop) (SP fv rv ev s5v s6v : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= fv < 2^64 -> 0 <= rv < 2^64 -> -2^31 <= ev < 2^31 -> 0 <= s5v < 2^64 -> 0 <= s6v < 2^64 ->
  (forall z23 : word,
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (rc40U fv rv ev s5v s6v)) x10 x11 x12 x13 x14
                       x15 x16 x17 (Z_to_bv 64 fv) x19 x20 (Z_to_bv 64 s5v) (Z_to_bv 64 s6v) z23 (Z_to_bv 64 rv)
                       x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S40_EXIT) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 fv) x19 x20 (Z_to_bv 64 s5v) (Z_to_bv 64 s6v) (Z_to_bv 64 ev) (Z_to_bv 64 rv)
                    x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S40_RCB) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RF RR RE R5 R6 K. unfold S40_RCB, S40_EXIT in *.
  zstep.
  destruct (Z.eq_dec rv 0) as [ER|ER].
  2: {  
       br_t_by B ltac:(Z.div_mod_to_equations; lia). do 2 zstep.
       assert (C : rc40U fv rv ev s5v s6v = 0) by (unfold rc40U; rewrite (proj2 (Z.eqb_neq rv 0) ER); reflexivity).
       rewrite C in K. exact (K _). }
  subst rv. br_f B. zstep.
  destruct (Z.eq_dec fv 0) as [EF|EF].
  -  
    subst fv. br_t B2. do 2 zstep.
    destruct (Z.eq_dec s6v 0) as [E6|E6].
    + subst s6v. br_t B3. exact (K _).
    + br_f_by B3 ltac:(Z.div_mod_to_equations; lia). zstep.
      destruct (Z.eq_dec s5v 0) as [E5|E5].
      * subst s5v. br_t B4.
        assert (C : rc40U 0 0 ev 0 s6v = 0) by (unfold rc40U; rewrite (proj2 (Z.eqb_neq s6v 0) E6); reflexivity).
        rewrite C in K. exact (K _).
      * br_f_by B4 ltac:(Z.div_mod_to_equations; lia). zstep.
        destruct (Z.eq_dec ev 0) as [E7|E7].
        -- subst ev. br_t B5.
           assert (C : rc40U 0 0 0 s5v s6v = 0)
             by (unfold rc40U; rewrite (proj2 (Z.eqb_neq s6v 0) E6), (proj2 (Z.eqb_neq s5v 0) E5); reflexivity).
           rewrite C in K. exact (K _).
        -- ev_ne0_40 B5 ev RE E7.
            
           do 3 zstep.
           rewrite (snez5_40 ev RE).
           assert (C : rc40U 0 0 ev s5v s6v = (if ev =? -5 then 0 else 1))
             by (unfold rc40U; rewrite (proj2 (Z.eqb_neq s6v 0) E6), (proj2 (Z.eqb_neq s5v 0) E5),
                   (proj2 (Z.eqb_neq ev 0) E7); reflexivity).
           rewrite C in K. exact (K _).
  -  
    br_f_by B2 ltac:(Z.div_mod_to_equations; lia). zstep.
    destruct (Z.eq_dec ev 0) as [E7|E7].
    + subst ev. br_t B3. do 2 zstep.
      assert (C : rc40U fv 0 0 s5v s6v = 0) by (unfold rc40U; rewrite (proj2 (Z.eqb_neq fv 0) EF); reflexivity).
      rewrite C in K. exact (K _).
    + ev_ne0_40 B3 ev RE E7.
       
      do 4 zstep.
      rewrite (snez5_40 ev RE).
      assert (C : rc40U fv 0 ev s5v s6v = (if ev =? -5 then 0 else 1))
        by (unfold rc40U; rewrite (proj2 (Z.eqb_neq fv 0) EF), (proj2 (Z.eqb_neq ev 0) E7); reflexivity).
      rewrite C in K. exact (K _).
Qed.

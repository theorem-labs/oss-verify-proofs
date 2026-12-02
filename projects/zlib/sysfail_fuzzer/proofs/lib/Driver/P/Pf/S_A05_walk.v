(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import deflateTune_siteOS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition S_T5_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x10ac)).         
Definition S_T5_RET_WD : Z := (addr! (AddrPS.f_dsl_step + 0x10b8)).        
Definition S_T5_RET_TUNE : Z := (addr! (AddrPS.f_dsl_step + 0x1198)).      
Definition S_T5_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x11c0)).      
Definition S_T5_WANT_DEF : Z := AddrPS.f_want_def.
Definition S_T5_NOTE : Z := AddrPS.f_dsl_note.
Definition S_FMT_DEF_TUNE : Z := AddrPS.a_dsl_step_25.    

Lemma S_T5_ENTRY_arm : S_T5_ENTRY = S_ARM_ENTRY 5.
Proof. vm_compute. reflexivity. Qed.

 
Definition t5_pc1 (v : vmc) (payload : list byte) : Z := snd (u16_fun (mv_frame_end v) payload (mv_pc v)).
Definition t5_pc2 (v : vmc) (payload : list byte) : Z := snd (u16_fun (mv_frame_end v) payload (t5_pc1 v payload)).
Definition t5_pc3 (v : vmc) (payload : list byte) : Z := snd (u16_fun (mv_frame_end v) payload (t5_pc2 v payload)).
Definition t5_pc4 (v : vmc) (payload : list byte) : Z := snd (obyte (mv_frame_end v) payload (t5_pc3 v payload)).
Definition t5_u1 (v : vmc) (payload : list byte) : Z := fst (u16_fun (mv_frame_end v) payload (mv_pc v)).
Definition t5_u2 (v : vmc) (payload : list byte) : Z := fst (u16_fun (mv_frame_end v) payload (t5_pc1 v payload)).
Definition t5_u3 (v : vmc) (payload : list byte) : Z := fst (u16_fun (mv_frame_end v) payload (t5_pc2 v payload)).
Definition t5_b (v : vmc) (payload : list byte) : Z := fst (obyte (mv_frame_end v) payload (t5_pc3 v payload)).

 
Lemma land64_nz5 : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

 
Lemma t5_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_T5_RET_WD) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T5_WANT_DEF) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T5_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_T5_ENTRY, S_T5_WANT_DEF, S_T5_RET_WD in *.
   
  zstep. zstep. zstep. exact K.
Qed.

Definition S_T5_BNEZ : Z := (addr! (AddrPS.f_dsl_step + 0x1104)).         



Lemma t5_ms259 : forall u, 0 <= u < 65536 ->
  Z.land (Z.land (u + - Z.land (Z.shiftr (Z.land (Z.land u 65535 * 64777) 18446744073709551615) 24 * 259) 18446744073709551615)
                 18446744073709551615) 65535 = u mod 259.
Proof.
  intros u Hu.
  assert (Kq : forall x, 0 <= x < 65536 -> Z.shiftr (x * 64777) 24 = x / 259).
  { intros x Hx. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 24) with 16777216.
    pose proof (Z.div_mod x 259 ltac:(lia)) as Ex. pose proof (Z.mod_pos_bound x 259 ltac:(lia)) as Rx.
    assert (Bx : 0 <= x / 259 < 254) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
    symmetry. apply Z.div_unique with (r := 27 * (x / 259) + 64777 * (x mod 259)); [left; lia| lia]. }
  change 65535 with (Z.ones 16). change 18446744073709551615 with (Z.ones 64).
  rewrite !Z.land_ones by lia. change (2 ^ 16) with 65536. change (2 ^ 64) with 18446744073709551616.
  rewrite (Z.mod_small u 65536) by lia.
  rewrite (Z.mod_small (u * 64777) 18446744073709551616) by lia.
  rewrite (Kq u Hu).
  pose proof (Z.div_mod u 259 ltac:(lia)) as Eu. pose proof (Z.mod_pos_bound u 259 ltac:(lia)) as Ru.
  assert (Bu : 0 <= u / 259 < 254) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  rewrite (Z.mod_small (u / 259 * 259) 18446744073709551616) by lia.
  replace (u + - (u / 259 * 259)) with (u mod 259) by lia.
  rewrite !(Z.mod_small (u mod 259)) by lia. reflexivity.
Qed.

 
Lemma t5_chain : forall b, 0 <= b < 256 ->
  Z.land (Z.land (b + Z.land (Z.land (Z.b2z (b <? 128) + -1) 18446744073709551615) 18446744073709551488) 18446744073709551615)
         65535 = b mod 128.
Proof.
  intros b Hb. destruct (Z.ltb_spec b 128) as [LT|GE]; cbn [Z.b2z].
  - replace (Z.land (Z.land (1 + -1) 18446744073709551615) 18446744073709551488) with 0 by reflexivity.
    change 65535 with (Z.ones 16). change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia.
    rewrite Z.add_0_r. rewrite !Z.mod_small by lia. reflexivity.
  - replace (Z.land (Z.land (0 + -1) 18446744073709551615) 18446744073709551488) with 18446744073709551488 by reflexivity.
    change 65535 with (Z.ones 16). change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia.
    replace (b + 18446744073709551488) with ((b - 128) + 1 * 2 ^ 64) by lia. rewrite Z.mod_add by lia.
    rewrite (Z.mod_small (b - 128) (2 ^ 64)) by lia. rewrite (Z.mod_small (b - 128) (2 ^ 16)) by lia.
    apply Z.mod_unique with (q := 1); lia.
Qed.

 
Lemma t5_tail : forall (Q : machine_state -> Prop) (vA pv u1 u2 u3 b : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= u1 < 65536 -> 0 <= u2 < 65536 -> 0 <= u3 < 65536 -> 0 <= b < 256 ->
  (forall (y10 y11 y12 y13 y14 : word), pv = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 y10 y11 y12 y13 y14 x15 x16 x17
                      (Z_to_bv 64 pv) (Z_to_bv 64 u1) (Z_to_bv 64 u2) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (forall (g l n ch : Z) (y15 y16 : word), pv <> 0 -> g = u1 mod 259 -> l = u2 mod 259 -> n = u3 mod 259 -> ch = b mod 128 + 1 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_T5_RET_TUNE) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 g) (Z_to_bv 64 pv)
                      (Z_to_bv 64 g) (Z_to_bv 64 l) (Z_to_bv 64 n) (Z_to_bv 64 ch) y15 y16 x17
                      (Z_to_bv 64 pv) (Z_to_bv 64 l) (Z_to_bv 64 n) (Z_to_bv 64 ch) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_DEFLATETUNE_S) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 u3) (Z_to_bv 64 b) x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 pv) (Z_to_bv 64 u1) (Z_to_bv 64 u2) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T5_BNEZ) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR U1 U2 U3 B KS KT.
  unfold S_T5_BNEZ, S_T5_RET_TUNE, S_DEPI, P_DEFLATETUNE_S in *.
   
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.   zstep. apply KS. reflexivity.
  - br_t B0. try clear B0.
    

    do 35 zstep.
    eapply KT; [exact PNZ| apply t5_ms259; lia| apply t5_ms259; lia| apply t5_ms259; lia|].
    rewrite (t5_chain b) by lia. reflexivity.
Qed.



Lemma t5_rd : forall (Q : machine_state -> Prop) (vA pv : Z) (v : vmc) (payload : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) payload -> mem_inv psegsS m -> opnd_pre vA v payload -> 0 <= pv < 2^64 ->
   
  (forall (m' : word -> option byte) (y1 y10 y11 y12 y13 y14 y19 y20 : word), pv = 0 ->
     VAT psegsS m' vA (set_pc v (t5_pc4 v payload)) -> u8ro psegsS m' (mv_prog v) payload ->
     munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR y1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 y10 y11 y12 y13 y14 x15 x16 x17
                      (Z_to_bv 64 pv) y19 y20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m' (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte) (g l n ch : Z) (y15 y16 : word), pv <> 0 ->
     g = t5_u1 v payload mod 259 -> l = t5_u2 v payload mod 259 -> n = t5_u3 v payload mod 259 ->
     ch = t5_b v payload mod 128 + 1 ->
     VAT psegsS m' vA (set_pc v (t5_pc4 v payload)) -> u8ro psegsS m' (mv_prog v) payload ->
     munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_T5_RET_TUNE) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 g) (Z_to_bv 64 pv)
                      (Z_to_bv 64 g) (Z_to_bv 64 l) (Z_to_bv 64 n) (Z_to_bv 64 ch) y15 y16 x17
                      (Z_to_bv 64 pv) (Z_to_bv 64 l) (Z_to_bv 64 n) (Z_to_bv 64 ch) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_DEFLATETUNE_S) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T5_RET_WD) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V PB MI PRE PVR KS KT.
  pose proof PRE as (WF & VP & VB & PL & LE & FE & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
  pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold S_T5_RET_WD, S_T5_RET_TUNE, S_DEPI, P_DEFLATETUNE_S in *.
   
  zstep. zstep. zstep.
  call (P_dsl_u16_spec vA v payload); [exact V| exact PB| exact MI| exact PRE|].
  clear V POST. rename PC into V. rename MI0 into MI. name_mem m2.
  pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) ltac:(lia)) as [R1 P1].
  change (fst (u16_fun (mv_frame_end v) payload (mv_pc v))) with (t5_u1 v payload) in *.
  change (snd (u16_fun (mv_frame_end v) payload (mv_pc v))) with (t5_pc1 v payload) in *.
   
  zstep. zstep. zstep.
  call (P_dsl_u16_spec vA (set_pc v (t5_pc1 v payload)) payload);
    [exact V| exact PB| exact MI| apply opnd_pre_pc; [exact PRE| cbn; lia]|].
  clear V POST. rename PC into V. rename MI0 into MI. name_mem m3. vmcbn. vmcbn_in V.
  pose proof (u16_bounds (mv_frame_end v) payload (t5_pc1 v payload) ltac:(lia)) as [R2 P2].
  change (fst (u16_fun (mv_frame_end v) payload (t5_pc1 v payload))) with (t5_u2 v payload) in *.
  change (snd (u16_fun (mv_frame_end v) payload (t5_pc1 v payload))) with (t5_pc2 v payload) in *.
   
  zstep. zstep. zstep.
  call (P_dsl_u16_spec vA (set_pc v (t5_pc2 v payload)) payload);
    [exact V| exact PB| exact MI| apply opnd_pre_pc; [exact PRE| cbn; lia]|].
  clear V POST. rename PC into V. rename MI0 into MI. name_mem m4. vmcbn. vmcbn_in V.
  pose proof (u16_bounds (mv_frame_end v) payload (t5_pc2 v payload) ltac:(lia)) as [R3 P3].
  change (fst (u16_fun (mv_frame_end v) payload (t5_pc2 v payload))) with (t5_u3 v payload) in *.
  change (snd (u16_fun (mv_frame_end v) payload (t5_pc2 v payload))) with (t5_pc3 v payload) in *.
   
  vat_open V.
  zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (t5_pc3 v payload) (mv_frame_end v)) as [LT|GE].
  2: { br_t K1. clear K1.
        
       assert (EP4 : t5_pc4 v payload = t5_pc3 v payload)
         by (unfold t5_pc4, obyte; destruct (Z.ltb_spec (t5_pc3 v payload) (mv_frame_end v)); [lia| reflexivity]).
       assert (EB : t5_b v payload = 0)
         by (unfold t5_b, obyte; destruct (Z.ltb_spec (t5_pc3 v payload) (mv_frame_end v)); [lia| reflexivity]).
       vfold vA (set_pc v (t5_pc3 v payload)) V. rewrite <- EP4 in V.
       eapply (t5_tail Q vA pv (t5_u1 v payload) (t5_u2 v payload) (t5_u3 v payload) 0);
         [exact PVR| lia| lia| lia| lia| |].
       - intros y10 y11 y12 y13 y14 PZ. eapply KS; [exact PZ| exact V| exact PB| exact MU| exact WM| exact MI].
       - intros g l n ch y15 y16 PNZ Eg El En Ech. eapply KT; [exact PNZ| exact Eg| exact El| exact En| | exact V| exact PB
                                                              | exact MU| exact WM| exact MI].
         rewrite EB. exact Ech. }
  br_f K1. clear K1.
   
  zstep. zstep. zstep. zstep.
  destruct (nth_error_in payload (t5_pc3 v payload) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (t5_pc3 v payload) b0 (wa (mv_prog v + t5_pc3 v payload)) PB NB0
                ltac:(lia) eq_refl) as RD0.
   
  zstep. pose proof (bv_unsigned_in_range 8 b0) as RB0. unfold bv_modulus in RB0. cbn in RB0.
  zstep.
  assert (EP4 : t5_pc4 v payload = t5_pc3 v payload + 1)
    by (unfold t5_pc4, obyte; destruct (Z.ltb_spec (t5_pc3 v payload) (mv_frame_end v)); [reflexivity| lia]).
  assert (EB : t5_b v payload = bv_unsigned b0)
    by (unfold t5_b, obyte; destruct (Z.ltb_spec (t5_pc3 v payload) (mv_frame_end v)); [exact ZB0| lia]).
  vfold vA (set_pc v (t5_pc3 v payload + 1)) V. rewrite <- EP4 in V.
  assert (L255 : Z.land (bv_unsigned b0) 255 = bv_unsigned b0).
  { change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. exact RB0. }
  rewrite L255.
  eapply (t5_tail Q vA pv (t5_u1 v payload) (t5_u2 v payload) (t5_u3 v payload) (bv_unsigned b0));
    [exact PVR| lia| lia| lia| lia| |].
  - intros y10 y11 y12 y13 y14 PZ. eapply KS; [exact PZ| exact V| exact PB| exact MU| exact WM| exact MI].
  - intros g l n ch y15 y16 PNZ Eg El En Ech. eapply KT; [exact PNZ| exact Eg| exact El| exact En| | exact V| exact PB
                                                         | exact MU| exact WM| exact MI].
    rewrite EB. exact Ech.
Qed.

 
Lemma t5_s5 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_T5_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S_FMT_DEF_TUNE) x9 x19 x20 x21 x10 x17
                   x10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T5_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T5_RET_TUNE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_T5_NOTE, S_FMT_DEF_TUNE, S_T5_RET_TUNE, S_T5_RET_NOTE in *.
   
  do 10 zstep. exact K.
Qed.

 
Lemma t5_s6 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_T5_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RC K. unfold S_DEPI, S_T5_RET_NOTE in *.
   
  zstep. zstep.
  replace (Z.b2z (0 <? Z.land rcz 18446744073709551615)) with (if rcz =? 0 then 0 else 1).
  - zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    pose proof (land64_nz5 rcz ltac:(lia) NE). pose proof (Z.land_nonneg rcz 18446744073709551615).
    destruct (Z.ltb_spec 0 (Z.land rcz 18446744073709551615)); [reflexivity| lia].
Qed.

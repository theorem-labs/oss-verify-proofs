(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr Bytes FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require F_memset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
Definition SU_E0_RESET : Z := (addr! (AddrUS.f_target_run + 0xab0)).    
Definition SU_E0_RET : Z := (addr! (AddrUS.f_target_run + 0xab4)).      
Definition SU_E0_BODY : Z := (addr! (AddrUS.f_target_run + 0xabc)).     
Definition SU_E0_TAIL : Z := (addr! (AddrUS.f_target_run + 0xacc)).     
Definition SU_RESET : Z := AddrUS.f_tramp_sysm_reset.

 
 
 
Definition memset_postZ (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (dst c len : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsUS)
    /\ munch [(dst, dst + len)] m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
    /\ rw_cells psegsUS m' dst [CB (Z.to_nat len) (repeat (Z_to_bv 8 (c mod 256)) (Z.to_nat len))].

Lemma memset_specZ : forall (dst c len : Z) ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (junk : list byte),
  0 <= dst < 2^64 -> 0 <= len < 2^64 -> dst + len <= 2^64 -> 0 <= c < 2^64 ->
  rw_cells psegsUS m dst [CB (Z.to_nat len) junk] -> mem_inv psegsUS m ->
  evt psegsUS (memset_postZ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc dst c len m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrUS.f_memset) fc None m (seg_rom psegsUS)).
Proof.
  intros until junk. intros D0 L0 DL C0 DST MI.
  pose proof (F_memset.memset_spec ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m junk) as MS0.
  rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in MS0 by lia.
  eapply evt_mono; [apply MS0; [exact DST| exact MI]|].
  cbv beta. intros ms' PO. unfold F_memset.memset_post in PO. rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in PO by lia. exact PO.
Qed.

 
 
 
Lemma fs_chain : forall {A : Type} (l : list A) (n k p : nat), p = (n + k)%nat -> firstn k (skipn n l) ++ skipn p l = skipn n l.
Proof.
  intros A l n k p ->. rewrite <- (List.firstn_skipn k (skipn n l)) at 2. f_equal. rewrite List.skipn_skipn. f_equal. lia.
Qed.

 
Lemma statics_recast : forall m cs, rw_cells psegsUS m PDSL_STATICS cs -> cells_size cs = 88%nat ->
  exists armed far pad1 pad2 a b c e ih,
    0 <= armed < 256 /\ 0 <= far < 256 /\ length pad1 = 3%nat /\ length pad2 = 3%nat /\ length ih = 48%nat /\
    rw_cells psegsUS m PDSL_STATICS (statics_cells armed far pad1 pad2 a b c e ih).
Proof.
  intros m cs H S.
  assert (L : length (cells_bytes cs) = 88%nat) by (rewrite cells_bytes_length; [exact S| destruct H as [[W _] _]; exact W]).
  set (bs := cells_bytes cs) in *.
  exists (bv_unsigned (nth 0 bs (Z_to_bv 8 0))), (bv_unsigned (nth 4 bs (Z_to_bv 8 0))),
         (firstn 3 (skipn 1 bs)), (firstn 3 (skipn 5 bs)),
         (zjunk (firstn 8 (skipn 8 bs))), (zjunk (firstn 8 (skipn 16 bs))), (zjunk (firstn 8 (skipn 24 bs))), (zjunk (firstn 8 (skipn 32 bs))),
         (skipn 40 bs).
  pose proof (bv_unsigned_in_range 8 (nth 0 bs (Z_to_bv 8 0))) as R0. pose proof (bv_unsigned_in_range 8 (nth 4 bs (Z_to_bv 8 0))) as R4.
  unfold bv_modulus in R0, R4. cbn in R0, R4.
  split; [lia|]. split; [lia|]. split; [rewrite length_firstn, length_skipn; lia|]. split; [rewrite length_firstn, length_skipn; lia|].
  split; [rewrite length_skipn; lia|].
  unfold statics_cells. eapply rw_cells_recast; [exact H| | | cbn; rewrite S; reflexivity].
  - cbn. rewrite !length_firstn, !length_skipn. repeat split; lia.
  - cbn [cells_bytes cbytes app]. rewrite !definitions.Z_to_bv_bv_unsigned.
    pose proof (junk8_C8 (firstn 8 (skipn 8 bs)) ltac:(rewrite length_firstn, length_skipn; lia)) as E1. cbn [cells_bytes cbytes] in E1. rewrite app_nil_r in E1.
    pose proof (junk8_C8 (firstn 8 (skipn 16 bs)) ltac:(rewrite length_firstn, length_skipn; lia)) as E2. cbn [cells_bytes cbytes] in E2. rewrite app_nil_r in E2.
    pose proof (junk8_C8 (firstn 8 (skipn 24 bs)) ltac:(rewrite length_firstn, length_skipn; lia)) as E3. cbn [cells_bytes cbytes] in E3. rewrite app_nil_r in E3.
    pose proof (junk8_C8 (firstn 8 (skipn 32 bs)) ltac:(rewrite length_firstn, length_skipn; lia)) as E4. cbn [cells_bytes cbytes] in E4. rewrite app_nil_r in E4.
    rewrite E1, E2, E3, E4, app_nil_r.
    fold bs. clearbody bs. clear -L.
    rewrite (fs_chain bs 32 8 40) by reflexivity. rewrite (fs_chain bs 24 8 32) by reflexivity.
    rewrite (fs_chain bs 16 8 24) by reflexivity. rewrite (fs_chain bs 8 8 16) by reflexivity.
    do 8 (destruct bs as [|? bs]; [cbn in L; lia|]). cbn. reflexivity.
Qed.

Local Ltac unf := unfold slregsSU, SU_E0, SU_E0_RESET, SU_E0_RET, SU_E0_BODY, SU_E0_TAIL, SU_S0, SU_RESET, SU_FREE, SU_VH_OFF, SU_VH_END in *.
Local Ltac unband H := unfold SUCONSTS, const_cellsSU, SU_BAND_OFF in H; cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed] in H;
                       unfold SU_IHDR, SU_RSTDOUT, SU_FMT_SNAP, SU_FMT_ALLOCS, SU_FMT_SHORT, SU_VH_OFF in H.
Local Ltac reband := unfold SUCONSTS, const_cellsSU, SU_BAND_OFF; cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed];
                     unfold SU_IHDR, SU_RSTDOUT, SU_FMT_SNAP, SU_FMT_ALLOCS, SU_FMT_SHORT, SU_VH_OFF.

 
 
 
Lemma tr_E0a : forall (Q : machine_state -> Prop) (SPF rep : Z) (k : suconst) (af armed far a b c e : Z) (pad1 pad2 ih : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> length ih = 48%nat ->
  SUCONSTS m SPF k af -> rw_cells psegsUS m PDSL_STATICS (statics_cells armed far pad1 pad2 a b c e ih) -> mem_inv psegsUS m ->
  (forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     SUCONSTS m' SPF k af ->
     rw_cells psegsUS m' PDSL_STATICS (statics_cells armed far pad1 pad2 0 0 0 0 (repeat (Z_to_bv 8 0) 48)) ->
     munch [(PDSL_STATICS + 8, PDSL_STATICS + 88)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_E0_RET) x3 x4 y5 y6 y7 (Z_to_bv 64 (PDSL_STATICS + 40)) y11 y12 y13 y14 y15 y16 y17
                          x20 x25 x27 y28 y29 y30 y31)
           F (Z_to_bv 64 SU_RESET) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_E0) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB LIH BD STC MI K. unf.
  pose proof (munch_refl [(PDSL_STATICS + 8, PDSL_STATICS + 88)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  unfold PDSL_STATICS in *. unfold SU_TR_FRAME in SPB.
  unfold statics_cells in STC. unband BD.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  apply (proj1 (rw_cells_app psegsUS _ _ [C1 (Z_to_bv 8 armed); CB 3 pad1; C1 (Z_to_bv 8 far); CB 3 pad2; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] [CB 48 ih])) in STC.
  destruct STC as [ST1 ST2]. cbn [cells_size csize Nat.add] in ST2.
  call (memset_specZ (AddrUS.d_dsl_alloc_armed + 40) 0 48); [lia| lia| lia| lia| exact ST2| exact MI|].
  change (Z.to_nat 48) with 48%nat in POST. change (0 mod 256) with 0 in POST. rename MI0 into MI.
  try (replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0xab0)))) with (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0xab0))) by (symmetry; apply ret_pc_even; [lia| reflexivity])).
  name_mem m2.
  assert (STC' : rw_cells psegsUS m2 AddrUS.d_dsl_alloc_armed
                   ([C1 (Z_to_bv 8 armed); CB 3 pad1; C1 (Z_to_bv 8 far); CB 3 pad2; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
                    ++ [CB 48 (repeat (Z_to_bv 8 0) 48)])).
  { apply (proj2 (rw_cells_app psegsUS m2 _ _ _)). split; [exact ST1| cbn [cells_size csize Nat.add]; exact POST]. }
   
  zstep.
  eapply K; [reband; assumption| unfold statics_cells, PDSL_STATICS; exact STC'| | exact WM| exact MI].
  eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia.
Qed.

 
 
 
Lemma tr_E0_head : forall (Q : machine_state -> Prop) (SPF rep : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> VAT psegsUS m (SPF + SU_V_OFF) v -> vmc_wf v ->
  (mv_arena v = 0 ->
     evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_S0) fc None m (seg_rom psegsUS))) ->
  (mv_arena v <> 0 ->
     evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (mv_arena v)) x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_E0_BODY) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_E0_RET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB V WF K0 K1. unf. unfold SU_TR_FRAME, SU_V_OFF in *.
  pose proof (wf_arena v WF) as R1. unfold zu64 in R1.
  vat_open V.
   
  zstep. zstep. destruct (Z.eq_dec (mv_arena v) 0) as [E0|N0].
  - br_t Br. clear Br. rewrite E0. apply K0. exact E0.
  - br_f Br. clear Br. apply K1. exact N0.
Qed.

 
 
 
Lemma tr_E0_body : forall (Q : machine_state -> Prop) (SPF rep A next t : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  0 < A -> A + 16 <= 2^64 -> A mod 16 = 0 -> 0 <= next < 2^64 ->
  rw_cells psegsUS m A [C8 (Z_to_bv 64 next); C8 (Z_to_bv 64 t)] ->
  (forall y11 : word,
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_E0_TAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 A) y11 x12 x13 x14 x15 x16 x17
                          (Z_to_bv 64 next) x25 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_FREE) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_E0_BODY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros A0 AB AM NR BLK K. unf.
  assert (AM8 : A mod 8 = 0) by (clear -AM A0; rewrite <- (Z.mod_mod A 16) in AM by lia; lia).
   
  zstep. zstep. rewrite (land7_mod8 A) by lia. br_f K1. clear K1.
   
  zstep. zstep. apply K.
Qed.

 
 
 
Lemma tr_E0_tail : forall (Q : machine_state -> Prop) (SPF rep next : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x27 x28 x29 x30 x31 : word),
  0 <= next < 2^64 ->
  (next <> 0 ->
     evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 (Z_to_bv 64 next) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 next) x25 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_E0_BODY) fc None m (seg_rom psegsUS))) ->
  (next = 0 ->
     evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 0) x25 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_S0) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 next) x25 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_E0_TAIL) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros NR K1 K0. unf.
   
  zstep. zstep. destruct (Z.eq_dec next 0) as [E0|N0].
  - br_f Br. clear Br. rewrite E0. apply K0. exact E0.
  - br_t Br. clear Br. apply K1. exact N0.
Qed.

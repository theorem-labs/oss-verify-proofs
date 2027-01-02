(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg AllocationControlWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_tr_V.             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_V4_SUB14_walk.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_V3_SUB1_walk.     
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Definition SU_FMT_ALLOC_SHORT : Z := AddrUS.a_target_run_19.    
Definition SU_FMT_ALLOC : Z := AddrUS.a_target_run_29.          

Local Ltac unf := unfold slregsSU, SU_FNV_PRIME, SU_FNV_BASIS, SU_JOIN, SU_FAIL_TAIL, SU_DSL_VNOTE, SU_V_ALLOC, SU_VH_OFF, SU_VH_END,
                         SU_R_SHORT, SU_R_WG, SU_STR_PASS, SU_STR_FAIL, SU_FMT_ALLOC_SHORT, SU_FMT_ALLOC in *.

 
Lemma land_ones32SU : forall x, Z.land x 4294967295 = x mod 2^32.
Proof. intros x. change 4294967295 with (Z.ones 32). apply Z.land_ones. lia. Qed.
Lemma subw_land32SU : forall n ab, Z.land (Z.land (bv_swrap 32 (n - bv_unsigned (sx32 (Z_to_bv 64 ab)))) 18446744073709551615) 4294967295 = (n - ab) mod 2^32.
Proof.
  intros n ab. rewrite land_ones32SU, land_ones64SU. rewrite <- (unsigned_lit_wrap (bv_swrap 32 _)). apply subw_mod32U.
Qed.

 


 
Lemma tr_S7SU : forall (Q : machine_state -> Prop) (SPF rep lo n : Z) (v : vmc) (payload : list byte) (bits : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= lo -> lo + 32 <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> mv_prog v + mv_prog_len v <= lo ->
  rd_okSU SPF lo v payload m ->
  rw_cells psegsUS m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 n)] -> 0 <= n < 2^31 ->
  let got := (n - mv_alloc_base v) mod 2^32 in
  let want := u32_at4SU payload (mv_pc v) in
   
  (forall (y12 : word), mv_frame_end v - mv_pc v < 4 ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_R_SHORT) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_ALLOC_SHORT)
                          y12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m (seg_rom psegsUS))) ->
   
  (forall (m' : word -> option byte), 4 <= mv_frame_end v - mv_pc v ->
     rd_okSU SPF lo (set_pc v (mv_pc v + 4)) payload m' -> munch (rdWSU SPF) m m' -> wmono psegsUS m m' ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_R_WG) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_ALLOC)
                          (Z_to_bv 64 want) (Z_to_bv 64 got) (Z_to_bv 64 (pf_strSU (want =? got))) x15 x16 x17
                          (Z_to_bv 64 got) (Z_to_bv 64 want) x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_V_ALLOC) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros LO0 LO SPB PLO RD AEF NB. cbv zeta. intros K1 K2.
  pose proof RD as (V & WF & MI & PB & PRE & ST).
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_alloc_base v WF) as R3.
  unfold zu64, zu32 in R1, R2, R3.
  pose proof PRE as (_ & _ & _ & _ & PL & LE & FE & _).
  unf. unfold SU_TR_FRAME in *.
   
  zstep.
  eapply evt_cut; [eapply (aef_alloc_count_spec); [exact AEF| exact NB]|]. cbv beta. intros ms1 ->.
  rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0x548))) by (cbn; lia).
  vat_open V.
   
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 4) as [LT|GE].
  { br_f Br. clear Br.   zstep. zstep. zstep. zstep. apply (K1 _ LT). }
  br_t Br. clear Br.
   
  zstep. zstep. zstep. zstep.
  rewrite subw_land32SU.
  pose proof (Z.mod_pos_bound (n - mv_alloc_base v) (2^32) ltac:(lia)) as GR.
  zstep. zstep. clear V.
  eapply evt_cut; [eapply (dsl_u32_spec SPF (SPF + 432) v payload lo); [exact (proj1 RD)| exact PB| exact MI| exact PRE| exact ST| lia| lia| lia]|].
  cbv beta. intros ms2 (z1 & y11 & y12 & y13 & m2 & -> & MU & WM & MI2 & V2 & PB2 & ST2).
  rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0x6a4))) by (cbn; lia).
  destruct (rd_ok_u32SU SPF lo v payload m m2 RD ltac:(lia) V2 PB2 MI2 ST2) as (EV & RD2). rewrite EV.
  clear V2 PB2.
  pose proof (u32_at4SU_range payload (mv_pc v)) as WR.
  specialize (K2 m2 GE RD2 MU WM).
   
  zstep. zstep.
  destruct (Z.eqb_spec (u32_at4SU payload (mv_pc v)) ((n - mv_alloc_base v) mod 2^32)) as [E|NE].
  - br_t Br. clear Br.
    try rewrite (proj2 (Z.eqb_eq _ _) E) in K2. cbv beta iota delta [pf_strSU SU_STR_PASS SU_STR_FAIL] in K2.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    exact K2.
  - br_f Br. clear Br.
    try rewrite (proj2 (Z.eqb_neq _ _) NE) in K2. cbv beta iota delta [pf_strSU SU_STR_PASS SU_STR_FAIL] in K2.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    exact K2.
Qed.

(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg AllocationControlWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_tr_V.        
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Definition SU_FMT_SLOT_SHORT : Z := AddrUS.a_target_run_13.     
Definition SU_FMT_COUNT_SHORT : Z := AddrUS.a_target_run_17.    
Definition SU_FMT_SLOT_RANGE : Z := AddrUS.a_target_run_20.     
Definition SU_FMT_COUNT_UNKNOWN : Z := AddrUS.a_target_run_24.  
Definition SU_FMT_COUNT : Z := AddrUS.a_target_run_32.          
Definition SU_FMT_SLOT : Z := AddrUS.a_target_run_33.           
Definition SU_STR_PASS : Z := AddrUS.a_target_run_26.           
Definition SU_STR_FAIL : Z := AddrUS.a_target_run_23.           
Definition pf_strSU (ok : bool) : Z := if ok then SU_STR_PASS else SU_STR_FAIL.
 
Definition SU_R_SHORT : Z := (addr! (AddrUS.f_target_run + 0x56c)).    
Definition SU_R_COUNT : Z := (addr! (AddrUS.f_target_run + 0x890)).    
Definition SU_R_SLOT : Z := (addr! (AddrUS.f_target_run + 0x8bc)).     

Local Ltac unf := unfold slregsSU, SU_FNV_PRIME, SU_FNV_BASIS, SU_JOIN, SU_FAIL_TAIL, SU_DSL_VNOTE, SU_V_COUNT, SU_V_SLOT, SU_VH_OFF, SU_VH_END,
                         SU_R_SHORT, SU_R_COUNT, SU_R_SLOT, SU_STR_PASS, SU_STR_FAIL, SU_FMT_COUNT_SHORT, SU_FMT_COUNT_UNKNOWN, SU_FMT_COUNT,
                         SU_FMT_SLOT_SHORT, SU_FMT_SLOT_RANGE, SU_FMT_SLOT in *.

 
Definition count_gotSU (v : vmc) (sel : Z) : Z :=
  if sel =? 0 then mv_steps v else if sel =? 1 then mv_n_ok v else if sel =? 2 then mv_n_liberr v else mv_n_skip v.

 
 
 
 
Lemma tr_ret_countSU : forall (Q : machine_state -> Prop) (SPF rep want got : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x28 x29 x30 x31 : word),
  0 <= want < 2^64 -> 0 <= got < 2^64 ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 want) (Z_to_bv 64 got) x28 x29 x30 x31)
                  F (Z_to_bv 64 (if want =? got then SU_JOIN else SU_FAIL_TAIL)) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 want) (Z_to_bv 64 got) x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_R_COUNT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RW RG K. unf.
  zstep. destruct (Z.eqb_spec want got) as [E|NE].
  - br_f Br. clear Br. zstep. exact K.
  - br_t Br. clear Br. exact K.
Qed.

 
Lemma tr_ret_slotSU : forall (Q : machine_state -> Prop) (SPF rep want got : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x28 x29 x30 x31 : word),
  0 <= want < 2^64 -> 0 <= got < 2^64 ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 want) (Z_to_bv 64 got) x28 x29 x30 x31)
                  F (Z_to_bv 64 (if got =? want then SU_JOIN else SU_FAIL_TAIL)) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 want) (Z_to_bv 64 got) x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_R_SLOT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RW RG K. unf.
  zstep. destruct (Z.eqb_spec got want) as [E|NE].
  - br_f Br. clear Br. zstep. exact K.
  - br_t Br. clear Br. exact K.
Qed.

 


 
Lemma tr_S2SU : forall (Q : machine_state -> Prop) (SPF rep lo : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= lo -> lo + 32 <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> mv_prog v + mv_prog_len v <= lo ->
  rd_okSU SPF lo v payload m ->
  let sel := zbyte_at payload (mv_pc v) in let want := u32_at4SU payload (mv_pc v + 1) in let got := count_gotSU v sel in
   
  (mv_frame_end v - mv_pc v < 5 ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_R_SHORT) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_COUNT_SHORT)
                          x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m (seg_rom psegsUS))) ->
   
  (forall (m' : word -> option byte) (y13 : word), 5 <= mv_frame_end v - mv_pc v -> 4 <= sel ->
     rd_okSU SPF lo (set_pc v (mv_pc v + 5)) payload m' -> munch (rdWSU SPF) m m' -> wmono psegsUS m m' ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_FAIL_TAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_COUNT_UNKNOWN)
                          (Z_to_bv 64 sel) y13 x14 x15 x16 x17 (Z_to_bv 64 sel) (Z_to_bv 64 want) x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m' (seg_rom psegsUS))) ->
   
  (forall (m' : word -> option byte), 5 <= mv_frame_end v - mv_pc v -> sel <= 3 ->
     rd_okSU SPF lo (set_pc v (mv_pc v + 5)) payload m' -> munch (rdWSU SPF) m m' -> wmono psegsUS m m' ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_R_COUNT) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_COUNT)
                          (Z_to_bv 64 sel) (Z_to_bv 64 want) (Z_to_bv 64 got) (Z_to_bv 64 (pf_strSU (want =? got))) x16 x17
                          (Z_to_bv 64 sel) (Z_to_bv 64 want) (Z_to_bv 64 got) x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_V_COUNT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros LO0 LO SPB PLO RD. cbv zeta. intros K1 K2 K3.
  pose proof RD as (V & WF & MI & PB & PRE & ST).
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2.
  pose proof (wf_steps v WF) as C0. pose proof (wf_n_ok v WF) as C1. pose proof (wf_n_liberr v WF) as C2. pose proof (wf_n_skip v WF) as C3.
  unfold zu64 in R1, R2, C0, C1, C2, C3.
  pose proof PRE as (_ & _ & _ & _ & PL & LE & FE & _).
  pose proof (zbyte_at_range payload (mv_pc v)) as BRs. pose proof (u32_at4SU_range payload (mv_pc v + 1)) as WR.
  unf. unfold SU_TR_FRAME in *.
  vat_open V.
   
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 5) as [LT|GE].
  { br_f Br. clear Br.   zstep. zstep. zstep. zstep. zstep. apply (K1 LT). }
  br_t Br. clear Br. clear V.
   
  zstep. zstep.
  eapply evt_cut; [eapply (dsl_u8_spec (SPF + 432) v payload m); [exact (proj1 RD)| exact PB| exact MI| exact PRE]|].
  cbv beta. intros ms1 (y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0x618))) by (cbn; lia).
  rewrite (u8_val_inSU v payload) by lia.
  pose proof (rd_ok_u8SU SPF lo v payload m m1 RD ltac:(lia) ltac:(lia) V1 PB1 MI1 MU1 WM1) as RD1. clear V1 PB1.
  pose proof RD1 as (V1 & WF1 & _ & PB1 & PRE1 & ST1).
   
  zstep. zstep. zstep.
  eapply evt_cut; [eapply (dsl_u32_spec SPF (SPF + 432) (set_pc v (mv_pc v + 1)) payload lo); [exact V1| exact PB1| exact MI1| exact PRE1| exact ST1| lia| lia| vmcbn; lia]|].
  cbv beta. intros ms2 (z1 & z11 & z12 & z13 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2).
  rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0x624))) by (cbn; lia).
  destruct (rd_ok_u32SU SPF lo (set_pc v (mv_pc v + 1)) payload m1 m2 RD1 ltac:(vmcbn; lia) V2 PB2 MI2 ST2) as (EV & RD2).
  rewrite EV. rewrite set_pc_set_pcSU, set_pc_pcSU in RD2. replace (mv_pc v + 1 + 4) with (mv_pc v + 5) in RD2 by lia.
  rewrite set_pc_pcSU.
  assert (MU : munch (rdWSU SPF) m m2).
  { eapply munch_trans; [| exact MU2]. eapply munch_weaken; [| exact MU1]. intros x Hx. unfold rdWSU in *. cbn in *. tauto. }
  assert (WM : wmono psegsUS m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
  clear MU1 MU2 PB1 PB2 V2.
   
  zstep. zstep. zstep.
  destruct (Z.lt_ge_cases (zbyte_at payload (mv_pc v)) 4) as [SL|SG].
  2:{ br_f Br. clear Br.   zstep. zstep. zstep. zstep. zstep. zstep.
      eapply (K2 m2); [lia| lia| exact RD2| exact MU| exact WM]. }
  br_t Br. clear Br.
  pose proof (K3 m2) as K3'. clear K3.
  pose proof (proj1 RD2) as V3. vat_open V3.
   
  zstep. zstep.
  Local Ltac count_tailSU K3' w g :=
    let Br := fresh "Br" in
    zstep; zstep; destruct (Z.eqb_spec w g) as [EQ|NEQ];
    [ br_t Br; clear Br; do 9 zstep; try rewrite (proj2 (Z.eqb_eq _ _) EQ) in K3'; cbv beta iota delta [pf_strSU SU_STR_PASS SU_STR_FAIL] in K3'
    | br_f Br; clear Br; do 10 zstep; try rewrite (proj2 (Z.eqb_neq _ _) NEQ) in K3'; cbv beta iota delta [pf_strSU SU_STR_PASS SU_STR_FAIL] in K3' ].
  destruct (Z.eq_dec (zbyte_at payload (mv_pc v)) 0) as [S0|N0].
  { br_t Br. clear Br. rewrite S0 in K3' |- *. cbn [count_gotSU Z.eqb] in K3'.
    count_tailSU K3' (u32_at4SU payload (mv_pc v + 1)) (mv_steps v); (eapply K3'; [lia| lia| exact RD2| exact MU| exact WM]). }
  br_f Br. clear Br.
   
  zstep. zstep. zstep.
  destruct (Z.eq_dec (zbyte_at payload (mv_pc v)) 2) as [S2|N2].
  { br_t Br. clear Br. rewrite S2 in K3' |- *. cbn [count_gotSU Z.eqb Pos.eqb] in K3'.
    count_tailSU K3' (u32_at4SU payload (mv_pc v + 1)) (mv_n_liberr v); (eapply K3'; [lia| lia| exact RD2| exact MU| exact WM]). }
  br_f Br. clear Br.
   
  zstep. zstep.
  destruct (Z.eq_dec (zbyte_at payload (mv_pc v)) 1) as [S1|N1].
  { br_t Br. clear Br. rewrite S1 in K3' |- *. cbn [count_gotSU Z.eqb Pos.eqb] in K3'.
    count_tailSU K3' (u32_at4SU payload (mv_pc v + 1)) (mv_n_ok v); (eapply K3'; [lia| lia| exact RD2| exact MU| exact WM]). }
  br_f Br. clear Br.
   
  zstep.
  assert (S3 : zbyte_at payload (mv_pc v) = 3) by lia. rewrite S3 in K3' |- *. cbn [count_gotSU Z.eqb Pos.eqb] in K3'.
  count_tailSU K3' (u32_at4SU payload (mv_pc v + 1)) (mv_n_skip v); (eapply K3'; [lia| lia| exact RD2| exact MU| exact WM]).
Qed.

 


 
Lemma tr_S5SU : forall (Q : machine_state -> Prop) (SPF rep lo : Z) (k : suconst) (af : Z) (v : vmc) (payload : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= lo -> lo + 32 <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> mv_prog v + mv_prog_len v <= lo ->
  rd_okSU SPF lo v payload m -> SUCONSTS m SPF k af ->
  let slot := zbyte_at payload (mv_pc v) in let want := zbyte_at payload (mv_pc v + 1) in
   
  (mv_frame_end v - mv_pc v < 2 ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_R_SHORT) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_SLOT_SHORT)
                          x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m (seg_rom psegsUS))) ->
   
  (forall (m' : word -> option byte) (y13 : word), 2 <= mv_frame_end v - mv_pc v -> 16 <= slot ->
     rd_okSU SPF lo (set_pc v (mv_pc v + 2)) payload m' -> munch [(SPF + 432 + 16, SPF + 432 + 24)] m m' -> wmono psegsUS m m' ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_FAIL_TAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_SLOT_RANGE)
                          (Z_to_bv 64 slot) y13 x14 x15 x16 x17 (Z_to_bv 64 slot) x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m' (seg_rom psegsUS))) ->
   
  (forall (m' : word -> option byte) (kd p n : Z), 2 <= mv_frame_end v - mv_pc v -> slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (kd, p, n) ->
     rd_okSU SPF lo (set_pc v (mv_pc v + 2)) payload m' -> munch [(SPF + 432 + 16, SPF + 432 + 24)] m m' -> wmono psegsUS m m' ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_R_SLOT) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_SLOT)
                          (Z_to_bv 64 slot) (Z_to_bv 64 want) (Z_to_bv 64 kd) (Z_to_bv 64 (pf_strSU (kd =? want))) x16 x17
                          (Z_to_bv 64 slot) (Z_to_bv 64 want) (Z_to_bv 64 kd) x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_V_SLOT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros LO0 LO SPB PLO RD BC. cbv zeta. intros K1 K2 K3.
  pose proof RD as (V & WF & MI & PB & PRE & ST).
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
  unfold zu64 in R1, R2. unfold NHANDLES in HL.
  pose proof PRE as (_ & _ & _ & _ & PL & LE & FE & _).
  pose proof (zbyte_at_range payload (mv_pc v)) as BRs. pose proof (zbyte_at_range payload (mv_pc v + 1)) as BRw.
  unf. unfold SU_TR_FRAME in *.
  vat_open V.
   
  zstep. zstep. zstep. zstep.
  destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 2) as [LT|GE].
  { br_f Br. clear Br.   zstep. zstep. zstep. zstep. zstep. apply (K1 LT). }
  br_t Br. clear Br. clear V.
   
  zstep. zstep.
  eapply evt_cut; [eapply (dsl_u8_spec (SPF + 432) v payload m); [exact (proj1 RD)| exact PB| exact MI| exact PRE]|].
  cbv beta. intros ms1 (y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0x578))) by (cbn; lia).
  rewrite (u8_val_inSU v payload) by lia.
  pose proof (rd_ok_u8SU SPF lo v payload m m1 RD ltac:(lia) ltac:(lia) V1 PB1 MI1 MU1 WM1) as RD1. clear V1 PB1.
  pose proof RD1 as (V1 & WF1 & _ & PB1 & PRE1 & ST1).
   
  zstep. zstep. zstep.
  eapply evt_cut; [eapply (dsl_u8_spec (SPF + 432) (set_pc v (mv_pc v + 1)) payload m1); [exact V1| exact PB1| exact MI1| exact PRE1]|].
  cbv beta. intros ms2 (z11 & z12 & z13 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
  rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0x584))) by (cbn; lia).
  rewrite (u8_val_inSU (set_pc v (mv_pc v + 1)) payload) by (rewrite set_pc_pcSU, set_pc_feSU; lia). rewrite set_pc_pcSU.
  pose proof (rd_ok_u8SU SPF lo (set_pc v (mv_pc v + 1)) payload m1 m2 RD1 ltac:(rewrite set_pc_pcSU, set_pc_feSU; lia) ltac:(lia) V2 PB2 MI2 MU2 WM2) as RD2.
  rewrite set_pc_set_pcSU, set_pc_pcSU in RD2. replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in RD2 by lia. clear V2 PB2.
  assert (MU : munch [(SPF + 432 + 16, SPF + 432 + 24)] m m2) by (eapply munch_trans; [exact MU1| exact MU2]).
  assert (WM : wmono psegsUS m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
   
  zstep.
  destruct (Z.lt_ge_cases (zbyte_at payload (mv_pc v)) 16) as [SL|SG].
  2:{ br_f Br. clear Br.   zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply (K2 m2); [lia| lia| exact RD2| exact MU| exact WM]. }
  br_t Br. clear Br.
   
  assert (BC2 : SUCONSTS m2 SPF k af).
  { unfold SUCONSTS in *. eapply (cells_u8SU SPF); [exact BC| exact MU| exact WM|]. rewrite const_cellsSU_size. unfold SU_BAND_OFF. cbn. lia. }
  assert (EL : Z_to_bv 64 (Z.lnot (SPF + 624)) = Z_to_bv 64 (2^64 - 1 - (SPF + 624)) :> word).
  { apply bv_eq. rewrite lnot_valSU by lia. rewrite unsigned_lit by lia. reflexivity. }
  unfold SUCONSTS, const_cellsSU, SU_BAND_OFF, SU_VH_OFF in BC2. rewrite EL in BC2.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (sl24SU (zbyte_at payload (mv_pc v))) by lia.
  br_f Br. clear Br.
   
  destruct (nth_error (mv_h v) (Z.to_nat (zbyte_at payload (mv_pc v)))) as [[[kd p] n]|] eqn:NTH.
  2:{ exfalso. apply nth_error_None in NTH. lia. }
  pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
  pose proof (proj1 RD2) as V2.
  apply (proj1 (VAT_hsplit psegsUS _ (SPF + 432) (set_pc v (mv_pc v + 2)) HL)) in V2. destruct V2 as (VLO & VH & VHI).
  rewrite set_pc_hSU in VH.
  destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
  apply (proj1 (hcells_split3 psegsUS _ (SPF + 432 + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
  rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE. clear VLO VHI VH1 VH2.
  replace (SPF + 432 + 192 + 24 * zbyte_at payload (mv_pc v)) with (SPF + 624 + 24 * zbyte_at payload (mv_pc v)) in VE by lia.
   
  zstep. zstep. zstep. rewrite (sl24SU (zbyte_at payload (mv_pc v))) by lia. zstep.
  remember (SPF + 624 + 24 * zbyte_at payload (mv_pc v)) as hA eqn:EhA.
  zstep. rewrite (sx32_small kd) by lia. subst hA.
   
  zstep.
  pose proof (K3 m2 kd p n) as K3'. clear K3.
  destruct (Z.eqb_spec kd (zbyte_at payload (mv_pc v + 1))) as [E|NE].
  - br_t Br. clear Br.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    try rewrite (proj2 (Z.eqb_eq _ _) E) in K3'. cbv beta iota delta [pf_strSU SU_STR_PASS SU_STR_FAIL] in K3'.
    eapply K3'; [lia| lia| reflexivity| exact RD2| exact MU| exact WM].
  - br_f Br. clear Br.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    try rewrite (proj2 (Z.eqb_neq _ _) NE) in K3'. cbv beta iota delta [pf_strSU SU_STR_PASS SU_STR_FAIL] in K3'.
    eapply K3'; [lia| lia| reflexivity| exact RD2| exact MU| exact WM].
Qed.

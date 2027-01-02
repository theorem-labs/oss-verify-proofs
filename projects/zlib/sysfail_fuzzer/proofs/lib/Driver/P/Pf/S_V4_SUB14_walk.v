(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_V_stmts.       
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
 
Definition S_STR_PASS : Z := AddrPS.a_target_run_24.         
Definition S_STR_FAIL : Z := AddrPS.a_target_run_20.         
Definition pf_strS (ok : bool) : Z := if ok then S_STR_PASS else S_STR_FAIL.
Definition S_FMT_COUNT_SHORT : Z := AddrPS.a_target_run_17.    
Definition S_FMT_COUNT_UNKNOWN : Z := AddrPS.a_target_run_33.  
Definition S_FMT_COUNT : Z := AddrPS.a_target_run_30.          
Definition S_FMT_SLOT_SHORT : Z := AddrPS.a_target_run_13.     
Definition S_FMT_SLOT_RANGE : Z := AddrPS.a_target_run_22.     
Definition S_FMT_SLOT : Z := AddrPS.a_target_run_31.           

Local Ltac unf := unfold slregs, S_FNV_PRIME, S_FNV_BASIS, S_JOIN, S_DSL_VNOTE, S_V_COUNT, S_V_SLOT, S_VH_OFF, S_VH_END,
                         S_T_FAIL, S_STR_PASS, S_STR_FAIL, S_FMT_COUNT_SHORT, S_FMT_COUNT_UNKNOWN, S_FMT_COUNT,
                         S_FMT_SLOT_SHORT, S_FMT_SLOT_RANGE, S_FMT_SLOT in *.

 
Lemma land_ones64 : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.
Lemma lor_shl8 : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 -> Z.lor (Z.land (Z.shiftl hi 8) 18446744073709551615) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite land_ones64, Z.shiftl_mul_pow2 by lia. change (2^8) with 256. rewrite Z.mod_small by lia.
  replace (hi * 256) with (hi * 2^8) by reflexivity. rewrite (lor_pow2 8 lo hi) by (cbn; lia). cbn. lia.
Qed.
Lemma lor_shl16 : forall lo hi, 0 <= lo < 65536 -> 0 <= hi < 65536 -> Z.lor lo (Z.land (Z.shiftl hi 16) 18446744073709551615) = lo + 65536 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite land_ones64, Z.shiftl_mul_pow2 by lia. change (2^16) with 65536. rewrite Z.mod_small by lia.
  rewrite Z.lor_comm. replace (hi * 65536) with (hi * 2^16) by reflexivity. rewrite (lor_pow2 16 lo hi) by (cbn; lia). cbn. lia.
Qed.

 
Definition u32_at (payload : list byte) (pc : Z) : Z :=
  zbyte_at payload pc + 256 * zbyte_at payload (pc + 1) + 65536 * (zbyte_at payload (pc + 2) + 256 * zbyte_at payload (pc + 3)).
Lemma u32_at_range : forall payload pc, 0 <= u32_at payload pc < 2^32.
Proof.
  intros payload pc. unfold u32_at.
  pose proof (zbyte_at_range payload pc). pose proof (zbyte_at_range payload (pc + 1)).
  pose proof (zbyte_at_range payload (pc + 2)). pose proof (zbyte_at_range payload (pc + 3)). lia.
Qed.
Lemma u32_at_succ : forall payload pc,
  zbyte_at payload (pc + 1) + 256 * zbyte_at payload (pc + 2) + 65536 * (zbyte_at payload (pc + 3) + 256 * zbyte_at payload (pc + 4)) = u32_at payload (pc + 1).
Proof.
  intros payload pc. unfold u32_at.
  replace (pc + 1 + 1) with (pc + 2) by lia. replace (pc + 1 + 2) with (pc + 3) by lia. replace (pc + 1 + 3) with (pc + 4) by lia. reflexivity.
Qed.

 
Definition count_got (v : vmc) (sel : Z) : Z :=
  if sel =? 0 then mv_steps v else if sel =? 1 then mv_n_ok v else if sel =? 2 then mv_n_liberr v else mv_n_skip v.

 
 
 
 
Lemma tr_ret_countS : forall (Q : machine_state -> Prop) (SPF want got : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31 : word),
  0 <= want < 2^64 -> 0 <= got < 2^64 ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 want) x25 (Z_to_bv 64 got) x28 x29 x30 x31)
                  F (Z_to_bv 64 (if want =? got then S_JOIN else S_T_FAIL)) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 want) x25 (Z_to_bv 64 got) x28 x29 x30 x31)
                   F (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xb20))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RW RG K. unf.
  zstep. destruct (Z.eqb_spec want got) as [E|NE].
  - br_f Br. clear Br. zstep. exact K.
  - br_t Br. clear Br. exact K.
Qed.

 
Lemma tr_ret_slotS : forall (Q : machine_state -> Prop) (SPF want got : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31 : word),
  0 <= want < 2^64 -> 0 <= got < 2^64 ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 want) x25 (Z_to_bv 64 got) x28 x29 x30 x31)
                  F (Z_to_bv 64 (if got =? want then S_JOIN else S_T_FAIL)) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 want) x25 (Z_to_bv 64 got) x28 x29 x30 x31)
                   F (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xaf8))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RW RG K. unf.
  zstep. destruct (Z.eqb_spec got want) as [E|NE].
  - br_f Br. clear Br. zstep. exact K.
  - br_t Br. clear Br. exact K.
Qed.

 


 
Lemma tr_S2 : forall (Q : machine_state -> Prop) (SPF : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x12 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + S_TR_FRAME <= 2^64 -> VAT psegsS m (SPF + 480) v -> vmc_wf v -> mem_inv psegsS m ->
  u8ro psegsS m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= SPF ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  let sel := zbyte_at payload (mv_pc v) in let want := u32_at payload (mv_pc v + 1) in let got := count_got v sel in
   
  (mv_frame_end v - mv_pc v < 5 ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x6a4))) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (SPF + 480))
                          (Z_to_bv 64 S_FMT_COUNT_SHORT) (Z_to_bv 64 (mv_frame_end v - mv_pc v)) (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_pc v - 1))
                          (Z_to_bv 64 4) x16 x17 x20 x25 x26 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_VNOTE) fc None m (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte) (y13 y14 y15 y16 : word), 5 <= mv_frame_end v - mv_pc v -> 4 <= sel ->
     VAT psegsS m' (SPF + 480) (set_pc v (mv_pc v + 5)) -> munch [(SPF + 496, SPF + 504)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xbc8))) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (SPF + 480))
                          (Z_to_bv 64 S_FMT_COUNT_UNKNOWN) (Z_to_bv 64 sel) y13 y14 y15 y16 x17 x20 x25 x26 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_VNOTE) fc None m' (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte) (y16 : word), 5 <= mv_frame_end v - mv_pc v -> sel <= 3 ->
     VAT psegsS m' (SPF + 480) (set_pc v (mv_pc v + 5)) -> munch [(SPF + 496, SPF + 504)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xb20))) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (SPF + 480))
                          (Z_to_bv 64 S_FMT_COUNT) (Z_to_bv 64 sel) (Z_to_bv 64 want) (Z_to_bv 64 got) (Z_to_bv 64 (pf_strS (want =? got)))
                          y16 x17 (Z_to_bv 64 want) x25 (Z_to_bv 64 got) x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_VNOTE) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (mv_prog v)) (Z_to_bv 64 (mv_frame_end v)) x12 (Z_to_bv 64 (mv_pc v))
                       (Z_to_bv 64 (mv_pc v - 1)) x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_V_COUNT) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PB PL PLO PCFE FEPL. cbv zeta. intros K1 K2 K3. unfold S_TR_FRAME in SPB. unf.
  pose proof (munch_refl [(SPF + 496, SPF + 504)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5.
  pose proof (wf_steps v WF) as C0. pose proof (wf_n_ok v WF) as C1. pose proof (wf_n_liberr v WF) as C2. pose proof (wf_n_skip v WF) as C3.
  unfold zu64 in R1, R2, R5, C0, C1, C2, C3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
   
  zstep. zstep. zstep.
  destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 5) as [LT|GE].
  { br_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. apply (K1 LT). }
  br_t Br. clear Br.
  vat_open V.
   
  zstep. br_f Br. clear Br. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (bs & NBs & ZBs).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v) bs (wa (mv_prog v + mv_pc v)) PB NBs ltac:(lia) eq_refl) as RDs.
  pose proof (zbyte_at_range payload (mv_pc v)) as BRs.
  zstep. cbn beta. rewrite <- ZBs. replace (mv_pc v - 1 + 2) with (mv_pc v + 1) in V |- * by lia.
   
  zstep. br_f Br. clear Br. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v + 1) b0 (wa (mv_prog v + (mv_pc v + 1))) PB NB0 ltac:(lia) eq_refl) as RD0.
  pose proof (zbyte_at_range payload (mv_pc v + 1)) as BR0.
  zstep. cbn beta. rewrite <- ZB0. replace (mv_pc v - 1 + 3) with (mv_pc v + 2) in V |- * by lia. zstep. zstep. br_t Br. clear Br.
   
  zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 2) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v + 2) b1 (wa (mv_prog v + (mv_pc v + 2))) PB NB1 ltac:(lia) eq_refl) as RD1.
  pose proof (zbyte_at_range payload (mv_pc v + 2)) as BR1.
  zstep. cbn beta. rewrite <- ZB1. replace (mv_pc v + 2 + 1) with (mv_pc v + 3) in V |- * by lia. zstep. zstep. br_f Br. clear Br.
   
  zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 3) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v + 3) b2 (wa (mv_prog v + (mv_pc v + 3))) PB NB2 ltac:(lia) eq_refl) as RD2.
  pose proof (zbyte_at_range payload (mv_pc v + 3)) as BR2.
  zstep. cbn beta. rewrite <- ZB2. replace (mv_pc v + 3 + 1) with (mv_pc v + 4) in V |- * by lia. zstep. br_f Br. clear Br.
   
  zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 4) ltac:(lia) ltac:(lia)) as (b3 & NB3 & ZB3).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v + 4) b3 (wa (mv_prog v + (mv_pc v + 4))) PB NB3 ltac:(lia) eq_refl) as RD3.
  pose proof (zbyte_at_range payload (mv_pc v + 4)) as BR3.
  zstep. cbn beta. rewrite <- ZB3. replace (mv_pc v + 4 + 1) with (mv_pc v + 5) in V |- * by lia. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V2 : VAT psegsS mx (SPF + 480) (set_pc v (mv_pc v + 5))) by (unfold set_pc; vat_close; exact V) end.
   
  zstep. zstep.
  destruct (Z.lt_ge_cases (zbyte_at payload (mv_pc v)) 4) as [SL|SG].
  2:{ br_f Br. clear Br. zstep. zstep. zstep. zstep. zstep.
      eapply K2; [lia| lia| exact V2| exact MU| exact WM| exact MI]. }
  br_t Br. clear Br.
   
  zstep. zstep. zstep. zstep.
  rewrite !lor_shl8 by lia. rewrite lor_shl16 by lia.
  rewrite u32_at_succ. pose proof (u32_at_range payload (mv_pc v + 1)) as WR.
  set (want := u32_at payload (mv_pc v + 1)) in *.
  pose proof (fun m' => K3 m') as K3'. clear K3.
   
  Local Ltac count_tailS K3' w g :=
    let Br := fresh "Br" in
    zstep; zstep; destruct (Z.eqb_spec w g) as [EQ|NEQ];
    [ br_t Br; clear Br; do 9 zstep; try rewrite (proj2 (Z.eqb_eq _ _) EQ) in K3'; cbv beta iota delta [pf_strS S_STR_PASS S_STR_FAIL] in K3'
    | br_f Br; clear Br; do 10 zstep; try rewrite (proj2 (Z.eqb_neq _ _) NEQ) in K3'; cbv beta iota delta [pf_strS S_STR_PASS S_STR_FAIL] in K3' ].
   
  zstep.
  destruct (Z.eq_dec (zbyte_at payload (mv_pc v)) 0) as [S0|N0].
  { br_t Br. clear Br. rewrite S0 in K3' |- *. cbn [count_got Z.eqb] in K3'. zstep.
    count_tailS K3' want (mv_steps v); (eapply K3'; [lia| lia| exact V2| exact MU| exact WM| exact MI]). }
  br_f Br. clear Br.
   
  zstep. zstep.
  destruct (Z.eq_dec (zbyte_at payload (mv_pc v)) 2) as [S2|N2].
  { br_t Br. clear Br. rewrite S2 in K3' |- *. cbn [count_got Z.eqb Pos.eqb] in K3'. zstep. zstep. zstep.
    count_tailS K3' want (mv_n_liberr v); (eapply K3'; [lia| lia| exact V2| exact MU| exact WM| exact MI]). }
  br_f Br. clear Br.
   
  zstep.
  destruct (Z.eq_dec (zbyte_at payload (mv_pc v)) 1) as [S1|N1].
  { br_f Br. clear Br. rewrite S1 in K3' |- *. cbn [count_got Z.eqb Pos.eqb] in K3'. zstep. zstep. zstep.
    count_tailS K3' want (mv_n_ok v); (eapply K3'; [lia| lia| exact V2| exact MU| exact WM| exact MI]). }
  br_t Br. clear Br.
  assert (S3 : zbyte_at payload (mv_pc v) = 3) by lia. rewrite S3 in K3' |- *. cbn [count_got Z.eqb Pos.eqb] in K3'. zstep. zstep. zstep.
  count_tailS K3' want (mv_n_skip v); (eapply K3'; [lia| lia| exact V2| exact MU| exact WM| exact MI]).
Qed.

 


 
Lemma tr_S5 : forall (Q : machine_state -> Prop) (SPF : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x12 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + S_TR_FRAME <= 2^64 -> VAT psegsS m (SPF + 480) v -> vmc_wf v -> mem_inv psegsS m ->
  u8ro psegsS m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= SPF ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  let slot := zbyte_at payload (mv_pc v) in let want := zbyte_at payload (mv_pc v + 1) in
   
  (mv_frame_end v - mv_pc v < 2 ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x6a4))) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (SPF + 480))
                          (Z_to_bv 64 S_FMT_SLOT_SHORT) (Z_to_bv 64 (mv_frame_end v - mv_pc v)) (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_pc v - 1))
                          x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_VNOTE) fc None m (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte) (y13 y14 : word), 2 <= mv_frame_end v - mv_pc v -> 16 <= slot ->
     VAT psegsS m' (SPF + 480) (set_pc v (mv_pc v + 2)) -> munch [(SPF + 496, SPF + 504)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xbc8))) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (SPF + 480))
                          (Z_to_bv 64 S_FMT_SLOT_RANGE) (Z_to_bv 64 slot) y13 y14 x15 x16 x17 (Z_to_bv 64 want) x25 x26 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_VNOTE) fc None m' (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte) (kd p n : Z), 2 <= mv_frame_end v - mv_pc v -> slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (kd, p, n) ->
     VAT psegsS m' (SPF + 480) (set_pc v (mv_pc v + 2)) -> munch [(SPF + 496, SPF + 504)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xaf8))) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (SPF + 480))
                          (Z_to_bv 64 S_FMT_SLOT) (Z_to_bv 64 slot) (Z_to_bv 64 want) (Z_to_bv 64 kd) (Z_to_bv 64 (pf_strS (kd =? want)))
                          x16 x17 (Z_to_bv 64 want) x25 (Z_to_bv 64 kd) x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_VNOTE) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (mv_prog v)) (Z_to_bv 64 (mv_frame_end v)) x12 (Z_to_bv 64 (mv_pc v))
                       (Z_to_bv 64 (mv_pc v - 1)) x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_V_SLOT) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PB PL PLO PCFE FEPL. cbv zeta. intros K1 K2 K3. unfold S_TR_FRAME in SPB. unf.
  pose proof (munch_refl [(SPF + 496, SPF + 504)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5. pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
  unfold zu64 in R1, R2, R5. unfold NHANDLES in HL.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
   
  zstep. zstep.
  destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 2) as [LT|GE].
  { br_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. apply (K1 LT). }
  br_t Br. clear Br.
  vat_open V.
   
  zstep. br_f Br. clear Br. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
  pose proof (zbyte_at_range payload (mv_pc v)) as BR0.
  zstep. cbn beta. rewrite <- ZB0. replace (mv_pc v - 1 + 2) with (mv_pc v + 1) in V |- * by lia. zstep. zstep. br_t Br. clear Br.
   
  zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
  pose proof (zbyte_at_range payload (mv_pc v + 1)) as BR1.
  zstep. cbn beta. rewrite <- ZB1. replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in V |- * by lia.
   
  zstep.
  destruct (Z.lt_ge_cases (zbyte_at payload (mv_pc v)) 16) as [SL|SG].
  2:{ br_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply K2; [lia| lia| unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI]. }
  br_t Br. clear Br.
   
  destruct (nth_error (mv_h v) (Z.to_nat (zbyte_at payload (mv_pc v)))) as [[[kd p] n]|] eqn:NTH.
  2:{ exfalso. apply nth_error_None in NTH. lia. }
  pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegsS mx (SPF + 480) (set_pc v (mv_pc v + 2))) by (unfold set_pc; vat_close; exact V) end.
  pose proof V1 as V2.
  apply (proj1 (VAT_hsplit psegsS _ (SPF + 480) (set_pc v (mv_pc v + 2)) HL)) in V1. destruct V1 as (VLO & VH & VHI). cbn [mv_h set_pc] in VH.
  destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
  apply (proj1 (hcells_split3 psegsS _ (SPF + 480 + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
  rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE. clear V.
  zstep. zstep. zstep. zstep.
  match goal with |- context [Z_to_bv 64 (SPF + 672 + ?e)] =>
    replace (SPF + 672 + e) with (SPF + 672 + 24 * zbyte_at payload (mv_pc v))
      by (rewrite ?land_ones64, !Z.shiftl_mul_pow2, ?Z.mod_small by lia; change (2^5) with 32; change (2^3) with 8; rewrite ?Z.mod_small by lia; lia) end.
  replace (SPF + 480 + 192 + 24 * zbyte_at payload (mv_pc v)) with (SPF + 672 + 24 * zbyte_at payload (mv_pc v)) in VE by lia.
  remember (SPF + 672 + 24 * zbyte_at payload (mv_pc v)) as hA eqn:EhA.
  zstep. rewrite (sx32_small kd) by lia. subst hA.
   
  zstep.
  pose proof (fun m' => K3 m' kd p n) as K3'. cbv beta in K3'. clear K3.
  destruct (Z.eqb_spec kd (zbyte_at payload (mv_pc v + 1))) as [E|NE].
  - br_t Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    try rewrite (proj2 (Z.eqb_eq _ _) E) in K3'. cbv beta iota delta [pf_strS S_STR_PASS S_STR_FAIL] in K3'.
    eapply K3'; [lia| lia| reflexivity| exact V2| exact MU| exact WM| exact MI].
  - br_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    try rewrite (proj2 (Z.eqb_neq _ _) NE) in K3'. cbv beta iota delta [pf_strS S_STR_PASS S_STR_FAIL] in K3'.
    eapply K3'; [lia| lia| reflexivity| exact V2| exact MU| exact WM| exact MI].
Qed.

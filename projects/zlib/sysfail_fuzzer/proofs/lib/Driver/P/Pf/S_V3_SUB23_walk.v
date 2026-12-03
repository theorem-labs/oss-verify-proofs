(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_V4_SUB14_walk.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
 
Definition live_hit (kind kd : Z) : bool := negb (kd =? 0) && ((kind =? 0) || (Z.land kd 4294967295 =? kind)).
Fixpoint live_cnt (kind : Z) (hs : list (Z * Z * Z)) : Z :=
  match hs with [] => 0 | (kd, _, _) :: t => (if live_hit kind kd then 1 else 0) + live_cnt kind t end.
Lemma live_cnt_range : forall kind hs, 0 <= live_cnt kind hs <= Z.of_nat (length hs).
Proof. intros kind hs. induction hs as [|[[kd p] n] hs IH]; cbn [live_cnt length]; [lia|]. destruct (live_hit kind kd); lia. Qed.

 
Lemma live_bit_eq : forall kind kd, 0 <= kd < 2^31 -> 0 <= kind < 256 ->
  Z.land (Z.b2z (0 <? kd)) (Z.lor (Z.b2z (kind <? 1)) (Z.b2z (Z.lxor kd kind <? 1))) = (if live_hit kind kd then 1 else 0).
Proof.
  intros kind kd KD KI. unfold live_hit. change 4294967295 with (Z.ones 32). rewrite Z.land_ones, (Z.mod_small kd (2^32)) by lia.
  pose proof (proj2 (Z.lxor_nonneg kd kind) ltac:(lia)) as LX.
  destruct (Z.ltb_spec 0 kd) as [A|A]; destruct (Z.ltb_spec kind 1) as [B|B]; destruct (Z.ltb_spec (Z.lxor kd kind) 1) as [C|C];
    destruct (Z.eqb_spec kd 0) as [D|D]; destruct (Z.eqb_spec kind 0) as [E|E]; destruct (Z.eqb_spec kd kind) as [G|G];
    cbn [Z.b2z Z.land Z.lor negb andb orb]; try reflexivity; try lia.
  all: try (exfalso; assert (X : Z.lxor kd kind = 0) by lia; apply Z.lxor_eq in X; lia).
  all: try (exfalso; subst; rewrite Z.lxor_nilpotent in C; lia).
  all: try reflexivity.
Qed.

 
 
 
Definition S_FMT_LAST_SHORT : Z := AddrPS.a_target_run_14.    
Definition S_FMT_LAST_UNKNOWN : Z := AddrPS.a_target_run_21.  
Definition S_FMT_LAST : Z := AddrPS.a_target_run_29.          
Definition S_FMT_LIVE_SHORT : Z := AddrPS.a_target_run_15.    
Definition S_FMT_LIVE_RANGE : Z := AddrPS.a_target_run_23.    
Definition S_FMT_LIVE : Z := AddrPS.a_target_run_32.          
Definition S_LIVE_LOOP : Z := (addr! (AddrPS.f_target_run + 0x890)).       Definition S_LIVE_DONE : Z := (addr! (AddrPS.f_target_run + 0x8b8)).

Local Ltac unf := unfold slregs, S_FNV_PRIME, S_FNV_BASIS, S_VH_OFF, S_VH_END, S_JOIN, S_DSL_VNOTE, S_V_LAST, S_V_LIVE, S_T_FAIL,
                         S_FMT_LAST_SHORT, S_FMT_LAST_UNKNOWN, S_FMT_LAST, S_FMT_LIVE_SHORT, S_FMT_LIVE_RANGE, S_FMT_LIVE,
                         S_STR_PASS, S_STR_FAIL, S_LIVE_LOOP, S_LIVE_DONE in *.

 
Lemma tr_ret_lastS : forall (Q : machine_state -> Prop) (SPF want got : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31 : word),
  0 <= want < 2^64 -> 0 <= got < 2^64 ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 want) x25 (Z_to_bv 64 got) x28 x29 x30 x31)
                  F (Z_to_bv 64 (if want =? got then S_JOIN else S_T_FAIL)) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 want) x25 (Z_to_bv 64 got) x28 x29 x30 x31)
                   F (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xabc))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RW RG K. unf.
  zstep. destruct (Z.eqb_spec want got) as [E|NE].
  - br_f Br. clear Br. zstep. exact K.
  - br_t Br. clear Br. exact K.
Qed.



Lemma tr_S3 : forall (Q : machine_state -> Prop) (SPF : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x12 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + S_TR_FRAME <= 2^64 -> VAT psegsS m (SPF + 480) v -> vmc_wf v -> mem_inv psegsS m ->
  u8ro psegsS m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= SPF ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  let want := zbyte_at payload (mv_pc v) in
   
  (mv_frame_end v = mv_pc v ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x6a4))) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (SPF + 480))
                          (Z_to_bv 64 S_FMT_LAST_SHORT) x12 (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_pc v - 1)) x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_VNOTE) fc None m (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte), mv_pc v < mv_frame_end v -> 4 <= want ->
     VAT psegsS m' (SPF + 480) (set_pc v (mv_pc v + 1)) -> munch [(SPF + 496, SPF + 504)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xbc8))) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (SPF + 480))
                          (Z_to_bv 64 S_FMT_LAST_UNKNOWN) (Z_to_bv 64 want) (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_pc v + 1)) x15 x16 x17
                          (Z_to_bv 64 want) x25 x26 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_VNOTE) fc None m' (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte), mv_pc v < mv_frame_end v -> want <= 3 ->
     VAT psegsS m' (SPF + 480) (set_pc v (mv_pc v + 1)) -> munch [(SPF + 496, SPF + 504)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xabc))) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (SPF + 480))
                          (Z_to_bv 64 S_FMT_LAST) (Z_to_bv 64 want) (Z_to_bv 64 (mv_last_rc v)) (Z_to_bv 64 (pf_strS (want =? mv_last_rc v))) x15 x16 x17
                          (Z_to_bv 64 want) x25 (Z_to_bv 64 (mv_last_rc v)) x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_VNOTE) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (mv_prog v)) (Z_to_bv 64 (mv_frame_end v)) x12 (Z_to_bv 64 (mv_pc v))
                       (Z_to_bv 64 (mv_pc v - 1)) x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_V_LAST) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PB PL PLO PCFE FEPL. cbv zeta. intros K1 K2 K3. unfold S_TR_FRAME in SPB. unf.
  pose proof (munch_refl [(SPF + 496, SPF + 504)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_last_rc v WF) as R3. pose proof (wf_prog v WF) as R5.
  unfold zu64, zi31 in R1, R2, R3, R5.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
   
  zstep. destruct (Z.eq_dec (mv_frame_end v) (mv_pc v)) as [EQ|NE].
  { br_f Br. clear Br.   zstep. zstep. zstep. zstep. zstep. apply (K1 EQ). }
  br_t Br. clear Br.
  vat_open V.
   
  zstep. br_f Br. clear Br. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB & ZB).
  pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
  pose proof (zbyte_at_range payload (mv_pc v)) as BR.
  zstep. cbn beta. rewrite <- ZB. replace (mv_pc v - 1 + 2) with (mv_pc v + 1) in V |- * by lia.
   
  zstep. zstep.
  destruct (Z.lt_ge_cases (zbyte_at payload (mv_pc v)) 4) as [LT4|GE4].
  2:{ br_f Br. clear Br.   zstep. zstep. zstep. zstep. zstep. zstep.
      eapply K2; [lia| lia| unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI]. }
  br_t Br. clear Br.
   
  zstep. rewrite (sx32_small (mv_last_rc v)) by lia. zstep.
  destruct (Z.eqb_spec (zbyte_at payload (mv_pc v)) (mv_last_rc v)) as [E|NE2].
  - br_t Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K3; [lia| lia| unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI].
  - br_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K3; [lia| lia| unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI].
Qed.



Lemma tr_live_loopS : forall (post pre : list (Z * Z * Z)) (Q : machine_state -> Prop) (SPF hA kind acc : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x13 x14 x15 x16 x17 x20 x25 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + S_TR_FRAME <= 2^64 -> hA = SPF + 672 + 24 * Z.of_nat (length pre) ->
  rw_cells psegsS m hA (hcells post) ->
  (length pre + length post = 16)%nat -> post <> [] ->
  Forall (fun e : Z * Z * Z => let '(kd, _, _) := e in 0 <= kd < 2^31) post ->
  0 <= kind < 256 -> 0 <= acc <= Z.of_nat (length pre) ->
  (forall y11 y13 y14 : word,
     evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (SPF + 1056)) y11 (Z_to_bv 64 kind) y13 y14 x15 x16 x17 x20 x25
                          (Z_to_bv 64 (acc + live_cnt kind post)) x28 x29 x30 x31) F (Z_to_bv 64 S_LIVE_DONE) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 hA) x11 (Z_to_bv 64 kind) x13 x14 x15 x16 x17 x20 x25
                       (Z_to_bv 64 acc) x28 x29 x30 x31) F (Z_to_bv 64 S_LIVE_LOOP) fc None m (seg_rom psegsS)).
Proof.
  induction post as [|e post IH]; intros pre Q SPF hA kind acc m F fc x1 x3 x4 x5 x6 x7 x8 x11 x13 x14 x15 x16 x17 x20 x25 x28 x29 x30 x31
    SP0 SPB EhA RW LEN NE FA KI ACC K; [exfalso; apply NE; reflexivity|].
  unfold S_TR_FRAME in SPB. unf.
  change (e :: post) with ([] ++ e :: post) in RW. apply (proj1 (hcells_split3 psegsS _ _ [] e post)) in RW. destruct RW as (_ & VE & RW2). cbn [Datatypes.length Z.of_nat] in VE, RW2.
  rewrite Z.mul_0_r, Z.add_0_r in VE, RW2. unfold hcell in VE.
  destruct e as [[kd p] n]. apply Forall_cons_iff in FA. destruct FA as [KD FA]. cbn [fst snd] in KD.
  cbn [Datatypes.length] in LEN.
   
  zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (live_bit_eq kind kd) by lia.
  set (b := if live_hit kind kd then 1 else 0) in *.
  assert (BR : 0 <= b <= 1) by (subst b; destruct (live_hit kind kd); lia).
  rewrite (swrap32_id (acc + b)) by lia.
   
  zstep.
  destruct post as [|e' post'].
  -  
    cbn [Datatypes.length Nat.add] in LEN. br_f Br. clear Br. cbn [live_cnt] in K. rewrite Z.add_0_r in K. subst b.
    replace (hA + 24) with (SPF + 1056) by lia. apply K.
  - cbn [Datatypes.length Nat.add] in LEN. br_t Br. clear Br.
    eapply (IH (pre ++ [(kd, p, n)]) Q SPF (hA + 24)); try first [exact SP0| unfold S_TR_FRAME; exact SPB| discriminate| exact FA| lia].
    + rewrite length_app. cbn [Datatypes.length Nat.add]. lia.
    + replace (hA + 24) with (hA + Z.of_nat 24) by lia. exact RW2.
    + rewrite length_app. cbn [Datatypes.length Nat.add]. lia.
    + rewrite length_app. cbn [Datatypes.length Nat.add]. pose proof (live_cnt_range kind (e' :: post')) as LR. lia.
    + intros y11 y13 y14. cbn [live_cnt] in K. subst b. rewrite <- Z.add_assoc. apply K.
Qed.



Lemma tr_S4 : forall (Q : machine_state -> Prop) (SPF : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x12 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + S_TR_FRAME <= 2^64 -> VAT psegsS m (SPF + 480) v -> vmc_wf v -> mem_inv psegsS m ->
  u8ro psegsS m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= SPF ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  let kind := zbyte_at payload (mv_pc v) in let want := zbyte_at payload (mv_pc v + 1) in let got := live_cnt kind (mv_h v) in
   
  (mv_frame_end v - mv_pc v < 2 ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x6a4))) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (SPF + 480))
                          (Z_to_bv 64 S_FMT_LIVE_SHORT) (Z_to_bv 64 (mv_frame_end v - mv_pc v)) (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_pc v - 1))
                          x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_VNOTE) fc None m (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte) (y13 y14 : word), 2 <= mv_frame_end v - mv_pc v -> 64 < kind ->
     VAT psegsS m' (SPF + 480) (set_pc v (mv_pc v + 2)) -> munch [(SPF + 496, SPF + 504)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xbc8))) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (SPF + 480))
                          (Z_to_bv 64 S_FMT_LIVE_RANGE) (Z_to_bv 64 kind) y13 y14 x15 x16 x17 (Z_to_bv 64 want) x25 x26 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_VNOTE) fc None m' (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte), 2 <= mv_frame_end v - mv_pc v -> kind <= 64 ->
     VAT psegsS m' (SPF + 480) (set_pc v (mv_pc v + 2)) -> munch [(SPF + 496, SPF + 504)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xb20))) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (SPF + 480))
                          (Z_to_bv 64 S_FMT_LIVE) (Z_to_bv 64 kind) (Z_to_bv 64 want) (Z_to_bv 64 got) (Z_to_bv 64 (pf_strS (want =? got))) x16 x17
                          (Z_to_bv 64 want) x25 (Z_to_bv 64 got) x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_VNOTE) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (mv_prog v)) (Z_to_bv 64 (mv_frame_end v)) x12 (Z_to_bv 64 (mv_pc v))
                       (Z_to_bv 64 (mv_pc v - 1)) x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_V_LIVE) fc None m (seg_rom psegsS)).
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
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V2 : VAT psegsS mx (SPF + 480) (set_pc v (mv_pc v + 2))) by (unfold set_pc; vat_close; exact V) end.
   
  zstep. zstep.
  destruct (Z.le_gt_cases (zbyte_at payload (mv_pc v)) 64) as [KLE|KGT].
  2:{ br_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply K2; [lia| lia| exact V2| exact MU| exact WM| exact MI]. }
  br_t Br. clear Br.
   
  zstep. zstep.
  pose proof V2 as V3. apply (proj1 (VAT_hsplit psegsS _ (SPF + 480) (set_pc v (mv_pc v + 2)) HL)) in V3. destruct V3 as (VLO & VH & VHI). cbn [mv_h set_pc] in VH.
  clear V.
  assert (E672 : SPF + 672 = SPF + 672 + 24 * Z.of_nat (@Datatypes.length (Z * Z * Z) [])) by (cbn [Datatypes.length Z.of_nat]; lia).
  assert (ACC0 : 0 <= 0 <= Z.of_nat (@Datatypes.length (Z * Z * Z) [])) by (cbn [Datatypes.length Z.of_nat]; lia).
  eapply (tr_live_loopS (mv_h v) [] Q SPF (SPF + 672)); [exact SP0| unfold S_TR_FRAME; exact SPB| exact E672| replace (SPF + 672) with (SPF + 480 + 192) by lia; exact VH
    | rewrite HL; reflexivity| intros E0; rewrite E0 in HL; cbn in HL; lia
    | eapply Forall_impl; [| exact HWF]; intros [[kd' p'] n'] H; cbn in H |- *; unfold zi31, zu64 in H; lia
    | exact BR0| exact ACC0|].
  intros y11 y13 y14. unf. rewrite Z.add_0_l.
  pose proof (live_cnt_range (zbyte_at payload (mv_pc v)) (mv_h v)) as GR. rewrite HL in GR. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in GR.
  set (got := live_cnt (zbyte_at payload (mv_pc v)) (mv_h v)) in *.
   
  zstep.
  pose proof (fun m' => K3 m') as K3'. cbv beta in K3'. clear K3.
  destruct (Z.eqb_spec (zbyte_at payload (mv_pc v + 1)) got) as [E|NE].
  - br_t Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    try rewrite (proj2 (Z.eqb_eq _ _) E) in K3'. cbv beta iota delta [pf_strS S_STR_PASS S_STR_FAIL] in K3'.
    eapply K3'; [lia| lia| exact V2| exact MU| exact WM| exact MI].
  - br_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    try rewrite (proj2 (Z.eqb_neq _ _) NE) in K3'. cbv beta iota delta [pf_strS S_STR_PASS S_STR_FAIL] in K3'.
    eapply K3'; [lia| lia| exact V2| exact MU| exact WM| exact MI].
Qed.

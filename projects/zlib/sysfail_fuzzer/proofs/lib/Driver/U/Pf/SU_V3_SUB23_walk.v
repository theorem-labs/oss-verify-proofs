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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_V4_SUB14_walk.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
 
Definition live_hitSU (kind kd : Z) : bool := negb (kd =? 0) && ((kind =? 0) || (Z.land kd 4294967295 =? kind)).
Fixpoint live_cntSU (kind : Z) (hs : list (Z * Z * Z)) : Z :=
  match hs with [] => 0 | (kd, _, _) :: t => (if live_hitSU kind kd then 1 else 0) + live_cntSU kind t end.
Lemma live_cnt_rangeSU : forall kind hs, 0 <= live_cntSU kind hs <= Z.of_nat (length hs).
Proof. intros kind hs. induction hs as [|[[kd p] n] hs IH]; cbn [live_cntSU length]; [lia|]. destruct (live_hitSU kind kd); lia. Qed.

 
Lemma live_bit_eqSU : forall kind kd, 0 <= kd < 2^31 -> 0 <= kind < 256 ->
  Z.land (Z.b2z (0 <? kd)) (Z.lor (Z.b2z (kind <? 1)) (Z.b2z (Z.lxor kd kind <? 1))) = (if live_hitSU kind kd then 1 else 0).
Proof.
  intros kind kd KD KI. unfold live_hitSU. change 4294967295 with (Z.ones 32). rewrite Z.land_ones, (Z.mod_small kd (2^32)) by lia.
  pose proof (proj2 (Z.lxor_nonneg kd kind) ltac:(lia)) as LX.
  destruct (Z.ltb_spec 0 kd) as [A|A]; destruct (Z.ltb_spec kind 1) as [B|B]; destruct (Z.ltb_spec (Z.lxor kd kind) 1) as [C|C];
    destruct (Z.eqb_spec kd 0) as [D|D]; destruct (Z.eqb_spec kind 0) as [E|E]; destruct (Z.eqb_spec kd kind) as [G|G];
    cbn [Z.b2z Z.land Z.lor negb andb orb]; try reflexivity; try lia.
  all: try (exfalso; assert (X : Z.lxor kd kind = 0) by lia; apply Z.lxor_eq in X; lia).
  all: try (exfalso; subst; rewrite Z.lxor_nilpotent in C; lia).
  all: try reflexivity.
Qed.

 
Lemma swrap32_idSU : forall z, -2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
  intros z H. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2^31). change (bv_modulus 32) with (2^32).
  rewrite Z.mod_small by lia. lia.
Qed.

 
 
 
Definition SU_FMT_LAST_SHORT : Z := AddrUS.a_target_run_14.    
Definition SU_FMT_LAST_UNKNOWN : Z := AddrUS.a_target_run_21.  
Definition SU_FMT_LAST : Z := AddrUS.a_target_run_30.          
Definition SU_FMT_LIVE_SHORT : Z := AddrUS.a_target_run_15.    
Definition SU_FMT_LIVE_RANGE : Z := AddrUS.a_target_run_22.    
Definition SU_FMT_LIVE : Z := AddrUS.a_target_run_31.          
Definition SU_R_LAST : Z := (addr! (AddrUS.f_target_run + 0x840)).       
Definition SU_LIVE_LOOP : Z := (addr! (AddrUS.f_target_run + 0x710)).   Definition SU_LIVE_DONE : Z := (addr! (AddrUS.f_target_run + 0x738)).

Local Ltac unf := unfold slregsSU, SU_FNV_PRIME, SU_FNV_BASIS, SU_VH_OFF, SU_VH_END, SU_JOIN, SU_FAIL_TAIL, SU_DSL_VNOTE, SU_V_LAST, SU_V_LIVE,
                         SU_R_SHORT, SU_R_SLOT, SU_R_LAST, SU_FMT_LAST_SHORT, SU_FMT_LAST_UNKNOWN, SU_FMT_LAST, SU_FMT_LIVE_SHORT,
                         SU_FMT_LIVE_RANGE, SU_FMT_LIVE, SU_STR_PASS, SU_STR_FAIL, SU_LIVE_LOOP, SU_LIVE_DONE in *.

 
Lemma tr_ret_lastSU : forall (Q : machine_state -> Prop) (SPF rep want got : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word),
  0 <= want < 2^64 -> 0 <= got < 2^64 ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 want) (Z_to_bv 64 got) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (if want =? got then SU_JOIN else SU_FAIL_TAIL)) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 want) (Z_to_bv 64 got) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_R_LAST) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RW RG K. unf.
  zstep. destruct (Z.eqb_spec want got) as [E|NE].
  - br_f Br. clear Br. zstep. exact K.
  - br_t Br. clear Br. exact K.
Qed.



Lemma tr_S3SU : forall (Q : machine_state -> Prop) (SPF rep lo : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= lo -> lo + 32 <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> mv_prog v + mv_prog_len v <= lo ->
  rd_okSU SPF lo v payload m ->
  let want := zbyte_at payload (mv_pc v) in
   
  (mv_frame_end v = mv_pc v ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_R_SHORT) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_LAST_SHORT)
                          x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m (seg_rom psegsUS))) ->
   
  (forall (m' : word -> option byte) (y13 : word), mv_pc v < mv_frame_end v -> 4 <= want ->
     rd_okSU SPF lo (set_pc v (mv_pc v + 1)) payload m' -> munch [(SPF + 432 + 16, SPF + 432 + 24)] m m' -> wmono psegsUS m m' ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_FAIL_TAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_LAST_UNKNOWN)
                          (Z_to_bv 64 want) y13 x14 x15 x16 x17 (Z_to_bv 64 want) x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m' (seg_rom psegsUS))) ->
   
  (forall (m' : word -> option byte), mv_pc v < mv_frame_end v -> want <= 3 ->
     rd_okSU SPF lo (set_pc v (mv_pc v + 1)) payload m' -> munch [(SPF + 432 + 16, SPF + 432 + 24)] m m' -> wmono psegsUS m m' ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_R_LAST) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_LAST)
                          (Z_to_bv 64 want) (Z_to_bv 64 (mv_last_rc v)) (Z_to_bv 64 (pf_strSU (want =? mv_last_rc v))) x15 x16 x17
                          (Z_to_bv 64 want) (Z_to_bv 64 (mv_last_rc v)) x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_V_LAST) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros LO0 LO SPB PLO RD. cbv zeta. intros K1 K2 K3.
  pose proof RD as (V & WF & MI & PB & PRE & ST).
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_last_rc v WF) as R3.
  unfold zu64, zi31 in R1, R2, R3.
  pose proof PRE as (_ & _ & _ & _ & PL & LE & FE & _).
  pose proof (zbyte_at_range payload (mv_pc v)) as BRw.
  unf. unfold SU_TR_FRAME in *.
  vat_open V.
   
  zstep. zstep. zstep.
  destruct (Z.eq_dec (mv_frame_end v) (mv_pc v)) as [EQ|NE].
  { br_f Br. clear Br.   zstep. zstep. zstep. zstep. zstep. apply (K1 EQ). }
  br_t Br. clear Br. clear V.
   
  zstep. zstep.
  eapply evt_cut; [eapply (dsl_u8_spec (SPF + 432) v payload m); [exact (proj1 RD)| exact PB| exact MI| exact PRE]|].
  cbv beta. intros ms1 (y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0x59c))) by (cbn; lia).
  rewrite (u8_val_inSU v payload) by lia.
  pose proof (rd_ok_u8SU SPF lo v payload m m1 RD ltac:(lia) ltac:(lia) V1 PB1 MI1 MU1 WM1) as RD1. clear V1 PB1.
   
  zstep. zstep. zstep.
  destruct (Z.lt_ge_cases (zbyte_at payload (mv_pc v)) 4) as [LT4|GE4].
  2:{ br_f Br. clear Br.   zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply (K2 m1); [lia| lia| exact RD1| exact MU1| exact WM1]. }
  br_t Br. clear Br.
  pose proof (proj1 RD1) as V3. vat_open V3.
   
  zstep. rewrite (sx32_small (mv_last_rc v)) by lia. zstep.
  destruct (Z.eqb_spec (zbyte_at payload (mv_pc v)) (mv_last_rc v)) as [E|NE2].
  - br_t Br. clear Br.  
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    try rewrite (proj2 (Z.eqb_eq _ _) E) in K3. cbv beta iota delta [pf_strSU SU_STR_PASS SU_STR_FAIL] in K3.
    eapply (K3 m1); [lia| lia| exact RD1| exact MU1| exact WM1].
  - br_f Br. clear Br.  
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    try rewrite (proj2 (Z.eqb_neq _ _) NE2) in K3. cbv beta iota delta [pf_strSU SU_STR_PASS SU_STR_FAIL] in K3.
    eapply (K3 m1); [lia| lia| exact RD1| exact MU1| exact WM1].
Qed.



Lemma tr_live_loopSU : forall (post pre : list (Z * Z * Z)) (Q : machine_state -> Prop) (SPF rep hA kind acc : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> hA = SPF + 624 + 24 * Z.of_nat (length pre) ->
  rw_cells psegsUS m hA (hcells post) ->
  (length pre + length post = 16)%nat -> post <> [] ->
  Forall (fun e : Z * Z * Z => let '(kd, _, _) := e in 0 <= kd < 2^31) post ->
  0 <= kind < 256 -> 0 <= acc <= Z.of_nat (length pre) ->
  (forall y11 y12 y13 : word,
     evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 1008)) y11 y12 y13 x14 x15 x16 x17 (Z_to_bv 64 kind)
                          (Z_to_bv 64 (acc + live_cntSU kind post)) x27 x28 x29 x30 x31) F (Z_to_bv 64 SU_LIVE_DONE) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 (Z_to_bv 64 hA) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 kind)
                       (Z_to_bv 64 acc) x27 x28 x29 x30 x31) F (Z_to_bv 64 SU_LIVE_LOOP) fc None m (seg_rom psegsUS)).
Proof.
  induction post as [|e post IH]; intros pre Q SPF rep hA kind acc m F fc x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31
    SP0 SPB EhA RW LEN NE FA KI ACC K; [exfalso; apply NE; reflexivity|].
  unfold SU_TR_FRAME in SPB. unf.
  change (e :: post) with ([] ++ e :: post) in RW. apply (proj1 (hcells_split3 psegsUS _ _ [] e post)) in RW. destruct RW as (_ & VE & RW2). cbn [Datatypes.length Z.of_nat] in VE, RW2.
  rewrite Z.mul_0_r, Z.add_0_r in VE, RW2. unfold hcell in VE.
  destruct e as [[kd p] n]. apply Forall_cons_iff in FA. destruct FA as [KD FA]. cbn [fst snd] in KD.
  cbn [Datatypes.length] in LEN.
   
  zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (live_bit_eqSU kind kd) by lia.
  set (b := if live_hitSU kind kd then 1 else 0) in *.
  assert (BR : 0 <= b <= 1) by (subst b; destruct (live_hitSU kind kd); lia).
  rewrite (swrap32_idSU (acc + b)) by lia.
   
  zstep.
  destruct post as [|e' post'].
  -  
    cbn [Datatypes.length Nat.add] in LEN. br_f Br. clear Br. cbn [live_cntSU] in K. rewrite Z.add_0_r in K. subst b.
    replace (hA + 24) with (SPF + 1008) by lia. apply K.
  - cbn [Datatypes.length Nat.add] in LEN. br_t Br. clear Br.
    eapply (IH (pre ++ [(kd, p, n)]) Q SPF rep (hA + 24)); try first [exact SP0| unfold SU_TR_FRAME; exact SPB| discriminate| exact FA| lia].
    + rewrite length_app. cbn [Datatypes.length Nat.add]. lia.
    + replace (hA + 24) with (hA + Z.of_nat 24) by lia. exact RW2.
    + rewrite length_app. cbn [Datatypes.length Nat.add]. lia.
    + rewrite length_app. cbn [Datatypes.length Nat.add]. pose proof (live_cnt_rangeSU kind (e' :: post')) as LR. lia.
    + intros y11 y12 y13. cbn [live_cntSU] in K. subst b. rewrite <- Z.add_assoc. apply K.
Qed.



Lemma tr_S4SU : forall (Q : machine_state -> Prop) (SPF rep lo : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= lo -> lo + 32 <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> mv_prog v + mv_prog_len v <= lo ->
  rd_okSU SPF lo v payload m ->
  let kind := zbyte_at payload (mv_pc v) in let want := zbyte_at payload (mv_pc v + 1) in let got := live_cntSU kind (mv_h v) in
   
  (mv_frame_end v - mv_pc v < 2 ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_R_SHORT) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_LIVE_SHORT)
                          x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m (seg_rom psegsUS))) ->
   
  (forall (m' : word -> option byte) (y13 : word), 2 <= mv_frame_end v - mv_pc v -> 64 < kind ->
     rd_okSU SPF lo (set_pc v (mv_pc v + 2)) payload m' -> munch [(SPF + 432 + 16, SPF + 432 + 24)] m m' -> wmono psegsUS m m' ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_FAIL_TAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_LIVE_RANGE)
                          (Z_to_bv 64 kind) y13 x14 x15 x16 x17 (Z_to_bv 64 kind) x25 (Z_to_bv 64 want) x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m' (seg_rom psegsUS))) ->
   
  (forall (m' : word -> option byte), 2 <= mv_frame_end v - mv_pc v -> kind <= 64 ->
     rd_okSU SPF lo (set_pc v (mv_pc v + 2)) payload m' -> munch [(SPF + 432 + 16, SPF + 432 + 24)] m m' -> wmono psegsUS m m' ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_R_SLOT) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_LIVE)
                          (Z_to_bv 64 kind) (Z_to_bv 64 want) (Z_to_bv 64 got) (Z_to_bv 64 (pf_strSU (want =? got))) x16 x17
                          (Z_to_bv 64 kind) (Z_to_bv 64 got) (Z_to_bv 64 want) x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_V_LIVE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros LO0 LO SPB PLO RD. cbv zeta. intros K1 K2 K3.
  pose proof RD as (V & WF & MI & PB & PRE & ST).
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
  unfold zu64 in R1, R2. unfold NHANDLES in HL.
  pose proof PRE as (_ & _ & _ & _ & PL & LE & FE & _).
  pose proof (zbyte_at_range payload (mv_pc v)) as BRk. pose proof (zbyte_at_range payload (mv_pc v + 1)) as BRw.
  unf. unfold SU_TR_FRAME in *.
  vat_open V.
   
  zstep. zstep. zstep. zstep.
  destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 2) as [LT|GE].
  { br_f Br. clear Br.   zstep. zstep. zstep. zstep. zstep. apply (K1 LT). }
  br_t Br. clear Br. clear V.
   
  zstep. zstep.
  eapply evt_cut; [eapply (dsl_u8_spec (SPF + 432) v payload m); [exact (proj1 RD)| exact PB| exact MI| exact PRE]|].
  cbv beta. intros ms1 (y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0x5bc))) by (cbn; lia).
  rewrite (u8_val_inSU v payload) by lia.
  pose proof (rd_ok_u8SU SPF lo v payload m m1 RD ltac:(lia) ltac:(lia) V1 PB1 MI1 MU1 WM1) as RD1. clear V1 PB1.
  pose proof RD1 as (V1 & WF1 & _ & PB1 & PRE1 & ST1).
   
  zstep. zstep. zstep.
  eapply evt_cut; [eapply (dsl_u8_spec (SPF + 432) (set_pc v (mv_pc v + 1)) payload m1); [exact V1| exact PB1| exact MI1| exact PRE1]|].
  cbv beta. intros ms2 (z11 & z12 & z13 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
  rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0x5c8))) by (cbn; lia).
  rewrite (u8_val_inSU (set_pc v (mv_pc v + 1)) payload) by (rewrite set_pc_pcSU, set_pc_feSU; lia). rewrite set_pc_pcSU.
  pose proof (rd_ok_u8SU SPF lo (set_pc v (mv_pc v + 1)) payload m1 m2 RD1 ltac:(rewrite set_pc_pcSU, set_pc_feSU; lia) ltac:(lia) V2 PB2 MI2 MU2 WM2) as RD2.
  rewrite set_pc_set_pcSU, set_pc_pcSU in RD2. replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in RD2 by lia. clear V2 PB2.
  assert (MU : munch [(SPF + 432 + 16, SPF + 432 + 24)] m m2) by (eapply munch_trans; [exact MU1| exact MU2]).
  assert (WM : wmono psegsUS m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
   
  zstep. zstep. zstep.
  destruct (Z.le_gt_cases (zbyte_at payload (mv_pc v)) 64) as [KLE|KGT].
  2:{ br_f Br. clear Br.   zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply (K2 m2); [lia| lia| exact RD2| exact MU| exact WM]. }
  br_t Br. clear Br.
   
  zstep. zstep.
  pose proof (proj1 RD2) as V3. apply (proj1 (VAT_hsplit psegsUS _ (SPF + 432) (set_pc v (mv_pc v + 2)) HL)) in V3. destruct V3 as (VLO & VH & VHI).
  rewrite set_pc_hSU in VH.
  assert (E624 : SPF + 624 = SPF + 624 + 24 * Z.of_nat (@Datatypes.length (Z * Z * Z) [])) by (cbn [Datatypes.length Z.of_nat]; lia).
  assert (ACC0 : 0 <= 0 <= Z.of_nat (@Datatypes.length (Z * Z * Z) [])) by (cbn [Datatypes.length Z.of_nat]; lia).
  eapply (tr_live_loopSU (mv_h v) [] Q SPF rep (SPF + 624)); [lia| unfold SU_TR_FRAME; lia| exact E624| replace (SPF + 624) with (SPF + 432 + 192) by lia; exact VH
    | rewrite HL; reflexivity| intros E0; rewrite E0 in HL; cbn in HL; lia
    | eapply Forall_impl; [| exact HWF]; intros [[kd' p'] n'] H; cbn in H |- *; unfold zi31, zu64 in H; lia
    | exact BRk| exact ACC0|].
  intros y11' y12' y13'. unf. rewrite Z.add_0_l.
  pose proof (live_cnt_rangeSU (zbyte_at payload (mv_pc v)) (mv_h v)) as GR. rewrite HL in GR. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in GR.
  set (got := live_cntSU (zbyte_at payload (mv_pc v)) (mv_h v)) in *.
   
  zstep.
  pose proof (K3 m2) as K3'. clear K3.
  destruct (Z.eqb_spec (zbyte_at payload (mv_pc v + 1)) got) as [E|NE].
  - br_t Br. clear Br.  
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    try rewrite (proj2 (Z.eqb_eq _ _) E) in K3'. cbv beta iota delta [pf_strSU SU_STR_PASS SU_STR_FAIL] in K3'.
    eapply K3'; [lia| lia| exact RD2| exact MU| exact WM].
  - br_f Br. clear Br.  
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    try rewrite (proj2 (Z.eqb_neq _ _) NE) in K3'. cbv beta iota delta [pf_strSU SU_STR_PASS SU_STR_FAIL] in K3'.
    eapply K3'; [lia| lia| exact RD2| exact MU| exact WM].
Qed.

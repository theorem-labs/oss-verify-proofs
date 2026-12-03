(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.LinuxProcessSem Require Fs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts VmRep VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import H_hsetS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition S9_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0xb04)).       
Definition S9_RET_WD : Z := (addr! (AddrPS.f_dsl_step + 0xb14)).      
Definition S9_RET_U16 : Z := (addr! (AddrPS.f_dsl_step + 0xb60)).     
Definition S9_RET_PEND : Z := (addr! (AddrPS.f_dsl_step + 0xb88)).    
Definition S9_RPATH : Z := (addr! (AddrPS.f_dsl_step + 0x26b8)).      
Definition S9_RET_RESET : Z := (addr! (AddrPS.f_dsl_step + 0x26c0)).  
Definition S9_JOIN : Z := (addr! (AddrPS.f_dsl_step + 0xba4)).        
Definition S9_RET_PRIME : Z := (addr! (AddrPS.f_dsl_step + 0xbbc)).
Definition S9_RET_PEND2 : Z := (addr! (AddrPS.f_dsl_step + 0xbd0)).
Definition S9_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0xbf4)).
Definition S9_EXIT : Z := (addr! (AddrPS.f_dsl_step + 0x37a4)).       
Definition S9_WANT_DEF : Z := AddrPS.f_want_def.
Definition S9_DSL_U16 : Z := AddrPS.f_dsl_u16.
Definition S9_PENDING : Z := AddrPS.f_deflatePending.
Definition S9_RESET : Z := AddrPS.f_deflateReset.
Definition S9_PRIME : Z := AddrPS.f_deflatePrime.
Definition S9_NOTE : Z := AddrPS.f_dsl_note.
Definition S9_FMT : Z := AddrPS.a_dsl_step_19.    

 
Lemma sp9_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsS m -> rw_cells psegsS m (SP + 112) [C8 w0] ->
  (forall m', munch [(SP + 112, SP + 120)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> rw_cells psegsS m' (SP + 112) [C8 (Z_to_bv 64 0)] ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S9_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 (SP + 112)) x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S9_WANT_DEF) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S9_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI FR K. unfold S9_ENTRY, S9_WANT_DEF, S9_RET_WD in *.
  pose proof (munch_refl [(SP + 112, SP + 120)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegsS mx (SP + 112) _ |- _ => rename H into FR1 end | idtac "noFR"];
    first [lazymatch goal with H : mem_inv psegsS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; [exact MU1| exact WM1| exact MI1| exact FR1].
Qed.

 
Definition obyte9 (fe : Z) (payload : list byte) (pc : Z) : Z * Z :=
  if pc <? fe then (zbyte_at payload pc, pc + 1) else (0, pc).
Lemma obyte9_out : forall fe payload pc, fe <= pc -> obyte9 fe payload pc = (0, pc).
Proof. intros fe payload pc H. unfold obyte9. destruct (Z.ltb_spec pc fe); [lia| reflexivity]. Qed.
Lemma obyte9_in : forall fe payload pc, pc < fe -> obyte9 fe payload pc = (zbyte_at payload pc, pc + 1).
Proof. intros fe payload pc H. unfold obyte9. destruct (Z.ltb_spec pc fe); [reflexivity| lia]. Qed.

 
Ltac rdbyte9 payload prog pc PB :=
  let bb := fresh "bb" in let NB := fresh "NB" in let ZB := fresh "ZB" in let RD := fresh "RD" in
  destruct (nth_error_in payload pc ltac:(lia) ltac:(lia)) as (bb & NB & ZB);
  pose proof (u8ro_read psegsS _ prog payload pc bb (wa (prog + pc)) PB NB ltac:(lia) eq_refl) as RD;
  pose proof (zbyte_at_range payload pc);
  zstep; cbn beta; rewrite <- ZB; clear RD NB ZB bb.



Lemma sp9_s1 : forall (Q : machine_state -> Prop) (SP VA pv : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> VAT psegsS m VA v -> vmc_wf v -> mem_inv psegsS m ->
  u8ro psegsS m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= SP ->
  SP <= VA ->    
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v -> 0 <= pv < 2^64 ->
  (forall (m' : word -> option byte) (z11 z12 : word),
     let '(b0, p1) := obyte9 (mv_frame_end v) payload (mv_pc v) in
     VAT psegsS m' VA (set_pc v p1) -> munch [(VA + 16, VA + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S9_RET_U16) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) x9 (Z_to_bv 64 VA) z11 z12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) (Z_to_bv 64 (b0 mod 18)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S9_DSL_U16) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S9_RET_WD) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PB PL PLO SPVA PCFE FEPL PVR K. unfold S9_RET_WD, S9_RET_U16, S9_DSL_U16 in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5. unfold zu64 in R1, R2, R5.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(VA + 16, VA + 24)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  vat_open V.
   
  zstep. zstep. zstep. zstep. zstep.
  match goal with |- ?G => idtac "SP9_S1_AT_BGEU" G end.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [L0|G0].
  2:{  
      br_t Br. clear Br. zstep. zstep.
      rewrite (obyte9_out (mv_frame_end v) payload (mv_pc v)) in K by lia. rewrite Zmod_0_l in K.
      eapply K; [| exact MU| exact WM| exact MI]. replace (set_pc v (mv_pc v)) with v by (destruct v; reflexivity). vat_close. exact V. }
   
  br_f Br. clear Br. zstep. zstep. zstep. zstep.
   
  try (match goal with H : ?T |- _ => lazymatch T with context [payload] => idtac "HYP_PAYLOAD" H ":" T; fail end end).
  match goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => idtac "GOAL_MEM" mx end.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    lazymatch goal with H : u8ro psegsS mx (mv_prog v) payload |- _ => rdbyte9 payload (mv_prog v) (mv_pc v) H end
  end.
  rewrite (obyte9_in (mv_frame_end v) payload (mv_pc v)) in K by lia.
  pose proof (zbyte_at_range payload (mv_pc v)) as BR0.
   
  do 7 zstep.
  set (bb := zbyte_at payload (mv_pc v)) in *.
  match goal with |- ?G => idtac "SP9_S1_AFTER_MOD" G end.
   
  match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
    lazymatch e with context [bb] => idtac end;
    let Fb := (eval pattern bb in (Z.land e 255)) in
    lazymatch Fb with ?f _ =>
      pose proof (byte_cases (fun x => Z.eqb (f x) (x mod 18)) ltac:(vm_compute; reflexivity) bb BR0) as E18;
      cbv beta in E18; apply Z.eqb_eq in E18; rewrite E18
    end
  end.
   
  zstep. zstep.
  eapply K; [unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI].
Qed.



Lemma sp9_s2 : forall (Q : machine_state -> Prop) (SP pv : Z) (j1 j2 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> SP mod 8 = 0 -> 0 <= pv < 2^64 ->
  mem_inv psegsS m -> rw_cells psegsS m (SP + 64) [C4 j1] -> rw_cells psegsS m (SP + 228) [C4 j2] ->
  (forall m', pv = 0 -> munch [(SP + 64, SP + 68); (SP + 228, SP + 232)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' (SP + 64) [C4 (Z_to_bv 64 0)] -> rw_cells psegsS m' (SP + 228) [C4 (Z_to_bv 64 0)] ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) x10 x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S9_EXIT) fc None m' (seg_rom psegsS))) ->
  (forall m', pv <> 0 -> munch [(SP + 64, SP + 68); (SP + 228, SP + 232)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' (SP + 64) [C4 (Z_to_bv 64 0)] -> rw_cells psegsS m' (SP + 228) [C4 (Z_to_bv 64 0)] ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S9_RET_PEND) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2)
                       (Z_to_bv 64 pv) (Z_to_bv 64 (SP + 64)) (Z_to_bv 64 (SP + 228)) x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) x19 x10 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S9_PENDING) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S9_RET_U16) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB SP8 PVR MI F1 F2 KS KC. unfold S9_RET_U16, S9_RET_PEND, S9_PENDING, S9_EXIT in *.
  pose proof (munch_refl [(SP + 64, SP + 68); (SP + 228, SP + 232)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.   zstep.
    eapply (KS _); [reflexivity| exact MU| exact WM| | |]; assumption.
  - br_t B0. try clear B0.
     
    zstep. zstep. zstep. zstep. zstep.
    eapply (KC _); [exact PNZ| exact MU| exact WM| | |]; assumption.
Qed.

 
Lemma sp9_r0 : forall (Q : machine_state -> Prop) (SP pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S9_RET_RESET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S9_RESET) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S9_RPATH) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S9_RPATH, S9_RET_RESET, S9_RESET in *.
   
  zstep. zstep. exact K.
Qed.

Definition S9_HS_LOOP : Z := (addr! (AddrPS.f_dsl_step + 0x26dc)).    
Definition S9_HS_NEXT : Z := (addr! (AddrPS.f_dsl_step + 0x26f0)).    

Section Site_26dc.
  

  Lemma sp9_hset_loop : forall (k j : nat) (Q : machine_state -> Prop) (vA : Z) (v : vmc) (old n : Z) (m : word -> option BvBase.byte)
      (F : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (16 - j = k)%nat -> (j < 16)%nat -> vmc_wf v -> hset_updS (firstn j (mv_h v)) 3 old old n = None ->
    rw_cells psegsS m vA (vcells_lo v) -> rw_cells psegsS m (vA + 192) (hcells (mv_h v)) -> rw_cells psegsS m (vA + 576) (vcells_hi v) ->
    mem_inv psegsS m -> 0 <= old < 2^64 -> 0 <= n < 2^64 -> 0 < vA -> vA + VSIZE <= 2^64 ->
    (forall (y10 y12 y14 : word) (m' : word -> option BvBase.byte),
       munch [(vA + 192, vA + 576)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> VAT psegsS m' vA (hset_vmcS v 3 old old n) ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 (Z_to_bv 64 n) y12 (Z_to_bv 64 3) y14 x15 x16 x17 (Z_to_bv 64 old) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 S9_JOIN) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (vA + 208 + 24 * Z.of_nat j)) (Z_to_bv 64 n) (Z_to_bv 64 (16 - Z.of_nat j)) (Z_to_bv 64 3) x14 x15 x16 x17 (Z_to_bv 64 old) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 S9_HS_LOOP) fc None m (seg_rom psegsS)).
  Proof using Type.
    induction k as [|k IH]; intros j Q vA v old n m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      Hk Hj WF NONE VLO VH VHI MI HO HN VP VB K; [lia|].
    unfold S9_HS_LOOP, S9_JOIN in *. unfold VSIZE in VB.
    pose proof (wmono_refl psegsS m) as WM.
    destruct (hslot_openS psegsS m vA v j WF Hj VH) as (pre & post & kj & pj & nj & SPLIT & LPRE & Wk & Wp & Wn & VPRE & VE & VPOST).
    destruct (firstn_split_atS (mv_h v) pre post (kj, pj, nj) SPLIT) as [FJ FJ1]. rewrite LPRE in FJ, FJ1. rewrite FJ in NONE.
    remember (vA + 192 + 24 * Z.of_nat j) as hA eqn:EhA.
    replace (vA + 208 + 24 * Z.of_nat j) with (hA + 16) by lia.
    pose proof (munch_refl [(hA + 16, hA + 24)] m) as MU.
     
    assert (NEXT : forall x14' : word, ((kj =? 3) && (pj =? old))%bool = false ->
      evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (hA + 16)) (Z_to_bv 64 n) (Z_to_bv 64 (16 - Z.of_nat j)) (Z_to_bv 64 3) x14' x15 x16 x17 (Z_to_bv 64 old) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 S9_HS_NEXT) fc None m (seg_rom psegsS))).
    { intros x14' MISS. unfold S9_HS_NEXT.
      pose proof (hset_updS_snoc_none pre (kj, pj, nj) 3 old old n NONE MISS) as NONE1. rewrite <- FJ1 in NONE1.
       
      zstep. zstep. zstep.
      destruct (Nat.eq_dec j 15) as [J15|JLT].
      - br_f K9. try clear K9.   zstep.
        apply K; [apply munch_refl| exact WM| exact MI|]. eapply hslot_close_missS; [exact WF| rewrite J15 in NONE1; exact NONE1| exact VLO| exact VH| exact VHI].
      - br_t K9. try clear K9.
        replace (hA + 40) with (vA + 208 + 24 * Z.of_nat (S j)) by lia.
        try replace (16 - Z.of_nat j + -1) with (16 - Z.of_nat (S j)) by lia.
        try replace (16 - Z.of_nat j - 1) with (16 - Z.of_nat (S j)) by lia.
        eapply (IH (S j)); try first [exact WF| exact NONE1| exact VLO| exact VH| exact VHI| exact MI| exact K| lia| unfold VSIZE; lia]. }
     
    zstep. rewrite (sx32_small kj) by lia.
    zstep.
    destruct (Z.eq_dec kj 3) as [EK|NK].
    2: { br_t K1. try clear K1. apply NEXT. replace (kj =? 3) with false by (symmetry; apply Z.eqb_neq; exact NK). reflexivity. }
    br_f K1. try clear K1.
     
    zstep. zstep.
    destruct (Z.eq_dec pj old) as [EP|NP].
    2: { br_t K2. try clear K2. apply NEXT. replace (pj =? old) with false by (symmetry; apply Z.eqb_neq; exact NP). rewrite Bool.andb_false_r. reflexivity. }
    br_f K2. try clear K2. subst kj pj.
     
    zstep.
     
    pose proof (conj VLO (conj VPRE (conj VPOST VHI))) as KEEP. clear VLO VPRE VPOST VHI VH.
    zstep.
    destruct KEEP as (VLO & VPRE & VPOST & VHI).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsS mx hA _ |- _ => rename H into VE' end | idtac "noVE"];
      first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU' end | idtac "noMU"];
      first [lazymatch goal with H : wmono psegsS m mx |- _ => rename H into WM' end | idtac "noWM"];
      first [lazymatch goal with H : mem_inv psegsS mx |- _ => rename H into MI' end | idtac "noMI"]
    end.
     
    zstep.
    apply K; [eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia| exact WM'| exact MI'|].
    subst hA. eapply (hslot_close_hitS psegsS m _ vA v j pre post 3 old n nj); try eassumption.
    all: try (unfold VSIZE; lia).
    all: eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia.
  Qed.
End Site_26dc.

 
Lemma sp9_c0 : forall (Q : machine_state -> Prop) (SP pv : Z) (w1 w2 bw vw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> SP mod 8 = 0 ->
  mem_inv psegsS m -> rw_cells psegsS m (SP + 64) [C4 w1] -> rw_cells psegsS m (SP + 228) [C4 w2] ->
  (forall m', munch [(SP + 64, SP + 68); (SP + 228, SP + 232)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' (SP + 64) [C4 (Z_to_bv 64 0)] -> rw_cells psegsS m' (SP + 228) [C4 (Z_to_bv 64 0)] ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S9_RET_PRIME) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) bw vw x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) bw vw x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S9_PRIME) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) bw vw x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S9_JOIN) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI F1 F2 K. unfold S9_JOIN, S9_RET_PRIME, S9_PRIME in *.
  pose proof (munch_refl [(SP + 64, SP + 68); (SP + 228, SP + 232)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  do 6 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegsS mx (SP + 64) _ |- _ => rename H into P1 end | idtac "noP1"];
    first [lazymatch goal with H : rw_cells psegsS mx (SP + 228) _ |- _ => rename H into P2 end | idtac "noP2"];
    first [lazymatch goal with H : mem_inv psegsS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  exact (K _ MU1 WM1 MI1 P1 P2).
Qed.

 
Lemma sp9_c1 : forall (Q : machine_state -> Prop) (SP pv : Z) (rcw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S9_RET_PEND2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rcw (Z_to_bv 64 pv)
                    (Z_to_bv 64 (SP + 64)) (Z_to_bv 64 (SP + 228)) x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S9_PENDING) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 rcw x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S9_RET_PRIME) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S9_RET_PRIME, S9_RET_PEND2, S9_PENDING in *.
   
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma sp9_c3 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S9_EXIT) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S9_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RC K. unfold S9_RET_NOTE, S9_EXIT in *.
   
  zstep. zstep.
   
  assert (LND : Z.land rcz 18446744073709551615 = rcz mod 18446744073709551616)
    by (change 18446744073709551615 with (Z.ones 64); apply Z.land_ones; lia).
  rewrite ?LND. clear LND.
  replace (Z.b2z (0 <? rcz mod 18446744073709551616)) with (if rcz =? 0 then 0 else 1).
  - exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    assert (P : 0 < rcz mod 18446744073709551616) by (clear - RC NE; Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec 0 (rcz mod 18446744073709551616)); [reflexivity| lia].
Qed.



Lemma sp9_c2 : forall (Q : machine_state -> Prop) (SP pend pbits : Z) (bw vw rcw : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> 0 <= pend < 2^32 -> -2^31 <= pbits < 2^31 ->
  rw_cells psegsS m (SP + 64) [C4 (Z_to_bv 64 pend)] -> rw_cells psegsS m (SP + 228) [C4 (Z_to_bv 64 pbits)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S9_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rcw
                    x8 (Z_to_bv 64 S9_FMT) bw vw rcw (sx32 (Z_to_bv 64 pend)) (sx32 (Z_to_bv 64 pbits)) x17
                    x18 bw vw x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S9_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rcw x10 x11 x12 x13 x14 x15 x16 x17
                    x18 bw vw x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S9_RET_PEND2) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB PR BR FP FB K. unfold S9_RET_PEND2, S9_RET_NOTE, S9_NOTE, S9_FMT in *.
   
  do 9 zstep. exact K.
Qed.

 
 
Lemma bit8_byte1S9 : forall h, 0 <= h ->
  Z.land (bv_unsigned (Z_to_bv 8 (Z.shiftr h 8))) 1 = (if Z.land h 256 =? 0 then 0 else 1).
Proof.
  intros h Hh. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  change 1 with (Z.ones 1) at 1. rewrite Z.land_ones by lia. change (2^1) with 2.
  rewrite (Z.mod_mod_divide (Z.shiftr h 8) 256 2) by (exists 128; reflexivity).
  rewrite Z.shiftr_div_pow2 by lia. rewrite <- (Z.testbit_spec' h 8) by lia.
  destruct (Z.testbit h 8) eqn:T; cbn [Z.b2z].
  - replace (Z.land h 256 =? 0) with false; [reflexivity|]. symmetry. apply Z.eqb_neq. intros E.
    assert (X : Z.testbit (Z.land h 256) 8 = true) by (rewrite Z.land_spec, T; reflexivity). rewrite E in X. discriminate X.
  - replace (Z.land h 256 =? 0) with true; [reflexivity|]. symmetry. apply Z.eqb_eq. apply Z.bits_inj'. intros n Hn.
    rewrite Z.land_spec, Z.bits_0. change 256 with (2^8). rewrite Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec 8 n) as [<-|NE]; [rewrite T; reflexivity| apply andb_false_r].
Qed.

 
Lemma sx32_eqb0S9 : forall p, 0 <= p < 2^32 -> bv_eqb (sx32 (Z_to_bv 64 p)) (Z_to_bv 64 0) = bv_eqb (Z_to_bv 64 p) (Z_to_bv 64 0).
Proof.
  intros p Hp. destruct (Z.eq_dec p 0) as [->|NZ]; [rewrite (sx32_small 0) by lia; reflexivity|].
  assert (F1 : bv_eqb (Z_to_bv 64 p) (Z_to_bv 64 0) = false).
  { destruct (bv_eqb (Z_to_bv 64 p) (Z_to_bv 64 0)) eqn:E; [|reflexivity]. apply Fs.bv_eqb_eq in E. apply (f_equal bv_unsigned) in E.
    rewrite !unsigned_lit in E by lia. lia. }
  rewrite F1. clear F1. destruct (bv_eqb (sx32 (Z_to_bv 64 p)) (Z_to_bv 64 0)) eqn:E; [|reflexivity]. apply Fs.bv_eqb_eq in E. apply (f_equal bv_unsigned) in E.
  unfold sx32 in E. rewrite (unsigned_lit 0) in E by lia. rewrite !Z_to_bv_unsigned in E.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus in E. change (2 ^ Z.of_N 32) with 4294967296 in E.
  change (2 ^ Z.of_N 64) with 18446744073709551616 in E. change (Z.div 4294967296 2) with 2147483648 in E.
  Z.div_mod_to_equations. lia.
Qed.

Lemma land_m257S9 : forall a, 0 <= a < 2^64 -> Z.land a 18446744073709551359 = Z.land a (-257).
Proof.
  intros a Ha. replace a with (Z.land a (Z.ones 64)) at 2 by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite <- Z.land_assoc. f_equal.
Qed.

 
 
Lemma land64_nz9S : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.



Lemma sp9_b0 : forall (Q : machine_state -> Prop) (SP hnv pend : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> 0 <= hnv < 2^64 -> 0 <= pend < 2^32 ->
  rw_cells psegsS m (SP + 112) [CB 8 (le8 (Z_to_bv 64 hnv))] -> rw_cells psegsS m (SP + 64) [C4 (Z_to_bv 64 pend)] ->
  let need := (negb (Z.land hnv 256 =? 0) || negb (pend =? 0))%bool in
  (need = true -> forall y10 : word,
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S9_RPATH) fc None m (seg_rom psegsS))) ->
  (need = false -> forall y10 : word,
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S9_JOIN) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S9_RET_PEND) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB HNR PDR FH FP need KR KJ. unfold S9_RET_PEND, S9_RPATH, S9_JOIN in *.
   
  zstep. zstep. zstep.
  rewrite (bit8_byte1S9 hnv) by lia.
  destruct (Z.eqb_spec (Z.land hnv 256) 0) as [U0|U1].
  - br_t B0. try clear B0.
     
    zstep. zstep. rewrite ?(sx32_eqb0S9 pend) by lia.
    destruct (Z.eq_dec pend 0) as [P0|P1].
    + subst pend. br_t B1. try clear B1.
      eapply KJ. unfold need. rewrite ?U0. reflexivity.
    + br_f B1. try clear B1.   zstep.
      eapply KR. unfold need. rewrite (proj2 (Z.eqb_neq _ _) P1). rewrite orb_true_r. reflexivity.
  - br_f B0. try clear B0.   zstep.
    eapply KR. unfold need. rewrite ?(proj2 (Z.eqb_neq _ _) U1). reflexivity.
Qed.



Lemma sp9_r1 : forall (Q : machine_state -> Prop) (SP VA rcz hnv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> 0 <= VA -> VA + 208 < 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= hnv < 2^64 ->
  mem_inv psegsS m -> rw_cells psegsS m (SP + 112) [C8 (Z_to_bv 64 hnv)] ->
  (rcz <> 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S9_EXIT) fc None m (seg_rom psegsS))) ->
  (rcz = 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) x9 (Z_to_bv 64 (VA + 208)) (Z_to_bv 64 (Z.land hnv (-257)))
                      (Z_to_bv 64 16) (Z_to_bv 64 3) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S9_HS_LOOP) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S9_RET_RESET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB VA0 VAB RC HR MI HN K1 K0. unfold S9_RET_RESET, S9_EXIT, S9_HS_LOOP in *.
   
  zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_t B0. try clear B0.
     
    zstep. zstep. zstep. zstep. zstep.
    rewrite (land_m257S9 hnv HR). apply K0. reflexivity.
  - br_f_by B0 ltac:(apply (land64_nz9S rcz); [lia| exact RNZ| exact B0]). all: try clear B0.
     
    zstep. apply K1. exact RNZ.
Qed.

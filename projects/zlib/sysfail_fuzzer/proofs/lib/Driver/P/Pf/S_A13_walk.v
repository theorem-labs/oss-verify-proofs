(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts VmRep VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import H_hsetS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition S13_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x1204)).      
Definition S13_RET_WD : Z := (addr! (AddrPS.f_dsl_step + 0x1214)).
Definition S13_RET_RESET : Z := (addr! (AddrPS.f_dsl_step + 0x1224)).
Definition S13_HS_LOOP : Z := (addr! (AddrPS.f_dsl_step + 0x1244)).
Definition S13_HS_NEXT : Z := (addr! (AddrPS.f_dsl_step + 0x1258)).
Definition S13_TAIL : Z := (addr! (AddrPS.f_dsl_step + 0x3258)).
Definition S13_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x3270)).
Definition S13_EXIT : Z := (addr! (AddrPS.f_dsl_step + 0x37a4)).        
Definition S13_WANT_DEF : Z := AddrPS.f_want_def.
Definition S13_RESET : Z := AddrPS.f_deflateReset.
Definition S13_NOTE : Z := AddrPS.f_dsl_note.
Definition S13_FMT : Z := AddrPS.a_dsl_step_82.    

Lemma land_m257P13 : forall a, 0 <= a < 2^64 -> Z.land a 18446744073709551359 = Z.land a (-257).
Proof.
  intros a Ha. replace a with (Z.land a (Z.ones 64)) at 2 by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite <- Z.land_assoc. f_equal.
Qed.

 
Lemma land64_nz13S : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

 
Lemma sp13_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsS m -> rw_cells psegsS m (SP + 112) [C8 w0] ->
  (forall m', munch [(SP + 112, SP + 120)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> rw_cells psegsS m' (SP + 112) [C8 (Z_to_bv 64 0)] ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S13_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 (SP + 112)) x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S13_WANT_DEF) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S13_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI FR K. unfold S13_ENTRY, S13_WANT_DEF, S13_RET_WD in *.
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

 
Lemma sp13_s1 : forall (Q : machine_state -> Prop) (pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S13_EXIT) fc None m (seg_rom psegsS))) ->
  (pv <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S13_RET_RESET) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S13_RESET) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S13_RET_WD) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR KZ KC. unfold S13_RET_WD, S13_RET_RESET, S13_RESET, S13_EXIT in *.
   
  zstep. destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.   zstep. zstep. zstep. apply KZ. reflexivity.
  - br_t B0. try clear B0.   zstep. zstep. apply KC. exact PNZ.
Qed.



Lemma sp13_s2 : forall (Q : machine_state -> Prop) (SP VA rcz hnv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> 0 <= VA -> VA + 208 < 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= hnv < 2^64 ->
  mem_inv psegsS m -> rw_cells psegsS m (SP + 112) [C8 (Z_to_bv 64 hnv)] ->
  (rcz <> 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) x9 (Z_to_bv 64 rcz) x11 (Z_to_bv 64 rcz) x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S13_TAIL) fc None m (seg_rom psegsS))) ->
  (rcz = 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) x9 (Z_to_bv 64 (VA + 208)) (Z_to_bv 64 (Z.land hnv (-257)))
                      (Z_to_bv 64 0) (Z_to_bv 64 16) (Z_to_bv 64 3) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S13_HS_LOOP) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S13_RET_RESET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB VA0 VAB RC HR MI HN K1 K0. unfold S13_RET_RESET, S13_TAIL, S13_HS_LOOP in *.
   
  zstep. zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_t B0. try clear B0.
     
    zstep. zstep. zstep. zstep. zstep.
    rewrite (land_m257P13 hnv HR). apply K0. reflexivity.
  - br_f_by B0 ltac:(apply (land64_nz13S rcz); [lia| exact RNZ| exact B0]). all: try clear B0.
     
    zstep. apply K1. exact RNZ.
Qed.

Section Site_1244.
  

  Lemma sp13_hset_loop : forall (k j : nat) (Q : machine_state -> Prop) (vA : Z) (v : vmc) (old n : Z) (m : word -> option BvBase.byte)
      (F : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x12 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (16 - j = k)%nat -> (j < 16)%nat -> vmc_wf v -> hset_updS (firstn j (mv_h v)) 3 old old n = None ->
    rw_cells psegsS m vA (vcells_lo v) -> rw_cells psegsS m (vA + 192) (hcells (mv_h v)) -> rw_cells psegsS m (vA + 576) (vcells_hi v) ->
    mem_inv psegsS m -> 0 <= old < 2^64 -> 0 <= n < 2^64 -> 0 < vA -> vA + VSIZE <= 2^64 ->
    (forall (y10 y13 y15 : word) (m' : word -> option BvBase.byte),
       munch [(vA + 192, vA + 576)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> VAT psegsS m' vA (hset_vmcS v 3 old old n) ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 old) y10 (Z_to_bv 64 n) x12 y13 (Z_to_bv 64 3) y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 S13_TAIL) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 old) (Z_to_bv 64 (vA + 208 + 24 * Z.of_nat j)) (Z_to_bv 64 n) x12 (Z_to_bv 64 (16 - Z.of_nat j)) (Z_to_bv 64 3) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 S13_HS_LOOP) fc None m (seg_rom psegsS)).
  Proof using Type.
    induction k as [|k IH]; intros j Q vA v old n m F fc x1 x2 x3 x4 x5 x6 x7 x8 x12 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      Hk Hj WF NONE VLO VH VHI MI HO HN VP VB K; [lia|].
    unfold S13_HS_LOOP, S13_TAIL in *. unfold VSIZE in VB.
    pose proof (wmono_refl psegsS m) as WM.
    destruct (hslot_openS psegsS m vA v j WF Hj VH) as (pre & post & kj & pj & nj & SPLIT & LPRE & Wk & Wp & Wn & VPRE & VE & VPOST).
    destruct (firstn_split_atS (mv_h v) pre post (kj, pj, nj) SPLIT) as [FJ FJ1]. rewrite LPRE in FJ, FJ1. rewrite FJ in NONE.
    remember (vA + 192 + 24 * Z.of_nat j) as hA eqn:EhA.
    replace (vA + 208 + 24 * Z.of_nat j) with (hA + 16) by lia.
    pose proof (munch_refl [(hA + 16, hA + 24)] m) as MU.
    assert (NEXT : forall x15' : word, ((kj =? 3) && (pj =? old))%bool = false ->
      evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 old) (Z_to_bv 64 (hA + 16)) (Z_to_bv 64 n) x12 (Z_to_bv 64 (16 - Z.of_nat j)) (Z_to_bv 64 3) x15' x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 S13_HS_NEXT) fc None m (seg_rom psegsS))).
    { intros x15' MISS. unfold S13_HS_NEXT.
      pose proof (hset_updS_snoc_none pre (kj, pj, nj) 3 old old n NONE MISS) as NONE1. rewrite <- FJ1 in NONE1.
      zstep. zstep. zstep.
      destruct (Nat.eq_dec j 15) as [J15|JLT].
      - br_f K9. try clear K9. zstep.
        apply K; [apply munch_refl| exact WM| exact MI|]. eapply hslot_close_missS; [exact WF| rewrite J15 in NONE1; exact NONE1| exact VLO| exact VH| exact VHI].
      - br_t K9. try clear K9.
        replace (hA + 40) with (vA + 208 + 24 * Z.of_nat (S j)) by lia.
        try replace (16 - Z.of_nat j + -1) with (16 - Z.of_nat (S j)) by lia.
        try replace (16 - Z.of_nat j - 1) with (16 - Z.of_nat (S j)) by lia.
        match goal with |- ?G => idtac "SP13_LOOP_BEFORE_IH" G end.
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
    apply K; [eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia| exact WM'| exact MI'|].
    subst hA. eapply (hslot_close_hitS psegsS m _ vA v j pre post 3 old n nj); try eassumption.
    all: try (unfold VSIZE; lia).
    all: eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia.
  Qed.
End Site_1244.



Lemma sp13_t : forall (Q : machine_state -> Prop) (SP VA pv rcz : Z) (aw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> 0 <= pv -> -2^31 <= rcz < 2^31 -> rw_cells psegsS m (pv + 96) [C8 aw] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S13_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) (Z_to_bv 64 (if rcz =? 0 then 0 else 1))
                   (Z_to_bv 64 VA) (Z_to_bv 64 S13_FMT) (Z_to_bv 64 rcz) aw x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S13_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) (Z_to_bv 64 pv) x10 x11 (Z_to_bv 64 rcz) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S13_TAIL) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB PV0 RC C96 K. unfold S13_TAIL, S13_RET_NOTE, S13_FMT, S13_NOTE in *.
  pose proof (rw_cells_bound _ _ _ _ C96) as CB. cbn [cells_size csize] in CB.
   
  zstep. zstep.
  replace (Z.b2z (0 <? Z.land rcz 18446744073709551615)) with (if rcz =? 0 then 0 else 1).
  -  
    zstep. zstep. zstep. zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    pose proof (land64_nz13S rcz ltac:(lia) NE). pose proof (Z.land_nonneg rcz 18446744073709551615).
    destruct (Z.ltb_spec 0 (Z.land rcz 18446744073709551615)); [reflexivity| lia].
Qed.

 
Lemma sp13_x : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S13_EXIT) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S13_RET_NOTE) fc None m (seg_rom psegsS)).
Proof. intros until x31. intros K. unfold S13_RET_NOTE, S13_EXIT in *. zstep. exact K. Qed.

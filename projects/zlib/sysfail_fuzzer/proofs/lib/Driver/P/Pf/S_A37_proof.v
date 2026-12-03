(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS GzBufferS.
Import -(notations) DslZlibS.
Import -(notations) GzStateS.
From Stdlib Require Import Strings.String.    
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkLift.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzBufferStmtP GzqStmtPS GzBufferLawsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS hget0_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A37.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_vnote.             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require BudKeepD.              
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import HStoreKitS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
 
Ltac rdbyteS payload prog pc PB :=
  let bb := fresh "bb" in let NB := fresh "NB" in let ZB := fresh "ZB" in let RD := fresh "RD" in
  destruct (nth_error_in payload pc ltac:(lia) ltac:(lia)) as (bb & NB & ZB);
  pose proof (u8ro_read psegsS _ prog payload pc bb (wa (prog + pc)) PB NB ltac:(lia) eq_refl) as RD;
  pose proof (zbyte_at_range payload pc);
  zstep; cbn beta; rewrite <- ZB; clear RD NB ZB bb.


Ltac mod21_byte b :=
  match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
    let Fb := (eval pattern b in (Z.land e 255)) in
    lazymatch Fb with (fun _ => ?c) _ => fail | _ => idtac end;
    lazymatch Fb with ?f _ =>
      let E := fresh "E21" in
      pose proof (byte_cases (fun x => Z.eqb (f x) (x mod 21)) ltac:(vm_compute; reflexivity) b ltac:(lia)) as E;
      cbv beta in E; apply Z.eqb_eq in E; rewrite E; clear E
    end
  end.

Lemma set_pc_same37 : forall v, set_pc v (mv_pc v) = v.
Proof. intros v. destruct v. reflexivity. Qed.

 
 
 
Lemma seg37_choice : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (P : list byte) (m : mem) (FR : bvmap 5 word)
    (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre vA v P ->
  (forall (m' : mem) (z10 z11 z12 : word),
     VAT psegsS m' vA (set_pc v (u8_pc v)) -> mem_inv psegsS m' -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     z10 = Z_to_bv 64 (u8_val v P mod 21) ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 z10 z11 z12 x13 x14 x15 x16 x17 x10 x19 x20 x21 x22 x23
                           x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x28c))) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x230))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V PB MI PRE K.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
  unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  vat_open V.
   
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  2: {  
    br_t B1. try clear B1.
    eapply K.
    - unfold u8_pc. rewrite (proj2 (Z.ltb_ge (mv_pc v) (mv_frame_end v)) GE1). rewrite set_pc_same37. vat_close. exact V.
    - exact MI.
    - exact MU.
    - exact WM.
    - unfold u8_val. rewrite (proj2 (Z.ltb_ge (mv_pc v) (mv_frame_end v)) GE1). reflexivity. }
  br_f B1. try clear B1.
   
  zstep. zstep. zstep. zstep. rdbyteS P (mv_prog v) (mv_pc v) PB.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  mod21_byte (zbyte_at P (mv_pc v)).
  eapply K.
  - unfold u8_pc. rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1). unfold set_pc. vat_close. exact V.
  - exact MI.
  - exact MU.
  - exact WM.
  - unfold u8_val. rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1). reflexivity.
Qed.

 


 
Lemma tbl37_cell : forall m sel, mem_inv psegsS m -> 0 <= sel < 21 ->
  ro_cells psegsS m (AddrPS.d_dsl_step__sizes + 4 * sel)
    [C4 (Z_to_bv 64 (nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0))].
Proof.
  intros m sel MI R.
  assert (E : sel = 0 \/ sel = 1 \/ sel = 2 \/ sel = 3 \/ sel = 4 \/ sel = 5 \/ sel = 6 \/ sel = 7 \/ sel = 8 \/ sel = 9 \/
              sel = 10 \/ sel = 11 \/ sel = 12 \/ sel = 13 \/ sel = 14 \/ sel = 15 \/ sel = 16 \/ sel = 17 \/ sel = 18 \/
              sel = 19 \/ sel = 20) by lia.
  repeat destruct E as [-> | E]; try (subst sel);
    (split; [cbn; repeat split; try reflexivity; try exact I; try lia
            | cbn [cells_bytes cbytes]; rewrite ?app_nil_r;
              apply ro_bytes_at; [exact MI | lia | vm_compute; congruence | apply ro_bytes_b_sound; vm_compute; reflexivity]]).
Qed.

 
 
 
Lemma seg37_tbl : forall (Q : machine_state -> Prop) (sel : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= sel < 21 -> mem_inv psegsS m ->
  (let sw := sx32 (Z_to_bv 64 (nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0)) in
   forall (z10 : word),
   evt psegsS Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2b4))) x2 x3 x4 x5 x6 x7 x8 sw x18 sw x12 x13 x14 x15 x16
                         x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    FR (Z_to_bv 64 AddrPS.f_gzbuffer) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 sel) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x294))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros R MI K. cbv zeta in K.
  pose proof (tbl37_cell m sel MI R) as TB.
   
  zstep. zstep. zstep. zstep.
   
  replace (AddrPS.d_dsl_step__sizes + Z.shiftl sel 2) with (AddrPS.d_dsl_step__sizes + 4 * sel)
    by (rewrite Z.shiftl_mul_pow2 by lia; lia).
   
  pose proof (ro_cells_read_at psegsS m (AddrPS.d_dsl_step__sizes + 4 * sel) _ 0%nat _ 4%nat
                (wa (AddrPS.d_dsl_step__sizes + 4 * sel)) TB eq_refl eq_refl ltac:(f_equal; lia)) as RD.
   
  zstep. zstep. zstep. zstep.
  exact (K x18).
Qed.

 
 
 

Lemma seg37_err : forall (Q : machine_state -> Prop) (SP : Z) (loc : list byte) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m SP [CB 232 loc] -> mem_inv psegsS m ->
  (forall m' : mem,
     rw_cells psegsS m' SP [CB 112 (firstn 112 loc); C4 (Z_to_bv 64 0); CB 116 (skipn 116 loc)] ->
     rw_cells psegsS m' (SP + 112) [C4 (Z_to_bv 64 0)] ->
     munch [(SP + 112, SP + 116)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2c8))) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x18
                           (Z_to_bv 64 (SP + 112)) x12 x13 x14 x15 x16 x17 x18 x10 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
                           x30 x31)
                      FR (Z_to_bv 64 AddrPS.f_gzerror) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2b4))) fc None m (seg_rom psegsS)).
Proof.
  intros Q SP loc m FR fc x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    x28 x29 x30 x31 LOC MI K.
  pose proof (munch_refl [(SP + 112, SP + 116)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep. zstep. zstep.
  pose proof (rw_cells_mid37 _ _ [CB 112 (firstn 112 loc)] (C4 (Z_to_bv 64 0)) [CB 116 (skipn 116 loc)] LOC) as C112.
  cbn [cells_size csize] in C112.
  eapply K; [exact LOC | exact C112 | exact MU | exact WM | exact MI].
Qed.

 
 
 
Lemma sd_pc_same37 : forall (d : DS), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma sd_pc_sd_pc37 : forall (d : DS) x y, sd_pc (sd_pc d x) y = sd_pc d y.
Proof. intros d x y. destruct d. reflexivity. Qed.
Lemma vm_rel_sd_pc37 : forall hp PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
Proof. intros hp PAY CFG d c x R. destruct d. unfold vm_rel in *. cbn in *. tauto. Qed.
Lemma vm_wf_sd_pc37 : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma cells_size_map_C8_37 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; cbn [map cells_size csize length]; [reflexivity| rewrite IH; lia]. Qed.
Lemma arm_frame_sd_pc37 : forall (d : DS) x, d_pc d <= x <= d_fe d -> arm_frame d (sd_pc d x).
Proof.
  intros d x R. destruct d. constructor; cbn in *; try reflexivity; try lia;
    try (exists []; reflexivity).
   
  all: match goal with |- _ <= _ <= _ + ?K => assert (0 <= K) by (vm_compute; congruence); lia end.
Qed.

Section Pres37.
  Context {rc : runConstT}.
   
  Lemma presS_mono37 : forall F (W W' : Z -> Prop) m m', presS F W m m' -> (forall a, W a -> W' a) -> presS F W' m m'.
  Proof.
    intros F W W' m m' H S a Ha HC. apply H; [exact Ha|].
    unfold pclientS in *. destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2; apply S; exact X] | right; exact HC].
  Qed.
   
  Lemma presS_V_of_munch37 : forall F st L (Wl : list (Z * Z)) m m',
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_sp F - S_DS_FRAME ->
    munch Wl m m' -> wmono psegsS m m' -> Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> winVS F a) Wl ->
    presS F (winVS F) m m'.
  Proof.
    intros F st L Wl m m' HP SPA MU WM FW a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, ~ winVS F x -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. apply Hx. apply F1. exact R. }
    apply OUT. unfold pclientS, winVS, PRELRO_LO, GLOBALS_TOP, S_V_OFF, S_DS_FRAME in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [exact H2| |].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - lia.
  Qed.
End Pres37.

 
Local Ltac brtac37 := Z.div_mod_to_equations; lia.

 
 
 
Lemma seg37_br : forall (Q : machine_state -> Prop) (s2v : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= s2v < 2^64 ->
  (s2v = 0 -> evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 s2v) x19 x20 x21
                                    x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                               FR (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (s2v <> 0 -> evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 s2v) x19 x20 x21
                                     x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                                FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x294))) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 s2v) x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x28c))) fc None m (seg_rom psegsS)).
Proof.
  intros Q s2v m FR fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
    x29 x30 x31 R K0 K1.
  zstep.
  destruct (Z.eqb_spec s2v 0) as [E|E].
  - subst s2v. br_f B. zstep. apply K0. reflexivity.
  - br_t_by B ltac:(brtac37). apply K1. exact E.
Qed.

 
 
 
Lemma seg37_tail : forall (Q : machine_state -> Prop) (rv : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rv = 0 \/ rv = -1 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rv =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17 x18
                        (Z_to_bv 64 rv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 rv) x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2e4))) fc None m (seg_rom psegsS)).
Proof.
  intros Q rv m FR fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28
    x29 x30 x31 R K.
  zstep. zstep. zstep.
  destruct R as [-> | ->]; cbn in K |- *; exact K.
Qed.

 
 
 
Lemma seg37_note : forall (Q : machine_state -> Prop) (SP e : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m (SP + 112) [C4 (Z_to_bv 64 e)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2e4))) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8
                        (Z_to_bv 64 AddrPS.a_dsl_step_7) x9 x19 (sx32 (Z_to_bv 64 e)) x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 P_vnote.P_DSL_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2c8))) fc None m (seg_rom psegsS)).
Proof.
  intros Q SP e m FR fc x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    x28 x29 x30 x31 C K.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  exact K.
Qed.

 
Lemma tbl37_range : forall sel, 0 <= sel < 21 ->
  0 <= nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0 <= 2^31
  /\ (nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0 <> 2^31 -> nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0 <= 65536)
  /\ bv_unsigned (sx32 (Z_to_bv 64 (nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0))) mod 2^32
     = nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0.
Proof.
  intros sel R.
  assert (FB : forallb (fun s => (0 <=? s) && (s <=? 2^31) && ((s =? 2^31) || (s <=? 65536))
                                 && (bv_unsigned (sx32 (Z_to_bv 64 s)) mod 2^32 =? s)) GzCfgArmsS.GZ_BUFFER_SIZES = true)
    by (vm_compute; reflexivity).
  assert (L : length GzCfgArmsS.GZ_BUFFER_SIZES = 21%nat) by reflexivity.
  assert (IN : In (nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0) GzCfgArmsS.GZ_BUFFER_SIZES)
    by (rewrite nthN_nth; apply nth_In; rewrite L; lia).
  pose proof (proj1 (forallb_forall _ _) FB _ IN) as H. cbv beta in H.
  set (s := nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0) in *. clearbody s.
  apply andb_true_iff in H as [H H4]. apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. apply Z.eqb_eq in H4. apply orb_true_iff in H3.
  split; [lia|]. split; [| exact H4].
  intros NE. destruct H3 as [H3|H3]; [apply Z.eqb_eq in H3; contradiction | apply Z.leb_le in H3; exact H3].
Qed.

 
 
 
Definition FMT37 : list Z := str "gz_buffer size=%u rc=%d err=%d" ++ [10; 0].
Definition line37 (sz rv er : Z) : list Z :=
  s"gz_buffer size=" ++ udecZ sz ++ s" rc=" ++ sdecZ rv ++ s" err=" ++ sdecZ er ++ [10].
Lemma line37_renders : forall sz rv er, 0 <= sz < 2^32 -> -2^31 <= rv < 2^31 -> -2^31 <= er < 2^31 ->
  renders FMT37 [PA_u sz; PA_i rv; PA_i er] (line37 sz rv er).
Proof. intros sz rv er R1 R2 R3. unfold FMT37, line37. pp_line. Qed.
Lemma line37_len : forall sz rv er, 1 <= zlength (line37 sz rv er) <= 239.
Proof.
  intros sz rv er. unfold line37, zlength. cbv delta [DslBytes.byte].
  pose proof (PA_model.udecZ_length sz) as L1. pose proof (PA_model.sdecZ_length rv) as L2.
  pose proof (PA_model.sdecZ_length er) as L3. cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (udecZ sz). generalize dependent (sdecZ rv). generalize dependent (sdecZ er). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma line37_bytes : forall sz rv er, Forall (fun ch => 0 <= ch < 256) (line37 sz rv er).
Proof.
  intros. unfold line37.
  repeat first [apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

Section ArmS37.
  Context {rc : runConstT}.
   
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
   
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep.
   
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
  

  Hypothesis GZ_DHF : GzStateP.GZ_DEFREP_HEAP_FRAME psegsS gz_defrep.
  Hypothesis GZ_IHF : GzStateP.GZ_INFREP_HEAP_FRAME psegsS gz_infrep.
   
  Hypothesis GZ_HINV_WANT : GzBufferLawsS.GZ_HINV_WANT_lawS gz_rhinv gz_whinv.
   
  Hypothesis TW : towrite_stmt.
   
  Hypothesis Z37 : zstepS 37%N = GzCfgArmsS.op_gz_buffer ps_so set_so_ps.
   
  Hypothesis HG0 : hget0_siteS.hget0_siteS_stmt.
  Hypothesis NOTE : note_siteGS.note_siteGS_stmt.
  Hypothesis GZB : GzBufferStmtP.gzbuffer_stmtPS psegsS AddrPS.f_gzbuffer.
  Hypothesis GZE : GzqStmtPS.gzerror_stmtPS.
   
  Hypothesis BK37 : bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 37%N.
  Hypothesis BKK37 : blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 37%N.

   
  Lemma S_ARM_ENTRY_37 : S_ARM_ENTRY 37%N = (addr! (AddrPS.f_dsl_step + 0x220)).
  Proof. reflexivity. Qed.

  Lemma arm37_x : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 37%N.
  Proof.
    unfold arm_stmtSx.
    intros F d s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
      AOK MI DI AR NB LSV SVC LOC Egp Etp FC FS GROOM XK.
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e].
    unfold z_stepS. cbn [N.eqb N.leb Pos.eqb Pos.leb Pos.compare].
    replace ((28 <=? 37)%N) with true by reflexivity.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge SysState.FILE_MAX (SysState.sysm_file_size (zt_sys (d_t d)))) (proj1 (FS ltac:(lia)))).
    rewrite Z37. unfold GzCfgArmsS.op_gz_buffer.
    destruct MI as [c MC].
     
    rewrite S_ARM_ENTRY_37. unfold wz.
    apply PA_fr_lib.implM_prefix'.
    zstep. zstep. zstep. zstep.
    apply evt_done.
     
    eapply implMD_bind.
    { eapply (HG0 gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_FRAME LR_VM LR_KINDS LR_HP_NZ F d s m c K_GZ);
        [exact AOK | exact MC | cbn; tauto]. }
    intros w d1 s1 ms1 HPO.
    destruct HPO as (y13 & y14 & y15 & y16 & m1 & -> & -> & ED & MC1 & A0R & FOUND & MU1 & WM1 & PR1).
    cbn [fst snd] in ED, MC1, A0R, FOUND |- *.
    

    set (b0 := if d_fe d1 <=? d_pc d1 then 0 else znth (d_prog d1) (d_pc d1)).
    set (d2 := if d_fe d1 <=? d_pc d1 then d1 else sd_pc d1 (d_pc d1 + 1)).
    unfold dsl_choice.
    match goal with |- implM _ _ _ _ ?MS0 =>
      eapply implMD_bind with (Q1 := fun r s' ms' => r = ((Z.to_N b0 mod 21)%N, d2) /\ s' = s /\ ms' = MS0);
      [ eapply implMD_bind with (Q1 := fun r s' ms' => r = (b0, d2) /\ s' = s /\ ms' = MS0);
        [ unfold dsl_u8; apply implMD_pure; apply evt_done; split; [| split; reflexivity];
          unfold b0, d2; destruct (d_fe d1 <=? d_pc d1); reflexivity
        | intros a d' s' ms' (EA & -> & ->); injection EA as -> ->;
          apply implMD_ret; apply evt_done; split; [reflexivity | split; reflexivity] ]
      | ] end.
    intros sel d2' s2' ms2 (ES & -> & ->). injection ES as -> ->.
     
    pose proof MC1 as (LA & LBL & V1 & REL1 & WF1 & CH1 & SCR1 & HP1 & CB1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB1 & IB2 & IB3
                       & ERR1 & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1 & AUX1 & GZ1).
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof REL1 as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19
                        & E20 & E21 & E22 & E23 & E24 & E25 & E26 & HSR & E27 & E28).
    set (c1 := set_pc c (hget0_siteS.hget0_pcS d)) in *.
    set (P := to_bytes (d_prog d1)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 ltac:(apply in_or_app; left; exact INB)) as BR.
    unfold rblock_range in BR.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof WF1 as WF1c. destruct WF1c as [WP _ WPL _ WCUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL _ _ _ _ _].
    assert (WFC1 : vmc_wf c1).
    { eapply (PA_fr_lib.vm_rel_wf hp (ac_pay F) (ac_cfg F) d1 c1 REL1 WF1); unfold zlength in *; try lia.
      - pose proof (PA_fr_lib.arena_head_range s _ m1 _ _ _ CH1 HP1
                      ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR. lia.
      - exact (proj1 (PA_fr_lib.VAT_lengths _ _ _ V1)). }
    assert (PRE : u8_pre (ac_sp F + S_V_OFF) c1 P).
    { unfold u8_pre, VSIZE, S_V_OFF.
      unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in ARS, ATR.
      split; [exact WFC1|].
      split; [clear - A16; Z.div_mod_to_equations; lia|].
      split; [lia|].
      split; [lia|].
      split; [unfold P; rewrite PA_fr_lib.to_bytes_length, E2; reflexivity|].
      split; [rewrite E3, E5; lia|].
      split; [rewrite E5, E2; unfold zlength in *; lia|].
      split; [rewrite E1; unfold zlength in *; lia|].
      left. rewrite E1, E2. unfold zlength in *. lia. }
    assert (PB : u8ro psegsS m1 (mv_prog c1) P) by (unfold u8ro; rewrite E1; exact PAY1).
     
    replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x230)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x230)))
      by (apply bv_eq; vm_compute; reflexivity).
    unfold wz.
    apply PA_fr_lib.implM_prefix'.
    eapply (seg37_choice _ (ac_sp F + S_V_OFF) c1 P m1); [exact V1 | exact PB | exact MEMI1 | exact PRE |].
    intros m2 z10 z11 z12 V2 MI2 MU2 WM2 EZ10.
    

    assert (D1E : d_pc d1 = hget0_siteS.hget0_pcS d /\ d_fe d1 = d_fe d) by (rewrite ED; destruct d; split; reflexivity).
    assert (D2E : d2 = sd_pc d1 (u8_pc c1)).
    { unfold d2, u8_pc. rewrite E3, E5.
      destruct (Z.leb_spec (d_fe d1) (d_pc d1)); destruct (Z.ltb_spec (d_pc d1) (d_fe d1)); try lia;
        [rewrite sd_pc_same37; reflexivity | reflexivity]. }
    assert (UPC : d_op_off d1 <= u8_pc c1 <= d_fe d1 /\ d_pc d1 <= u8_pc c1).
    { unfold u8_pc. rewrite E3, E5. destruct (Z.ltb_spec (d_pc d1) (d_fe d1)); lia. }
    assert (U8V : u8_val c1 P = b0).
    { unfold u8_val, b0. rewrite E3, E5.
      destruct (Z.ltb_spec (d_pc d1) (d_fe d1)); destruct (Z.leb_spec (d_fe d1) (d_pc d1)); try lia; try reflexivity.
      unfold P. apply PA_fr_lib.zbyte_at_to_bytes; [exact WP | lia]. }
    clearbody d2. subst d2.
    set (c2 := set_pc c1 (u8_pc c1)).
    assert (MC2 : MemInvSc librep hp F (sd_pc d1 (u8_pc c1)) s m2 c2).
    { refine (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d1 (sd_pc d1 (u8_pc c1)) s m1 m2
                [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] c1 c2
                AOK MC1 MU2 WM2 _ MI2 _ V2 (vm_rel_sd_pc37 _ _ _ _ _ _ REL1) _ eq_refl eq_refl _ _ _ _ _ _ _ _ _);
        try (destruct d1; reflexivity); try (destruct d1; cbn; lia).    
      - unfold PA_fr_lib.wbelow. apply Forall_cons; [| apply Forall_nil].
        cbn. unfold ARM_STACK_S, S_DS_FRAME, S_V_OFF in *. lia.
      - eapply (stk_transport_disjoint psegsS); [exact ST1 | exact MU2 | exact WM2 |].
        eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
          [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia | unfold S_V_OFF; lia].
      - apply vm_wf_sd_pc37; [exact WF1 | lia]. }
    assert (TR : forall A cs, rw_cells psegsS m A cs -> A + Z.of_nat (cells_size cs) <= ac_sp F -> rw_cells psegsS m2 A cs).
    { intros A cs H HA.
      eapply (rw_cells_transport psegsS); [| exact MU2 | exact WM2 |].
      - eapply (rw_cells_transport psegsS); [exact H | exact MU1 | exact WM1 |].
        eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
          [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia | unfold S_V_OFF; lia].
      - eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
          [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia | unfold S_V_OFF; lia]. }
    assert (SV2 : rw_cells psegsS m2 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv))
      by (apply TR; [exact SVC | rewrite cells_size_map_C8_37, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF; lia]).
    assert (LOC2 : rw_cells psegsS m2 (ac_sp F - S_DS_FRAME) [CB 232 loc])
      by (apply TR; [exact LOC | cbn; unfold S_DS_FRAME; lia]).
    assert (PRA2 : presS F (winArmS F) m m2).
    { apply (PA_fr_lib.presS_trans F (winArmS F) m m1 m2).
      - eapply presS_mono37; [exact PR1 | intros a Ha; left; exact Ha].
      - eapply presS_mono37; [| intros a Ha; left; exact Ha].
        eapply (presS_V_of_munch37 F s (LA ++ LBL) _ m1 m2); [exact HP1 | | exact MU2 | exact WM2 |].
        + unfold ARM_STACK_S, S_DS_FRAME in *. lia.
        + apply Forall_cons; [| apply Forall_nil].
          cbn. intros x37 Hx37. unfold winVS, S_V_OFF in *. lia. }
    assert (PCB : d_pc d <= u8_pc c1 <= d_fe d).
    { destruct D1E as [DP DF].
      assert (d_pc d <= hget0_siteS.hget0_pcS d) by (unfold hget0_siteS.hget0_pcS; destruct (d_pc d <? d_fe d); lia).
      lia. }
    assert (ED2 : sd_pc d1 (u8_pc c1) = sd_pc d (u8_pc c1)) by (rewrite ED, sd_pc_sd_pc37; reflexivity).
    assert (MF2 : mf 0 d (sd_pc d1 (u8_pc c1))) by (rewrite ED2; apply mf_sd_pc37; exact PCB).
    pose proof AR as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    subst gp tp.
     
    eapply (seg37_br _ (hget0_siteS.hget0_a0S c w) m2); [exact A0R | |].
    -  
      intros A0Z.
      destruct w as [[slot e]|].
      { exfalso. destruct FOUND as (_ & _ & _ & _ & _ & POS). lia. }
      apply evt_done. cbn iota. apply implMD_ret. apply evt_done.
      unfold arm_postS. do 27 eexists. exists FR, fc, m2, loc.
      split; [reflexivity|]. split; [exact FC|]. split; [unfold DSL_SKIP; lia|].
      split; [exists c2; exact MC2|]. split; [exact SV2|]. split; [exact LOC2|]. split; [exact PRA2|].
      eapply mf_arm_frame; [exact MF2 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
    -  
      intros A0NZ.
      destruct w as [[slot e]|]; [| exfalso; apply A0NZ; reflexivity].
      destruct FOUND as (SL & EE & EK & EP & HPP & POS).
      destruct (proj1 (MemInvSc_NL librep hp F _ s m2 c2) MC2) as (LA2 & LBL2 & NL2 & LR2).
      pose proof NL2 as (V2' & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & AEF2 & SO2 & PAY2 & CFG2 & IB21 & IB22 & IB23 & ERR2
                         & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZ2).
      lazymatch type of GZ2 with _ /\ _ => destruct GZ2 as [GZ2 ASTRm] | _ => idtac end.
      pose proof WF2 as WF20. destruct WF20 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL2 WH2 _ _ _ _].
      assert (DH2 : d_h (sd_pc d1 (u8_pc c1)) = d_h d) by (rewrite ED; destruct d; reflexivity).
      assert (EN : nthN slot (d_h (sd_pc d1 (u8_pc c1))) h_empty = e) by (rewrite DH2; symmetry; exact EE).
      assert (EIN : In e (d_h (sd_pc d1 (u8_pc c1)))) by (rewrite <- EN, nthN_nth; apply nth_In; rewrite WHL2; lia).
      destruct (LR_KINDS m2 _ (pws c2) LA2 LBL2 LR2) as (KE & KG & _).
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ EK) as (g & HPG).
      pose proof (KG slot g SL ltac:(rewrite EN; exact HPG)) as GHI.
      change (pws c2) with (pws c) in GHI.
      set (pv := nthN slot (pws c) 0) in *.
      change (hget0_siteS.hget0_a0S c (Some (slot, e))) with pv in *.
      destruct GHI as (GR & GRD & GWR).
      pose proof (gzrep_cells37 gz_defrep gz_infrep m2 _ pv g GR)
        as (CM & CS & CW & CE & (ma & CMSG) & BIS & P0 & P248 & GRG & GMODE).
      pose proof GRG as (_ & _ & RMODE & _ & RSIZE & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RERR & _ & _).
      destruct BIS as (k0 & Hk0 & HA0 & Hn0).
      assert (K0L : In k0 LBL2) by exact (LibBlkMap.bmap_In _ _ _ _ Hk0).
      assert (K0F : In k0 (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; right; exact K0L).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 K0F) as (KR1 & _ & KR3 & KR4 & KR5).
       
      cbv iota. rewrite HPG. cbv iota zeta.
      set (sel := u8_val c1 P mod 21) in *.
      assert (SELR : 0 <= sel < 21) by (apply Z.mod_pos_bound; lia).
      assert (ESEL : (Z.to_N b0 mod 21)%N = Z.to_N sel).
      { pose proof (u8_val_range c1 P) as UR8. rewrite U8V in UR8. unfold sel. rewrite U8V.
        rewrite Z2N.inj_mod by lia. reflexivity. }
      rewrite ESEL.
       
      subst z10.
      eapply (seg37_tbl _ sel m2); [exact SELR | exact MI2 |]. cbv zeta. intros z10'.
      pose proof (tbl37_range sel SELR) as (SZR & SZW & SZX).
      set (sz := nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0) in *.
       
      match goal with |- evt _ ?Q (MS (mkR ?y1 ?y2 ?y3 ?y4 ?y5 ?y6 ?y7 ?y8 ?y9 _ _ _ _ _ ?y15 ?y16 ?y17 ?y18 ?y19 ?y20
                                         ?y21 ?y22 ?y23 ?y24 ?y25 ?y26 ?y27 ?y28 ?y29 ?y30 ?y31) ?FR0 _ ?fc0 None _ _) =>
        enough (GEN : forall (m3 : mem) (rv : Z) (g' : gzst) (u11 u12 u13 u14 : word),
                  (rv, g') = GzBufferS.gzbuffer_m g sz -> rv = 0 \/ rv = -1 ->
                  munch [(pv + 44, pv + 48)] m2 m3 -> wmono psegsS m2 m3 -> mem_inv psegsS m3 ->
                  GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv gz_whinv m3
                    (LibBlkMap.bmap (d_blocks (sd_pc d1 (u8_pc c1))) LBL2) pv g' ->
                  evt psegsS Q (MS (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 rv) u11 u12 u13 u14 y15 y16 y17 y18 y19
                                        y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
                                   FR0 (ret_pc y1) fc0 None m3 (seg_rom psegsS)))
      end.
      {  
        eapply (GZB _ pv (gz_mode g) (gz_size g) sz m2).
        - exact MI2.
        - lia.
        - right. unfold GzBufferStmtP.gzbuffer_cells. split; [lia|]. split; [lia|]. split; [exact RMODE|].
          split; [exact RSIZE|]. split; [exact CM|]. split; [exact CS|]. exists (Z_to_bv 64 (gz_want g)). exact CW.
        -  
          intros u11 u12 u13 u14 HST.
          apply (GEN m2 (GzBufferStmtP.gzbuffer_ret pv (gz_mode g) (gz_size g) sz) g u11 u12 u13 u14).
          + unfold GzBufferS.gzbuffer_m, GzBufferStmtP.gzbuffer_stores, GzBufferStmtP.gzbuffer_ret in *. cbv zeta.
            rewrite (proj2 (Z.eqb_neq pv 0)) in * by lia. rewrite HST. reflexivity.
          + unfold GzBufferStmtP.gzbuffer_ret, GzBufferS.gzbuffer_rc.
            repeat match goal with |- context [if ?c then _ else _] => destruct c end;
              first [left; reflexivity | right; reflexivity].
          + apply munch_refl.
          + apply wmono_refl.
          + exact MI2.
          + exact (conj GR (conj GRD GWR)).
        -  
          intros m3 u11 u12 u13 u14 HST CW3 MU3 WM3 MI3.
          assert (RC0 : GzBufferS.gzbuffer_rc (gz_mode g) (gz_size g) sz = 0).
          { unfold GzBufferStmtP.gzbuffer_stores, GzBufferStmtP.gzbuffer_ret in HST.
            rewrite (proj2 (Z.eqb_neq pv 0)) in HST by lia. apply Z.eqb_eq. exact HST. }
          assert (SZ0 : gz_size g = 0 /\ sz < 2^31).
          { revert RC0. unfold GzBufferS.gzbuffer_rc.
            destruct (negb ((gz_mode g =? GZ_WRITE) || (gz_mode g =? GZ_READ))); [discriminate|].
            destruct (Z.leb_spec (2^31) sz); [discriminate|].
            destruct (Z.eqb_spec (gz_size g) 0); cbn [negb]; [intros _; split; assumption | discriminate]. }
          destruct SZ0 as [SZ0 SZL].
           
          assert (WANTR : 8 <= GzBufferS.gzbuffer_want sz <= 65536).
          { assert (sz <= 65536) by (apply SZW; clear - SZL; lia). unfold GzBufferS.gzbuffer_want.
            destruct (Z.ltb_spec 8 sz); lia. }
          assert (PW : forall x : word, ~ (pv + 44 <= bv_unsigned x < pv + 48) -> m3 x = m2 x).
          { intros x Hx. apply MU3. split; [exact Hx | exact I]. }
          apply (GEN m3 0 (gz_set_want (GzBufferS.gzbuffer_want sz) g) u11 u12 u13 u14).
          + unfold GzBufferS.gzbuffer_m. cbv zeta. rewrite RC0. reflexivity.
          + left; reflexivity.
          + exact MU3.
          + exact WM3.
          + exact MI3.
          + split; [| split].
            * apply (gzrep_set_want_munch37 gz_defrep gz_infrep m2 m3 _ pv g _ GZ_DHF GZ_IHF GR);
                [unfold gz_u32; lia | | exact MU3 | exact WM3 | exact CW3].
              intros b k Hb Hk. pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KL.
              pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2
                            ltac:(apply in_or_app; right; apply in_or_app; right; exact KL)) as (R1 & _ & R3 & R4 & _).
              clear - R1 R3 R4 AH. lia.
            * intros MR. exact (proj1 (GZ_HINV_WANT m2 m3 _ pv g _ SZ0 WANTR PW) (GRD MR)).
            * intros MW. destruct (GWR MW) as [HV WH].
              split; [exact HV | exact (proj2 (GZ_HINV_WANT m2 m3 _ pv g _ SZ0 WANTR PW) WH)]. }
       
      intros m3 rv g' u11 u12 u13 u14 EG RV MU3 WM3 MI3 GHI3.
      assert (GF : gz_mode g' = gz_mode g /\ gz_err g' = gz_err g /\ gz_blks g' = gz_blks g).
      { unfold GzBufferS.gzbuffer_m in EG. cbv zeta in EG. injection EG as _ Eg. rewrite Eg.
        destruct (GzBufferS.gzbuffer_rc (gz_mode g) (gz_size g) sz =? 0); repeat split; reflexivity. }
      destruct GF as (GM & GE & GB).
       
      assert (GPOS : gz_pos g' = gz_pos g /\ gz_skip g' = gz_skip g /\ gz_have g' = gz_have g).
      { unfold GzBufferS.gzbuffer_m in EG. cbv zeta in EG. injection EG as _ Eg. rewrite Eg.
        destruct (GzBufferS.gzbuffer_rc (gz_mode g) (gz_size g) sz =? 0); repeat split; reflexivity. }
      rewrite <- EG. cbv iota.
       
      replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2b4)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2b4)))
        by (apply bv_eq; vm_compute; reflexivity).
      assert (PVA : pv + 248 <= ATOP) by (clear - KR4 HA0 Hn0; lia).
      assert (SPA : ATOP <= ac_sp F - S_DS_FRAME) by (clear - ALO ARS; unfold ARM_STACK_S in ARS; lia).
      assert (SPH : ac_sp F + S_TR_FRAME <= 2^47) by (clear - ATR AB47; lia).
      assert (LOC3 : rw_cells psegsS m3 (ac_sp F - S_DS_FRAME) [CB 232 loc]).
      { eapply rw_cells_transport; [exact LOC2 | exact MU3 | exact WM3 |].
        cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. split; [| exact I]. right.
        clear - PVA SPA. lia. }
      eapply (seg37_err _ (ac_sp F - S_DS_FRAME) loc m3); [exact LOC3 | exact MI3 |].
      intros m4 C4a C112 MU4 WM4 MI4.
       
      assert (TRH : forall A cs, rw_cells psegsS m2 A cs -> A + Z.of_nat (cells_size cs) <= pv + 248 ->
                     (A + Z.of_nat (cells_size cs) <= pv + 44 \/ pv + 48 <= A) -> rw_cells psegsS m4 A cs).
      { intros A cs H H2 H3.
        eapply rw_cells_transport; [eapply rw_cells_transport; [exact H | exact MU3 | exact WM3 |] | exact MU4 | exact WM4 |].
        - cbn [disjoint_from]. split; [exact H3 | exact I].
        - cbn [disjoint_from]. split; [| exact I]. left. clear - H2 PVA SPA. lia. }
      assert (STT : GzqLeaf.gzerror_stores pv (gz_mode g') (ac_sp F - S_DS_FRAME + 112) = true).
      { unfold GzqLeaf.gzerror_stores, GzqLeaf.gz_mode_ok. rewrite GM.
        rewrite (proj2 (Z.eqb_neq pv 0)) by (clear - POS; lia).
        rewrite (proj2 (Z.eqb_neq (ac_sp F - S_DS_FRAME + 112) 0)) by (clear - SPA; pose proof ATOP_lo; lia).
        destruct GMODE as [E|E]; rewrite E; reflexivity. }
       
      eapply (GZE _ pv (ac_sp F - S_DS_FRAME + 112) (gz_mode g') (gz_err g') (ma mod 2^64) m4).
      + exact MI4.
      + right. unfold GzqLeaf.gzerror_cells. rewrite GM, GE.
        split; [clear - POS; lia|]. split; [exact P248|]. split; [exact RMODE|]. split; [exact RERR|].
        split; [apply Z.mod_pos_bound; lia|].
        split; [exact (TRH _ _ CM ltac:(cbn [cells_size csize GzStateP.c4 GzStateP.c8]; clear - P0; lia)
                                  ltac:(cbn [cells_size csize GzStateP.c4 GzStateP.c8]; left; clear - P0; lia))|].
        split; [exact (TRH _ _ CE ltac:(cbn [cells_size csize GzStateP.c4 GzStateP.c8]; clear - P0; lia)
                                  ltac:(cbn [cells_size csize GzStateP.c4 GzStateP.c8]; right; clear - P0; lia))|].
        rewrite Z_to_bv_mod64.
        exact (TRH _ _ CMSG ltac:(cbn [cells_size csize GzStateP.c4 GzStateP.c8]; clear - P0; lia)
                            ltac:(cbn [cells_size csize GzStateP.c4 GzStateP.c8]; right; clear - P0; lia)).
      + right. split; [clear - SPA; pose proof ATOP_lo; lia|].
        split; [clear - SPH; unfold S_TR_FRAME, S_DS_FRAME in *; lia|].
        split; [exists (Z_to_bv 64 0); exact C112|]. right. clear - PVA SPA. lia.
      + intros w11 w12 w13 HNS. exfalso. rewrite STT in HNS. discriminate HNS.
      + intros m5 w11 w12 w13 HS CQ MU5 WM5 MI5.
         
        replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2c8)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2c8)))
          by (apply bv_eq; vm_compute; reflexivity).
        eapply (seg37_note _ (ac_sp F - S_DS_FRAME) (gz_err g') m5); [exact CQ |].
        apply evt_done. cbv beta.
         
        apply PA_fr_lib.implMD_modify_bind. cbv beta.
        set (HE3 := {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |} : handle DslZlibS.zobj).
        set (HS3 := set_nthN slot (d_h (sd_pc d1 (u8_pc c1))) HE3).
        assert (HSR2 : hs_rel hp (d_h (sd_pc d1 (u8_pc c1))) (mv_h c2)).
        { pose proof REL2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                              & _ & _ & H & _). exact H. }
        assert (HSR3 : hs_rel hp HS3 (mv_h c2)).
        { unfold HS3. rewrite set_nthN_set_nth. apply (hs_rel_set_nth37 hp _ _ _ HE3 h_empty HSR2).
          intros [[k p] n] HR. rewrite <- nthN_nth, EN in HR. unfold HE3. cbn in HR |- *.
          destruct HR as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ.
          split; [rewrite Hk; exact EK|]. split; [apply LR_HP_SOME; clear - PNZ Hp; lia|]. split; [exact Hp | exact Hn]. }
        assert (WF3 : vm_wf (sd_h (sd_pc d1 (u8_pc c1)) HS3)).
        { apply vm_wf_sd_h37; [exact WF2 | unfold HS3; rewrite length_set_nthN; exact WHL2 |].
          unfold HS3. rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.Forall_set_nth; [exact WH2 |].
          pose proof (proj1 (Forall_forall _ _) WH2 e EIN) as (W1 & W2). cbv beta in W1, W2 |- *. unfold HE3.
          cbn [h_kind h_n]. rewrite <- EK. split; [exact W1 | exact W2]. }
         
        assert (FW3 : Forall (fun iv : Z * Z => exists k, In k LBL2 /\ blk_addr k <= fst iv /\ snd iv <= blk_addr k + blk_size k)
                        [(pv + 44, pv + 48)]).
        { apply Forall_cons; [| apply Forall_nil]. exists k0. split; [exact K0L|]. cbn. clear - HA0 Hn0; lia. }
        

        assert (GZ3 : forall i g0, (i < 16)%N -> h_p (nthN i (d_h (sd_h (sd_pc d1 (u8_pc c1)) HS3)) h_empty) = Some (ZO_gz g0) ->
                      GzBoundS.gz_runU (d_steps (sd_h (sd_pc d1 (u8_pc c1)) HS3)) g0).
        { intros i g0 Hi Hg0. cbn [d_h d_steps sd_h] in Hg0 |- *. unfold HS3 in Hg0.
          destruct (BudKeepD.nthN_set_nthN_cases (d_h (sd_pc d1 (u8_pc c1))) slot i HE3 h_empty) as [E|E];
            rewrite E in Hg0.
          - unfold HE3 in Hg0. cbn in Hg0. injection Hg0 as Eg0. subst g0.
            pose proof (GZ2 slot g SL ltac:(rewrite EN; exact HPG)) as Gg.
            destruct GPOS as (P1 & P2 & P3).
            unfold GzBoundS.gz_runU, GzBoundS.gz_lowU, GzBoundS.gz_sum in Gg |- *. rewrite P1, P2, P3. exact Gg.
          - exact (GZ2 i g0 Hi Hg0). }
        pose proof (minvnl_hstore37 hp F _ HS3 s m2 m3 c2 LA2 LBL2 _ _ AOK NL2 MU3 WM3 MI3 FW3
                      (vm_rel_sd_h37 _ _ _ _ _ _ REL2 HSR3) WF3 GZ3) as NL3.
        pose proof (LR_BLKS m2 _ (pws c2) LA2 LBL2 LR2) as (PB2 & LBR2).
        assert (ND2 : List.NoDup (map fst (d_blocks (sd_pc d1 (u8_pc c1))))).
        { pose proof (di_ids _ DI) as [_ NDI]. rewrite ED. exact NDI. }
        assert (NB2 : List.NoDup (map blk_id LBL2)).
        { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP2) as ND. rewrite !map_app in ND.
          exact (nodup_app_r37 _ _ (nodup_app_r37 _ _ ND)). }
        assert (KAP : forall b kk k', In b (gz_blks g) -> LibBlkMap.bmap (d_blocks (sd_pc d1 (u8_pc c1))) LBL2 b = Some kk ->
                        In k' (LibBlkMap.lrems (gz_blks g) (d_blocks (sd_pc d1 (u8_pc c1))) LBL2) -> blk_id k' <> blk_id kk)
          by (intros b kk k' Hb Hkk Hk'; exact (lrems_apart37 _ _ _ b kk k' LBR2 ND2 NB2 Hb Hkk Hk')).
        assert (DISJ : forall k1 k2, In k1 (ac_lb F ++ LA2 ++ LBL2) -> In k2 (ac_lb F ++ LA2 ++ LBL2) ->
                         blk_id k1 <> blk_id k2 ->
                         blk_addr k1 + blk_size k1 <= blk_addr k2 \/ blk_addr k2 + blk_size k2 <= blk_addr k1)
          by (intros k1 k2 H1 H2 NE; exact (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ k1 k2 HP2 H1 H2 NE)).
        assert (INF : forall k, In k LBL2 -> In k (ac_lb F ++ LA2 ++ LBL2))
          by (intros k Hk; apply in_or_app; right; apply in_or_app; right; exact Hk).
        assert (KRG : forall k, In k (ac_lb F ++ LA2 ++ LBL2) -> 0 < blk_addr k /\ 0 <= blk_size k
                        /\ blk_addr k + blk_size k <= ATOP
                        /\ (blk_addr k + blk_size k <= AddrPS.img_lo \/ AddrPS.img_hi <= blk_addr k)).
        { intros k Hk. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 Hk) as (R1 & _ & R3 & R4 & R5).
          clear - R1 R3 R4 R5. lia. }
        assert (ARNE : forall b' kk, In b' (lib_arena LA2) -> In kk LBL2 -> blk_id b' <> blk_id kk).
        { intros b' kk Hb' Hkk. apply PA_fr_lib.In_lib_arena in Hb'.
          pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP2) as ND. rewrite app_assoc in ND.
          exact (nodup_map_app37 blk_id _ _ b' kk ND ltac:(apply in_or_app; right; exact Hb') Hkk). }
        assert (ARF : forall b', In b' (lib_arena LA2) -> In b' (ac_lb F ++ LA2 ++ LBL2)).
        { intros b' Hb'. apply PA_fr_lib.In_lib_arena in Hb'. apply in_or_app; right; apply in_or_app; left; exact Hb'. }
        assert (SELF : In (gz_self g) (gz_blks g))
          by (change (gz_blks g) with (gz_self g :: GzStateP.gz_owned g); left; reflexivity).
        assert (LR3 : librep m3 (sd_h (sd_pc d1 (u8_pc c1)) HS3) (pws c2) LA2 LBL2).
        { refine (LR_REFILE_GZ m2 m3 (sd_pc d1 (u8_pc c1)) (sd_h (sd_pc d1 (u8_pc c1)) HS3) (pws c2) LA2 LBL2 LBL2 slot g g'
                    (zt_sys (d_t (sd_pc d1 (u8_pc c1)))) (zt_errno (d_t (sd_pc d1 (u8_pc c1)))) [] [] []
                    LR2 SL _ _ _ eq_refl (incl_nil_l _) eq_refl eq_refl I ND2 ND2 _ _ _ _ _).
          - rewrite EN. exact HPG.
          - unfold HS3, HE3. rewrite EN. reflexivity.
          - rewrite zt_eta37. reflexivity.
          -  
            change (d_blocks (sd_h (sd_pc d1 (u8_pc c1)) HS3)) with (d_blocks (sd_pc d1 (u8_pc c1))).
            change (d_h (sd_h (sd_pc d1 (u8_pc c1)) HS3)) with HS3.
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks_set_nthN (d_h (sd_pc d1 (u8_pc c1))) slot HE3 ltac:(rewrite WHL2; lia)) as P3.
            rewrite EN, HPG in P3. unfold HE3 in P3. cbn [h_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks] in P3. rewrite GB in P3.
            apply Permutation_app_inv_r in P3. eapply Permutation_trans; [exact PB2 | apply Permutation_sym; exact P3].
          - eapply ztinv_refile37; [exact (LR_ZTINV _ _ _ _ _ LR2) | reflexivity | reflexivity
                                   | intros z ds H; discriminate H | intros z st H; discriminate H |].
             
            intros g0 Hp.
            match type of Hp with h_p ?X = _ => change (h_p X) with (Some (ZO_gz g')) in Hp end.
            injection Hp as Eg0. subst g0.
            match goal with |- context [h_n ?X] => change (h_n X) with (h_n e) end.
            pose proof (LR_ZTINV _ _ _ _ _ LR2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZSM & _).
            destruct (ZSM e g EIN HPG) as [[M N]|[M N]]; [left | right]; (split; [rewrite GM; exact M | exact N]).
          - exact GHI3.
          - 

            intros a Ha.
            assert (AR0 : 0 <= a < 2^64 /\ ~ (pv <= a < pv + 248)).
            { destruct Ha as [(k' & Hk' & Hr)|[(b' & Hb' & Hr)|Hs]].
              - pose proof (lrems_incl37 _ _ _ _ Hk') as Hk'L.
                pose proof (KAP (gz_self g) k0 k' SELF Hk0 Hk') as NE. pose proof (KRG k' (INF k' Hk'L)) as R'.
                destruct (DISJ k' k0 (INF k' Hk'L) K0F NE) as [D|D]; clear - R' Hr D HA0 Hn0 AH; lia.
              - pose proof (ARNE b' k0 Hb' K0L) as NE. pose proof (KRG b' (ARF b' Hb')) as R'.
                destruct (DISJ b' k0 (ARF b' Hb') K0F NE) as [D|D]; clear - R' Hr D HA0 Hn0 AH; lia.
              - pose proof (KRG k0 K0F) as R0. unfold PDSL_STATICS in Hs. clear - R0 Hs HA0 Hn0 AH; lia. }
            apply MU3. rewrite wa_unsigned by (clear - AR0; lia). split; [clear - AR0; lia | exact I].
          -  
            intros a Ha.
            change (LibBlkMap.bmap (d_blocks (sd_h (sd_pc d1 (u8_pc c1)) HS3)) LBL2) with
              (LibBlkMap.bmap (d_blocks (sd_pc d1 (u8_pc c1))) LBL2) in Ha.
            change (nthN slot (pws c2) 0) with pv in Ha.
            assert (GBK : exists b kk, In b (gz_blks g) /\ LibBlkMap.bmap (d_blocks (sd_pc d1 (u8_pc c1))) LBL2 b = Some kk
                                       /\ blk_addr kk <= a < blk_addr kk + blk_size kk).
            { destruct Ha as [Ha|(b & kk & Hb & _ & Hkk & Hr)].
              - exists (gz_self g), k0. split; [exact SELF|]. split; [exact Hk0 | clear - Ha HA0 Hn0; lia].
              - exists b, kk. split; [rewrite <- GB; exact Hb | split; [exact Hkk | exact Hr]]. }
            destruct GBK as (b & kk & Hb & Hkk & Hr).
            pose proof (LibBlkMap.bmap_In _ _ _ _ Hkk) as KKL. pose proof (KRG kk (INF kk KKL)) as RK.
            split; [| split].
            + intros (k' & Hk' & Hr'). pose proof (lrems_incl37 _ _ _ _ Hk') as Hk'L.
              pose proof (KAP b kk k' Hb Hkk Hk') as NE.
              destruct (DISJ k' kk (INF k' Hk'L) (INF kk KKL) NE) as [D|D]; clear - Hr Hr' D; lia.
            + intros (b' & Hb' & Hr'). pose proof (ARNE b' kk Hb' KKL) as NE.
              destruct (DISJ b' kk (ARF b' Hb') (INF kk KKL) NE) as [D|D]; clear - Hr Hr' D; lia.
            + intros Hs. unfold PDSL_STATICS in Hs. clear - RK Hr Hs; lia. }
        assert (MC3 : MemInvSc librep hp F (sd_h (sd_pc d1 (u8_pc c1)) HS3) s m3 c2)
          by (apply MemInvSc_NL; exists LA2, LBL2; split; [exact NL3 | exact LR3]).
         
        assert (MU45 : munch [(ac_sp F - S_DS_FRAME + 112, ac_sp F - S_DS_FRAME + 116)] m4 m5).
        { intros x [Hx _]. apply MU5. split; [clear - Hx; lia | exact I]. }
        pose proof (munch_trans _ _ _ _ MU4 MU45) as MU35.
        pose proof (wmono_trans psegsS _ _ _ WM4 WM5) as WM35.
        pose proof NL3 as (V3 & _ & _ & _ & _ & HP3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST3 & _).
        assert (V5 : VAT psegsS m5 (ac_sp F + S_V_OFF) c2).
        { unfold VAT in *. eapply rw_cells_transport; [exact V3 | exact MU35 | exact WM35 |]. rewrite vcells_size.
          cbn [disjoint_from]. split; [| exact I]. right. clear - A16. unfold S_V_OFF, S_DS_FRAME. lia. }
        assert (ST5 : stk psegsS m5 (ac_lo F) (ac_sp F)).
        { destruct (stk_split psegsS m3 _ (ac_sp F - S_DS_FRAME + 112) _ ST3
                      ltac:(clear - ARS; unfold ARM_STACK_S, S_DS_FRAME in *; lia)) as [SA SBC].
          destruct (stk_split psegsS m3 _ (ac_sp F - S_DS_FRAME + 116) _ SBC
                      ltac:(clear - ARS; unfold ARM_STACK_S, S_DS_FRAME in *; lia)) as [_ SC].
          pose proof (stk_of_rw_cells psegsS m5 _ _ CQ) as SB5.
          cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SB5.
          replace (ac_sp F - S_DS_FRAME + 112 + 4) with (ac_sp F - S_DS_FRAME + 116) in SB5 by (clear; lia).
          eapply (stk_merge psegsS m5 _ (ac_sp F - S_DS_FRAME + 112)); [| | clear - ARS; unfold ARM_STACK_S, S_DS_FRAME in *; lia].
          - eapply stk_transport_disjoint; [exact SA | exact MU35 | exact WM35 |].
            cbn [disjoint_from]. split; [| exact I]. left. clear; lia.
          - eapply (stk_merge psegsS m5 _ (ac_sp F - S_DS_FRAME + 116)); [exact SB5 | |
                                                                        clear - ARS; unfold ARM_STACK_S, S_DS_FRAME in *; lia].
            eapply stk_transport_disjoint; [exact SC | exact MU35 | exact WM35 |].
            cbn [disjoint_from]. split; [| exact I]. right. clear; lia. }
        assert (MC5 : MemInvSc librep hp F (sd_h (sd_pc d1 (u8_pc c1)) HS3) s m5 c2).
        { refine (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F _ _ s m3 m5
                    [(ac_sp F - S_DS_FRAME + 112, ac_sp F - S_DS_FRAME + 116)] c2 c2
                    AOK MC3 MU35 WM35 _ MI5 ST5 V5 (vm_rel_sd_h37 _ _ _ _ _ _ REL2 HSR3) WF3
                    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
                    ltac:(first [reflexivity | apply Z.le_refl])).    
          unfold PA_fr_lib.wbelow. apply Forall_cons; [| apply Forall_nil]. cbn.
          clear - ARS. unfold ARM_STACK_S, S_DS_FRAME, S_V_OFF in *. lia. }
         
        assert (FR5 : rw_cells psegsS m5 (ac_sp F - S_DS_FRAME)
                        [CB 112 (firstn 112 loc); C4 (Z_to_bv 64 (gz_err g')); CB 116 (skipn 116 loc)]).
        { apply (rw_cells_mid_set37 m4 m5 _ [CB 112 (firstn 112 loc)] (C4 (Z_to_bv 64 0)) (C4 (Z_to_bv 64 (gz_err g')))
                   [CB 116 (skipn 116 loc)] [(ac_sp F - S_DS_FRAME + 112, ac_sp F - S_DS_FRAME + 116)]);
            [exact C4a | exact MU45 | exact WM5 | | | exact CQ | reflexivity];
            cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; split; try exact I;
            clear - A16; lia. }
         
        change (DslBytes.s "gz_buffer size=" ++ udecZ sz ++ DslBytes.s " rc=" ++ sdecZ rv ++ DslBytes.s " err="
                ++ sdecZ (gz_err g') ++ [10]) with (line37 sz rv (gz_err g')).
        eapply implMD_bind.
        { eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - S_DS_FRAME) _ s m5 c2 FMT37 (line37 sz rv (gz_err g'))
                    [PA_u sz; PA_i rv; PA_i (gz_err g')] AddrPS.a_dsl_step_7 []
                    [CB 112 (firstn 112 loc); C4 (Z_to_bv 64 (gz_err g')); CB 116 (skipn 116 loc)]);
            first [ exact AOK | exact MC5 | exact FR5 | exact FC
                  | (cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold S_DS_FRAME; clear; lia)
                  | (unfold S_DS_FRAME; rewrite Zminus_mod, A16; reflexivity)
                  | (clear; lia)
                  | (clear - ARS; unfold ARM_STACK_S, S_DS_FRAME, S_VNOTE_DEPTH in *; lia)
                  | (apply bytes_at_nil; clear - SPA SPH; pose proof ATOP_lo; unfold S_TR_FRAME, S_DS_FRAME in *; lia)
                  | (match goal with |- note_siteGS.fmt_static_S _ _ = true => vm_compute; reflexivity end)
                  | (match goal with |- note_siteGS.args_static_S _ _ => idtac end;
                     cbn [note_siteGS.args_static_S Pf_iface.args_static Pf_iface.arg_static app];
                     split; [split; [clear - SZR; lia | exact SZX] |];
                     split; [split; [clear - RV; lia | destruct RV as [-> | ->]; reflexivity] |];
                     split; [| exact I]; split; [rewrite GE; exact RERR |];
                     rewrite F_fmt_fp_lib.sx32_lit by (rewrite GE; exact RERR); rewrite Z_to_bv_unsigned; apply mod64_mod32_37)
                  | (apply line37_renders; [clear - SZR; lia | clear - RV; lia | rewrite GE; exact RERR])
                  | (match goal with |- fp_calls _ _ _ = [] => vm_compute; reflexivity end)
                  | apply line37_len | apply line37_bytes
                  | (match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF, S_DS_FRAME;
                     clear; lia)
                  | (match goal with |- d_out_bytes ?x + 239 < 2^63 => change (d_out_bytes x) with (d_out_bytes d1) end;
                     rewrite ED; cbn [d_out_bytes sd_pc]; clear - RM3; lia)
                  | (match goal with |- ?G => idtac "S37_NOTE_LEFT" G end; fail 1) ]. }
         
        cbv beta. intros [] d4 st4 ms4 PO4.
        destruct PO4 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR4 & fc4 & m6 & -> & FRM4
                         & Ed4 & MC6 & FC6 & PR6 & MU6 & WM6).
        cbn [snd] in Ed4, MC6. subst d4.
        apply implMD_ret.
        replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2e4)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2e4)))
          by (apply bv_eq; vm_compute; reflexivity).
        eapply (seg37_tail _ rv m6); [exact RV |]. apply evt_done.
        assert (MF3 : mf 0 d (sd_h (sd_pc d1 (u8_pc c1)) HS3)) by (rewrite ED2; apply mf_sd_pc_h37; exact PCB).
        assert (PC3 : d_pc (sd_h (sd_pc d1 (u8_pc c1)) HS3) <= d_fe (sd_h (sd_pc d1 (u8_pc c1)) HS3)).
        { change (d_pc (sd_h (sd_pc d1 (u8_pc c1)) HS3)) with (u8_pc c1).
          change (d_fe (sd_h (sd_pc d1 (u8_pc c1)) HS3)) with (d_fe d1). clear - UPC; lia. }
        pose proof (line37_len sz rv (gz_err g')) as LL.
        unfold arm_postS. do 27 eexists.
        exists FR4, fc4, m6, (cells_bytes [CB 112 (firstn 112 loc); C4 (Z_to_bv 64 (gz_err g')); CB 116 (skipn 116 loc)]).
        split; [reflexivity|].
        split; [exact FRM4|].
        split; [destruct (rv =? 0); unfold DSL_OK, DSL_LIBERR; clear; lia|].
        split; [eexists; exact MC6|].
        split.
        {  
          assert (SV5 : rw_cells psegsS m5 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
          { eapply rw_cells_transport; [eapply rw_cells_transport; [exact SV2 | exact MU3 | exact WM3 |] | exact MU35 | exact WM35 |].
            - cbn [disjoint_from]. split; [| exact I]. right. clear - PVA SPA. unfold S_DS_SAVES_OFF. lia.
            - cbn [disjoint_from]. split; [| exact I]. right. clear. unfold S_DS_SAVES_OFF. lia. }
          eapply (rw_cells_presS37 F (winVS F)); [exact SV5 | exact PR6 | unfold S_DS_SAVES_OFF; clear; lia |].
          intros q Hq X. rewrite cells_size_map_C8_37, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF, S_DS_FRAME in *.
          clear - Hq X; lia. }
        split.
        {  
          pose proof (rw_cells_merge37 _ _ _ FC6) as M. cbn [cells_size csize Nat.add] in M. exact M. }
        split.
        {  
          apply (PA_fr_lib.presS_trans F (winArmS F) m m2 m6); [exact PRA2|].
          apply (PA_fr_lib.presS_trans F (winArmS F) m2 m3 m6).
          - exact (presS_heap37 F (winArmS F) s LA2 LBL2 m2 m3 _ HP2 AOK MU3 WM3 FW3).
          - apply (PA_fr_lib.presS_trans F (winArmS F) m3 m5 m6).
            + eapply (presS_win37 F (winArmS F) s (LA2 ++ LBL2) _ m3 m5); [exact HP3 | exact SPA | exact MU35 | exact WM35 |].
              apply Forall_cons; [| apply Forall_nil]. cbn. intros a Ha.
              split; [right; unfold winDS, S_DS_SAVES_OFF; clear - Ha; lia | clear - Ha; lia].
            + eapply presS_mono37; [exact PR6 | intros a Ha; left; exact Ha]. }
         
        pose proof (mf_trans 0 1 _ _ _ MF3
                      (PA_model.vnote_d_mf true (line37 sz rv (gz_err g')) _ ltac:(clear - LL; lia) PC3)
                      ltac:(clear; lia) ltac:(clear; lia)) as MF4.
        exact (mf_arm_frame _ _ _ MF4 ltac:(unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia)).
  Qed.

  Theorem S_A37_proof : S_A37.S_A37_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof. exact (arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 37%N arm37_x BK37 BKK37). Qed.
End ArmS37.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenLengthAU GzipModeTableAU GzipModeStartAU GzipModeStepAU GzipOpenInitializeAU.
Import ListNotations.
Local Open Scope Z_scope.
Module U := GzOpenWalkU.
Module Init := GzipOpenInitializeAU.
Module Step := GzipModeStepAU.
Module Start := GzipModeStartAU.
Module Table := GzipModeTableAU.
Module Len := GzipOpenLengthAU.
#[local] Abbreviation wz := (Z_to_bv 64).

Definition fields g path j0 j28 j48 j68 j104 j124 j136 :=
  [CB 24 j0; C4 (wz (gm_mode g)); CB 4 j28; C8 (wz path); C4 (wz 0); C4 (wz 8192);
   CB 16 j48; C4 (wz (gm_direct g)); CB 28 j68; C4 (wz (gm_level g)); C4 (wz (gm_strategy g));
   CB 16 j104; C4 (wz 0); CB 4 j124; C8 (wz 0); CB 112 j136].

Definition print_regs sp gp tp p fd path gm n dest t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 :=
  mkR (wz (AddrAUS.f_gz_open+0x43c)) (wz sp) gp tp t0 t1 t2 (wz (shadow_of (p+24))) (wz (U.oflag_base gm))
    (wz dest) (wz n) (wz AddrAUS.d_gzlib____str__5) path a4 a5 a6 a7 (wz (p+24)) fd path (wz p) (wz (p+32)) (wz n)
    (wz SHB) (wz (U.gm_flags gm)) (wz (shadow_of (p+32))) (wz 7247) t3 t4 t5 t6.

Section StorePath.
Context {rc : runConstT} (R : footprint) (Q : machine_state -> Prop).
Lemma store m sp gp tp p last fd path gm n dest t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    j0 j28 j48 j68 j104 j124 j136 :
  0<p -> p+248<=sp -> HIGHMEM_LO<=sp -> sp<=2^47 -> 0<=dest<2^47 ->
  gz_blkA m p -> gz_fpA R p -> mem_inv psegsAUS m ->
  rw_cells psegsAUS m p (Step.state_fields gm j0 j28 j48 j68 j104 j124 j136) ->
  (forall m' j, dest<>0 -> rw_cells psegsAUS m' p (fields gm dest j0 j j48 j68 j104 j124 j136) ->
    munch [(p+32,p+40)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    evtF psegsAUS R Q (MS (print_regs sp gp tp p fd path gm n dest t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6)
      F (wz AddrAUS.f___wrap_snprintf) fc None m' (seg_rom psegsAUS))) ->
  (forall m' r, dest=0 -> Start.releasing sp gp tp p r ->
    bv_unsigned (LinuxProcessSemantics.Riscv.Sem.reg_get r (Z_to_bv 5 8))<=sp ->
    munch [(p+32,p+40)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    evtF psegsAUS R Q (MS r F (wz (AddrAUS.f_gz_open+0x5ac)) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS R Q (MS (Len.alloc_regs sp gp tp p last fd path gm n dest t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
    F (wz (AddrAUS.f_gz_open+0x408)) fc None m (seg_rom psegsAUS)).
Proof.
  intros positive below high upper dpos (aligned & zero & legal) (data & sh) inv state ok reject.
  pose proof (Init.shadow_byte m p 32 ltac:(lia) aligned ltac:(lia) zero) as read.
  assert (access : rng R (shadow_of (p+32)) 1).
  { rewrite nshz_248 in sh by lia. eapply rng_sub; [exact sh| |].
    all: unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;cbn;Z.div_mod_to_equations;lia. }
  unfold Step.state_fields,Init.fields in state.
  apply (rw_cells_split_CB psegsAUS _ _ [CB 24 j0;C4 (wz (gm_mode gm))] 12 j28 _ [4;8]%nat) in state; [|reflexivity].
  cbn [mk_CB_cells app] in state.
  pose proof (munch_refl [(p+32,p+40)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  unfold Len.alloc_regs,shadow_of in *. do 6 zstep. if_false. zstep.
  destruct (Z.eq_dec dest 0) as [->|nz].
  - zstep. if_true. do 2 zstep. eapply reject; first [reflexivity|eassumption|solve [unfold Start.releasing;repeat eexists]|idtac].
    change (bv_unsigned (wz (shadow_of (p+24)))<=sp).
    unfold shadow_of,SHB,HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;
      rewrite unsigned_lit;Z.div_mod_to_equations;lia.
  - zstep. brF_f nozero. do 5 zstep. unfold print_regs,fields,shadow_of in ok. eapply ok; first [eassumption|lia].
Qed.
End StorePath.

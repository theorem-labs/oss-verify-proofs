(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
Local Ltac brc :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let H := fresh "C" in
      first [assert (H : c = true) by (vm_compute; reflexivity) | assert (H : c = false) by (vm_compute; reflexivity)];
      rewrite H; cbv iota; clear H
  end.
Local Ltac bf K := first [br_f K; try clear K | idtac].
 
Local Ltac and7 p L7 :=
  try (rewrite (Z.mod_small p 18446744073709551616) by lia); try (rewrite (unsigned_lit p) by lia); try rewrite L7.
 
Local Ltac br_ne_t K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ clear K
      | exfalso; apply negb_false_iff in K; unfold bv_eqb in K; rewrite ?unsigned_lit_wrap in K; apply Z.eqb_eq in K; lia ]
  end.
 
Local Ltac br_eq_f K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ exfalso; unfold bv_eqb in K; rewrite ?unsigned_lit_wrap in K; apply Z.eqb_eq in K; lia | clear K ]
  end.

 
Local Ltac fin_hc :=
  try (lazymatch goal with K : rw_cells _ _ _ (gz_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) /\ True |- _ =>
         let H := fresh "Hc0" in destruct K as [H _] end);
  first
  [ match goal with KH : rw_cells _ ?m1 ?A (gz_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
                    |- rw_cells _ ?m1 ?A (gz_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) => exact KH end
  | match goal with KH : rw_cells _ ?m0 ?A (gz_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _), MU : munch _ ?m0 ?m1,
                    WM : wmono _ ?m0 ?m1 |- rw_cells _ ?m1 ?A _ =>
      eapply rw_cells_transport; [exact KH| exact MU| exact WM|];
      cbn [disjoint_from]; unfold gz_cells, c4, c8, pick; simpl_sizes;
      repeat match goal with L : length ?l = _ |- context [length ?l] => rewrite L end; cbn; lia
    end ].

 
Lemma seek_checks_ok : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (lo : Z) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 ->
  (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) -> (gz_err g = 0 \/ gz_err g = -5) ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall (a3' a5' a6' : word) (m' : mem) (j : list byte), a3' = Z_to_bv 64 (-1) ->
     munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     stk psegsUS m' lo (bv_unsigned sp + -32) ->
     rw_cells psegsUS m' (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
     rw_cells psegsUS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3' (Z_to_bv 64 (gz_mode g))
                a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gzseek64 + 76)) fc None m' (seg_rom psegsUS))) ->
  stk psegsUS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 -> (p + 248 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= p) -> mem_inv psegsUS m ->
  GzHandleSU.gz_ptrU p ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrUS.f_gzseek64) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hp HPH Hm He Hc L1 L2 L3 L4 HP ST LO0 LOSP SPHI SP16 PSP MI HAL.
  destruct HAL as [_ HA].
  assert (L7 : Z.land p 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact HA).
  pose proof (conj Hc I) as KEEPH.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  unfold gz_cells, c4, c8 in Hc.
   
  zstep. carve_frame 32%nat ST. zstep. zstep. zstep.
  zstep. zstep. bf B0. zstep. and7 p L7. zstep. brc.
  destruct Hm as [Hm|Hm]; destruct He as [He|He]; rewrite Hm in HP; rewrite Hm, He in Hc;
    unfold GZ_READ, GZ_WRITE in *.
  -  
    zstep. zstep. zstep. zstep. brc. zstep. zstep. zstep. brc.
    zstep. zstep. brc. apply evt_done. eapply HP; [reflexivity| exact MU| exact WM| exact MI| exact ST| exact FR|].
    fin_hc.
  -  
    zstep. zstep. zstep. zstep. brc. zstep. zstep. zstep. brc.
    zstep. zstep. brc. zstep. zstep. brc. apply evt_done. eapply HP; [reflexivity| exact MU| exact WM| exact MI| exact ST| exact FR|].
    fin_hc.
  -  
    zstep. zstep. zstep. zstep. brc.
    zstep. zstep. brc. apply evt_done. eapply HP; [reflexivity| exact MU| exact WM| exact MI| exact ST| exact FR|].
    fin_hc.
  -  
    zstep. zstep. zstep. zstep. brc.
    zstep. zstep. brc. zstep. zstep. brc. apply evt_done. eapply HP; [reflexivity| exact MU| exact WM| exact MI| exact ST| exact FR|].
    fin_hc.
Qed.



Lemma seek_checks_refuse : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (lo : Z) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> -2^31 <= gz_mode g < 2^31 -> -2^31 <= gz_err g < 2^31 ->
  ~ ((gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) /\ (gz_err g = 0 \/ gz_err g = -5)) ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall (a1' a2' a4' a5' a6' : word) (m' : mem) (j : list byte),
     munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     stk psegsUS m' lo (bv_unsigned sp + -32) ->
     rw_cells psegsUS m' (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
     rw_cells psegsUS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1' a2' (Z_to_bv 64 (-1)) a4'
                a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gzseek64 + 160)) fc None m' (seg_rom psegsUS))) ->
  stk psegsUS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 -> (p + 248 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= p) -> mem_inv psegsUS m ->
  GzHandleSU.gz_ptrU p ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrUS.f_gzseek64) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hp HPH HMr HEr Hbad Hc L1 L2 L3 L4 HP ST LO0 LOSP SPHI SP16 PSP MI HAL.
  destruct HAL as [_ HA].
  assert (L7 : Z.land p 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact HA).
  pose proof (conj Hc I) as KEEPH.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  unfold gz_cells, c4, c8 in Hc. unfold GZ_READ, GZ_WRITE in Hbad.
   
  zstep. carve_frame 32%nat ST. zstep. zstep. zstep.
  zstep. zstep. bf B0. zstep. and7 p L7. zstep. brc.
   
  zstep. rewrite (sx32_small (gz_mode g)) by (clear - HMr; lia). zstep. zstep. zstep.
  destruct (Z.eq_dec (gz_mode g) 31153) as [MW|MW].
  -  
    rewrite MW. brc.
    zstep. rewrite (sx32_small (gz_err g)) by (clear - HEr; lia). zstep. br_eq_f B1. zstep. zstep. br_ne_t B2.
    apply evt_done. eapply HP; [exact MU| exact WM| exact MI| exact ST| exact FR| fin_hc].
  - br_eq_f B1. zstep. zstep. zstep.
    destruct (Z.eq_dec (gz_mode g) 7247) as [MR|MR].
    +  
      rewrite MR. brc.
      zstep. rewrite (sx32_small (gz_err g)) by (clear - HEr; lia). zstep. br_eq_f B2. zstep. zstep. br_ne_t B3.
      apply evt_done. eapply HP; [exact MU| exact WM| exact MI| exact ST| exact FR| fin_hc].
    +  
      br_ne_t B2. apply evt_done. eapply HP; [exact MU| exact WM| exact MI| exact ST| exact FR| fin_hc].
Qed.

 
Lemma seek_whence_refuse : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (whence : Z) (lo : Z) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 ->
  (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) -> (gz_err g = 0 \/ gz_err g = -5) ->
  -2^31 <= whence < 2^31 -> whence <> 0 -> whence <> 1 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall (a1' a2' a4' a5' a6' : word) (m' : mem) (j : list byte),
     munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     stk psegsUS m' lo (bv_unsigned sp + -32) ->
     rw_cells psegsUS m' (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
     rw_cells psegsUS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1' a2' (Z_to_bv 64 (-1)) a4'
                a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gzseek64 + 160)) fc None m' (seg_rom psegsUS))) ->
  stk psegsUS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 -> (p + 248 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= p) -> mem_inv psegsUS m ->
  GzHandleSU.gz_ptrU p ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 (Z_to_bv 64 whence) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                        s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 AddrUS.f_gzseek64) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hp HPH Hm He HWr HW0 HW1 Hc L1 L2 L3 L4 HP ST LO0 LOSP SPHI SP16 PSP MI HAL.
  eapply evt_cut; [apply (seek_checks_ok ra sp gp tp t0 t1 t2 s0 s1 a1 (Z_to_bv 64 whence) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                            s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                            lo (evt psegsUS P) Hp HPH Hm He Hc L1 L2 L3 L4);
                     [| exact ST| exact LO0| exact LOSP| exact SPHI| exact SP16| exact PSP| exact MI| exact HAL]
                  | intros ms' H'; exact H'].
  intros a3' a5' a6' m' j E3 MU WM MI' ST' FR Hc'. subst a3'.
   
  zstep. zstep.
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ clear K
      | exfalso; unfold bv_ltu in K; rewrite ?unsigned_lit_wrap in K; apply Z.ltb_ge in K; clear - K HWr HW0 HW1; lia ]
  end.
  apply evt_done. eapply HP; [exact MU| exact WM| exact MI'| exact ST'| exact FR| exact Hc'].
Qed.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzSkW2 GzSkW4 GzSkW5 GzSkC3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).

Lemma seek_entry_to_ac : forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (offset whence lo : Z) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> GzSkC3.seek_ok_checks g whence -> -2^63 <= offset < 2^63 ->
  -2^31 <= gz_past g < 2^31 -> -2^63 <= gz_pos g < 2^63 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  stk psegsS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  p + 248 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= p -> mem_inv psegsS m ->
   
  (GzSkW4.ovf_refuse (GzSkC3.seek_pos0 g whence) offset (gz_pos g) = true ->
     forall (a2' a5' a6' : word) (m' : mem),
       munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       stk psegsS m' lo (bv_unsigned sp) ->
       rw_cells psegsS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) (Z_to_bv 64 offset) a2' (Z_to_bv 64 (-1))
                  (Z_to_bv 64 (gz_mode g)) a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsS))) ->
   
  (GzSkW4.ovf_refuse (GzSkC3.seek_pos0 g whence) offset (gz_pos g) = false ->
     forall (a5' a6' : word) (m' : mem) (j : list byte),
       munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
       stk psegsS m' lo (bv_unsigned sp + -32) ->
       rw_cells psegsS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       evt psegsS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0
                             (Z_to_bv 64 (SysState.s64 (GzSkC3.seek_pos0 g whence + offset))) (Z_to_bv 64 p)
                             (Z_to_bv 64 offset) (Z_to_bv 64 (gz_pos g)) (Z_to_bv 64 (-1)) (Z_to_bv 64 (gz_mode g)) a5' a6' a7
                             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzseek64 + 172)) fc None m' (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) (Z_to_bv 64 offset) (Z_to_bv 64 whence) a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 AddrPS.f_gzseek64) fc None m
                  (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH HCK Ho HPa Hxp Hc L1 L2 L3 L4 ST LO0 LOSP SPHI PSP MI HR HG.
  destruct HCK as (Hm & He & Hw).
   
  eapply evt_cut; [apply (GzSkW2.seek_checks_ok ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 offset) (Z_to_bv 64 whence)
                            a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0
                            jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 (evt psegsS P) Hp HPH Hm He Hc L1 L2 L3 L4)
                  | intros ms' H'; exact H'].
  intros a3' a5' a6' E3. subst a3'.
   
  eapply evt_cut; [apply (GzSkW5.seek_frame ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) (Z_to_bv 64 (gz_mode g))
            a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
            pad1 pad2 zr1 zr2 offset whence lo (evt psegsS P) Hp HPH Hw HPa Hc L1 L2 L3 L4 ST LO0 LOSP SPHI PSP MI)
                  | intros ms' H'; exact H'].
  intros X a2' a5'' m' j EX FR ST' MU WM MI' Hc'.
   
  eapply evt_cut; [apply (GzSkW4.seek_ovf ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 a2' (Z_to_bv 64 (-1))
            (Z_to_bv 64 (gz_mode g)) a5'' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m' p g
            pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 offset X (evt psegsS P)
            Hp HPH Ho Hxp Hc' L1 L2 L3 L4)
                  | intros ms' H'; exact H'].
  -  
    intros HRf s1' a2'' a5''' a6''.
    eapply (GzSkW4.seek_epi ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1' (Z_to_bv 64 p)
              (Z_to_bv 64 offset) a2'' (Z_to_bv 64 (-1)) (Z_to_bv 64 (gz_mode g)) a5''' a6'' a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m' sp lo j s1 s0 ra P FR ST' LO0 LOSP SPHI eq_refl).
    intros ST2. rewrite EX in HRf.
    exact (HR HRf a2'' a5''' a6'' m' MU WM MI' ST2 Hc').
  -  
    intros HGf a5''' a6''. rewrite EX in HGf |- *.
    exact (HG HGf a5''' a6'' m' j MU WM MI' FR ST' Hc').
Qed.

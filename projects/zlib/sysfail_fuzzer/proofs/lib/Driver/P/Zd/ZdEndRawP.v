(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRawU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).



Lemma dep_entry : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st : Z) (za zf : word),
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ZdRawU.dstatus_ok st ->
  (forall (m0 : mem) (j : list byte) (a4' a5' : word),
     mem_inv psegsS m0 -> stk psegsS m0 lo (bv_unsigned sp + -32) ->
     rw_cells psegsS m0 (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
     munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m0 -> wmono psegsS m m0 ->
     evt psegsS Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 st) s1 (Z_to_bv 64 pv) (Z_to_bv 64 s)
                (Z_to_bv 64 (-2)) zf a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflateEnd + 0x5c))) fc None m0 (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_deflateEnd) fc None m (seg_rom psegsS)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST SOK K.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  assert (STR : -2^31 <= st < 2^31) by (unfold ZdRawU.dstatus_ok in SOK; cbn in SOK; lia).
   
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B1. try clear B1.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  carve_frame 32%nat ST.
   
  do 4 zstep.
   
  zstep. zstep. br_f B4. try clear B4.
   
  zstep. rewrite (sx32_small st) by lia.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a4' a5' : word,
      evt psegsS Q
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 st) s1 (Z_to_bv 64 pv) (Z_to_bv 64 s)
                 (Z_to_bv 64 (-2)) zf a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrPS.f_deflateEnd + 0x5c))) fc None M0 (seg_rom psegsS)))
      by (intros a4' a5'; eapply K; eassumption)
  end.
  unfold ZdRawU.dstatus_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
   
  1: { zstep. zstep. zstep. br_t B5. try clear B5. zstep. zstep. br_f B6. try clear B6.
       zstep. zstep. br_t B7. try clear B7. apply TAIL. }
   
  7: { zstep. zstep. zstep. br_t B5. try clear B5. zstep. zstep. br_t B6. try clear B6. apply TAIL. }
   
  all: zstep; zstep; zstep; br_f B5; try clear B5;
       zstep; zstep; zstep; zstep; zstep; br_f B6; try clear B6; apply TAIL.
Qed.

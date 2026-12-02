(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_mnPcA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz z := (Z_to_bv 64 z).

Definition A_MN_ARGV : Z := A_mnPcA.AMAIN + 0x30.      
Definition A_MN_USAGE : Z := A_mnPcA.AMAIN + 0x198.    

 
Lemma A_mn_prologue : forall (RNG : footprint) (Q : machine_state -> Prop) (usp lo argc : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  stk psegsAUS m lo (usp + -48) -> lo <= usp - 128 -> AddrAUS.img_hi <= lo -> usp <= 2 ^ 47 -> mem_inv psegsAUS m ->
  0 <= argc < 2 ^ 31 ->
  rng RNG lo (usp + -48 - lo) ->
  (forall (j8 : list byte) m',
     rw_cells psegsAUS m' (usp + -128) [CB 8 j8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     stk psegsAUS m' lo (usp + -128) -> munch [(usp - 128, usp - 48)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     (argc = 2 ->
        evtF psegsAUS RNG Q (MS (mkR ra (wz (usp + -128)) gp tp t0 t1 t2 (wz 2) s1 (wz argc) a1 a2 a3 a4 a5 a6 a7
                                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                             F (wz A_MN_ARGV) fc None m' (seg_rom psegsAUS)))
     /\ (argc <> 2 ->
        evtF psegsAUS RNG Q (MS (mkR ra (wz (usp + -128)) gp tp t0 t1 t2 (wz 2) s1 (wz argc) a1 a2 a3 a4 a5 a6 a7
                                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                             F (wz A_MN_USAGE) fc None m' (seg_rom psegsAUS)))) ->
  evtF psegsAUS RNG Q (MS (mkR ra (wz (usp + -48)) gp tp t0 t1 t2 s0 s1 (wz argc) a1 a2 a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (wz A_mnPcA.AMAIN) fc None m (seg_rom psegsAUS)).
Proof.
  intros until m. intros ST LO LOI SPB MI ARGC RSTK K.
  unfold A_MN_ARGV, A_MN_USAGE, A_mnPcA.AMAIN in *.
  pose proof (munch_refl [(usp - 128, usp - 48)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  zstep. carve_frame 80%nat ST.
  do 10 zstep.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (MIx : mem_inv psegsAUS mx) by assumption;
    destruct (K _ mx FR ST MU WM MIx) as [K2 KU] end.
  zstep.
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KC end.
  - zify_cond KC. rewrite ?unsigned_lit in KC by lia. apply KU. lia.
  - zify_cond KC. rewrite ?unsigned_lit in KC by lia. apply K2. lia.
Qed.

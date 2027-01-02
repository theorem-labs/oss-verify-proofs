(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import FrameA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

 
Local Abbreviation FKBa c F := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) F
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)).

Variable AHEAPa : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.alayout -> footprint ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate ->
                  list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ablock -> (word -> option byte) -> Prop.

Definition stack_malloc_run6aPFk (c : Z) : Prop :=
  forall L RNG st LB (m : word -> option byte) (regs : bvmap 5 word) (sp n : Z) (ra : word),
    stkm_class c ->
    AHEAPa L RNG st LB m -> uar_on s6a_segs m -> shbase_ok s6a_segs m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs m ->
    ATOP + 4096 + SM_STK <= sp -> sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_top L ->
    stk_shz0 s6a_segs m sp SM_STK -> mapped m (sp - SM_STK) SM_STK ->
    0 < n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c ->
    ret_ok ra -> reg_get regs 1 = ra -> reg_get regs 2 = zw sp -> reg_get regs 4 = zw RATP_A -> reg_get regs 10 = zw n ->
     
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
    rng RNG (sp - SM_STK) SM_STK ->
    exists regs' m' F,
      mstepsF s6a_segs RNG (mkst regs (zw (A_STKMALLOC c)) m s6a_rom) (mkst regs' ra m' s6a_rom)
      /\ reg_get regs' 10 = zw F /\ reg_get regs' 2 = zw sp
      /\ (forall r : reg, reg_in r sm_clob = false -> getr regs' r = getr regs r)
      /\ agree_out (fake_out L ++ stk_out sp SM_STK) m m' /\ fk_keep LB m m'
      /\ (forall x, m x <> None -> m' x <> None)
      /\ stk_shz0 s6a_segs m' sp SM_STK
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs m'
      /\ ((F = 0 /\ AHEAPa L RNG st LB m')
          \/ (0 < F /\ F mod 64 = 0
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ablk F (F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)
              /\ AHEAPa L RNG st (FKBa c F :: LB) m'
              /\ shz0 s6a_segs m' F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)
              /\ shw s6a_segs m' F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)
              /\ (exists (j0 j1 j2 : word) (junk : list byte),
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells s6a_segs m' F
                     [C8 j0; C8 j1; C8 j2; CB (Z.to_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c - 32)) junk;
                      C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L c F))])
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 36864 <= F
              /\ F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c
                   <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 4096
                   <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L c F
                   < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 36864
              /\ (forall a, (F <= a < F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c
                             \/ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L c F) ->
                            ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.in_block LB a)
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at s6a_segs m'
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L c F) 1)).

 
Lemma stack_malloc_run6aPFk_P : forall c, stack_malloc_run6aPFk c ->
  forall L RNG st LB m regs sp n ra,
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
    rng RNG (sp - SM_STK) SM_STK ->
    stkm_class c ->
    AHEAPa L RNG st LB m -> uar_on s6a_segs m -> shbase_ok s6a_segs m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs m ->
    ATOP + 4096 + SM_STK <= sp -> sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_top L ->
    stk_shz0 s6a_segs m sp SM_STK -> mapped m (sp - SM_STK) SM_STK ->
    0 < n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c ->
    ret_ok ra -> reg_get regs 1 = ra -> reg_get regs 2 = zw sp -> reg_get regs 4 = zw RATP_A -> reg_get regs 10 = zw n ->
    exists regs' m' F,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Exec.msteps s6a_segs
        (mkst regs (zw (A_STKMALLOC c)) m s6a_rom) (mkst regs' ra m' s6a_rom)
      /\ reg_get regs' 10 = zw F /\ reg_get regs' 2 = zw sp.
Proof.
  intros c H L RNG st LB m regs sp n ra RI RF RS C HP UO SB MI S1 S2 SZ MP N RA R1 R2 R4 R10.
  destruct (H L RNG st LB m regs sp n ra C HP UO SB MI S1 S2 SZ MP N RA R1 R2 R4 R10 RI RF RS)
    as (regs' & m' & F & RUN & A & B & _).
  exists regs', m', F. split; [eapply mstepsF_msteps; exact RUN | split; assumption].
Qed.

End FXG.

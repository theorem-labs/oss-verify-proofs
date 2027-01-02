(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk Arr Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm H_serbytes.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Definition SU_SER : Z := AddrUS.f_dsl_serialize.
Definition SU_SER_RET_BYTES : Z := (addr! (AddrUS.f_dsl_serialize + 0x384)).    

 
Definition dsl_ser_rawz_postSU (x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp lo A : Z) (s : list Z) (bs : list byte) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 : word) (m' : mem),
    ms' = MS (mkR ra (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegsUS)
    /\ munch [(sp - 64, sp); (A, A + 20)] m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m' /\ stk psegsUS m' lo sp
    /\ scells m' A (s ++ map bv_unsigned bs).

Lemma dsl_ser_rawz_specSU : forall (sp lo kind A P n : Z) (s : list Z) (bs : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsUS m -> stk psegsUS m lo sp -> lo + 64 <= sp -> sp mod 16 = 0 -> bv_unsigned x1 mod 2 = 0 ->
  kind = 1 \/ kind = 2 ->
  A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> sp <= A ->
  bytes_at psegsUS m P bs -> 0 < P -> Z.of_nat (length bs) = n -> P + n <= lo ->
  scells m A s ->
  evt psegsUS (dsl_ser_rawz_postSU x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp lo A s bs m)
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 kind) (Z_to_bv 64 P) (Z_to_bv 64 n) (Z_to_bv 64 A)
             x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_SER) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MI ST LO AL RA KR A8 A0 AB ASP PB P0 LEN PLO SC.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB. unfold scells in SC.
  pose proof (munch_refl [(sp - 64, sp); (A, A + 20)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  unfold SU_SER.
   
  zstep. carve_frame 64%nat ST. zstep. zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep. zstep.
  br_f Br. try clear Br.
   
  destruct KR as [-> | ->].
  -  
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep.
    eapply evt_cut.
    { eapply (dsl_ser_bytes_spec A P n s bs _ F fc); [exact A8| exact A0| exact AB| exact PB| exact P0| exact LEN| left; lia| exact MI| exact SC]. }
    intros ms2 PO2. destruct PO2 as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m2 & -> & MU2 & WM2 & MI2 & SC2).
    rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x384))) by (cbn; lia).
    assert (FR2 : rw_cells psegsUS m2 (sp + -64) _) by (eapply rw_cells_transport; [exact FR| exact MU2| exact WM2| cbn; lia]).
    assert (ST2 : stk psegsUS m2 lo (sp + -64)) by (eapply stk_transport_disjoint; [exact ST| exact MU2| exact WM2| cbn; lia]).
    clear FR ST.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR2 ST2 sp. zstep.
    apply evt_done. unfold dsl_ser_rawz_postSU. do 11 eexists.
    split; [reflexivity|].
    split. { eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU2]]. unfold sub_fp. cbn [outside]. intros x (_ & H & _). split; [exact H| exact I]. }
    split; [eapply wmono_trans; [exact WM| exact WM2]|].
    split; [exact MI2|]. split; [exact ST2| exact SC2].
  -  
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep.
    eapply evt_cut.
    { eapply (dsl_ser_bytes_spec A P n s bs _ F fc); [exact A8| exact A0| exact AB| exact PB| exact P0| exact LEN| left; lia| exact MI| exact SC]. }
    intros ms2 PO2. destruct PO2 as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m2 & -> & MU2 & WM2 & MI2 & SC2).
    rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x384))) by (cbn; lia).
    assert (FR2 : rw_cells psegsUS m2 (sp + -64) _) by (eapply rw_cells_transport; [exact FR| exact MU2| exact WM2| cbn; lia]).
    assert (ST2 : stk psegsUS m2 lo (sp + -64)) by (eapply stk_transport_disjoint; [exact ST| exact MU2| exact WM2| cbn; lia]).
    clear FR ST.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR2 ST2 sp. zstep.
    apply evt_done. unfold dsl_ser_rawz_postSU. do 11 eexists.
    split; [reflexivity|].
    split. { eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU2]]. unfold sub_fp. cbn [outside]. intros x (_ & H & _). split; [exact H| exact I]. }
    split; [eapply wmono_trans; [exact WM| exact WM2]|].
    split; [exact MI2|]. split; [exact ST2| exact SC2].
Qed.

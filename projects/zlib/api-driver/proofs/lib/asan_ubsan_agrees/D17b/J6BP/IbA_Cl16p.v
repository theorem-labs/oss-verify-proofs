(* ZIB_P, IbA_Cl16p (mmap-port): the P twin of              (       ): one CODELENS trip over the relation (cl_trip),
   against codelens_body: the decode (IbA_Cl9p.cl_dec_rel), then a literal (IbA_Cl10p.cl_lit_rel) or a repeat
   (IbA_Cl15p / Cl13p / Cl14p's cl_r16_rel / cl_r17_rel / cl_r18_rel). bk_clinv after the trip is g-residue's
   codelens_body_clinv (InfBackTabs). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InfBackClinv
  InfBackTabs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbA_Cl1p IbA_Cl2p IbA_ClMp IbA_Cl9p IbA_Cl10p
  IbA_Cl12p IbA_Cl13p IbA_Cl14p IbA_Cl15p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section ClTrip.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma cl_trip : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    cle v bx I0 R M -> is_have (w_s (b_w bx)) < is_nlen (w_s (b_w bx)) + is_ndist (w_s (b_w bx)) ->
    match codelens_body (b_w bx) with
    | ARun true w' => exists R1 M1 pc1, msteps DPImg.psegs (mkst R (zw cl_H) M s6p_rom) (mkst R1 (zw pc1) M1 s6p_rom)
        /\ ib_mframe v M M1
        /\ pc1 = (if is_have (w_s w') <? is_nlen (w_s w') + is_ndist (w_s w') then cl_H else cl_X)
        /\ cle v (bset_w bx w') I0 R1 M1
    | ARun false w' => exists R1 M1, msteps DPImg.psegs (mkst R (zw cl_H) M s6p_rom) (mkst R1 (zw pcb_disp) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w bx w') I0 M1 /\ IBFIX v R1 /\ IBVARS v w' R1
        /\ getr R1 10 = zw (is_mode (w_s w'))
    | ALeave wl => exists R1 M1, msteps DPImg.psegs (mkst R (zw cl_H) M s6p_rom) (mkst R1 (zw pcb_leave) M1 s6p_rom)
        /\ ib_arm_post v (BOut bool (mkB (set_ret (null_in wl) Z_BUF_ERROR) (b_i bx) (b_o bx))) M R1 M1 pcb_leave
    | ARet _ _ => False
    end.
  Proof.
    intros bx I0 R M HE Hlt.
    pose proof HE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HI & Hm & Hn & Hz).
    pose proof (cl_dec_rel v C bx I0 R M HE Hlt) as D.
    assert (CBe : codelens_body (b_w bx)
                  = abind (DECODE1 (is_lencode (w_s (b_w bx))) (is_lenbits (w_s (b_w bx)))) cl_rest (b_w bx))
      by apply codelens_body_eq.
    rewrite CBe. unfold abind at 1. unfold abind at 1 in CBe.
    revert D CBe. destruct (DECODE1 (is_lencode (w_s (b_w bx))) (is_lenbits (w_s (b_w bx))) (b_w bx))
      as [here wd | wl | rc wd]; intros D CBe; [| | destruct D].
    - destruct D as (R1 & M1 & MS1 & MF1 & HC1).
      pose proof HC1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hm1 & _).
      destruct (Z_lt_le_dec (code_val here) 16) as [Hlit|Hrep].
      + (* a literal length *)
        rewrite (rest_lit here wd Hlit) in CBe |- *.
        pose proof (codelens_body_clinv (b_w bx) (litw here wd) true HI Hlt CBe) as HIl.
        destruct (cl_lit_rel v C (bset_w bx wd) I0 R1 M1 here HC1 Hlit HIl)
          as (R2 & M2 & pc2 & MS2 & MF2 & Epc & HE2).
        exists R2, M2, pc2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
        split; [exact (ib_mframe_trans v _ _ _ MF1 MF2)|].
        split; [exact Epc | exact HE2].
      + (* a repeat *)
        rewrite (rest_rep here wd Hrep) in CBe |- *.
        assert (P : match abind (cl_need here) cl_end wd with
                | ARun true w' => exists R2 M2 pc2,
                    msteps DPImg.psegs (mkst R1 (zw cl_C) M1 s6p_rom) (mkst R2 (zw pc2) M2 s6p_rom)
                    /\ ib_mframe v M1 M2
                    /\ pc2 = (if is_have (w_s w') <? is_nlen (w_s w') + is_ndist (w_s w') then cl_H else cl_X)
                    /\ IBMEM v (bset_w bx w') I0 M2 /\ IBFIX v R2 /\ IBVARS v w' R2
                    /\ getr R2 12 = zw (is_nlen (w_s w'))
                    /\ getr R2 8 = zw (bc_S v + 160)
                    /\ cell DPImg.psegs M2 (bc_sp v - IB_FRAME + 16) 8 AddrP.f_ib_out
                    /\ clcells v (w_s w') M2
                    /\ 0 <= ir_bits (w_r w') < 64 /\ 0 <= ir_hold (w_r w') < 2 ^ ir_bits (w_r w')
                    /\ (forall j, 0 <= j < ir_have (w_r w') ->
                                  0 <= arr_get (ic_input (w_c w')) (ir_next (w_r w') + j) < 256)
                    /\ is_mode (w_s w') = is_mode (w_s wd)
                | ARun false w' => exists R2 M2,
                    msteps DPImg.psegs (mkst R1 (zw cl_C) M1 s6p_rom) (mkst R2 (zw pcb_disp) M2 s6p_rom)
                    /\ ib_mframe v M1 M2 /\ IBMEM v (bset_w bx w') I0 M2 /\ IBFIX v R2 /\ IBVARS v w' R2
                    /\ getr R2 10 = zw (is_mode (w_s w'))
                | ALeave wl => exists R2 M2,
                    msteps DPImg.psegs (mkst R1 (zw cl_C) M1 s6p_rom) (mkst R2 (zw pcb_leave) M2 s6p_rom)
                    /\ ib_arm_post v (BOut bool (mkB (set_ret (null_in wl) Z_BUF_ERROR) (b_i bx) (b_o bx))) M1 R2 M2
                         pcb_leave
                | ARet _ _ => False
                end).
        { destruct (Z.eq_dec (code_val here) 16) as [E16|N16].
          - exact (cl_r16_rel v C (bset_w bx wd) I0 R1 M1 here HC1 E16).
          - destruct (Z.eq_dec (code_val here) 17) as [E17|N17].
            + exact (cl_r17_rel v C (bset_w bx wd) I0 R1 M1 here HC1 E17).
            + exact (cl_r18_rel v C (bset_w bx wd) I0 R1 M1 here HC1 ltac:(lia)). }
        revert P CBe. destruct (abind (cl_need here) cl_end wd) as [[|] w' | wl | rc w']; intros P CBe;
          [| | | destruct P].
        * destruct P as (R2 & M2 & pc2 & MS2 & MF2 & Epc & HM2 & HF2 & HV2 & G12 & G25 & C02 & CC2 & Hb2 & Hh2 & Hin2
                         & Em2).
          pose proof (codelens_body_clinv (b_w bx) w' true HI Hlt CBe) as HI2.
          exists R2, M2, pc2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
          split; [exact (ib_mframe_trans v _ _ _ MF1 MF2)|]. split; [exact Epc|].
          unfold cle. cbn [b_w bset_w b_i b_o].
          split; [exact HM2|]. split; [exact HF2|]. split; [exact HV2|]. split; [exact G25|]. split; [exact C02|].
          split; [exact Hb2|]. split; [exact Hh2|].
          split; [exact Hin2|]. split; [exact G12|]. split; [exact CC2|]. split; [exact HI2|].
          split; [rewrite Em2; exact Hm1|]. split; [exact Hn | exact Hz].
        * destruct P as (R2 & M2 & MS2 & MF2 & Rest). exists R2, M2.
          split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
          split; [exact (ib_mframe_trans v _ _ _ MF1 MF2) | exact Rest].
        * destruct P as (R2 & M2 & MS2 & POST). exists R2, M2.
          split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
          unfold ib_arm_post in POST |- *. destruct POST as (MF2 & POST).
          split; [exact (ib_mframe_trans v _ _ _ MF1 MF2) | exact POST].
    - (* the decode asked in(): nothing left *)
      exact D.
  Qed.
End ClTrip.

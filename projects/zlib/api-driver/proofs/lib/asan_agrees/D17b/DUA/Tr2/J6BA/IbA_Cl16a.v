(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                 one CODELENS trip over the relation
   (cl_trip), against codelens_body: the decode (IbA_Cl9a.cl_dec_rel), then a literal (IbA_Cl10a.cl_lit_rel) or a
   repeat (IbA_Cl15a / Cl13a / Cl14a's cl_r16_rel / cl_r17_rel / cl_r18_rel), then the loop's check (cl_check, on
   IbA_Cl2a's cl_jloop / cl_jend) to the loop head or the end. bk_clinv after the trip is g-residue's
   codelens_body_clinv (InfBackTabs).
   zlib 1.4 (                       ): cle / clc / clk on IBVARS3, s4 = nlen's shadow address, s10 = ZP; the check
   (+0x11dc) reads have / nlen / ndist through frames 384 / 232 / 224; cl_trip's BAD end also states left's cell 392. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a IbA_TabFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage InflateFast InflateArms InfBack InflateGarbBase InflateInv InflateInvTab InflateInvDec InfBackClinv InfBackTabs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbA_Sto6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbPull6a IbIn6a IbA_Tab0a IbA_Tab1a IbA_Tab3a IbA_Tab6a IbA_Tab8a IbA_Tab9a IbA_Tab11a IbA_Tab12a IbA_Tab13a IbA_Tab16a IbA_Cl1a IbA_Cl1b IbA_Cl2a IbA_ClMa IbA_Cl9a IbA_Cl10a IbA_Cl11a IbA_Cl12a IbA_Cl13a IbA_Cl14a IbA_Cl15a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section ClTrip.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Variable HP : (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall M M', HP M -> ib_mframe v M M' -> HP M'.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).
  Local Abbreviation CP := (bc_CP v).

  (** the loop's check (cl_J): the head while have < nlen + ndist, else the end *)
  Lemma cl_check : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    cle v HP bx I0 R M -> getr R 24 = zw (S + 1384) ->
    exists R1 pc1, mstepsF s6a_segs RNG (mkst R (zw cl_J) M s6a_rom) (mkst R1 (zw pc1) M s6a_rom)
      /\ pc1 = (if is_have (w_s (b_w bx)) <? is_nlen (w_s (b_w bx)) + is_ndist (w_s (b_w bx)) then tab_L else cl_E)
      /\ cle v HP bx I0 R1 M /\ getr R1 24 = zw (S + 1384).
  Proof.
    fp_ctx v C RNG FP.
    intros bx I0 R M HE G24.
    pose proof HE as (HM & HPM & HF & HV & TK & T2 & TC & G20 & G26 & C104 & C120 & C144 & Hnx & HI & Hm & Hn & Hz).
    clA_ctx v C HM.
    assert (C216 : cell s6a_segs M (FA + 224) 8 (S + 152)) by tb_fs.
    assert (C232 : cell s6a_segs M (FA + 232) 8 (S + 148)) by tb_fs.
    assert (C384 : cell s6a_segs M (FA + 384) 8 (S + 156)) by tb_fs.
    assert (C360 : cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8))) by tb_fs.
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F22).
    pose proof TK as (T22 & CL & (T32 & T88 & T240) & Hlf & CPt & Hb & Hh & Hin).
    pose proof TC as (A128 & A132 & A136 & A140).
    pose proof HI as (Hnl & Hnd & Hhv & _).
    assert (HFA : 0 < FA < 2 ^ 59) by lia. assert (HS : 0 < S < 2 ^ 47) by lia.
    assert (HFN : 472 <= bc_sp v - FA) by lia.
    assert (Kc : forall R1, (forall q, reg_in q [10; 11; 12]%bv = false -> getr R1 q = getr R q) -> cle v HP bx I0 R1 M).
    { intros R1 K. unfold cle.
      split; [exact HM|]. split; [exact HPM|]. split; [unfold IBFIX; clA_keepr; exact HF|].
      split; [unfold IBVARS3; clA_keepr; exact HV|]. split; [unfold tkeep; cbv zeta; clA_keepr; exact TK|].
      split; [exact T2|]. split; [exact TC|]. split; [clA_keepr; exact G20|]. split; [clA_keepr; exact G26|].
      auto 10. }
    destruct (Z_lt_le_dec (is_have (w_s (b_w bx))) (is_nlen (w_s (b_w bx)) + is_ndist (w_s (b_w bx)))) as [Lt|Ge].
    - pose proof (cl_jloop M R FA S (is_have (w_s (b_w bx))) (is_nlen (w_s (b_w bx))) (is_ndist (w_s (b_w bx)))) as W.
      clA_feed W. destruct W as (R1 & MS & FR1).
      exists R1, tab_L. split; [exact MS|]. split; [rewrite (proj2 (Z.ltb_lt _ _) Lt); reflexivity|].
      split; [exact (Kc R1 FR1) | rewrite FR1 by reflexivity; exact G24].
    - pose proof (cl_jend M R FA S (is_have (w_s (b_w bx))) (is_nlen (w_s (b_w bx))) (is_ndist (w_s (b_w bx)))) as W.
      clA_feed W. destruct W as (R1 & MS & FR1).
      exists R1, cl_E. split; [exact MS|]. split; [rewrite (proj2 (Z.ltb_ge _ _) Ge); reflexivity|].
      split; [exact (Kc R1 FR1) | rewrite FR1 by reflexivity; exact G24].
  Qed.

  Lemma cl_trip : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    cle v HP bx I0 R M -> is_have (w_s (b_w bx)) < is_nlen (w_s (b_w bx)) + is_ndist (w_s (b_w bx)) ->
    match codelens_body (b_w bx) with
    | ARun true w' => exists R1 M1 pc1, mstepsF s6a_segs RNG (mkst R (zw tab_L) M s6a_rom) (mkst R1 (zw pc1) M1 s6a_rom)
        /\ ib_mframe v M M1
        /\ pc1 = (if is_have (w_s w') <? is_nlen (w_s w') + is_ndist (w_s w') then tab_L else cl_E)
        /\ cle v HP (bset_w bx w') I0 R1 M1 /\ getr R1 24 = zw (S + 1384)
    | ARun false w' => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_L) M s6a_rom) (mkst R1 (zw pcb_disp) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w bx w') I0 M1 /\ HP M1 /\ IBHEAD v w' R1 /\ IBVARS v w' R1
        /\ cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r w'))
    | ALeave wl => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_L) M s6a_rom) (mkst R1 (zw pcb_leave) M1 s6a_rom)
        /\ leave_postS v (mkB (set_ret (null_in wl) Z_BUF_ERROR) (b_i bx) (b_o bx)) M R1 M1
    | ARet _ _ => False
    end.
  Proof.
    fp_ctx v C RNG FP.
    intros bx I0 R M HE Hlt.
    pose proof HE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hnx & HI & Hm & Hn & Hz).
    pose proof (cl_dec_rel v C RNG FP HP HP_mf bx I0 R M HE Hlt) as D.
    assert (CBe : codelens_body (b_w bx)
                  = abind (DECODE1 (is_lencode (w_s (b_w bx))) (is_lenbits (w_s (b_w bx)))) cl_rest (b_w bx))
      by apply codelens_body_eq.
    rewrite CBe. unfold abind at 1. unfold abind at 1 in CBe.
    revert D CBe. destruct (DECODE1 (is_lencode (w_s (b_w bx))) (is_lenbits (w_s (b_w bx))) (b_w bx))
      as [here wd | wl | rc wd]; intros D CBe; [| | destruct D].
    - destruct D as (R1 & M1 & MS1 & MF1 & HC1).
      pose proof HC1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hnx1 & _ & Hm1 & _).
      rewrite b_w_bset in Hnx1, Hm1.
      destruct (Z_lt_le_dec (code_val here) 16) as [Hlit|Hrep].
      + (* a literal length *)
        rewrite (rest_lit here wd Hlit) in CBe |- *.
        pose proof (codelens_body_clinv (b_w bx) (litw here wd) true HI Hlt CBe) as HIl.
        destruct (cl_lit_rel v C RNG FP HP HP_mf (bset_w bx wd) I0 R1 M1 here HC1 Hlit ltac:(rewrite b_w_bset; exact HIl))
          as (R2 & M2 & MS2 & MF2 & HE2 & G24).
        rewrite b_w_bset, bset_w_twice in HE2.
        destruct (cl_check (bset_w bx (litw here wd)) I0 R2 M2 HE2 G24) as (R3 & pc3 & MS3 & Epc & HE3 & G24').
        exists R3, M2, pc3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
        split; [exact (ib_mframe_trans v _ _ _ MF1 MF2)|].
        split; [rewrite b_w_bset in Epc; exact Epc | split; [exact HE3 | exact G24']].
      + (* a repeat *)
        rewrite (rest_rep here wd Hrep) in CBe |- *.
        assert (P : rep_post v RNG HP (bset_w bx wd) I0 R1 M1 cl_C (abind (cl_need here) cl_end wd)).
        { destruct (Z.eq_dec (code_val here) 16) as [E16|N16].
          - pose proof (cl_r16_rel v C RNG FP HP HP_mf (bset_w bx wd) I0 R1 M1 here HC1 E16) as Q.
            rewrite b_w_bset in Q. exact Q.
          - destruct (Z.eq_dec (code_val here) 17) as [E17|N17].
            + pose proof (cl_r17_rel v C RNG FP HP HP_mf (bset_w bx wd) I0 R1 M1 here HC1 E17) as Q.
              rewrite b_w_bset in Q. exact Q.
            + pose proof (cl_r18_rel v C RNG FP HP HP_mf (bset_w bx wd) I0 R1 M1 here HC1 ltac:(lia)) as Q.
              rewrite b_w_bset in Q. exact Q. }
        unfold rep_post in P.
        revert P CBe. destruct (abind (cl_need here) cl_end wd) as [[|] w' | wl | rc w']; intros P CBe;
          [| | | destruct P].
        * destruct P as (R2 & M2 & MS2 & MF2 & HM2 & HP2 & HK2 & TC2 & Ec & Em & El & En & Enl & End).
          rewrite bset_w_twice in HM2. rewrite b_w_bset in Ec, Em, El, En, Enl, End.
          pose proof (codelens_body_clinv (b_w bx) w' true HI Hlt CBe) as HI2.
          destruct HK2 as (HF2 & HV2 & TK2 & T22 & G20 & G26 & G24 & C104 & C120 & C144).
          assert (HE2 : cle v HP (bset_w bx w') I0 R2 M2).
          { unfold cle. rewrite b_w_bset.
            split; [exact HM2|]. split; [exact HP2|]. split; [exact HF2|]. split; [exact HV2|]. split; [exact TK2|].
            split; [exact T22|]. split; [exact TC2|]. split; [exact G20|]. split; [exact G26|].
            split; [exact C104|]. split; [exact C120|]. split; [exact C144|].
            split; [rewrite En; exact Hnx1|]. split; [exact HI2|]. split; [rewrite Em; exact Hm1|].
            split; [exact Hn | exact Hz]. }
          destruct (cl_check (bset_w bx w') I0 R2 M2 HE2 G24) as (R3 & pc3 & MS3 & Epc & HE3 & G24').
          exists R3, M2, pc3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
          split; [exact (ib_mframe_trans v _ _ _ MF1 MF2)|].
          split; [rewrite b_w_bset in Epc; exact Epc | split; [exact HE3 | exact G24']].
        * destruct P as (R2 & M2 & MS2 & MF2 & HM2 & Rest). rewrite bset_w_twice in HM2. exists R2, M2.
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
          split; [exact (ib_mframe_trans v _ _ _ MF1 MF2) | split; [exact HM2 | exact Rest]].
        * destruct P as (R2 & M2 & MS2 & POST). exists R2, M2.
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
          unfold leave_postS in POST |- *. destruct POST as (MF2 & POST).
          split; [exact (ib_mframe_trans v _ _ _ MF1 MF2) | exact POST].
    - (* the decode asked in(): nothing left *)
      exact D.
  Qed.
End ClTrip.
End FXG.

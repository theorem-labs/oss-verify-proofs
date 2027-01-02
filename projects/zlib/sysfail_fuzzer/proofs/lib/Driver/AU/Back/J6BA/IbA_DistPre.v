(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase InflateInv InflateInvTab.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbWin6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbFscr6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Definition llD_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_disp] [].
Definition ls_E : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateBack + 0x1b10)).
Definition lsE_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [ls_E] [].
Definition dist_S : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateBack + 0x1d60)).
Lemma pull1a_hold40 : forall w, 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w) < 2 ^ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w) -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w) <= 40 ->
  0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_c w)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w)) < 256 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbMem6a.pull1 w)) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_c w)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w)) * 2 ^ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w).
Proof.
  intros w Hh Hb Hby. unfold pull1. cbn [w_r wset_r ir_hold]. unfold shl64. rewrite Z.shiftl_mul_pow2 by lia.
  assert (P : 2 ^ ir_bits (w_r w) <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  rewrite (wrap64_id (_ * _)) by nia. apply wrap64_id. nia.
Qed.
Lemma pull1a_lt40 : forall h bi y, 0 <= h < 2 ^ bi -> 0 <= bi -> 0 <= y < 256 -> 0 <= h + y * 2 ^ bi < 2 ^ (bi + 8).
Proof.
  intros h bi y Hh Hb Hby. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
  assert (0 < 2 ^ bi) by (apply Z.pow_pos_nonneg; lia). nia.
Qed.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section InBuf.
  Variable v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbFp6a.IBFP v RNG.
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_NF v).
  Lemma ib_inbuf : forall (b : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibst) (I0 : Z) (M : word -> option byte),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBMEM v b I0 M -> 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) ->
    exists P L, 0 <= P /\ 0 < L /\ P + L <= 2 ^ 47 /\ P <= I0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))
      /\ I0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) <= P + L
      /\ (P + L <= NF + 32 \/ NF + 40 <= P)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng P L /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M P L /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P L
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).
  Proof using C FP.
    intros b I0 M HM Hh.
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & CN4).
    pose proof (bx_am v C) as (_ & _ & _ & _ & _ & _ & _ & Am_I & Am_n & _).
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & Zi & Zn & _).
    pose proof (bm_inrng _ _ _ _ HM) as (Hh0 & [Hr | [Hr | Hr]]); [lia | |].
    - exists (bc_NIN v), (bc_NN v).
      assert (HN : 0 < bc_NN v) by lia.
      assert (D : forall x, bc_NIN v <= x < bc_NIN v + bc_NN v -> ~ (NF <= x < NF + IB_NFR))
        by (intros x Hx; exact (proj2 (proj2 (bx_d_sN v C x Hx)))).
      pose proof (ptw_iv (bc_NIN v) (bc_NN v) NF IB_NFR ltac:(lia) ltac:(unfold IB_NFR; lia) D) as DD.
      unfold IB_NFR in DD.
      split; [lia|]. split; [lia|]. split; [unfold amem_rng, SHB, HIGHMEM_LO in Am_n; lia|].
      split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Am_n|]. split; [exact (Zn HN)|].
      split; [exact (fp_nin v RNG FP HN) | exact (fp_shNIN v RNG FP HN)].
    - exists (bc_INP v), (bc_INN v).
      assert (HN : 0 < bc_INN v) by lia.
      assert (D : forall x, bc_INP v <= x < bc_INP v + bc_INN v -> ~ (NF <= x < NF + IB_NFR))
        by (intros x Hx; exact (proj2 (proj2 (bx_d_sI v C x Hx)))).
      pose proof (ptw_iv (bc_INP v) (bc_INN v) NF IB_NFR ltac:(lia) ltac:(unfold IB_NFR; lia) D) as DD.
      unfold IB_NFR in DD.
      split; [lia|]. split; [lia|]. split; [unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia|].
      split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Am_I|]. split; [exact (Zi HN)|].
      split; [exact (fp_inp v RNG FP HN) | exact (fp_shINP v RNG FP HN)].
  Qed.
End InBuf.
Section ExtSt.
  Variable v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibctx v.
  Local Abbreviation S := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_S v).
  Local Ltac zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia.
  Lemma ibmem_extst : forall (b : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibst) (w' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iw) (I0 : Z) (M : word -> option byte) (x : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBMEM v b I0 M -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_extra (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) x ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w') = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w') = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w') = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_c w') = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.bset_w b w') I0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 116)) (Z_to_le_bytes 4 x)).
  Proof using C.
    intros b w' I0 M x HM Ews Ep En Eh Ei.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    set (M' := wbytes M (zw (S + 116)) (Z_to_le_bytes 4 x)).
    assert (HA : agree_out [(S + 116, 4)] M M').
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
      intros y Hy. cbn [in_franges]. rewrite length_Z_to_le_bytes in Hy. cbn in Hy. lia. }
    apply (ibmem_sstore v b w' I0 M M' C HM (fun y Hy => wbytes_grows _ _ _ y Hy)).
    - intros y Hy _. apply HA. cbn [in_franges]. lia.
    - rewrite Ews. apply (sf_gen v C (w_s (b_w b)) _ M M' _ (ibmem_sf v b I0 M HM) HA); try reflexivity.
      + intros a n H y Hy Hin. cbn [in_franges] in Hin. lia.
      + cbn [iset_extra is_window]. pose proof (bm_win _ _ _ _ HM) as Wc. pose proof (bx_d_SW v C).
        eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Wc].
        intros y Hy Hin. cbn [in_franges] in Hin. lia.
    - destruct (bm_zs _ _ _ _ HM) as ((ma & Cm) & _). exists ma. pose proof (bx_d_ZS v C).
      eapply cell_agree_out; [exact HA | | lia | zl | exact Cm].
      intros y Hy Hin. cbn [in_franges] in Hin. lia.
    - exact Ep.
    - exact En.
    - exact Eh.
    - exact Ei.
  Qed.
End ExtSt.
Section LeavePost.
  Variable v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibcv.
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_sp v)).
  Definition lxA_leave_post (b : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibst) (w1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iw) (M : word -> option byte) (R1 : bvmap 5 word)
             (M1 : word -> option byte) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ib_mframe v M M1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.mkB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.set_ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.null_in w1) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_BUF_ERROR) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_i b) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_o b)) 0 M1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBFIX v R1
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBVARSL v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.set_ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.null_in w1) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_BUF_ERROR) R1
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M1 (FA + 376) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.set_ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.null_in w1) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_BUF_ERROR)))
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R1 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.set_ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.null_in w1) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_BUF_ERROR)))
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R1 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.set_ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.null_in w1) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_BUF_ERROR)) =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_STREAM_END then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_BUF_ERROR
                        else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.set_ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.null_in w1) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_BUF_ERROR))).
End LeavePost.
End FXG.

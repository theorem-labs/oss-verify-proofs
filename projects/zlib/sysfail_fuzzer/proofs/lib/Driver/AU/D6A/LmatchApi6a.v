(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateLz LmatchModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import RtCellsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition A6A_LONGEST_MATCH : Z := AddrAUS.f_longest_match.


Definition LM_FRAME6a : Z := 160.
 
Definition LM_CLOB6a : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.



Definition longest_match_run6aF : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (m0 : word -> option byte) (S sp : Z) (p : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.ds_ptrs) (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) (ra : word)
         (regs : bvmap 5 word) (cur : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Hoare.ret_ok ra ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_scalars m0 S p ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_windowA m0 p ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_prevA m0 p ds ->
    (forall i, 0 <= i < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds) -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds) i < 256) ->
    (forall i, 0 <= i < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds) -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds) i < 65536) ->
    0 <= S /\ S + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_SIZE <= 2 ^ 63 ->
    0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds) <= 2 ^ 63 ->
    0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p + 2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds) <= 2 ^ 63 ->
    S mod 8 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p mod 2 = 0 ->
    (sp <= S \/ S + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_SIZE <= sp - LM_FRAME6a) ->
    (sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds) <= sp - LM_FRAME6a) ->
    (sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p + 2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds) <= sp - LM_FRAME6a) ->
    (S + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_SIZE <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds) <= S) ->
    (S + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_SIZE <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p + 2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds) <= S) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m0 (sp - LM_FRAME6a) LM_FRAME6a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m0 S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_SIZE ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strstart ds /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strstart ds + 258 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds) <= 2 ^ 31 ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_mask ds < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds) <= 2 ^ 31 ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev_length ds <= 258 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_nice_match ds <= 258 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_lookahead ds < 2 ^ 31 ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_good_match ds < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_max_chain_length ds < 2 ^ 31 -> 262 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_size ds < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m0 S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_SIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p) (2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_SIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p) (2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= sp - LM_FRAME6a -> sp <= 2 ^ 47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 1 = ra -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw cur ->
    1 <= cur < 2 ^ 31 -> Forall (fun c => 0 <= c < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strstart ds) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.lm_visited ds cur) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (sp - LM_FRAME6a) LM_FRAME6a ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_SIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of S) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_SIZE)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p)) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_window ds)))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p) (2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p)) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p) (2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_prev ds)))) ->
    exists R m',
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw A6A_LONGEST_MATCH) m0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ra m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateLz.longest_match ds cur))
      /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r LM_CLOB6a = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_scalars m' S p (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateLz.longest_match ds cur))
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(sp - LM_FRAME6a, LM_FRAME6a); (S + 176, 4)] m0 m'
      /\ (forall x, m0 x <> None -> m' x <> None).

End FXG.

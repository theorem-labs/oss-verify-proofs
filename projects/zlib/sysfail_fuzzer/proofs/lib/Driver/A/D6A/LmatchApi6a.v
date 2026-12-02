(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateLz LmatchModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import RtCellsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition A6A_LONGEST_MATCH : Z := AddrAS.f_longest_match.
Definition LM_FRAME6a : Z := 144.

Definition LM_CLOB6a : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

Definition longest_match_run6aF : Prop :=
  forall (RNG : footprint) (mem : word -> option byte) (S sp : Z) (p : ds_ptrs) (ds : deflate_state) (ra : word)
         (regs : bvmap 5 word) (cur : Z),
    ret_ok ra ->
    ds6a_scalars mem S p ds -> ds6a_windowA mem p ds -> ds6a_prevA mem p ds ->
    (forall i, 0 <= i < arr_len (ds_window ds) -> 0 <= arr_get (ds_window ds) i < 256) ->
    (forall i, 0 <= i < arr_len (ds_prev ds) -> 0 <= arr_get (ds_prev ds) i < 65536) ->
    0 <= S /\ S + ds6a_SIZE <= 2 ^ 63 ->
    0 < p_window p /\ p_window p + arr_len (ds_window ds) <= 2 ^ 63 ->
    0 < p_prev p /\ p_prev p + 2 * arr_len (ds_prev ds) <= 2 ^ 63 ->
    S mod 8 = 0 -> p_prev p mod 2 = 0 ->
    (sp <= S \/ S + ds6a_SIZE <= sp - LM_FRAME6a) ->
    (sp <= p_window p \/ p_window p + arr_len (ds_window ds) <= sp - LM_FRAME6a) ->
    (sp <= p_prev p \/ p_prev p + 2 * arr_len (ds_prev ds) <= sp - LM_FRAME6a) ->
    (S + ds6a_SIZE <= p_window p \/ p_window p + arr_len (ds_window ds) <= S) ->
    (S + ds6a_SIZE <= p_prev p \/ p_prev p + 2 * arr_len (ds_prev ds) <= S) ->
    mapped mem (sp - LM_FRAME6a) LM_FRAME6a -> mapped mem S ds6a_SIZE ->
    0 <= ds_strstart ds /\ ds_strstart ds + 258 < arr_len (ds_window ds) /\ arr_len (ds_window ds) <= 2 ^ 31 ->
    0 <= ds_w_mask ds < arr_len (ds_prev ds) /\ arr_len (ds_prev ds) <= 2 ^ 31 ->
    0 <= ds_prev_length ds <= 258 -> 0 <= ds_nice_match ds <= 258 -> 0 <= ds_lookahead ds < 2 ^ 31 ->
    0 <= ds_good_match ds < 2 ^ 31 -> 0 <= ds_max_chain_length ds < 2 ^ 31 -> 262 <= ds_w_size ds < 2 ^ 31 ->
    rt_cellsA mem ->
    shz0 s6a_segs mem S ds6a_SIZE -> shz0 s6a_segs mem (p_window p) (arr_len (ds_window ds)) ->
    shz0 s6a_segs mem (p_prev p) (2 * arr_len (ds_prev ds)) ->
    amem_rng S ds6a_SIZE -> amem_rng (p_window p) (arr_len (ds_window ds)) ->
    amem_rng (p_prev p) (2 * arr_len (ds_prev ds)) ->
    HIGHMEM_LO <= sp - LM_FRAME6a -> sp <= 2 ^ 47 ->
    getr regs 1 = ra -> getr regs 2 = zw sp -> getr regs 10 = zw S -> getr regs 11 = zw cur ->
    1 <= cur < 2 ^ 31 -> Forall (fun c => 0 <= c < ds_strstart ds) (lm_visited ds cur) ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rng RNG (sp - LM_FRAME6a) LM_FRAME6a ->
    rng RNG S ds6a_SIZE -> rng RNG (shadow_of S) (Z.of_nat (nshz S ds6a_SIZE)) ->
    rng RNG (p_window p) (arr_len (ds_window ds)) ->
    rng RNG (shadow_of (p_window p)) (Z.of_nat (nshz (p_window p) (arr_len (ds_window ds)))) ->
    rng RNG (p_prev p) (2 * arr_len (ds_prev ds)) ->
    rng RNG (shadow_of (p_prev p)) (Z.of_nat (nshz (p_prev p) (2 * arr_len (ds_prev ds)))) ->
    exists R m',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_LONGEST_MATCH) mem s6a_rom) (mkst R ra m' s6a_rom)
      /\ getr R 10 = zw (snd (longest_match ds cur))
      /\ (forall r : reg, reg_in r LM_CLOB6a = false -> getr R r = getr regs r)
      /\ ds6a_scalars m' S p (fst (longest_match ds cur))
      /\ agree_out [(sp - LM_FRAME6a, LM_FRAME6a); (S + 176, 4)] mem m'
      /\ (forall x, mem x <> None -> m' x <> None).

End FXG.

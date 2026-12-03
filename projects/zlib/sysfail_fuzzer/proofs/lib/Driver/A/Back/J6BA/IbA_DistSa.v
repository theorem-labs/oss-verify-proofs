(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require IbA_DistSp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA Require Import IbCtx6a IbA_Sto6a IbA_DistFar1a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section Stmt.
  Variable v : ibcv.
  Local Abbreviation S := (bc_S v). Local Abbreviation CP := (bc_CP v). Local Abbreviation FA := (fa_of (bc_sp v)).
  Record dist_factsA (b : ibst) : Prop := DFA {
    dfa_in_b : forall j, 0 <= j < ir_have (w_r (b_w b)) ->
              0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256;
    dfa_hold : 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b));
    dfa_bits : 0 <= ir_bits (w_r (b_w b)) < 64;
    dfa_win_len : arr_len (is_window (w_s (b_w b))) = bc_WN v;
    dfa_win_b : forall i, 0 <= i < bc_WN v -> 0 <= arr_get (is_window (w_s (b_w b))) i < 256;
    dfa_put : 0 <= ir_put (w_r (b_w b));
    dfa_left : 0 <= ir_left (w_r (b_w b));
    dfa_put_left : ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) = is_wsize (w_s (b_w b));
    dfa_wsize : 0 < is_wsize (w_s (b_w b)) <= 32768 /\ is_wsize (w_s (b_w b)) <= bc_WN v;
    dfa_whave : 0 <= is_whave (w_s (b_w b)) <= is_wsize (w_s (b_w b));
    dfa_in_nil : snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in (b_i b)) = [];
    dfa_in_len : zlength (snd (b_i b)) < 2 ^ 31;
    dfa_out : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_total (b_o b) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.IB_OUT_MAX /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_calls (b_o b) < 2 ^ 62
             /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_h (b_o b) < 2 ^ 64;
    dfa_calls : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_calls (b_o b) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_total (b_o b) }.
  Record dkc_pre (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop := DKCP {
    dkc_mem : IBMEM v b I0 M;
    dkc_fix : IBFIX v R;
    dkc_cp : getr R 26 = zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.f_ib_in;
    dkc_vars : IBVARS3S (b_w b) R;
    dkc_left : getr R 19 = zw (ir_left (w_r (b_w b)));
    dkc_mode : is_mode (w_s (b_w b)) = LEN;
    dkc_lenc : cell s6a_segs M (S + 108) 4 (is_length (w_s (b_w b)));
    dkc_offc : cell s6a_segs M (S + 112) 4 (is_offset (w_s (b_w b)));
    dkc_f336 : cell s6a_segs M (FA + 336) 8 ((S + 112) / 2 ^ 3 + 2147450880);
    dkc_s4 : getr R 20 = zw ((S + 108) / 2 ^ 3 + 2147450880);
    dkc_f296 : cell s6a_segs M (FA + 296) 8 (bc_W v + ir_put (w_r (b_w b)));
    dkc_len : 3 <= is_length (w_s (b_w b)) <= 258;
    dkc_off : 1 <= is_offset (w_s (b_w b));
    dkc_far : is_offset (w_s (b_w b))
              <= is_wsize (w_s (b_w b))
                 - (if is_whave (w_s (b_w b)) <? is_wsize (w_s (b_w b)) then ir_left (w_r (b_w b)) else 0);
    dkc_facts : dist_factsA b }.
  Definition dcopy_arm_stmtA (RNG : footprint) : Prop :=
    forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    dkc_pre b I0 R M ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw dist_M) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ ib_arm_post v (IbA_DistSp.dcopy_k b) M R' M' pc'.
End Stmt.
End FXG.

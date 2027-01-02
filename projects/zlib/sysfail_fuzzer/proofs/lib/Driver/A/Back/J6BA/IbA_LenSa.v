(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase InflateInv InflateInvTab.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbA_LenSym0p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA Require Import IbCtx6a IbA_Sto6a IbA_DistPre IbA_LenSym2a IbA_DistFar1a IbA_DistSa.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section Stmt.
  Variable v : ibcv.
  Local Abbreviation S := (bc_S v). Local Abbreviation FA := (fa_of (bc_sp v)).
  Record len_slow_factsA (b : ibst) (lext dext : Z) : Prop := LSFA {
    lsa_in_b : forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256;
    lsa_hold : 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b));
    lsa_bits : 0 <= ir_bits (w_r (b_w b)) < 64;
    lsa_win_len : arr_len (is_window (w_s (b_w b))) = bc_WN v;
    lsa_win_b : forall i, 0 <= i < bc_WN v -> 0 <= arr_get (is_window (w_s (b_w b))) i < 256;
    lsa_put : 0 <= ir_put (w_r (b_w b));
    lsa_left : 0 <= ir_left (w_r (b_w b));
    lsa_put_left : ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) = is_wsize (w_s (b_w b));
    lsa_wsize : 0 < is_wsize (w_s (b_w b)) <= 32768 /\ is_wsize (w_s (b_w b)) <= bc_WN v;
    lsa_whave : 0 <= is_whave (w_s (b_w b)) <= is_wsize (w_s (b_w b));
    lsa_lc : match is_lencode (w_s (b_w b)) with CDyn ofs => 0 <= ofs <= 1444 | _ => True end;
    lsa_dc : match is_distcode (w_s (b_w b)) with CDyn ofs => 0 <= ofs <= 1444 | _ => True end;
    lsa_ltab : tab_ok LENS (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))) (is_lenbits (w_s (b_w b))) lext
               = true;
    lsa_lext : lext <= cext (is_lencode (w_s (b_w b)));
    lsa_dtab : tab_ok DISTS (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))) (is_distbits (w_s (b_w b)))
                 dext = true;
    lsa_dext : dext <= cext (is_distcode (w_s (b_w b)));
    lsa_in_nil : snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in (b_i b)) = [];
    lsa_in_len : zlength (snd (b_i b)) < 2 ^ 31;
    lsa_out : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_total (b_o b) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.IB_OUT_MAX /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_calls (b_o b) < 2 ^ 62
              /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_h (b_o b) < 2 ^ 64;
    lsa_calls : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_calls (b_o b) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_total (b_o b) }.
  Definition dist_entryA (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here dext : Z) : Prop :=
    IBMEM v b I0 M /\ IBFIXL v R /\ IBVARS3S (b_w b) R /\ is_mode (w_s (b_w b)) = LEN
    /\ getr R 26 = zw (code_val here) /\ getr R 10 = zw (code_op here) /\ getr R 19 = zw (ir_left (w_r (b_w b)))
    /\ getr R 20 = zw ((S + 108) / 2 ^ 3 + 2147450880)
    /\ term_ok LENS 15 here = true /\ is_linkop (code_op here) = false
    /\ code_op here <> 0 /\ Z.land (code_op here) 32 = 0 /\ Z.land (code_op here) 64 = 0
    /\ is_length (w_s (b_w b)) = code_val here /\ cell s6a_segs M (S + 108) 4 (code_val here)
    /\ cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) /\ cell s6a_segs M (FA + 240) 8 (Z.shiftr (S + 108) 3)
    /\ cell s6a_segs M (FA + 296) 8 (bc_W v + ir_put (w_r (b_w b)))
    /\ tab_ok DISTS (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))) (is_distbits (w_s (b_w b))) dext = true
    /\ dext <= cext (is_distcode (w_s (b_w b)))
    /\ match is_distcode (w_s (b_w b)) with CDyn ofs => 0 <= ofs <= 1444 | _ => True end
    /\ dist_factsA v b.
  Definition dist_arm_stmtA (RNG : footprint) : Prop :=
    forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here dext : Z),
    dist_entryA b I0 R M here dext ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw ls_E) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ match lift OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in (back_dist_am (code_op here)) b with
         | BOk _ true b' => pc' = dist_M /\ ib_mframe v M M' /\ exists I0', dkc_pre v b' I0' R' M'
         | BOk _ false b' => ib_arm_post v (BOk unit tt b') M R' M' pc'
         | BOut _ b' => ib_arm_post v (BOut unit b') M R' M' pc'
         end.
End Stmt.
End FXG.

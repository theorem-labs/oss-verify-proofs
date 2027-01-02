(* ZIB_A, arm group LEN (g-residue,           ): the statements of LEN's slow arm and of its distance half on the dsl
   ASan image, in the footprint form (the twins of J6BP/IbA_Lenp's len_slow_facts and J6BP/IbA_DistSp's dist_entry /
   dist_arm_stmt). On ASan the distance half starts at the symbol's end ls_E itself (a length code: the extra bits,
   IbA_LenExt1a.lx_entry, then the distance decode): its premises are IbA_LenSym7a's lsE_post on a length code. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase InflateInv InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbA_Sto6a IbA_DistPre IbA_LenSym2a IbA_DistFar1a IbA_DistSa.
(*          (lead's GLOBAL REDEFINITIONS ruling, class-B step): this text's own flag, the value it inherited *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Stmt.
  Variable v : ibcv.
  Local Abbreviation S := (bc_S v). Local Abbreviation FA := (fa_of (bc_sp v)).

  (** what LEN's slow arm needs beyond IBMEM / IBARM / IBVARS, mode = LEN and frame 400's left (J6BP/IbA_Lenp's
      len_slow_facts over the ASan context, word for word) *)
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
    lsa_in_nil : snd (ZArmsGen.ib_in (b_i b)) = [];
    lsa_in_len : zlength (snd (b_i b)) < 2 ^ 31;
    lsa_out : 0 <= ZArmsGen.ibo_total (b_o b) <= DslZlib.IB_OUT_MAX /\ 0 <= ZArmsGen.ibo_calls (b_o b) < 2 ^ 62
              /\ 0 <= ZArmsGen.ibo_h (b_o b) < 2 ^ 64;
    lsa_calls : ZArmsGen.ibo_calls (b_o b) <= ZArmsGen.ibo_total (b_o b) }.

  (** the premises at ls_E on a length code: the symbol's end (zlib 1.4, IbA_LenSym7a.lsE_post: a0 = here.op, s10 =
      here.val, s3 = left, s4 = &length's shadow byte; IBFIXL / IBVARS3S, since the dispatch at ls_E reloads s6, a2
      and s10 from frames 264 / 296 / 400; length = here.val; frame 392 = left, 240 = (S + 108) >> 3, 296 = W + put;
      1.3.1's frame-344 cells are gone), the distance table *)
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

  (** the distance half: from ls_E to MATCH's head dist_M when the distance is accepted; to the dispatch at BAD
      (invalid distance code, too far back); to inf_leave when in() refuses *)
  Definition dist_arm_stmtA (RNG : footprint) : Prop :=
    forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here dext : Z),
    dist_entryA b I0 R M here dext ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw ls_E) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ match lift ZArmsGen.ib_in (back_dist_am (code_op here)) b with
         | BOk _ true b' => pc' = dist_M /\ ib_mframe v M M' /\ exists I0', dkc_pre v b' I0' R' M'
         | BOk _ false b' => ib_arm_post v (BOk unit tt b') M R' M' pc'
         | BOut _ b' => ib_arm_post v (BOut unit b') M R' M' pc'
         end.
End Stmt.
End FXG.

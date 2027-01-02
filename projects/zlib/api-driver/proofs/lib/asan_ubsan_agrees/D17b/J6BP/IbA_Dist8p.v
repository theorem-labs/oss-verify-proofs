(*         (ZIB_P,           ): the P twin of           's                the distance code's second-level decode
   loop over        's relation, cut by tools (                      ) from my IbA_LenSym4p's ls_loop2 on unit-d's
   IbA_Dist3p walks: from the second level's have test dd_H2 (+0xd0c) on a miss, DECODE_k (S k) with DECODE2's
   index and need; a hit ends at dd_C2 (+0xd2c: a2 = the entry, a1 = its bits), no input at in()'s entry
   (ra = dd_R2). IBFIXS1 / ibmem_sp0 / cell_sp0_nx are IbA_LenSym4p's. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase
  InflateInv InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbPull6p IbRomL6p IbA_LenSym0p IbA_LenSym2p
  IbA_LenTabp IbA_LenSym3p IbA_LenSym4p IbA_Dist3p.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*         ,      step 1 (proof only) *)
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Loop2.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma dd_loop2 : forall (k : nat) (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (c : Z),
    IBMEM v b I0 M -> IBFIXS1 v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = LEN ->
    ib_cofs (is_distcode (w_s (b_w b))) ->
    getr R 9 = zw (ir_bits (w_r (b_w b))) -> getr R 10 = zw (ib_codeptr v (is_distcode (w_s (b_w b)))) ->
    (* zlib 1.4 (                 , STATEMENT EDIT, as IbA_LenSym4p.ls_loop2): last.bits in x25, the mask in x27,
       the spills are strm at FR + 8 and out at FR + 16, left in x20 *)
    getr R 25 = zw (code_bits c) -> getr R 8 = zw (code_val c) ->
    getr R 27 = zw (Z.ones (code_bits c + code_op c)) -> cell DPImg.psegs M (bc_sp v - IB_FRAME + 8) 8 (bc_ZP v) ->
    cell DPImg.psegs M (bc_sp v - IB_FRAME + 16) 8 AddrP.f_ib_out ->
    1 <= code_op c -> code_bits c + code_op c <= 15 ->
    (forall h', 0 <= h' -> 0 <= ls_idx2 c h' < cext (is_distcode (w_s (b_w b)))
       /\ code_bits c + code_bits (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))) (ls_idx2 c h')) <= 15) ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) -> code_bits c <= ir_bits (w_r (b_w b)) < 64 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    15 < ir_bits (w_r (b_w b)) + 8 * Z.of_nat (S k) ->
    ir_bits (w_r (b_w b)) < code_bits c + code_bits (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))
                                                         (ls_idx2 c (ir_hold (w_r (b_w b))))) ->
    match DECODE_k (S k) (is_distcode (w_s (b_w b))) (ls_idx2 c) (fun here => wrap32 (code_bits c + code_bits here))
            (b_w b) with
    | ARun h2 w2 => exists R1 M1,
        msteps DPImg.psegs (mkst R (zw dd_H2) M s6p_rom) (mkst R1 (zw dd_C2) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w b w2) I0 M1 /\ IBFIXS1 v R1 /\ IBVARS v w2 R1
        /\ getr R1 9 = zw (ir_bits (w_r w2)) /\ getr R1 10 = zw (ib_codeptr v (is_distcode (w_s (b_w b))))
        /\ getr R1 25 = zw (code_bits c) /\ getr R1 8 = zw (code_val c)
        /\ getr R1 27 = zw (Z.ones (code_bits c + code_op c))
        /\ getr R1 12 = zw (ib_codeptr v (is_distcode (w_s (b_w b))) + 4 * ls_idx2 c (ir_hold (w_r w2)))
        /\ getr R1 11 = zw (code_bits h2)
        /\ cell DPImg.psegs M1 (bc_sp v - IB_FRAME + 8) 8 (bc_ZP v)
        /\ cell DPImg.psegs M1 (bc_sp v - IB_FRAME + 16) 8 AddrP.f_ib_out
        /\ w_s w2 = w_s (b_w b) /\ w_c w2 = w_c (b_w b)
        /\ ir_put (w_r w2) = ir_put (w_r (b_w b)) /\ ir_left (w_r w2) = ir_left (w_r (b_w b))
        /\ 0 <= ir_hold (w_r w2) < 2 ^ ir_bits (w_r w2) /\ 0 <= ir_bits (w_r w2) < 64
        /\ h2 = cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))) (ls_idx2 c (ir_hold (w_r w2)))
        /\ code_bits c + code_bits h2 <= ir_bits (w_r w2)
        /\ (forall j, 0 <= j < ir_have (w_r w2) -> 0 <= arr_get (ic_input (w_c w2)) (ir_next (w_r w2) + j) < 256)
        /\ agree_out [(bc_sp v - IB_FRAME, IB_FRAME)] M M1
    | ALeave w2 => exists R1 M1,
        msteps DPImg.psegs (mkst R (zw dd_H2) M s6p_rom) (mkst R1 (zw AddrP.f_ib_in) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w b w2) I0 M1 /\ IBFIXS1 v R1 /\ ir_have (w_r w2) = 0
        /\ cell DPImg.psegs M1 (bc_sp v - IB_FRAME + 8) 8 (bc_ZP v)
        /\ cell DPImg.psegs M1 (bc_sp v - IB_FRAME + 16) 8 AddrP.f_ib_out
        /\ getr R1 20 = zw (ir_left (w_r w2))
        /\ getr R1 10 = zw (bc_CP v) /\ getr R1 11 = zw (bc_sp v - IB_FRAME + 128) /\ getr R1 1 = zw dd_R2
        /\ agree_out [(bc_sp v - IB_FRAME, IB_FRAME)] M M1
    | ARet _ _ => False
    end.
  Proof.
    induction k as [|k IH];
      intros b I0 R M c HM HF HV Hm Hcofs G9 G10 G24 G8 G25 Csp0 Csp16 Hop Hbo L2 Hh Hb Hin Hk Miss;
      pose proof C as C';
      destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                      NI DNf DNZ DNS DNC DNW Sb];
      destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4); destruct CS as (CS1 & CS2 & CS3);
      destruct CC as (CC1 & CC2 & CC3); destruct CI as (CI1 & CI2 & CI3); destruct NI as (NI1 & NI2 & NI3 & NI4);
      clear Cret DfZ DfC DfW DZS DZC DZW DSC DSW DCW DIZ DIS DIC DIW OZ OC OS OW DNZ DNS DNC DNW CZ CW Sb;
      pose proof HM as HM';
      destruct HM' as [Mrod _ _ _ _ _ _ Min Mnx (Hv0 & Hv1) _ _ _ Mtab Mfr MmF _ _ _ _ Marr];
      destruct Mfr as (_ & F120 & _);
      pose proof HF as (F2 & F26 & F22 & F23 & F3 & F4); pose proof HV as (V18 & V21 & V20 & V27 & V19);
      destruct (ib_tab_cells v C _ M _ Mrod Marr Hcofs) as (TAB & TABr & TA0 & TAn);
      pose proof (ib_tab_frame v _ C Hcofs) as TF;
      unfold IB_FRAME in *;
      pose proof (code_bits_range c) as Rcb; pose proof (code_op_range c) as Rop; pose proof (code_val_range c) as Rva;
      pose proof (code_bits_range (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))) (ls_idx2 c (ir_hold (w_r (b_w b)))))) as Rb2;
      (destruct (Z.eq_dec (ir_have (w_r (b_w b))) 0) as [H0|H1];
       [ (* no input: up to in() *)
         rewrite decode_k_leave by (first [cbv beta; rewrite code_at_cat, wrap32_id by lia; exact Miss | exact H0]);
         rewrite H0 in V20;
         destruct (dd_call2 M R (bc_sp v - 240) (bc_CP v) F2 V20 F22 ltac:(lia)
                     ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) F120)
           as (R1 & MS & R1_10 & R1_11 & R1_1 & FR1);
         exists R1, M; split; [exact MS|]; split; [apply ib_mframe_refl|];
         split; [destruct b; exact HM|]; split; [unfold IBFIXS1; rewrite !FR1 by reflexivity; exact HF|];
         split; [exact H0|]; split; [exact Csp0|]; split; [exact Csp16|]; rewrite !FR1 by reflexivity;
         split; [exact V19|]; split; [exact R1_10|]; split; [exact R1_11|]; split; [exact R1_1 | apply agree_out_refl]
       | ]).
    all: rewrite decode_k_pull by (first [cbv beta; rewrite code_at_cat, wrap32_id by lia; exact Miss | exact H1]).
    all: destruct Hv1 as [Hv1|Hv1]; [contradiction|].
    all: assert (Hb40 : code_bits c <= ir_bits (w_r (b_w b)) <= 40)
           by (destruct (L2 (ir_hold (w_r (b_w b))) ltac:(lia)) as (_ & Bs); rewrite ?Nat2Z.inj_succ in Hk;
               cbn [Z.of_nat] in Hk; lia).
    all: assert (Hh31 : ir_have (w_r (b_w b)) < 2 ^ 31) by (clear - Hv1 CI3 NI3; lia).
    all: assert (Hnx : 1 <= I0 + ir_next (w_r (b_w b)) < 2 ^ 63 - 1) by (clear - Hv1 Hv0 H1 NI1 NI2 NI4 CI1 CI2; lia).
    all: assert (HnF : I0 + ir_next (w_r (b_w b)) + 1 <= bc_sp v - 240 + 128
                       \/ bc_sp v - 240 + 136 <= I0 + ir_next (w_r (b_w b))) by (clear - Hv1 Hv0 H1 DIf DNf; lia).
    all: pose proof (Min 0 ltac:(lia)) as Cby; cbv beta in Cby; rewrite Z.mul_0_r, !Z.add_0_r in Cby.
    all: pose proof (Hin 0 ltac:(lia)) as Hby; rewrite Z.add_0_r in Hby.
    all: pose proof (ibmem_pull1 v C b I0 M HM ltac:(lia)) as HM1; unfold IB_FRAME in HM1.
    all: assert (Ph : ir_hold (w_r (pull1 (b_w b)))
                      = ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))
                                                * 2 ^ ir_bits (w_r (b_w b))) by (apply pull1_hold40; lia).
    all: assert (Pb : ir_bits (w_r (pull1 (b_w b))) = ir_bits (w_r (b_w b)) + 8)
           by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; lia).
    all: assert (Pv : ir_have (w_r (pull1 (b_w b))) = ir_have (w_r (b_w b)) - 1)
           by (unfold pull1; cbn [w_r wset_r ir_have]; apply wrap32_id; lia).
    all: assert (Pin : forall j, 0 <= j < ir_have (w_r (pull1 (b_w b))) ->
                       0 <= arr_get (ic_input (w_c (pull1 (b_w b)))) (ir_next (w_r (pull1 (b_w b))) + j) < 256)
           by (intros j Hj; rewrite Pv in Hj; unfold pull1; cbn [w_c w_r wset_r ir_next];
               replace (ir_next (w_r (b_w b)) + 1 + j) with (ir_next (w_r (b_w b)) + (1 + j)) by lia; apply Hin; lia).
    all: assert (Ph2 : 0 <= ir_hold (w_r (pull1 (b_w b))) < 2 ^ ir_bits (w_r (pull1 (b_w b))))
           by (rewrite Ph, Pb; apply pull1_lt40; lia).
    all: destruct (L2 (ir_hold (w_r (pull1 (b_w b)))) ltac:(lia)) as (Ix' & Bs').
    all: rewrite Ph in Ix', Bs'.
    all: pose proof (code_bits_range (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))) (ls_idx2 c (ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b))) * 2 ^ ir_bits (w_r (b_w b)))))) as Rb2'.
    all: assert (MFw : ib_mframe v M (wbytes M (zw (bc_sp v - 240 + 128))
                                        (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1))))
           by (apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia).
    all: assert (Csp1' : cell DPImg.psegs (wbytes M (zw (bc_sp v - 240 + 128))
                                             (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1)))
                           (bc_sp v - 240 + 8) 8 (bc_ZP v))
           by (pose proof (cell_spo_nx v C M 8 (bc_ZP v) (I0 + ir_next (w_r (b_w b)) + 1) ltac:(lia)) as X;
               unfold IB_FRAME in X; exact (X Csp0)).
    all: assert (Csp16' : cell DPImg.psegs (wbytes M (zw (bc_sp v - 240 + 128))
                                              (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1)))
                            (bc_sp v - 240 + 16) 8 AddrP.f_ib_out)
           by (pose proof (cell_spo_nx v C M 16 AddrP.f_ib_out (I0 + ir_next (w_r (b_w b)) + 1) ltac:(lia)) as X;
               unfold IB_FRAME in X; exact (X Csp16)).
    all: assert (HV1 : forall R1, getr R1 18 = zw (ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b)))
                                                   (ir_next (w_r (b_w b))) * 2 ^ ir_bits (w_r (b_w b))) ->
                       getr R1 22 = zw (ir_bits (w_r (b_w b)) + 8) -> getr R1 21 = zw (ir_have (w_r (b_w b)) - 1) ->
                       getr R1 26 = getr R 26 -> getr R1 20 = getr R 20 -> IBVARS v (pull1 (b_w b)) R1)
           by (intros R1 Q18 Q21 Q20 Q27 Q19; unfold IBVARS; cbv zeta; rewrite Ph, Pb, Pv;
               split; [exact Q18|]; split; [exact Q21|]; split; [exact Q20|]; rewrite Q27, Q19;
               split; [exact V27 | exact V19]).
    all: destruct (Z_le_gt_dec (code_bits c + code_bits (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))
                                   (ls_idx2 c (ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b)))
                                           (ir_next (w_r (b_w b))) * 2 ^ ir_bits (w_r (b_w b))))))
                               (ir_bits (w_r (b_w b)) + 8)) as [Hit|Miss'].
    (* a hit after the byte (one trip left, or more) *)
    (*          (    , proof only): the old `1, 3:` sentence (2.43u at load 226) as two sentences, goal 1 then the old
       goal 3 (now goal 2); the tactic text is the old one *)
    1: destruct (dd_pull2_hit M R (bc_sp v - 240) (ib_codeptr v (is_distcode (w_s (b_w b))))
                      (cext (is_distcode (w_s (b_w b)))) c (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                      (ir_have (w_r (b_w b))) (I0 + ir_next (w_r (b_w b)))
                      (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b))))
                      (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))))
                      F2 G10 G24 G8 G25 V18 G9 V21 V20 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) TA0 TAn
                      Hbo Hh Hb40 ltac:(lia) ltac:(lia) Hnx Hby HnF ltac:(lia) TAB Mnx Cby
                      ltac:(intros x Hx; apply MmF; lia) Hit)
            as (R1 & MS1 & R1_18 & R1_9 & R1_21 & R1_20 & R1_12 & R1_11 & FR1);
          first [rewrite decode_k_zero
                | rewrite decode_k_hit by (cbv beta; rewrite code_at_cat;
                                           change (w_s (pull1 (b_w b))) with (w_s (b_w b)); rewrite Ph, Pb;
                                           rewrite wrap32_id by first [ solve [clear - Rcb Rb2' Bs'; lia] | lia ]; exact Hit)];
          rewrite code_at_cat; change (w_s (pull1 (b_w b))) with (w_s (b_w b));
          exists R1, (wbytes M (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1)));
          split; [exact MS1|]; split; [exact MFw|]; split; [exact HM1|];
          split; [unfold IBFIXS1; rewrite !FR1 by reflexivity; exact HF|];
          split; [apply HV1; [exact R1_18 | exact R1_21 | exact R1_20 | apply FR1; reflexivity | apply FR1; reflexivity]|];
          split; [rewrite Pb; exact R1_9|];
          split; [rewrite FR1 by reflexivity; exact G10|]; split; [rewrite FR1 by reflexivity; exact G24|];
          split; [rewrite FR1 by reflexivity; exact G8|]; split; [rewrite FR1 by reflexivity; exact G25|];
          split; [rewrite Ph; exact R1_12|]; split; [rewrite Ph; exact R1_11|];
          split; [exact Csp1'|]; split; [exact Csp16'|];
          split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
          split; [exact Ph2|]; split; [rewrite Pb; lia|]; split; [reflexivity|];
          split; [rewrite Ph, Pb; exact Hit|]; split; [exact Pin | apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia | intros y Hy; rewrite length_Z_to_le_bytes in Hy; cbn [in_franges]; lia]].
    2: clear IH.   (*           the hit block does not use the induction hypothesis; its ltac:(lia) calls saw it *)
    2: destruct (dd_pull2_hit M R (bc_sp v - 240) (ib_codeptr v (is_distcode (w_s (b_w b))))
                      (cext (is_distcode (w_s (b_w b)))) c (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                      (ir_have (w_r (b_w b))) (I0 + ir_next (w_r (b_w b)))
                      (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b))))
                      (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))))
                      F2 G10 G24 G8 G25 V18 G9 V21 V20 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) TA0 TAn
                      Hbo Hh Hb40 ltac:(lia) ltac:(lia) Hnx Hby HnF ltac:(lia) TAB Mnx Cby
                      ltac:(intros x Hx; apply MmF; lia) Hit)
            as (R1 & MS1 & R1_18 & R1_9 & R1_21 & R1_20 & R1_12 & R1_11 & FR1);
          first [rewrite decode_k_zero
                | rewrite decode_k_hit by (cbv beta; rewrite code_at_cat;
                                           change (w_s (pull1 (b_w b))) with (w_s (b_w b)); rewrite Ph, Pb;
                                           rewrite wrap32_id by first [ solve [clear - Rcb Rb2' Bs'; lia] | lia ]; exact Hit)];
          rewrite code_at_cat; change (w_s (pull1 (b_w b))) with (w_s (b_w b));
          exists R1, (wbytes M (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1)));
          split; [exact MS1|]; split; [exact MFw|]; split; [exact HM1|];
          split; [unfold IBFIXS1; rewrite !FR1 by reflexivity; exact HF|];
          split; [apply HV1; [exact R1_18 | exact R1_21 | exact R1_20 | apply FR1; reflexivity | apply FR1; reflexivity]|];
          split; [rewrite Pb; exact R1_9|];
          split; [rewrite FR1 by reflexivity; exact G10|]; split; [rewrite FR1 by reflexivity; exact G24|];
          split; [rewrite FR1 by reflexivity; exact G8|]; split; [rewrite FR1 by reflexivity; exact G25|];
          split; [rewrite Ph; exact R1_12|]; split; [rewrite Ph; exact R1_11|];
          split; [exact Csp1'|]; split; [exact Csp16'|];
          split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
          split; [exact Ph2|]; split; [rewrite Pb; lia|]; split; [reflexivity|];
          split; [rewrite Ph, Pb; exact Hit|]; split; [exact Pin | apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia | intros y Hy; rewrite length_Z_to_le_bytes in Hy; cbn [in_franges]; lia]].
    (* one trip left and still a miss: impossible, last.bits + here.bits <= 15 < bits + 8 *)
    - exfalso. rewrite ?Nat2Z.inj_succ in Hk. cbn [Z.of_nat] in Hk. lia.
    (* more trips and still a miss: the have test again, then the trips left *)
    - apply Z.gt_lt in Miss'.
      destruct (dd_pull2_miss M R (bc_sp v - 240) (ib_codeptr v (is_distcode (w_s (b_w b))))
                  (cext (is_distcode (w_s (b_w b)))) c (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                  (ir_have (w_r (b_w b))) (I0 + ir_next (w_r (b_w b)))
                  (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b))))
                  (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))))
                  F2 G10 G24 G8 G25 V18 G9 V21 V20 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) TA0 TAn
                  Hbo Hh Hb40 ltac:(lia) ltac:(lia) Hnx Hby HnF ltac:(lia) TAB Mnx Cby
                  ltac:(intros x Hx; apply MmF; lia) Miss')
        as (R1 & MS1 & R1_18 & R1_9 & R1_21 & R1_20 & R1_12 & R1_11 & FR1).
      assert (HF1 : IBFIXS1 v R1) by (unfold IBFIXS1; rewrite !FR1 by reflexivity; exact HF).
      assert (HV1' : IBVARS v (pull1 (b_w b)) R1)
        by (apply HV1; [exact R1_18 | exact R1_21 | exact R1_20 | apply FR1; reflexivity | apply FR1; reflexivity]).
      specialize (IH (bset_w b (pull1 (b_w b))) I0 R1 _ c HM1 HF1 HV1' Hm Hcofs
                    ltac:(cbn [b_w bset_w]; rewrite Pb; exact R1_9)
                    ltac:(rewrite FR1 by reflexivity; exact G10) ltac:(rewrite FR1 by reflexivity; exact G24)
                    ltac:(rewrite FR1 by reflexivity; exact G8) ltac:(rewrite FR1 by reflexivity; exact G25)
                    ltac:(unfold IB_FRAME; exact Csp1') ltac:(unfold IB_FRAME; exact Csp16') Hop Hbo L2 Ph2
                    ltac:(cbn [b_w bset_w]; rewrite Pb; lia) Pin
                    ltac:(cbn [b_w bset_w]; rewrite Pb; rewrite !Nat2Z.inj_succ in Hk |- *; lia)
                    ltac:(cbn [b_w bset_w]; change (w_s (pull1 (b_w b))) with (w_s (b_w b)); rewrite Ph, Pb;
                          exact Miss')).
      change (b_w (bset_w b (pull1 (b_w b)))) with (pull1 (b_w b)) in IH.
      change (w_s (pull1 (b_w b))) with (w_s (b_w b)) in IH.
      change (w_c (pull1 (b_w b))) with (w_c (b_w b)) in IH.
      destruct (DECODE_k (S k) (is_distcode (w_s (b_w b))) (ls_idx2 c) (fun here => wrap32 (code_bits c + code_bits here))
                  (pull1 (b_w b))) as [h2 w2 | w2 | rc w2]; [| | exact IH].
      + destruct IH as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & HV2 & Q9 & Q10 & Q24 & Q8 & Q25 & Q12 & Q11 & Qsp & Qsp16
                        & Es & Ec & Ep & El & Hh2 & Hb2 & Eh2 & Hcb2 & Hin2 & Ag2).
        exists R2, M2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
        split; [eapply ib_mframe_trans; [exact MFw | exact MF2]|].
        split; [exact HM2|]. split; [exact HF2|]. split; [exact HV2|]. split; [exact Q9|]. split; [exact Q10|].
        split; [exact Q24|]. split; [exact Q8|]. split; [exact Q25|]. split; [exact Q12|]. split; [exact Q11|].
        split; [exact Qsp|]. split; [exact Qsp16|].
        split; [exact Es|]. split; [exact Ec|]. split; [exact Ep|]. split; [exact El|]. split; [exact Hh2|].
        split; [exact Hb2|]. split; [exact Eh2|]. split; [exact Hcb2|]. split; [exact Hin2|]. eapply agree_out_trans; [| exact Ag2]; apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia | intros y Hy; rewrite length_Z_to_le_bytes in Hy; cbn [in_franges]; lia].
      + destruct IH as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & Hz2 & Qsp & Qsp16 & Q19 & Q10 & Q11 & Q1 & Ag2).
        exists R2, M2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
        split; [eapply ib_mframe_trans; [exact MFw | exact MF2]|].
        split; [exact HM2|]. split; [exact HF2|]. split; [exact Hz2|]. split; [exact Qsp|]. split; [exact Qsp16|].
        split; [exact Q19|]. split; [exact Q10|]. split; [exact Q11|]. split; [exact Q1|]. eapply agree_out_trans; [| exact Ag2]; apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia | intros y Hy; rewrite length_Z_to_le_bytes in Hy; cbn [in_franges]; lia].
  Qed.
End Loop2.
End FXG.

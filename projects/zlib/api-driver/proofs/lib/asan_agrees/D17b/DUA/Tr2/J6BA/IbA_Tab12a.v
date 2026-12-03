(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                 up to the order loop: the counts
   after NEEDBITS(14) over the walk's relation, on IbA_Tab2a's walks (+0x554). In range (tab_chk_ok): the four counter
   stores, have = 0, to the order loop's head with olr. Out of range (tab_chk_bad): the msg, mode = BAD, to the
   dispatch with IBHEAD. The stores go through IbA_TabFa.ibmem_ftmp (frame 72 / 80), IbA_Tab9a.ibmem_sfree_a (the
   counters) and IbMem6a.ibmem_sstore (msg and mode). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbA_Sto6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbPull6a IbIn6a IbA_Tab0a IbA_TabMa IbA_TabM2a IbA_TabM3a IbA_Tab10a IbA_Tab1a IbA_Tab2a IbA_Tab3a IbA_Tab4a IbA_Tab8a IbA_Tab9a IbA_TabFa.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*           A08 speed (    (1) text-local lia; every Section lemma has Proof using, About SAME as the base edition):
   lia first over the goal-relevant facts only (LiaTuning's UNGUARDED prune, rv4_ids false), the whole-context lia
   after it. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import LiaTuning.
Local Ltac prune_rel_ug := ltac2:(Ltac2.Control.enter (fun _ => Ltac2.Std.clear
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.LiaTuning.rv4_ids Ltac2.Init.false (Ltac2.Control.hyps ())))).
Local Ltac rlia := prune_rel_ug; zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; xlia zchecker.
Local Ltac lia ::= first [ rlia | (Zify.zify; xlia zchecker) ].
(* A08 speed kit step 6 (            ): lia over Z arithmetic only, the full lia as fallback. is_arithD / keep_arithD =
              's is_arithZ / keep_arith (                     ) plus the \/ case. *)
Local Ltac is_arithD T :=
  lazymatch T with
  | ?A /\ ?B => is_arithD A; is_arithD B
  | ?A \/ ?B => is_arithD A; is_arithD B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arithD :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithD T then fail else clear H
         end.
Local Ltac lia_k := first [ (keep_arithD; lia) | lia ].
Local Strategy opaque [inflate_table].

(* the frame of n more stores on a memory named by a set variable *)
Ltac tb_mf1 :=
  split; [intros ? ?; apply wbytes_grows; assumption|];
  intros ? ? ? ? ? ? ? ? ?; rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; first [reflexivity | tb_zl].
Ltac tb_mf2 :=
  split; [intros ? ?; do 2 apply wbytes_grows; assumption|];
  intros ? ? ? ? ? ? ? ? ?; rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; first [reflexivity | tb_zl].
Ltac tb_mf3 :=
  split; [intros ? ?; do 3 apply wbytes_grows; assumption|];
  intros ? ? ? ? ? ? ? ? ?; rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; first [reflexivity | tb_zl].
(*                          tb_mf / tb_mf2 / tb_mf3 cost 80 s / 153 s / 317 s here (an Ltac profile of tab_t14: one
   lia over nine negated ranges). One store at a time through IbA_Sto6a.ib_mframe_w instead, the store's range k as in
   IbA_Cl9a.clA_mfr: 0 the frame, 3 the state block, 4 ZP's block *)
Ltac tb_pick k :=
  lazymatch k with
  | 0 => left | 1 => right; left | 2 => right; right; left | 3 => do 3 right; left | 4 => do 4 right; left
  | 5 => do 5 right; left | 6 => do 6 right; left | 7 => do 7 right
  end.
Ltac tb_mfw k :=
  apply IbA_Sto6a.ib_mframe_w; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
  [lia | lia | let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; tb_pick k; lia].
(* peel the outermost store of the right-hand memory *)
Ltac tb_mfo k :=
  lazymatch goal with
  | |- ib_mframe ?v ?M (wbytes ?M' ?a ?bs) => apply (ib_mframe_trans v M M' (wbytes M' a bs)); [| tb_mfw k]
  end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* A08 speed kit step 6: D6A/ShadowSym.v's sh_rd / sh_sep word for word, `lia` -> `lia_k` (text-local). *)
Local Ltac sh_rd ::=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw (?x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      first [ match goal with
              | H : shz0 segs m ?P ?len |- _ => apply (sh0_rd segs m P len x H); lia_k
              end
            | match goal with
              | H : StackA.stk_shz0 segs m ?sp ?STK |- _ => apply (stk0_rd segs m sp STK x H); lia_k
              end ]
  end.
Local Ltac sh_sep ::=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : LayoutA.amem_rng ?a ?n, Hb : LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub a n b' m' x b c Ha Hb); lia_k
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub' a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : LayoutA.amem_rng ?a ?n, Hb : LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub' a n b' m' x b c Ha Hb); lia_k
              end ]
  end.

Section T14.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).
  Local Abbreviation ZP := (bc_ZP v).

  (** a new walk state with the same state block facts, input and put, on the same memory *)
  Lemma ibmem_ws : forall (b : ibst) (w' : iw) (I0 : Z) (M : word -> option byte),
    IBMEM v b I0 M -> ib_sfields v (w_s w') M ->
    ir_put (w_r w') = ir_put (w_r (b_w b)) -> ir_next (w_r w') = ir_next (w_r (b_w b)) ->
    ir_have (w_r w') = ir_have (w_r (b_w b)) -> ic_input (w_c w') = ic_input (w_c (b_w b)) ->
    IBMEM v (bset_w b w') I0 M.
  Proof using v C.
    intros b w' I0 M HM SF Ep En Eh Ei.
    apply (ibmem_sstore v b w' I0 M M C HM (fun x Hx => Hx) (fun x _ _ => eq_refl) SF); [| exact Ep | exact En
                                                                                       | exact Eh | exact Ei].
    destruct (bm_zs _ _ _ _ HM) as (Cm & _). exact Cm.
  Qed.

  (** the stores of the counts' decode, their frame temporaries, and the model's counts *)
  (* zlib 1.4 (                       , IbA_Tab2a): the counts store nlen, ndist's shadow address to frame 88,
     ndist, ncode (1.3.1: nlen's shadow address to frame 384 first); nlen's shadow address goes to frame 32 later *)
  Lemma t14_mem : forall (bx : ibst) (I0 : Z) (M : word -> option byte) (y2 x1 x2 x3 : Z),
    IBMEM v bx I0 M ->
    IBMEM v bx I0
      (wbytes (wbytes (wbytes (wbytes M (zw (S + 148)) (Z_to_le_bytes 4 x1)) (zw (FA + 88)) (Z_to_le_bytes 8 y2))
                      (zw (S + 152)) (Z_to_le_bytes 4 x2))
              (zw (S + 144)) (Z_to_le_bytes 4 x3)).
  Proof using v C.
    intros bx I0 M y2 x1 x2 x3 HM.
    pose proof (ibmem_sfree_a v C bx I0 _ (S + 148) (Z_to_le_bytes 4 x1) HM ltac:(lia) ltac:(tb_len)) as H1.
    pose proof (ibmem_ftmp v C bx I0 _ 88 (Z_to_le_bytes 8 y2) H1 ltac:(lia) ltac:(tb_len) ltac:(left; tb_len)
                  ltac:(tb_nfs)) as H2.
    pose proof (ibmem_sfree_a v C bx I0 _ (S + 152) (Z_to_le_bytes 4 x2) H2 ltac:(lia) ltac:(tb_len)) as H3.
    exact (ibmem_sfree_a v C bx I0 _ (S + 144) (Z_to_le_bytes 4 x3) H3 ltac:(lia) ltac:(tb_len)).
  Qed.

  (** NEEDBITS(14) done: the counts, then the order loop's head or BAD *)
  Lemma tab_t14 : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v bx I0 M -> IBFIX v R -> IBVARS3 (b_w bx) R ->
    getr R 26 = zw AddrA.f_ib_in -> getr R 20 = zw (Z.shiftr (S + 108) 3) ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w bx))) -> cell s6a_segs M (FA + 240) 8 (Z.shiftr (S + 108) 3) ->
    cell s6a_segs M (FA + 296) 8 (bc_W v + ir_put (w_r (b_w bx))) ->
    0 <= ir_left (w_r (b_w bx)) < 2 ^ 63 ->
    14 <= ir_bits (w_r (b_w bx)) < 64 -> 0 <= ir_hold (w_r (b_w bx)) < 2 ^ ir_bits (w_r (b_w bx)) ->
    (forall j, 0 <= j < ir_have (w_r (b_w bx)) ->
          0 <= arr_get (ic_input (w_c (b_w bx))) (ir_next (w_r (b_w bx)) + j) < 256) ->
    ((286 <? is_nlen (w_s (tab_hw (b_w bx)))) || (30 <? is_ndist (w_s (tab_hw (b_w bx)))) = true ->
       exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_E) M s6a_rom) (mkst R1 (zw pcb_disp) M1 s6a_rom)
         /\ ib_mframe v M M1 /\ IBMEM v (bset_w bx (tab_badw (tab_hw (b_w bx)))) I0 M1
         /\ IBHEAD v (tab_badw (tab_hw (b_w bx))) R1 /\ IBVARS v (tab_badw (tab_hw (b_w bx))) R1
         /\ cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r (tab_badw (tab_hw (b_w bx))))))
    /\ (((286 <? is_nlen (w_s (tab_hw (b_w bx)))) || (30 <? is_ndist (w_s (tab_hw (b_w bx))))) = false ->
       exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_E) M s6a_rom) (mkst R1 (zw tab_O) M1 s6a_rom)
         /\ ib_mframe v M M1 /\ olr v (bset_w bx (tab_h0 (tab_hw (b_w bx)))) I0 R1 M1).
  Proof using fx v C RNG FP.
    fp_ctx v C RNG FP.
    intros bx I0 R M HM HF HV G26 G20 CL C240 CP Hlf Hb Hh Hin.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    pose proof (bx_d_SW v C) as DSW. pose proof (bx_d_ZS v C) as DZS. pose proof (bx_d_ZW v C) as DZW.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (DS : S + 7176 <= FA \/ FA + 472 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DZF : ZP + 112 <= FA \/ FA + (bc_sp v - FA) <= ZP).
    { assert (P : forall x, ZP <= x < ZP + 112 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))) as H. lia. }
      exact (ptw_iv ZP 112 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). }
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F20). pose proof HV as (V26 & V18 & V21).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & ZZ & _).
    assert (C232 : cell s6a_segs M (FA + 232) 8 (S + 148)) by tb_fs.
    assert (C216 : cell s6a_segs M (FA + 224) 8 (S + 152)) by tb_fs.
    assert (C384 : cell s6a_segs M (FA + 384) 8 (S + 156)) by tb_fs.
    assert (C376 : cell s6a_segs M (FA + 376) 8 (S + 144)) by tb_fs.
    assert (WF : forall x : word, FA + 88 <= bv_unsigned x < FA + 104 -> M x <> None)
      by (intros y Hy; apply (bm_map_f _ _ _ _ HM); lia).
    assert (WF32 : forall x : word, FA + 32 <= bv_unsigned x < FA + 40 -> M x <> None)
      by (intros y Hy; apply (bm_map_f _ _ _ _ HM); lia).
    assert (WS : forall x : word, S + 144 <= bv_unsigned x < S + 160 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    set (w := b_w bx) in *.
    set (hold := ir_hold (w_r w)) in *. set (bits := ir_bits (w_r w)) in *.
    destruct (hw_vals w ltac:(lia) ltac:(lia)) as (Enl & End & Enc & Eh & Eb).
    fold hold bits in Enl, End, Enc, Eh, Eb.
    assert (Ph : 2 ^ bits <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia).
    assert (Hh64 : 0 <= hold < 2 ^ 64) by lia.
    pose proof (t14_mem bx I0 M ((S + 152) / 2 ^ 3 + 2147450880)
                  (hold mod 2 ^ 5 + 257) (hold mod 2 ^ 10 / 2 ^ 5 + 1) (hold mod 2 ^ 14 / 2 ^ 10 + 4) HM) as HM5.
    set (M5 := wbytes (wbytes (wbytes (wbytes M (zw (S + 148)) (Z_to_le_bytes 4 (hold mod 2 ^ 5 + 257)))
                                      (zw (FA + 88)) (Z_to_le_bytes 8 ((S + 152) / 2 ^ 3 + 2147450880)))
                              (zw (S + 152)) (Z_to_le_bytes 4 (hold mod 2 ^ 10 / 2 ^ 5 + 1)))
                      (zw (S + 144)) (Z_to_le_bytes 4 (hold mod 2 ^ 14 / 2 ^ 10 + 4))) in *.
    assert (MF5 : ib_mframe v M M5) by (subst M5; tb_mfo 3; tb_mfo 3; tb_mfo 0; tb_mfw 3).
    assert (CL5 : cell s6a_segs M5 (FA + 392) 8 (ir_left (w_r w))).
    { subst M5. repeat (apply cell_write_other; [| tb_len ..]). exact CL. }
    assert (CP5 : cell s6a_segs M5 (FA + 296) 8 (bc_W v + ir_put (w_r w))).
    { subst M5. repeat (apply cell_write_other; [| tb_len ..]). exact CP. }
    assert (C240_5 : cell s6a_segs M5 (FA + 240) 8 (Z.shiftr (S + 108) 3)).
    { subst M5. repeat (apply cell_write_other; [| tb_len ..]). exact C240. }
    split.
    - (* too many symbols: BAD *)
      intros Hck.
      assert (Hbad : 29 < hold mod 2 ^ 5 \/ (hold mod 2 ^ 5 <= 29 /\ 30 <= hold mod 2 ^ 10 / 2 ^ 5)).
      { rewrite Enl, End in Hck. apply Bool.orb_true_iff in Hck. destruct Hck as [H|H]; apply Z.ltb_lt in H; lia. }
      assert (ShZ : cell s6a_segs M (shadow_of (ZP + 48)) 1 0)
        by (apply (shz0_cell s6a_segs M ZP 112); [lia | lia | lia | exact ZZ | lia]).
      assert (Sh8 : cell s6a_segs M (shadow_of (S + 8)) 1 0)
        by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
      (* put needs no bound: the walk reads its 64-bit value (W + put) mod 2^64, whose bytes are W + put's *)
      assert (CPm : cell s6a_segs M (FA + 296) 8 ((bc_W v + ir_put (w_r w)) mod 2 ^ 64))
        by (unfold cell in CP |- *; rewrite Z_to_le_bytes_mod64 by lia; exact CP).
      destruct (tab_cnt_bad M R FA S hold bits F9 F24 V26 V18 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hh64 ltac:(lia)
                  DS Am_S (bc_sp v - FA) Am_F ltac:(lia) ZS C232 C216 C384 C376 WF WF32 WS RNG FpF FpS FpSs
                  ZP (ir_left (w_r w)) ((bc_W v + ir_put (w_r w)) mod 2 ^ 64) Hbad ltac:(lia) CZ3 DZS DZF Am_Z ltac:(lia)
                  ltac:(apply Z.mod_pos_bound; lia)
                  ltac:(tb_fs) ShZ ltac:(tb_fs) ltac:(tb_fs) Sh8 ltac:(tb_fs) ltac:(tb_fs) CL CPm
                  ltac:(intros y Hy; apply (bm_map_Z _ _ _ _ HM); lia)
                  ltac:(intros y Hy; apply (bm_map_S _ _ _ _ HM); lia)
                  ltac:(intros y Hy; apply (bm_map_f _ _ _ _ HM); lia) FpZ FpZs)
        as (R1 & MS & R1_27 & R1_18 & R1_19 & R1_12 & FR1).
      rewrite zw_mod in R1_12.
      set (M7 := wbytes (wbytes M5 (zw (ZP + 48)) (Z_to_le_bytes 8 tab_msg_cnt)) (zw (S + 8)) (Z_to_le_bytes 4 BAD)).
      (* zlib 1.4: the dispatch head's `sd s3,392(s1)` writes left back to its frame slot *)
      set (M8 := wbytes M7 (zw (FA + 392)) (Z_to_le_bytes 8 (ir_left (w_r w)))).
      exists R1, M8. split; [exact MS|].
      split; [eapply (ib_mframe_trans v); [exact MF5 | subst M8 M7; tb_mfo 0; tb_mfo 3; tb_mfw 4]|].
      split.
      { (* msg and mode over the four stores' IBMEM, then left's frame slot *)
        subst M8. apply (ibmem_f400 v _ _ _ _ C).
        pose proof (ibmem_sf v _ _ _ HM5) as SF5. fold w in SF5.
        destruct SF5 as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
        apply (ibmem_sstore v bx _ I0 M5 M7 C HM5); [intros x Hx; subst M7; apply wbytes_grows, wbytes_grows, Hx
                                                   | | | | reflexivity | reflexivity | reflexivity | reflexivity].
        - intros x X1 X2. subst M7. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; first [reflexivity | tb_zl].
        - assert (Es : w_s (tab_badw (tab_hw w))
                         = iset_mode (iset_ncode (iset_ndist (iset_nlen (w_s w) (is_nlen (w_s (tab_hw w))))
                                                             (is_ndist (w_s (tab_hw w)))) (is_ncode (w_s (tab_hw w)))) BAD)
            by reflexivity.
          rewrite Es. unfold ib_sfields.
          cbn [is_mode is_last is_wsize is_whave is_window is_lencode is_distcode is_lenbits is_distbits is_codes iset_mode
               iset_ncode iset_ndist iset_nlen].
          subst M7.
          split; [apply cell_write_same; lia|].
          split; [apply cell_write_other; [apply cell_write_other; [exact Slast | ..] | ..]; tb_len|].
          split; [apply cell_write_other; [apply cell_write_other; [exact Sws | ..] | ..]; tb_len|].
          split; [apply cell_write_other; [apply cell_write_other; [exact Swh | ..] | ..]; tb_len|].
          split; [apply cell_write_other; [apply cell_write_other; [exact Swp | ..] | ..]; tb_len|].
          split; [apply cells_write_other; [apply cells_write_other; [exact Swin | ..] | ..]; tb_len|].
          split; [intros Hm; exfalso; vm_compute in Hm; discriminate Hm|].
          apply (ibarrs_wbytes v); [lia | lia | lia | tb_len | tb_len | tb_len |].
          apply (ibarrs_wbytes v); [lia | lia | lia | tb_len | tb_len | tb_len | exact Sarrs].
        - exists tab_msg_cnt. subst M7. apply cell_write_other; [apply cell_write_same; lia | ..]; tb_len. }
      split.
      { unfold IBHEAD, IBFIX. rewrite !FR1 by reflexivity. cbn [tab_badw w_r wset_s wset_c].
        change (ir_left (w_r (tab_hw w))) with (ir_left (w_r w)). repeat split; assumption. }
      split.
      { unfold IBVARS. cbv zeta. cbn [tab_badw w_r wset_s wset_c]. rewrite Eh, Eb.
        change (ir_have (w_r (tab_hw w))) with (ir_have (w_r w)).
        change (ir_put (w_r (tab_hw w))) with (ir_put (w_r w)).
        split; [exact R1_27|]. split; [exact R1_18|]. split; [rewrite FR1 by reflexivity; exact V21 | exact R1_12]. }
      (* zlib 1.4: the dispatch head's store of left to frame 392 is the last *)
      change (ir_left (w_r (tab_badw (tab_hw w)))) with (ir_left (w_r w)).
      subst M8. apply cell_write_same; lia.
    - (* the counts are in range: the order loop *)
      intros Hck.
      assert (Hok : hold mod 2 ^ 5 <= 29 /\ hold mod 2 ^ 10 / 2 ^ 5 < 30).
      { rewrite Enl, End in Hck. apply Bool.orb_false_iff in Hck. destruct Hck as [H1 H2].
        apply Z.ltb_ge in H1. apply Z.ltb_ge in H2. lia. }
      destruct (tab_cnt_ok M R FA S hold bits F9 F24 V26 V18 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hh64 ltac:(lia)
                  DS Am_S (bc_sp v - FA) Am_F ltac:(lia) ZS C232 C216 C384 C376 WF WF32 WS RNG FpF FpS FpSs
                  (proj1 Hok) (proj2 Hok))
        as (R1 & MS & R1_27 & R1_18 & R1_24 & R1_19 & R1_26 & FR1).
      set (w2 := tab_h0 (tab_hw w)).
      (* zlib 1.4: nlen's shadow address to frame 32, then have = 0 *)
      pose proof (ibmem_ftmp v C bx I0 M5 32 (Z_to_le_bytes 8 ((S + 148) / 2 ^ 3 + 2147450880)) HM5 ltac:(lia)
                    ltac:(tb_len) ltac:(left; tb_len) ltac:(tb_nfs)) as HM5b.
      set (M5b := wbytes M5 (zw (FA + 32)) (Z_to_le_bytes 8 ((S + 148) / 2 ^ 3 + 2147450880))) in *.
      pose proof (ibmem_sfree_a v C bx I0 M5b (S + 156) (Z_to_le_bytes 4 0) HM5b ltac:(lia) ltac:(tb_len)) as HM6.
      set (M6 := wbytes M5b (zw (S + 156)) (Z_to_le_bytes 4 0)) in *.
      assert (HMw : IBMEM v (bset_w bx w2) I0 M6).
      { apply ibmem_ws; [exact HM6 | | reflexivity | reflexivity | reflexivity | reflexivity].
        exact (ibmem_sf v _ _ _ HM6). }
      assert (Ew2h : is_have (w_s w2) = 0) by reflexivity.
      assert (Ew2 : ir_hold (w_r w2) = hold / 2 ^ 14 /\ ir_bits (w_r w2) = bits - 14 /\ ir_have (w_r w2) = ir_have (w_r w)
                    /\ ir_next (w_r w2) = ir_next (w_r w) /\ ic_input (w_c w2) = ic_input (w_c w)
                    /\ ir_left (w_r w2) = ir_left (w_r w)
                    /\ is_ncode (w_s w2) = hold mod 2 ^ 14 / 2 ^ 10 + 4 /\ is_nlen (w_s w2) = hold mod 2 ^ 5 + 257
                    /\ is_ndist (w_s w2) = hold mod 2 ^ 10 / 2 ^ 5 + 1).
      { subst w2. unfold tab_h0. cbn [w_s w_r w_c wset_s is_ncode is_nlen is_ndist iset_have].
        rewrite Enc, Enl, End, Eh, Eb. repeat split; reflexivity. }
      destruct Ew2 as (Q26 & Q18 & Q21 & Qnx & Qin & Qlf & Qnc & Qnl & Qnd).
      exists R1, M6. split; [exact MS|].
      split; [eapply (ib_mframe_trans v); [exact MF5 | subst M6 M5b; tb_mfo 3; tb_mfw 0]|].
      unfold olr. rewrite b_w_bset.
      split; [exact HMw|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
      split.
      { unfold IBVARS3. rewrite Q26, Q18, Q21. split; [exact R1_27|].
        split; [exact R1_18 | rewrite FR1 by reflexivity; exact V21]. }
      split.
      { unfold tcells. rewrite Qnc, Qnl, Qnd, Ew2h. subst M6 M5b M5.
        split; [repeat (apply cell_write_other; [| tb_len ..]); apply cell_write_same; lia|].
        split; [repeat (apply cell_write_other; [| tb_len ..]); apply cell_write_same; lia|].
        split; [repeat (apply cell_write_other; [| tb_len ..]); apply cell_write_same; lia|].
        repeat (apply cell_write_other; [| tb_len ..]); apply cell_write_same; lia. }
      split; [rewrite Qlf; subst M6 M5b; apply cell_write_other; [apply cell_write_other; [exact CL5 | ..] | ..]; tb_len|].
      split.
      { unfold tfr. split; [|split].
        - subst M6 M5b. apply cell_write_other; [apply cell_write_same; lia | ..]; tb_len.
        - subst M6 M5b M5. repeat (apply cell_write_other; [| tb_len ..]); apply cell_write_same; lia.
        - subst M6 M5b. apply cell_write_other; [apply cell_write_other; [exact C240_5 | ..] | ..]; tb_len. }
      split; [rewrite Qlf; exact Hlf|].
      split.
      { change (ir_put (w_r w2)) with (ir_put (w_r w)).
        subst M6 M5b. apply cell_write_other; [apply cell_write_other; [exact CP5 | ..] | ..]; tb_len. }
      split; [exact R1_24|]. split; [exact R1_19|]. split; [exact R1_26|].
      split; [rewrite FR1 by reflexivity; exact G20|].
      rewrite Ew2h, Qnc, Q26, Q18, Q21, Qnx, Qin.
      pose proof (Z.mod_pos_bound hold (2 ^ 14) ltac:(lia)).
      assert (B14 : 0 <= hold mod 2 ^ 14 / 2 ^ 10 < 16) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
      split; [lia|]. split; [lia|]. split; [lia|].
      split.
      { split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
        rewrite <- Z.pow_add_r by lia. replace (14 + (bits - 14)) with bits by lia. lia. }
      exact Hin.
  Qed.
End T14.
End FXG.

(* ZIB_A, arm group LEN: the helper heads that the distance half (the J6BA/IbA_Dist texts) shares with LEN's slow arm and that
   are NOT machine walks (G, subagent of           ,           ;            's                                           ,
   unit-d's yes of          ). Each head is WORD FOR WORD the lead tree's (manifest p33), with its proof as it stands:
   - llD_C                         from J6BA/IbA_LenLit1a.v l.54
   - pull1a_hold40, pull1a_lt40    from J6BA/IbA_LenSym3a.v l.31-45
   - ib_inbuf                      from J6BA/IbA_LenSym3a.v l.52-92 (Section InBuf, whole)
   - ibmem_extst                   from J6BA/IbA_LenExt3a.v l.59-87 (with the Section's variables it uses: v, C)
   - ls_E (with lsE_C), dist_S, lxA_leave_post: the three image-dependent heads, at the zlib 1.4 forms unit-d ruled in
     its boundary post of           (ls_E + 0x1928 as in its IbA_LenSym2a l.66-67; dist_S + 0x1b48, IbA_LenExt1a l.61's
     head with the new offset; lxA_leave_post word for word IbA_LenExt3a l.105-113, unchanged at 1.4).
   This text imports the inflateBack CONTEXT texts only (IbCtx6a .. IbFscr6a): no LEN walk, no Dist walk. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase InflateInv InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbIn6a IbPull6a IbWin6a IbFp6a IbFscr6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* IbA_LenLit1a l.54 *)
Definition llD_C : cfg := CFG [] [] [] [pcb_disp] [].

(* unit-d's IbA_LenSym2a l.66-67 (its twin,         ): the zlib 1.4 form, ruled in unit-d's boundary post of           *)
Definition ls_E : Z := (addr! (AddrA.f_inflateBack + 0x1928)).   (* the op dispatch; 1.3.1: + 0x1974 *)
Definition lsE_C : cfg := CFG [] [] [] [ls_E] [].

(* IbA_LenExt1a l.61 at its zlib 1.4 value (unit-d's boundary post): + 0x1b48 is `ld a0,168(s1)`, reached by + 0x196c
   `beqz a0` (no extra bits) and by the fall-through of lx_D (+ 0x1b18 .. + 0x1b44) *)
Definition dist_S : Z := (addr! (AddrA.f_inflateBack + 0x1b48)).   (* the distance code; 1.3.1: + 0x1b88 *)

(* IbA_LenSym3a l.31-45 *)
(* pull1's hold, for bits <= 40 (J6BP/IbA_LenSym3p's, over IbMem6a.pull1) *)
Lemma pull1a_hold40 : forall w, 0 <= ir_hold (w_r w) < 2 ^ ir_bits (w_r w) -> 0 <= ir_bits (w_r w) <= 40 ->
  0 <= arr_get (ic_input (w_c w)) (ir_next (w_r w)) < 256 ->
  ir_hold (w_r (pull1 w)) = ir_hold (w_r w) + arr_get (ic_input (w_c w)) (ir_next (w_r w)) * 2 ^ ir_bits (w_r w).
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

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* IbA_LenSym3a l.52-92 *)
Section InBuf.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation NF := (bc_NF v).

  (** the input byte at next lies in a buffer (INP or NIN) the walks can shadow-check *)
  Lemma ib_inbuf : forall (b : ibst) (I0 : Z) (M : word -> option byte),
    IBMEM v b I0 M -> 0 < ir_have (w_r (b_w b)) ->
    exists P L, 0 <= P /\ 0 < L /\ P + L <= 2 ^ 47 /\ P <= I0 + ir_next (w_r (b_w b))
      /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) <= P + L
      /\ (P + L <= NF + 32 \/ NF + 40 <= P)
      /\ amem_rng P L /\ shz s6a_segs M P L /\ rng RNG P L
      /\ rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).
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

(* IbA_LenExt3a l.50-57 (the Section's variables and the Ltac the lemma uses) and l.59-87 *)
Section ExtSt.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Local Abbreviation S := (bc_S v).
  Local Ltac zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia.

  (** the store of extra at state+100 (IbWin6a.ibmem_lenst's, at +100) *)
  Lemma ibmem_extst : forall (b : ibst) (w' : iw) (I0 : Z) (M : word -> option byte) (x : Z),
    IBMEM v b I0 M -> w_s w' = iset_extra (w_s (b_w b)) x ->
    ir_put (w_r w') = ir_put (w_r (b_w b)) -> ir_next (w_r w') = ir_next (w_r (b_w b)) ->
    ir_have (w_r w') = ir_have (w_r (b_w b)) -> ic_input (w_c w') = ic_input (w_c (b_w b)) ->
    IBMEM v (bset_w b w') I0 (wbytes M (zw (S + 116)) (Z_to_le_bytes 4 x)).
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

(* IbA_LenExt3a l.105-113, word for word (unit-d's boundary post: NO change at zlib 1.4; it is the post of
   IbIn6a.ib_in_null_at). The Section gives it the one variable it names, v, as there.
   IBFIX SET (            's ruling                       ,           ): IBFIX where it said IBFIXL. At zlib 1.4
   inf_leave stores strm->next_in through s6 (+ 0x27c4), so the leave must say s6 = strm; the same change as in
   IbCtx6a.ib_arm_post's BOut (unit-d's). *)
Section LeavePost.
  Variable v : ibcv.
  Local Abbreviation FA := (fa_of (bc_sp v)).

  (* at inf_leave, in() having nothing left: what ib_arm_post's BOut asks *)
  Definition lxA_leave_post (b : ibst) (w1 : iw) (M : word -> option byte) (R1 : bvmap 5 word)
             (M1 : word -> option byte) : Prop :=
    ib_mframe v M M1 /\ IBMEM v (mkB (set_ret (null_in w1) Z_BUF_ERROR) (b_i b) (b_o b)) 0 M1 /\ IBFIX v R1
    /\ IBVARSL v (set_ret (null_in w1) Z_BUF_ERROR) R1
    /\ cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r (set_ret (null_in w1) Z_BUF_ERROR)))
    /\ getr R1 19 = zw (ir_ret (w_r (set_ret (null_in w1) Z_BUF_ERROR)))
    /\ getr R1 24 = zw (if ir_ret (w_r (set_ret (null_in w1) Z_BUF_ERROR)) =? Z_STREAM_END then Z_BUF_ERROR
                        else ir_ret (w_r (set_ret (null_in w1) Z_BUF_ERROR))).
End LeavePost.

End FXG.

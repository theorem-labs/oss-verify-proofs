(* E24b, IbA_Tab6 (       ): TABLE's order loop over the walk's relation. The loop head's relation (olr), one trip's
   memory (ol_mem: have + 1 at state + 140, lens[order[have]] = BITS(3)), and the loop (tab_oloop) against
   lenlens_while1: it runs to the zero fill (ARun) or reaches in() with no input (ALeave). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbPull6p IbMem6p IbMem7p IbA_Tab0p
  IbA_Tab1p IbA_Tab2p IbA_Tab3p IbA_TabMp IbA_TabM2p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].

Lemma bits3_mod : forall h, 0 <= h -> wrap16 (BITSv h 3) = h mod 2 ^ 3.
Proof.
  intros h Hh. unfold BITSv. change (zmask 3) with (Z.ones 3). rewrite tb_land_wrap32_ones by lia.
  unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  apply Z.mod_small. pose proof (Z.mod_pos_bound h (2 ^ 3) ltac:(lia)). lia.
Qed.

Section OLoop.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (** TABLE's four counters in the state: ncode, nlen, ndist, have *)
  Definition tcells (s : inflate_state) (M : word -> option byte) : Prop :=
    cell DPImg.psegs M (bc_S v + 144) 4 (is_ncode s) /\ cell DPImg.psegs M (bc_S v + 148) 4 (is_nlen s)
    /\ cell DPImg.psegs M (bc_S v + 152) 4 (is_ndist s) /\ cell DPImg.psegs M (bc_S v + 156) 4 (is_have s).

  (** one trip's stores: have + 1, then lens[order[have]] = hold & 7 *)
  Lemma ol_mem : forall (bx : ibst) (I0 : Z) (M : word -> option byte) (w : iw),
    IBMEM v (bset_w bx w) I0 M -> tcells (w_s w) M -> 0 <= is_have (w_s w) < 19 -> 0 <= ir_hold (w_r w) ->
    let M' := wbytes (wbytes M (zw (bc_S v + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1)))
                     (zw (bc_S v + arr_get order_a (is_have (w_s w)) * 2 ^ 1 + 168))
                     (Z_to_le_bytes 2 (ir_hold (w_r w) mod 2 ^ 3)) in
    IBMEM v (bset_w bx (ll1_w w)) I0 M' /\ tcells (w_s (ll1_w w)) M' /\ ib_mframe v M M'.
  Proof.
    intros bx I0 M w HM (T128 & T132 & T136 & T140) Hh Hho M'.
    pose proof C as C'.
    destruct C' as [_ Csp _ CS _ _ _ DfS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    unfold IB_FRAME in *.
    set (h := is_have (w_s w)) in *. set (o := arr_get order_a h).
    assert (Ho : 0 <= o < 19) by (apply ib_order_range; lia).
    set (x := ir_hold (w_r w) mod 2 ^ 3).
    assert (Hx : 0 <= x < 8) by (subst x; pose proof (Z.mod_pos_bound (ir_hold (w_r w)) (2 ^ 3) ltac:(lia)); lia).
    set (M1 := wbytes M (zw (bc_S v + 156)) (Z_to_le_bytes 4 (h + 1))).
    pose proof (ibmem_sfree v C (bset_w bx w) I0 M (bc_S v + 156) (Z_to_le_bytes 4 (h + 1)) HM
                  ltac:(right; right; rewrite length_Z_to_le_bytes; cbn; lia)) as HM1.
    fold M1 in HM1.
    pose proof (ibmem_lensw v C (bset_w bx w) I0 M1 o x HM1 ltac:(lia) ltac:(lia)) as HM2.
    cbn [b_w bset_w] in HM2.
    assert (EM' : M' = wbytes M1 (zw (bc_S v + 168 + 2 * o)) (Z_to_le_bytes 2 x)).
    { subst M' M1. f_equal. f_equal. lia. }
    assert (Elens : is_lens (w_s (ll1_w w)) = arr_set (is_lens (w_s w)) o x).
    { unfold ll1_w. cbn [w_s is_lens iset_have iset_lens]. subst o x. rewrite bits3_mod by lia. reflexivity. }
    split.
    - rewrite EM'.
      pose proof (ibmem_same v (bset_w (bset_w bx w) (wset_s w (iset_lens (w_s w) (arr_set (is_lens (w_s w)) o x))))
                    I0 (wbytes M1 (zw (bc_S v + 168 + 2 * o)) (Z_to_le_bytes 2 x)) (ll1_w w) HM2) as HM3.
      cbn [b_w bset_w b_i b_o] in HM3. apply HM3; try reflexivity.
      split; [rewrite Elens; reflexivity|]. repeat split.
    - split.
      + unfold tcells. unfold ll1_w. cbn [w_s is_ncode is_nlen is_ndist is_have iset_have iset_lens]. fold h.
        rewrite wrap32_id by lia. rewrite EM'. subst M1.
        split; [apply cell_write_other; [apply cell_write_other; [exact T128| ..]| ..]; rewrite ?length_Z_to_le_bytes; lia|].
        split; [apply cell_write_other; [apply cell_write_other; [exact T132| ..]| ..]; rewrite ?length_Z_to_le_bytes; lia|].
        split; [apply cell_write_other; [apply cell_write_other; [exact T136| ..]| ..]; rewrite ?length_Z_to_le_bytes; lia|].
        apply cell_write_other; [apply cell_write_same; lia | ..]; rewrite ?length_Z_to_le_bytes; lia.
      + rewrite EM'. subst M1. eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia].
        apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia.
  Qed.

  (** the loop head's relation (+0x304: have in a1, ncode in a0, s0 = state + 160, s9 = 19) *)
  (* zlib 1.4 (                 , STATEMENT EDITS in olr / olx / oll, read off inflateBack + 0x188 / + 0x244 (`li
     s9,19`), + 0x294 (`ld s0,72(sp)`), + 0x304 .. + 0x320; see IbA_Tab2p): in the TABLE arm s9 is the constant 19
     (1.3.1: in()'s descriptor, which 1.4 reads from FR + 120 at the call) and s0 is state + 160 (1.3.1: 2); put is
     in x26 and left in x20 *)
  Definition olr (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    IBMEM v bx I0 M /\ IBFIX v R /\ IBVARS v (b_w bx) R /\ getr R 11 = zw (is_have (w_s (b_w bx)))
    /\ getr R 10 = zw (is_ncode (w_s (b_w bx))) /\ getr R 8 = zw (bc_S v + 160) /\ getr R 25 = zw 19
    /\ tcells (w_s (b_w bx)) M
    /\ 0 <= is_have (w_s (b_w bx)) < is_ncode (w_s (b_w bx)) /\ is_ncode (w_s (b_w bx)) <= 19
    /\ 0 <= ir_bits (w_r (b_w bx)) < 64 /\ 0 <= ir_hold (w_r (b_w bx)) < 2 ^ ir_bits (w_r (b_w bx))
    /\ (forall j, 0 <= j < ir_have (w_r (b_w bx)) ->
          0 <= arr_get (ic_input (w_c (b_w bx))) (ir_next (w_r (b_w bx)) + j) < 256).

  (* what the loop's exit (tab_X, +0x478) hands to the zero fill: a1 = have, a2 = order's base *)
  Definition olx (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    IBMEM v bx I0 M /\ IBFIX v R /\ IBVARS v (b_w bx) R /\ tcells (w_s (b_w bx)) M
    /\ is_have (w_s (b_w bx)) = is_ncode (w_s (b_w bx)) /\ 1 <= is_ncode (w_s (b_w bx)) <= 19
    (* the ninth part is a pair at 1.4: s0 = state + 160 goes on to the CODES call and the code-length loop
       (`mv a3,s0`), s9 = 19 is the zero fill's bound *)
    /\ getr R 11 = zw (is_have (w_s (b_w bx))) /\ getr R 12 = zw IB_ORDER
    /\ (getr R 8 = zw (bc_S v + 160) /\ getr R 25 = zw 19)
    /\ 0 <= ir_bits (w_r (b_w bx)) < 64 /\ 0 <= ir_hold (w_r (b_w bx)) < 2 ^ ir_bits (w_r (b_w bx))
    /\ (forall j, 0 <= j < ir_have (w_r (b_w bx)) ->
          0 <= arr_get (ic_input (w_c (b_w bx))) (ir_next (w_r (b_w bx)) + j) < 256).

  (* in() is called from the loop: nothing unread, fewer than 3 bits *)
  Definition oll (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    IBMEM v bx I0 M /\ IBFIX v R /\ tcells (w_s (b_w bx)) M
    /\ 0 <= is_have (w_s (b_w bx)) < is_ncode (w_s (b_w bx)) /\ is_ncode (w_s (b_w bx)) <= 19
    /\ ir_have (w_r (b_w bx)) = 0 /\ 0 <= ir_bits (w_r (b_w bx)) <= 2
    /\ 0 <= ir_hold (w_r (b_w bx)) < 2 ^ ir_bits (w_r (b_w bx))
    /\ getr R 18 = zw (ir_hold (w_r (b_w bx))) /\ getr R 22 = zw (ir_bits (w_r (b_w bx)))
    /\ getr R 26 = zw (bc_W v + ir_put (w_r (b_w bx))) /\ getr R 20 = zw (ir_left (w_r (b_w bx)))
    /\ getr R 10 = zw (bc_CP v) /\ getr R 11 = zw (bc_sp v - IB_FRAME + 128) /\ getr R 1 = zw tab_OR
    /\ getr R 8 = zw (bc_S v + 160) /\ getr R 25 = zw 19.
End OLoop.

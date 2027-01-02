(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbA_DistCopy0p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbPull6a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Definition mct_w (w : iw) (from cp : Z) : iw :=
  mkW (iset_window (iset_length (w_s w) (is_length (w_s w) - cp)) (copy_self (is_window (w_s w)) from (ir_put (w_r w)) cp))
      (w_c w) (irset_left (irset_put (w_r w) (ir_put (w_r w) + cp)) (ir_left (w_r w) - cp)).
Lemma fnv_fold_rng_a : forall l h, 0 <= h < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv_fold h l < 2 ^ 64.
Proof.
  induction l as [|x l IH]; intros h H; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv_fold in *;
    cbn [fold_left]; [exact H|].
  apply IH. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv_step_spec.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.two64. apply Z.mod_pos_bound. lia.
Qed.
Section DI.
  Variable v : ibcv.
  Definition DI0 (b : ibst) : Prop :=
    is_mode (w_s (b_w b)) = LEN /\ 1 <= is_offset (w_s (b_w b))
    /\ is_offset (w_s (b_w b))
       <= is_wsize (w_s (b_w b)) - (if is_whave (w_s (b_w b)) <? is_wsize (w_s (b_w b)) then ir_left (w_r (b_w b)) else 0)
    /\ 0 <= ir_put (w_r (b_w b)) /\ 0 <= ir_left (w_r (b_w b))
    /\ ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) = is_wsize (w_s (b_w b))
    /\ 0 < is_wsize (w_s (b_w b)) <= 32768 /\ is_wsize (w_s (b_w b)) <= bc_WN v
    /\ 0 <= is_whave (w_s (b_w b)) <= is_wsize (w_s (b_w b))
    /\ arr_len (is_window (w_s (b_w b))) = bc_WN v
    /\ (forall i, 0 <= i < bc_WN v -> 0 <= arr_get (is_window (w_s (b_w b))) i < 256)
    /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_total (b_o b) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.IB_OUT_MAX
    /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_calls (b_o b) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_total (b_o b) /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_h (b_o b) < 2 ^ 64.
  Definition DI (b : ibst) : Prop := 1 <= is_length (w_s (b_w b)) <= 258 /\ DI0 b.
  Lemma di_room : forall (b b2 : ibst), DI b -> ir_left (w_r (b_w b)) = 0 -> ROOM OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out b = BOk unit tt b2 ->
    DI b2 /\ b2 = mkB (room_w (b_w b)) (b_i b) (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out (b_o b)
                   (arr_slice (is_window (w_s (b_w b))) 0 (is_wsize (w_s (b_w b))))))
    /\ is_length (w_s (b_w b2)) = is_length (w_s (b_w b)).
  Proof.
    intros b b2 (HL & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14) Hl HR.
    rewrite (room_flush b Hl) in HR. cbv zeta in HR.
    revert HR. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out. cbv zeta.
    set (buf := arr_slice (is_window (w_s (b_w b))) 0 (is_wsize (w_s (b_w b)))).
    assert (Lb : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength buf = is_wsize (w_s (b_w b))).
    { change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength buf) with (zlength buf). subst buf.
      rewrite arr_slice_length. lia. }
    destruct (Z.ltb_spec OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.IB_OUT_MAX (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_total (b_o b) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength buf))
      as [St|St]; cbn [fst snd]; intros HR; [discriminate HR|]. injection HR as <-.
    split; [|split; reflexivity].
    unfold DI, DI0, room_w. cbn [b_w b_i b_o w_s w_c w_r iset_whave irset_left irset_put is_length is_mode is_offset
                               is_whave ir_put ir_left is_wsize is_window OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_total OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_calls
                               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_h].
    rewrite Lb in *. rewrite Z.ltb_irrefl.
    split; [exact HL|]. split; [exact D1|]. split; [exact D2|]. split; [destruct (_ <? _); lia|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact D7|]. split; [exact D8|]. split; [lia|].
    split; [exact D10|]. split; [exact D11|]. split; [lia|]. split; [lia|]. apply fnv_fold_rng_a. lia.
  Qed.
  Lemma mct_cases : forall (b : ibst), DI b -> 0 < ir_left (w_r (b_w b)) ->
    (is_wsize (w_s (b_w b)) - is_offset (w_s (b_w b)) < ir_left (w_r (b_w b))
     /\ match_copy_trip (b_w b)
        = mct_w (b_w b) (ir_put (w_r (b_w b)) + (is_wsize (w_s (b_w b)) - is_offset (w_s (b_w b))))
                (Z.min (ir_left (w_r (b_w b)) - (is_wsize (w_s (b_w b)) - is_offset (w_s (b_w b)))) (is_length (w_s (b_w b)))))
    \/ (ir_left (w_r (b_w b)) <= is_wsize (w_s (b_w b)) - is_offset (w_s (b_w b))
        /\ match_copy_trip (b_w b)
           = mct_w (b_w b) (ir_put (w_r (b_w b)) - is_offset (w_s (b_w b)))
                   (Z.min (ir_left (w_r (b_w b))) (is_length (w_s (b_w b))))).
  Proof.
    intros b (HL & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14) Hl.
    assert (Ho : is_offset (w_s (b_w b)) <= is_wsize (w_s (b_w b))) by (destruct (_ <? _); lia).
    destruct (Z_lt_le_dec (is_wsize (w_s (b_w b)) - is_offset (w_s (b_w b))) (ir_left (w_r (b_w b)))) as [A|B].
    - left. split; [exact A|]. rewrite mct_A by lia. reflexivity.
    - right. split; [exact B|]. rewrite mct_B by lia. reflexivity.
  Qed.
  Lemma di_mct : forall (b : ibst) (from cp : Z), DI b -> 1 <= cp <= ir_left (w_r (b_w b)) ->
    cp <= is_length (w_s (b_w b)) -> 0 <= from -> from + cp <= is_wsize (w_s (b_w b)) ->
    DI0 (bset_w b (mct_w (b_w b) from cp))
    /\ is_length (w_s (b_w (bset_w b (mct_w (b_w b) from cp)))) = is_length (w_s (b_w b)) - cp.
  Proof.
    intros b from cp (HL & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14) Hc Hcl Hf Hfc.
    split; [|reflexivity].
    unfold DI0, mct_w. cbn [b_w bset_w b_o w_s w_c w_r iset_window iset_length irset_left irset_put is_mode is_offset
                          is_whave ir_put ir_left is_wsize is_window is_length].
    split; [exact D1|]. split; [exact D2|].
    split; [destruct (_ <? _); lia|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact D7|]. split; [exact D8|]. split; [exact D9|].
    split; [unfold copy_self; rewrite arr_len_copy_self_nat; exact D10|].
    split; [intros i Hi; unfold copy_self; apply (copy_self_nat_bytes _ _ _ _ (bc_WN v) D11); [lia | rewrite Z2Nat.id by lia; lia | exact Hi]|].
    split; [exact D12|]. split; [exact D13 | exact D14].
  Qed.
End DI.

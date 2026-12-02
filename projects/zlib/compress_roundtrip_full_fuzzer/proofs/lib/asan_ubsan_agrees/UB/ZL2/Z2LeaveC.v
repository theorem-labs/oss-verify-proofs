(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z2LeaveC — IH3 step 1, one call (pc-inflate,           , DRAFT r0): an inflate call from a reachable
    state (UI) that answers Z_OK or Z_BUF_ERROR at a flush other than Z_BLOCK / Z_TREES took all its input or filled
    all its room. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvApi.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2Leave.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2LeaveL.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma inflate_p_W1M : forall iv ans st zc flush,
  inflateStateCheck st = false ->
  inflate_p iv ans st zc flush =
    let '(stop, w) := inf_loop iv flush (W1M st (icall_of_zcall zc)) in
    match stop with
    | SRet rc => ((w_s w, zret_of_icall (w_c w) rc), None)
    | SLeave => inf_leave_p ans flush w
    end.
Proof.
  intros iv ans st zc flush Hc. unfold inflate_p. rewrite Hc. unfold W1M, s_entryM, LOAD, wset_r. cbn.
  destruct (is_mode st =? TYPE); reflexivity.
Qed.

Lemma leave_tail_facts : forall fl s c r,
  zr_consumed (snd (leave_tail fl s c r)) = ic_next_in c
  /\ zr_output (snd (leave_tail fl s c r)) = arr_slice (ic_outbuf c) 0 (ic_next_out c)
  /\ (RCX (ir_ret r) -> zr_rc (snd (leave_tail fl s c r)) = ir_ret r).
Proof.
  intros fl s c r. unfold leave_tail. cbv zeta.
  destruct (negb (Z.land (is_wrap _) 4 =? 0) && negb ((ir_out r - ic_avail_out c) =? 0)); cbn;
    (split; [reflexivity|]; split; [reflexivity|]);
    intros [H1 _]; apply Z.eqb_neq in H1; rewrite H1, andb_false_r; reflexivity.
Qed.

Lemma inf_leave_p_facts : forall ans fl w s1 zr asked,
  inf_leave_p ans fl w = ((s1, zr), asked) ->
  zr_rc zr = Z_MEM_ERROR \/
  (zr_consumed zr = ir_next (w_r w) /\ zr_output zr = arr_slice (ic_outbuf (w_c w)) 0 (ir_put (w_r w))
   /\ (RCX (ir_ret (w_r w)) -> zr_rc zr = ir_ret (w_r w))).
Proof.
  intros ans fl [s c r] s1 zr asked E. unfold inf_leave_p, RESTORE in E. cbn [w_s w_c w_r] in E |- *.
  assert (F : forall s' c', c' = icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r))
                                     (ir_left r)) (ir_next r)) (ir_have r) ->
            zr_consumed (snd (leave_tail fl s' c' r)) = ir_next r
            /\ zr_output (snd (leave_tail fl s' c' r)) = arr_slice (ic_outbuf c) 0 (ir_put r)
            /\ (RCX (ir_ret r) -> zr_rc (snd (leave_tail fl s' c' r)) = ir_ret r)).
  { intros s' c' ->. pose proof (leave_tail_facts fl s' (icset_avail_in (icset_next_in (icset_avail_out
      (icset_next_out c (ir_put r)) (ir_left r)) (ir_next r)) (ir_have r)) r) as (A & B & C).
    cbn in A, B. split; [exact A|]. split; [exact B | exact C]. }
  destruct (leave_need _ _ _ _); [destruct (is_window_blk _); [| destruct ans as [[b g]|]] |];
    cbv zeta iota beta in E;
    first
      [ (injection E as E1 E2; right;
         match type of E1 with leave_tail _ ?s' ?c' _ = _ =>
           pose proof (F s' c' eq_refl) as G; rewrite E1 in G; cbn [snd] in G; exact G end)
      | (injection E as E1 E2 E3; left; rewrite <- E2; reflexivity) ].
Qed.

Theorem inflate_p_moves : forall iv ans st zc fl s1 zr asked,
  UI st -> zcall_ok zc -> WCL st -> inflateStateCheck st = false ->
  inflate_p iv ans st zc fl = ((s1, zr), asked) ->
  (zr_rc zr = Z_OK \/ zr_rc zr = Z_BUF_ERROR) -> fl <> Z_BLOCK -> fl <> Z_TREES ->
  zr_consumed zr = zlength (zc_input zc) \/ zlength (zr_output zr) = zc_avail_out zc.
Proof.
  intros iv ans st zc fl s1 zr asked HU HZ HW HC E Hrc HB HT.
  rewrite inflate_p_W1M in E by exact HC.
  pose proof (ui_entry st zc HU HZ HW) as P.
  pose proof (inf_loop_res iv fl _ _ _ _ (zcall_NI zc HZ) (zcall_NO zc HZ) _ P) as R.
  destruct (inf_loop iv fl (W1M st (icall_of_zcall zc))) as [stop w'] eqn:EL.
  destruct stop as [|rc]; cbn [lres fst snd] in R.
  - (* a leave *)
    destruct R as [LR LV].
    destruct (inf_leave_p_facts ans fl w' s1 zr asked E) as [M|(Fc & Fo & Fr)].
    + exfalso. rewrite M in Hrc. destruct Hrc as [X|X]; discriminate X.
    + destruct w' as [s c r]. unfold LRNGq in LR. cbn in LR, Fc, Fo, Fr, LV.
      destruct LR as (_ & _ & HoL & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hn & Hh & Hs & Hp & Hl & Hpl & _).
      destruct LV as [L|[L|[L|[L|L]]]]; cbn [w_r w_s w_c] in L.
      * left. rewrite Fc. lia.
      * right. rewrite Fo. rewrite arr_slice_length. lia.
      * exfalso. rewrite (Fr L) in Hrc. destruct L as [L1 L2]. destruct Hrc as [X|X]; contradiction.
      * exfalso. exact (HB L).
      * exfalso. exact (HT L).
  - (* a direct return *)
    injection E as E1 E2. rewrite <- E2 in Hrc. cbn in Hrc. destruct R as [R1 R2].
    destruct Hrc as [X|X]; contradiction.
Qed.

End RtBudS.

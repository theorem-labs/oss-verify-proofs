(** * ZL2.Z2BTCallS — IH3 (d), form (C) at one inflate call (       ,           , DRAFT r0):
    [bt_stop_decr_s : Z2BTStmtS.BT_STOP_DECR_S], for every variant whose flush exits are on. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast
  InflateArms Inflate InflateInv InflateInvW InflateInvKit InflateInvLoop InflateInvApi InflateInvCall HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import Z2Leave Z2LeaveL Z2LeaveC Z2BTStmt Z2BTStmtS Z2BTSite
  Z2BTCall Z2BTSiteS Z2Stall Z2StallA.
Import ListNotations.
Local Open Scope Z_scope.

(** A leave that is not Z_MEM_ERROR keeps SCN: the window update and the totals touch no field SCN reads. *)
Lemma inf_leave_p_scn : forall ans fl w s1 zr asked h b, inf_leave_p ans fl w = ((s1, zr), asked) ->
  zr_rc zr <> Z_MEM_ERROR -> SCN (w_s w) h b -> SCN s1 h b.
Proof.
  intros ans fl [s c r] s1 zr asked h b E HM H. unfold inf_leave_p, RESTORE in E. cbn [w_s w_c w_r] in E, H.
  destruct (leave_need _ _ _ _); [destruct (is_window_blk _); [| destruct ans as [[bb g]|]] |];
    cbv zeta iota beta in E.
  all: first
    [ (injection E as E1 E2 E3; exfalso; apply HM; rewrite <- E2; reflexivity)
    | (injection E as E1 E2;
       match type of E1 with leave_tail ?f ?s' ?c' ?r' = _ =>
         replace s1 with (fst (leave_tail f s' c' r')) by (rewrite E1; reflexivity)
       end;
       destruct s; unfold leave_tail, uw_core, uw_fresh; cbn;
       repeat (match goal with |- context [if ?x then _ else _] => destruct x end; cbn);
       exact H) ].
Qed.

Theorem bt_stop_decr_s : BT_STOP_DECR_S.
Proof.
  intros iv ans st zc fl s1 zr asked HX HU HZ HW HC HF E Hrc Hu Ho Hao HS.
  rewrite inflate_p_W1M in E by exact HC.
  pose proof (ui_entry st zc HU HZ HW) as P.
  pose proof (inf_loop_res iv fl _ _ _ _ (zcall_NI zc HZ) (zcall_NO zc HZ) _ P) as RES.
  pose proof (inf_loop_exit iv fl _ _ _ _ (zcall_NI zc HZ) (zcall_NO zc HZ) _ P) as EX.
  destruct (inf_loop iv fl (W1M st (icall_of_zcall zc))) as [stop w'] eqn:EL.
  destruct stop as [|rc]; cbn [lres fst snd] in RES, EX.
  2:{ exfalso. injection E as E1 E2. rewrite <- E2 in Hrc. cbn in Hrc. destruct RES as [R1 R2].
      destruct Hrc as [X|X]; contradiction. }
  destruct RES as [LR _]. destruct EX as (_ & SI & _).
  destruct (inf_leave_p_facts ans fl w' s1 zr asked E) as [M|(Fc & Fo & Fr)].
  { exfalso. rewrite M in Hrc. destruct Hrc as [X|X]; discriminate X. }
  assert (HM : zr_rc zr <> Z_MEM_ERROR) by (destruct Hrc as [X|X]; rewrite X; discriminate).
  destruct (inf_leave_p_state ans fl w' s1 zr asked E HM) as [Em Eb].
  pose proof (fun h b => inf_leave_p_scn ans fl w' s1 zr asked h b E HM) as SCt.
  assert (Hh1 : is_hold s1 = ir_hold (w_r w')).
  { clear - E HM. destruct w' as [s c r]. unfold inf_leave_p, RESTORE in E. cbn [w_s w_c w_r] in E |- *.
    destruct (leave_need _ _ _ _); [destruct (is_window_blk _); [| destruct ans as [[bb g]|]] |];
      cbv zeta iota beta in E.
    all: first
      [ (injection E as E1 E2 E3; exfalso; apply HM; rewrite <- E2; reflexivity)
      | (injection E as E1 E2;
         match type of E1 with leave_tail ?f ?s' ?c' ?r' = _ =>
           replace s1 with (fst (leave_tail f s' c' r')) by (rewrite E1; reflexivity)
         end;
         destruct s; unfold leave_tail, uw_core, uw_fresh; cbn;
         repeat (match goal with |- context [if ?x then _ else _] => destruct x end; cbn);
         reflexivity) ]. }
  pose proof (inf_loop_bts iv fl _ _ _ _ (zcall_NI zc HZ) (zcall_NO zc HZ) HX HF _ w' P
                (mode_entry_not_TYPE st) EL) as R.
  destruct w' as [s c r]. unfold LRNGq in LR. cbn [w_s w_c w_r] in LR, Fc, Fo, Fr, R, Em, Eb, SI, SCt, Hh1.
  destruct LR as (_ & _ & HoL & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hn & Hh & Hs & Hp & Hl & Hpl & _).
  rewrite Fo, arr_slice_length in Ho.
  assert (Hput : ir_put r = 0) by lia.
  assert (Hnext : ir_next r = 0) by lia.
  assert (NRC : ir_ret r = Z_OK \/ ir_ret r = Z_BUF_ERROR).
  { destruct (Z.eq_dec (ir_ret r) Z_OK) as [K|K]; [left; exact K|].
    destruct (Z.eq_dec (ir_ret r) Z_BUF_ERROR) as [B|B]; [right; exact B|].
    exfalso. rewrite (Fr (conj K B)) in Hrc. destruct Hrc as [X|X]; contradiction. }
  destruct R as [R|[R|[R|[R1 R2]]]].
  - exfalso. cbn in R. lia.
  - exfalso. destruct R as [R3 R4]. destruct NRC as [X|X]; contradiction.
  - exfalso. destruct R as [_ R]. apply HS. rewrite Hh1, Eb. apply SCt. apply R; [exact SI|].
    unfold RLIVE. cbn [w_r w_s]. destruct NRC as [X|X]; rewrite X; split; discriminate.
  - split; [rewrite Em; exact R1|].
    unfold bphi. rewrite Em, Eb. unfold PHI in R2. cbn [w_r w_s] in R2.
    unfold W1M, icall_of_zcall in R2. cbn [w_r w_s ir_have ir_bits ir_left ic_avail_in ic_avail_out] in R2.
    rewrite mrank_entry, (proj1 (proj2 (s_entryM_fields st))) in R2. lia.
Qed.

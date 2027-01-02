(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d           , M0 inflate / route (A) phase (c): the leave. W5's pure leave (W5P Z_infl_top_pure.leave_res,
   1.3.1's order: totals, check and data_type, then updatewindow) against spec/zmodel's (HarnessFacts.inf_leave_p,
   the window first). They agree whenever the window is there or granted (RefInflate_runA.lv_pre_updw /
   lv_pre_fresh move W5's window step in front), and the check update agrees under LVOK (the check is crc, or
   canonical over bytes). On a denied window the 1.3.1 MEM return is GzI/IRealS.inflate_den's (lv_preI), not
   inf_leave_p's: s_lv_preI is that equality. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrAM
  Core.M0J.TrArms0 Core.M0J.TrArms1 Core.M0J.TrCheck Core.M0J.TrLoopI Core.M0J.TrFastD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.RefUpdWin1
  ubsan_halts.Z.RefInflate_runA ubsan_halts.Z.RefInflateRel ubsan_halts.Z.RefInflateSafeS2
  ubsan_halts.W5P.P.Z_infl_top_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.HarnessFacts
  Core.GzI.IRealS.
Open Scope Z_scope.

(** the window copy: a lockstep walk (no zeta) *)
Ltac tr_ofS e :=
  let T := type of e in
  lazymatch T with
  | Z => constr:(fun z : Z => z)
  | bool => constr:(fun z : bool => z)
  | ubsan_halts.Z.InflateState.inflate_state => constr:(trIS)
  end.

Ltac flsS :=
  lazymatch goal with
  | |- (let x := ?e' in @?K' x) = ?u (let y := ?e in @?K y) =>
      let t := tr_ofS e in
      refine (let_tr t u e e' K K' _ _);
        [ flsS | let y := fresh "y" in intro y; cbv beta; flsS ]
  | |- (if ?c' then _ else _) = ?u (if ?c then _ else _) =>
      refine (if_tr u c c' _ _ _ _ _ _ _); [ reflexivity | flsS | flsS ]
  | |- (let x := _ in _) = _ => cbv zeta; flsS
  | |- _ => reflexivity
  end.

Lemma s_uw_core : forall s src e o, ubsan_halts.ZlibSpec.zmodel.HarnessFacts.uw_core (trIS s) src e o = trIS
  (ubsan_halts.Z.RefUpdWin1.updw_core s src e o).
Proof. intros s src e o. cbv beta delta [ubsan_halts.ZlibSpec.zmodel.HarnessFacts.uw_core
  ubsan_halts.Z.RefUpdWin1.updw_core ubsan_halts.Z.RefUpdWin1.sA]. flsS. Qed.

Lemma s_uw_fresh : forall s b g,
  ubsan_halts.ZlibSpec.zmodel.HarnessFacts.uw_fresh (trIS s) b g = trIS (ubsan_halts.Z.InflateState.iset_window
    (ubsan_halts.Z.InflateState.iset_window_blk s (Some b)) (ubsan_halts.Z.InflateState.iarr_u8_of g 0
    (ubsan_halts.Z.ZIface.shl32 1 (ubsan_halts.Z.InflateState.is_wbits s)))).
Proof. reflexivity. Qed.

(** the check condition of the leave tail, and its transport *)
Definition CKL (S : ubsan_halts.Z.InflateState.inflate_state) (C : ubsan_halts.Z.InflateState.icall) (r :
  ubsan_halts.Z.InflateState.iregs) : Prop :=
  let o := ubsan_halts.Z.ZIface.wrap32 (ubsan_halts.Z.InflateState.ir_out r - ubsan_halts.Z.InflateState.ic_avail_out C)
    in
  negb (Z.land (ubsan_halts.Z.InflateState.is_wrap S) 4 =? 0) && negb (o =? 0) = true ->
  ubsan_halts.Z.InflateState.is_flags S <> 0
  \/ (ubsan_halts.ZlibSpec.zmodel.AdlerModel.adler_canon (ubsan_halts.Z.InflateState.is_check S) /\ Forall (fun x => 0
    <= x < 256) (ubsan_halts.Z.ZIface.arr_slice (ubsan_halts.Z.InflateState.ic_outbuf C)
    (ubsan_halts.Z.InflateState.ic_next_out C - o) o)).

Lemma CKL_frame : forall S S' C r, ubsan_halts.Z.InflateState.is_wrap S' = ubsan_halts.Z.InflateState.is_wrap S ->
  ubsan_halts.Z.InflateState.is_flags S' = ubsan_halts.Z.InflateState.is_flags S ->
  ubsan_halts.Z.InflateState.is_check S' = ubsan_halts.Z.InflateState.is_check S -> CKL S C r -> CKL S' C r.
Proof. intros S S' C r E1 E2 E3 H. unfold CKL in *. rewrite E1, E2, E3. exact H. Qed.

Lemma CKL_updw : forall S C r src e o, CKL S C r -> CKL (ubsan_halts.Z.RefUpdWin1.updw_core S src e o) C r.
Proof.
  intros S C r src e o H. pose proof (ubsan_halts.Z.RefInflateSafeS2.updw_core_fields S src e o) as F. cbv zeta in F.
  destruct F as (_ & F1 & F2 & F3 & _). exact (CKL_frame S _ C r F1 F2 F3 H).
Qed.

Lemma CKL_fresh : forall S C r wb w, CKL S C r -> CKL (ubsan_halts.Z.InflateState.iset_window
  (ubsan_halts.Z.InflateState.iset_window_blk S wb) w) C r.
Proof. intros S C r wb w H. exact (CKL_frame S _ C r eq_refl eq_refl eq_refl H). Qed.

(** the tail: totals, check, data_type, return code *)
Lemma s_leave_tail : forall flush S C r, CKL S C r ->
  ubsan_halts.ZlibSpec.zmodel.HarnessFacts.leave_tail flush (trIS S) (trIC C) (trIR r) = (trIS (fst
    (ubsan_halts.Z.RefInflate_runA.lv_fin flush S C r)), trZR (snd (ubsan_halts.Z.RefInflate_runA.lv_fin flush S C r))).
Proof.
  intros flush S C r HK. unfold ubsan_halts.ZlibSpec.zmodel.HarnessFacts.leave_tail,
    ubsan_halts.Z.RefInflate_runA.lv_fin. cbv zeta.
  lazymatch goal with |- context [if ?b' then (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_check _ _, _) else _] =>
    lazymatch goal with |- context [if ?b then (ubsan_halts.Z.InflateState.iset_check _ _, _) else _] =>
      replace b' with b by reflexivity; destruct b eqn:B end end.
  - cbv beta iota. cbn [fst snd].
    lazymatch goal with |- context [ubsan_halts.Z.InflateArms.UPDATE_CHECK_bytes ?S0 ?ck0 ?bs0] =>
      lazymatch goal with |- context [ubsan_halts.ZlibSpec.zmodel.InflateArms.UPDATE_CHECK_bytes ?S1 ?ck ?bs] =>
        replace (ubsan_halts.ZlibSpec.zmodel.InflateArms.UPDATE_CHECK_bytes S1 ck bs) with
          (ubsan_halts.ZlibSpec.zmodel.InflateArms.UPDATE_CHECK_bytes (trIS S0) ck0 bs0) by reflexivity;
        rewrite (tr_UPDATE S0 ck0 bs0) by exact (HK B) end end.
    reflexivity.
  - cbv beta iota. cbn [fst snd]. reflexivity.
Qed.

(** IRealS's MEM-return prefix is W5's lv_pre *)
Lemma s_lv_preI : forall s c r, CKL (ubsan_halts.Z.RefInflate_runA.s_rest s r) (ubsan_halts.Z.RefInflate_runA.c_rest c
  r) r ->
  IRealS.lv_preI (trW (ubsan_halts.Z.InflateState.mkW s c r))
  = (trIS (fst (ubsan_halts.Z.RefInflate_runA.lv_pre (ubsan_halts.Z.RefInflate_runA.s_rest s r)
    (ubsan_halts.Z.RefInflate_runA.c_rest c r) r)), trIC (snd (ubsan_halts.Z.RefInflate_runA.lv_pre
    (ubsan_halts.Z.RefInflate_runA.s_rest s r) (ubsan_halts.Z.RefInflate_runA.c_rest c r) r))).
Proof.
  intros s c r HK. unfold IRealS.lv_preI, ubsan_halts.Z.RefInflate_runA.lv_pre. cbv zeta.
  change (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE (trW (ubsan_halts.Z.InflateState.mkW s c r))) with
    (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW (trIS (ubsan_halts.Z.RefInflate_runA.s_rest s r)) (trIC
    (ubsan_halts.Z.RefInflate_runA.c_rest c r)) (trIR r)).
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_r].
  lazymatch goal with |- context [if ?b' then (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_check _ _, _) else _] =>
    lazymatch goal with |- context [if ?b then (ubsan_halts.Z.InflateState.iset_check _ _, _) else _] =>
      replace b' with b by reflexivity; destruct b eqn:B end end.
  - cbv beta iota. cbn [fst snd].
    lazymatch goal with |- context [ubsan_halts.Z.InflateArms.UPDATE_CHECK_bytes ?S0 ?ck0 ?bs0] =>
      lazymatch goal with |- context [ubsan_halts.ZlibSpec.zmodel.InflateArms.UPDATE_CHECK_bytes ?S1 ?ck ?bs] =>
        replace (ubsan_halts.ZlibSpec.zmodel.InflateArms.UPDATE_CHECK_bytes S1 ck bs) with
          (ubsan_halts.ZlibSpec.zmodel.InflateArms.UPDATE_CHECK_bytes (trIS S0) ck0 bs0) by reflexivity;
        rewrite (tr_UPDATE S0 ck0 bs0) by exact (HK B) end end.
    reflexivity.
  - cbv beta iota. cbn [fst snd]. reflexivity.
Qed.

(** what the leave needs of the state it leaves with *)
Definition LVOK (s : ubsan_halts.Z.InflateState.inflate_state) (c : ubsan_halts.Z.InflateState.icall) (r :
  ubsan_halts.Z.InflateState.iregs) : Prop :=
  0 <= ubsan_halts.Z.InflateState.ir_out r - ubsan_halts.Z.InflateState.ir_left r < 2 ^ 32
  /\ (Z.land (ubsan_halts.Z.InflateState.is_wrap s) 4 <> 0 -> ubsan_halts.Z.InflateState.ir_out r -
    ubsan_halts.Z.InflateState.ir_left r <> 0 ->
      ubsan_halts.Z.InflateState.is_flags s <> 0
      \/ (ubsan_halts.ZlibSpec.zmodel.AdlerModel.adler_canon (ubsan_halts.Z.InflateState.is_check s)
          /\ Forall (fun x => 0 <= x < 256)
               (ubsan_halts.Z.ZIface.arr_slice (ubsan_halts.Z.InflateState.ic_outbuf c)
                 (ubsan_halts.Z.InflateState.ir_put r - (ubsan_halts.Z.InflateState.ir_out r -
                 ubsan_halts.Z.InflateState.ir_left r)) (ubsan_halts.Z.InflateState.ir_out r -
                 ubsan_halts.Z.InflateState.ir_left r)))).

Lemma CKL_of : forall s c r, LVOK s c r -> CKL (ubsan_halts.Z.RefInflate_runA.s_rest s r)
  (ubsan_halts.Z.RefInflate_runA.c_rest c r) r.
Proof.
  intros s c r [HR HC]. unfold CKL.
  assert (EO : ubsan_halts.Z.ZIface.wrap32 (ubsan_halts.Z.InflateState.ir_out r -
    ubsan_halts.Z.InflateState.ic_avail_out (ubsan_halts.Z.RefInflate_runA.c_rest c r)) =
    ubsan_halts.Z.InflateState.ir_out r - ubsan_halts.Z.InflateState.ir_left r).
  { change (ubsan_halts.Z.InflateState.ic_avail_out (ubsan_halts.Z.RefInflate_runA.c_rest c r)) with
    (ubsan_halts.Z.InflateState.ir_left r). apply wrap32_small. exact HR. }
  cbv zeta. rewrite EO. intros B. apply andb_true_iff in B. destruct B as [B1 B2].
  apply negb_true_iff, Z.eqb_neq in B1. apply negb_true_iff, Z.eqb_neq in B2.
  destruct (HC B1 B2) as [F|[Ca Fa]]; [left; exact F | right; split; [exact Ca | exact Fa]].
Qed.

(** the leave, W5's against spec/zmodel's: the ask agrees always; the answer agrees unless the window is denied *)
Theorem tr_leave : forall ans flush s c r, LVOK s c r ->
  (snd (ubsan_halts.W5P.P.Z_infl_top_pure.leave_res ans flush (ubsan_halts.Z.InflateState.mkW s c r)) = true <-> snd
    (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inf_leave_p ans flush (trW (ubsan_halts.Z.InflateState.mkW s c r))) <>
    None)
  /\ ((ans <> None \/ snd (ubsan_halts.W5P.P.Z_infl_top_pure.leave_res ans flush (ubsan_halts.Z.InflateState.mkW s c r))
    = false) ->
      fst (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inf_leave_p ans flush (trW (ubsan_halts.Z.InflateState.mkW s c r)))
      = (trIS (fst (fst (ubsan_halts.W5P.P.Z_infl_top_pure.leave_res ans flush (ubsan_halts.Z.InflateState.mkW s c
        r)))), trZR (snd (fst (ubsan_halts.W5P.P.Z_infl_top_pure.leave_res ans flush (ubsan_halts.Z.InflateState.mkW s c
        r)))))).
Proof.
  intros ans flush s c r HL. pose proof (CKL_of s c r HL) as HK. destruct HL as [HR _].
  assert (EQO : (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out (trIR r) =?
    ubsan_halts.ZlibSpec.zmodel.InflateState.ic_avail_out (trIC (ubsan_halts.Z.RefInflate_runA.c_rest c r)))
                = (ubsan_halts.Z.ZIface.wrap32 (ubsan_halts.Z.InflateState.ir_out r -
                  ubsan_halts.Z.InflateState.ic_avail_out (ubsan_halts.Z.RefInflate_runA.c_rest c r)) =? 0)).
  { change (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out (trIR r)) with (ubsan_halts.Z.InflateState.ir_out r). change
    (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_avail_out (trIC (ubsan_halts.Z.RefInflate_runA.c_rest c r))) with
    (ubsan_halts.Z.InflateState.ir_left r).
    change (ubsan_halts.Z.InflateState.ic_avail_out (ubsan_halts.Z.RefInflate_runA.c_rest c r)) with
      (ubsan_halts.Z.InflateState.ir_left r). rewrite (wrap32_small _ HR).
    destruct (Z.eqb_spec (ubsan_halts.Z.InflateState.ir_out r) (ubsan_halts.Z.InflateState.ir_left r)) as [E|E];
      destruct (Z.eqb_spec (ubsan_halts.Z.InflateState.ir_out r - ubsan_halts.Z.InflateState.ir_left r) 0) as [E'|E'];
        first [reflexivity | lia]. }
  assert (EC : ubsan_halts.ZlibSpec.zmodel.HarnessFacts.leave_need flush (trIS (ubsan_halts.Z.RefInflate_runA.s_rest s
    r)) (trIC (ubsan_halts.Z.RefInflate_runA.c_rest c r)) (trIR r)
               = ubsan_halts.Z.RefInflate_runA.lv_cond flush (ubsan_halts.Z.RefInflate_runA.s_rest s r)
                 (ubsan_halts.Z.RefInflate_runA.c_rest c r) r).
  { unfold ubsan_halts.ZlibSpec.zmodel.HarnessFacts.leave_need, ubsan_halts.Z.RefInflate_runA.lv_cond. rewrite EQO.
    reflexivity. }
  destruct (ubsan_halts.Z.RefInflate_runA.lv_pre_fields (ubsan_halts.Z.RefInflate_runA.s_rest s r)
    (ubsan_halts.Z.RefInflate_runA.c_rest c r) r) as (F1 & F2 & F3 & F4 & F5 & F6).
  unfold ubsan_halts.W5P.P.Z_infl_top_pure.leave_res, ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inf_leave_p. cbv zeta.
    cbn [ubsan_halts.Z.InflateState.w_s ubsan_halts.Z.InflateState.w_c ubsan_halts.Z.InflateState.w_r].
  change (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE (trW (ubsan_halts.Z.InflateState.mkW s c r))) with
    (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW (trIS (ubsan_halts.Z.RefInflate_runA.s_rest s r)) (trIC
    (ubsan_halts.Z.RefInflate_runA.c_rest c r)) (trIR r)).
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_r]. rewrite EC.
  destruct (ubsan_halts.Z.RefInflate_runA.lv_cond flush (ubsan_halts.Z.RefInflate_runA.s_rest s r)
    (ubsan_halts.Z.RefInflate_runA.c_rest c r) r) eqn:ELC.
  2:{ cbv beta iota. cbn [fst snd]. split; [split; intros X; [discriminate X | exfalso; exact (X eq_refl)] |].
      intros _. rewrite (s_leave_tail flush _ _ r HK), ubsan_halts.Z.RefInflate_runA.lv_fin_pre. reflexivity. }
  unfold ubsan_halts.Z.RefInflateRel.uw_pure, ubsan_halts.W5P.P.Z_infl_top_pure.no_window. rewrite F3.
  change (ubsan_halts.ZlibSpec.zmodel.InflateState.is_window_blk (trIS (ubsan_halts.Z.RefInflate_runA.s_rest s r))) with
    (ubsan_halts.Z.InflateState.is_window_blk (ubsan_halts.Z.RefInflate_runA.s_rest s r)).
  destruct (ubsan_halts.Z.InflateState.is_window_blk (ubsan_halts.Z.RefInflate_runA.s_rest s r)) as [b0|] eqn:EB.
  - cbv beta iota. cbn [fst snd]. split; [split; intros X; [discriminate X | exfalso; exact (X eq_refl)] |].
    intros _. rewrite s_uw_core, (s_leave_tail flush _ _ r (CKL_updw _ _ r _ _ _ HK)),
      ubsan_halts.Z.RefInflate_runA.lv_fin_pre, ubsan_halts.Z.RefInflate_runA.lv_pre_updw.
    reflexivity.
  - destruct ans as [[b g]|].
    + cbv beta iota. cbn [fst snd]. split; [split; [intros _; discriminate | intros _; reflexivity] |].
      intros _. rewrite F4, s_uw_fresh, s_uw_core,
        (s_leave_tail flush _ _ r (CKL_updw _ _ r _ _ _ (CKL_fresh _ _ r _ _ HK))),
          ubsan_halts.Z.RefInflate_runA.lv_fin_pre, ubsan_halts.Z.RefInflate_runA.lv_pre_updw,
        ubsan_halts.Z.RefInflate_runA.lv_pre_fresh.
      reflexivity.
    + cbv beta iota. cbn [fst snd]. split; [split; [intros _; discriminate | intros _; reflexivity] |].
      intros [X|X]; [exfalso; apply X; reflexivity | discriminate X].
Qed.

(** the denied window: W5's MEM return against IRealS's *)
Theorem tr_leave_den : forall s c r, LVOK s c r ->
  (let '(s', c') := IRealS.lv_preI (trW (ubsan_halts.Z.InflateState.mkW s c r)) in
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode s' ubsan_halts.ZlibSpec.zmodel.InflateState.MEM,
    ubsan_halts.ZlibSpec.zmodel.InflateState.zret_of_icall c' ubsan_halts.ZlibSpec.zmodel.ZIface.Z_MEM_ERROR))
  = (trIS (fst (ubsan_halts.Z.RefInflate_runA.lv_mem (ubsan_halts.Z.RefInflate_runA.s_rest s r)
    (ubsan_halts.Z.RefInflate_runA.c_rest c r) r)), trZR (snd (ubsan_halts.Z.RefInflate_runA.lv_mem
    (ubsan_halts.Z.RefInflate_runA.s_rest s r) (ubsan_halts.Z.RefInflate_runA.c_rest c r) r))).
Proof.
  intros s c r HL. rewrite (s_lv_preI s c r (CKL_of s c r HL)). unfold ubsan_halts.Z.RefInflate_runA.lv_mem.
    reflexivity.
Qed.

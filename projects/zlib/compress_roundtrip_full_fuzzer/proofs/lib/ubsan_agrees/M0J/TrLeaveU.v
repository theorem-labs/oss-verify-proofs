(** * W5U.U.TrLeaveU - the U twin (UBSan round-trip image RtImageU) of plain live               (unit-d's RT-form compress
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)

(* unit-d           , M0 inflate / route (A) phase (c): the leave. W5's pure leave (W5P Z_infl_top_pure.leave_res,
   1.3.1's order: totals, check and data_type, then updatewindow) against spec/zmodel's (HarnessFacts.inf_leave_p,
   the window first). They agree whenever the window is there or granted (RefInflate_runA.lv_pre_updw /
   lv_pre_fresh move W5's window step in front), and the check update agrees under LVOK (the check is crc, or
   canonical over bytes). On a denied window the 1.3.1 MEM return is GzI/IRealS.inflate_den's (lv_preI), not
   inf_leave_p's: s_lv_preI is that equality. *)

From Stdlib Require Import ZArith List Bool Lia.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.Tr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.TrAM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.TrArms0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.TrArms1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.TrCheck.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.TrLoopI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.TrFastD.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefUpdWin1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateRel.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeS2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Z_infl_top_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZlibSpec.zmodel.HarnessFacts.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzI.IRealS.
(* kitfix4 alias stage: Module RU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefUpdWin1 expanded *)
(* kitfix4 alias stage: Module RA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA expanded *)
(* kitfix4 alias stage: Module RR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateRel expanded *)
(* kitfix4 alias stage: Module RS2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeS2 expanded *)
(* kitfix4 alias stage: Module WT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Z_infl_top_pure expanded *)
Module SH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZlibSpec.zmodel.HarnessFacts.
Module GR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzI.IRealS.
Open Scope Z_scope.


(** the window copy: a lockstep walk (no zeta) *)
Ltac tr_ofS e :=
  let T := type of e in
  lazymatch T with
  | Z => constr:(fun z : Z => z)
  | bool => constr:(fun z : bool => z)
  | ZS.inflate_state => constr:(trIS)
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

Lemma s_uw_core : forall s src e o, SH.uw_core (trIS s) src e o = trIS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefUpdWin1.updw_core s src e o).
Proof. intros s src e o. cbv beta delta [SH.uw_core OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefUpdWin1.updw_core OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefUpdWin1.sA]. flsS. Qed.

Lemma s_uw_fresh : forall s b g,
  SH.uw_fresh (trIS s) b g = trIS (ZS.iset_window (ZS.iset_window_blk s (Some b)) (ZS.iarr_u8_of g 0 (ZI.shl32 1 (ZS.is_wbits s)))).
Proof. reflexivity. Qed.

(** the check condition of the leave tail, and its transport *)
Definition CKL (S : ZS.inflate_state) (C : ZS.icall) (r : ZS.iregs) : Prop :=
  let o := ZI.wrap32 (ZS.ir_out r - ZS.ic_avail_out C) in
  negb (Z.land (ZS.is_wrap S) 4 =? 0) && negb (o =? 0) = true ->
  ZS.is_flags S <> 0
  \/ (SAd.adler_canon (ZS.is_check S) /\ Forall (fun x => 0 <= x < 256) (ZI.arr_slice (ZS.ic_outbuf C) (ZS.ic_next_out C - o) o)).

Lemma CKL_frame : forall S S' C r, ZS.is_wrap S' = ZS.is_wrap S -> ZS.is_flags S' = ZS.is_flags S ->
  ZS.is_check S' = ZS.is_check S -> CKL S C r -> CKL S' C r.
Proof. intros S S' C r E1 E2 E3 H. unfold CKL in *. rewrite E1, E2, E3. exact H. Qed.

Lemma CKL_updw : forall S C r src e o, CKL S C r -> CKL (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefUpdWin1.updw_core S src e o) C r.
Proof.
  intros S C r src e o H. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeS2.updw_core_fields S src e o) as F. cbv zeta in F.
  destruct F as (_ & F1 & F2 & F3 & _). exact (CKL_frame S _ C r F1 F2 F3 H).
Qed.

Lemma CKL_fresh : forall S C r wb w, CKL S C r -> CKL (ZS.iset_window (ZS.iset_window_blk S wb) w) C r.
Proof. intros S C r wb w H. exact (CKL_frame S _ C r eq_refl eq_refl eq_refl H). Qed.

(** the tail: totals, check, data_type, return code *)
Lemma s_leave_tail : forall flush S C r, CKL S C r ->
  SH.leave_tail flush (trIS S) (trIC C) (trIR r) = (trIS (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.lv_fin flush S C r)), trZR (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.lv_fin flush S C r))).
Proof.
  intros flush S C r HK. unfold SH.leave_tail, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.lv_fin. cbv zeta.
  lazymatch goal with |- context [if ?b' then (SS.iset_check _ _, _) else _] =>
    lazymatch goal with |- context [if ?b then (ZS.iset_check _ _, _) else _] =>
      replace b' with b by reflexivity; destruct b eqn:B end end.
  - cbv beta iota. cbn [fst snd].
    lazymatch goal with |- context [ZA.UPDATE_CHECK_bytes ?S0 ?ck0 ?bs0] =>
      lazymatch goal with |- context [SA.UPDATE_CHECK_bytes ?S1 ?ck ?bs] =>
        replace (SA.UPDATE_CHECK_bytes S1 ck bs) with (SA.UPDATE_CHECK_bytes (trIS S0) ck0 bs0) by reflexivity;
        rewrite (tr_UPDATE S0 ck0 bs0) by exact (HK B) end end.
    reflexivity.
  - cbv beta iota. cbn [fst snd]. reflexivity.
Qed.

(** IRealS's MEM-return prefix is W5's lv_pre *)
Lemma s_lv_preI : forall s c r, CKL (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.s_rest s r) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.c_rest c r) r ->
  GR.lv_preI (trW (ZS.mkW s c r))
  = (trIS (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.lv_pre (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.s_rest s r) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.c_rest c r) r)), trIC (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.lv_pre (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.s_rest s r) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.c_rest c r) r))).
Proof.
  intros s c r HK. unfold GR.lv_preI, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.lv_pre. cbv zeta.
  change (SS.RESTORE (trW (ZS.mkW s c r))) with (SS.mkW (trIS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.s_rest s r)) (trIC (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.c_rest c r)) (trIR r)).
  cbn [SS.w_s SS.w_c SS.w_r].
  lazymatch goal with |- context [if ?b' then (SS.iset_check _ _, _) else _] =>
    lazymatch goal with |- context [if ?b then (ZS.iset_check _ _, _) else _] =>
      replace b' with b by reflexivity; destruct b eqn:B end end.
  - cbv beta iota. cbn [fst snd].
    lazymatch goal with |- context [ZA.UPDATE_CHECK_bytes ?S0 ?ck0 ?bs0] =>
      lazymatch goal with |- context [SA.UPDATE_CHECK_bytes ?S1 ?ck ?bs] =>
        replace (SA.UPDATE_CHECK_bytes S1 ck bs) with (SA.UPDATE_CHECK_bytes (trIS S0) ck0 bs0) by reflexivity;
        rewrite (tr_UPDATE S0 ck0 bs0) by exact (HK B) end end.
    reflexivity.
  - cbv beta iota. cbn [fst snd]. reflexivity.
Qed.

(** what the leave needs of the state it leaves with *)
Definition LVOK (s : ZS.inflate_state) (c : ZS.icall) (r : ZS.iregs) : Prop :=
  0 <= ZS.ir_out r - ZS.ir_left r < 2 ^ 32
  /\ (Z.land (ZS.is_wrap s) 4 <> 0 -> ZS.ir_out r - ZS.ir_left r <> 0 ->
      ZS.is_flags s <> 0
      \/ (SAd.adler_canon (ZS.is_check s)
          /\ Forall (fun x => 0 <= x < 256)
               (ZI.arr_slice (ZS.ic_outbuf c) (ZS.ir_put r - (ZS.ir_out r - ZS.ir_left r)) (ZS.ir_out r - ZS.ir_left r)))).

Lemma CKL_of : forall s c r, LVOK s c r -> CKL (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.s_rest s r) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.c_rest c r) r.
Proof.
  intros s c r [HR HC]. unfold CKL.
  assert (EO : ZI.wrap32 (ZS.ir_out r - ZS.ic_avail_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.c_rest c r)) = ZS.ir_out r - ZS.ir_left r).
  { change (ZS.ic_avail_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.c_rest c r)) with (ZS.ir_left r). apply wrap32_small. exact HR. }
  cbv zeta. rewrite EO. intros B. apply andb_true_iff in B. destruct B as [B1 B2].
  apply negb_true_iff, Z.eqb_neq in B1. apply negb_true_iff, Z.eqb_neq in B2.
  destruct (HC B1 B2) as [F|[Ca Fa]]; [left; exact F | right; split; [exact Ca | exact Fa]].
Qed.

(** the leave, W5's against spec/zmodel's: the ask agrees always; the answer agrees unless the window is denied *)
Theorem tr_leave : forall ans flush s c r, LVOK s c r ->
  (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Z_infl_top_pure.leave_res ans flush (ZS.mkW s c r)) = true <-> snd (SH.inf_leave_p ans flush (trW (ZS.mkW s c r))) <> None)
  /\ ((ans <> None \/ snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Z_infl_top_pure.leave_res ans flush (ZS.mkW s c r)) = false) ->
      fst (SH.inf_leave_p ans flush (trW (ZS.mkW s c r)))
      = (trIS (fst (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Z_infl_top_pure.leave_res ans flush (ZS.mkW s c r)))), trZR (snd (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Z_infl_top_pure.leave_res ans flush (ZS.mkW s c r)))))).
Proof.
  intros ans flush s c r HL. pose proof (CKL_of s c r HL) as HK. destruct HL as [HR _].
  assert (EQO : (SS.ir_out (trIR r) =? SS.ic_avail_out (trIC (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.c_rest c r)))
                = (ZI.wrap32 (ZS.ir_out r - ZS.ic_avail_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.c_rest c r)) =? 0)).
  { change (SS.ir_out (trIR r)) with (ZS.ir_out r). change (SS.ic_avail_out (trIC (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.c_rest c r))) with (ZS.ir_left r).
    change (ZS.ic_avail_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.c_rest c r)) with (ZS.ir_left r). rewrite (wrap32_small _ HR).
    destruct (Z.eqb_spec (ZS.ir_out r) (ZS.ir_left r)) as [E|E];
      destruct (Z.eqb_spec (ZS.ir_out r - ZS.ir_left r) 0) as [E'|E']; first [reflexivity | lia]. }
  assert (EC : SH.leave_need flush (trIS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.s_rest s r)) (trIC (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.c_rest c r)) (trIR r)
               = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.lv_cond flush (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.s_rest s r) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.c_rest c r) r).
  { unfold SH.leave_need, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.lv_cond. rewrite EQO. reflexivity. }
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.lv_pre_fields (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.s_rest s r) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.c_rest c r) r) as (F1 & F2 & F3 & F4 & F5 & F6).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Z_infl_top_pure.leave_res, SH.inf_leave_p. cbv zeta. cbn [ZS.w_s ZS.w_c ZS.w_r].
  change (SS.RESTORE (trW (ZS.mkW s c r))) with (SS.mkW (trIS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.s_rest s r)) (trIC (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.c_rest c r)) (trIR r)).
  cbn [SS.w_s SS.w_c SS.w_r]. rewrite EC.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.lv_cond flush (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.s_rest s r) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.c_rest c r) r) eqn:ELC.
  2:{ cbv beta iota. cbn [fst snd]. split; [split; intros X; [discriminate X | exfalso; exact (X eq_refl)] |].
      intros _. rewrite (s_leave_tail flush _ _ r HK), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.lv_fin_pre. reflexivity. }
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateRel.uw_pure, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Z_infl_top_pure.no_window. rewrite F3.
  change (SS.is_window_blk (trIS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.s_rest s r))) with (ZS.is_window_blk (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.s_rest s r)).
  destruct (ZS.is_window_blk (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.s_rest s r)) as [b0|] eqn:EB.
  - cbv beta iota. cbn [fst snd]. split; [split; intros X; [discriminate X | exfalso; exact (X eq_refl)] |].
    intros _. rewrite s_uw_core, (s_leave_tail flush _ _ r (CKL_updw _ _ r _ _ _ HK)), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.lv_fin_pre, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.lv_pre_updw.
    reflexivity.
  - destruct ans as [[b g]|].
    + cbv beta iota. cbn [fst snd]. split; [split; [intros _; discriminate | intros _; reflexivity] |].
      intros _. rewrite F4, s_uw_fresh, s_uw_core,
        (s_leave_tail flush _ _ r (CKL_updw _ _ r _ _ _ (CKL_fresh _ _ r _ _ HK))), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.lv_fin_pre, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.lv_pre_updw,
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.lv_pre_fresh.
      reflexivity.
    + cbv beta iota. cbn [fst snd]. split; [split; [intros _; discriminate | intros _; reflexivity] |].
      intros [X|X]; [exfalso; apply X; reflexivity | discriminate X].
Qed.

(** the denied window: W5's MEM return against IRealS's *)
Theorem tr_leave_den : forall s c r, LVOK s c r ->
  (let '(s', c') := GR.lv_preI (trW (ZS.mkW s c r)) in (SS.iset_mode s' SS.MEM, SS.zret_of_icall c' SI.Z_MEM_ERROR))
  = (trIS (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.lv_mem (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.s_rest s r) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.c_rest c r) r)), trZR (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.lv_mem (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.s_rest s r) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.c_rest c r) r))).
Proof.
  intros s c r HL. rewrite (s_lv_preI s c r (CKL_of s c r HL)). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflate_runA.lv_mem. reflexivity.
Qed.

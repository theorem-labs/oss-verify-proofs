(*                   (          , the sentence gate): a MULTI-SENTENCE form of Lib/Tac.post_call with Lib/StoreFast's
   transport_after_call_fast, so that a slow call return can be written as several sentences:
     l1_topen psegs m.   l1_tstep psegs.  ...  l1_tstep psegs.   l1_tclose psegs.
   l1_topen  = post_call's intros / destructs, then call_ctx_pose's disjointness context, KEPT in the proof context
               (dCC : call_ctx segs m m' X B and its dCPQ dfact facts) instead of living inside one tactic call;
   l1_tstep  = ONE iteration of transport_after_call_fast_cc's [repeat match goal with ...] (the same arms, word for word);
               a no-op when no memory fact about m is left (so extra steps are harmless);
   l1_tclose = transport_call_extra, clear dCC and the dCPQ facts, sf_unhide, and post_call's tail (clear the call facts,
               destruct_ands of the post, the ret_pc normal form).
   Nothing here changes Lib/Tac or Lib/StoreFast; the overridable tactics they call (transport_call_extra, tr_lits, tr_sb,
   disjoint_goal ...) are called by name, so a file's Local overrides apply as they do inside post_call. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Image StoreFast.
Open Scope Z_scope.

(** the rest of the callee's post, set aside between the sentences (post_call destructs it after the transport) *)
Definition l1mark (P : Prop) : Prop := P.

Ltac l1_topen segs m :=
  let ms' := fresh "ms'" in let PO := fresh "POST" in
  intros ms' PO;
  destruct_exs PO;
  let E := fresh "E" in let MUc := fresh "MUc" in let WMc := fresh "WMc" in let MIc := fresh "MI" in
  destruct PO as [E [MUc [WMc PO]]];
  first [ destruct PO as [MIc PO]; lazymatch type of PO with ?T => change T with (l1mark T) in PO end
        | rename PO into MIc ];
  subst ms';
  lazymatch type of MUc with
  | munch ?W m ?m' =>
      sf_hide_poison;
      let X := base_of_ivls W in
      diet_hull ltac:(fun hv =>
        ibs_of_call X W hv ltac:(tlia) ltac:(fun B kclear =>
          let CC := fresh "dCC" in
          assert (CC : call_ctx segs m m' X B);
          [ apply (call_ctx_intro segs W m m' X B MUc WMc);
            cbv beta iota delta [ibs_ok ib_ok opt_holds ib_l ib_h ib_L ib_U ib_PQ];
            repeat match goal with |- _ /\ _ => split end;
            first [ exact I
                  | lazymatch goal with |- ?G => lazymatch goal with Hf : dfact G |- _ => exact Hf end end
                  | reflexivity | apply Z.le_refl | symmetry; apply Z.add_0_r ]
          | ]))
  end.

(** the same, for a call cut made by hand (printf_core's [callx TAC] = [eapply evt_cut; [TAC | post_call segs m]; try fix_stk]):
    the pre-call memory m is read off the callee post's munch fact instead of being passed. Use as
    [lazymatch goal with |- evt _ _ _ => eapply evt_cut; [ TAC | ] end.  l1_topen_auto psegs.  l1_tstep psegs. ...  l1_tclose psegs.] *)
Ltac l1_topen_auto segs :=
  let ms' := fresh "ms'" in let PO := fresh "POST" in
  intros ms' PO;
  destruct_exs PO;
  let E := fresh "E" in let MUc := fresh "MUc" in let WMc := fresh "WMc" in let MIc := fresh "MI" in
  destruct PO as [E [MUc [WMc PO]]];
  first [ destruct PO as [MIc PO]; lazymatch type of PO with ?T => change T with (l1mark T) in PO end
        | rename PO into MIc ];
  subst ms';
  lazymatch type of MUc with
  | munch ?W ?m ?m' =>
      sf_hide_poison;
      let X := base_of_ivls W in
      diet_hull ltac:(fun hv =>
        ibs_of_call X W hv ltac:(tlia) ltac:(fun B kclear =>
          let CC := fresh "dCC" in
          assert (CC : call_ctx segs m m' X B);
          [ apply (call_ctx_intro segs W m m' X B MUc WMc);
            cbv beta iota delta [ibs_ok ib_ok opt_holds ib_l ib_h ib_L ib_U ib_PQ];
            repeat match goal with |- _ /\ _ => split end;
            first [ exact I
                  | lazymatch goal with |- ?G => lazymatch goal with Hf : dfact G |- _ => exact Hf end end
                  | reflexivity | apply Z.le_refl | symmetry; apply Z.add_0_r ]
          | ]))
  end.

Ltac l1_tstep segs :=
  try lazymatch goal with
  | CC : call_ctx segs ?m ?m' ?X ?B, MU : munch ?W ?m ?m', WM : wmono segs ?m ?m' |- _ =>
  match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ tr_lits H (bytes_at_transport_lit segs m m' X B A2 bs2 CC) B A2 constr:(Z.of_nat (@length byte bs2))
            | tr_sb H (bytes_at_transport_sb segs m m' X B) (bytes_at_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (@length byte bs2))
            | apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ tr_lits H (rw_cells_transport_lit segs m m' X B A2 cs2 CC) B A2 constr:(Z.of_nat (cells_size cs2))
            | tr_sb H (rw_cells_transport_sb segs m m' X B) (rw_cells_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (cells_size cs2))
            | apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ tr_lits H (ro_cells_transport_lit segs m m' X B A2 cs2 CC) B A2 constr:(Z.of_nat (cells_size cs2))
            | tr_sb H (ro_cells_transport_sb segs m m' X B) (ro_cells_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (cells_size cs2))
            | apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ tr_lits H (u8arr_transport_lit segs m m' X B A2 xs CC) B A2 constr:(Z.of_nat (@length byte xs))
            | tr_sb H (u8arr_transport_sb segs m m' X B) (u8arr_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (@length byte xs))
            | apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ tr_lits H (u32arr_transport_lit segs m m' X B A2 xs CC) B A2 constr:((4 * Z.of_nat (@length word xs))%Z)
            | tr_sb H (u32arr_transport_sb segs m m' X B) (u32arr_transport_sb0 segs m m' X B) chks_sb B X A2 constr:((4 * Z.of_nat (@length word xs))%Z)
            | apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ tr_lits H (u64arr_transport_lit segs m m' X B A2 xs CC) B A2 constr:((8 * Z.of_nat (@length word xs))%Z)
            | tr_sb H (u64arr_transport_sb segs m m' X B) (u64arr_transport_sb0 segs m m' X B) chks_sb B X A2 constr:((8 * Z.of_nat (@length word xs))%Z)
            | apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ tr_lits H (u8ro_transport_lit segs m m' X B A2 xs CC) B A2 constr:(Z.of_nat (@length byte xs))
            | tr_sb H (u8ro_transport_sb segs m m' X B) (u8ro_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (@length byte xs))
            | apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | disjoint_goal ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H;
              [ | eapply (munch_weaken W Wq m m');
                [ unfold sub_fp; cbn [outside];
                  first [ intros; Zify.zify; xlia zchecker
                        | sf_unhide; zify_prune_plain; intros; Zify.zify; xlia zchecker
                        | intros; tslia ]
                | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end
  end.

(** the generic bytes_at transport with its disjointness proof as separate sentences:
    [l1_bytes_gen_open segs.] applies bytes_at_transport to the next bytes_at fact on m and leaves the obligation
    [disjoint_from W A n] (unfolded and split into its conjuncts) as goals 2.., then each sentence [2: l1_dj1.] proves ONE
    conjunct (the top-level selector is needed: a bare sentence runs on goal 1 only). Used where l1_tstep's generic path costs
    over 2 s; the number of conjuncts is the callee footprint's interval count + 1 (the final True). *)
Ltac l1_bytes_gen_open segs :=
  lazymatch goal with
  | CC : call_ctx segs ?m ?m' ?X ?B, MU : munch ?W ?m ?m' |- _ =>
  match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      apply (bytes_at_transport segs W m m' A2 bs2) in H;
      [ | exact MU | cbv [disjoint_from fst snd]; simpl_sizes_goal; repeat match goal with |- _ /\ _ => split end ]
  end end.
(**      (B): [l1_clear_mem] clears, in the CURRENT goal only, the memory-predicate hypotheses (no lia / zify / reflexivity
    step can use them: they are not arithmetic). Used right before a side goal's lia or mseq that the same or the next
    sentence closes, so no later goal loses a fact (each goal has its own context). *)
Ltac l1_clear_mem :=
  repeat match goal with
  | H : bytes_at _ _ _ _ |- _ => clear H
  | H : wr_at _ _ _ _ |- _ => clear H
  | H : rw_cells _ _ _ _ |- _ => clear H
  | H : ro_cells _ _ _ _ |- _ => clear H
  | H : u8arr _ _ _ _ |- _ => clear H
  | H : u32arr _ _ _ _ |- _ => clear H
  | H : u64arr _ _ _ _ |- _ => clear H
  | H : u8ro _ _ _ _ |- _ => clear H
  | H : stk _ _ _ _ |- _ => clear H
  | H : munch _ _ _ |- _ => clear H
  | H : wmono _ _ _ |- _ => clear H
  | H : mem_inv _ _ |- _ => clear H
  end.
(** one disjointness conjunct (its own goal, closed here): True, or the pruned lia over a context without the memory
    predicates (     (B)) *)
Ltac l1_dj1 := first [ exact I | l1_clear_mem; tlia ].

(**       [l1_gen_open segs] = l1_tstep's GENERIC (footprint) arm for the next fact, for every fact kind with a disjointness
    obligation, picking the same fact as l1_tstep (same patterns in the same order); the obligation is left unfolded and split
    into its conjuncts as goals 2.., each then proved by its own sentence [2: l1_dj1.]. *)
Ltac l1_dj_split := cbv [disjoint_from fst snd]; simpl_sizes_goal; repeat match goal with |- _ /\ _ => split end.
Ltac l1_gen_open segs :=
  lazymatch goal with
  | CC : call_ctx segs ?m ?m' ?X ?B, MU : munch ?W ?m ?m', WM : wmono segs ?m ?m' |- _ =>
  match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ => apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | l1_dj_split ]
  | H : wr_at segs m ?A2 ?n2 |- _ => fail 1 "l1_gen_open: the next fact is wr_at (no disjointness; use l1_tstep)"
  | H : rw_cells segs m ?A2 ?cs2 |- _ => apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | l1_dj_split ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ => apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | l1_dj_split ]
  | H : u8arr segs m ?A2 ?xs |- _ => apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | l1_dj_split ]
  | H : u32arr segs m ?A2 ?xs |- _ => apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | l1_dj_split ]
  | H : u64arr segs m ?A2 ?xs |- _ => apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | l1_dj_split ]
  | H : u8ro segs m ?A2 ?xs |- _ => apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | l1_dj_split ]
  | H : stk segs m ?loq ?hiq |- _ => apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | l1_dj_split ]
  | H : munch ?Wq ?mq m |- _ => fail 1 "l1_gen_open: the next fact is munch (use l1_tstep)"
  | H : wmono segs ?mq m |- _ => fail 1 "l1_gen_open: the next fact is wmono (use l1_tstep)"
  end end.

(**       l1_tclose's four parts, one sentence each ([l1_tclose segs] = a; b; c; d, each leaving one goal) *)
Ltac l1_tclose_a segs :=
  lazymatch goal with
  | CC : call_ctx segs ?m ?m' ?X ?B, MU : munch ?W ?m ?m', WM : wmono segs ?m ?m' |- _ => transport_call_extra segs W m m' MU WM
  end.
Ltac l1_tclose_b segs :=
  lazymatch goal with
  | CC : call_ctx segs ?m ?m' ?X ?B, MU : munch ?W ?m ?m', WM : wmono segs ?m ?m' |- _ =>
      clear CC;
      repeat match goal with H : dfact (_ <= _ \/ _ <= _)%Z |- _ => clear H end;
      sf_unhide;
      clear MU WM;
      try match goal with H : mem_inv segs m |- _ => clear H end;
      try clear m
  end.
Ltac l1_tclose_c := try (match goal with P : l1mark _ |- _ => unfold l1mark in P; try destruct_ands P end).
Ltac l1_tclose_d :=
  try (lazymatch goal with
  | |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      lazymatch eval vm_compute in (andb (Z.leb 0 n) (Z.ltb n 18446744073709551616)) with
      | true => replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (apply bv_eq; vm_compute; reflexivity)
      | false => replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ])
      end
  end).
Ltac l1_tclose segs :=
  lazymatch goal with
  | CC : call_ctx segs ?m ?m' ?X ?B, MU : munch ?W ?m ?m', WM : wmono segs ?m ?m' |- _ =>
      transport_call_extra segs W m m' MU WM;
      clear CC;
      repeat match goal with H : dfact (_ <= _ \/ _ <= _)%Z |- _ => clear H end;
      sf_unhide;
      clear MU WM;
      try match goal with H : mem_inv segs m |- _ => clear H end;
      try clear m
  end;
  try (match goal with P : l1mark _ |- _ => unfold l1mark in P; try destruct_ands P end);
  try (lazymatch goal with
  | |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      lazymatch eval vm_compute in (andb (Z.leb 0 n) (Z.ltb n 18446744073709551616)) with
      | true => replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (apply bv_eq; vm_compute; reflexivity)
      | false => replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ])
      end
  end).

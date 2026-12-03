(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Arr Image StoreFast.
Open Scope Z_scope.

 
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



Ltac l1_bytes_gen_open segs :=
  lazymatch goal with
  | CC : call_ctx segs ?m ?m' ?X ?B, MU : munch ?W ?m ?m' |- _ =>
  match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      apply (bytes_at_transport segs W m m' A2 bs2) in H;
      [ | exact MU | cbv [disjoint_from fst snd]; simpl_sizes_goal; repeat match goal with |- _ /\ _ => split end ]
  end end.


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


Ltac l1_dj1 := first [ exact I | l1_clear_mem; tlia ].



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

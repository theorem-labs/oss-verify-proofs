(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac StoreFast.

Definition pc_mu (P : Prop) : Prop := P.

Ltac call_cut :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ _ _) => zh_drop_defs; eapply evt_cut
  end.

Ltac pc_intro :=
  let ms' := fresh "ms'" in let PO := fresh "POST" in
  intros ms' PO;
  destruct_exs PO;
  let E := fresh "E" in let MUc := fresh "MUc" in let WMc := fresh "WMc" in let MIc := fresh "MI" in
  destruct PO as [E [MUc [WMc PO]]];
  first [ destruct PO as [MIc PO] | rename PO into MIc ];
  subst ms';
  try destruct_ands PO;
  lazymatch type of MUc with munch ?W ?m ?m' => change (pc_mu (munch W m m')) in MUc end;
  lazymatch type of WMc with wmono ?segs ?m ?m' => change (pc_mu (wmono segs m m')) in WMc end.

Ltac pc_with k :=
  lazymatch goal with
  | MU : pc_mu (munch ?W ?m ?m'), WM : pc_mu (wmono ?segs ?m ?m') |- _ =>
      change (munch W m m') in MU; change (wmono segs m m') in WM;
      k segs W m m' MU WM;
      change (pc_mu (munch W m m')) in MU; change (pc_mu (wmono segs m m')) in WM
  end.

Ltac pc_with1 segs W m m' MU WM :=
  match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ zh_call1 bytes_at bytes_at_transport_s zh_szB segs W m m' MU WM H A2 bs2
            | apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ zh_call1 rw_cells rw_cells_transport_s zh_szC segs W m m' MU WM H A2 cs2
            | apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ zh_call1 ro_cells ro_cells_transport_s zh_szC segs W m m' MU WM H A2 cs2
            | apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ zh_call1 u8arr u8arr_transport_s zh_szB segs W m m' MU WM H A2 xs
            | apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ zh_call1 u32arr u32arr_transport_s zh_sz4 segs W m m' MU WM H A2 xs
            | apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ zh_call1 u64arr u64arr_transport_s zh_sz8 segs W m m' MU WM H A2 xs
            | apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ zh_call1 u8ro u8ro_transport_s zh_szB segs W m m' MU WM H A2 xs
            | apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | disjoint_goal ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H;
              [ | eapply (munch_weaken W Wq m m');
                [ first [ solve [ sub_fp_by_cover ]
                        | unfold sub_fp; cbn [outside];
                          first [ intros; Zify.zify; xlia zchecker
                                | sf_unhide; zify_prune_plain; intros; Zify.zify; xlia zchecker
                                | intros; tslia ] ]
                | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.

Ltac pc_fbegin := zh_gc; sf_hide_poison.

Ltac pc_fstep := pc_with ltac:(fun segs W m m' MU WM => try pc_with1 segs W m m' MU WM).
Ltac pc_fsteps := pc_with ltac:(fun segs W m m' MU WM => do 3 (try pc_with1 segs W m m' MU WM)).

Ltac pc_fend :=
  pc_with ltac:(fun segs W m m' MU WM =>
    repeat pc_with1 segs W m m' MU WM;
    transport_call_extra segs W m m' MU WM;
    sf_unhide);
  lazymatch goal with
  | MU : pc_mu (munch _ ?m _), WM : pc_mu (wmono ?segs ?m _) |- _ =>
      clear MU WM;
      try match goal with H : mem_inv segs m |- _ => clear H end;
      try clear m
  end.

Ltac pc_tag MU WM :=
  lazymatch type of MU with munch ?W ?m ?m' => change (pc_mu (munch W m m')) in MU end;
  lazymatch type of WM with wmono ?segs ?m ?m' => change (pc_mu (wmono segs m m')) in WM end.

Ltac pc_fdone :=
  pc_with ltac:(fun segs W m m' MU WM =>
    repeat pc_with1 segs W m m' MU WM;
    transport_call_extra segs W m m' MU WM;
    sf_unhide);
  lazymatch goal with
  | MU : pc_mu (munch _ ?m _), WM : pc_mu (wmono _ ?m _) |- _ => clear MU WM
  end.

Ltac pc_finish :=
  try (lazymatch goal with
  | |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      lazymatch eval vm_compute in (andb (Z.leb 0 n) (Z.ltb n 18446744073709551616)) with
      | true => replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (apply bv_eq; vm_compute; reflexivity)
      | false => replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ])
      end
  end).

Definition st_defer : Prop := True.
Ltac st_defer_on := let H := fresh "SD" in assert (H : st_defer) by exact I.
Ltac st_defer_off := match goal with H : st_defer |- _ => clear H end.
Ltac mem_after_store_opt ::=
  tryif (match goal with _ : st_defer |- _ => idtac end) then idtac else
  lazymatch goal with
  | |- evt ?segs _ (MS _ _ _ _ _ (write_to_mem ?m (wa (?A + Z.of_nat _)) _) _) =>
      match goal with
      | H : rw_cells segs m A _ |- _ => mem_after_store
      | _ => idtac
      end
  | _ => idtac
  end.

(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate FillWinF6aSE to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/FillWin6uA.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem TreeMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import FillWinMemE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DKBase6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKitA6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import FillWin6aAE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import FillWinF6aKE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac fo_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac fo_pins := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac fo_vb := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac fo_fb := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac fo_sok := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac fo_acc := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Local Ltac OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.fwa_lia ::=
  first [ (keep_arith; first [lia | Z.div_mod_to_equations; lia])
        | lia
        | Z.div_mod_to_equations; lia
        | match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.hidden ?P |- _ =>
            solve [ let H' := fresh "UH" in pose proof (H : P) as H'; first [lia | Z.div_mod_to_equations; lia] ] end ].
Local Ltac symex_read_hook ::= sh_rd.
Local Ltac symexF_acc_hook0 ::= fwf_hook.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Definition hlPCA (hd : bool) : word :=
  if hd then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fill_window + 0x2fc)) : word) else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fill_window + 0x38c)) : word).
Definition hlPCXA (hd : bool) : word :=
  if hd then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fill_window + 0x34c)) : word) else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fill_window + 0x3dc)) : word).
Definition hlRN (hd : bool) : reg := if hd then (12%bv : reg) else (13%bv : reg).
Definition hlRP (hd : bool) : reg := if hd then (13%bv : reg) else (12%bv : reg).
Definition shvw (ws m : Z) : Z := if m <? ws then 0 else m - ws.
Lemma slide_val_eqA : forall ws v, 0 <= v < 65536 -> 0 <= ws ->
  Z.land ((if v <? ws then 1 else 0) + -1) (v - ws) = shvw ws v.
Proof using .
  intros ws v Hv Hws. unfold shvw. destruct (Z.ltb_spec v ws).
  - apply Z.land_0_l.
  - apply Z.land_m1_l.
Qed.
Local Ltac side_only tac := lazymatch goal with _ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.regs_ok _ _ _ |- _ => idtac | |- _ => tac end.
Local Ltac ubs_close :=
  side_only ltac:(repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
                  first [ lia | cbn; lia | Z.div_mod_to_equations; lia ]).
Section SlideLoop.
Variable ws : Z.
Hypothesis Hws : 512 <= ws <= 32768.
Variable B : Z.
Hypothesis HB : 2 <= B /\ B < 2 ^ 63.
Variable RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Ltac hl_run pc dirs k a F pins :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst ?regs _ ?m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom] =>
  symexF s6a_segs fwCA 16%nat dirs [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EApp1 F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33))]
    pins
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 2 ^ 16)] NoRegions
    [B; k - 1; ws] NoVals (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.fam a a a a) F0'
    RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) R HR Hfr Hms; lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.acc_in _ _ => idtac | _ => fwf_clear end
  end.
Local Ltac hl_fin :=
  lazymatch goal with HR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.regs_ok _ _ _, Hfr : forall r : reg, _, Hms : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst ?R _ _ _) |- _ =>
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.fam] in Hms;
    exists R; split; [exact Hms|];
    let A10 := fresh "A10" in let A12 := fresh "A12" in let A13 := fresh "A13" in
    symex_reg HR (10%bv : reg) as A10; symex_reg HR (12%bv : reg) as A12; symex_reg HR (13%bv : reg) as A13;
    split; [rewrite A10; change (2 ^ 1) with 2; f_equal; lia|];
    split; [first [rewrite A13 | rewrite A12]; change (2 ^ 1) with 2; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small by lia; f_equal; lia|];
    split; [first [rewrite A12 | rewrite A13]; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small by lia; f_equal; lia|];
    fr_weak Hfr
  end.
Lemma hl_stepA : forall (hd : bool) regs m (g : Z -> Z) k n,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m B 2 2 n g -> (forall i, 0 <= i < n -> 0 <= g i < 65536) -> n < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m B (2 * n) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m B (2 * n) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng B (2 * n) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG B (2 * n) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (B / 2 ^ 3 + 2147450880) ((B + 2 * n - 1) / 2 ^ 3 - B / 2 ^ 3 + 1) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (B + 2 * k + -2) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs (hlRP hd) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (B + 2 * k) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs (hlRN hd) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw k ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ws -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 3 ->
  1 <= k <= n ->
  exists R, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs (hlPCA hd) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if k - 1 =? 0 then hlPCXA hd else hlPCA hd)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (B + 2 * k + -2)) (Z_to_le_bytes 2 (shvw ws (g (k - 1))))) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (B + 2 * (k - 1) + -2) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R (hlRP hd) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (B + 2 * (k - 1))
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R (hlRN hd) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (k - 1)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [10; 12; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HB Hws.
  intros hd regs m g k n Hc Hg Hn Hmap Hsh Ham HRB HRBs H10 HP HN H11 H23 H8 Hk.
  pose proof (Hg (k - 1) ltac:(lia)) as Hgk.
  assert (HF : pb (arr_init n g) (k - 1) = g (k - 1)).
  { unfold pb. rewrite arr_get_init. apply Z.mod_small. lia. }
  assert (Hrd : exists bs, rdn s6a_segs m (zw (B + (k - 1) * 2 ^ 1)) 2 = Some bs
                           /\ bytes_le_to_Z bs = pb (arr_init n g) (k - 1)).
  { eapply cell_read_at; [ replace (B + (k - 1) * 2 ^ 1) with (B + 2 * (k - 1)) by lia; exact (Hc (k - 1) ltac:(lia)) |].
    rewrite HF. change (2 ^ (8 * Z.of_nat 2)) with 65536. rewrite Z.mod_small by lia. reflexivity. }
  unfold mapped in Hmap. unfold amem_rng, SHB, HIGHMEM_LO in Ham.
  replace (B + 2 * k + -2) with (B + (k - 1) * 2 ^ 1) in H10 by lia.
  replace (B + 2 * k) with (B + (k - 1) * 2 ^ 1 + 2) in HP by lia.
  replace k with (k - 1 + 1) in HN at 1 by lia.
  replace (B + 2 * k + -2) with (B + (k - 1) * 2 ^ 1) by lia.
  replace (B + 2 * (k - 1) + -2) with (B + (k - 1) * 2 ^ 1 + -2) by lia.
  replace (B + 2 * (k - 1)) with (B + (k - 1) * 2 ^ 1) by lia.
  rewrite <- (slide_val_eqA ws (g (k - 1))) by lia. rewrite <- HF.
  destruct hd; cbn [hlPCA hlPCXA hlRP hlRN] in *; destruct (Z.eqb_spec (k - 1) 0) as [Kz|Knz].
  - hl_run ((waddr! (AddrAUS.f_fill_window + 0x2fc)) : word) [false; false; false] k (arr_init n g) 1%nat
      [(10, EAdd (EVar 32) (EShl (EVar 33) 1)); (13, EAdd (EAdd (EVar 32) (EShl (EVar 33) 1)) (ELit 2));
       (12, EAdd (EVar 33) (ELit 1)); (11, EVar 34); (23, ELit 2147450880); (8, ELit 3)].
    all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close] end. all: try solve [ubs_close].
    hl_fin.
  - hl_run ((waddr! (AddrAUS.f_fill_window + 0x2fc)) : word) [false; false; true] k (arr_init n g) 1%nat
      [(10, EAdd (EVar 32) (EShl (EVar 33) 1)); (13, EAdd (EAdd (EVar 32) (EShl (EVar 33) 1)) (ELit 2));
       (12, EAdd (EVar 33) (ELit 1)); (11, EVar 34); (23, ELit 2147450880); (8, ELit 3)].
    all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close] end. all: try solve [ubs_close].
    hl_fin.
  - hl_run ((waddr! (AddrAUS.f_fill_window + 0x38c)) : word) [false; false; false] k (arr_init n g) 2%nat
      [(10, EAdd (EVar 32) (EShl (EVar 33) 1)); (12, EAdd (EAdd (EVar 32) (EShl (EVar 33) 1)) (ELit 2));
       (13, EAdd (EVar 33) (ELit 1)); (11, EVar 34); (23, ELit 2147450880); (8, ELit 3)].
    all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close] end. all: try solve [ubs_close].
    hl_fin.
  - hl_run ((waddr! (AddrAUS.f_fill_window + 0x38c)) : word) [false; false; true] k (arr_init n g) 2%nat
      [(10, EAdd (EVar 32) (EShl (EVar 33) 1)); (12, EAdd (EAdd (EVar 32) (EShl (EVar 33) 1)) (ELit 2));
       (13, EAdd (EVar 33) (ELit 1)); (11, EVar 34); (23, ELit 2147450880); (8, ELit 3)].
    all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close] end. all: try solve [ubs_close].
    hl_fin.
Qed.
Lemma shvw_range : forall v, 0 <= v < 65536 -> 0 <= shvw ws v < 65536.
Proof using Hws. intros v Hv. unfold shvw. destruct (Z.ltb_spec v ws); lia. Qed.
Lemma hl_loopA : forall (hd : bool) cnt regs m (g : Z -> Z) k n,
  k = Z.of_nat cnt -> 1 <= k <= n -> n < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m B 2 2 n g -> (forall i, 0 <= i < n -> 0 <= g i < 65536) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m B (2 * n) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m B (2 * n) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng B (2 * n) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG B (2 * n) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (B / 2 ^ 3 + 2147450880) ((B + 2 * n - 1) / 2 ^ 3 - B / 2 ^ 3 + 1) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (B + 2 * k + -2) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs (hlRP hd) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (B + 2 * k) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs (hlRN hd) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw k ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ws -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 3 ->
  exists R m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs (hlPCA hd) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (hlPCXA hd) m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' B 2 2 n (fun i => if i <? k then shvw ws (g i) else g i)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(B, 2 * n)] m m'
    /\ (forall x, m x <> None -> m' x <> None)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [10; 12; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HB Hws.
  intros hd. induction cnt as [|cnt IH]; intros regs m g k n Hk Hkr Hn Hc Hg Hmap Hsh Ham HRB HRBs H10 HP HN H11 H23 H8;
    [lia|].
  destruct (hl_stepA hd regs m g k n Hc Hg Hn Hmap Hsh Ham HRB HRBs H10 HP HN H11 H23 H8 Hkr)
    as (R1 & Hms1 & A10 & AP & AN & Hfr1).
  pose proof (shvw_range (g (k - 1)) (Hg (k - 1) ltac:(lia))) as Hsr.
  set (m1 := wbytes m (zw (B + 2 * k + -2)) (Z_to_le_bytes 2 (shvw ws (g (k - 1))))) in *.
  assert (Hc1 : cells s6a_segs m1 B 2 2 n (fun i => if i =? k - 1 then shvw ws (g (k - 1)) else g i)).
  { subst m1. replace (B + 2 * k + -2) with (B + 2 * (k - 1)) by lia. apply cells_write_cell; try lia. exact Hc. }
  assert (Hg1 : forall i, 0 <= i < n -> 0 <= (fun i => if i =? k - 1 then shvw ws (g (k - 1)) else g i) i < 65536).
  { intros i Hi. cbn beta. destruct (i =? k - 1); [lia | apply Hg; lia]. }
  assert (Hag1 : agree_out [(B, 2 * n)] m m1).
  { subst m1. apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl|].
    apply sub_franges_here; cbn; lia. }
  assert (Hsh1 : shz0 s6a_segs m1 B (2 * n)).
  { eapply shz0_agree; [exact Hag1 | | exact Hsh].
    pose proof Ham as Ham'. unfold amem_rng, SHB, HIGHMEM_LO in Ham'. apply nogap_apart_shadow; [ | lia | lia | lia].
    intros x [Hx|[]]. unfold SHB, HIGHMEM_LO in *. lia. }
  destruct (Z.eqb_spec (k - 1) 0) as [Kz|Knz].
  - exists R1, m1. split; [exact Hms1|]. split.
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc1). intros i Hi. cbn beta.
      destruct (Z.eqb_spec i (k - 1)), (Z.ltb_spec i k); subst; try reflexivity; try lia;
      replace i with (k - 1) by lia; reflexivity. }
    split; [exact Hag1|]. split; [intros x Hx; apply wbytes_grows; exact Hx | exact Hfr1].
  - destruct (IH R1 m1 _ (k - 1) n ltac:(lia) ltac:(lia) Hn Hc1 Hg1
                 ltac:(apply mapped_wbytes; exact Hmap) Hsh1 Ham HRB HRBs
                 ltac:(rewrite A10; f_equal; lia) ltac:(rewrite AP; f_equal; lia) AN
                 ltac:(rewrite (Hfr1 11%bv eq_refl); exact H11)
                 ltac:(rewrite (Hfr1 23%bv eq_refl); exact H23)
                 ltac:(rewrite (Hfr1 8%bv eq_refl); exact H8))
      as (R2 & m' & Hms2 & Hc2 & Hag2 & Hgr2 & Hfr2).
    exists R2, m'. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split.
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc2). intros i Hi. cbn beta.
      destruct (Z.ltb_spec i (k - 1)), (Z.eqb_spec i (k - 1)), (Z.ltb_spec i k); subst; try reflexivity; try lia. }
    split; [eapply agree_out_trans; [exact Hag1 | exact Hag2]|].
    split; [intros x Hx; apply Hgr2; apply wbytes_grows; exact Hx|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.
End SlideLoop.
Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.ds_ptrs) (zp : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zs_ptrs) (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Hypothesis Hret : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Hoare.ret_ok ra.
Hypothesis HFW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMemE.fw_preE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_l_desc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_d_desc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_bl_desc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.FW_STK mem S sp p zp ds.
Hypothesis HF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWinF6aKE.FWF RNG S sp p zp ds.
Hypothesis HD2 : 2 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_head p.
Hypothesis PV2 : 2 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DKBase6a.rom_local6a ROM.
Hypothesis HUB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.SHW S p zp ds sp mem.
Hypothesis HAM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.FWAM S p zp ds sp.
Local Abbreviation W := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p).
Local Abbreviation PV := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p).
Local Abbreviation HD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_head p).
Local Abbreviation strm := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_strm p).
Local Abbreviation INP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zp_in zp).
Local Abbreviation ws := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_size ds).
Local Abbreviation hs := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_hash_size ds).
Local Abbreviation LF := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.LF S sp p ds).
Hypothesis HLFimg : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges LF x -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DKBase6a.IMG6A_LO <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DKBase6a.IMG6A_HI -> False.
Local Abbreviation RI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.CSTL ds).
Local Abbreviation LREGSA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.LREGSA S sp).
Local Abbreviation LREGSP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.LREGSP S sp).
Local Abbreviation FWX := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.FWX sp).
Local Abbreviation SHW_RI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.SHW_RI mem S sp p zp ds ra regs0 ROM HFW HSHW HAM HLFimg).
Local Abbreviation RI_slid := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.RI_slid mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation FWX_write_other := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.FWX_write_other mem S sp p zp ds HFW).
Local Ltac open_fw := open_fwpreE HFW;
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.FW_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.FW_FRAME, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ReadBufK6a.RB_FR6A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in *.
Local Ltac open_slots H :=
  repeat match type of H with
         | ?A /\ ?B => let C := fresh "SL" in destruct H as [C H]; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell in C
         end.
Lemma sl3A : forall regs m s,
  RI m s -> CSTL s -> LREGSP regs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ws ->
  exists R, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fill_window + 0x34c)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fill_window + 0x38c)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ LREGSP R /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (PV + 2 * ws + -2) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (PV + 2 * ws) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 13 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ws
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ws
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [10; 12; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW HUB PV2.
  intros regs m s HRI HK HL H11. open_fw.
  pose proof HUB as HUB'. destruct HUB' as [US8 US1 UST1 UST8 UHD2 UPV2 UINP].
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof HL as (((P2 & P8 & P9 & P19 & P23 & P24 & P25 & P26 & P27) & P1) & P18 & P20 & P22).
  pose proof HRI as (Hz & _).
  pose proof (SHW_RI _ _ HRI) as (_ & _ & SSS & _). unfold dsl_SIZE in SSS.
  cellS Hz dsl_prev C112. unfold cell in C112.
  clear HROM. fwa_hide.
  let pins := eval vm_compute in (LPP ++ [(11, EVar 39)]) in
  fwf_ensure HF HFW; symexF_open s6a_segs fwCA 20%nat [false; false; false; false]
    [RVal (ELit 0); RVal (EVar 35)] pins
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
     (38%nat, 2 ^ 64); (39%nat, 32769); (40%nat, 65537)] NoRegions
    [S; sp; W; PV; HD; strm; INP; ws; hs] NoVals (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
    RNG (mkst regs ((waddr! (AddrAUS.f_fill_window + 0x34c)) : word) m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end.
  6: fo_acc. 5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.
  all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close] end. all: try solve [ubs_close].
  fwa_unhide.
  exists R. split; [exact Hms|].
  split; [eapply FillWin6aAE.LREGSP_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (10%bv : reg) as A10. symex_reg HR (12%bv : reg) as A12. symex_reg HR (13%bv : reg) as A13.
  symex_reg HR (11%bv : reg) as A11.
  split; [rewrite A10; change (2 ^ 1) with 2; f_equal; lia|].
  split; [rewrite A12; change (2 ^ 1) with 2; f_equal; lia|].
  split; [rewrite A13; rewrite ?Z.mod_small by lia; f_equal; lia|].
  split; [rewrite A11; rewrite ?Z.mod_small by lia; f_equal; lia|].
  fr_weak Hfr.
Qed.
Lemma hsxA : forall regs m s more,
  RI m s -> CSTL s -> FWX m more -> LREGSP regs -> 0 <= more <= 2 * ws ->
  exists R m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fill_window + 0x3dc)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fill_window + 0x404)) : word) m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ RI m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_slid s 1) /\ FWX m' more /\ LREGSP R /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (ws + more)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [10; 11; 12; 15]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW PV2 ROM_local.
  intros regs m s more HRI HK HX HL Hm. open_fw.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof HL as (((P2 & P8 & P9 & P19 & P23 & P24 & P25 & P26 & P27) & P1) & P18 & P20 & P22).
  pose proof HRI as (Hz & _ & Hfl & _ & MS & _). unfold mapped, dsl_SIZE in MS.
  destruct Hfl as [Hfl1 Hfl2]. unfold FillWin6aAE.fl_list1, FillWin6aAE.fl_list2 in Hfl1, Hfl2.
  cbn [FillWin6aAE.slots] in Hfl1, Hfl2. open_slots Hfl1. open_slots Hfl2.
  pose proof HX as HX'. unfold FillWin6aAE.FWX, FillWin6aAE.fx_list in HX'. cbn [FillWin6aAE.slots] in HX'.
  destruct HX' as (X1 & _). unfold cell in X1.
  pose proof (SHW_RI _ _ HRI) as (_ & _ & SSS & _). unfold dsl_SIZE in SSS.
  pose proof HAM as (AMS & _). unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in AMS.
  apart_ofE HFW 0%nat 1%nat.
  pose proof (RI_slid m s 1 HRI HK) as Rs.
  clear HROM. fwa_hide.
  let pins := eval vm_compute in LPP in
  fwf_ensure HF HFW; symexF_open s6a_segs fwCA 12%nat [false]
    [RVal (EAdd (EVar 32) (ELit 5960)); RVal (ELit 0); RVal (EVar 35); RVal (EVar 34)] pins
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 17); (35%nat, 32769)] NoRegions
    [S; sp; more; ws] NoVals (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
    RNG (mkst regs ((waddr! (AddrAUS.f_fill_window + 0x3dc)) : word) m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end.
  6: fo_acc. 5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.
  all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close] end. all: try solve [ubs_close].
  fwa_unhide.
  eexists R, _. split; [exact Hms|].
  split; [exact Rs|].
  split; [apply FWX_write_other; [exact HX | lia | rewrite ?length_Z_to_le_bytes; lia | rewrite ?length_Z_to_le_bytes; lia]|].
  split; [eapply FillWin6aAE.LREGSP_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (15%bv : reg) as A15. rewrite ?szwrap32_small in A15 by lia.
  split; [rewrite A15; f_equal; lia | fr_weak Hfr].
Qed.
End Walk.
End FXG.

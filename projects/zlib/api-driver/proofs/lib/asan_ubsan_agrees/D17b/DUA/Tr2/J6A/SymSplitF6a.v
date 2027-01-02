(*           SymSplitF6a (shared helper for the C5 DUA walks,          ; statement-free: Ltac and one tag Definition;
   the engine E1/SymEx2F unchanged). E1/SymEx2F's `symexF` runs a footprint walk by vm_compute and proves every side
   condition it collected (six assertions: scs / pins / vb / fb / rg / accs, one symex_auto or symexF_acc per conjunct)
   inside ONE sentence. This text cuts it, as       's L1SymSplitE1 cuts SymEx2Tac's `symex`:

   symF_open = `symexF` word for word (E1/SymEx2F.v l.337-417) with its six assertions left OPEN as goals 1-6 (scs, pins,
     vb, fb, rg, accs) and the main branch (run_accs by vm_compute, symexF_sound, R HR Hfr Hms) finished in the same
     sentence. Same arguments as symexF. The idea is          's symex_open (G06 Ifw1         ,     ), as renamed by
            (l1sx_open).
   symF_ob_sc .. symF_ob_acc = what symexF runs in each assert branch, word for word. One sentence per assertion, last
     goal first:  6: symF_ob_acc. 5: symF_ob_sok. 4: symF_ob_fb. 3: symF_ob_vb. 2: symF_ob_pins. 1: symF_ob_sc.
   For an assertion still too slow in one sentence (      's cut / go, L1SymSplitE1): symF_cut_<a> runs the
     deterministic part of symF_ob_<a> (unfold / cbn / split into conjuncts) and leaves each conjunct goal TAGGED
     (symF_todo k G); symF_go untags one goal and runs the rest of symF_ob_<a> on it. With K conjuncts, for goal j:
       j: symF_cut_vb.  (j+K-1): symF_go.  ..  j: symF_go.
     Goals after the block do not move. A wrong number fails at once: symF_go needs a tag. Whatever symexF leaves open
     stays open in symexF's order (scs, pins, vb, fb, rg, accs leftovers, then the main goal), each in the context
     symexF proves it in. symexF_acc's hooks (symexF_acc_hook0 / symexF_acc_hook, redefined with ::= by a walk text) are
     called by name, so a walk's redefinition applies here too. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
Import ListNotations.
Local Open Scope Z_scope.

Definition symF_todo (k : nat) (P : Prop) : Prop := P.

(* symexF (E1/SymEx2F.v l.337-417) with each `[ <closer> | ...` turned into `[ idtac | ...` *)
Ltac symF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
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

(* the six assert branches of symexF, word for word *)
Ltac symF_ob_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
Ltac symF_ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Ltac symF_ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Ltac symF_ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Ltac symF_ob_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Ltac symF_ob_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.

(* the cut forms: symF_cut_<a> = symF_ob_<a> up to its per-conjunct tail, each conjunct tagged; symF_go = the tail on one
   tagged goal (kind 0-2: symex_auto; 3: the fb prefix, then symex_auto; 4: the rg prefix, then symex_auto;
   5: cbv beta iota; symex_cbn; try symexF_acc) *)
Ltac symF_tag k := lazymatch goal with |- ?G => change (symF_todo k G) end.
Ltac symF_cut_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symF_tag O.
Ltac symF_cut_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symF_tag (S O).
Ltac symF_cut_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symF_tag (S (S O)).
Ltac symF_cut_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symF_tag (S (S (S O))).
Ltac symF_cut_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  symF_tag (S (S (S (S O)))).
Ltac symF_cut_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symF_tag (S (S (S (S (S O))))).
Ltac symF_go :=
  lazymatch goal with
  | |- symF_todo ?k ?G =>
      change G;
      lazymatch k with
      | O => symex_auto
      | S O => symex_auto
      | S (S O) => symex_auto
      | S (S (S O)) => try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto
      | S (S (S (S O))) => try (split; [lia|]); try (split; [lia|]); symex_auto
      | S (S (S (S (S O)))) => cbv beta iota; symex_cbn; try symexF_acc
      end
  end.

(*        L1SymSplitE1 (shared helper,               ; statement-free; the engine E1/SymEx2Tac unchanged).
   ENGINE rows: E1/SymEx2Tac's `symex` runs the walk by vm_compute and proves every side condition it collected (its five
   assertions scs / pins / vb / fb / rg, one symex_auto per conjunct) inside ONE sentence. This text cuts it:

   l1sx_open =          's symex_open (G06 Ifw1          / Ifw3         ,     ), word for word: `symex` with its five
     assertions left OPEN as goals 1-5 (scs, pins, vb, fb, rg) and the main branch (symex_sound, R HR Hfr Hms) finished in
     the same sentence. Same arguments as symex.
   l1sx_ob_sc .. l1sx_ob_sok =          's ob_sc .. ob_sok, word for word: what symex runs in each assert branch. One
     sentence per assertion, last goal first:  5: l1sx_ob_sok. 4: l1sx_ob_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_ob_sc.
         's extension, for an assertion that is still too slow in one sentence: l1sx_cut_<a> runs the deterministic part of
     ob_<a> (unfold / cbn / split into conjuncts) and leaves each conjunct goal TAGGED (l1sx_todo k G); l1sx_go untags one
     goal and runs the rest of ob_<a> on it (symex_auto, after the fb / rg prefixes). With K conjuncts, for goal j:
       j: l1sx_cut_sc.  (j+K-1): l1sx_go.  ..  j: l1sx_go.
     Goals after the block do not move, so going 5 -> 1 each block needs only its own K (a       prints it). A wrong
     number fails at once: l1sx_go needs a tag. The goals symex leaves stay in symex's order (scs, pins, vb, fb, rg
     leftovers, then the main goal); every side goal is proved in the context symex proves it in. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac.
Import ListNotations.
Local Open Scope Z_scope.

Definition l1sx_todo (k : nat) (P : Prop) : Prop := P.

(*          's symex_open (Ifw1 41f24d76 l.204-255), renamed *)
Ltac l1sx_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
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
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let fbv := eval vm_compute in (c_fb C) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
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
          | assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.

(*          's ob_sc .. ob_sok (Ifw1 41f24d76 l.256-294), renamed *)
Ltac l1sx_ob_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
Ltac l1sx_ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Ltac l1sx_ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Ltac l1sx_ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Ltac l1sx_ob_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.

(*         the cut forms. l1sx_cut_<a> = l1sx_ob_<a> up to its per-conjunct tail, each conjunct tagged; l1sx_go = the
   tail on one tagged goal (kind 0-2: symex_auto; 3: the fb prefix, then symex_auto; 4: the rg prefix, then symex_auto) *)
Ltac l1sx_tag k := lazymatch goal with |- ?G => change (l1sx_todo k G) end.
Ltac l1sx_cut_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; l1sx_tag O.
Ltac l1sx_cut_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; l1sx_tag (S O).
Ltac l1sx_cut_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; l1sx_tag (S (S O)).
Ltac l1sx_cut_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; l1sx_tag (S (S (S O))).
Ltac l1sx_cut_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  l1sx_tag (S (S (S (S O)))).
Ltac l1sx_go :=
  lazymatch goal with
  | |- l1sx_todo ?k ?G =>
      change G;
      lazymatch k with
      | O => symex_auto
      | S O => symex_auto
      | S (S O) => symex_auto
      | S (S (S O)) => try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto
      | S (S (S (S O))) => try (split; [lia|]); try (split; [lia|]); symex_auto
      end
  end.

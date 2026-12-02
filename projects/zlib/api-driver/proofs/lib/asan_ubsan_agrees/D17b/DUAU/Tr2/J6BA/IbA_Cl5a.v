








From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl1b.
(* zlib 1.4 (                       ): in()'s refusal here goes to CODELENS' stub + 0x2734 (IbA_Cl1b.pcb_innull3) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbIn6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbIn6aW.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac refold :=
  try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end);
  try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
         replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end).

Definition r18_H : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x1130)).
Definition r18_R : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x1144)).
Definition r18_D : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x1268)).
Definition r18H_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [r18_H] [].
Definition r18D_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [r18_D] [].
Definition r18HD_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [r18_H; r18_D] [].
Definition r18I_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in] [].
(* BOTH (b3): the refusal goes to the plain stub + 0x2900 (IbIn6aW.pcb_innull) *)
Definition r18N_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbIn6aW.pcb_innull] [].

(** from decoded with here.val = 18 (BOTH: here in a2 = x12, no table read): enough bits (skip) or into the
    loop; s10 = x26 = here.bits + 7 *)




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
Local Ltac obF_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac obF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_vb :=
  cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac obF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obF_acc :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.

Local Ltac obF_sc_A := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac obF_sc_B := symex_cbn; symex_auto.
Local Ltac obF_acc_A := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac obF_acc_B := cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac obF_vb_A := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac obF_vb_B := try exact I; symex_auto.
Local Ltac obF_fb_A := cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac obF_fb_B := try exact I; try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac obF_sok_A := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac obF_sok_B := try exact I; unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obF_pins_A := cbn [pins_ok]; repeat match goal with | |- context [reg_of_nat (Z.to_nat ?z)] => let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in change (reg_of_nat (Z.to_nat z)) with n end; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac obF_pins_B := try exact I; symex_auto.
Section Entry.
  Variables (M : word -> option byte) (R : bvmap 5 word) (hb bits c : Z).
  Hypothesis H12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw c.
  Hypothesis H19 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hb.
  Hypothesis H18 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis Hc : 0 <= c < 2 ^ 32.
  Hypothesis Hhb : 0 <= hb <= 7.
  Hypothesis Hb : 0 <= bits < 64.
  (* BOTH (b3), edition 2: the template's premise `18 <= val` (my first edition said `= 18`) *)
  Hypothesis Hv : 18 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val c.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.

  Local Ltac pre :=
    assert (Ev : c / 2 ^ 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val c)
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_val_eq; change (2 ^ 16) with 65536; symmetry; apply Z.mod_small;
          split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (E20 : 1 <= c / 2 ^ 20)
      by (change (2 ^ 20) with (2 ^ 16 * 2 ^ 4); rewrite <- Z.div_div by lia; rewrite Ev;
          apply Z.div_le_lower_bound; lia);
    assert (E20u : c / 2 ^ 20 < 2 ^ 12) by (apply Z.div_lt_upper_bound; lia).

  Lemma r18_skip : hb + 7 <= bits ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl1a.cl_C) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw r18_D) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hb + 7)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using H12 H18 H19 Hb Hc Hhb Hv.
    intros Hcmp. pre. unfold cl_C, r18_D.
    symexF_open s6a_segs r18D_C 20%nat [true; false; true; true] (@nil (option expr))
      [(12, EVar 32%nat); (20, EVar 33%nat); (21, EVar 34%nat)]
      [(32%nat, 2^32); (33%nat, 8); (34%nat, 64)]
      NoRegions [c; hb; bits] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflateBack + 0xf60))) M s6a_rom) R' HR Hfr Hms.
    6: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    4: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
    3: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    2: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
    1: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-SKIP18" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-SKIP18" T end; fail]|].
    split; [symex_reg HR (26%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia]| fr_done Hfr].
  Qed.

  Lemma r18_loop : bits < hb + 7 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl1a.cl_C) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw r18_H) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hb + 7)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using H12 H18 H19 Hb Hc Hhb Hv.
    intros Hcmp. pre. unfold cl_C, r18_H.
    symexF_open s6a_segs r18H_C 20%nat [true; false; true; false] (@nil (option expr))
      [(12, EVar 32%nat); (20, EVar 33%nat); (21, EVar 34%nat)]
      [(32%nat, 2^32); (33%nat, 8); (34%nat, 64)]
      NoRegions [c; hb; bits] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflateBack + 0xf60))) M s6a_rom) R' HR Hfr Hms.
    6: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    4: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
    3: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    2: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
    1: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LOOP18" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LOOP18" T end; fail]|].
    split; [symex_reg HR (26%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia]| fr_done Hfr].
  Qed.

End Entry.

(** have = 0 at the loop's head (BOTH): in(in_desc from frame 456, &next = a7) through frame 448's pointer *)
Lemma r18_call : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF CP : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 ->
  0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 -> 0 <= CP < 2 ^ 63 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 456) 8 CP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 448) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw r18_H) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw CP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw r18_R
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 10; 11; 12]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof using.
  intros RNG M R FA NF CP H9 H23 H21 HFA HNF HC C456 C448 FpF. unfold r18_H, r18_R.
  symexF_open s6a_segs r18I_C 20%nat [false] [RVal (EVar 34%nat); RVal (ELit AddrAU.f_ib_in)]
    [(9, EVar 32%nat); (17, EVar 33%nat); (24, ELit 0)]
    [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^63)]
    NoRegions [FA; NF + 32; CP] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x1130))) M s6a_rom) R' HR Hfr Hms.
  6: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc_A end).
  7: try obF_acc_B.
  6: try obF_acc_B.
  5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  4: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  3: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  2: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  1: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CALL18" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CALL18" T end; fail]|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** in() returned 0 (BOTH): the return leg reloads t6 / t5 from frames 264 / 272, t4 = s11, t3 = 2, a7 from frame
    472, s8 = 0; to the plain refusal stub *)
Lemma r18_ret_fail : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF T1 V264 V272 : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T1 ->
  0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 -> 0 <= T1 < 2 ^ 64 -> 0 <= V264 < 2 ^ 64 -> 0 <= V272 < 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 264) 8 V264 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 272) 8 V272 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 472) 8 (NF + 32) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw r18_R) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbIn6aW.pcb_innull) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [17; 24; 28; 29; 30; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof using.
  intros RNG M R FA NF T1 V264 V272 H9 H10 H27 HFA HNF HT1 HV1 HV2 C264 C272 C472 FpF. unfold r18_R, IbIn6aW.pcb_innull.
  symexF_open s6a_segs r18N_C 14%nat [false] [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 33%nat)]
    [(9, EVar 32%nat); (10, ELit 0); (27, EVar 34%nat)]
    [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^64); (35%nat, 2^64); (36%nat, 2^64)]
    NoRegions [FA; NF + 32; T1; V264; V272] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x1144))) M s6a_rom) R' HR Hfr Hms.
  6: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc_A end).
  8: try obF_acc_B.
  7: try obF_acc_B.
  6: try obF_acc_B.
  5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
  4: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  3: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
  2: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  1: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RFAIL18" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-RFAIL18" T end; fail]|].
  split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (17%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (28%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** one byte b at next x (an input range [P, P + L) with shz shadow) *)
Section Pull.
  Variables (M : word -> option byte) (R : bvmap 5 word) (NF x b P L need : Z).
  Hypothesis H24 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis H20 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw need.
  Hypothesis HNF : 0 < NF < 2 ^ 47.
  Hypothesis Hbb : 0 <= b < 256.
  Hypothesis Hneed : 0 <= need <= 14.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= x < P + L.
  (* BOTH (b3): the UBSan check `bgeu next + 1,2`: next is not null *)
  Hypothesis Hx0 : 0 < x.
  Hypothesis AmP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng P L.
  Hypothesis AmN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng NF 64.
  Hypothesis DPN : P + L <= NF + 32 \/ NF + 40 <= P.
  Hypothesis Zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M P L.
  Hypothesis Cnx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (NF + 32) 8 x.
  Hypothesis Cb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M x 1 b.
  Hypothesis WN : forall y : word, NF + 32 <= bv_unsigned y < NF + 40 -> M y <> None.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (NF + 32) 8.
  Hypothesis FpNs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ((NF + 32) / 2 ^ 3 + 2147450880) 1.
  Hypothesis FpP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P L.
  Hypothesis FpPs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre bt :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H24;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range x ltac:(lia)) as Rx; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in Rx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in Rx;
    pose proof (Z.pow_pos_nonneg 2 bt ltac:(lia)) as P0;
    pose proof (Z.pow_le_mono_r 2 bt 13 ltac:(lia) ltac:(lia)) as P13;
    assert (BB : 0 <= b * 2 ^ bt < 2 ^ 21) by nia.

  Lemma r18_more : forall hd bt have,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2 ->
    0 <= hd < 2 ^ bt -> 0 <= bt -> bt < need -> 0 < have < 2 ^ 31 ->
    bt + 8 < need ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw r18_H) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw r18_H) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (b * 2 ^ bt + hd) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bt + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bt + 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (have - 1)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 18; 21; 24; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using AmN AmP Cb Cnx DPN FpN FpP FpPs H20 H24 HL HNF HP HPL Hbb Hneed Hx Hx0 WN Zp.
    intros hd bt have H26 H18 H25 Hc H17 H28 Hh Hb0 Hbn Hc2 Hcond. pre bt. unfold r18_H, r18_H.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF_open s6a_segs r18HD_C 60%nat [true; true; true; false; true]
        [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
        [(23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 34%nat); (18, EVar 34%nat); (24, EVar 35%nat);
         (17, EVar 32%nat); (28, ELit 2); (26, EVar 39%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8);
         (39%nat, 15)]
        NoRegions [NF + 32; hd; bt; have; x; b; 0; need] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x1130))) M s6a_rom) R' HR Hfr Hms.
      6: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc_A end).
      9: try obF_acc_B.
      8: try obF_acc_B.
      7: try obF_acc_B.
      6: try obF_acc_B.
      5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      4: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
      3: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
      2: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
      1: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
      all: try exact Rk.
      all: try (rewrite ?zalu_sll_small by lia).
      all: refold.
      all: try symexF_acc.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-M180" G end.
      exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-M180" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [reflexivity | rewrite ?zalu_sll_small by lia; f_equal; lia | match goal with |- ?G => idtac "G25-M180" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G21-M180" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G18-M180" G end; fail]|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G24-M180" G end; fail]| fr_done Hfr].
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF_open s6a_segs r18HD_C 60%nat [true; true; true; true; true; true]
        [RVal (EVar 36%nat); RVal (EVar 38%nat); RVal (EVar 37%nat)]
        [(23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 34%nat); (18, EVar 34%nat); (24, EVar 35%nat);
         (17, EVar 32%nat); (28, ELit 2); (26, EVar 39%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8);
         (39%nat, 15)]
        NoRegions [NF + 32; hd; bt; have; x; b; k; need] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x1130))) M s6a_rom) R' HR Hfr Hms.
      6: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc_A end).
      9: try obF_acc_B.
      8: try obF_acc_B.
      7: try obF_acc_B.
      6: try obF_acc_B.
      5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      4: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
      3: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
      2: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
      1: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
      all: try exact Rk.
      all: try (rewrite ?zalu_sll_small by lia).
      all: refold.
      all: try symexF_acc.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-M181" G end.
      exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-M181" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [reflexivity | rewrite ?zalu_sll_small by lia; f_equal; lia | match goal with |- ?G => idtac "G25-M181" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G21-M181" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G18-M181" G end; fail]|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G24-M181" G end; fail]| fr_done Hfr].
  Qed.

  Lemma r18_done : forall hd bt have,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2 ->
    0 <= hd < 2 ^ bt -> 0 <= bt -> bt < need -> 0 < have < 2 ^ 31 ->
    need <= bt + 8 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw r18_H) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw r18_D) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (b * 2 ^ bt + hd) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bt + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bt + 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (have - 1)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 18; 21; 24; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using AmN AmP Cb Cnx DPN FpN FpP FpPs H20 H24 HL HNF HP HPL Hbb Hneed Hx Hx0 WN Zp.
    intros hd bt have H26 H18 H25 Hc H17 H28 Hh Hb0 Hbn Hc2 Hcond. pre bt. unfold r18_H, r18_D.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF_open s6a_segs r18HD_C 60%nat [true; true; true; false; false]
        [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
        [(23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 34%nat); (18, EVar 34%nat); (24, EVar 35%nat);
         (17, EVar 32%nat); (28, ELit 2); (26, EVar 39%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8);
         (39%nat, 15)]
        NoRegions [NF + 32; hd; bt; have; x; b; 0; need] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x1130))) M s6a_rom) R' HR Hfr Hms.
      6: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc_A end).
      9: try obF_acc_B.
      8: try obF_acc_B.
      7: try obF_acc_B.
      6: try obF_acc_B.
      5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      4: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
      3: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
      2: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
      1: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
      all: try exact Rk.
      all: try (rewrite ?zalu_sll_small by lia).
      all: refold.
      all: try symexF_acc.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-D180" G end.
      exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-D180" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [reflexivity | rewrite ?zalu_sll_small by lia; f_equal; lia | match goal with |- ?G => idtac "G25-D180" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G21-D180" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G18-D180" G end; fail]|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G24-D180" G end; fail]| fr_done Hfr].
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF_open s6a_segs r18HD_C 60%nat [true; true; true; true; true; false]
        [RVal (EVar 36%nat); RVal (EVar 38%nat); RVal (EVar 37%nat)]
        [(23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 34%nat); (18, EVar 34%nat); (24, EVar 35%nat);
         (17, EVar 32%nat); (28, ELit 2); (26, EVar 39%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8);
         (39%nat, 15)]
        NoRegions [NF + 32; hd; bt; have; x; b; k; need] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x1130))) M s6a_rom) R' HR Hfr Hms.
      6: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc_A end).
      9: try obF_acc_B.
      8: try obF_acc_B.
      7: try obF_acc_B.
      6: try obF_acc_B.
      5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      4: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
      3: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
      2: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
      1: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
      all: try exact Rk.
      all: try (rewrite ?zalu_sll_small by lia).
      all: refold.
      all: try symexF_acc.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-D181" G end.
      exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-D181" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [reflexivity | rewrite ?zalu_sll_small by lia; f_equal; lia | match goal with |- ?G => idtac "G25-D181" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G21-D181" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G18-D181" G end; fail]|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G24-D181" G end; fail]| fr_done Hfr].
  Qed.

  Lemma r18_ret_more : forall hd bt n FA T1 V264 V272,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T1 ->
    0 <= hd < 2 ^ bt -> 0 <= bt -> bt < need -> 0 < n < 2 ^ 31 -> 0 < FA < 2 ^ 59 ->
    0 <= T1 < 2 ^ 64 -> 0 <= V264 < 2 ^ 64 -> 0 <= V272 < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 264) 8 V264 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 272) 8 V272 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 472) 8 (NF + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504 ->
    bt + 8 < need ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw r18_R) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw r18_H) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (b * 2 ^ bt + hd) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bt + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bt + 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (n - 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T1
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw V272 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw V264
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 17; 18; 21; 24; 25; 28; 29; 30; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using AmN AmP Cb Cnx DPN FpN FpP FpPs H20 H24 HL HNF HP HPL Hbb Hneed Hx Hx0 WN Zp.
    intros hd bt n FA T1 V264 V272 H26 H18 H25 H10 H9 H27 Hh Hb0 Hbn Hc2 HFA HT1 HV1 HV2 C264 C272 C472 FpF Hcond. pre bt. unfold r18_R, r18_H.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF_open s6a_segs r18HD_C 60%nat [true; true; true; false; true]
        [RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 32%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
        [(9, EVar 40%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 34%nat); (18, EVar 34%nat);
         (10, EVar 35%nat); (27, EVar 41%nat); (26, EVar 39%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8);
         (39%nat, 15); (40%nat, 2^59); (41%nat, 2^64); (42%nat, 2^64); (43%nat, 2^64)]
        NoRegions [NF + 32; hd; bt; n; x; b; 0; need; FA; T1; V264; V272] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x1144))) M s6a_rom) R' HR Hfr Hms.
      6: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc_A end).
      12: try obF_acc_B.
      11: try obF_acc_B.
      10: try obF_acc_B.
      9: try obF_acc_B.
      8: try obF_acc_B.
      7: try obF_acc_B.
      6: try obF_acc_B.
      5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      4: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
      3: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
      2: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
      1: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
      all: try exact Rk.
      all: try (rewrite ?zalu_sll_small by lia).
      all: refold.
      all: try symexF_acc.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RM180" G end.
      exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-RM180" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [reflexivity | rewrite ?zalu_sll_small by lia; f_equal; lia | match goal with |- ?G => idtac "G25-RM180" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G21-RM180" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G18-RM180" G end; fail]|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G24-RM180" G end; fail]|].
      split; [symex_reg HR (17%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G17-RM180" G end; fail]|].
      split; [symex_reg HR (28%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G28-RM180" G end; fail]|].
      split; [symex_reg HR (29%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G29-RM180" G end; fail]|].
      split; [symex_reg HR (30%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G30-RM180" G end; fail]|].
      split; [symex_reg HR (31%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G31-RM180" G end; fail]| fr_done Hfr].
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF_open s6a_segs r18HD_C 60%nat [true; true; true; true; true; true]
        [RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 32%nat); RVal (EVar 36%nat); RVal (EVar 38%nat); RVal (EVar 37%nat)]
        [(9, EVar 40%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 34%nat); (18, EVar 34%nat);
         (10, EVar 35%nat); (27, EVar 41%nat); (26, EVar 39%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8);
         (39%nat, 15); (40%nat, 2^59); (41%nat, 2^64); (42%nat, 2^64); (43%nat, 2^64)]
        NoRegions [NF + 32; hd; bt; n; x; b; k; need; FA; T1; V264; V272] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x1144))) M s6a_rom) R' HR Hfr Hms.
      6: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc_A end).
      12: try obF_acc_B.
      11: try obF_acc_B.
      10: try obF_acc_B.
      9: try obF_acc_B.
      8: try obF_acc_B.
      7: try obF_acc_B.
      6: try obF_acc_B.
      5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      4: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
      3: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
      2: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
      1: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
      all: try exact Rk.
      all: try (rewrite ?zalu_sll_small by lia).
      all: refold.
      all: try symexF_acc.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RM181" G end.
      exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-RM181" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [reflexivity | rewrite ?zalu_sll_small by lia; f_equal; lia | match goal with |- ?G => idtac "G25-RM181" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G21-RM181" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G18-RM181" G end; fail]|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G24-RM181" G end; fail]|].
      split; [symex_reg HR (17%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G17-RM181" G end; fail]|].
      split; [symex_reg HR (28%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G28-RM181" G end; fail]|].
      split; [symex_reg HR (29%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G29-RM181" G end; fail]|].
      split; [symex_reg HR (30%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G30-RM181" G end; fail]|].
      split; [symex_reg HR (31%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G31-RM181" G end; fail]| fr_done Hfr].
  Qed.

  Lemma r18_ret_done : forall hd bt n FA T1 V264 V272,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T1 ->
    0 <= hd < 2 ^ bt -> 0 <= bt -> bt < need -> 0 < n < 2 ^ 31 -> 0 < FA < 2 ^ 59 ->
    0 <= T1 < 2 ^ 64 -> 0 <= V264 < 2 ^ 64 -> 0 <= V272 < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 264) 8 V264 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 272) 8 V272 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 472) 8 (NF + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504 ->
    need <= bt + 8 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw r18_R) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw r18_D) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (b * 2 ^ bt + hd) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bt + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bt + 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (n - 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T1
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw V272 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw V264
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 17; 18; 21; 24; 25; 28; 29; 30; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using AmN AmP Cb Cnx DPN FpN FpP FpPs H20 H24 HL HNF HP HPL Hbb Hneed Hx Hx0 WN Zp.
    intros hd bt n FA T1 V264 V272 H26 H18 H25 H10 H9 H27 Hh Hb0 Hbn Hc2 HFA HT1 HV1 HV2 C264 C272 C472 FpF Hcond. pre bt. unfold r18_R, r18_D.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF_open s6a_segs r18HD_C 60%nat [true; true; true; false; false]
        [RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 32%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
        [(9, EVar 40%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 34%nat); (18, EVar 34%nat);
         (10, EVar 35%nat); (27, EVar 41%nat); (26, EVar 39%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8);
         (39%nat, 15); (40%nat, 2^59); (41%nat, 2^64); (42%nat, 2^64); (43%nat, 2^64)]
        NoRegions [NF + 32; hd; bt; n; x; b; 0; need; FA; T1; V264; V272] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x1144))) M s6a_rom) R' HR Hfr Hms.
      6: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc_A end).
      12: try obF_acc_B.
      11: try obF_acc_B.
      10: try obF_acc_B.
      9: try obF_acc_B.
      8: try obF_acc_B.
      7: try obF_acc_B.
      6: try obF_acc_B.
      5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      4: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
      3: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
      2: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
      1: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
      all: try exact Rk.
      all: try (rewrite ?zalu_sll_small by lia).
      all: refold.
      all: try symexF_acc.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RD180" G end.
      exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-RD180" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [reflexivity | rewrite ?zalu_sll_small by lia; f_equal; lia | match goal with |- ?G => idtac "G25-RD180" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G21-RD180" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G18-RD180" G end; fail]|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G24-RD180" G end; fail]|].
      split; [symex_reg HR (17%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G17-RD180" G end; fail]|].
      split; [symex_reg HR (28%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G28-RD180" G end; fail]|].
      split; [symex_reg HR (29%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G29-RD180" G end; fail]|].
      split; [symex_reg HR (30%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G30-RD180" G end; fail]|].
      split; [symex_reg HR (31%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G31-RD180" G end; fail]| fr_done Hfr].
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF_open s6a_segs r18HD_C 60%nat [true; true; true; true; true; false]
        [RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 32%nat); RVal (EVar 36%nat); RVal (EVar 38%nat); RVal (EVar 37%nat)]
        [(9, EVar 40%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 34%nat); (18, EVar 34%nat);
         (10, EVar 35%nat); (27, EVar 41%nat); (26, EVar 39%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8);
         (39%nat, 15); (40%nat, 2^59); (41%nat, 2^64); (42%nat, 2^64); (43%nat, 2^64)]
        NoRegions [NF + 32; hd; bt; n; x; b; k; need; FA; T1; V264; V272] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x1144))) M s6a_rom) R' HR Hfr Hms.
      6: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc_A end).
      12: try obF_acc_B.
      11: try obF_acc_B.
      10: try obF_acc_B.
      9: try obF_acc_B.
      8: try obF_acc_B.
      7: try obF_acc_B.
      6: try obF_acc_B.
      5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      4: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
      3: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
      2: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
      1: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
      all: try exact Rk.
      all: try (rewrite ?zalu_sll_small by lia).
      all: refold.
      all: try symexF_acc.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RD181" G end.
      exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-RD181" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [reflexivity | rewrite ?zalu_sll_small by lia; f_equal; lia | match goal with |- ?G => idtac "G25-RD181" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G21-RD181" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G18-RD181" G end; fail]|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G24-RD181" G end; fail]|].
      split; [symex_reg HR (17%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G17-RD181" G end; fail]|].
      split; [symex_reg HR (28%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G28-RD181" G end; fail]|].
      split; [symex_reg HR (29%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G29-RD181" G end; fail]|].
      split; [symex_reg HR (30%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G30-RD181" G end; fail]|].
      split; [symex_reg HR (31%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G31-RD181" G end; fail]| fr_done Hfr].
  Qed.

End Pull.
End FXG.

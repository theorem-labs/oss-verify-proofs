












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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab3a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbA_Tab4ah1.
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


Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of _), _) => rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div; symexF_acc_div
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?E, _) =>
      lazymatch E with
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zaluw] => idtac
      | ?X / 2 ^ 3 + ?c =>
          lazymatch goal with
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in ?RNG (_, ?n) =>
              match goal with
              | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                  lazymatch X with context [P] => idtac end;
                  apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n (Z.of_nat n));
                    [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
              end
          end
      | _ =>
          lazymatch goal with
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in ?RNG (_, ?n) =>
              match goal with
              | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ?lo ?len |- _ =>
                  lazymatch E with context [lo] => idtac end;
                  apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
              end
          end
      end
  end.

Local Ltac has_dn P :=
  lazymatch P with
  | _ \/ _ => idtac
  | ~ _ => idtac
  | ?A /\ ?B => first [ has_dn A | has_dn B ]
  end.
Local Ltac dhide := repeat match goal with H : ?P |- _ => has_dn P; change (id P) in H end.
Local Ltac dshow := repeat match goal with H : id ?P |- _ => change P in H end.
Local Ltac dstg tac :=
  first [ solve [ tac ]
        | match goal with H : id ?P |- _ => change P in H; solve [ tac ] end
        | solve [ dshow; tac ] ].
Local Ltac sfo_sc_o := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sfo_pins_o := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_vb_o := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_fb_o := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_sok_o := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac sfo_acc_o := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac dU1 tac :=
  lazymatch goal with
  | |- exists (_ : bvmap 5 word), _ => idtac
  | |- acc_in _ _ => dstg ltac:(first [ solve [ symexF_acc ] | solve [ tac ] ])
  | |- _ => dstg ltac:(first [ solve [ symex_auto ]
                            | solve [ try (split; [lia|]); try (split; [lia|]); symex_auto ]
                            | solve [ intros; symex_cbn; solve [ auto | split; auto | lia ] ]
                            | solve [ tac ] ])
  end.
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
Definition itBX_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab2a.tab_O; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab3a.tab_X] [].

Section Body.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S hold bits hv nc FN : Z).
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H18 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis H19 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 144) / 2 ^ 3 + 2147450880).

  Hypothesis C400 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 400) 8 (S + 144).
  Hypothesis H22 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 156) / 2 ^ 3 + 2147450880).
  Hypothesis H24 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_ORDER.
  Hypothesis H26 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis C416 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 416) 8 (S + 156).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HSi : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= S.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : 3 <= bits < 64.
  Hypothesis Hhv : 0 <= hv < 19.
  Hypothesis Hnc : 0 <= nc <= 19.
  Hypothesis DS : S + 7176 <= FA \/ FA + 504 <= S.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA FN.
  Hypothesis HFN : 504 <= FN.
  Hypothesis AmO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_ORDER 38.
  Hypothesis Zs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis Zo : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_ORDER 38.
  Hypothesis RC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.roda_clear M.
  Hypothesis Chv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 156) 4 hv.
  Hypothesis Cnc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 144) 4 nc.
  Hypothesis C432 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 432) 8 (S + 168).


  Hypothesis C424 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 424) 8 (2 ^ 64 - (S + 168) - 1).
  Hypothesis WS : forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None.
  Hypothesis WL : forall x : word, S + 168 <= bv_unsigned x < S + 206 -> M x <> None.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504.
  Hypothesis FpS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis FpSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.d_inflateBack__order 38.
  Hypothesis FpOs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (AddrAU.d_inflateBack__order / 2 ^ 3 + 2147450880) 5.


  Lemma order_q4 : (hv + (addr! (AddrAU.d_inflateBack__order / 2))) / 2 ^ 2 = (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_ORDER + 2 * hv) / 2 ^ 3.
  Proof using Hh Hhv S.
    unfold IB_ORDER. change (2 ^ 2) with 4. change (2 ^ 3) with 8.
    replace (AddrAU.d_inflateBack__order + 2 * hv) with ((hv + (addr! (AddrAU.d_inflateBack__order / 2))) * 2) by lia.
    replace 8 with (2 * 4) by reflexivity. rewrite <- Z.div_div by lia. rewrite Z.div_mul by lia. reflexivity.
  Qed.


  Local Ltac symexF_acc_hook ::=
    lazymatch goal with
    | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((hv + ?c) / 2 ^ 2 + 2147450880), _) =>

        let oh := eval vm_compute in (AddrAU.d_inflateBack__order / 2) in constr_eq c oh;
        rewrite order_q4; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_ORDER; symexF_acc_div
    end.

  Local Ltac pre :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H24;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (S + 144) ltac:(lia)) as R128; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (S + 156) ltac:(lia)) as R140;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_ORDER + 2 * hv) ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_ORDER; lia)) as RO;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (S + 168 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.order_a hv * 2 ^ 1) ltac:(pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab3a.ib_order_range hv Hhv); lia)) as RL;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in R128, R140, RO, RL; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R128, R140, RO, RL;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab3a.ib_order_range hv Hhv) as Hov;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab3a.iborder_gran hv Hhv) as (G1 & G2);
    pose proof order_q4 as OE.

  Local Ltac order_rd Rk' :=
    match goal with
    | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (?a / 2 ^ 2 + 2147450880)) 1 = Some bs /\ _ = _ =>
        replace (a / 2 ^ 2) with ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_ORDER + 2 * hv) / 2 ^ 3)
          by (replace a with (hv + (addr! (AddrAU.d_inflateBack__order / 2))) by lia; symmetry; exact order_q4); exact Rk'
    | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) 2 = Some bs /\ _ = _ =>
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab3a.ib_order_read M a hv _ RC); [lia | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_ORDER; lia | reflexivity]
    end.


  Local Ltac shq :=
    match goal with
    | |- context [(hv + ?c) / 2 ^ 2] => let oh := eval vm_compute in (AddrAU.d_inflateBack__order / 2) in constr_eq c oh; rewrite order_q4; sh_sep
    | |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
        replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
    end.


  Local Ltac oacc_fast :=
    lazymatch goal with
    | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((hv + ?c) / 2 ^ 2 + 2147450880), ?n) =>
        let oh := eval vm_compute in (AddrAU.d_inflateBack__order / 2) in constr_eq c oh;
        rewrite order_q4; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_ORDER;
        refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ RNG _ _ _ n (Z.of_nat n) FpOs eq_refl _ _);
        [ clear - Hhv; lia | clear - Hhv; Z.div_mod_to_equations; lia ]
    end.
  Local Ltac shq_fast :=
    match goal with
    | |- context [(hv + ?c) / 2 ^ 2] =>
        let oh := eval vm_compute in (AddrAU.d_inflateBack__order / 2) in constr_eq c oh; rewrite order_q4;
        first [ apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.sh_apart_sub _ _ _ _ _ _ _ AmO AmS)
              | apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.sh_apart_sub' _ _ _ _ _ _ _ AmO AmS) ];
        clear - Hhv; lia
    end.
  Local Ltac dU1o tac := first [ solve [ oacc_fast ] | solve [ shq_fast ] | dU1 tac ].

  Lemma order_shadow : exists k, 0 <= k < 8 /\ (k = 0 \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_ORDER + 2 * hv) mod 2 ^ 3 + 1 < k)
    /\ exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_ORDER + 2 * hv) / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = k.
  Proof using HS Hh Hhv Zo.
    pose proof (iborder_gran hv Hhv) as (G1 & G2).
    destruct (sh_byte s6a_segs M IB_ORDER 38 (IB_ORDER + 2 * hv + 1) Zo ltac:(unfold IB_ORDER; lia) ltac:(lia)
                ltac:(unfold IB_ORDER; lia) ltac:(lia)) as (k & Hk & Hok & Rk).
    exists k. split; [exact Hk|]. split.
    - destruct Hok as [H0|(_ & H1)]; [left; exact H0| right]. change (2 ^ 3) with 8 in G2 |- *. lia.
    - rewrite <- G1. exact Rk.
  Qed.

  Lemma tab_ob_loop : hv + 1 < nc ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab3a.tab_OB) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab2a.tab_O)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 156)) (Z_to_le_bytes 4 (hv + 1)))
                                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.order_a hv * 2 ^ 1)) (Z_to_le_bytes 2 (hold mod 2 ^ 3))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold / 2 ^ 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits - 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hv + 1)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 21; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using AmO AmS C400 C416 C424 C432 Chv Cnc DS FpF FpO FpOs FpS FpSs H18 H19 H22 H24 H25 H26 H9 HFA HS HSa HSi Hb Hh Hhv Hnc RC WL WS Zo Zs.
    intros Hcmp. pre. unfold tab_OB, tab_O.
    destruct order_shadow as (k & Hk & Hok & Rk').
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - dhide. symexF_open s6a_segs itBX_C 80%nat [false; true; true; false; true; false; false; false; true]
        [RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat);
         RVal (EVar 40%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 39%nat)]
        [(9, EVar 32%nat); (21, EVar 33%nat); (20, EVar 34%nat); (6, EVar 41%nat);
         (23, ELit 2147450880); (18, ELit AddrAU.d_inflateBack__order); (25, EVar 42%nat)]
        [(32%nat, 2^59); (33%nat, 64); (34%nat, 2^60); (35%nat, 2^48); (36%nat, 19); (37%nat, 19); (38%nat, 2^48);
         (39%nat, 20); (40%nat, 2^64); (41%nat, 2^60); (42%nat, 2^64); (43%nat, 2^48)]
        NoRegions [FA; bits; (S + 144) / 2 ^ 3 + 2147450880; S + 144; hv; arr_get order_a hv; S + 168; nc;
                   2 ^ 64 - (S + 168) - 1; (S + 156) / 2 ^ 3 + 2147450880; hold; S + 156] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x6a4))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      dshow.
      all: try order_rd Rk'.
      all: try shq.
      all: try sh_rd.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OBL0" G end.
      exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-OBL0" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G25-OBL0" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [f_equal; rewrite ?szwrap32_small by lia; lia
                                                               | match goal with |- ?G => idtac "G12-OBL0" G end; fail]
             | fr_done Hfr].
    - destruct Hok as [Hk00 | Hslow]; [contradiction|].
      assert (Hslow' : (hv * 2 ^ 1 + AddrAU.d_inflateBack__order) mod 2 ^ 3 + 1 < k)
        by (replace (hv * 2 ^ 1 + AddrAU.d_inflateBack__order) with (IB_ORDER + 2 * hv) by (unfold IB_ORDER; lia); exact Hslow).
      dhide. symexF_open s6a_segs itBX_C 80%nat [false; true; true; true; true; true; false; false; false; true]
        [RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 36%nat); RVal (EVar 44%nat); RVal (EVar 37%nat);
         RVal (EVar 40%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 39%nat)]
        [(9, EVar 32%nat); (21, EVar 33%nat); (20, EVar 34%nat); (6, EVar 41%nat);
         (23, ELit 2147450880); (18, ELit AddrAU.d_inflateBack__order); (25, EVar 42%nat)]
        [(32%nat, 2^59); (33%nat, 64); (34%nat, 2^60); (35%nat, 2^48); (36%nat, 19); (37%nat, 19); (38%nat, 2^48);
         (39%nat, 20); (40%nat, 2^64); (41%nat, 2^60); (42%nat, 2^64); (43%nat, 2^48); (44%nat, 8)]
        NoRegions [FA; bits; (S + 144) / 2 ^ 3 + 2147450880; S + 144; hv; arr_get order_a hv; S + 168; nc;
                   2 ^ 64 - (S + 168) - 1; (S + 156) / 2 ^ 3 + 2147450880; hold; S + 156; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x6a4))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1o ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      dshow.
      all: try order_rd Rk'.
      all: try shq.
      all: try sh_rd.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OBL1" G end.
      exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-OBL1" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G25-OBL1" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [f_equal; rewrite ?szwrap32_small by lia; lia
                                                               | match goal with |- ?G => idtac "G12-OBL1" G end; fail]
             | fr_done Hfr].
  Qed.


  Lemma tab_ob_exit : nc <= hv + 1 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab3a.tab_OB) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab3a.tab_X)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 156)) (Z_to_le_bytes 4 (hv + 1)))
                                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.order_a hv * 2 ^ 1)) (Z_to_le_bytes 2 (hold mod 2 ^ 3))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold / 2 ^ 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits - 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hv + 1)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 21; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using AmO AmS C400 C416 C424 C432 Chv Cnc DS FpF FpO FpOs FpS FpSs H18 H19 H22 H24 H25 H26 H9 HFA HS HSa HSi Hb Hh Hhv Hnc RC WL WS Zo Zs.
    exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab4ah1.tab_ob_exit_h fx M R FA S hold bits hv nc H9 H18 H19 C400 H22 H24 H25 H26 C416 HFA HS HSa HSi Hh Hb Hhv Hnc DS AmS AmO Zs Zo RC Chv Cnc C432 C424 WS WL RNG FpF FpS FpSs FpO FpOs).
  Qed.
End Body.
End FXG.

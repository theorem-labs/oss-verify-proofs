


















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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl2a.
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
Local Ltac refold :=
  try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end);
  try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
         replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end).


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
Definition tab_LR : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0xd98)).
Definition tab_DR : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x15ac)).
Definition itTab_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table] [].
Definition itLen_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN] [].
Definition tab_msg_eob : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_infback____str__6.
Definition tab_msg_lens : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_infback____str__7.
Definition tab_msg_dists : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_infback____str__8.

Section T.


  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP FN NF : Z).
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis HNF : 0 < NF < 2 ^ 47.
  Hypothesis DS : S + 7176 <= FA \/ FA + 504 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + FN <= ZP.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA FN.
  Hypothesis HFN : 504 <= FN.
  Hypothesis Zs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis C184 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 208) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ZP + 48)).
  Hypothesis ShZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ZP + 48)) 1 0.
  Hypothesis C192 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 200) 8 (ZP + 48).
  Hypothesis C368 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 384) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8)).
  Hypothesis Sh8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8)) 1 0.
  Hypothesis C376 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 392) 8 (S + 8).
  Hypothesis Cbad : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 280) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD.
  Hypothesis C472 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 472) 8 (NF + 32).
  Hypothesis WZ : forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None.
  Hypothesis W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504.
  Hypothesis FpS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis FpSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ZP 112.
  Hypothesis FpZs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H25; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD in Cbad |- *; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (ZP + 48) ltac:(lia)) as RZ; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (S + 8) ltac:(lia)) as R8;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in RZ, R8;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 S 7176 (ZP + 48) AmZ AmS ltac:(lia)) as AZS;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 FA FN (ZP + 48) AmZ AmF ltac:(lia)) as AZF;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 ZP 112 (S + 8) AmS AmZ ltac:(lia)) as ASZ;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 FA FN (S + 8) AmS AmF ltac:(lia)) as ASF;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 S 7176 (S + 8) AmS AmS ltac:(lia)) as ASS;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 48) AmZ AmZ ltac:(lia)) as AZZ.


  Lemma tab_e_eob : forall md, 0 <= md < 2 ^ 31 -> md <> 16209 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 8) 4 md -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 432) 8 (S + 168) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 16) 8 (S + 680) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 680) 2 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 232) 8 (S + 148) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl2a.cl_E) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 48)) (Z_to_le_bytes 8 tab_msg_eob)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 148)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 18]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using AmF AmS AmZ C184 C192 C368 C376 Cbad DS DZF DZS FpF FpS FpSs FpZ FpZs H25 H9 HFA HFN HS HSa HZ HZa Sh8 ShZ W8 WZ Zs.
    intros md Hmd Hne Cmd C432 C16 C664 C232. pre. unfold cl_E, tab_msg_eob.
    pose proof (shadow_of_range (S + 680) ltac:(lia)) as R664. rewrite shadow_of_div in R664. unfold SHB in R664.
    dhide. symexF_open s6a_segs itD_C 60%nat [false; true; true; true; true; true]
      [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (ELit 0);
       RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0);
       RVal (ELit 16209)]
      [(9, EVar 32%nat); (23, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^31); (35%nat, 2^48); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^60);
       (39%nat, 2^48); (40%nat, 2^60)]
      NoRegions [FA; S + 8; md; S + 168; S + 680; S + 148; shadow_of (ZP + 48); ZP + 48; shadow_of (S + 8)]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflateBack + 0xce4))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    dshow.
    all: refold.
    all: try sh_rd.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-EOB" G end.
    exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-EOB" T end; fail]|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.


  Lemma tab_e_lens : forall md l256 nl, 0 <= md < 2 ^ 31 -> md <> 16209 -> 0 < l256 < 65536 -> 257 <= nl <= 286 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 120) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 136) / 2 ^ 3 + 2147450880) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 8) 4 md -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 432) 8 (S + 168) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 16) 8 (S + 680) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 680) 2 l256 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 232) 8 (S + 148) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 8) 8 ((S + 160) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 80) 8 (S + 160) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 48) 8 (S + 1384) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 440) 8 (S + 136) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 464) 8 (S + 120) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 88) 8 ((S + 148) / 2 ^ 3 + 2147450880) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 148) 4 nl -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 72) 8 (S + 808) ->
    (forall x : word, S + 120 <= bv_unsigned x < S + 168 -> M x <> None) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl2a.cl_E) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 160)) (Z_to_le_bytes 8 (S + 1384))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 120)) (Z_to_le_bytes 8 (S + 1384)))
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 136)) (Z_to_le_bytes 4 9)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw nl
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 160) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 136) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 808) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw tab_LR
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 148)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 10; 11; 12; 13; 14; 15; 18]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using AmF AmS AmZ C376 DS DZF DZS FpF FpS FpSs H25 H9 HFA HFN HS HSa HZ Zs.
    intros md l256 nl Hmd Hne Hl Hnl H30 H31 Cmd C432 C16 C664 C232 C8 C80 C48 C440 C464 C88 Cnl C72 WS. pre.
    unfold cl_E, tab_LR.
    pose proof (shadow_of_range (S + 680) ltac:(lia)) as R664. pose proof (shadow_of_range (S + 160) ltac:(lia)) as R144.
    pose proof (shadow_of_range (S + 120) ltac:(lia)) as R104. pose proof (shadow_of_range (S + 136) ltac:(lia)) as R120.
    pose proof (shadow_of_range (S + 148) ltac:(lia)) as R132.
    rewrite shadow_of_div in R664, R144, R104, R120, R132. unfold SHB in R664, R144, R104, R120, R132.
    dhide. symexF_open s6a_segs itTab_C 80%nat [false; true; true; false; true; true; true; true]
      [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat);
       RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (ELit 0);
       RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (ELit 0); RVal (EVar 44%nat); RVal (ELit 0); RVal (EVar 45%nat);
       RVal (EVar 46%nat)]
      [(9, EVar 32%nat); (23, ELit 2147450880); (30, EVar 47%nat); (31, EVar 48%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^31); (35%nat, 2^48); (36%nat, 2^48); (37%nat, 65536); (38%nat, 2^48);
       (39%nat, 2^60); (40%nat, 2^48); (41%nat, 2^48); (42%nat, 2^48); (43%nat, 2^48); (44%nat, 2^60); (45%nat, 287);
       (46%nat, 2^48); (47%nat, 2^60); (48%nat, 2^60)]
      NoRegions [FA; S + 8; md; S + 168; S + 680; l256; S + 148; (S + 160) / 2 ^ 3 + 2147450880; S + 160; S + 1384;
                 S + 136; S + 120; (S + 148) / 2 ^ 3 + 2147450880; nl; S + 808; (S + 120) / 2 ^ 3 + 2147450880;
                 (S + 136) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflateBack + 0xce4))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    dshow.
    all: refold.
    all: try sh_rd.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ELENS" G end.
    exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-ELENS" T end; fail]|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G10-ELENS" G end; fail]|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G11-ELENS" G end; fail]|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G12-ELENS" G end; fail]|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G13-ELENS" G end; fail]|].
    split; [symex_reg HR (14%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G14-ELENS" G end; fail]|].
    split; [symex_reg HR (15%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G15-ELENS" G end; fail]|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G1-ELENS" G end; fail]|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.


  Lemma tab_lens_bad : forall ret, 0 <= ret < 2 ^ 64 -> ret <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ret ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw tab_LR) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 48)) (Z_to_le_bytes 8 tab_msg_lens)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 17; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using AmF AmS AmZ C184 C192 C368 C376 C472 Cbad DS DZF DZS FpF FpS FpSs FpZ FpZs H9 HFA HFN HNF HS HSa HZ HZa Sh8 ShZ W8 WZ.
    intros ret Hr Hr0 H10. pre. unfold tab_LR, tab_msg_lens.
    dhide. symexF_open s6a_segs itD_C 40%nat [false; true; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat);
       RVal (EVar 38%nat); RVal (ELit 16209)]
      [(9, EVar 32%nat); (10, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^60); (35%nat, 2^48); (36%nat, 2^60); (37%nat, 2^48); (38%nat, 2^48)]
      NoRegions [FA; ret; shadow_of (ZP + 48); ZP + 48; shadow_of (S + 8); NF + 32; S + 8] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflateBack + 0xd98))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    dshow.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LBAD" G end.
    exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-LBAD" T end; fail]|].
    split; [symex_reg HR (17%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G17-LBAD" G end; fail]|].
    split; [symex_reg HR (28%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.


  Lemma tab_dists_bad : forall ret, 0 <= ret < 2 ^ 64 -> ret <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ret ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw tab_DR) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 48)) (Z_to_le_bytes 8 tab_msg_dists)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 17; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using AmF AmS AmZ C184 C192 C368 C376 C472 Cbad DS DZF DZS FpF FpS FpSs FpZ FpZs H9 HFA HFN HNF HS HSa HZ HZa Sh8 ShZ W8 WZ.
    intros ret Hr Hr0 H10. pre. unfold tab_DR, tab_msg_dists.
    dhide. symexF_open s6a_segs itD_C 40%nat [false; true; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat);
       RVal (EVar 38%nat); RVal (ELit 16209)]
      [(9, EVar 32%nat); (10, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^60); (35%nat, 2^48); (36%nat, 2^60); (37%nat, 2^48); (38%nat, 2^48)]
      NoRegions [FA; ret; shadow_of (ZP + 48); ZP + 48; shadow_of (S + 8); NF + 32; S + 8] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x15ac))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    1: dU1 ltac:(try sh_sep; try side).
    dshow.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DBAD" G end.
    exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-DBAD" T end; fail]|].
    split; [symex_reg HR (17%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G17-DBAD" G end; fail]|].
    split; [symex_reg HR (28%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.


  Lemma tab_lens_ok : forall nx nl nd, 0 <= nx < 2 ^ 48 -> 257 <= nl <= 286 -> 1 <= nd <= 30 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 148) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 8) 8 ((S + 160) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 240) 8 (S + 128) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 80) 8 (S + 160) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 160) 8 nx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 184) 8 (S + 140) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 88) 8 ((S + 148) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 148) 4 nl ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 424) 8 (2 ^ 64 - (S + 168) - 1) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 56) 8 ((S + 152) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 192) 8 (S + 152) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 152) 4 nd ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 432) 8 (S + 168) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 72) 8 (S + 808) ->
    (forall x : word, S + 128 <= bv_unsigned x < S + 144 -> M x <> None) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw tab_LR) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128)) (Z_to_le_bytes 8 nx)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 140)) (Z_to_le_bytes 4 6)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + nl * 2 ^ 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw nd
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 160) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 140) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 808) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw tab_DR
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 10; 11; 12; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using AmF AmS AmZ DS DZF DZS FpF FpS FpSs H25 H9 HFA HFN HS HSa HZ Zs.
    intros nx nl nd Hnx Hnl Hnd H10 H18 C8 C240 C80 Cnx C184' C88 Cnl C424 C56 C192' Cnd C432 C72 WS. pre.
    unfold tab_LR, tab_DR.
    pose proof (shadow_of_range (S + 160) ltac:(lia)) as R144. pose proof (shadow_of_range (S + 128) ltac:(lia)) as R112.
    pose proof (shadow_of_range (S + 140) ltac:(lia)) as R124. pose proof (shadow_of_range (S + 148) ltac:(lia)) as R132.
    pose proof (shadow_of_range (S + 152) ltac:(lia)) as R136.
    rewrite shadow_of_div in R144, R112, R124, R132, R136. unfold SHB in R144, R112, R124, R132, R136.
    dhide. symexF_open s6a_segs itTab_C 80%nat [true; true; true; true; true; true; true; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat);
       RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat);
       RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat)]
      [(9, EVar 32%nat); (10, ELit 0); (18, EVar 33%nat); (23, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^60); (35%nat, 2^48); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48);
       (39%nat, 2^60); (40%nat, 287); (41%nat, 2^64); (42%nat, 2^60); (43%nat, 2^48); (44%nat, 31); (45%nat, 2^48);
       (46%nat, 2^48)]
      NoRegions [FA; S + 148; (S + 160) / 2 ^ 3 + 2147450880; S + 128; S + 160; nx; S + 140;
                 (S + 148) / 2 ^ 3 + 2147450880; nl; 2 ^ 64 - (S + 168) - 1; (S + 152) / 2 ^ 3 + 2147450880; S + 152; nd;
                 S + 168; S + 808]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflateBack + 0xd98))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    dshow.
    all: refold.
    all: try sh_rd.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LOK" G end.
    exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-LOK" T end; fail]|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G10-LOK" G end; fail]|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G11-LOK" G end; fail]|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G12-LOK" G end; fail]|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G13-LOK" G end; fail]|].
    split; [symex_reg HR (14%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G14-LOK" G end; fail]|].
    split; [symex_reg HR (15%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G15-LOK" G end; fail]|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.



  Lemma tab_dists_ok : forall SV P2, 0 <= SV < 2 ^ 64 -> 0 <= P2 < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 176) 8 SV -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 112) 8 P2 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw tab_DR) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SV /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw P2 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 17; 27; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using AmF AmS AmZ C368 C376 C472 Cbad DS DZF DZS FpF FpS FpSs H9 HFA HFN HNF HS HSa HZ Sh8 W8.
    intros SV P2 HSV HP2 H10 C176 C112. pre. unfold tab_DR, pcb_arm, LEN. cbn [Z.eqb Pos.eqb TABLE STORED TYPE LEN]. symex_pc_lit.
    dhide. symexF_open s6a_segs itLen_C 30%nat [true; true]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 16209); RVal (EVar 35%nat); RVal (EVar 36%nat);
       RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (10, ELit 0)]
      [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^48); (35%nat, 2^48); (36%nat, 2^64); (37%nat, 2^64)]
      NoRegions [FA; shadow_of (S + 8); NF + 32; S + 8; SV; P2] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x15ac))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(refold; try sh_rd; try sh_sep; try side).
    dshow.
    all: refold.
    all: try sh_rd.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOK" G end.
    exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-DOK" T end; fail]|].
    split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G27-DOK" G end; fail]|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G12-DOK" G end; fail]|].
    split; [symex_reg HR (17%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G17-DOK" G end; fail]|].
    split; [symex_reg HR (28%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.
End T.
End FXG.

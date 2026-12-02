                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                             
                                                                                               
                                                                                                                   
                                                                                                                   
                                                                                                               
                                                                                        
                                                                                                        
                                                                                                                  
                                                                                                                
                                                                                                                 
                                                                                                              
                                                                                                               
                                                                                                                    
                                                                                    
                                                                                                                        
                                                                                
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExtA1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac hide_disj17 := repeat match goal with H : ?A \/ ?B |- _ => change (@id Prop (A \/ B)) in H end.
Local Ltac lia_h17 := first [ (hide_disj17; first [ lia | match goal with H : @id Prop (?A \/ ?B) |- _ => change (A \/ B) in H; lia end ]) | lia ].
                                                                                            
                                                                                                                   
                                                                                                         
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
Local Ltac ob_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_rg :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac ob_acc_pre :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac zbase e :=
  lazymatch e with
  | ?x + _ => zbase x
  | ?x - _ => zbase x
  | ?x / _ => zbase x
  | _ => e
  end.
Local Ltac clear_divs_except H :=
  repeat match goal with
         | H' : context [_ / 2 ^ 3] |- _ => tryif constr_eq H' H then fail else clear H'
         end.
Local Ltac acc_fast :=
  lazymatch goal with
  | |- acc_in ?RNG (zw ?a, ?n) =>
      let ba := zbase a in
      match goal with
      | H : rng RNG ?lo ?len |- _ =>
          let bl := zbase lo in
          constr_eq ba bl;
          lazymatch a with
          | _ / 2 ^ 3 + _ =>
              eapply (rng_acc_litZ RNG lo len _ n);
                [exact H | reflexivity | clear_divs_except H; lia
                | clear_divs_except H; Z.div_mod_to_equations; lia]
          | _ =>
              eapply (rng_acc_litZ RNG lo len _ n);
                [exact H | reflexivity | clear_divs_except H; lia | clear_divs_except H; lia]
          end
      end
  end.
Local Ltac ob_acc_one := first [ acc_fast | try symexF_acc ].
Local Ltac ob_rg_pre :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac ob_rg_one :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_vb_pre :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac ob_vb_one := symex_auto.
Local Ltac ob_sc_pre :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_one := symex_cbn; symex_auto.
Local Ltac ob_acc_cnt tg := ob_acc_pre; idtac "CNT6" tg; ob_acc_one.
Local Ltac ob_rg_cnt tg := ob_rg_pre; idtac "CNT5" tg; ob_rg_one.
Local Ltac ob_vb_cnt tg := ob_vb_pre; idtac "CNT3" tg; ob_vb_one.
Local Ltac ob_sc_cnt tg := ob_sc_pre; idtac "CNT1" tg; ob_sc_one.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small in Hms by lia;
  first [exact Hms | match type of Hms with ?T => idtac "HMS" T end; fail].
Local Ltac szw := lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 _] => unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap; Z.div_mod_to_equations; lia end.

                                             
Definition iexh_RM : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x2c00)).
Definition iexM_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy] [].

Section Arm.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA S ZP fb : Z).
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis Hfb : 0 <= fb < 256.
  Hypothesis DS : S + 7176 <= FA \/ FA + 672 <= S.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 672.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112.
  Hypothesis Zs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176.
  Hypothesis Zz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb ZP 112.
  Hypothesis C448 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 448) 8 (S + 28).
  Hypothesis C25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 29) 1 fb.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 672.
  Hypothesis FpS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis FpSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
                                                                                       
  Variable H : Z.
  Hypothesis HH0 : 0 < H.
  Hypothesis HHa : H mod 8 = 0.
  Hypothesis AmH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng H 80.
  Hypothesis DFH : H + 80 <= FA \/ FA + 672 <= H.
  Hypothesis ZH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb H 80.
  Hypothesis RH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG H 80.
  Hypothesis RHs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (H / 2 ^ 3 + 2147450880) 10.

  Local Ltac pre :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H25;
    assert (HH47 : H + 80 <= 2 ^ 47)
      by (clear - AmH; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AmH; lia);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 28) ltac:(lia)) as R24;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 56) ltac:(lia)) as R48;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 108) ltac:(lia)) as R92;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (H + 24) ltac:(lia)) as RH24;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (H + 32) ltac:(lia)) as RH32;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (H + 36) ltac:(lia)) as RH36;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in R24, R48, R92, RH24, RH32, RH36;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R24, R48, R92, RH24, RH32, RH36;
                                                                                                              
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or H 80 FA 672 (H + 24) AmH AmF
                  ltac:(lia)) as SAH24;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or H 80 FA 672 (H + 32) AmH AmF
                  ltac:(lia)) as SAH32;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or H 80 FA 672 (H + 36) AmH AmF
                  ltac:(lia)) as SAH36;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in SAH24, SAH32, SAH36;
    assert (D48 : 0 <= (S + 56) / 2 ^ 3 < 2 ^ 45) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]);
    assert (D92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 45) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]);
    assert (C25' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 28 + 1) 1 fb) by (replace (S + 28 + 1) with (S + 29) by lia; exact C25).

  Local Ltac post3 HR Hfr :=
    split; [rg HR (19%bv : reg) ltac:(first [reflexivity | f_equal; lia])|];
    split; [rg HR (26%bv : reg) ltac:(first [reflexivity | f_equal; lia | f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap; Z.div_mod_to_equations; lia])|];
    split; [rg HR (20%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]; fr_done Hfr.

                                                                                                               
  Lemma iexh_noc : forall have len copy bits, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3) ->
    0 <= have < 2 ^ 31 -> 0 <= len < 2 ^ 32 -> 0 <= bits < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 108) 4 len ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 56) 8 H -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 528) 8 (S + 56) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 ((S + 108) / 2 ^ 3) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 520) 8 (S + 108) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (H + 24) 8 0 ->
    (forall y : word, FA + 232 <= bv_unsigned y < FA + 240 -> Mb y <> None) ->
    (forall y : word, FA + 320 <= bv_unsigned y < FA + 328 -> Mb y <> None) ->
    copy = (if have <? len then have else len) -> copy <> 0 -> Z.land fb 4 <> 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzExtA1.iex_A) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzExtA1.iex_P) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 232)) (Z_to_le_bytes 8 have))
                                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 320)) (Z_to_le_bytes 8 bits)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 108) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw copy
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 28) / 2 ^ 3 + 2147450880)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 13; 14; 19; 20; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof using AmF AmH C25 C448 DFH FpF FpS FpSs H25 H9 HFA HH0 HHa HS HZ Hfb RH RHs ZH Zs.
    intros have len copy bits H17 H5 H29 Hh Hl Hb C92 C48 C528 C512 C520 C24 W232 W320 Ec Hc FL1.
    pre. unfold iex_A, iex_P.
    destruct (Z.ltb_spec len have) as [Lt | Ge].
    - rewrite (proj2 (Z.ltb_ge have len) ltac:(lia)) in Ec. subst copy.
      symexF_open s6a_segs iexP_C 60%nat [true; true; true; true; false; true; false; true; true; true]
        [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat);
         RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (ELit 0)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (17, EVar 37%nat); (5, EVar 39%nat); (29, EVar 40%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^45); (36%nat, 2^48); (37%nat, 2^31); (38%nat, 2^32);
         (39%nat, 2^64); (40%nat, 2^45); (41%nat, 2^48); (42%nat, 2^47)]
        NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; have; len; bits; (S + 56) / 2 ^ 3; S + 56; H]
        NoVals F0 F0' RNG
        (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x250c))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 19: ob_acc_one. 18: ob_acc_one. 17: ob_acc_one. 16: ob_acc_one. 15: ob_acc_one. 14: ob_acc_one. 13: ob_acc_one. 12: ob_acc_one. 11: ob_acc_one. 10: ob_acc_one. 9: ob_acc_one. 8: ob_acc_one. 7: ob_acc_one. 6: ob_acc_one. 5: ob_rg_pre. 15: ob_rg_one. 14: ob_rg_one. 13: ob_rg_one. 12: ob_rg_one. 11: ob_rg_one. 10: ob_rg_one. 9: ob_rg_one. 8: ob_rg_one. 7: ob_rg_one. 6: ob_rg_one. 5: ob_rg_one. 4: ob_fb. 3: ob_vb_pre. 24: ob_vb_one. 23: ob_vb_one. 22: ob_vb_one. 21: ob_vb_one. 20: ob_vb_one. 19: ob_vb_one. 18: ob_vb_one. 17: ob_vb_one. 16: ob_vb_one. 15: ob_vb_one. 14: ob_vb_one. 13: ob_vb_one. 12: ob_vb_one. 11: ob_vb_one. 10: ob_vb_one. 9: ob_vb_one. 8: ob_vb_one. 7: ob_vb_one. 6: ob_vb_one. 5: ob_vb_one. 4: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 24: ob_sc_one. 23: ob_sc_one. 22: ob_sc_one. 21: ob_sc_one. 20: (ob_sc_one; try sh_rd). 19: ob_sc_one. 18: ob_sc_one. 17: ob_sc_one. 16: ob_sc_one. 15: ob_sc_one. 14: ob_sc_one. 13: (ob_sc_one; try sh_rd). 12: (ob_sc_one; try side). 11: (ob_sc_one; try side). 10: ob_sc_one. 9: ob_sc_one. 8: ob_sc_one. 7: (ob_sc_one; try sh_rd). 6: ob_sc_one. 5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one. 2: (ob_sc_one; try sh_rd). 1: ob_sc_one.
          
      
      
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-NOC0" G end.
      exists R'. split; [hms Hms|]. split; [rg HR (19%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. split; [rg HR (26%bv : reg) ltac:(first [f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap; Z.div_mod_to_equations; first [solve [clear - FA H H0 H1 H18 H19 H23 H24 H30 H31 H55 HHa Hc Hh Hl Lt SAH24 SAH32 SAH36 have len q q2 q3 q4 q9 r r2 r3 r4 r9; lia] | lia] | reflexivity | f_equal; lia])|]. split; [rg HR (20%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. fr_done Hfr.
    - assert (Ec' : copy = have) by (destruct (Z.ltb_spec have len); lia). subst copy.
      symexF_open s6a_segs iexP_C 60%nat [true; true; true; false; false; true; false; true; true; true]
        [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat);
         RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (ELit 0)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (17, EVar 37%nat); (5, EVar 39%nat); (29, EVar 40%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^45); (36%nat, 2^48); (37%nat, 2^31); (38%nat, 2^32);
         (39%nat, 2^64); (40%nat, 2^45); (41%nat, 2^48); (42%nat, 2^47)]
        NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; have; len; bits; (S + 56) / 2 ^ 3; S + 56; H]
        NoVals F0 F0' RNG
        (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x250c))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 19: ob_acc_one. 18: ob_acc_one. 17: ob_acc_one. 16: ob_acc_one. 15: ob_acc_one. 14: ob_acc_one. 13: ob_acc_one. 12: ob_acc_one. 11: ob_acc_one. 10: ob_acc_one. 9: ob_acc_one. 8: ob_acc_one. 7: ob_acc_one. 6: ob_acc_one. 5: ob_rg_pre. 15: ob_rg_one. 14: ob_rg_one. 13: ob_rg_one. 12: ob_rg_one. 11: ob_rg_one. 10: ob_rg_one. 9: ob_rg_one. 8: ob_rg_one. 7: ob_rg_one. 6: ob_rg_one. 5: ob_rg_one. 4: ob_fb. 3: ob_vb_pre. 24: ob_vb_one. 23: ob_vb_one. 22: ob_vb_one. 21: ob_vb_one. 20: ob_vb_one. 19: ob_vb_one. 18: ob_vb_one. 17: ob_vb_one. 16: ob_vb_one. 15: ob_vb_one. 14: ob_vb_one. 13: ob_vb_one. 12: ob_vb_one. 11: ob_vb_one. 10: ob_vb_one. 9: ob_vb_one. 8: ob_vb_one. 7: ob_vb_one. 6: ob_vb_one. 5: ob_vb_one. 4: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 24: ob_sc_one. 23: ob_sc_one. 22: ob_sc_one. 21: ob_sc_one. 20: (ob_sc_one; try sh_rd). 19: ob_sc_one. 18: ob_sc_one. 17: ob_sc_one. 16: ob_sc_one. 15: ob_sc_one. 14: ob_sc_one. 13: (ob_sc_one; try sh_rd). 12: ob_sc_one. 11: (ob_sc_one; try szw). 10: ob_sc_one. 9: ob_sc_one. 8: ob_sc_one. 7: (ob_sc_one; try sh_rd). 6: ob_sc_one. 5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one. 2: (ob_sc_one; try sh_rd). 1: ob_sc_one.
          
      
      
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-NOC1" G end.
      exists R'. split; [hms Hms|]. split; [rg HR (19%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. split; [rg HR (26%bv : reg) ltac:(first [f_equal; first [solve [clear - Ec' H HH0 HS HZ Hfb S ZP fb have len; lia] | lia] | reflexivity | f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap; Z.div_mod_to_equations; lia])|]. split; [rg HR (20%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. fr_done Hfr.
  Qed.

                                                                                                    
  Lemma iexh_nom : forall have len copy bits p xlen xmax, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3) ->
    0 <= have < 2 ^ 31 -> 0 <= len < 2 ^ 32 -> 0 <= bits < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 108) 4 len ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 56) 8 H -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 528) 8 (S + 56) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 ((S + 108) / 2 ^ 3) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 520) 8 (S + 108) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (H + 24) 8 p -> 0 < p < 2 ^ 63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (H + 32) 4 xlen -> 0 <= xlen < 2 ^ 32 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (H + 36) 4 xmax -> 0 <= xmax < 2 ^ 31 -> xmax <= (xlen - len) mod 2 ^ 32 ->
    (forall y : word, FA + 232 <= bv_unsigned y < FA + 240 -> Mb y <> None) ->
    (forall y : word, FA + 320 <= bv_unsigned y < FA + 328 -> Mb y <> None) ->
    copy = (if have <? len then have else len) -> copy <> 0 -> Z.land fb 4 <> 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzExtA1.iex_A) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzExtA1.iex_P) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 232)) (Z_to_le_bytes 8 have))
                                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 320)) (Z_to_le_bytes 8 bits)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 108) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw copy
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 28) / 2 ^ 3 + 2147450880)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 13; 14; 15; 19; 20; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof using AmF AmH C25 C448 DFH FpF FpS FpSs H25 H9 HFA HH0 HHa HS HZ Hfb RH RHs ZH Zs.
    intros have len copy bits p xlen xmax H17 H5 H29 Hh Hl Hb C92 C48 C528 C512 C520 C24 Hp C32 Hxl C36 Hxm Hge
      W232 W320 Ec Hc FL1.
    pre. unfold iex_A, iex_P.
    destruct (Z.ltb_spec len have) as [Lt | Ge].
    - rewrite (proj2 (Z.ltb_ge have len) ltac:(lia)) in Ec. subst copy.
      symexF_open s6a_segs iexP_C 70%nat [true; true; true; true; false; true; false; true; true; false; true; true; true]
        [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat);
         RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat);
         RVal (ELit 0); RVal (ELit 0); RVal (EVar 44%nat); RVal (EVar 45%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (17, EVar 37%nat); (5, EVar 39%nat); (29, EVar 40%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^45); (36%nat, 2^48); (37%nat, 2^31); (38%nat, 2^32);
         (39%nat, 2^64); (40%nat, 2^45); (41%nat, 2^48); (42%nat, 2^47); (43%nat, 2^63); (44%nat, 2^32); (45%nat, 2^31)]
        NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; have; len; bits; (S + 56) / 2 ^ 3; S + 56; H; p; xlen;
                   xmax] NoVals F0 F0' RNG
        (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x250c))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 23: ob_acc_one. 22: ob_acc_one. 21: ob_acc_one. 20: ob_acc_one. 19: ob_acc_one. 18: ob_acc_one. 17: ob_acc_one. 16: ob_acc_one. 15: ob_acc_one. 14: ob_acc_one. 13: ob_acc_one. 12: ob_acc_one. 11: ob_acc_one. 10: ob_acc_one. 9: ob_acc_one. 8: ob_acc_one. 7: ob_acc_one. 6: ob_acc_one. 5: ob_rg_pre. 17: ob_rg_one. 16: ob_rg_one. 15: ob_rg_one. 14: ob_rg_one. 13: ob_rg_one. 12: ob_rg_one. 11: ob_rg_one. 10: ob_rg_one. 9: ob_rg_one. 8: ob_rg_one. 7: ob_rg_one. 6: ob_rg_one. 5: ob_rg_one. 4: ob_fb. 3: ob_vb_pre. 30: ob_vb_one. 29: ob_vb_one. 28: ob_vb_one. 27: ob_vb_one. 26: ob_vb_one. 25: ob_vb_one. 24: ob_vb_one. 23: ob_vb_one. 22: ob_vb_one. 21: ob_vb_one. 20: ob_vb_one. 19: ob_vb_one. 18: ob_vb_one. 17: ob_vb_one. 16: ob_vb_one. 15: ob_vb_one. 14: ob_vb_one. 13: ob_vb_one. 12: ob_vb_one. 11: ob_vb_one. 10: ob_vb_one. 9: ob_vb_one. 8: ob_vb_one. 7: ob_vb_one. 6: ob_vb_one. 5: ob_vb_one. 4: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 33: (ob_sc_one; try szw). 32: ob_sc_one. 31: ob_sc_one. 30: ob_sc_one. 29: (ob_sc_one; try sh_rd). 28: ob_sc_one. 27: ob_sc_one. 26: (ob_sc_one; try sh_rd). 25: ob_sc_one. 24: ob_sc_one. 23: ob_sc_one. 22: ob_sc_one. 21: ob_sc_one. 20: (ob_sc_one; try sh_rd). 19: ob_sc_one. 18: ob_sc_one. 17: ob_sc_one. 16: ob_sc_one. 15: ob_sc_one. 14: ob_sc_one. 13: (ob_sc_one; try sh_rd). 12: (ob_sc_one; try side). 11: (ob_sc_one; try side). 10: ob_sc_one. 9: ob_sc_one. 8: ob_sc_one. 7: (ob_sc_one; try sh_rd). 6: ob_sc_one. 5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one. 2: (ob_sc_one; try sh_rd). 1: ob_sc_one.
          
      
      
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-NOM0" G end.
      exists R'. split; [hms Hms|]. split; [rg HR (19%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. split; [rg HR (26%bv : reg) ltac:(first [f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap; Z.div_mod_to_equations; first [solve [clear - FA H H0 H1 H18 H19 H23 H24 H30 H31 H60 HHa Hc Hh Hl Lt SAH24 SAH32 SAH36 have len q q10 q2 q3 q4 r r10 r2 r3 r4; lia] | lia] | reflexivity | f_equal; lia])|]. split; [rg HR (20%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. fr_done Hfr.
    - assert (Ec' : copy = have) by (destruct (Z.ltb_spec have len); lia). subst copy.
      symexF_open s6a_segs iexP_C 70%nat [true; true; true; false; false; true; false; true; true; false; true; true; true]
        [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat);
         RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat);
         RVal (ELit 0); RVal (ELit 0); RVal (EVar 44%nat); RVal (EVar 45%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (17, EVar 37%nat); (5, EVar 39%nat); (29, EVar 40%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^45); (36%nat, 2^48); (37%nat, 2^31); (38%nat, 2^32);
         (39%nat, 2^64); (40%nat, 2^45); (41%nat, 2^48); (42%nat, 2^47); (43%nat, 2^63); (44%nat, 2^32); (45%nat, 2^31)]
        NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; have; len; bits; (S + 56) / 2 ^ 3; S + 56; H; p; xlen;
                   xmax] NoVals F0 F0' RNG
        (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x250c))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 23: ob_acc_one. 22: ob_acc_one. 21: ob_acc_one. 20: ob_acc_one. 19: ob_acc_one. 18: ob_acc_one. 17: ob_acc_one. 16: ob_acc_one. 15: ob_acc_one. 14: ob_acc_one. 13: ob_acc_one. 12: ob_acc_one. 11: ob_acc_one. 10: ob_acc_one. 9: ob_acc_one. 8: ob_acc_one. 7: ob_acc_one. 6: ob_acc_one. 5: ob_rg_pre. 17: ob_rg_one. 16: ob_rg_one. 15: ob_rg_one. 14: ob_rg_one. 13: ob_rg_one. 12: ob_rg_one. 11: ob_rg_one. 10: ob_rg_one. 9: ob_rg_one. 8: ob_rg_one. 7: ob_rg_one. 6: ob_rg_one. 5: ob_rg_one. 4: ob_fb. 3: ob_vb_pre. 30: ob_vb_one. 29: ob_vb_one. 28: ob_vb_one. 27: ob_vb_one. 26: ob_vb_one. 25: ob_vb_one. 24: ob_vb_one. 23: ob_vb_one. 22: ob_vb_one. 21: ob_vb_one. 20: ob_vb_one. 19: ob_vb_one. 18: ob_vb_one. 17: ob_vb_one. 16: ob_vb_one. 15: ob_vb_one. 14: ob_vb_one. 13: ob_vb_one. 12: ob_vb_one. 11: ob_vb_one. 10: ob_vb_one. 9: ob_vb_one. 8: ob_vb_one. 7: ob_vb_one. 6: ob_vb_one. 5: ob_vb_one. 4: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 33: (ob_sc_one; try szw). 32: ob_sc_one. 31: ob_sc_one. 30: ob_sc_one. 29: (ob_sc_one; try sh_rd). 28: ob_sc_one. 27: ob_sc_one. 26: (ob_sc_one; try sh_rd). 25: ob_sc_one. 24: ob_sc_one. 23: ob_sc_one. 22: ob_sc_one. 21: ob_sc_one. 20: (ob_sc_one; try sh_rd). 19: ob_sc_one. 18: ob_sc_one. 17: ob_sc_one. 16: ob_sc_one. 15: ob_sc_one. 14: ob_sc_one. 13: (ob_sc_one; try sh_rd). 12: ob_sc_one. 11: (ob_sc_one; try szw). 10: ob_sc_one. 9: ob_sc_one. 8: ob_sc_one. 7: (ob_sc_one; try sh_rd). 6: ob_sc_one. 5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one. 2: (ob_sc_one; try sh_rd). 1: ob_sc_one.
          
      
      
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-NOM1" G end.
      exists R'. split; [hms Hms|]. split; [rg HR (19%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. split; [rg HR (26%bv : reg) ltac:(first [f_equal; first [solve [clear - Ec' H HH0 HS HZ Hfb S ZP fb have len xlen; lia] | lia] | reflexivity | f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap; Z.div_mod_to_equations; lia])|]. split; [rg HR (20%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. fr_done Hfr.
  Qed.

  Local Ltac mc_tail R1 Hms HR Hfr :=
    exists R1; split; [hms Hms|];
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (10%bv : reg) ltac:(first [reflexivity | f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap; Z.div_mod_to_equations; lia
                                            | match goal with |- ?G => idtac "MCT10" G; fail end])|];
    split; [rg HR (11%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (12%bv : reg) ltac:(first [reflexivity | f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap; Z.div_mod_to_equations; lia
                                            | match goal with |- ?G => idtac "MCT12" G; fail end])|];
    split; [rg HR (19%bv : reg) ltac:(first [reflexivity | f_equal; lia])|];
    split; [rg HR (26%bv : reg) ltac:(first [reflexivity | f_equal; lia | f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap; Z.div_mod_to_equations; lia
                                            | match goal with |- ?G => idtac "MCT26" G; fail end])|];
    split; [rg HR (20%bv : reg) ltac:(first [reflexivity | f_equal; lia])|];
    split; [rg HR (22%bv : reg) ltac:(reflexivity)|]; fr_done Hfr.

                                                                                                                
                                                                                 
  Lemma iexh_mc_lt : forall have len copy bits p xlen xmax x d n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3) ->
    0 <= have < 2 ^ 31 -> 0 <= len < 2 ^ 32 -> 0 <= bits < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 108) 4 len ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 56) 8 H -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 528) 8 (S + 56) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 ((S + 108) / 2 ^ 3) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 520) 8 (S + 108) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (H + 24) 8 p -> 0 < p < 2 ^ 63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (H + 32) 4 xlen -> 0 <= xlen < 2 ^ 32 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (H + 36) 4 xmax -> 0 <= xmax < 2 ^ 31 -> d = (xlen - len) mod 2 ^ 32 -> d < xmax ->
    0 <= x < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 536) 8 x ->
    (forall y : word, FA + 232 <= bv_unsigned y < FA + 240 -> Mb y <> None) ->
    (forall y : word, FA + 320 <= bv_unsigned y < FA + 328 -> Mb y <> None) ->
    copy = (if have <? len then have else len) -> copy <> 0 -> n = (if xmax <? d + copy then xmax - d else copy) ->
    Z.land fb 4 <> 0 -> len < have ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzExtA1.iex_A) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy)
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 232)) (Z_to_le_bytes 8 have))
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 320)) (Z_to_le_bytes 8 bits)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw iexh_RM /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (p + d) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw x /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 108) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw copy
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 28) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 10; 11; 12; 13; 14; 15; 19; 20; 22; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof using AmF AmH C25 C448 DFH FpF FpS FpSs H25 H9 HFA HH0 HHa HS HZ Hfb RH RHs ZH Zs.
    intros have len copy bits p xlen xmax x d n H17 H5 H29 Hh Hl Hb C92 C48 C528 C512 C520 C24 Hp C32 Hxl C36 Hxm
      Ed Hdm Hx C536 W232 W320 Ec Hc En FL1.
    pre. unfold iex_A, iexh_RM.
                                                                 
    assert (NP : Z.lxor p (-1) mod 2 ^ 64 = 2 ^ 64 - 1 - p).
    { rewrite Z.lxor_m1_r, Z.lnot_eq_pred_opp.
      replace (- p - 1) with ((2 ^ 64 - 1 - p) + (-1) * 2 ^ 64) by ring.
      rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
    intro HLT.
    destruct (Z.ltb_spec len have) as [Lt | Ge]; [clear HLT | exfalso; clear - Ge HLT; lia].
    - rewrite (proj2 (Z.ltb_ge have len) ltac:(lia)) in Ec. subst copy.
      destruct (Z.ltb_spec xmax (d + len)) as [Nt | Nf]; subst n d.
      + symexF_open s6a_segs iexM_C 80%nat
          [true; true; true; true; false; true; false; true; true; false; true; true; false; true; true]
          [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat);
           RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat);
           RVal (ELit 0); RVal (ELit 0); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat)]
          [(9, EVar 32%nat); (21, ELit 2147450880); (17, EVar 37%nat); (5, EVar 39%nat); (29, EVar 40%nat)]
          [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^45); (36%nat, 2^48); (37%nat, 2^31);
           (38%nat, 2^32); (39%nat, 2^64); (40%nat, 2^45); (41%nat, 2^48); (42%nat, 2^47); (43%nat, 2^63);
           (44%nat, 2^32); (45%nat, 2^31); (46%nat, 2^64)]
          NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; have; len; bits; (S + 56) / 2 ^ 3; S + 56; H; p; xlen;
                     xmax; x] NoVals F0 F0' RNG
          (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x250c))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 24: ob_acc_one. 23: ob_acc_one. 22: ob_acc_one. 21: ob_acc_one. 20: ob_acc_one. 19: ob_acc_one. 18: ob_acc_one. 17: ob_acc_one. 16: ob_acc_one. 15: ob_acc_one. 14: ob_acc_one. 13: ob_acc_one. 12: ob_acc_one. 11: ob_acc_one. 10: ob_acc_one. 9: ob_acc_one. 8: ob_acc_one. 7: ob_acc_one. 6: ob_acc_one. 5: ob_rg_pre. 17: ob_rg_one. 16: ob_rg_one. 15: ob_rg_one. 14: ob_rg_one. 13: ob_rg_one. 12: ob_rg_one. 11: ob_rg_one. 10: ob_rg_one. 9: ob_rg_one. 8: ob_rg_one. 7: ob_rg_one. 6: ob_rg_one. 5: ob_rg_one. 4: ob_fb. 3: ob_vb_pre. 32: ob_vb_one. 31: ob_vb_one. 30: ob_vb_one. 29: ob_vb_one. 28: ob_vb_one. 27: ob_vb_one. 26: ob_vb_one. 25: ob_vb_one. 24: ob_vb_one. 23: ob_vb_one. 22: ob_vb_one. 21: ob_vb_one. 20: ob_vb_one. 19: ob_vb_one. 18: ob_vb_one. 17: ob_vb_one. 16: ob_vb_one. 15: ob_vb_one. 14: ob_vb_one. 13: ob_vb_one. 12: ob_vb_one. 11: ob_vb_one. 10: ob_vb_one. 9: ob_vb_one. 8: ob_vb_one. 7: ob_vb_one. 6: ob_vb_one. 5: ob_vb_one. 4: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 36: ob_sc_one. 35: (ob_sc_one; try szw). 34: ob_sc_one. 33: (ob_sc_one; try szw). 32: ob_sc_one. 31: ob_sc_one. 30: ob_sc_one. 29: (ob_sc_one; try sh_rd). 28: ob_sc_one. 27: ob_sc_one. 26: (ob_sc_one; try sh_rd). 25: ob_sc_one. 24: ob_sc_one. 23: ob_sc_one. 22: ob_sc_one. 21: ob_sc_one. 20: (ob_sc_one; try sh_rd). 19: ob_sc_one. 18: ob_sc_one. 17: ob_sc_one. 16: ob_sc_one. 15: ob_sc_one. 14: ob_sc_one. 13: (ob_sc_one; try sh_rd). 12: (ob_sc_one; try side). 11: (ob_sc_one; try side). 10: ob_sc_one. 9: ob_sc_one. 8: ob_sc_one. 7: (ob_sc_one; try sh_rd). 6: ob_sc_one. 5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one. 2: (ob_sc_one; try sh_rd). 1: ob_sc_one.
            
        
        
        all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-MC00" G end.
        exists R'. split; [hms Hms|]. split; [rg HR (1%bv : reg) ltac:(reflexivity)|]. split; [rg HR (10%bv : reg) ltac:(first [reflexivity | f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap; Z.div_mod_to_equations; lia | match goal with |- ?G => idtac "MCT10" G; fail end])|]. split; [rg HR (11%bv : reg) ltac:(reflexivity)|]. split; [rg HR (12%bv : reg) ltac:(first [f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap; Z.div_mod_to_equations; first [solve [clear - FA H H0 H1 H23 H24 H30 H31 H35 H36 H6 H65 HHa Hc Hdm Hh Hl Lt Nt SAH24 SAH32 SAH36 have len q q0 q11 q3 q4 q5 r r0 r11 r3 r4 r5 xlen xmax; lia] | lia] | reflexivity | match goal with |- ?G => idtac "MCT12" G; fail end])|]. split; [rg HR (19%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. split; [rg HR (26%bv : reg) ltac:(first [f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap; Z.div_mod_to_equations; first [solve [clear - FA H H0 H1 H18 H19 H23 H24 H30 H31 H65 HHa Hc Hdm Hh Hl Lt Nt SAH24 SAH32 SAH36 have len q q11 q2 q3 q4 r r11 r2 r3 r4 r9 xmax; lia] | lia] | reflexivity | f_equal; lia | match goal with |- ?G => idtac "MCT26" G; fail end])|]. split; [rg HR (20%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. split; [rg HR (22%bv : reg) ltac:(reflexivity)|]. fr_done Hfr.
      + symexF_open s6a_segs iexM_C 80%nat
          [true; true; true; true; false; true; false; true; true; false; true; true; false; true; false]
          [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat);
           RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat);
           RVal (ELit 0); RVal (ELit 0); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat)]
          [(9, EVar 32%nat); (21, ELit 2147450880); (17, EVar 37%nat); (5, EVar 39%nat); (29, EVar 40%nat)]
          [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^45); (36%nat, 2^48); (37%nat, 2^31);
           (38%nat, 2^32); (39%nat, 2^64); (40%nat, 2^45); (41%nat, 2^48); (42%nat, 2^47); (43%nat, 2^63);
           (44%nat, 2^32); (45%nat, 2^31); (46%nat, 2^64)]
          NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; have; len; bits; (S + 56) / 2 ^ 3; S + 56; H; p; xlen;
                     xmax; x] NoVals F0 F0' RNG
          (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x250c))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 24: ob_acc_one. 23: ob_acc_one. 22: ob_acc_one. 21: ob_acc_one. 20: ob_acc_one. 19: ob_acc_one. 18: ob_acc_one. 17: ob_acc_one. 16: ob_acc_one. 15: ob_acc_one. 14: ob_acc_one. 13: ob_acc_one. 12: ob_acc_one. 11: ob_acc_one. 10: ob_acc_one. 9: ob_acc_one. 8: ob_acc_one. 7: ob_acc_one. 6: ob_acc_one. 5: ob_rg_pre. 17: ob_rg_one. 16: ob_rg_one. 15: ob_rg_one. 14: ob_rg_one. 13: ob_rg_one. 12: ob_rg_one. 11: ob_rg_one. 10: ob_rg_one. 9: ob_rg_one. 8: ob_rg_one. 7: ob_rg_one. 6: ob_rg_one. 5: ob_rg_one. 4: ob_fb. 3: ob_vb_pre. 32: ob_vb_one. 31: ob_vb_one. 30: ob_vb_one. 29: ob_vb_one. 28: ob_vb_one. 27: ob_vb_one. 26: ob_vb_one. 25: ob_vb_one. 24: ob_vb_one. 23: ob_vb_one. 22: ob_vb_one. 21: ob_vb_one. 20: ob_vb_one. 19: ob_vb_one. 18: ob_vb_one. 17: ob_vb_one. 16: ob_vb_one. 15: ob_vb_one. 14: ob_vb_one. 13: ob_vb_one. 12: ob_vb_one. 11: ob_vb_one. 10: ob_vb_one. 9: ob_vb_one. 8: ob_vb_one. 7: ob_vb_one. 6: ob_vb_one. 5: ob_vb_one. 4: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 36: ob_sc_one. 35: (ob_sc_one; try szw). 34: ob_sc_one. 33: (ob_sc_one; try szw). 32: ob_sc_one. 31: ob_sc_one. 30: ob_sc_one. 29: (ob_sc_one; try sh_rd). 28: ob_sc_one. 27: ob_sc_one. 26: (ob_sc_one; try sh_rd). 25: ob_sc_one. 24: ob_sc_one. 23: ob_sc_one. 22: ob_sc_one. 21: ob_sc_one. 20: (ob_sc_one; try sh_rd). 19: ob_sc_one. 18: ob_sc_one. 17: ob_sc_one. 16: ob_sc_one. 15: ob_sc_one. 14: ob_sc_one. 13: (ob_sc_one; try sh_rd). 12: (ob_sc_one; try side). 11: (ob_sc_one; try side). 10: ob_sc_one. 9: ob_sc_one. 8: ob_sc_one. 7: (ob_sc_one; try sh_rd). 6: ob_sc_one. 5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one. 2: (ob_sc_one; try sh_rd). 1: ob_sc_one.
            
        
        
        all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-MC01" G end.
        exists R'. split; [hms Hms|]. split; [rg HR (1%bv : reg) ltac:(reflexivity)|]. split; [rg HR (10%bv : reg) ltac:(first [reflexivity | f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap; Z.div_mod_to_equations; lia | match goal with |- ?G => idtac "MCT10" G; fail end])|]. split; [rg HR (11%bv : reg) ltac:(reflexivity)|]. split; [rg HR (12%bv : reg) ltac:(first [reflexivity | f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap; Z.div_mod_to_equations; lia | match goal with |- ?G => idtac "MCT12" G; fail end])|]. split; [rg HR (19%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. split; [rg HR (26%bv : reg) ltac:(first [f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap; Z.div_mod_to_equations; first [solve [clear - FA H H0 H1 H18 H19 H23 H24 H30 H31 H65 HHa Hc Hh Hl Lt SAH24 SAH32 SAH36 have len q q11 q2 q3 q4 r r11 r2 r3 r4; lia] | lia] | reflexivity | f_equal; lia | match goal with |- ?G => idtac "MCT26" G; fail end])|]. split; [rg HR (20%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. split; [rg HR (22%bv : reg) ltac:(reflexivity)|]. fr_done Hfr.
  Qed.

  Lemma iexh_mc_ge : forall have len copy bits p xlen xmax x d n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3) ->
    0 <= have < 2 ^ 31 -> 0 <= len < 2 ^ 32 -> 0 <= bits < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 108) 4 len ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 56) 8 H -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 528) 8 (S + 56) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 ((S + 108) / 2 ^ 3) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 520) 8 (S + 108) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (H + 24) 8 p -> 0 < p < 2 ^ 63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (H + 32) 4 xlen -> 0 <= xlen < 2 ^ 32 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (H + 36) 4 xmax -> 0 <= xmax < 2 ^ 31 -> d = (xlen - len) mod 2 ^ 32 -> d < xmax ->
    0 <= x < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 536) 8 x ->
    (forall y : word, FA + 232 <= bv_unsigned y < FA + 240 -> Mb y <> None) ->
    (forall y : word, FA + 320 <= bv_unsigned y < FA + 328 -> Mb y <> None) ->
    copy = (if have <? len then have else len) -> copy <> 0 -> n = (if xmax <? d + copy then xmax - d else copy) ->
    Z.land fb 4 <> 0 -> have <= len ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzExtA1.iex_A) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy)
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 232)) (Z_to_le_bytes 8 have))
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 320)) (Z_to_le_bytes 8 bits)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw iexh_RM /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (p + d) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw x /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 108) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw copy
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 28) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 10; 11; 12; 13; 14; 15; 19; 20; 22; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof using AmF AmH C25 C448 DFH FpF FpS FpSs H25 H9 HFA HH0 HHa HS HZ Hfb RH RHs ZH Zs.
    intros have len copy bits p xlen xmax x d n H17 H5 H29 Hh Hl Hb C92 C48 C528 C512 C520 C24 Hp C32 Hxl C36 Hxm
      Ed Hdm Hx C536 W232 W320 Ec Hc En FL1.
    pre. unfold iex_A, iexh_RM.
                                                                 
    assert (NP : Z.lxor p (-1) mod 2 ^ 64 = 2 ^ 64 - 1 - p).
    { rewrite Z.lxor_m1_r, Z.lnot_eq_pred_opp.
      replace (- p - 1) with ((2 ^ 64 - 1 - p) + (-1) * 2 ^ 64) by ring.
      rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
    intro HGE.
    destruct (Z.ltb_spec len have) as [Lt | Ge]; [exfalso; clear - Lt HGE; lia | clear HGE].
    - assert (Ec' : copy = have) by (destruct (Z.ltb_spec have len); lia). clear Ec. subst copy.
      destruct (Z.ltb_spec xmax (d + have)) as [Nt | Nf]; subst n d.
      + symexF_open s6a_segs iexM_C 80%nat
          [true; true; true; false; false; true; false; true; true; false; true; true; false; true; true]
          [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat);
           RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat);
           RVal (ELit 0); RVal (ELit 0); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat)]
          [(9, EVar 32%nat); (21, ELit 2147450880); (17, EVar 37%nat); (5, EVar 39%nat); (29, EVar 40%nat)]
          [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^45); (36%nat, 2^48); (37%nat, 2^31);
           (38%nat, 2^32); (39%nat, 2^64); (40%nat, 2^45); (41%nat, 2^48); (42%nat, 2^47); (43%nat, 2^63);
           (44%nat, 2^32); (45%nat, 2^31); (46%nat, 2^64)]
          NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; have; len; bits; (S + 56) / 2 ^ 3; S + 56; H; p; xlen;
                     xmax; x] NoVals F0 F0' RNG
          (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x250c))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 24: ob_acc_one. 23: ob_acc_one. 22: ob_acc_one. 21: ob_acc_one. 20: ob_acc_one. 19: ob_acc_one. 18: ob_acc_one. 17: ob_acc_one. 16: ob_acc_one. 15: ob_acc_one. 14: ob_acc_one. 13: ob_acc_one. 12: ob_acc_one. 11: ob_acc_one. 10: ob_acc_one. 9: ob_acc_one. 8: ob_acc_one. 7: ob_acc_one. 6: ob_acc_one. 5: ob_rg_pre. 17: ob_rg_one. 16: ob_rg_one. 15: ob_rg_one. 14: ob_rg_one. 13: ob_rg_one. 12: ob_rg_one. 11: ob_rg_one. 10: ob_rg_one. 9: ob_rg_one. 8: ob_rg_one. 7: ob_rg_one. 6: ob_rg_one. 5: ob_rg_one. 4: ob_fb. 3: ob_vb_pre. 32: ob_vb_one. 31: ob_vb_one. 30: ob_vb_one. 29: ob_vb_one. 28: ob_vb_one. 27: ob_vb_one. 26: ob_vb_one. 25: ob_vb_one. 24: ob_vb_one. 23: ob_vb_one. 22: ob_vb_one. 21: ob_vb_one. 20: ob_vb_one. 19: ob_vb_one. 18: ob_vb_one. 17: ob_vb_one. 16: ob_vb_one. 15: ob_vb_one. 14: ob_vb_one. 13: ob_vb_one. 12: ob_vb_one. 11: ob_vb_one. 10: ob_vb_one. 9: ob_vb_one. 8: ob_vb_one. 7: ob_vb_one. 6: ob_vb_one. 5: ob_vb_one. 4: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 36: ob_sc_one. 35: (ob_sc_one; try szw). 34: ob_sc_one. 33: (ob_sc_one; try szw). 32: ob_sc_one. 31: ob_sc_one. 30: ob_sc_one. 29: (ob_sc_one; try sh_rd). 28: ob_sc_one. 27: ob_sc_one. 26: (ob_sc_one; try sh_rd). 25: ob_sc_one. 24: ob_sc_one. 23: ob_sc_one. 22: ob_sc_one. 21: ob_sc_one. 20: (ob_sc_one; try sh_rd). 19: ob_sc_one. 18: ob_sc_one. 17: ob_sc_one. 16: ob_sc_one. 15: ob_sc_one. 14: ob_sc_one. 13: (ob_sc_one; try sh_rd). 12: ob_sc_one. 11: (ob_sc_one; try szw). 10: ob_sc_one. 9: ob_sc_one. 8: ob_sc_one. 7: (ob_sc_one; try sh_rd). 6: ob_sc_one. 5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one. 2: (ob_sc_one; try sh_rd). 1: ob_sc_one.
            
        
        
        all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-MC10" G end.
        exists R'. split; [hms Hms|]. split; [rg HR (1%bv : reg) ltac:(reflexivity)|]. split; [rg HR (10%bv : reg) ltac:(first [reflexivity | f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap; Z.div_mod_to_equations; lia | match goal with |- ?G => idtac "MCT10" G; fail end])|]. split; [rg HR (11%bv : reg) ltac:(reflexivity)|]. split; [rg HR (12%bv : reg) ltac:(first [f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap; Z.div_mod_to_equations; first [solve [clear - FA H H0 H1 H23 H24 H30 H31 H35 H36 H6 H65 HHa Hc Hdm Hh Nt SAH24 SAH32 SAH36 have len q q0 q11 q3 q4 q5 r r0 r11 r3 r4 r5 xlen xmax; lia] | lia] | reflexivity | match goal with |- ?G => idtac "MCT12" G; fail end])|]. split; [rg HR (19%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. split; [rg HR (26%bv : reg) ltac:(first [reflexivity | f_equal; lia | f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap; Z.div_mod_to_equations; lia | match goal with |- ?G => idtac "MCT26" G; fail end])|]. split; [rg HR (20%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. split; [rg HR (22%bv : reg) ltac:(reflexivity)|]. fr_done Hfr.
      + symexF_open s6a_segs iexM_C 80%nat
          [true; true; true; false; false; true; false; true; true; false; true; true; false; true; false]
          [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat);
           RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat);
           RVal (ELit 0); RVal (ELit 0); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat)]
          [(9, EVar 32%nat); (21, ELit 2147450880); (17, EVar 37%nat); (5, EVar 39%nat); (29, EVar 40%nat)]
          [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^45); (36%nat, 2^48); (37%nat, 2^31);
           (38%nat, 2^32); (39%nat, 2^64); (40%nat, 2^45); (41%nat, 2^48); (42%nat, 2^47); (43%nat, 2^63);
           (44%nat, 2^32); (45%nat, 2^31); (46%nat, 2^64)]
          NoRegions [FA; S + 28; fb; (S + 108) / 2 ^ 3; S + 108; have; len; bits; (S + 56) / 2 ^ 3; S + 56; H; p; xlen;
                     xmax; x] NoVals F0 F0' RNG
          (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x250c))) Mb s6a_rom) R' HR Hfr Hms. 6: ob_acc_pre. 24: ob_acc_one. 23: ob_acc_one. 22: ob_acc_one. 21: ob_acc_one. 20: ob_acc_one. 19: ob_acc_one. 18: ob_acc_one. 17: ob_acc_one. 16: ob_acc_one. 15: ob_acc_one. 14: ob_acc_one. 13: ob_acc_one. 12: ob_acc_one. 11: ob_acc_one. 10: ob_acc_one. 9: ob_acc_one. 8: ob_acc_one. 7: ob_acc_one. 6: ob_acc_one. 5: ob_rg_pre. 17: ob_rg_one. 16: ob_rg_one. 15: ob_rg_one. 14: ob_rg_one. 13: ob_rg_one. 12: ob_rg_one. 11: ob_rg_one. 10: ob_rg_one. 9: ob_rg_one. 8: ob_rg_one. 7: ob_rg_one. 6: ob_rg_one. 5: ob_rg_one. 4: ob_fb. 3: ob_vb_pre. 32: ob_vb_one. 31: ob_vb_one. 30: ob_vb_one. 29: ob_vb_one. 28: ob_vb_one. 27: ob_vb_one. 26: ob_vb_one. 25: ob_vb_one. 24: ob_vb_one. 23: ob_vb_one. 22: ob_vb_one. 21: ob_vb_one. 20: ob_vb_one. 19: ob_vb_one. 18: ob_vb_one. 17: ob_vb_one. 16: ob_vb_one. 15: ob_vb_one. 14: ob_vb_one. 13: ob_vb_one. 12: ob_vb_one. 11: ob_vb_one. 10: ob_vb_one. 9: ob_vb_one. 8: ob_vb_one. 7: ob_vb_one. 6: ob_vb_one. 5: ob_vb_one. 4: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 36: ob_sc_one. 35: (ob_sc_one; try szw). 34: ob_sc_one. 33: (ob_sc_one; try szw). 32: ob_sc_one. 31: ob_sc_one. 30: ob_sc_one. 29: (ob_sc_one; try sh_rd). 28: ob_sc_one. 27: ob_sc_one. 26: (ob_sc_one; try sh_rd). 25: ob_sc_one. 24: ob_sc_one. 23: ob_sc_one. 22: ob_sc_one. 21: ob_sc_one. 20: (ob_sc_one; try sh_rd). 19: ob_sc_one. 18: ob_sc_one. 17: ob_sc_one. 16: ob_sc_one. 15: ob_sc_one. 14: ob_sc_one. 13: (ob_sc_one; try sh_rd). 12: ob_sc_one. 11: (ob_sc_one; try szw). 10: ob_sc_one. 9: ob_sc_one. 8: ob_sc_one. 7: (ob_sc_one; try sh_rd). 6: ob_sc_one. 5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one. 2: (ob_sc_one; try sh_rd). 1: ob_sc_one.
            
        
        
        all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-MC11" G end.
        exists R'. split; [hms Hms|]. split; [rg HR (1%bv : reg) ltac:(reflexivity)|]. split; [rg HR (10%bv : reg) ltac:(first [reflexivity | f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap; Z.div_mod_to_equations; lia | match goal with |- ?G => idtac "MCT10" G; fail end])|]. split; [rg HR (11%bv : reg) ltac:(reflexivity)|]. split; [rg HR (12%bv : reg) ltac:(first [reflexivity | f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap; Z.div_mod_to_equations; lia | match goal with |- ?G => idtac "MCT12" G; fail end])|]. split; [rg HR (19%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. split; [rg HR (26%bv : reg) ltac:(first [reflexivity | f_equal; lia | f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap; Z.div_mod_to_equations; lia | match goal with |- ?G => idtac "MCT26" G; fail end])|]. split; [rg HR (20%bv : reg) ltac:(first [reflexivity | f_equal; lia])|]. split; [rg HR (22%bv : reg) ltac:(reflexivity)|]. fr_done Hfr.
  Qed.

  Lemma iexh_mc : forall have len copy bits p xlen xmax x d n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3) ->
    0 <= have < 2 ^ 31 -> 0 <= len < 2 ^ 32 -> 0 <= bits < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 108) 4 len ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 56) 8 H -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 528) 8 (S + 56) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 ((S + 108) / 2 ^ 3) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 520) 8 (S + 108) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (H + 24) 8 p -> 0 < p < 2 ^ 63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (H + 32) 4 xlen -> 0 <= xlen < 2 ^ 32 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (H + 36) 4 xmax -> 0 <= xmax < 2 ^ 31 -> d = (xlen - len) mod 2 ^ 32 -> d < xmax ->
    0 <= x < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 536) 8 x ->
    (forall y : word, FA + 232 <= bv_unsigned y < FA + 240 -> Mb y <> None) ->
    (forall y : word, FA + 320 <= bv_unsigned y < FA + 328 -> Mb y <> None) ->
    copy = (if have <? len then have else len) -> copy <> 0 -> n = (if xmax <? d + copy then xmax - d else copy) ->
    Z.land fb 4 <> 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzExtA1.iex_A) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy)
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 232)) (Z_to_le_bytes 8 have))
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 320)) (Z_to_le_bytes 8 bits)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw iexh_RM /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (p + d) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw x /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 108) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw copy
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 28) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 10; 11; 12; 13; 14; 15; 19; 20; 22; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof using AmF AmH C25 C448 DFH FpF FpS FpSs H25 H9 HFA HH0 HHa HS HZ Hfb RH RHs ZH Zs.
    intros have len copy bits p xlen xmax x d n H17 H5 H29 Hh Hl Hb C92 C48 C528 C512 C520 C24 Hp C32 Hxl C36 Hxm
      Ed Hdm Hx C536 W232 W320 Ec Hc En FL1.
    destruct (Z_lt_le_dec len have) as [HLT | HGE].
    - exact (iexh_mc_lt have len copy bits p xlen xmax x d n H17 H5 H29 Hh Hl Hb C92 C48 C528 C512 C520 C24 Hp C32 Hxl C36 Hxm Ed Hdm Hx C536 W232 W320 Ec Hc En FL1 HLT).
    - exact (iexh_mc_ge have len copy bits p xlen xmax x d n H17 H5 H29 Hh Hl Hb C92 C48 C528 C512 C520 C24 Hp C32 Hxl C36 Hxm Ed Hdm Hx C536 W232 W320 Ec Hc En FL1 HGE).
  Qed.

                                                                                   
  Lemma iexh_mret : forall t4v FK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw t4v -> 0 <= t4v < 2 ^ 64 -> 0 <= FK < 2 ^ 63 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 408) 8 FK ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw iexh_RM) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzExtA1.iex_P) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FK /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw t4v
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 29]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof using FpF H H9 HFA Hfb S ZP.
    intros t4v FK H22 Ht4 HFK C408. unfold SHB in H25. unfold iexh_RM, iex_P.
    symexF s6a_segs iexP_C 20%nat (@nil bool)
      [RVal (EVar 34%nat)]
      [(9, EVar 32%nat); (22, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^63)]
      NoRegions [FA; t4v; FK] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x2c00))) Mb s6a_rom) R' HR Hfr Hms.
        
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-MRET" G end.
    exists R'. split; [hms Hms|].
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|]. split; [rg HR (29%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End Arm.
End FXG.

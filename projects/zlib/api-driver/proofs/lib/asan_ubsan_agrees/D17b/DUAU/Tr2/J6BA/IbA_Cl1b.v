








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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IbA_Cl0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbIn6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbIn6aW.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.




From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import LiaTuning.
Local Ltac prune_rel_ug := ltac2:(Ltac2.Control.enter (fun _ => Ltac2.Std.clear
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.LiaTuning.rv4_ids Ltac2.Init.false (Ltac2.Control.hyps ())))).
Local Ltac rlia := prune_rel_ug; zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; xlia zchecker.
Local Ltac lia ::= first [ rlia | (Zify.zify; xlia zchecker) ].


Local Ltac is_arithD T :=
  lazymatch T with
  | ?A /\ ?B => is_arithD A; is_arithD B
  | ?A \/ ?B => is_arithD A; is_arithD B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arithD :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithD T then fail else clear H
         end.
Local Ltac lia_k := first [ (keep_arithD; lia) | lia ].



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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
(* symexF's fast path for the TABLE walks: try only the rng facts whose base occurs in the address; symex's raw
   BITSv form (zaluw) is left for the walk's idx pass and its second symexF_acc *)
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
(* symexF: name the address term, so that unification does not unfold BITSv inside it *)
Local Ltac symexF_acc_hook ::=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in ?RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (?X / 2 ^ 3 + ?c), ?n) =>
      match goal with
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
          apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ RNG (P / 2 ^ 3 + c) len (X / 2 ^ 3 + c) n (Z.of_nat n));
            [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in ?RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?E, ?n) =>
      match goal with
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ?lo ?len |- _ => apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
      end
  end.

Definition clI_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in] [].
(* BOTH (b3): CODELENS' in() refusal goes to the PLAIN stub + 0x2900 (IbIn6aW.pcb_innull; its walk to inf_leave is
   IbIn6aW.in_fail_run): the template's own stub + 0x2734 and its lemma cl_in_fail_run have no both form *)
Definition clN_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbIn6aW.pcb_innull] [].

(** have = 0 at the PULL's head (BOTH): in(in_desc from frame 456, &next = a7) through frame 448's pointer (`jalr a2`
    at + 0xea0; ra = + 0xea4) *)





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
                            | solve [ tac ]
                            | solve [ symex_auto; tac ] ])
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

Lemma cl_pull_call : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF CP : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 ->
  0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 -> 0 <= CP < 2 ^ 63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 456) 8 CP ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 448) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl1a.cl_P) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw CP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl1a.cl_R
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 10; 11; 12]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof using .
  intros RNG M R FA NF CP H9 H23 H21 HFA HNF HC C456 C448 FpF. unfold cl_P, cl_R.
  symexF s6a_segs clI_C 20%nat [false] [RVal (EVar 34%nat); RVal (ELit AddrAU.f_ib_in)]
    [(9, EVar 32%nat); (17, EVar 33%nat); (24, ELit 0)]
    [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^63)]
    NoRegions [FA; NF + 32; CP] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_inflateBack + 0xe90))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PCALL" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-PCALL" T end; fail]|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** in() returned 0 (BOTH): the return leg reloads t6 / t5 from frames 264 / 272, t4 = s11, t3 = 2, a7 from frame
    472, s8 = 0; to the plain refusal stub *)
Lemma cl_ret_fail : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF T1 V264 V272 : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T1 ->
  0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 -> 0 <= T1 < 2 ^ 64 -> 0 <= V264 < 2 ^ 64 -> 0 <= V272 < 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 264) 8 V264 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 272) 8 V272 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 472) 8 (NF + 32) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl1a.cl_R) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbIn6aW.pcb_innull) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [17; 24; 28; 29; 30; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof using .
  intros RNG M R FA NF T1 V264 V272 H9 H10 H27 HFA HNF HT1 HV1 HV2 C264 C272 C472 FpF. unfold cl_R, IbIn6aW.pcb_innull.
  symexF s6a_segs clN_C 14%nat [false] [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 33%nat)]
    [(9, EVar 32%nat); (10, ELit 0); (27, EVar 34%nat)]
    [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^64); (35%nat, 2^64); (36%nat, 2^64)]
    NoRegions [FA; NF + 32; T1; V264; V272] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_inflateBack + 0xea4))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RFAIL" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-RFAIL" T end; fail]|].
  split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (17%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (28%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

Section Dec.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S lb FN : Z) (codes : Z -> Z).
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H24 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hlb : 1 <= lb <= 7.
  Hypothesis DS : S + 7176 <= FA \/ FA + 504 <= S.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA FN.
  Hypothesis HFN : 504 <= FN.
  Hypothesis Zs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis C464 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 464) 8 (S + 120).
  Hypothesis C440 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 440) 8 (S + 136).
  Hypothesis Clc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 120) 8 (S + 1384).
  Hypothesis Clb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 136) 4 lb.
  Hypothesis TAB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 1384) 4 4 1444 codes.
  (* BOTH (b3): the entry is read as two halfwords and put together again: the entries' range *)
  Hypothesis TABr : forall i, 0 <= i < 1444 -> 0 <= codes i < 2 ^ 32.
  Variables (NF x b P L : Z).
  Hypothesis HNF : 0 < NF < 2 ^ 47.
  Hypothesis Hbb : 0 <= b < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= x < P + L.
  (* BOTH (b3): the UBSan check `bgeu next + 1,2`: next is not null *)
  Hypothesis Hx0 : 0 < x.
  Hypothesis AmP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng P L.
  Hypothesis AmN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng NF 64.
  Hypothesis DPN : P + L <= NF + 32 \/ NF + 40 <= P.
  Hypothesis DNS : NF + 64 <= S \/ S + 7176 <= NF.
  Hypothesis DNF : NF + 64 <= FA \/ FA + FN <= NF.
  Hypothesis Zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M P L.
  Hypothesis Cnx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (NF + 32) 8 x.
  Hypothesis Cb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M x 1 b.
  Hypothesis WN : forall y : word, NF + 32 <= bv_unsigned y < NF + 40 -> M y <> None.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504.
  Hypothesis FpS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis FpSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (NF + 32) 8.
  Hypothesis FpNs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ((NF + 32) / 2 ^ 3 + 2147450880) 1.
  Hypothesis FpP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P L.
  Hypothesis FpPs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre hd bt :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H24;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (S + 120) ltac:(lia)) as R104; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (S + 136) ltac:(lia)) as R120;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in R104, R120; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R104, R120.
  Local Ltac pre_m hd bt :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateGarbBase.BITSv_bound (b * 2 ^ bt + hd) lb ltac:(lia)) as Bi;
    assert (Bi7 : 2 ^ lb <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia);
    assert (B128 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hd) lb < 128) by (change 128 with (2 ^ 7); lia).
  Local Ltac pre_n hd bt :=
    pose proof (Z.pow_pos_nonneg 2 bt ltac:(lia)) as P0;
    pose proof (Z.pow_le_mono_r 2 bt 6 ltac:(lia) ltac:(lia)) as P6;
    first [ match goal with HP6 : 2 ^ bt <= 2 ^ 6, HH : 0 <= _ < 2 ^ bt |- _ =>
              assert (BB : 0 <= b * 2 ^ bt < 2 ^ 14) by (clear - Hbb HP6 HH; nia) end
          | assert (BB : 0 <= b * 2 ^ bt < 2 ^ 14) by nia ].
  Local Ltac pre_b hd bt :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hd) lb * 2 ^ 2 + (S + 1384)) ltac:(lia)) as RE;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hd) lb * 2 ^ 2 + (S + 1384) + 3) ltac:(lia)) as RE3;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in RE, RE3; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in RE, RE3;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_bits_range (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hd) lb))) as Rb;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_val_range (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hd) lb))) as Rv;
    pose proof (TABr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hd) lb) ltac:(lia)) as Ce;
    pose proof (Z.mod_pos_bound (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hd) lb)) 65536 ltac:(lia)) as Rl;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range x ltac:(lia)) as Rx; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in Rx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in Rx.

  (* the decode's side goals, as in IbA_Cl1a: the two halves of the entry; the UBSan pointer checks; the entry put
     together *)
  Local Ltac cl_side :=
    lazymatch goal with
    | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _) 2 = Some bs /\ bytes_le_to_Z bs = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val _ =>
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.ctab_read_val OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
    | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _) 2 = Some bs /\ bytes_le_to_Z bs = _ mod 65536 =>
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl1a.cl_read_lo16 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
    | |- Z.lxor (if _ <? _ then 1 else 0) (if _ <? _ then 1 else 0) <> 0 =>
        rewrite ?Z.mod_small by lia;
        match goal with |- Z.lxor (if ?a <? ?b then 1 else 0) (if ?c <? ?d then 1 else 0) <> 0 =>
          destruct (Z.ltb_spec a b), (Z.ltb_spec c d); vm_compute; lia end
    | |- context [Z.lor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val ?c * 2 ^ 16) (?c mod 65536)] =>
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl1a.cl_reasm c) by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl1a.cl_bits_of; rewrite ?Z.mod_small by lia; lia
    end.
  Local Ltac idx := rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP.IbA_Cl0p.ib_idx0_probe, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP.IbA_Cl0p.ib_idx0_probe' by (first [lia | nia]).
  Local Ltac phases Rk :=
    try exact Rk;
    try (rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.zalu_sll_small by lia; idx);
    try symexF_acc;
    try cl_side;
    try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end; sh_rd);
    try sh_rd;
    try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end; sh_sep);
    try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
           replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep);
    try sh_sep;
    try side.
  Local Ltac idxeq hd bt :=
    let ES := fresh "ES" in
    let EI0 := fresh "EI0" in
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.zalu_sll_small b bt ltac:(lia) ltac:(lia) ltac:(lia)) as ES;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP.IbA_Cl0p.ib_idx0_probe (b * 2 ^ bt + hd) lb ltac:(lia) ltac:(lia)) as EI0;
    lazymatch type of ES with
    | ?zs = _ =>
      lazymatch type of EI0 with
      | Z.land ?m _ = ?rhs => assert (EI : Z.land m (zs + hd) = rhs) by (rewrite ES; exact EI0)
      end
    end;
    clear ES EI0;
    assert (EM : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hd) lb * 2 ^ 2 + (S + 1384)) mod 2 ^ 64 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hd) lb * 2 ^ 2 + (S + 1384)) by (apply Z.mod_small; lia);
    assert (EM3 : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hd) lb * 2 ^ 2 + (S + 1384) + 3) mod 2 ^ 64 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hd) lb * 2 ^ 2 + (S + 1384) + 3) by (apply Z.mod_small; lia).
  Local Ltac idxrw :=
    try (match goal with H : Z.land _ _ = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv _ _ |- _ => rewrite !H end);
    try (match goal with H : (_ * 2 ^ 2 + (S + 1384)) mod 2 ^ 64 = _ |- _ => rewrite !H end);
    try (match goal with H : (_ * 2 ^ 2 + (S + 1384) + 3) mod 2 ^ 64 = _ |- _ => rewrite !H end).
  Local Ltac sep_fast0 :=
    first [ solve [ clear - DPN Hx HL HP HNF; try (unfold id in *); lia ]
          | solve [ clear - DNF HFA HFN HNF; try (unfold id in *); lia ]
          | match goal with HB : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv _ _ < 128 |- _ =>
              solve [ clear - DNS HS HNF HB; try (unfold id in *); lia ] end ].
  Local Ltac sep_fast := idxrw; sep_fast0.
  Local Ltac ifast R :=
    idxrw;
    first [ solve [ cl_side ] | solve [ sep_fast0 ]
          | match goal with HB : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv _ _ < 128 |- _ =>
              solve [ clear - HB HS; Z.div_mod_to_equations; lia ] end
          | solve [ sh_rd ] | solve [ phases R ] ].
  Local Ltac acc_fast :=
    idxrw;
    lazymatch goal with
    | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in ?RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?E, ?n) =>
        let nz := eval cbv in (Z.of_nat n) in
        first [ match goal with HB : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv _ _ < 128 |- _ =>
                  solve [ apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ RNG _ _ E n nz FpSs eq_refl);
                          [ lia | clear - HS HB; Z.div_mod_to_equations; lia ] ] end
              | solve [ apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ RNG _ _ E n nz FpPs eq_refl);
                        [ lia | clear - Hx HP HL; Z.div_mod_to_equations; lia ] ]
              | solve [ symexF_acc ] ]
    end.
  Local Ltac cw R :=
    lazymatch goal with
    | |- exists (_ : bvmap 5 word), _ => idtac
    | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ _ => first [ solve [ acc_fast ] | dU1 ltac:(phases R) ]
    | |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zaluw] => first [ solve [ ifast R ] | dU1 ltac:(phases R) ]
    | |- _ \/ _ => first [ solve [ sep_fast ] | dU1 ltac:(phases R) ]
    | |- _ => dU1 ltac:(phases R)
    end.

  (** the PULL's head, have > 0: the byte makes here.bits fit: decoded (here in a2, here >> 8 in s6, here.bits in s4) *)
  Lemma cl_pull_done : forall hd bt have,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 120) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 136) / 2 ^ 3 + 2147450880) ->
    0 <= hd < 2 ^ bt -> 0 <= bt <= 6 -> 0 < have < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hd) lb)) <= bt + 8 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl1a.cl_P) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl1a.cl_C) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (b * 2 ^ bt + hd) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bt + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bt + 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (have - 1)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hd) lb)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hd) lb) / 2 ^ 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hd) lb)))
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 18; 20; 21; 22; 24; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using AmN AmP AmS C440 C464 Cb Clb Clc Cnx DNF DNS DPN DS FpF FpN FpP FpPs FpS FpSs H24 H9 HFA HFN HL HNF HP HPL HS HSa Hbb Hlb Hx Hx0 TAB TABr WN Zp Zs.
    intros hd bt have H26 H18 H20 H21 H17 H28 H30 H31 Hh Hb Hhv Hcb. pre hd bt. pre_m hd bt. pre_n hd bt. pre_b hd bt. idxeq hd bt. unfold cl_P, cl_C.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - dhide. symexF_open s6a_segs clPC_C 100%nat [true; true; true; false; false; true; true; true; true; false; false; true]
        [RVal (EVar 42%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 43%nat);
         RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat);
         RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 46%nat)]
        [(9, EVar 32%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 41%nat); (18, EVar 41%nat);
         (24, EVar 44%nat); (17, EVar 45%nat); (28, ELit 2); (30, EVar 34%nat); (31, EVar 35%nat)]
        [(32%nat, 2^59); (33%nat, 2^6); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48);
         (39%nat, 8); (40%nat, 65536); (41%nat, 7); (42%nat, 2^47); (43%nat, 256); (44%nat, 2^31); (45%nat, 2^48);
         (46%nat, 65536)]
        NoRegions [FA; hd; (S + 120) / 2 ^ 3 + 2147450880; (S + 136) / 2 ^ 3 + 2147450880; S + 120; S + 1384; S + 136;
                   lb; code_val (codes (BITSv (b * 2 ^ bt + hd) lb)); bt; x; b; have; NF + 32;
                   codes (BITSv (b * 2 ^ bt + hd) lb) mod 65536] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0xe90))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PD0" G end.
      dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-PD0" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia | match goal with |- ?G => idtac "G25-PD0" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G21-PD0" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [f_equal; rewrite ?Z.mod_small by lia; lia | match goal with |- ?G => idtac "G18-PD0" G end; fail]|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G24-PD0" G end; fail]|].
      split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [rewrite ?zalu_sll_small by nia; idx; rewrite (cl_reasm _) by lia; reflexivity | match goal with |- ?G => idtac "G12-PD0" G end; fail]|].
      split; [symex_reg HR (22%bv : reg) as A; rewrite A; first [rewrite ?zalu_sll_small by nia; idx; rewrite (cl_reasm _) by lia; reflexivity | match goal with |- ?G => idtac "G22-PD0" G end; fail]|].
      split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [rewrite ?zalu_sll_small by nia; idx; rewrite (cl_reasm _) by lia; rewrite cl_bits_of; reflexivity | match goal with |- ?G => idtac "G20-PD0" G end; fail]|].
      fr_done Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      dhide. symexF_open s6a_segs clPC_C 100%nat [true; true; true; true; true; false; true; true; true; true; false; false; true]
        [RVal (EVar 42%nat); RVal (EVar 47%nat); RVal (ELit 0); RVal (EVar 43%nat);
         RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat);
         RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 46%nat)]
        [(9, EVar 32%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 41%nat); (18, EVar 41%nat);
         (24, EVar 44%nat); (17, EVar 45%nat); (28, ELit 2); (30, EVar 34%nat); (31, EVar 35%nat)]
        [(32%nat, 2^59); (33%nat, 2^6); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48);
         (39%nat, 8); (40%nat, 65536); (41%nat, 7); (42%nat, 2^47); (43%nat, 256); (44%nat, 2^31); (45%nat, 2^48);
         (46%nat, 65536); (47%nat, 8)]
        NoRegions [FA; hd; (S + 120) / 2 ^ 3 + 2147450880; (S + 136) / 2 ^ 3 + 2147450880; S + 120; S + 1384; S + 136;
                   lb; code_val (codes (BITSv (b * 2 ^ bt + hd) lb)); bt; x; b; have; NF + 32;
                   codes (BITSv (b * 2 ^ bt + hd) lb) mod 65536; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0xe90))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PD1" G end.
      dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-PD1" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia | match goal with |- ?G => idtac "G25-PD1" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G21-PD1" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [f_equal; rewrite ?Z.mod_small by lia; lia | match goal with |- ?G => idtac "G18-PD1" G end; fail]|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G24-PD1" G end; fail]|].
      split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [rewrite ?zalu_sll_small by nia; idx; rewrite (cl_reasm _) by lia; reflexivity | match goal with |- ?G => idtac "G12-PD1" G end; fail]|].
      split; [symex_reg HR (22%bv : reg) as A; rewrite A; first [rewrite ?zalu_sll_small by nia; idx; rewrite (cl_reasm _) by lia; reflexivity | match goal with |- ?G => idtac "G22-PD1" G end; fail]|].
      split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [rewrite ?zalu_sll_small by nia; idx; rewrite (cl_reasm _) by lia; rewrite cl_bits_of; reflexivity | match goal with |- ?G => idtac "G20-PD1" G end; fail]|].
      fr_done Hfr.
  Qed.

  (** in() served n > 0 bytes: the return leg, the byte; here.bits still short: back to the PULL's head *)
  Lemma cl_ret_more : forall hd bt n T1,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T1 ->
    0 <= hd < 2 ^ bt -> 0 <= bt <= 6 -> 0 < n < 2 ^ 31 -> 0 <= T1 < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 264) 8 ((S + 136) / 2 ^ 3 + 2147450880) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 272) 8 ((S + 120) / 2 ^ 3 + 2147450880) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 472) 8 (NF + 32) ->
    bt + 8 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hd) lb)) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl1a.cl_R) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl1a.cl_P) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (b * 2 ^ bt + hd) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bt + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bt + 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (n - 1)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hd) lb)))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T1
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 120) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 136) / 2 ^ 3 + 2147450880)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 17; 18; 20; 21; 22; 24; 25; 28; 29; 30; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using AmN AmP AmS C440 C464 Cb Clb Clc Cnx DNF DNS DPN DS FpF FpN FpP FpPs FpS FpSs H24 H9 HFA HFN HL HNF HP HPL HS HSa Hbb Hlb Hx Hx0 TAB TABr WN Zp Zs.
    intros hd bt n T1 H26 H18 H20 H10 H27 Hh Hb Hn HT1 C264 C272 C472 Hcb. pre hd bt. pre_m hd bt. pre_n hd bt. pre_b hd bt. idxeq hd bt. unfold cl_R, cl_P.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - dhide. symexF_open s6a_segs clPC_C 100%nat [true; true; true; false; false; true; true; true; true; false; false; false]
        [RVal (EVar 35%nat); RVal (EVar 34%nat); RVal (EVar 45%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 43%nat);
         RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat);
         RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 46%nat)]
        [(9, EVar 32%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 41%nat); (18, EVar 41%nat);
         (10, EVar 44%nat); (27, EVar 47%nat)]
        [(32%nat, 2^59); (33%nat, 2^6); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48);
         (39%nat, 8); (40%nat, 65536); (41%nat, 7); (42%nat, 2^47); (43%nat, 256); (44%nat, 2^31); (45%nat, 2^48);
         (46%nat, 65536); (47%nat, 2^64)]
        NoRegions [FA; hd; (S + 120) / 2 ^ 3 + 2147450880; (S + 136) / 2 ^ 3 + 2147450880; S + 120; S + 1384; S + 136;
                   lb; code_val (codes (BITSv (b * 2 ^ bt + hd) lb)); bt; x; b; n; NF + 32;
                   codes (BITSv (b * 2 ^ bt + hd) lb) mod 65536; T1] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0xea4))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RM0" G end.
      dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-RM0" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia | match goal with |- ?G => idtac "G25-RM0" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G21-RM0" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [f_equal; rewrite ?Z.mod_small by lia; lia | match goal with |- ?G => idtac "G18-RM0" G end; fail]|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G24-RM0" G end; fail]|].
      split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [rewrite ?zalu_sll_small by nia; idx; rewrite (cl_reasm _) by lia; rewrite cl_bits_of; reflexivity | match goal with |- ?G => idtac "G20-RM0" G end; fail]|].
      split; [symex_reg HR (17%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G17-RM0" G end; fail]|].
      split; [symex_reg HR (28%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G28-RM0" G end; fail]|].
      split; [symex_reg HR (29%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G29-RM0" G end; fail]|].
      split; [symex_reg HR (30%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G30-RM0" G end; fail]|].
      split; [symex_reg HR (31%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G31-RM0" G end; fail]|].
      fr_done Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      dhide. symexF_open s6a_segs clPC_C 100%nat [true; true; true; true; true; false; true; true; true; true; false; false; false]
        [RVal (EVar 35%nat); RVal (EVar 34%nat); RVal (EVar 45%nat); RVal (EVar 42%nat); RVal (EVar 48%nat); RVal (ELit 0); RVal (EVar 43%nat);
         RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat);
         RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 46%nat)]
        [(9, EVar 32%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 41%nat); (18, EVar 41%nat);
         (10, EVar 44%nat); (27, EVar 47%nat)]
        [(32%nat, 2^59); (33%nat, 2^6); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48);
         (39%nat, 8); (40%nat, 65536); (41%nat, 7); (42%nat, 2^47); (43%nat, 256); (44%nat, 2^31); (45%nat, 2^48);
         (46%nat, 65536); (47%nat, 2^64); (48%nat, 8)]
        NoRegions [FA; hd; (S + 120) / 2 ^ 3 + 2147450880; (S + 136) / 2 ^ 3 + 2147450880; S + 120; S + 1384; S + 136;
                   lb; code_val (codes (BITSv (b * 2 ^ bt + hd) lb)); bt; x; b; n; NF + 32;
                   codes (BITSv (b * 2 ^ bt + hd) lb) mod 65536; T1; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0xea4))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RM1" G end.
      dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-RM1" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia | match goal with |- ?G => idtac "G25-RM1" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G21-RM1" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [f_equal; rewrite ?Z.mod_small by lia; lia | match goal with |- ?G => idtac "G18-RM1" G end; fail]|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G24-RM1" G end; fail]|].
      split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [rewrite ?zalu_sll_small by nia; idx; rewrite (cl_reasm _) by lia; rewrite cl_bits_of; reflexivity | match goal with |- ?G => idtac "G20-RM1" G end; fail]|].
      split; [symex_reg HR (17%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G17-RM1" G end; fail]|].
      split; [symex_reg HR (28%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G28-RM1" G end; fail]|].
      split; [symex_reg HR (29%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G29-RM1" G end; fail]|].
      split; [symex_reg HR (30%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G30-RM1" G end; fail]|].
      split; [symex_reg HR (31%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G31-RM1" G end; fail]|].
      fr_done Hfr.
  Qed.

  (** in() served n > 0 bytes: the return leg, the byte; here.bits fits: decoded *)
  Lemma cl_ret_done : forall hd bt n T1,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T1 ->
    0 <= hd < 2 ^ bt -> 0 <= bt <= 6 -> 0 < n < 2 ^ 31 -> 0 <= T1 < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 264) 8 ((S + 136) / 2 ^ 3 + 2147450880) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 272) 8 ((S + 120) / 2 ^ 3 + 2147450880) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 472) 8 (NF + 32) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hd) lb)) <= bt + 8 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl1a.cl_R) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl1a.cl_C) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (b * 2 ^ bt + hd) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bt + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bt + 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (n - 1)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hd) lb)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hd) lb) / 2 ^ 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hd) lb)))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T1
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 120) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 136) / 2 ^ 3 + 2147450880)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 17; 18; 20; 21; 22; 24; 25; 28; 29; 30; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using AmN AmP AmS C440 C464 Cb Clb Clc Cnx DNF DNS DPN DS FpF FpN FpP FpPs FpS FpSs H24 H9 HFA HFN HL HNF HP HPL HS HSa Hbb Hlb Hx Hx0 TAB TABr WN Zp Zs.
    intros hd bt n T1 H26 H18 H20 H10 H27 Hh Hb Hn HT1 C264 C272 C472 Hcb. pre hd bt. pre_m hd bt. pre_n hd bt. pre_b hd bt. idxeq hd bt. unfold cl_R, cl_C.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - dhide. symexF_open s6a_segs clPC_C 100%nat [true; true; true; false; false; true; true; true; true; false; false; true]
        [RVal (EVar 35%nat); RVal (EVar 34%nat); RVal (EVar 45%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 43%nat);
         RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat);
         RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 46%nat)]
        [(9, EVar 32%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 41%nat); (18, EVar 41%nat);
         (10, EVar 44%nat); (27, EVar 47%nat)]
        [(32%nat, 2^59); (33%nat, 2^6); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48);
         (39%nat, 8); (40%nat, 65536); (41%nat, 7); (42%nat, 2^47); (43%nat, 256); (44%nat, 2^31); (45%nat, 2^48);
         (46%nat, 65536); (47%nat, 2^64)]
        NoRegions [FA; hd; (S + 120) / 2 ^ 3 + 2147450880; (S + 136) / 2 ^ 3 + 2147450880; S + 120; S + 1384; S + 136;
                   lb; code_val (codes (BITSv (b * 2 ^ bt + hd) lb)); bt; x; b; n; NF + 32;
                   codes (BITSv (b * 2 ^ bt + hd) lb) mod 65536; T1] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0xea4))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RD0" G end.
      dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-RD0" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia | match goal with |- ?G => idtac "G25-RD0" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G21-RD0" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [f_equal; rewrite ?Z.mod_small by lia; lia | match goal with |- ?G => idtac "G18-RD0" G end; fail]|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G24-RD0" G end; fail]|].
      split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [rewrite ?zalu_sll_small by nia; idx; rewrite (cl_reasm _) by lia; reflexivity | match goal with |- ?G => idtac "G12-RD0" G end; fail]|].
      split; [symex_reg HR (22%bv : reg) as A; rewrite A; first [rewrite ?zalu_sll_small by nia; idx; rewrite (cl_reasm _) by lia; reflexivity | match goal with |- ?G => idtac "G22-RD0" G end; fail]|].
      split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [rewrite ?zalu_sll_small by nia; idx; rewrite (cl_reasm _) by lia; rewrite cl_bits_of; reflexivity | match goal with |- ?G => idtac "G20-RD0" G end; fail]|].
      split; [symex_reg HR (17%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G17-RD0" G end; fail]|].
      split; [symex_reg HR (28%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G28-RD0" G end; fail]|].
      split; [symex_reg HR (29%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G29-RD0" G end; fail]|].
      split; [symex_reg HR (30%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G30-RD0" G end; fail]|].
      split; [symex_reg HR (31%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G31-RD0" G end; fail]|].
      fr_done Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      dhide. symexF_open s6a_segs clPC_C 100%nat [true; true; true; true; true; false; true; true; true; true; false; false; true]
        [RVal (EVar 35%nat); RVal (EVar 34%nat); RVal (EVar 45%nat); RVal (EVar 42%nat); RVal (EVar 48%nat); RVal (ELit 0); RVal (EVar 43%nat);
         RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat);
         RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 46%nat)]
        [(9, EVar 32%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 41%nat); (18, EVar 41%nat);
         (10, EVar 44%nat); (27, EVar 47%nat)]
        [(32%nat, 2^59); (33%nat, 2^6); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48);
         (39%nat, 8); (40%nat, 65536); (41%nat, 7); (42%nat, 2^47); (43%nat, 256); (44%nat, 2^31); (45%nat, 2^48);
         (46%nat, 65536); (47%nat, 2^64); (48%nat, 8)]
        NoRegions [FA; hd; (S + 120) / 2 ^ 3 + 2147450880; (S + 136) / 2 ^ 3 + 2147450880; S + 120; S + 1384; S + 136;
                   lb; code_val (codes (BITSv (b * 2 ^ bt + hd) lb)); bt; x; b; n; NF + 32;
                   codes (BITSv (b * 2 ^ bt + hd) lb) mod 65536; T1; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0xea4))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk. 1: cw Rk.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RD1" G end.
      dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-RD1" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia | match goal with |- ?G => idtac "G25-RD1" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G21-RD1" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [f_equal; rewrite ?Z.mod_small by lia; lia | match goal with |- ?G => idtac "G18-RD1" G end; fail]|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G24-RD1" G end; fail]|].
      split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [rewrite ?zalu_sll_small by nia; idx; rewrite (cl_reasm _) by lia; reflexivity | match goal with |- ?G => idtac "G12-RD1" G end; fail]|].
      split; [symex_reg HR (22%bv : reg) as A; rewrite A; first [rewrite ?zalu_sll_small by nia; idx; rewrite (cl_reasm _) by lia; reflexivity | match goal with |- ?G => idtac "G22-RD1" G end; fail]|].
      split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [rewrite ?zalu_sll_small by nia; idx; rewrite (cl_reasm _) by lia; rewrite cl_bits_of; reflexivity | match goal with |- ?G => idtac "G20-RD1" G end; fail]|].
      split; [symex_reg HR (17%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G17-RD1" G end; fail]|].
      split; [symex_reg HR (28%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G28-RD1" G end; fail]|].
      split; [symex_reg HR (29%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G29-RD1" G end; fail]|].
      split; [symex_reg HR (30%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G30-RD1" G end; fail]|].
      split; [symex_reg HR (31%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G31-RD1" G end; fail]|].
      fr_done Hfr.
  Qed.

End Dec.
End FXG.

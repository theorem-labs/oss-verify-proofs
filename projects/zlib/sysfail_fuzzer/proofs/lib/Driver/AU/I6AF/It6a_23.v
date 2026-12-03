(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge Step Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState Inftrees.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import Rod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import Callee6ia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF Require Import ItCtxa.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
 


Local Ltac accq_clear := let X := fresh "accq" in pose proof I as X; clear - X.
Local Ltac accq_lia := first [ solve [ accq_clear; lia ] | lia ].
Local Ltac accq_dlia := first [ solve [ accq_clear; Z.div_mod_to_equations; lia ] | Z.div_mod_to_equations; lia ].
#[local] Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in ?RNG (?a, ?n) =>
    lazymatch a with
    | zw (?X / 2 ^ 3 + ?c) =>
        match goal with
        | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
            let b := lazymatch P with ?v + _ => v | ?v => v end in
            lazymatch X with context [b] => idtac end;
            eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n); [exact H | reflexivity | accq_lia | accq_dlia]
        end
    | _ =>
        match goal with
        | H : rng RNG ?lo ?len |- _ =>
            lazymatch lo with _ / 2 ^ 3 + _ => fail | _ => idtac end;
            let b := lazymatch lo with ?v + _ => v | ?v => v end in
            lazymatch a with context [b] => idtac end;
            eapply (rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | accq_lia | accq_lia]
        end
    end
  end.


Local Ltac kq_clear := let X := fresh "kq" in pose proof I as X; clear - X.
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
Local Ltac keep_arith_nodiv :=
  keep_arith;
  repeat match goal with
         | H : context [Z.div _ _] |- _ => clear H
         | H : context [Z.modulo _ _] |- _ => clear H
         end.
Local Ltac slia := first [ solve [ keep_arith; lia ] | lia ].


Local Ltac obF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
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
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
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
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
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
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac obT := lazymatch goal with |- ?G => change (@id Prop G) end.
Local Ltac obC_acc := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT.
Local Ltac obC_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  obT.
Local Ltac obG_acc := lazymatch goal with |- @id Prop ?G => change G; cbv beta iota; symex_cbn; try symexF_acc end.
Local Ltac obG_sok := lazymatch goal with |- @id Prop ?G => change G; try (split; [lia|]); try (split; [lia|]); symex_auto end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.



Definition SAVEDi (regs0 : bvmap 5 word) : list (Z * nat * Z) :=
  let u := fun k : reg => bv_unsigned (getr regs0 k) in
  [(248, 8%nat, u 1%bv); (248 - 8, 8%nat, u 8%bv); (232, 8%nat, u 9%bv); (232 - 8, 8%nat, u 18%bv); (216, 8%nat, u 19%bv);
   (208, 8%nat, u 20%bv); (200, 8%nat, u 21%bv); (192, 8%nat, u 22%bv); (184, 8%nat, u 23%bv); (176, 8%nat, u 24%bv);
   (168, 8%nat, u 25%bv); (160, 8%nat, u 26%bv); (152, 8%nat, u 27%bv)].

 
Lemma cell_write_same_eq : forall mem a a' (w : nat) v v',
  a' = a -> v' mod 2 ^ (8 * Z.of_nat w) = v mod 2 ^ (8 * Z.of_nat w) -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  cell s6a_segs (wbytes mem (zw a') (Z_to_le_bytes w v')) a w v.
Proof using.
  intros mem a a' w v v' -> Hv Ha Haw. eapply cell_mod; [apply cell_write_same; lia | symmetry; exact Hv].
Qed.

Definition itCa0' : cfg := CFG [] [] [EVar 1%nat] [A_STKMALLOC 2] [].

Section Seg0.
Context {M : word -> option byte} {R : bvmap 5 word} {ty : codetype} {S lo codes pb usp : Z}.
Hypothesis H10 : getr R 10 = zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Callee6i.cty6 ty).
Hypothesis H11 : getr R 11 = zw (S + 168 + 2 * lo).
Hypothesis H12 : getr R 12 = zw codes.
Hypothesis H13 : getr R 13 = zw (S + 160).
Hypothesis H14 : getr R 14 = zw pb.
Hypothesis H15 : getr R 15 = zw (S + 808).
Hypothesis H2 : getr R 2 = zw usp.
Hypothesis Hpb : pb = S + 136 \/ pb = S + 140.
Hypothesis HS : 0 < S /\ S + 7176 < 2 ^ 63.
Hypothesis Hlo : 0 <= lo /\ lo + codes <= 320 /\ 0 <= codes <= 288.
Hypothesis Husp : ATOP + 4096 + ITSTK_a <= usp.
Hypothesis Hu16 : usp mod 16 = 0.
Hypothesis Hm : mapped M (usp - ITSTK_a) ITSTK_a.
Hypothesis Ham : amem_rng (usp - ITSTK_a) ITSTK_a.
Hypothesis HRT : rt_cellsA M.
Context {RNG : footprint}.
Hypothesis FpI : rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo).
Hypothesis FpU : rng RNG (usp - ITSTK_a) ITSTK_a.

 
Local Ltac mlia := first [ solve [ kq_clear; Z.to_euclidean_division_equations; lia ]
                         | solve [ keep_arith_nodiv; Z.to_euclidean_division_equations; lia ]
                         | solve [ keep_arith; Z.to_euclidean_division_equations; lia ]
                         | (Z.to_euclidean_division_equations; lia) ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac slot :=
  repeat (first [ apply cell_write_same_eq; [lia | first [reflexivity | f_equal; lia] | lia | cbn; lia]
                | apply cell_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | cbn; lia | lia | cbn; lia | cbn; lia] ]).

Lemma it_seg0a :
  exists R1 m1, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_table) : word) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.A_STKMALLOC 2)) m1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R1 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF.ItCtxa.IT_SMRET /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R1 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF.ItCtxa.it_s1 usp) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R1 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw usp /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R1 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 160
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R1 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R1 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pb /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R1 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 808) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R1 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 168 + 2 * lo)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R1 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Callee6i.cty6 ty) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R1 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw codes /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R1 4 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 4
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R1 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF.ItCtxa.it_s1 usp) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R1 3 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 3
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(usp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.Callee6ia.ITSTK_a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.Callee6ia.ITSTK_a)] M m1 /\ (forall x, M x <> None -> m1 x <> None)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.fcells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs (usp - 256) m1 (SAVEDi R) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF.ItCtxa.it_s1 usp + 120) 8 (S + 160).
Proof using FpI FpU H10 H11 H12 H13 H14 H15 H2 HRT HS Ham Hlo Hm Hpb Hu16 Husp.
  pose proof Hm as Hm'. unfold mapped in Hm'.
  destruct HRT as (Hshb & Huar & HUG & _ & _).
  pose proof (shbase_cells s6a_segs M Hshb) as (Hgot & Hvar).
  pose proof (CellBridge.rw_cells_C8_cell s6a_segs M _ _ HUG) as Hug.
  pose proof (CellBridge.rw_cells_C4_cell s6a_segs M _ _ Huar) as Hflag.
  pose proof (ATOP_range) as HAT.
  assert (Hty : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Callee6i.cty6 ty < 3) by (destruct ty; cbn; lia).
  pose proof Ham as Ham'. unfold amem_rng, SHB, HIGHMEM_LO in Ham'.
  unfold ATOP_MIN, ATOP_MAX, ITSTK_a, ITFR_a, Callee6a.AM_STK in *.
  assert (Hs1 : Z.land (usp + -256) (-32) = usp - 256 \/ Z.land (usp + -256) (-32) = usp - 272).
  { pose proof (it_s1_range usp Hu16 ltac:(unfold ITFR_a; lia)) as [E _]. unfold it_s1, ITFR_a in E.
    replace (usp + -256) with (usp - 256) by lia. exact E. }
  unfold cell in Hgot, Hvar, Hug, Hflag.
  change (rdn s6a_segs M (zw A_SHGOT) 8 = Some (Z_to_le_bytes 8 A_SHVAR))
    with (rdn s6a_segs M (zw (0 + AddrAUS.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 AddrAUS.d___asan_shadow_memory_dynamic_address)) in Hgot.
  change (rdn s6a_segs M (zw A_SHVAR) 8 = Some (Z_to_le_bytes 8 SHB))
    with (rdn s6a_segs M (zw (0 + AddrAUS.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) in Hvar.
  change (rdn s6a_segs M (zw A_UARGOT) 8 = Some (Z_to_le_bytes 8 (bv_unsigned (Z_to_bv 64 A_UAR))))
    with (rdn s6a_segs M (zw (0 + AddrAUS.a___asan_stack_malloc_0_2)) 8 = Some (Z_to_le_bytes 8 AddrAUS.d___asan_option_detect_stack_use_after_return)) in Hug.
  change (rdn s6a_segs M (zw A_UAR) 4 = Some (Z_to_le_bytes 4 (bv_unsigned (Z_to_bv 64 1))))
    with (rdn s6a_segs M (zw (0 + AddrAUS.d___asan_option_detect_stack_use_after_return)) 4 = Some (Z_to_le_bytes 4 1)) in Hflag.
  obF_open s6a_segs itCa0' 200%nat [false]
    [RVal (ELit AddrAUS.d___asan_option_detect_stack_use_after_return);
     RVal (ELit AddrAUS.d___asan_shadow_memory_dynamic_address); RVal (ELit 1); RVal (ELit 2147450880)]
    [(10, EVar 32%nat); (11, EVar 33%nat); (12, EVar 34%nat); (13, EVar 35%nat); (14, EVar 36%nat); (15, EVar 37%nat);
     (2, EVar 38%nat)]
    [(32%nat, 3); (33%nat, 2^63); (34%nat, 289); (35%nat, 2^63); (36%nat, 2^63); (37%nat, 2^63); (38%nat, 2^63)]
    NoRegions [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Callee6i.cty6 ty; S + 168 + 2 * lo; codes; S + 160; pb; S + 808; usp] NoVals F0 F0' RNG
    (mkst R ((waddr! AddrAUS.f_inflate_table) : word) M s6a_rom) R1 HR Hfr Hms.
   
  6: obC_acc.
  24: obG_acc.
  23: obG_acc.
  22: obG_acc.
  21: obG_acc.
  20: obG_acc.
  19: obG_acc.
  18: obG_acc.
  17: obG_acc.
  16: obG_acc.
  15: obG_acc.
  14: obG_acc.
  13: obG_acc.
  12: obG_acc.
  11: obG_acc.
  10: obG_acc.
  9: obG_acc.
  8: obG_acc.
  7: obG_acc.
  6: obG_acc.
   
  5: obC_sok.
  22: obG_sok.
  21: obG_sok.
  20: obG_sok.
  19: obG_sok.
  18: obG_sok.
  17: obG_sok.
  16: obG_sok.
  15: obG_sok.
  14: obG_sok.
  13: obG_sok.
  12: obG_sok.
  11: obG_sok.
  10: obG_sok.
  9: obG_sok.
  8: obG_sok.
  7: obG_sok.
  6: obG_sok.
  5: obG_sok.
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: obF_sc.
  all: try symex_read_auto.
  all: try (left; destruct Hs1 as [Hs1|Hs1]; rewrite ?Hs1; mlia).
  all: try (destruct Hs1 as [Hs1|Hs1]; rewrite ?Hs1; mlia).
  all: try side.
  all: try mlia.
  exists R1. eexists.
  assert (Epc : zw (A_STKMALLOC 2) = ((waddr! AddrAUS.f___asan_stack_malloc_2) : word)) by (apply bv_eq; vm_compute; reflexivity).
  split; [rewrite Epc; exact Hms|].
  symex_reg HR (1%bv : reg) as A1. symex_reg HR (2%bv : reg) as A2. symex_reg HR (8%bv : reg) as A8.
  symex_reg HR (10%bv : reg) as A10. symex_reg HR (20%bv : reg) as A20. symex_reg HR (19%bv : reg) as A19.
  symex_reg HR (21%bv : reg) as A21. symex_reg HR (22%bv : reg) as A22. symex_reg HR (23%bv : reg) as A23.
  symex_reg HR (25%bv : reg) as A25. symex_reg HR (9%bv : reg) as A9.
  split; [rewrite A1; reflexivity|].
  split; [rewrite A2; unfold it_s1, ITFR_a; f_equal; f_equal; lia|].
  split; [exact A8|]. split; [exact A10|]. split; [rewrite A20; reflexivity|].
  split; [exact A19|]. split; [exact A21|]. split; [exact A22|]. split; [exact A23|]. split; [exact A25|].
  split; [apply Hfr; reflexivity|].
  split; [rewrite A9; unfold it_s1, ITFR_a; f_equal; f_equal; lia|].
  split; [apply Hfr; reflexivity|].
  replace (it_s1 usp) with (Z.land (usp + -256) (-32)) by (unfold it_s1, ITFR_a; f_equal; lia).
  set (s1v := Z.land (usp + -256) (-32)) in *.
  split.
  { repeat (apply agree_out_wbytes;
            [| lia
             | rewrite ?length_Z_to_le_bytes; cbn; lia
             | intros x Hx; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; lia ]).
    apply agree_out_refl. }
  split; [intros x Hx; repeat apply wbytes_grows; exact Hx|].
  split.
  { unfold SAVEDi. cbv beta.
    apply fcells_cons; [slot |].
    apply fcells_cons; [slot |].
    apply fcells_cons; [slot |].
    apply fcells_cons; [slot |].
    apply fcells_cons; [slot |].
    apply fcells_cons; [slot |].
    apply fcells_cons; [slot |].
    apply fcells_cons; [slot |].
    apply fcells_cons; [slot |].
    apply fcells_cons; [slot |].
    apply fcells_cons; [slot |].
    apply fcells_cons; [slot |].
    apply fcells_cons; [slot |].
    apply fcells_nil. }
  slot.
Qed.
End Seg0.

 
Lemma mrd_cell1_0 : forall m a, cell s6a_segs m a 1 0 -> Mem.mrd s6a_segs m (Mem.wa a) = Some (Z_to_bv 8 0).
Proof using.
  intros m a H. unfold cell in H. change (Z_to_le_bytes 1 0) with [Z_to_bv 8 0] in H.
  rewrite Mem.rdn_unfold in H. cbv beta iota in H. change (Mem.wa a) with (zw a).
  destruct (Mem.mrd s6a_segs m (zw a)) as [b|]; [|discriminate].
  rewrite Mem.rdn_unfold in H. cbv beta iota in H. injection H as Hb. rewrite Hb. reflexivity.
Qed.

Lemma shz0_32 : forall m P, 0 <= P -> P mod 8 = 0 -> P + 32 <= 2 ^ 60 ->
  (forall i, 0 <= i < 4 -> cell s6a_segs m (P / 2 ^ 3 + 2147450880 + i) 1 0) -> shz0 s6a_segs m P 32.
Proof using.
  intros m P H0 H8 H1 C. unfold shz0, Arr.u8ro, Mem.bytes_at.
  assert (EN : nshz P 32 = 4%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.to_euclidean_division_equations; lia. }
  assert (ES : shadow_of P = P / 2 ^ 3 + 2147450880) by (unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  rewrite EN, ES. assert (0 <= P / 2 ^ 3 <= 2 ^ 57) by (change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia).
  split; [lia|]. split; [cbn [length repeat]; lia|].
  intros i Hi. cbn [length repeat] in Hi.
  destruct i as [|[|[|[|i]]]]; [| | | | lia]; cbn [nth_error repeat]; apply mrd_cell1_0; cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
    first [ rewrite Z.add_0_r; replace (P / 2 ^ 3 + 2147450880) with (P / 2 ^ 3 + 2147450880 + 0) by lia; apply C; lia
          | apply C; lia ].
Qed.



Definition itCsu : cfg := CFG [] [] [] [Callee6a.A6A_ASAN_MEMSET] [].
Definition su_clob : list reg := [1; 2; 10; 11; 12; 18; 24; 26; 27]%bv.
Lemma Epc : zw Callee6a.A6A_ASAN_MEMSET = ((waddr! AddrAUS.f___asan_memset) : word).
Proof using. apply bv_eq; vm_compute; reflexivity. Qed.

Section Setup.
Context {s1 : Z}.
Hypothesis Hs1 : ATOP + 4096 <= s1 - 4096 /\ s1 + 256 <= 2 ^ 47 /\ s1 mod 32 = 0.
Context {RNG : footprint}.

 
Local Ltac mlia := first [ solve [ kq_clear; Z.to_euclidean_division_equations; lia ]
                         | solve [ keep_arith_nodiv; Z.to_euclidean_division_equations; lia ]
                         | solve [ keep_arith; Z.to_euclidean_division_equations; lia ]
                         | (Z.to_euclidean_division_equations; lia) ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac slotm :=
  repeat (first [ apply cell_write_same_eq; [mlia | first [reflexivity | f_equal; mlia] | mlia | cbn; mlia]
                | apply cell_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; mlia | cbn; mlia | mlia | cbn; mlia | cbn; mlia] ]).
Local Ltac agree_tac :=
  repeat (apply agree_out_wbytes;
          [| mlia
           | rewrite ?length_Z_to_le_bytes; cbn; mlia
           | intros x Hx; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; mlia ]);
  apply agree_out_refl.
 
Local Ltac slotl :=
  repeat (first [ apply cell_write_same_eq; [lia | first [reflexivity | f_equal; lia] | lia | cbn; lia]
                | apply cell_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | cbn; lia | lia | cbn; lia | cbn; lia] ]).
Local Ltac agree_l :=
  repeat (apply agree_out_wbytes;
          [| lia
           | rewrite ?length_Z_to_le_bytes; cbn; lia
           | intros x Hx; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; lia ]);
  apply agree_out_refl.
 
Local Ltac slotk := first [solve [keep_arith; slotl] | slotl].
Local Ltac agree_k := first [solve [keep_arith; agree_l] | agree_l].

 
Lemma blk_SUf : forall regs m F,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw s1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw s1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB ->
  0 < F -> F mod 64 = 0 -> F + 256 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP ->
  (forall x : word, F <= bv_unsigned x < F + 24 -> m x <> None) ->
  (forall x : word, F / 2 ^ 3 + 2147450880 <= bv_unsigned x < F / 2 ^ 3 + 2147450880 + 20 -> m x <> None) ->
  (forall x : word, s1 + 144 <= bv_unsigned x < s1 + 152 -> m x <> None) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG s1 256 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG F 24 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (F / 2 ^ 3 + 2147450880) 20 ->
  exists R m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF.ItCtxa.IT_SMRET) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.A6A_ASAN_MEMSET) m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF.ItCtxa.IT_MSRET /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw s1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (F + 32) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 32
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw F /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (F + 32) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (F / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw F
    /\ (forall r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r su_clob = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(s1 + 144, 8); (F, 24); (F / 2 ^ 3 + 2147450880, 20)] m m' /\ (forall x, m x <> None -> m' x <> None)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (s1 + 144) 8 F /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (F + 32) 32 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (F + 96) 32.
Proof using Hs1.
  intros regs m F H2 H9 H10 H20 HF0 HF64 HF1 HmF HmSh HmS Fps1 FpF FpFs.
  pose proof ATOP_range as HAT. unfold ATOP_MIN, ATOP_MAX in HAT.
  assert (HD : 0 <= F / 2 ^ 3 <= 2 ^ 44) by (change (2 ^ 3) with 8; mlia).
  obF_open s6a_segs itCsu 80%nat [true] (@nil (option expr))
    [(2, EVar 32%nat); (9, EVar 32%nat); (10, EVar 33%nat); (20, ELit 2147450880)]
    [(32%nat, 2^63); (33%nat, 2^63)] NoRegions [s1; F] NoVals F0 F0' RNG
    (mkst regs (zw IT_SMRET) m s6a_rom) R HR Hfr Hms.
   
  6: obC_acc.
  29: obG_acc.
  28: obG_acc.
  27: obG_acc.
  26: obG_acc.
  25: obG_acc.
  24: obG_acc.
  23: obG_acc.
  22: obG_acc.
  21: obG_acc.
  20: obG_acc.
  19: obG_acc.
  18: obG_acc.
  17: obG_acc.
  16: obG_acc.
  15: obG_acc.
  14: obG_acc.
  13: obG_acc.
  12: obG_acc.
  11: obG_acc.
  10: obG_acc.
  9: obG_acc.
  8: obG_acc.
  7: obG_acc.
  6: obG_acc.
   
  5: obC_sok.
  31: obG_sok.
  30: obG_sok.
  29: obG_sok.
  28: obG_sok.
  27: obG_sok.
  26: obG_sok.
  25: obG_sok.
  24: obG_sok.
  23: obG_sok.
  22: obG_sok.
  21: obG_sok.
  20: obG_sok.
  19: obG_sok.
  18: obG_sok.
  17: obG_sok.
  16: obG_sok.
  15: obG_sok.
  14: obG_sok.
  13: obG_sok.
  12: obG_sok.
  11: obG_sok.
  10: obG_sok.
  9: obG_sok.
  8: obG_sok.
  7: obG_sok.
  6: obG_sok.
  5: obG_sok.
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: obF_sc.
  all: try side.
  all: try mlia.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "SUF-LEFT" G end.
  exists R; eexists; split; [rewrite Epc; exact Hms|].
  symex_reg HR (1%bv : reg) as A1. symex_reg HR (2%bv : reg) as A2. symex_reg HR (10%bv : reg) as A10.
  symex_reg HR (11%bv : reg) as A11. symex_reg HR (12%bv : reg) as A12. symex_reg HR (18%bv : reg) as A18.
  symex_reg HR (24%bv : reg) as A23. symex_reg HR (26%bv : reg) as A26. symex_reg HR (27%bv : reg) as A27.
  split; [rewrite A1; reflexivity|]. split; [exact A2|]. split; [rewrite A10; reflexivity|].
  split; [exact A11|]. split; [exact A12|]. split; [exact A18|]. split; [rewrite A23; reflexivity|].
  split; [rewrite A26; f_equal; mlia|]. split; [exact A27|].
  split; [intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity|].
  assert (HD8 : 8 * (F / 2 ^ 3) = F) by (change (2 ^ 3) with 8; mlia).
  assert (E32 : (F + 32) / 2 ^ 3 = F / 2 ^ 3 + 4 /\ (F + 96) / 2 ^ 3 = F / 2 ^ 3 + 12)
    by (change (2 ^ 3) with 8; split; mlia).
  set (D := F / 2 ^ 3) in *. clearbody D.
  split; [agree_k|].
  split; [intros x Hx; repeat apply wbytes_grows; exact Hx|].
  split; [slotk|].
   
  split.
  - apply shz0_32. 1: mlia. 1: mlia. 1: mlia.
    intros i Hi; rewrite ?(proj1 E32), ?(proj2 E32).
    assert (Ei : i = 0 \/ i = 1 \/ i = 2 \/ i = 3) by lia.
    destruct Ei as [Ei|[Ei|[Ei|Ei] ] ]; subst i.
    4: slotk. 3: slotk. 2: slotk. 1: slotk.
  - apply shz0_32. 1: mlia. 1: mlia. 1: mlia.
    intros i Hi; rewrite ?(proj1 E32), ?(proj2 E32).
    assert (Ei : i = 0 \/ i = 1 \/ i = 2 \/ i = 3) by lia.
    destruct Ei as [Ei|[Ei|[Ei|Ei] ] ]; subst i.
    4: slotk. 3: slotk. 2: slotk. 1: slotk.
Qed.

Lemma land_m32_s : forall x, Z.land x (-32) = x / 32 * 32.
Proof using rc s1.
  intros x. change (-32) with (Z.lnot 31). rewrite <- Z.ldiff_land. change 31 with (Z.ones 5).
  rewrite Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. change (2 ^ 5) with 32. lia.
Qed.

 
Lemma blk_SUr : forall regs m,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw s1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw s1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB ->
  (forall x : word, s1 - 4096 <= bv_unsigned x < s1 - 4088 -> m x <> None) ->
  (forall x : word, s1 - 160 <= bv_unsigned x < s1 - 136 -> m x <> None) ->
  (forall x : word, (s1 - 160) / 2 ^ 3 + 2147450880 <= bv_unsigned x < (s1 - 160) / 2 ^ 3 + 2147450880 + 20 -> m x <> None) ->
  (forall x : word, s1 + 144 <= bv_unsigned x < s1 + 152 -> m x <> None) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (s1 - 4096) 4352 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG ((s1 - 160) / 2 ^ 3 + 2147450880) 20 ->
  exists R m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF.ItCtxa.IT_SMRET) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.A6A_ASAN_MEMSET) m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF.ItCtxa.IT_MSRET /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (s1 - 160) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (s1 - 160 + 32) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 32 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (s1 - 160 + 32)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((s1 - 160) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (s1 - 160)
    /\ (forall r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r su_clob = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(s1 - 4096, 8); (s1 + 144, 8); (s1 - 160, 24); ((s1 - 160) / 2 ^ 3 + 2147450880, 20)] m m'
    /\ (forall x, m x <> None -> m' x <> None)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (s1 + 144) 8 (s1 - 160) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (s1 - 160 + 32) 32
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (s1 - 160 + 96) 32.
Proof using Hs1.
  intros regs m H2 H9 H10 H20 HmP HmF HmSh HmS FpP FpFs.
  pose proof ATOP_range as HAT. unfold ATOP_MIN, ATOP_MAX in HAT.
  assert (E1 : Z.land (s1 + -160) (-32) = s1 - 160) by (rewrite land_m32_s; mlia).
  assert (E2 : Z.land (s1 + -160) 18446744073709551584 = s1 - 160)
    by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.land_m32 by lia; mlia).
  assert (HD : 0 <= (s1 - 160) / 2 ^ 3 <= 2 ^ 44) by (change (2 ^ 3) with 8; mlia).
  obF_open s6a_segs itCsu 80%nat [false; false] (@nil (option expr))
    [(2, EVar 32%nat); (9, EVar 32%nat); (10, ELit 0); (20, ELit 2147450880)]
    [(32%nat, 2^63)] NoRegions [s1] NoVals F0 F0' RNG
    (mkst regs (zw IT_SMRET) m s6a_rom) R HR Hfr Hms.
   
  6: obC_acc.
  30: obG_acc.
  29: obG_acc.
  28: obG_acc.
  27: obG_acc.
  26: obG_acc.
  25: obG_acc.
  24: obG_acc.
  23: obG_acc.
  22: obG_acc.
  21: obG_acc.
  20: obG_acc.
  19: obG_acc.
  18: obG_acc.
  17: obG_acc.
  16: obG_acc.
  15: obG_acc.
  14: obG_acc.
  13: obG_acc.
  12: obG_acc.
  11: obG_acc.
  10: obG_acc.
  9: obG_acc.
  8: obG_acc.
  7: obG_acc.
  6: obG_acc.
   
  5: obC_sok.
  32: obG_sok.
  31: obG_sok.
  30: obG_sok.
  29: obG_sok.
  28: obG_sok.
  27: obG_sok.
  26: obG_sok.
  25: obG_sok.
  24: obG_sok.
  23: obG_sok.
  22: obG_sok.
  21: obG_sok.
  20: obG_sok.
  19: obG_sok.
  18: obG_sok.
  17: obG_sok.
  16: obG_sok.
  15: obG_sok.
  14: obG_sok.
  13: obG_sok.
  12: obG_sok.
  11: obG_sok.
  10: obG_sok.
  9: obG_sok.
  8: obG_sok.
  7: obG_sok.
  6: obG_sok.
  5: obG_sok.
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: obF_sc.
  all: rewrite ?E1, ?E2.
  all: rewrite ?(Z.mod_small (s1 - 160) (2 ^ 64)) by lia.
  all: try symex_sok_auto.
  all: try side.
  all: try mlia.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "SUR-LEFT" G end.
  exists R; eexists; split; [rewrite Epc; exact Hms|].
  symex_reg HR (1%bv : reg) as A1. symex_reg HR (2%bv : reg) as A2. symex_reg HR (10%bv : reg) as A10.
  symex_reg HR (11%bv : reg) as A11. symex_reg HR (12%bv : reg) as A12. symex_reg HR (18%bv : reg) as A18.
  symex_reg HR (24%bv : reg) as A23. symex_reg HR (26%bv : reg) as A26. symex_reg HR (27%bv : reg) as A27.
  rewrite ?E1, ?E2 in A2, A10, A23, A26, A27.
  split; [rewrite A1; reflexivity|]. split; [rewrite A2; f_equal; mlia|]. split; [rewrite A10; f_equal; mlia|].
  split; [exact A11|]. split; [exact A12|]. split; [exact A18|]. split; [rewrite A23; f_equal; mlia|].
  split; [rewrite A26; f_equal; mlia|]. split; [rewrite A27; f_equal; mlia|].
  split; [intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity|].
  rewrite ?E1, ?E2. rewrite ?(Z.mod_small (s1 - 160) (2 ^ 64)) by lia.
  assert (HD8 : 8 * ((s1 - 160) / 2 ^ 3) = s1 - 160) by (change (2 ^ 3) with 8; mlia).
  assert (E32 : (s1 - 160 + 32) / 2 ^ 3 = (s1 - 160) / 2 ^ 3 + 4 /\ (s1 - 160 + 96) / 2 ^ 3 = (s1 - 160) / 2 ^ 3 + 12)
    by (change (2 ^ 3) with 8; split; mlia).
  set (D := (s1 - 160) / 2 ^ 3) in *. clearbody D.
  split; [agree_k|].
  split; [intros x Hx; repeat apply wbytes_grows; exact Hx|].
  split; [slotk|].
   
  split.
  - apply shz0_32. 1: mlia. 1: mlia. 1: mlia.
    intros i Hi; rewrite ?(proj1 E32), ?(proj2 E32).
    assert (Ei : i = 0 \/ i = 1 \/ i = 2 \/ i = 3) by lia.
    destruct Ei as [Ei|[Ei|[Ei|Ei] ] ]; subst i.
    4: slotk. 3: slotk. 2: slotk. 1: slotk.
  - apply shz0_32. 1: mlia. 1: mlia. 1: mlia.
    intros i Hi; rewrite ?(proj1 E32), ?(proj2 E32).
    assert (Ei : i = 0 \/ i = 1 \/ i = 2 \/ i = 3) by lia.
    destruct Ei as [Ei|[Ei|[Ei|Ei] ] ]; subst i.
    4: slotk. 3: slotk. 2: slotk. 1: slotk.
Qed.
End Setup.
End FXG.

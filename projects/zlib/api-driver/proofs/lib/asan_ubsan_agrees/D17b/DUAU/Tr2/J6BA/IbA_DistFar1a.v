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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistPre. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistExt1a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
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
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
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
Local Ltac acc_open := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn.
Local Ltac sc_open := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sc_closeC := lazymatch goal with |- context [_ / 2 ^ 3] => idtac | |- _ => symex_auto end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side_step :=
  first [ match goal with |- context [if ?a <? ?b then _ else _] =>
            first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia] end
        | rewrite Z.land_m1_l
        | rewrite Z.land_0_l ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    repeat side_step;
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Definition dist_M : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x227c)).   (* both: MATCH's head: `ld s3,328(s1)` (put) *)
Definition df_B : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x223c)).     (* both: too far back (`ld a0,208(s1)`) *)
Definition dfC_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [dist_M; df_B] [].
(* the C's bound: wsize - (whave < wsize ? left : 0) *)
Definition df_lim (ws wh left : Z) : Z := ws - (if wh <? ws then left else 0).

(* lb a0,0(s4) [0]; bnez (not taken); ld a0,336(s1) [the shadow address of &wsize]; lb a1,0(a0) [0];
   lw a0,0(s2) [offset]; bnez a1 (not taken); ld a1,288(s1) [the shadow address of &whave]; lb a2,0(a1) [0];
   ld a1,344(s1) [&wsize]; lw a1,0(a1) [wsize]; bnez a2 (not taken); ld a2,296(s1) [&whave]; lw a2,0(a2) [whave];
   sltu a2,a2,a1; negw a2,a2; ld a3,376(s1) [left]; and a2,a2,a3; subw a1,a1,a2; bgeu a1,a0 (in reach: taken) *)
(** the check (both): s2 = &offset, s4 = its shadow address, left in its frame cell *)
Lemma df_check : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S off ws wh left : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 112) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 112) / 2 ^ 3 + 2147450880) ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 -> 0 <= off < 2 ^ 31 -> 0 < ws < 2 ^ 31 -> 0 <= wh < 2 ^ 31 ->
  0 <= left <= ws ->
  (S + 7176 <= FA \/ FA + 504 <= S) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 504 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 336) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 72)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 288) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 76)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 344) 8 (S + 72) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 296) 8 (S + 76) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 left ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 112) 4 off -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 72) 4 ws -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 76) 4 wh ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistExt1a.dist_F) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if off <=? df_lim ws wh left then dist_M else df_B)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 13]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof using.
  intros RNG M R FA S off ws wh left H9 H18 H20 HFA HS HSa Ho Hws Hwh Hl DS AmS AmF ZS C336 C288 C344 C296 C376
    C96 C60 C64 Rf Rs Rsh.
  pose proof (shz0_cell s6a_segs M S 7176 (S + 72) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh60.
  pose proof (shz0_cell s6a_segs M S 7176 (S + 76) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh64.
  pose proof (shadow_of_range (S + 72) ltac:(lia)) as R60. pose proof (shadow_of_range (S + 76) ltac:(lia)) as R64.
  unfold SHB in R60, R64.
  assert (B96 : 0 <= (S + 112) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  unfold dist_F.
  destruct (Z_le_gt_dec off (df_lim ws wh left)) as [Ok | Far];
    [rewrite (proj2 (Z.leb_le off (df_lim ws wh left)) Ok)
    | rewrite (proj2 (Z.leb_gt off (df_lim ws wh left)) ltac:(lia))]; cbv iota;
    unfold df_lim, dist_M, df_B in *;
    (destruct (Z_lt_le_dec wh ws) as [Wl | Wg];
       [rewrite (proj2 (Z.ltb_lt wh ws) Wl) in * | rewrite (proj2 (Z.ltb_ge wh ws) Wg) in *]);
    symex_pc_lit.
  4: lazymatch goal with
    | Hok : off <= _ |- _ =>
      symexF_open s6a_segs dfC_C 30%nat [false; false; false; true]
        [RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0);
         RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat)]
        [(9, EVar 32%nat); (18, EVar 33%nat); (20, EVar 34%nat)]
        [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^60); (36%nat, 2^60); (37%nat, 2^31); (38%nat, 2^60);
         (39%nat, 2^60); (40%nat, 2^31); (41%nat, 2^60); (42%nat, 2^31); (43%nat, 2^31)]
        NoRegions [FA; S + 112; (S + 112) / 2 ^ 3 + 2147450880; 0; shadow_of (S + 72); off; shadow_of (S + 76);
                   S + 72; ws; S + 76; wh; left]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x21f0))) M s6a_rom) R' HR Hfr Hms
    | Hfar : off > _ |- _ =>
      symexF_open s6a_segs dfC_C 30%nat [false; false; false; false]
        [RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0);
         RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat)]
        [(9, EVar 32%nat); (18, EVar 33%nat); (20, EVar 34%nat)]
        [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^60); (36%nat, 2^60); (37%nat, 2^31); (38%nat, 2^60);
         (39%nat, 2^60); (40%nat, 2^31); (41%nat, 2^60); (42%nat, 2^31); (43%nat, 2^31)]
        NoRegions [FA; S + 112; (S + 112) / 2 ^ 3 + 2147450880; 0; shadow_of (S + 72); off; shadow_of (S + 76);
                   S + 72; ws; S + 76; wh; left]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x21f0))) M s6a_rom) R' HR Hfr Hms
    end.
  9: acc_open.
  19: try symexF_acc.
  18: try symexF_acc.
  17: try symexF_acc.
  16: try symexF_acc.
  15: try symexF_acc.
  14: try symexF_acc.
  13: try symexF_acc.
  12: try symexF_acc.
  11: try symexF_acc.
  10: try symexF_acc.
  9: try symexF_acc.
  8: ob_rg.
  7: ob_fb.
  6: ob_vb.
  5: ob_pins.
  4: ob_sc.
  3: lazymatch goal with
    | Hok : off <= _ |- _ =>
      symexF_open s6a_segs dfC_C 30%nat [false; false; false; true]
        [RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0);
         RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat)]
        [(9, EVar 32%nat); (18, EVar 33%nat); (20, EVar 34%nat)]
        [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^60); (36%nat, 2^60); (37%nat, 2^31); (38%nat, 2^60);
         (39%nat, 2^60); (40%nat, 2^31); (41%nat, 2^60); (42%nat, 2^31); (43%nat, 2^31)]
        NoRegions [FA; S + 112; (S + 112) / 2 ^ 3 + 2147450880; 0; shadow_of (S + 72); off; shadow_of (S + 76);
                   S + 72; ws; S + 76; wh; left]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x21f0))) M s6a_rom) R' HR Hfr Hms
    | Hfar : off > _ |- _ =>
      symexF_open s6a_segs dfC_C 30%nat [false; false; false; false]
        [RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0);
         RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat)]
        [(9, EVar 32%nat); (18, EVar 33%nat); (20, EVar 34%nat)]
        [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^60); (36%nat, 2^60); (37%nat, 2^31); (38%nat, 2^60);
         (39%nat, 2^60); (40%nat, 2^31); (41%nat, 2^60); (42%nat, 2^31); (43%nat, 2^31)]
        NoRegions [FA; S + 112; (S + 112) / 2 ^ 3 + 2147450880; 0; shadow_of (S + 72); off; shadow_of (S + 76);
                   S + 72; ws; S + 76; wh; left]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x21f0))) M s6a_rom) R' HR Hfr Hms
    end.
  8: acc_open.
  18: try symexF_acc.
  17: try symexF_acc.
  16: try symexF_acc.
  15: try symexF_acc.
  14: try symexF_acc.
  13: try symexF_acc.
  12: try symexF_acc.
  11: try symexF_acc.
  10: try symexF_acc.
  9: try symexF_acc.
  8: try symexF_acc.
  7: ob_rg.
  6: ob_fb.
  5: ob_vb.
  4: ob_pins.
  3: ob_sc.
  2: lazymatch goal with
    | Hok : off <= _ |- _ =>
      symexF_open s6a_segs dfC_C 30%nat [false; false; false; true]
        [RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0);
         RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat)]
        [(9, EVar 32%nat); (18, EVar 33%nat); (20, EVar 34%nat)]
        [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^60); (36%nat, 2^60); (37%nat, 2^31); (38%nat, 2^60);
         (39%nat, 2^60); (40%nat, 2^31); (41%nat, 2^60); (42%nat, 2^31); (43%nat, 2^31)]
        NoRegions [FA; S + 112; (S + 112) / 2 ^ 3 + 2147450880; 0; shadow_of (S + 72); off; shadow_of (S + 76);
                   S + 72; ws; S + 76; wh; left]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x21f0))) M s6a_rom) R' HR Hfr Hms
    | Hfar : off > _ |- _ =>
      symexF_open s6a_segs dfC_C 30%nat [false; false; false; false]
        [RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0);
         RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat)]
        [(9, EVar 32%nat); (18, EVar 33%nat); (20, EVar 34%nat)]
        [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^60); (36%nat, 2^60); (37%nat, 2^31); (38%nat, 2^60);
         (39%nat, 2^60); (40%nat, 2^31); (41%nat, 2^60); (42%nat, 2^31); (43%nat, 2^31)]
        NoRegions [FA; S + 112; (S + 112) / 2 ^ 3 + 2147450880; 0; shadow_of (S + 72); off; shadow_of (S + 76);
                   S + 72; ws; S + 76; wh; left]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x21f0))) M s6a_rom) R' HR Hfr Hms
    end.
  7: acc_open.
  17: try symexF_acc.
  16: try symexF_acc.
  15: try symexF_acc.
  14: try symexF_acc.
  13: try symexF_acc.
  12: try symexF_acc.
  11: try symexF_acc.
  10: try symexF_acc.
  9: try symexF_acc.
  8: try symexF_acc.
  7: try symexF_acc.
  6: ob_rg.
  5: ob_fb.
  4: ob_vb.
  3: ob_pins.
  2: ob_sc.
  1: lazymatch goal with
    | Hok : off <= _ |- _ =>
      symexF_open s6a_segs dfC_C 30%nat [false; false; false; true]
        [RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0);
         RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat)]
        [(9, EVar 32%nat); (18, EVar 33%nat); (20, EVar 34%nat)]
        [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^60); (36%nat, 2^60); (37%nat, 2^31); (38%nat, 2^60);
         (39%nat, 2^60); (40%nat, 2^31); (41%nat, 2^60); (42%nat, 2^31); (43%nat, 2^31)]
        NoRegions [FA; S + 112; (S + 112) / 2 ^ 3 + 2147450880; 0; shadow_of (S + 72); off; shadow_of (S + 76);
                   S + 72; ws; S + 76; wh; left]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x21f0))) M s6a_rom) R' HR Hfr Hms
    | Hfar : off > _ |- _ =>
      symexF_open s6a_segs dfC_C 30%nat [false; false; false; false]
        [RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0);
         RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat)]
        [(9, EVar 32%nat); (18, EVar 33%nat); (20, EVar 34%nat)]
        [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^60); (36%nat, 2^60); (37%nat, 2^31); (38%nat, 2^60);
         (39%nat, 2^60); (40%nat, 2^31); (41%nat, 2^60); (42%nat, 2^31); (43%nat, 2^31)]
        NoRegions [FA; S + 112; (S + 112) / 2 ^ 3 + 2147450880; 0; shadow_of (S + 72); off; shadow_of (S + 76);
                   S + 72; ws; S + 76; wh; left]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x21f0))) M s6a_rom) R' HR Hfr Hms
    end.
  6: acc_open.
  16: try symexF_acc.
  15: try symexF_acc.
  14: try symexF_acc.
  13: try symexF_acc.
  12: try symexF_acc.
  11: try symexF_acc.
  10: try symexF_acc.
  9: try symexF_acc.
  8: try symexF_acc.
  7: try symexF_acc.
  6: try symexF_acc.
  5: ob_rg.
  4: ob_fb.
  3: ob_vb.
  2: ob_pins.
  1: ob_sc.
  all: try sh_rd.
  all: try side.
  all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DFC" G end.
  all: exists R'; split; [hms Hms | fr_done Hfr].
Qed.

(* ld a0,208(s1) [the shadow address of &msg]; lbu [0]; bnez (not taken); a0 := .str.11; ld a1,200(s1) [&msg];
   sd a0,0(a1); ld a0,384(s1) [the shadow address of &mode]; lb [0]; bnez (not taken); j + 0xc44; ld a0,392(s1)
   [&mode]; ld a1,280(s1) [BAD]; sw a1,0(a0); j + 0x388 *)
(** too far back (both): strm->msg, mode := BAD (the shared stub), to the dispatch *)
Lemma df_bad : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S ZP : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 47 -> ZP mod 8 = 0 ->
  (S + 7176 <= FA \/ FA + 504 <= S) -> (ZP + 112 <= S \/ S + 7176 <= ZP) -> (ZP + 112 <= FA \/ FA + 504 <= ZP) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 504 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 208) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ZP + 48)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ZP + 48)) 1 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 200) 8 (ZP + 48) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 384) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8)) 1 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 392) 8 (S + 8) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 280) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ZP 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw df_B) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 48)) (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_infback____str__11)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8))
                              (Z_to_le_bytes 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof using.
  intros RNG M R FA S ZP H9 HFA HS HSa HZ HZa DS DZS DZF AmS AmZ AmF C208 ShZ C200 C384 Sh8 C392 C280 WZ W8
    Rf Rs Rsh Rz Rzsh.
  pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8. pose proof (shadow_of_range (ZP + 48) ltac:(lia)) as RZ.
  unfold SHB in R8, RZ.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 8) AmS AmS ltac:(lia)) as A8.
  pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 8) AmS AmZ ltac:(lia)) as A8Z.
  pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 48) AmZ AmZ ltac:(lia)) as AZ.
  unfold df_B, pcb_disp, BAD in *. symex_pc_lit.
  symexF_open s6a_segs dxD_C 30%nat [false; false]
    [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0);
     RVal (EVar 36%nat); RVal (ELit 16209)]
    [(9, EVar 32%nat)]
    [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^60)]
    NoRegions [FA; shadow_of (ZP + 48); ZP + 48; shadow_of (S + 8); S + 8] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x223c))) M s6a_rom) R' HR Hfr Hms.
  6: acc_open.
  14: try symexF_acc.
  13: try symexF_acc.
  12: try symexF_acc.
  11: try symexF_acc.
  10: try symexF_acc.
  9: try symexF_acc.
  8: try symexF_acc.
  7: try symexF_acc.
  6: try symexF_acc.
  5: ob_rg.
  4: ob_fb.
  3: ob_vb.
  2: ob_pins.
  1: ob_sc.
  all: try sh_sep.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DFB" G end.
  exists R'. split; [hms Hms | fr_done Hfr].
Qed.
End FXG.

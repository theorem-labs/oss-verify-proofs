(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflG1ChA3.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), G1 (              ,           ): CHECK, part 3: the check's compare (+0x23c0;                 ).
   wrap's shadow (s5) and its low byte (frame 400), s5 := frame 496; then
   - ick_c0: wrap & 4 = 0: +0x2454, INITBITS, out := left (frame 376), mode := LENGTH (frame 488 - 2), into
     LENGTH's code (+0x2478);
   - ick_cf / ick_cz: flags <> 0 (hold) or flags = 0 (ZSWAP32(hold)) equal to state->check (frame 416): the same;
   - ick_cfb / ick_czb: not equal: strm->msg := "incorrect data check" (.str.17, frame 224), mode := BAD,
     out := left, the dispatch.
   zlib 1.4 (pc-inflate           ; listing mmap-port/t1/mg-asan14-inflate.dis, offsets from f_inflate):
   the compare is +0x231c (ick_C); wrap's shadow address is in s7 (InflG1ChA1), wrap's low byte through frame 384;
   next stays in s10 (no frame 496 load), so the section takes R 23 = wrap's shadow address and R 26 = nx. The
   match paths end in LENGTH's code at +0x23d0 (InflG1ChA1.ick_L, = InflG1LnA1.iln_A; this text no longer imports
   LnA1). The mismatch paths (+0x24f8) store frame 496 := s10 FIRST (new in 1.4), then strm->msg, mode := BAD,
   out := left, and jump to the dispatch +0x46c. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflArmLib6b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflG1ChA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflG1ChA2.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; lia) | lia ].
Local Ltac divlia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia_nd; first [ sep_solve | lia_nd ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.
Local Ltac hide_disj17 := repeat match goal with H : ?A \/ ?B |- _ => change (@id Prop (A \/ B)) in H end.
Local Ltac unhide_disj17 := repeat match goal with H : @id Prop ?P |- _ => change P in H end.
(*      (           ): text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six side assertions are
   left open (first branch idtac) and closed by their own sentences `6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb.
   2: sfo_pins. 1: sfo_sc.` (the branch tactics word for word), so no ENGINE sentence is over the      gate. *)
Local Ltac sfo_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sfo_pins := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_vb := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_fb := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sfo_sok := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
(*                    split of sfo_sok (word for word, cut after the conjunct split): `5: sfo_sok_a.` then one
   `j: sfo_sok_b.` per resulting goal, last goal first. *)
Local Ltac sfo_sok_a := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac sfo_sok_b :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sfo_acc := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac sfo_acc_e := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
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
Local Ltac sh1 := match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                    replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep.
Local Ltac fin := try sh_rd; try sh_sep; try sh1; try side; try symexF_acc;
                  try (lazymatch goal with |- context [_ / 2 ^ 3] => divlia_nd end).

Definition ickL2_C : cfg := CFG [] [] [] [ick_L] [].
Definition ickP_C : cfg := CFG [] [] [] [ihd_D] [].

Section Cmp.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP nx hold w8 fu K left : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  (* zlib 1.4: wrap's shadow address in s7, next in s10 (1.3.1: s5 and the frame 496 cell) *)
  Hypothesis H21 : getr R 23 = zw ((S + 16) / 2 ^ 3 + 2147450880).
  Hypothesis Hnx26 : getr R 26 = zw nx.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H29 : getr R 28 = zw (S + 28).
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis Hnx : 0 <= nx < 2 ^ 63.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hw8 : 0 <= w8 < 256.
  Hypothesis Hfu : 0 <= fu < 2 ^ 32.
  Hypothesis HK : 0 <= K < 2 ^ 64.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 640 <= ZP.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Zz : shz0 s6a_segs M ZP 112.
  Hypothesis C400 : cell s6a_segs M (FA + 384) 8 (S + 16).
  Hypothesis C16 : cell s6a_segs M (S + 16) 1 w8.
  Hypothesis C24 : cell s6a_segs M (S + 28) 4 fu.
  Hypothesis C416 : cell s6a_segs M (FA + 392) 8 (S + 40).
  Hypothesis C32 : cell s6a_segs M (S + 40) 8 K.
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 16209.
  Hypothesis C224 : cell s6a_segs M (FA + 224) 8 (ZP + 48).
  Hypothesis WF : forall y : word, FA + 432 <= bv_unsigned y < FA + 440 -> M y <> None.
  Hypothesis WF2 : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None.
  Hypothesis WS : forall y : word, S <= bv_unsigned y < S + 7176 -> M y <> None.
  Hypothesis WZ : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M y <> None.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : rng RNG ZP 112.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac fast_acc0 :=
    lazymatch goal with
    | |- acc_in ?R (zw (_ / 2 ^ 3 + 2147450880), ?n) =>
        first [ eapply (rng_acc_litZ R (S / 2 ^ 3 + 2147450880) 897 _ n);
                  [exact FpSs | reflexivity | clear - HS HSa; Z.div_mod_to_equations; lia | clear - HS HSa; Z.div_mod_to_equations; lia]
              | eapply (rng_acc_litZ R (ZP / 2 ^ 3 + 2147450880) 14 _ n);
                  [exact FpZs | reflexivity | clear - HZ HZa; Z.div_mod_to_equations; lia | clear - HZ HZa; Z.div_mod_to_equations; lia] ]
    | |- acc_in ?R (_, ?n) =>
        first [ eapply (rng_acc_litZ R S 7176 _ n); [exact FpS | reflexivity | clear - HS; lia | clear - HS; lia]
              | eapply (rng_acc_litZ R FA 640 _ n); [exact FpF | reflexivity | clear - HFA; lia | clear - HFA; lia]
              | eapply (rng_acc_litZ R ZP 112 _ n); [exact FpZ | reflexivity | clear - HZ; lia | clear - HZ; lia] ]
    end.
  Local Ltac symexF_acc_hook0 ::= fast_acc0.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS'; pose proof AmZ as AmZ';
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (ia_shadow_of_range (S + 16) ltac:(lia)) as R16;
    pose proof (ia_shadow_of_range (S + 28) ltac:(lia)) as R24;
    pose proof (ia_shadow_of_range (S + 40) ltac:(lia)) as R32;
    pose proof (ia_shadow_of_range (ZP + 48) ltac:(lia)) as R48;
    rewrite shadow_of_div in R8, R16, R24, R32, R48; unfold SHB in R8, R16, R24, R32, R48;
    pose proof AmS as AmS2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmS2;
    pose proof AmZ as AmZ2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmZ2;
    assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D16 : 0 <= (S + 16) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).

  Local Ltac ok_post HR Hfr :=
    split; [rg HR (26%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (20%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (19%bv : reg) ltac:(reflexivity)|];
    fr_done Hfr.

  (** wrap & 4 = 0 *)
  Lemma ick_c0 : Z.land w8 4 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ick_C) M s6a_rom)
                 (mkst R' (zw ick_L) (wbytes (wbytes M (zw (FA + 432)) (Z_to_le_bytes 8 left)) (zw (S + 8))
                                             (Z_to_le_bytes 4 16207)) s6a_rom)
      /\ getr R' 26 = zw nx /\ getr R' 20 = zw 0 /\ getr R' 19 = zw 0
      /\ (forall q, reg_in q [11; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros W4. pre. unfold ick_C, ick_L.
    hide_disj17.
    symexF_open s6a_segs ickL2_C 40%nat [true; true; true]
      [RVal (ELit 0); RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (23, EAdd (EVar 36%nat) (ELit 2147450880)); (26, EVar 35%nat);
       (30, EAdd (EVar 37%nat) (ELit 2147450880)); (1, EVar 38%nat); (29, EVar 39%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^63); (36%nat, 2^57); (37%nat, 2^57);
       (38%nat, 2^48); (39%nat, 2^31)]
      NoRegions [FA; S + 16; w8; nx; (S + 16) / 2 ^ 3; (S + 8) / 2 ^ 3; S + 8; left] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x231c))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. all: unhide_disj17. 5: sfo_sok_a. 11: sfo_sok_b. 10: sfo_sok_b. 9: sfo_sok_b. 8: sfo_sok_b. 7: sfo_sok_b. 6: sfo_sok_b. 5: sfo_sok_b. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    4: fin. 3: fin. 2: fin. 1: fin.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKC0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKC0" T end; fail]|].
    ok_post HR Hfr.
  Qed.

  (** flags <> 0, hold = check *)
  Lemma ick_cf : Z.land w8 4 <> 0 -> szwrap 32 fu mod 2 ^ 64 <> 0 -> hold = K ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ick_C) M s6a_rom)
                 (mkst R' (zw ick_L) (wbytes (wbytes M (zw (FA + 432)) (Z_to_le_bytes 8 left)) (zw (S + 8))
                                             (Z_to_le_bytes 4 16207)) s6a_rom)
      /\ getr R' 26 = zw nx /\ getr R' 20 = zw 0 /\ getr R' 19 = zw 0
      /\ (forall q, reg_in q [11; 12; 13; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros W4 Fn ->. pre. unfold ick_C, ick_L.
    hide_disj17.
    symexF_open s6a_segs ickL2_C 50%nat [true; false; true; true; true; false; true]
      [RVal (ELit 0); RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 42%nat); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (23, EAdd (EVar 36%nat) (ELit 2147450880)); (26, EVar 35%nat);
       (30, EAdd (EVar 37%nat) (ELit 2147450880)); (1, EVar 38%nat); (29, EVar 39%nat); (28, EVar 43%nat);
       (20, EVar 42%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^63); (36%nat, 2^57); (37%nat, 2^57);
       (38%nat, 2^48); (39%nat, 2^31); (40%nat, 2^32); (41%nat, 2^48); (42%nat, 2^64); (43%nat, 2^48)]
      NoRegions [FA; S + 16; w8; nx; (S + 16) / 2 ^ 3; (S + 8) / 2 ^ 3; S + 8; left; fu; S + 40; K; S + 28]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x231c))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. all: unhide_disj17. 5: sfo_sok_a. 15: sfo_sok_b. 14: sfo_sok_b. 13: sfo_sok_b. 12: sfo_sok_b. 11: sfo_sok_b. 10: sfo_sok_b. 9: sfo_sok_b. 8: sfo_sok_b. 7: sfo_sok_b. 6: sfo_sok_b. 5: sfo_sok_b. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    6: fin. 5: fin. 4: fin. 3: fin. 2: fin. 1: fin.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKCF" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKCF" T end; fail]|].
    ok_post HR Hfr.
  Qed.

  (** flags = 0, ZSWAP32(hold) = check *)
  Lemma ick_cz : Z.land w8 4 <> 0 -> fu = 0 -> ZSWAP32 hold = K ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ick_C) M s6a_rom)
                 (mkst R' (zw ick_L) (wbytes (wbytes M (zw (FA + 432)) (Z_to_le_bytes 8 left)) (zw (S + 8))
                                             (Z_to_le_bytes 4 16207)) s6a_rom)
      /\ getr R' 26 = zw nx /\ getr R' 20 = zw 0 /\ getr R' 19 = zw 0
      /\ (forall q, reg_in q [11; 12; 13; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros W4 Fz HzK. rewrite <- (InflArmLib6b.zswap_exec hold) in HzK. pre. unfold ick_C, ick_L.
    hide_disj17.
    symexF_open s6a_segs ickL2_C 70%nat [true; false; true; false; true; false; true]
      [RVal (ELit 0); RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 42%nat); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (23, EAdd (EVar 36%nat) (ELit 2147450880)); (26, EVar 35%nat);
       (30, EAdd (EVar 37%nat) (ELit 2147450880)); (1, EVar 38%nat); (29, EVar 39%nat); (28, EVar 43%nat);
       (20, EVar 40%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^63); (36%nat, 2^57); (37%nat, 2^57);
       (38%nat, 2^48); (39%nat, 2^31); (40%nat, 2^64); (41%nat, 2^48); (42%nat, 2^64); (43%nat, 2^48)]
      NoRegions [FA; S + 16; w8; nx; (S + 16) / 2 ^ 3; (S + 8) / 2 ^ 3; S + 8; left; hold; S + 40; K; S + 28]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x231c))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. all: unhide_disj17. 5: sfo_sok_a. 15: sfo_sok_b. 14: sfo_sok_b. 13: sfo_sok_b. 12: sfo_sok_b. 11: sfo_sok_b. 10: sfo_sok_b. 9: sfo_sok_b. 8: sfo_sok_b. 7: sfo_sok_b. 6: sfo_sok_b. 5: sfo_sok_b. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    6: fin. 5: fin. 4: fin. 3: fin. 2: fin. 1: fin.
    all: try (rewrite HzK; first [reflexivity | lia]).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKCZ" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKCZ" T end; fail]|].
    ok_post HR Hfr.
  Qed.

  (** flags <> 0, hold <> check: "incorrect data check" *)
  Lemma ick_cfb : Z.land w8 4 <> 0 -> szwrap 32 fu mod 2 ^ 64 <> 0 -> hold <> K ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ick_C) M s6a_rom)
                 (mkst R' (zw ihd_D)
                    (wbytes (wbytes (wbytes (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 nx))
                                            (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_inflate____str__17))
                                    (zw (S + 8)) (Z_to_le_bytes 4 16209))
                            (zw (FA + 432)) (Z_to_le_bytes 8 left)) s6a_rom)
      /\ getr R' 26 = zw nx
      /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros W4 Fn HnK. pre. unfold ick_C, ihd_D.
    hide_disj17.
    symexF_open s6a_segs ickP_C 50%nat [true; false; true; true; true; true; true; true]
      [RVal (ELit 0); RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 42%nat); RVal (EVar 44%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (23, EAdd (EVar 36%nat) (ELit 2147450880)); (26, EVar 35%nat);
       (30, EAdd (EVar 37%nat) (ELit 2147450880)); (1, EVar 38%nat); (29, EVar 39%nat); (28, EVar 43%nat);
       (20, EVar 45%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^63); (36%nat, 2^57); (37%nat, 2^57);
       (38%nat, 2^48); (39%nat, 2^31); (40%nat, 2^32); (41%nat, 2^48); (42%nat, 2^64); (43%nat, 2^48);
       (44%nat, 2^48); (45%nat, 2^64)]
      NoRegions [FA; S + 16; w8; nx; (S + 16) / 2 ^ 3; (S + 8) / 2 ^ 3; S + 8; left; fu; S + 40; K; S + 28;
                 ZP + 48; hold] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x231c))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 21: try symexF_acc. 20: try symexF_acc. 19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. all: unhide_disj17. 5: sfo_sok_a. 19: sfo_sok_b. 18: sfo_sok_b. 17: sfo_sok_b. 16: sfo_sok_b. 15: sfo_sok_b. 14: sfo_sok_b. 13: sfo_sok_b. 12: sfo_sok_b. 11: sfo_sok_b. 10: sfo_sok_b. 9: sfo_sok_b. 8: sfo_sok_b. 7: sfo_sok_b. 6: sfo_sok_b. 5: sfo_sok_b. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    7: fin. 6: fin. 5: fin. 4: fin. 3: fin. 2: fin. 1: fin.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKCFB" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKCFB" T end; fail]|].
    split; [rg HR (26%bv : reg) ltac:(reflexivity)|]. fr_done Hfr.
  Qed.

  (** flags = 0, ZSWAP32(hold) <> check: "incorrect data check" *)
  Lemma ick_czb : Z.land w8 4 <> 0 -> fu = 0 -> ZSWAP32 hold <> K ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ick_C) M s6a_rom)
                 (mkst R' (zw ihd_D)
                    (wbytes (wbytes (wbytes (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 nx))
                                            (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_inflate____str__17))
                                    (zw (S + 8)) (Z_to_le_bytes 4 16209))
                            (zw (FA + 432)) (Z_to_le_bytes 8 left)) s6a_rom)
      /\ getr R' 26 = zw nx
      /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros W4 Fz HzK. rewrite <- (InflArmLib6b.zswap_exec hold) in HzK. pre. unfold ick_C, ihd_D.
    hide_disj17.
    symexF_open s6a_segs ickP_C 70%nat [true; false; true; false; true; true; true; true]
      [RVal (ELit 0); RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 42%nat); RVal (EVar 44%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (23, EAdd (EVar 36%nat) (ELit 2147450880)); (26, EVar 35%nat);
       (30, EAdd (EVar 37%nat) (ELit 2147450880)); (1, EVar 38%nat); (29, EVar 39%nat); (28, EVar 43%nat);
       (20, EVar 40%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^63); (36%nat, 2^57); (37%nat, 2^57);
       (38%nat, 2^48); (39%nat, 2^31); (40%nat, 2^64); (41%nat, 2^48); (42%nat, 2^64); (43%nat, 2^48);
       (44%nat, 2^48)]
      NoRegions [FA; S + 16; w8; nx; (S + 16) / 2 ^ 3; (S + 8) / 2 ^ 3; S + 8; left; hold; S + 40; K; S + 28;
                 ZP + 48] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x231c))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 21: try symexF_acc. 20: try symexF_acc. 19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. all: unhide_disj17. 5: sfo_sok_a. 19: sfo_sok_b. 18: sfo_sok_b. 17: sfo_sok_b. 16: sfo_sok_b. 15: sfo_sok_b. 14: sfo_sok_b. 13: sfo_sok_b. 12: sfo_sok_b. 11: sfo_sok_b. 10: sfo_sok_b. 9: sfo_sok_b. 8: sfo_sok_b. 7: sfo_sok_b. 6: sfo_sok_b. 5: sfo_sok_b. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    7: fin. 6: fin. 5: fin. 4: fin. 3: fin. 2: fin. 1: fin.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CKCZB" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CKCZB" T end; fail]|].
    split; [rg HR (26%bv : reg) ltac:(reflexivity)|]. fr_done Hfr.
  Qed.
End Cmp.
End FXG.

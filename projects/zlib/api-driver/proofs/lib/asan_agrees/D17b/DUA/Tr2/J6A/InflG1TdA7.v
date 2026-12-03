(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflG1TdA7.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), G1 (              ,           ): TYPE and TYPEDO, part 7: itd_lastn, TYPEDO with last < 0
   (its cell holds last + 2^32, which lw sign-extends): as A1's itd_last, frame 496 := next, BYTEBITS,
   mode := CHECK, to the dispatch. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (* r2: the unused AddrAStr Require dropped (              (iii)) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflG1TdA1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.
(*      (             , by            's             ): text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six side assertions are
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
Local Ltac sfo_acc := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
(*               (    , second stage): sfo_acc / sfo_sok / sfo_sc cut at their per-item step, word for word: sfo_P is
   sfo_P_e followed, goal by goal, by sfo_P_f (acc: `try symexF_acc`) *)
Local Ltac sfo_acc_e := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac sfo_sok_e := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac sfo_sok_f := unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sfo_sc_e := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac sfo_sc_f := symex_cbn; symex_auto.
(*               (    ): text-local fast access closer. symexF_acc (SymEx2F) tries rng_acc_litZ on EVERY footprint fact
   `rng RNG lo len` with whole-context lias (and Z.div_mod_to_equations for shadow addresses); acc_kw runs the same steps
   only on a fact whose base occurs in the address, each lia over the facts whose atoms all occur in its goal; anything it
   does not close goes to symexF_acc itself. *)
Local Ltac lo_base lo :=
  lazymatch lo with
  | ?b + ?k => lazymatch isZcst k with true => lo_base b | false => lo end
  | _ => lo
  end.
Local Ltac kw_z e A :=
  lazymatch A with
  | context [e] => idtac
  | _ => lazymatch e with
         | ?a + ?b => kw_z a A; kw_z b A
         | ?a - ?b => kw_z a A; kw_z b A
         | ?a * ?b => kw_z a A; kw_z b A
         | ?a ^ ?b => kw_z a A; kw_z b A
         | - ?a => kw_z a A
         | _ => lazymatch isZcst e with true => idtac end
         end
  end.
Local Ltac kw_p P A :=
  lazymatch P with
  | ?a /\ ?b => kw_p a A; kw_p b A
  | (?a <= ?b)%Z => kw_z a A; kw_z b A
  | (?a < ?b)%Z => kw_z a A; kw_z b A
  | (?a >= ?b)%Z => kw_z a A; kw_z b A
  | (?a > ?b)%Z => kw_z a A; kw_z b A
  | @eq Z ?a ?b => kw_z a A; kw_z b A
  end.
Local Ltac keep_within A :=
  repeat match goal with
  | H : ?T |- _ =>
      lazymatch type of T with Prop => idtac end;
      tryif (kw_p T A) then fail else clear H
  end.
Local Ltac kw_lia := match goal with |- ?G => keep_within G end; lia.
Local Ltac kw_lia_div := match goal with |- ?G => keep_within G end; Z.div_mod_to_equations; lia.
Local Ltac acc_kw :=
  lazymatch goal with
  | |- acc_in ?RNG (?a, ?n) =>
      lazymatch a with
      | zw (?Q / 2 ^ 3 + _) =>
          match goal with
          | H : rng RNG (?P / 2 ^ 3 + ?c) ?len |- _ =>
              let b := lo_base P in lazymatch Q with context [b] => idtac end;
              eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n); [exact H | reflexivity | kw_lia | kw_lia_div]
          end
      | _ =>
          match goal with
          | H : rng RNG ?lo ?len |- _ =>
              let b := lo_base lo in lazymatch a with context [b] => idtac end;
              eapply (rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | kw_lia | kw_lia]
          end
      end
  end.
Local Ltac acc_fast := first [ solve [acc_kw] | symexF_acc ].
(*               (    ): sfo_sok_f with each range lia tried first over the facts on its goal's atoms *)
Local Ltac sok_fast := unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [first [kw_lia | lia]|]); try (split; [first [kw_lia | lia]|]); symex_auto.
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

Section W.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP x hold bits have ret fl last : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H21 : getr R 26 = zw x.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hret : 0 <= ret < 2 ^ 64.
  Hypothesis Hfl : 0 <= fl <= 6.
  Hypothesis Hlast : 2 ^ 31 <= last < 2 ^ 32.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 640 <= ZP.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Zz : shz0 s6a_segs M ZP 112.
  Hypothesis C344 : cell s6a_segs M (FA + 352) 8 (S + 12).
  Hypothesis C184 : cell s6a_segs M (FA + 120) 8 (S + 140).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 16209.
  Hypothesis C296 : cell s6a_segs M (FA + 288) 8 ret.
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880).
  Hypothesis C192 : cell s6a_segs M (FA + 184) 8 (S + 120).
  Hypothesis C176 : cell s6a_segs M (FA + 176) 8 (S + 136).
  Hypothesis C160 : cell s6a_segs M (FA + 192) 8 (S + 128).
  Hypothesis C224 : cell s6a_segs M (FA + 224) 8 (ZP + 48).
  Hypothesis C232 : cell s6a_segs M (FA + 232) 8 fl.
  Hypothesis C12 : cell s6a_segs M (S + 12) 4 last.
  Hypothesis WF : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None.
  Hypothesis WS : forall y : word, S <= bv_unsigned y < S + 7176 -> M y <> None.
  Hypothesis WZ : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : rng RNG ZP 112.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS'; pose proof AmZ as AmZ';
    pose proof (ia_shadow_of_range (ZP + 24) ltac:(lia)) as R24;
    pose proof (ia_shadow_of_range (ZP + 48) ltac:(lia)) as R48;
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (ia_shadow_of_range (S + 12) ltac:(lia)) as R12;
    pose proof (ia_shadow_of_range (S + 120) ltac:(lia)) as R104;
    pose proof (ia_shadow_of_range (S + 128) ltac:(lia)) as R112;
    pose proof (ia_shadow_of_range (S + 136) ltac:(lia)) as R120;
    pose proof (ia_shadow_of_range (S + 140) ltac:(lia)) as R124;
    rewrite shadow_of_div in R24, R48, R8, R12, R104, R112, R120, R124;
    unfold SHB in R24, R48, R8, R12, R104, R112, R120, R124;
    pose proof AmS as AmS2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmS2;
    pose proof AmZ as AmZ2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmZ2;
    pose proof AmF as AmF2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmF2;
    assert (DZ24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (DZ48 : 0 <= (ZP + 48) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).

  Lemma itd_lastn :
    exists R', mstepsF s6a_segs RNG (mkst R (zw itd_D) M s6a_rom)
                 (mkst R' (zw ihd_D) (wbytes (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 x)) (zw (S + 8))
                                            (Z_to_le_bytes 4 16206)) s6a_rom)
      /\ getr R' 19 = zw (Z.land bits (-8)) /\ getr R' 20 = zw (Z.shiftr hold (Z.land bits 7))
      /\ (forall q, reg_in q [11; 12; 14; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    (*      (             ): pre's body, one sentence per step *)
    unfold SHB in H25.
    pose proof AmS as AmS'.
    pose proof AmZ as AmZ'.
    pose proof (ia_shadow_of_range (ZP + 24) ltac:(lia)) as R24.
    pose proof (ia_shadow_of_range (ZP + 48) ltac:(lia)) as R48.
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8.
    pose proof (ia_shadow_of_range (S + 12) ltac:(lia)) as R12.
    pose proof (ia_shadow_of_range (S + 120) ltac:(lia)) as R104.
    pose proof (ia_shadow_of_range (S + 128) ltac:(lia)) as R112.
    pose proof (ia_shadow_of_range (S + 136) ltac:(lia)) as R120.
    pose proof (ia_shadow_of_range (S + 140) ltac:(lia)) as R124.
    rewrite shadow_of_div in R24, R48, R8, R12, R104, R112, R120, R124.
    unfold SHB in R24, R48, R8, R12, R104, R112, R120, R124.
    pose proof AmS as AmS2.
    unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmS2.
    pose proof AmZ as AmZ2.
    unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmZ2.
    pose proof AmF as AmF2.
    unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmF2.
    assert (DZ24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (DZ48 : 0 <= (ZP + 48) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]). unfold itd_D, ihd_D.
    (* lw sign-extends the cell: last - 2^32, nonzero as a 64-bit value *)
    assert (Hsz : szwrap 32 last mod 2 ^ 64 <> 0).
    { assert (E : szwrap 32 last = last - 2 ^ 32).
      { unfold szwrap. change (2 ^ (32 - 1)) with (2 ^ 31).
        rewrite <- (Z.mod_unique (last + 2 ^ 31) (2 ^ 32) 1 (last + 2 ^ 31 - 2 ^ 32)) by (first [left; lia | lia]).
        lia. }
      rewrite E, <- (Z.mod_unique (last - 2 ^ 32) (2 ^ 64) (-1) (last - 2 ^ 32 + 2 ^ 64)) by (first [left; lia | lia]).
      lia. }
    symexF_open s6a_segs itdP_C 30%nat [true; false; true]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (26, EVar 35%nat); (19, EVar 36%nat); (20, EVar 37%nat);
       (30, EVar 38%nat); (1, EVar 39%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^32); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^64); (38%nat, 2^60);
       (39%nat, 2^48)]
      NoRegions [FA; S + 12; last; x; bits; hold; (S + 8) / 2 ^ 3 + 2147450880; S + 8] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0xf8c))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 12: try acc_fast. 11: try acc_fast. 10: try acc_fast. 9: try acc_fast. 8: try acc_fast. 7: try acc_fast. 6: try acc_fast. 5: sfo_sok_e. 11: try sok_fast. 10: try sok_fast. 9: try sok_fast. 8: try sok_fast. 7: try sok_fast. 6: try sok_fast. 5: try sok_fast. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc_e. 9: try sfo_sc_f. 8: try sfo_sc_f. 7: try sfo_sc_f. 6: try sfo_sc_f. 5: try sfo_sc_f. 4: try sfo_sc_f. 3: try sfo_sc_f. 2: try sfo_sc_f. 1: try sfo_sc_f.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TDLASTN" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TDLASTN" T end; fail]|].
    split; [rg HR (19%bv : reg) ltac:(first [reflexivity | match goal with |- ?G => idtac "G19N" G end; fail])|].
    split; [rg HR (20%bv : reg) ltac:(assert (Bm : 0 <= bits mod 2 ^ 3 < 2 ^ 3) by (apply Z.mod_pos_bound; lia);
                                       rewrite zalu_srl_small by lia; change 7 with (Z.ones 3);
                                       rewrite Z.land_ones, Z.shiftr_div_pow2 by lia; reflexivity)|].
    fr_done Hfr.
  Qed.
End W.
End FXG.

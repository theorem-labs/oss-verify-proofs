(*            (shared C5               , rules               ):                              ,                 11-15 text                       (     donor: the UNREPLAYED copy                                                            , md5                                 ,                                 row; statements equal to the       11-15 text's by that table and by name with                            ; a tactic text only: every proof rebuilt on r2 from zero over      ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzHdA5.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): HEAD's machine walks, part 5: the method and window checks
   (+0x2e10, after the 31-check; s5 := t5 first): hold & 15 <> 8 is "unknown compression method" (+0x3b84); else
   len - 8 = (hold >> 4) & 15 > 7, or wbits (frame 40 = S + 56, its shadow checked) <> 0 and below len, is "invalid
   window size" (+0x2e5c: bits -= 4, hold := hold >> 4); both store their string through frame 224 and mode := BAD
   through frame 424, then +0x3bc4 / +0x3d24 reload a0 := frame 432 (the fake frame), s6 := frame 456, t5 := s5,
   t4 / t3 / t6 := frames 440 / 472 / 480, and the dispatch. Otherwise (wbits 0, or wbits >= len) on to +0x3c20.
   Constants from the S17 listing (h2/infl-A17.off).
   zlib 1.4 (mmap-port           , against t1/mg-asan14-inflate.dis): the arm starts `mv s6, t4` (s6 := left; the
   1.3.1 text had s5 := t5) and +0x3af8's reloads end `mv t4, s6`; the window size is checked before wbits is read
   (see the MW block's comment), so ihd_wbadz is gone and ihd_wbad holds for every wbits; at +0x3b64 a0 = len - 8
   (the text had a1). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA3.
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
Local Ltac sfo_acc := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac sfo_sc_e := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sfo_vb_e := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_sok_e := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac sfo_sok_r := try (split; [lia|]); try (split; [lia|]); symex_auto.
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

Definition ihd_OK : Z := (addr! (AddrA.f_inflate + 0x3b64)).   (* HNE-2: gzio's bgeu target inflate+0x3b64 (the store done) *)
Definition ihdOK_C : cfg := CFG [] [] [] [ihd_OK] [].

Section MW.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP FK hold left : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis HFK : 0 <= FK < 2 ^ 63.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hl : 0 <= left < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 640 <= ZP.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Zz : shz0 s6a_segs M ZP 112.
  Hypothesis C40 : cell s6a_segs M (FA + 24) 8 (S + 68).
  Hypothesis C224 : cell s6a_segs M (FA + 224) 8 (ZP + 48).
  Hypothesis C424 : cell s6a_segs M (FA + 408) 8 (S + 8).
  Hypothesis C432 : cell s6a_segs M (FA + 416) 8 FK.
  Hypothesis C440 : cell s6a_segs M (FA + 456) 8 (S + 28).
  Hypothesis C456 : cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis C472 : cell s6a_segs M (FA + 464) 8 (S + 108).
  Hypothesis C480 : cell s6a_segs M (FA + 480) 8 (S + 56).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 16209.
  Hypothesis W8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None.
  Hypothesis W48 : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : rng RNG ZP 112.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS'; pose proof AmZ as AmZ';
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (ia_shadow_of_range (S + 68) ltac:(lia)) as R56;
    pose proof (ia_shadow_of_range (ZP + 48) ltac:(lia)) as R48;
    rewrite shadow_of_div in R8, R56, R48; unfold SHB in R8, R56, R48.

  Local Ltac fin_side :=
    try sh_rd; try sh_sep; try sh1; try side; try symexF_acc.

  (** the registers the dispatch needs back, after +0x3bc4 / +0x3d24 *)
  Local Ltac regs_post HR :=
    split; [rg HR (10%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (30%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (28%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (31%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (7%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (29%bv : reg) ltac:(reflexivity)|].

  (** piece 1: the method test fails, to +0x3ab8 (s6 := t4) *)
  Lemma ihd_mbad1 : hold mod 2 ^ 4 <> 8 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_M) M s6a_rom) (mkst R' (zw (addr! (AddrA.f_inflate + 0x3ab8))) M s6a_rom)
      /\ getr R' 22 = zw left /\ (forall q, reg_in q [10; 11; 22]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hm. pre. unfold ihd_M.
    symexF s6a_segs (CFG [] [] [] [(addr! (AddrA.f_inflate + 0x3ab8))] []) 10%nat [true] (@nil (option expr))
      [(20, EVar 32%nat); (29, EVar 33%nat)] [(32%nat, 2^64); (33%nat, 2^64)]
      NoRegions [hold; left] NoVals F0 F0' RNG (mkst R (zw (addr! (AddrA.f_inflate + 0x2d58))) M s6a_rom) R' HR Hfr Hms.
    all: fin_side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-MB1" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-MB1" T end; fail]|].
    split; [rg HR (22%bv : reg) ltac:(reflexivity)|]. fr_done Hfr.
  Qed.

  (** piece 2: +0x3b84 .. +0x3bc4: msg := "unknown compression method", mode := BAD *)
  Lemma ihd_mbad2 :
    exists R', mstepsF s6a_segs RNG (mkst R (zw (addr! (AddrA.f_inflate + 0x3ab8))) M s6a_rom)
      (mkst R' (zw (addr! (AddrA.f_inflate + 0x3af8)))
         (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_inflate____str__2)) (zw (S + 8)) (Z_to_le_bytes 4 16209))
         s6a_rom)
      /\ getr R' 1 = zw (S + 8) /\ (forall q, reg_in q [1; 10; 11]%bv = false -> getr R' q = getr R q).
  Proof.
    pre.
    (* a second load of the same frame cell (+0x3ba4's ld 224) is the executor's cached value, not a new read *)
    symexF_open s6a_segs (CFG [] [] [] [(addr! (AddrA.f_inflate + 0x3af8))] []) 30%nat [true; false]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^60); (35%nat, 2^48)]
      NoRegions [FA; ZP + 48; (S + 8) / 2 ^ 3 + 2147450880; S + 8] NoVals
      F0 F0' RNG (mkst R (zw (addr! (AddrA.f_inflate + 0x3ab8))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: fin_side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-MB2" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-MB2" T end; fail]|].
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|]. fr_done Hfr.
  Qed.

  (** "unknown compression method" *)
  Lemma ihd_mbad : Z.land hold 15 <> 8 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_M) M s6a_rom)
      (mkst R' (zw ihd_D)
         (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_inflate____str__2)) (zw (S + 8)) (Z_to_le_bytes 4 16209))
         s6a_rom)
      /\ getr R' 10 = zw FK /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880) /\ getr R' 1 = zw (S + 8)
      /\ getr R' 28 = zw (S + 28) /\ getr R' 31 = zw (S + 108) /\ getr R' 7 = zw (S + 56) /\ getr R' 29 = zw left
      /\ (forall q, reg_in q [1; 10; 11; 22; 30; 31; 28; 29; 7]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hm. assert (Hm' : hold mod 2 ^ 4 <> 8) by (rewrite <- Z.land_ones by lia; exact Hm). pre. unfold ihd_M, ihd_D.
    symexF_open s6a_segs ihdD_C 60%nat [true; true; false]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 16209); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (20, EVar 40%nat); (29, EVar 41%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^60); (35%nat, 2^48); (36%nat, 2^63); (37%nat, 2^48); (38%nat, 2^48);
       (39%nat, 2^48); (40%nat, 2^64); (41%nat, 2^64)]
      NoRegions [FA; ZP + 48; (S + 8) / 2 ^ 3 + 2147450880; S + 8; FK; S + 28; S + 108; S + 56; hold; left] NoVals
      F0 F0' RNG (mkst R (zw (addr! (AddrA.f_inflate + 0x2d58))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: fin_side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-MBAD" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-MBAD" T end; fail]|].
    regs_post HR. fr_done Hfr.
  Qed.
  Variable bits : Z.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis Hb : 16 <= bits < 64.
  Hypothesis Hh8 : hold mod 2 ^ 4 = 8.
  (* zlib 1.4 (mmap-port           , inflate.c l.548-554; the model's InflateArms.arm_HEAD [14] branch): the window
     size is checked FIRST: len - 8 = (hold >> 4) & 15 > 7 (+0x2d74, bltu) is "invalid window size" without reading
     wbits; else wbits (frame 24 = S + 68, its shadow checked) is read, and wbits <> 0 below len (+0x2da0, bgeu) is
     "invalid window size"; else (+0x3b50) wbits := len only when it was 0, and on to +0x3b64. The BAD exit
     (+0x2da4 .. +0x2df0): msg := str_3, mode := BAD, bits -= 4, hold := hold >> 4, then +0x3af8's reloads and the
     dispatch. The 1.3.1 text (gzio) stored wbits := len before the size checks; ihd_wbadz is gone with that store. *)

  Local Ltac pre2 :=
    pre; assert (Bq : 0 <= hold / 2 ^ 4 < 2 ^ 60) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]);
    pose proof (Z.mod_pos_bound (hold / 2 ^ 4) (2 ^ 4) ltac:(lia)) as Bm.

  Local Ltac bad_post HR Hfr :=
    regs_post HR;
    split; [rg HR (19%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|];
    split; [rg HR (20%bv : reg) ltac:(first [reflexivity | f_equal; rewrite ?Z.shiftr_div_pow2 by lia; lia
                                             | match goal with |- ?G => idtac "G26-BAD" G end; fail])|];
    fr_done Hfr.

  (** "invalid window size", len - 8 > 7: wbits is not read *)
  Lemma ihd_wbad : 7 < hold / 2 ^ 4 mod 2 ^ 4 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_M) M s6a_rom)
      (mkst R' (zw ihd_D)
         (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_inflate____str__3)) (zw (S + 8)) (Z_to_le_bytes 4 16209))
         s6a_rom)
      /\ getr R' 10 = zw FK /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880) /\ getr R' 1 = zw (S + 8)
      /\ getr R' 28 = zw (S + 28) /\ getr R' 31 = zw (S + 108) /\ getr R' 7 = zw (S + 56) /\ getr R' 29 = zw left
      /\ getr R' 19 = zw (bits - 4) /\ getr R' 20 = zw (hold / 2 ^ 4)
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 14; 19; 22; 30; 20; 31; 28; 29; 7]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H26 H30 HFA HFAa HS HSa HZ HZa HFK Hh Hl DS DZS DZF AmS AmZ Zs Zz
    C224 C424 C432 C440 C456 C472 C480 C488 W8 W48 FpF FpS FpSs FpZ FpZs H19 Hb Hh8.
    intros Hw. pre2. unfold ihd_M, ihd_D.
    symexF_open s6a_segs ihdD_C 70%nat [false; true; true; true]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat);
       RVal (ELit 16209); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (20, EVar 40%nat); (29, EVar 41%nat); (19, EVar 42%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^60); (35%nat, 2^48); (36%nat, 2^63); (37%nat, 2^48); (38%nat, 2^48);
       (39%nat, 2^48); (40%nat, 2^64); (41%nat, 2^64); (42%nat, 64)]
      NoRegions [FA; ZP + 48; (S + 8) / 2 ^ 3 + 2147450880; S + 8; FK; S + 28; S + 108; S + 56; hold; left; bits]
      NoVals
      F0 F0' RNG (mkst R (zw (addr! (AddrA.f_inflate + 0x2d58))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: fin_side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-WBAD" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-WBAD" T end; fail]|].
    bad_post HR Hfr.
  Qed.

  Variable wbits : Z.
  Hypothesis C56 : cell s6a_segs M (S + 68) 4 wbits.
  Hypothesis Hwb : 0 <= wbits < 2 ^ 31.
  Hypothesis W56 : forall y : word, S + 68 <= bv_unsigned y < S + 72 -> M y <> None.
  Hypothesis Hl7 : hold / 2 ^ 4 mod 2 ^ 4 <= 7.

  (** "invalid window size": 0 < wbits < len *)
  Lemma ihd_wbad2 : wbits <> 0 -> wbits < hold / 2 ^ 4 mod 2 ^ 4 + 8 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_M) M s6a_rom)
      (mkst R' (zw ihd_D)
         (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_inflate____str__3)) (zw (S + 8)) (Z_to_le_bytes 4 16209))
         s6a_rom)
      /\ getr R' 10 = zw FK /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880) /\ getr R' 1 = zw (S + 8)
      /\ getr R' 28 = zw (S + 28) /\ getr R' 31 = zw (S + 108) /\ getr R' 7 = zw (S + 56) /\ getr R' 29 = zw left
      /\ getr R' 19 = zw (bits - 4) /\ getr R' 20 = zw (hold / 2 ^ 4)
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 14; 19; 22; 30; 20; 31; 28; 29; 7]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hw0 Hwl. pre2. unfold ihd_M, ihd_D.
    symexF_open s6a_segs ihdD_C 70%nat [false; false; true; false; false; true; true]
      [RVal (EVar 43%nat); RVal (ELit 0); RVal (EVar 44%nat);
       RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat);
       RVal (ELit 16209); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (20, EVar 40%nat); (29, EVar 41%nat); (19, EVar 42%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^60); (35%nat, 2^48); (36%nat, 2^63); (37%nat, 2^48); (38%nat, 2^48);
       (39%nat, 2^48); (40%nat, 2^64); (41%nat, 2^64); (42%nat, 64); (43%nat, 2^48); (44%nat, 2^31)]
      NoRegions [FA; ZP + 48; (S + 8) / 2 ^ 3 + 2147450880; S + 8; FK; S + 28; S + 108; S + 56; hold; left; bits;
                 S + 68; wbits] NoVals
      F0 F0' RNG (mkst R (zw (addr! (AddrA.f_inflate + 0x2d58))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 23: try symexF_acc. 22: try symexF_acc. 21: try symexF_acc. 20: try symexF_acc. 19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok_e. 13: sfo_sok_r. 12: sfo_sok_r. 11: sfo_sok_r. 10: sfo_sok_r. 9: sfo_sok_r. 8: sfo_sok_r. 7: sfo_sok_r. 6: sfo_sok_r. 5: sfo_sok_r. 4: sfo_fb. 3: sfo_vb_e. 28: symex_auto. 27: symex_auto. 26: symex_auto. 25: symex_auto. 24: symex_auto. 23: symex_auto. 22: symex_auto. 21: symex_auto. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: sfo_pins. 1: sfo_sc_e. 23: symex_auto. 22: symex_auto. 21: symex_auto. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: symex_auto. 1: symex_auto.
    5: fin_side. 4: fin_side. 3: fin_side. 2: fin_side. 1: fin_side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-WBAD2" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-WBAD2" T end; fail]|].
    bad_post HR Hfr.
  Qed.

  (** the window fits: to +0x3b64 with a0 = len - 8 and s6 = left; wbits := len when it was 0 *)
  Local Ltac ok_post HR Hfr :=
    split; [rg HR (10%bv : reg) ltac:(first [reflexivity | f_equal; rewrite ?Z.shiftr_div_pow2 by lia; first [reflexivity | lia]
                                              | f_equal; rewrite ?Z.shiftr_div_pow2 by lia; change 15 with (Z.ones 4);
                                                rewrite Z.land_ones by lia; reflexivity
                                              | match goal with |- ?G => idtac "G10-OK" G end; fail])|];
    split; [rg HR (22%bv : reg) ltac:(reflexivity)|];
    fr_done Hfr.

  Lemma ihd_wok0 : wbits = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_M) M s6a_rom)
                 (mkst R' (zw ihd_OK) (wbytes M (zw (S + 68)) (Z_to_le_bytes 4 (hold / 2 ^ 4 mod 2 ^ 4 + 8))) s6a_rom)
      /\ getr R' 10 = zw (hold / 2 ^ 4 mod 2 ^ 4) /\ getr R' 22 = zw left
      /\ (forall q, reg_in q [10; 11; 12; 13; 14; 22]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hw0. subst wbits. pre2. unfold ihd_M, ihd_OK.
    symexF_open s6a_segs ihdOK_C 40%nat [false; false; true; true; false; false]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (20, EVar 33%nat); (29, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^48); (35%nat, 2^64)]
      NoRegions [FA; hold; S + 68; left] NoVals
      F0 F0' RNG (mkst R (zw (addr! (AddrA.f_inflate + 0x2d58))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: fin_side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-WOK0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-WOK0" T end; fail]|].
    ok_post HR Hfr.
  Qed.

  Lemma ihd_wok : wbits <> 0 -> hold / 2 ^ 4 mod 2 ^ 4 + 8 <= wbits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_M) M s6a_rom) (mkst R' (zw ihd_OK) M s6a_rom)
      /\ getr R' 10 = zw (hold / 2 ^ 4 mod 2 ^ 4) /\ getr R' 22 = zw left
      /\ (forall q, reg_in q [10; 11; 12; 13; 14; 22]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hw0 Hge. pre2. unfold ihd_M, ihd_OK.
    symexF_open s6a_segs ihdOK_C 40%nat [false; false; true; false; true; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 36%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (20, EVar 33%nat); (29, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^48); (35%nat, 2^64); (36%nat, 2^31)]
      NoRegions [FA; hold; S + 68; left; wbits] NoVals
      F0 F0' RNG (mkst R (zw (addr! (AddrA.f_inflate + 0x2d58))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: fin_side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-WOK1" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-WOK1" T end; fail]|].
    ok_post HR Hfr.
  Qed.
End MW.
End FXG.

(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzHdA6.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): HEAD's machine walks, part 6: the zlib header accepted (+0x3c20):
   wbits := len when it was 0 (S + 56, through frame 40, a2 = its shadow address), dmax := 256 << (len - 8) (S + 28,
   frame 32), flags := 0 (S + 24, frame 440), each store's shadow byte checked; then the call adler32(0, Z_NULL, 0)
   (`jal` at +0x3c80, ra = +0x3c84). Constants from the S17 listing (h2/infl-A17.off).
   zlib 1.4 (mmap-port           , against t1/mg-asan14-inflate.dis): the accepted path starts at +0x3b64 with
   a0 = len - 8 (the text had a1); `jal adler32` at +0x3bb0 links ra (x1) = +0x3bb4 (the text had s6); the reloads
   after it end `mv t4, s6` (s6 = left since InflGzHdA5's `mv s6, t4`). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflA_Head3b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA5.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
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

(** sllw 256 by len - 8 is 1 << len for the window sizes inflate accepts *)
Lemma zaluw_dmax : forall len, 8 <= len <= 15 -> zaluw ALU_SLL 256 (len - 8) = 2 ^ len.
Proof.
  intros len Hl.
  assert (E : len = 8 \/ len = 9 \/ len = 10 \/ len = 11 \/ len = 12 \/ len = 13 \/ len = 14 \/ len = 15) by lia.
  destruct E as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; vm_compute; reflexivity.
Qed.

Definition ihd_ADL : Z := AddrA.f_adler32.
Definition ihdADL_C : cfg := CFG [] [] [] [ihd_ADL] [].

Section OK.
  (* HNE-2 (pc-inflate,           ): on gzio the store wbits := len is done before +0x3c48 (InflGzHdA5.ihd_wok0), so
     the accepted path here is one run for every wbits: dmax := 256 << a1 (a1 = len - 8, S + 28, frame 32), flags := 0
     (S + 24, frame 440), each store's shadow byte checked; then a0 = a1 = a2 = 0 and `jal adler32` at +0x3c94
     (ra = +0x3c98) *)
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S len : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H10 : getr R 10 = zw (len - 8).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hlen : 8 <= len <= 15.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C32 : cell s6a_segs M (FA + 16) 8 (S + 32).
  Hypothesis C440 : cell s6a_segs M (FA + 456) 8 (S + 28).
  Hypothesis WS : forall y : word, S + 28 <= bv_unsigned y < S + 72 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS';
    pose proof (ia_shadow_of_range (S + 28) ltac:(lia)) as R24;
    pose proof (ia_shadow_of_range (S + 32) ltac:(lia)) as R28;
    rewrite shadow_of_div in R24, R28; unfold SHB in R24, R28;
    pose proof (Z.pow_le_mono_r 2 len 15 ltac:(lia) ltac:(lia)) as P15;
    pose proof (Z.pow_pos_nonneg 2 len ltac:(lia)) as P0.

  Local Ltac fin_side := try sh_rd; try sh_sep; try sh1; try side; try symexF_acc.

  Local Ltac call_post HR Hfr :=
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (10%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (11%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (12%bv : reg) ltac:(reflexivity)|];
    fr_done Hfr.

  (** dmax, flags, the call *)
  Lemma ihd_ok :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_OK) M s6a_rom)
      (mkst R' (zw ihd_ADL)
         (wbytes (wbytes M (zw (S + 32)) (Z_to_le_bytes 4 (2 ^ len))) (zw (S + 28)) (Z_to_le_bytes 4 0)) s6a_rom)
      /\ getr R' 1 = zw (addr! (AddrA.f_inflate + 0x3bb4)) /\ getr R' 10 = zw 0 /\ getr R' 11 = zw 0 /\ getr R' 12 = zw 0
      /\ (forall q, reg_in q [1; 10; 11; 12]%bv = false -> getr R' q = getr R q).
  Proof.
    pre. unfold ihd_OK, ihd_ADL.
    symexF_open s6a_segs ihdADL_C 40%nat [false; false]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (10, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 8)]
      NoRegions [FA; S + 32; S + 28; len - 8] NoVals
      F0 F0' RNG (mkst R (zw (addr! (AddrA.f_inflate + 0x3b64))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: fin_side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OK" G end.
    exists R'. split; [symex_pc_lit; rewrite <- (zaluw_dmax len Hlen);
                       first [exact Hms | match type of Hms with ?T => idtac "HMS-OK" T end; fail]|].
    call_post HR Hfr.
  Qed.
End OK.

(** adler32's return (+0x3c84, a0 = 1): check := 1 (S + 32, frame 416), strm->adler := 1 (ZP + 96, frame 360), each
    store's shadow byte checked; mode := DICTID when hold's bit 13 is set (the FDICT flag) else TYPE; INITBITS; the
    reloads of +0x3bc4 / +0x3d24 and the dispatch *)
Section After.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP FK hold : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H10 : getr R 10 = zw 1.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis HFK : 0 <= FK < 2 ^ 63.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 640 <= ZP.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Zz : shz0 s6a_segs M ZP 112.
  Hypothesis C360 : cell s6a_segs M (FA + 344) 8 (ZP + 96).
  Hypothesis C416 : cell s6a_segs M (FA + 392) 8 (S + 40).
  Hypothesis C424 : cell s6a_segs M (FA + 408) 8 (S + 8).
  Hypothesis C432 : cell s6a_segs M (FA + 416) 8 FK.
  Hypothesis C440 : cell s6a_segs M (FA + 456) 8 (S + 28).
  Hypothesis C456 : cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis C472 : cell s6a_segs M (FA + 464) 8 (S + 108).
  Hypothesis C480 : cell s6a_segs M (FA + 480) 8 (S + 56).
  Hypothesis WS : forall y : word, S + 8 <= bv_unsigned y < S + 48 -> M y <> None.
  Hypothesis WZ : forall y : word, ZP + 96 <= bv_unsigned y < ZP + 104 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : rng RNG ZP 112.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS'; pose proof AmZ as AmZ';
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (ia_shadow_of_range (S + 40) ltac:(lia)) as R32;
    pose proof (ia_shadow_of_range (ZP + 96) ltac:(lia)) as R96;
    rewrite shadow_of_div in R8, R32, R96; unfold SHB in R8, R32, R96.

  Local Ltac fin_side := try sh_rd; try sh_sep; try sh1; try side; try symexF_acc.

  Local Ltac regs_post HR Hfr :=
    split; [rg HR (10%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (30%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (28%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (31%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (7%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (20%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (19%bv : reg) ltac:(reflexivity)|];
    fr_done Hfr.

  Lemma ihd_after : forall mode, mode = (if Z.land (hold / 2 ^ 4) 512 =? 0 then 16191 else 16189) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw (addr! (AddrA.f_inflate + 0x3bb4))) M s6a_rom)
      (mkst R' (zw ihd_D)
         (wbytes (wbytes (wbytes M (zw (S + 40)) (Z_to_le_bytes 8 1)) (zw (ZP + 96)) (Z_to_le_bytes 8 1))
                 (zw (S + 8)) (Z_to_le_bytes 4 mode)) s6a_rom)
      /\ getr R' 10 = zw FK /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880) /\ getr R' 1 = zw (S + 8)
      /\ getr R' 28 = zw (S + 28) /\ getr R' 31 = zw (S + 108) /\ getr R' 7 = zw (S + 56)
      /\ getr R' 20 = zw 0 /\ getr R' 19 = zw 0
      /\ getr R' 29 = getr R 22
      /\ (forall q, reg_in q [1; 10; 11; 19; 30; 20; 31; 28; 29; 7]%bv = false -> getr R' q = getr R q).
  Proof.
    intros mode Em. pose proof (InflA_Head3b.InflA_Head2.bit13_exec hold ltac:(lia)) as Bx.
    destruct (Z.land (hold / 2 ^ 4) 512 =? 0) eqn:B13; subst mode.
    - assert (G : 0 <= szwrap 64 (hold * 2 ^ 50)) by (apply Z.leb_le; rewrite <- Bx; reflexivity). pre. unfold ihd_D.
      symexF_open s6a_segs ihdD_C 60%nat [true; true; true; false]
        [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (10, ELit 1); (20, EVar 41%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 2^60); (36%nat, 2^48); (37%nat, 2^63); (38%nat, 2^48);
         (39%nat, 2^48); (40%nat, 2^48); (41%nat, 2^64)]
        NoRegions [FA; S + 40; ZP + 96; (S + 8) / 2 ^ 3 + 2147450880; S + 8; FK; S + 28; S + 108; S + 56; hold] NoVals
        F0 F0' RNG (mkst R (zw (addr! (AddrA.f_inflate + 0x3bb4))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_e. 22: try symexF_acc. 21: try symexF_acc. 20: try symexF_acc. 19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: fin_side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-AFT1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-AFT1" T end; fail]|].
      split; [rg HR (10%bv : reg) ltac:(reflexivity)|]. split; [rg HR (30%bv : reg) ltac:(reflexivity)|].
      split; [rg HR (1%bv : reg) ltac:(reflexivity)|]. split; [rg HR (28%bv : reg) ltac:(reflexivity)|].
      split; [rg HR (31%bv : reg) ltac:(reflexivity)|]. split; [rg HR (7%bv : reg) ltac:(reflexivity)|].
      split; [rg HR (20%bv : reg) ltac:(reflexivity)|]. split; [rg HR (19%bv : reg) ltac:(reflexivity)|].
      split; [rg HR (29%bv : reg) ltac:(first [reflexivity | match goal with |- ?G => idtac "G30" G end; fail])|].
      fr_done Hfr.
    - assert (G : szwrap 64 (hold * 2 ^ 50) < 0) by (apply Z.leb_gt; rewrite <- Bx; reflexivity). pre. unfold ihd_D.
      symexF_open s6a_segs ihdD_C 60%nat [true; true; false; false]
        [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (10, ELit 1); (20, EVar 41%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 2^60); (36%nat, 2^48); (37%nat, 2^63); (38%nat, 2^48);
         (39%nat, 2^48); (40%nat, 2^48); (41%nat, 2^64)]
        NoRegions [FA; S + 40; ZP + 96; (S + 8) / 2 ^ 3 + 2147450880; S + 8; FK; S + 28; S + 108; S + 56; hold] NoVals
        F0 F0' RNG (mkst R (zw (addr! (AddrA.f_inflate + 0x3bb4))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_e. 22: try symexF_acc. 21: try symexF_acc. 20: try symexF_acc. 19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: fin_side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-AFT0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-AFT0" T end; fail]|].
      split; [rg HR (10%bv : reg) ltac:(reflexivity)|]. split; [rg HR (30%bv : reg) ltac:(reflexivity)|].
      split; [rg HR (1%bv : reg) ltac:(reflexivity)|]. split; [rg HR (28%bv : reg) ltac:(reflexivity)|].
      split; [rg HR (31%bv : reg) ltac:(reflexivity)|]. split; [rg HR (7%bv : reg) ltac:(reflexivity)|].
      split; [rg HR (20%bv : reg) ltac:(reflexivity)|]. split; [rg HR (19%bv : reg) ltac:(reflexivity)|].
      split; [rg HR (29%bv : reg) ltac:(first [reflexivity | match goal with |- ?G => idtac "G30" G end; fail])|].
      fr_done Hfr.
  Qed.
End After.
End FXG.

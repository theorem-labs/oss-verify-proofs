(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzHdA7.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): HEAD's machine walks, part 7: the gzip header's magic (+0x12f8):
   wbits := 15 when it was 0 (S + 56, frame 40, its shadow byte checked), s5 := t5, then crc32(0, Z_NULL, 0) (`jal` at
   +0x133c, ra = +0x1340); check := that (S + 32, frame 416, s3 = its shadow address), hbuf[0] := 31, hbuf[1] := 139
   (frame 56 = NF + 32, the fake-stack local), crc32(check, hbuf, 2) (`jal` at +0x1374, ra = +0x1378); check := that,
   the reloads, INITBITS, mode := slot 488 - 28 = FLAGS, the dispatch. Constants from the S17 listing.
   zlib 1.4 (mmap-port           , against t1/mg-asan14-inflate.dis): s4 := t4 (left; the text had s5 := t5), the two
   `jal crc32` link ra (x1) = +0x1328 / +0x1360 (the text had s6), s6 = &check (S + 40; the text had s4), s3 = its
   shadow address; after the second call t5 is reloaded from frame 448 (a new premise C456 and a new conjunct
   getr R' 30; the x30 premise H22 is gone) and t4 := s4. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA2.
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
Local Ltac fin_side := try sh_rd; try sh_sep; try sh1; try side; try symexF_acc.

Definition ihd_CRC : Z := AddrA.f_crc32.
Definition ihdCRC_C : cfg := CFG [] [] [] [ihd_CRC] [].

(** the magic: wbits, s4 := t4, the first call *)
Section G1.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S wbits left : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hwb : 0 <= wbits < 2 ^ 31.
  Hypothesis Hl : 0 <= left < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C40 : cell s6a_segs M (FA + 24) 8 (S + 68).
  Hypothesis C56 : cell s6a_segs M (S + 68) 4 wbits.
  Hypothesis WS : forall y : word, S + 68 <= bv_unsigned y < S + 72 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS';
    pose proof (ia_shadow_of_range (S + 68) ltac:(lia)) as R56; rewrite shadow_of_div in R56; unfold SHB in R56.

  Local Ltac call_post HR Hfr :=
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (10%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (11%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (12%bv : reg) ltac:(reflexivity)|];
    split; [rg HR (20%bv : reg) ltac:(reflexivity)|];
    fr_done Hfr.

  Lemma ihd_g1_w0 : wbits = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_G) M s6a_rom)
      (mkst R' (zw ihd_CRC) (wbytes M (zw (S + 68)) (Z_to_le_bytes 4 15)) s6a_rom)
      /\ getr R' 1 = zw (addr! (AddrA.f_inflate + 0x1328)) /\ getr R' 10 = zw 0 /\ getr R' 11 = zw 0
      /\ getr R' 12 = zw 0 /\ getr R' 20 = zw left
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros ->. pre. unfold ihd_G, ihd_CRC.
    symexF_open s6a_segs ihdCRC_C 30%nat [true; false; true] [RVal (EVar 33%nat); RVal (ELit 0); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (29, EVar 34%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^64)]
      NoRegions [FA; S + 68; left] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x12e0))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: fin_side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-G1W0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-G1W0" T end; fail]|].
    call_post HR Hfr.
  Qed.

  Lemma ihd_g1_wn : wbits <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_G) M s6a_rom) (mkst R' (zw ihd_CRC) M s6a_rom)
      /\ getr R' 1 = zw (addr! (AddrA.f_inflate + 0x1328)) /\ getr R' 10 = zw 0 /\ getr R' 11 = zw 0
      /\ getr R' 12 = zw 0 /\ getr R' 20 = zw left
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hw0. pre. unfold ihd_G, ihd_CRC.
    symexF s6a_segs ihdCRC_C 30%nat [true; true] [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 35%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (29, EVar 34%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^64); (35%nat, 2^31)]
      NoRegions [FA; S + 68; left; wbits] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x12e0))) M s6a_rom) R' HR Hfr Hms.
    all: fin_side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-G1WN" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-G1WN" T end; fail]|].
    call_post HR Hfr.
  Qed.
End G1.

(** crc32(0, Z_NULL, 0)'s return (+0x1340, a0 = c0): check := c0, hbuf's two bytes, the second call *)
Section G2.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S NF c0 : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H10 : getr R 10 = zw c0.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HNF : 0 < NF < 2 ^ 47.
  Hypothesis HNFa : NF mod 32 = 0.
  Hypothesis Hc0 : 0 <= c0 < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis DNS : NF + 64 <= S \/ S + 7176 <= NF.
  Hypothesis DNF : NF + 64 <= FA \/ FA + 640 <= NF.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis AmN : LayoutA.amem_rng NF 64.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C56 : cell s6a_segs M (FA + 56) 8 (NF + 32).
  Hypothesis C416 : cell s6a_segs M (FA + 392) 8 (S + 40).
  Hypothesis WS : forall y : word, S + 40 <= bv_unsigned y < S + 48 -> M y <> None.
  Hypothesis WN : forall y : word, NF + 32 <= bv_unsigned y < NF + 34 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpN : rng RNG NF 64.

  Lemma ihd_g2 :
    exists R', mstepsF s6a_segs RNG (mkst R (zw (addr! (AddrA.f_inflate + 0x1328))) M s6a_rom)
      (mkst R' (zw ihd_CRC)
         (wbytes (wbytes (wbytes M (zw (S + 40)) (Z_to_le_bytes 8 c0)) (zw (NF + 32)) (Z_to_le_bytes 1 31))
                 (zw (NF + 33)) (Z_to_le_bytes 1 139)) s6a_rom)
      /\ getr R' 1 = zw (addr! (AddrA.f_inflate + 0x1360)) /\ getr R' 10 = zw c0 /\ getr R' 11 = zw (NF + 32)
      /\ getr R' 12 = zw 2 /\ getr R' 22 = zw (S + 40) /\ getr R' 19 = zw ((S + 40) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [1; 11; 12; 14; 19; 22]%bv = false -> getr R' q = getr R q).
  Proof.
    unfold SHB in H25. pose proof AmS as AmS'. pose proof AmN as AmN'.
    pose proof (ia_shadow_of_range (S + 40) ltac:(lia)) as R32. rewrite shadow_of_div in R32. unfold SHB in R32.
    unfold ihd_CRC.
    symexF_open s6a_segs ihdCRC_C 30%nat [true] [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (10, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 2^64)]
      NoRegions [FA; S + 40; NF + 32; c0] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1328))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: fin_side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-G2" G end.
    exists R'. split; [symex_pc_lit; replace (NF + 33) with (NF + 32 + 1) by lia;
                       first [exact Hms | match type of Hms with ?T => idtac "HMS-G2" T end; fail]|].
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|]. split; [rg HR (10%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (11%bv : reg) ltac:(reflexivity)|]. split; [rg HR (12%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (22%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (19%bv : reg) ltac:(first [reflexivity | match goal with |- ?G => idtac "G19-G2" G end; fail])|].
    fr_done Hfr.
  Qed.
End G2.

(** crc32(check, hbuf, 2)'s return (+0x1360, a0 = c1; s3 = check's shadow address, s6 = &check, s4 = left):
    check := c1, the reloads (t5 from frame 448), INITBITS, mode := FLAGS, the dispatch *)
Section G3.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S FK c1 left : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H10 : getr R 10 = zw c1.
  Hypothesis H19 : getr R 19 = zw ((S + 40) / 2 ^ 3 + 2147450880).
  Hypothesis H26 : getr R 22 = zw (S + 40).
  Hypothesis H21 : getr R 20 = zw left.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HFK : 0 <= FK < 2 ^ 63.
  Hypothesis Hc1 : 0 <= c1 < 2 ^ 64.
  Hypothesis Hl : 0 <= left < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C424 : cell s6a_segs M (FA + 408) 8 (S + 8).
  Hypothesis C432 : cell s6a_segs M (FA + 416) 8 FK.
  Hypothesis C440 : cell s6a_segs M (FA + 456) 8 (S + 28).
  Hypothesis C456 : cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis C472 : cell s6a_segs M (FA + 464) 8 (S + 108).
  Hypothesis C480 : cell s6a_segs M (FA + 480) 8 (S + 56).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 16209.
  Hypothesis WS : forall y : word, S + 8 <= bv_unsigned y < S + 48 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma ihd_g3 :
    exists R', mstepsF s6a_segs RNG (mkst R (zw (addr! (AddrA.f_inflate + 0x1360))) M s6a_rom)
      (mkst R' (zw ihd_D)
         (wbytes (wbytes M (zw (S + 40)) (Z_to_le_bytes 8 c1)) (zw (S + 8)) (Z_to_le_bytes 4 16181)) s6a_rom)
      /\ getr R' 10 = zw FK /\ getr R' 1 = zw (S + 8) /\ getr R' 28 = zw (S + 28) /\ getr R' 31 = zw (S + 108)
      /\ getr R' 7 = zw (S + 56) /\ getr R' 29 = zw left /\ getr R' 20 = zw 0 /\ getr R' 19 = zw 0
      /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [1; 10; 11; 19; 20; 30; 31; 28; 29; 7]%bv = false -> getr R' q = getr R q).
  Proof.
    unfold SHB in H25. pose proof AmS as AmS'.
    pose proof (ia_shadow_of_range (S + 40) ltac:(lia)) as R32. pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8.
    rewrite shadow_of_div in R32, R8. unfold SHB in R32, R8.
    unfold ihd_D.
    symexF_open s6a_segs ihdD_C 30%nat [true; true]
      [RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (10, EVar 33%nat); (19, EVar 39%nat); (22, EVar 40%nat);
       (20, EVar 42%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^63); (35%nat, 2^48); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48);
       (39%nat, 2^60); (40%nat, 2^48); (41%nat, 2^60); (42%nat, 2^64)]
      NoRegions [FA; c1; FK; S + 8; S + 28; S + 108; S + 56; (S + 40) / 2 ^ 3 + 2147450880; S + 40;
                 (S + 8) / 2 ^ 3 + 2147450880; left] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1360))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok_e. 11: try sfo_sok_f. 10: try sfo_sok_f. 9: try sfo_sok_f. 8: try sfo_sok_f. 7: try sfo_sok_f. 6: try sfo_sok_f. 5: try sfo_sok_f. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc_e. 13: try sfo_sc_f. 12: try sfo_sc_f. 11: try sfo_sc_f. 10: try sfo_sc_f. 9: try sfo_sc_f. 8: try sfo_sc_f. 7: try sfo_sc_f. 6: try sfo_sc_f. 5: try sfo_sc_f. 4: try sfo_sc_f. 3: try sfo_sc_f. 2: try sfo_sc_f. 1: try sfo_sc_f.
    all: fin_side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-G3" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-G3" T end; fail]|].
    split; [rg HR (10%bv : reg) ltac:(reflexivity)|]. split; [rg HR (1%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (28%bv : reg) ltac:(reflexivity)|]. split; [rg HR (31%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (7%bv : reg) ltac:(reflexivity)|]. split; [rg HR (29%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (20%bv : reg) ltac:(reflexivity)|]. split; [rg HR (19%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (30%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End G3.
End FXG.

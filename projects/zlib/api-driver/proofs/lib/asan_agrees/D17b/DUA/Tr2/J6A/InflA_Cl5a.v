(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Cl5a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*                      , zlib 1.4 (minigzip ASan): the repeat codes' bodies and the fill. 16: its direct entry
   +0x19c4 reloads t6 := frame 496 (next), its PULL arrives at +0x19c8 with t6 = next; +0x19c8 stores t6 to frame 496,
   DROPBITS(here.bits); have = 0 is "invalid bit length repeat" (+0x3c08); else len = lens[have - 1] (lens through
   frame 400, its shadow byte), t6 := frame 464, copy = 3 + BITS(2), DROPBITS(2). 17 (+0x19a0) and 18 (+0x1a1c)
   reload t4 := frame 496; their PULLs arrive at +0x19a4 / +0x1a20 with t4 = next: len = 0, DROPBITS(here.bits), copy =
   3 + BITS(3) / 11 + BITS(7), DROPBITS(3 / 7), frame 496 := t4 (+0x1a3c). The fill (+0x1a40): have + copy > nlen +
   ndist is "invalid bit length repeat" (+0x3b08); else per element (+0x1a4c, lens through frame 400) lens[have] :=
   len (its shadow byte), copy--, have++; at the end (+0x1a90) have's shadow byte (through a4), have stored (frame
   208), t4 := have, t2 := s11, t3 := frame 496, and the loop's check: the head +0x1710 or the loop's end +0x1b18.
   The 1.3.1 text was        's (          ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import SymSplitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl4a.
Import ListNotations.
Local Open Scope Z_scope.
(*                speed helper (proof search only): try first the footprint fact over the access address's base (the
   leftmost atom of its sum,          's base17 finding) *)
Local Ltac acc_base A := lazymatch A with ?X + _ => acc_base X | _ => A end.
Local Ltac acc_pick :=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?A / 2 ^ 3 + ?c), ?n) =>
      let X := acc_base A in
      lazymatch goal with
      | H : rng RNG (X / 2 ^ 3 + c) ?len |- _ =>
          eapply (rng_acc_litZ RNG (X / 2 ^ 3 + c) len _ n); [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  | |- acc_in ?RNG (zw ?A, ?n) =>
      let X := acc_base A in
      lazymatch goal with
      | H : rng RNG X ?len |- _ => eapply (rng_acc_litZ RNG X len _ n); [exact H | reflexivity | lia | lia]
      end
  end.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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

(* the code points: the fill, its element loop, its end, the two BAD sites (           1.4) *)
Definition icl_F : Z := (addr! (AddrA.f_inflate + 0x1a40)).
Definition icl_FL : Z := (addr! (AddrA.f_inflate + 0x1a4c)).
Definition icl_FE : Z := (addr! (AddrA.f_inflate + 0x1a90)).
Definition icl_X16 : Z := (addr! (AddrA.f_inflate + 0x3c08)).
Definition icl_BF : Z := (addr! (AddrA.f_inflate + 0x3b08)).

Lemma land3 : forall a, 0 <= a -> Z.land a 3 = a mod 4.
Proof. intros a Ha. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land7 : forall a, 0 <= a -> Z.land a 7 = a mod 8.
Proof. intros a Ha. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land127 : forall a, 0 <= a -> Z.land a 127 = a mod 128.
Proof. intros a Ha. change 127 with (Z.ones 7). rewrite Z.land_ones by lia. reflexivity. Qed.

(** the repeats' direct entries: next read back from frame 496 (16 into t6, 17 / 18 into t4) *)
Section Ent.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA x : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis C496 : cell s6a_segs M (FA + 496) 8 x.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.

  Lemma icl_r16_t6 :
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_R16) M s6a_rom) (mkst R' (zw icl_B16) M s6a_rom)
      /\ getr R' 31 = zw x /\ (forall q, reg_in q [31]%bv = false -> getr R' q = getr R q).
  Proof using H9 HFA Hx C496 FpF.
    unfold icl_R16, icl_B16.
    symF_open s6a_segs (CFG [] [] [] [icl_B16] []) 10%nat (@nil bool) [RVal (EVar 33%nat)] [(9, EVar 32%nat)]
      [(32%nat, 2^59); (33%nat, 2^64)] NoRegions [FA; x] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x19c4))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: symF_cut_sok.
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    2: symF_cut_pins.
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    1: symF_cut_sc.
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    all: try symexF_acc. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-R16T" G end.
    exists R'. split; [symex_pc_lit; exact Hms|]. split; [rg HR (31%bv : reg) ltac:(reflexivity) | fr_done Hfr].
  Qed.
  Lemma icl_r17_t4 :
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_R17) M s6a_rom) (mkst R' (zw icl_B17) M s6a_rom)
      /\ getr R' 29 = zw x /\ (forall q, reg_in q [29]%bv = false -> getr R' q = getr R q).
  Proof using H9 HFA Hx C496 FpF.
    unfold icl_R17, icl_B17.
    symF_open s6a_segs (CFG [] [] [] [icl_B17] []) 10%nat (@nil bool) [RVal (EVar 33%nat)] [(9, EVar 32%nat)]
      [(32%nat, 2^59); (33%nat, 2^64)] NoRegions [FA; x] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x19a0))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: symF_cut_sok.
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    2: symF_cut_pins.
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    1: symF_cut_sc.
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    all: try symexF_acc. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-R17T" G end.
    exists R'. split; [symex_pc_lit; exact Hms|]. split; [rg HR (29%bv : reg) ltac:(reflexivity) | fr_done Hfr].
  Qed.
  Lemma icl_r18_t4 :
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_R18) M s6a_rom) (mkst R' (zw icl_B18) M s6a_rom)
      /\ getr R' 29 = zw x /\ (forall q, reg_in q [29]%bv = false -> getr R' q = getr R q).
  Proof using H9 HFA Hx C496 FpF.
    unfold icl_R18, icl_B18.
    symF_open s6a_segs (CFG [] [] [] [icl_B18] []) 10%nat (@nil bool) [RVal (EVar 33%nat)] [(9, EVar 32%nat)]
      [(32%nat, 2^59); (33%nat, 2^64)] NoRegions [FA; x] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1a1c))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: symF_cut_sok.
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    2: symF_cut_pins.
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    1: symF_cut_sc.
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    all: try symexF_acc. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-R18T" G end.
    exists R'. split; [symex_pc_lit; exact Hms|]. split; [rg HR (29%bv : reg) ltac:(reflexivity) | fr_done Hfr].
  Qed.
End Ent.

(** 16's body, from +0x19c8 with t6 = next *)
Section R16.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S hold bits cb i lv x : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H13 : getr R 13 = zw cb.
  Hypothesis H6 : getr R 6 = zw bits.
  Hypothesis H17 : getr R 17 = zw i.
  Hypothesis H31 : getr R 31 = zw x.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hcb : 0 <= cb.
  Hypothesis Hbits : cb + 2 <= bits < 64.
  Hypothesis Hi : 0 <= i <= 316.
  Hypothesis Hlv : 0 <= lv < 65536.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C408 : cell s6a_segs M (FA + 400) 8 (S + 168).
  Hypothesis C464 : cell s6a_segs M (FA + 464) 8 (S + 108).
  Hypothesis Clv : 0 < i -> cell s6a_segs M (S + 168 + (i - 1) * 2 ^ 1) 2 lv.
  Hypothesis W496 : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma icl_r16_body : 0 < i ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_B16) M s6a_rom) (mkst R' (zw icl_F) (icl_m496 M FA x) s6a_rom)
      /\ getr R' 20 = zw (hold / 2 ^ cb / 2 ^ 2) /\ getr R' 19 = zw (bits - cb - 2)
      /\ getr R' 13 = zw ((hold / 2 ^ cb) mod 4 + 3) /\ getr R' 7 = zw lv /\ getr R' 31 = zw (S + 108)
      /\ (forall q, reg_in q [7; 11; 13; 19; 20; 31]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H26 H13 H6 H17 H31 HFA HS HSa Hh Hcb Hbits Hi Hlv Hx DS AmS AmF Zs C408 C464 Clv W496 FpF FpS
              FpSs.
    intros Hi0. pose proof (Clv Hi0) as Cl. unfold SHB in H25. pose proof AmS as AmS'.
    pose proof (ia_shadow_of_range (S + 168 + (i - 1) * 2 ^ 1) ltac:(lia)) as RL.
    rewrite shadow_of_div in RL. unfold SHB in RL.
    assert (Hhc : 0 <= hold / 2 ^ cb < 2 ^ 64) by (split; [apply Z.div_pos; lia | apply (Z.le_lt_trans _ hold); [apply Z.div_le_upper_bound; nia | lia]]).
    assert (Eidx : (i * 2 ^ 32 + -4294967296) mod 2 ^ 64 / 2 ^ 31 = (i - 1) * 2 ^ 1).
    { change (2 ^ 32) with 4294967296. change (2 ^ 64) with 18446744073709551616. change (2 ^ 31) with 2147483648.
      change (2 ^ 1) with 2.
      replace (i * 4294967296 + -4294967296) with ((i - 1) * 2 * 2147483648) by lia.
      rewrite Z.mod_small by lia. rewrite Z.div_mul by lia. reflexivity. }
    unfold icl_B16, icl_F, icl_m496.
    symF_open s6a_segs (CFG [] [] [] [icl_F] []) 30%nat [true; false]
      [RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (20, EVar 33%nat); (13, EVar 34%nat); (6, EVar 35%nat);
       (17, EVar 36%nat); (31, EVar 37%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 64); (35%nat, 64); (36%nat, 317); (37%nat, 2^64); (38%nat, 2^48);
       (39%nat, 2^48); (40%nat, 65536)]
      NoRegions [FA; hold; cb; bits; i; x; S + 168; S + 108; lv] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x19c8))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: symF_cut_sok.
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: symF_cut_pins.
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    1: symF_cut_sc.
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try rewrite Eidx); (try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia])); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    all: try rewrite Eidx.
    all: try (eexists; split; [exact Cl | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small;
                                          change (8 * Z.of_nat 2) with 16; lia]).
    all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-R16B" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-R16B" T end; fail]|].
    split; [rg HR (20%bv : reg) ltac:(first [rewrite !zalu_srl_small by lia; reflexivity
                                 | rewrite ?zalu_srl_small by lia; f_equal; lia
                                 | match goal with |- ?G => idtac "G20-R16B" G end; fail])|].
    split; [rg HR (19%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|].
    split; [rg HR (13%bv : reg) ltac:(first [rewrite ?zalu_srl_small by lia; rewrite land3 by lia; reflexivity
                                 | rewrite ?zalu_srl_small by lia; rewrite ?land3 by lia; f_equal; lia
                                 | match goal with |- ?G => idtac "G13-R16B" G end; fail])|].
    split; [rg HR (7%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (31%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  Lemma icl_r16_bad : i = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_B16) M s6a_rom) (mkst R' (zw icl_X16) (icl_m496 M FA x) s6a_rom)
      /\ getr R' 20 = zw (hold / 2 ^ cb) /\ getr R' 19 = zw (bits - cb)
      /\ (forall q, reg_in q [19; 20]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H26 H13 H6 H17 H31 HFA HS HSa Hh Hcb Hbits Hi Hlv Hx DS AmS AmF Zs C408 C464 Clv W496 FpF FpS
              FpSs.
    intros Hi0. unfold SHB in H25. pose proof H17 as H17'. rewrite Hi0 in H17'. unfold icl_B16, icl_X16, icl_m496.
    symF_open s6a_segs (CFG [] [] [] [icl_X16] []) 10%nat [false] (@nil (option expr))
      [(9, EVar 32%nat); (20, EVar 33%nat); (13, EVar 34%nat); (6, EVar 35%nat); (17, ELit 0); (31, EVar 37%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 64); (35%nat, 64); (37%nat, 2^64)]
      NoRegions [FA; hold; cb; bits; 0; x] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x19c8))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: symF_cut_sok.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    2: symF_cut_pins.
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    1: symF_cut_sc.
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    all: try symexF_acc. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-R16X" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-R16X" T end; fail]|].
    split; [rg HR (20%bv : reg) ltac:(first [rewrite zalu_srl_small by lia; reflexivity
                                 | match goal with |- ?G => idtac "G20-R16X" G end; fail])|].
    split; [rg HR (19%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|].
    fr_done Hfr.
  Qed.
End R16.

(** 17's and 18's bodies, from +0x19a4 / +0x1a20 with t4 = next *)
Section R1718.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA hold bits cb x : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H13 : getr R 13 = zw cb.
  Hypothesis H6 : getr R 6 = zw bits.
  Hypothesis H29 : getr R 29 = zw x.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hcb : 0 <= cb.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis W496 : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.

  Local Ltac hc := assert (Hhc : 0 <= hold / 2 ^ cb < 2 ^ 64)
    by (split; [apply Z.div_pos; lia | apply (Z.le_lt_trans _ hold); [apply Z.div_le_upper_bound; nia | lia]]).

  Lemma icl_r17_body : cb + 3 <= bits < 64 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_B17) M s6a_rom) (mkst R' (zw icl_F) (icl_m496 M FA x) s6a_rom)
      /\ getr R' 20 = zw (hold / 2 ^ cb / 2 ^ 3) /\ getr R' 19 = zw (bits - cb - 3)
      /\ getr R' 13 = zw ((hold / 2 ^ cb) mod 8 + 3) /\ getr R' 7 = zw 0
      /\ (forall q, reg_in q [7; 11; 13; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof using H9 H26 H13 H6 H29 HFA Hh Hcb Hx AmF W496 FpF.
    intros Hb. hc. unfold icl_B17, icl_F, icl_m496.
    symF_open s6a_segs (CFG [] [] [] [icl_F] []) 30%nat (@nil bool) (@nil (option expr))
      [(9, EVar 32%nat); (20, EVar 33%nat); (13, EVar 34%nat); (6, EVar 35%nat); (29, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 64); (35%nat, 64); (36%nat, 2^64)]
      NoRegions [FA; hold; cb; bits; x] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x19a4))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: symF_cut_sok.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    2: symF_cut_pins.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    1: symF_cut_sc.
    all: try symexF_acc. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-R17B" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-R17B" T end; fail]|].
    split; [rg HR (20%bv : reg) ltac:(first [rewrite !zalu_srl_small by lia; reflexivity
                                 | rewrite ?zalu_srl_small by lia; f_equal; lia
                                 | match goal with |- ?G => idtac "G20-R17B" G end; fail])|].
    split; [rg HR (19%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|].
    split; [rg HR (13%bv : reg) ltac:(first [rewrite ?zalu_srl_small by lia; rewrite land7 by lia; reflexivity
                                 | rewrite ?zalu_srl_small by lia; rewrite ?land7 by lia; f_equal; lia
                                 | match goal with |- ?G => idtac "G13-R17B" G end; fail])|].
    split; [rg HR (7%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  Lemma icl_r18_body : cb + 7 <= bits < 64 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_B18) M s6a_rom) (mkst R' (zw icl_F) (icl_m496 M FA x) s6a_rom)
      /\ getr R' 20 = zw (hold / 2 ^ cb / 2 ^ 7) /\ getr R' 19 = zw (bits - cb - 7)
      /\ getr R' 13 = zw ((hold / 2 ^ cb) mod 128 + 11) /\ getr R' 7 = zw 0
      /\ (forall q, reg_in q [7; 11; 13; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof using H9 H26 H13 H6 H29 HFA Hh Hcb Hx AmF W496 FpF.
    intros Hb. hc. unfold icl_B18, icl_F, icl_m496.
    symF_open s6a_segs (CFG [] [] [] [icl_F] []) 30%nat (@nil bool) (@nil (option expr))
      [(9, EVar 32%nat); (20, EVar 33%nat); (13, EVar 34%nat); (6, EVar 35%nat); (29, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 64); (35%nat, 64); (36%nat, 2^64)]
      NoRegions [FA; hold; cb; bits; x] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1a20))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: symF_cut_sok.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    2: symF_cut_pins.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    1: symF_cut_sc.
    all: try symexF_acc. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-R18B" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-R18B" T end; fail]|].
    split; [rg HR (20%bv : reg) ltac:(first [rewrite !zalu_srl_small by lia; reflexivity
                                 | rewrite ?zalu_srl_small by lia; f_equal; lia
                                 | match goal with |- ?G => idtac "G20-R18B" G end; fail])|].
    split; [rg HR (19%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|].
    split; [rg HR (13%bv : reg) ltac:(first [rewrite ?zalu_srl_small by lia; rewrite land127 by lia; reflexivity
                                 | rewrite ?zalu_srl_small by lia; rewrite ?land127 by lia; f_equal; lia
                                 | match goal with |- ?G => idtac "G13-R18B" G end; fail])|].
    split; [rg HR (7%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End R1718.

(** the fill's check *)
Lemma icl_fill_go : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (cp i nn : Z),
  getr R 13 = zw cp -> getr R 17 = zw i -> getr R 15 = zw nn -> 0 < cp <= 138 -> 0 <= i <= 316 -> 0 <= nn <= 316 ->
  i + cp <= nn ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw icl_F) M s6a_rom) (mkst R' (zw icl_FL) M s6a_rom)
    /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R cp i nn H13 H17 H15 Hc Hi Hn Hle. unfold icl_F, icl_FL.
  symF_open s6a_segs (CFG [] [] [] [icl_FL] []) 10%nat [true] (@nil (option expr))
    [(13, EVar 32%nat); (17, EVar 33%nat); (15, EVar 34%nat)] [(32%nat, 139); (33%nat, 317); (34%nat, 317)]
    NoRegions [cp; i; nn] NoVals F0 F0' RNG (mkst R (zw (addr! (AddrA.f_inflate + 0x1a40))) M s6a_rom) R' HR Hfr Hms.
  6: symF_cut_acc.
  5: symF_cut_sok.
  4: symF_cut_fb.
  3: symF_cut_vb.
  8: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  7: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  6: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  5: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  4: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  3: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  2: symF_cut_pins.
  4: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  3: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  2: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  1: symF_cut_sc.
  1: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FGO" G end.
  exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
Qed.
Lemma icl_fill_bad : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (cp i nn : Z),
  getr R 13 = zw cp -> getr R 17 = zw i -> getr R 15 = zw nn -> 0 < cp <= 138 -> 0 <= i <= 316 -> 0 <= nn <= 316 ->
  nn < i + cp ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw icl_F) M s6a_rom) (mkst R' (zw icl_BF) M s6a_rom)
    /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R cp i nn H13 H17 H15 Hc Hi Hn Hle. unfold icl_F, icl_BF.
  symF_open s6a_segs (CFG [] [] [] [icl_BF] []) 10%nat [false] (@nil (option expr))
    [(13, EVar 32%nat); (17, EVar 33%nat); (15, EVar 34%nat)] [(32%nat, 139); (33%nat, 317); (34%nat, 317)]
    NoRegions [cp; i; nn] NoVals F0 F0' RNG (mkst R (zw (addr! (AddrA.f_inflate + 0x1a40))) M s6a_rom) R' HR Hfr Hms.
  6: symF_cut_acc.
  5: symF_cut_sok.
  4: symF_cut_fb.
  3: symF_cut_vb.
  8: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  7: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  6: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  5: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  4: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  3: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  2: symF_cut_pins.
  4: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  3: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  2: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  1: symF_cut_sc.
  1: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FBAD" G end.
  exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
Qed.

(** one element of the fill: lens through frame 400 each element, t2 = len *)
Section FillT.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S j rem lv : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H17 : getr R 17 = zw j.
  Hypothesis H13 : getr R 13 = zw rem.
  Hypothesis H7 : getr R 7 = zw lv.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hj : 0 <= j < 320.
  Hypothesis Hrem : 0 < rem <= 138.
  Hypothesis Hlv : 0 <= lv < 65536.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C408 : cell s6a_segs M (FA + 400) 8 (S + 168).
  Hypothesis WL : forall y : word, S + 168 <= bv_unsigned y < S + 808 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma icl_fill_trip : forall (more : bool), more = negb (rem =? 1) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_FL) M s6a_rom)
                 (mkst R' (zw (if more then icl_FL else icl_FE)) (wbytes M (zw (S + 168 + j * 2 ^ 1)) (Z_to_le_bytes 2 lv)) s6a_rom)
      /\ getr R' 17 = zw (j + 1) /\ getr R' 13 = zw (rem - 1)
      /\ (forall q, reg_in q [6; 11; 13; 17]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H17 H13 H7 HFA HS HSa Hj Hrem Hlv DS AmS AmF Zs C408 WL FpF FpS FpSs.
    intros more Hm. unfold SHB in H25. pose proof AmS as AmS'.
    pose proof (ia_shadow_of_range (S + 168 + j * 2 ^ 1) ltac:(lia)) as RL. rewrite shadow_of_div in RL. unfold SHB in RL.
    unfold icl_FL, icl_FE.
    destruct more; [assert (Hr : rem <> 1) by (destruct (Z.eqb_spec rem 1); [discriminate Hm | exact n])
                   | assert (Hr : rem = 1) by (destruct (Z.eqb_spec rem 1); [exact e | discriminate Hm])].
    - symF_open s6a_segs (CFG [] [] [] [icl_FL] []) 20%nat [false; true] [RVal (EVar 36%nat); RVal (ELit 0)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (17, EVar 33%nat); (13, EVar 34%nat); (7, EVar 35%nat)]
        [(32%nat, 2^59); (33%nat, 320); (34%nat, 139); (35%nat, 65536); (36%nat, 2^48)]
        NoRegions [FA; j; rem; lv; S + 168] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x1a4c))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: symF_cut_sok.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: symF_cut_pins.
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: symF_cut_sc.
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FT1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-FT1" T end; fail]|].
      split; [rg HR (17%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|].
      split; [rg HR (13%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|].
      fr_done Hfr.
    - symF_open s6a_segs (CFG [] [] [] [icl_FE] []) 20%nat [false; false] [RVal (EVar 36%nat); RVal (ELit 0)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (17, EVar 33%nat); (13, EVar 34%nat); (7, EVar 35%nat)]
        [(32%nat, 2^59); (33%nat, 320); (34%nat, 139); (35%nat, 65536); (36%nat, 2^48)]
        NoRegions [FA; j; rem; lv; S + 168] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x1a4c))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: symF_cut_sok.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: symF_cut_pins.
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: symF_cut_sc.
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FT0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-FT0" T end; fail]|].
      split; [rg HR (17%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|].
      split; [rg HR (13%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|].
      fr_done Hfr.
  Qed.
End FillT.

(** the fill's end: have stored, t4 := have, t2 := s11, t3 := frame 496, the loop's check *)
Lemma icl_fill_end : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S j nn hve x : Z),
  getr R 9 = zw FA -> getr R 21 = zw SHB -> getr R 14 = zw ((S + 156) / 2 ^ 3 + 2147450880) -> getr R 17 = zw j ->
  getr R 15 = zw nn -> getr R 27 = zw hve ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 -> 0 <= j <= 316 -> 0 <= nn <= 316 -> 0 <= hve < 2 ^ 64 ->
  0 <= x < 2 ^ 64 -> (S + 7176 <= FA \/ FA + 640 <= S) -> LayoutA.amem_rng S 7176 -> LayoutA.amem_rng FA 640 ->
  shz0 s6a_segs M S 7176 ->
  cell s6a_segs M (FA + 208) 8 (S + 156) -> cell s6a_segs M (FA + 496) 8 x ->
  (forall y : word, S + 156 <= bv_unsigned y < S + 160 -> M y <> None) ->
  rng RNG FA 640 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw icl_FE) M s6a_rom)
               (mkst R' (zw (if j <? nn then icl_H else icl_E)) (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 j)) s6a_rom)
    /\ getr R' 29 = zw j /\ getr R' 7 = zw hve /\ getr R' 28 = zw x
    /\ (forall q, reg_in q [7; 11; 28; 29]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S j nn hve x H9 H25 H14 H17 H15 H24 HFA HS HSa Hj Hn Hhve Hx DS AmS AmF Zs C216 C496 WS FpF FpS
    FpSs.
  unfold SHB in H25.
  pose proof (ia_shadow_of_range (S + 156) ltac:(lia)) as R140. rewrite shadow_of_div in R140. unfold SHB in R140.
  unfold icl_FE. destruct (Z.ltb_spec j nn) as [Hlt | Hge]; unfold icl_H, icl_E.
  - symF_open s6a_segs (CFG [] [] [] [icl_H; icl_E] []) 20%nat [false; true]
      [RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (14, EVar 33%nat); (17, EVar 34%nat); (15, EVar 35%nat);
       (27, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 317); (35%nat, 317); (36%nat, 2^64); (37%nat, 2^64); (38%nat, 2^48)]
      NoRegions [FA; (S + 156) / 2 ^ 3 + 2147450880; j; nn; hve; x; S + 156] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1a90))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: symF_cut_sok.
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: symF_cut_pins.
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    1: symF_cut_sc.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FE1" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-FE1" T end; fail]|].
    split; [rg HR (29%bv : reg) ltac:(first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia])|].
    split; [rg HR (7%bv : reg) ltac:(reflexivity)|]. split; [rg HR (28%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  - symF_open s6a_segs (CFG [] [] [] [icl_H; icl_E] []) 20%nat [false; false]
      [RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (14, EVar 33%nat); (17, EVar 34%nat); (15, EVar 35%nat);
       (27, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 317); (35%nat, 317); (36%nat, 2^64); (37%nat, 2^64); (38%nat, 2^48)]
      NoRegions [FA; (S + 156) / 2 ^ 3 + 2147450880; j; nn; hve; x; S + 156] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1a90))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: symF_cut_sok.
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: symF_cut_pins.
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    1: symF_cut_sc.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FE0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-FE0" T end; fail]|].
    split; [rg HR (29%bv : reg) ltac:(first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia])|].
    split; [rg HR (7%bv : reg) ltac:(reflexivity)|]. split; [rg HR (28%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
Qed.
End FXG.

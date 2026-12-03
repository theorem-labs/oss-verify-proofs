(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_De1a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5's distance half (       ,           ;          ): the DISTEXT arm (+0x5bc; g-residue's
               ), machine level, in InflA_Lit1a's footprint form. The arm loads extra and jumps to the body at +0x37a4,
   where DIST's code also falls in with a2 = extra:
   - ide_entry: +0x5bc -> +0x37a4, a2 := extra (frame 200 = &extra, its shadow checked);
   - ide_zero: extra = 0: mode := MATCH, s5 / s8 kept, on into MATCH's code (+0x38d4);
   - ide_skip / ide_head: extra <> 0, to the tail (+0x3868) when bits >= extra, else to the pull loop's head
     (+0x37c4) with a1 = a6 = next, a5 = bits, a3 = have (copies: s5 / s3 / s8 keep the entry's);
   - ide_dry: have = 0 at the head: +0x4a10 rebuilds s3 / s5 from the entry's (all of the input consumed), s8 := 0,
     s11 := ret, &next_out's shadow checked (frame 368), to pca_leave;
   - ide_step_h / ide_step_e: one byte from the head (its shadow checked, a partial granule rechecked at +0x3804),
     hold += byte << bits, back to the head or on to the tail;
   - ide_tail: offset += hold & mask(extra), hold >>= extra, bits -= extra, back += extra, mode := MATCH,
     s5 := a4, s8 := a3, on into MATCH's code. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IbA_LenSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a.
Import ListNotations.
Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
(*                step 3 (proof search only): this text's lia is LiaFastL.lia_fast (         ed.4) *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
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

Local Ltac lia_hd :=
  first [ lia
        | match goal with H : lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : lhd ?P1, H2 : lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; first [reflexivity | f_equal; rewrite ?szwrap32_small, ?szwrap64_small by lia; lia].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.

(** hold & ~(-1 << e), the and in the hold-first order *)
Lemma ide_land_negmask : forall h e, 0 <= e < 32 -> 0 <= h < 2 ^ 64 ->
  Z.land h (Z.lxor (zaluw ALU_SLL (-1) e) (-1)) = h mod 2 ^ e.
Proof. intros h e He Hh. rewrite Z.land_comm. apply negmask_land; lia. Qed.

Definition ide_A : Z := (addr! (AddrA.f_inflate + 0x5c0)).    (* the arm *)
Definition ide_B : Z := (addr! (AddrA.f_inflate + 0x36e0)).   (* the body (DIST falls in here) *)
Definition ide_H : Z := (addr! (AddrA.f_inflate + 0x3700)).   (* the pull loop's head *)
Definition ide_T : Z := (addr! (AddrA.f_inflate + 0x37a4)).   (* the tail *)
Definition ide_M : Z := (addr! (AddrA.f_inflate + 0x3810)).   (* MATCH's code *)
Definition ideB_C : cfg := CFG [] [] [] [ide_B] [].
Definition ideX_C : cfg := CFG [] [] [] [ide_H; ide_T; ide_M] [].
Definition ideM_C : cfg := CFG [] [] [] [ide_M] [].
Definition ideL_C : cfg := CFG [] [] [] [pca_leave] [].

Lemma ide_M_eq : ide_M = pca_arm MATCH.
Proof. vm_compute. reflexivity. Qed.
Lemma ide_A_eq : ide_A = pca_arm DISTEXT.
Proof. vm_compute. reflexivity. Qed.

Section Entry.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ext : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hext : 0 <= ext < 2 ^ 31.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C200 : cell s6a_segs M (FA + 216) 8 (S + 116).
  Hypothesis CEX : cell s6a_segs M (S + 116) 4 ext.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma ide_entry :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ide_A) M s6a_rom) (mkst R' (zw ide_B) M s6a_rom)
      /\ getr R' 12 = zw ext /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 HFA HS Hext DSF AmF AmS ZS C200 CEX Rf Rs Rsh.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold ide_A, ide_B. symex_pc_lit.
    symF_open s6a_segs ideB_C 15%nat [true] [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^31)]
      NoRegions [FA; S + 116; ext] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x5c0))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    5: symF_cut_sok.
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    2: symF_cut_pins.
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    1: symF_cut_sc.
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    all: try sh_rd.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDEA" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (12%bv : reg)|].
    fr_done Hfr.
  Qed.
End Entry.

(** the body's entry (+0x37a4): a2 = extra; s5 = next, s3 = bits, s8 = have *)
Section Body.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S nx have bits ext : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H12 : getr R 12 = zw ext.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis H21 : getr R 26 = zw nx.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hext : 0 <= ext <= 15.
  Hypothesis Hbits : 0 <= bits < 64.
  Hypothesis Hnx : 0 <= nx < 2 ^ 64.
  Hypothesis Hhave : 0 <= have < 2 ^ 31.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C208 : cell s6a_segs M (FA + 200) 8 (S + 112).
  Hypothesis C248 : cell s6a_segs M (FA + 240) 8 (S + 7164).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 BAD.
  Hypothesis W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac body_run brs rds :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symexF s6a_segs ideX_C 20%nat brs rds
      [(9, EVar 32%nat); (12, EVar 33%nat); (19, EVar 34%nat); (26, EVar 35%nat); (27, EVar 36%nat);
       (1, EVar 37%nat); (30, EAdd (EVar 38%nat) (ELit 2147450880)); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 16); (34%nat, 64); (35%nat, 2^64); (36%nat, 2^31); (37%nat, 2^48); (38%nat, 2^57);
       (39%nat, 2^48); (40%nat, 2^48); (41%nat, 2^15)]
      NoRegions [FA; ext; bits; nx; have; S + 8; (S + 8) / 2 ^ 3; S + 112; S + 7164; BAD] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x36e0))) M s6a_rom) R' HR Hfr Hms;
    try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia);
    try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).

  Local Ltac body_open :=
    assert (B8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.

  (** extra = 0: mode := MATCH, into MATCH's code *)
  Lemma ide_zero : ext = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ide_B) M s6a_rom)
                 (mkst R' (zw ide_M) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 (BAD + -5))) s6a_rom)
      /\ getr R' 26 = zw nx /\ getr R' 27 = zw have
      /\ (forall q, reg_in q [5; 6; 11; 13; 14; 26; 27]%bv = false -> getr R' q = getr R q).
  Proof using H9 H12 H19 H21 H24 H7 H22 H25 HFA HS Hext Hbits Hnx Hhave DSF AmF AmS ZS C208 C248 C488 W8 Rf Rs Rsh.
    intros E0. body_open. unfold ide_B, ide_M. symex_pc_lit.
    (*            1.4: the body loads t0 := frame 240 (S + 7164) first, then t1 := frame 200 (S + 112) *)
    body_run [true; false] [RVal (EVar 40%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 41%nat)].
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDEZ" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (26%bv : reg)|]. split; [regv HR (27%bv : reg)|].
    fr_done Hfr.
  Qed.

  (** extra <> 0, bits >= extra: to the tail with a4 = next, a3 = have, a5 = bits *)
  Lemma ide_skip : ext <> 0 -> ext <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ide_B) M s6a_rom) (mkst R' (zw ide_T) M s6a_rom)
      /\ getr R' 14 = zw nx /\ getr R' 13 = zw have /\ getr R' 15 = zw bits
      /\ getr R' 5 = zw (S + 7164) /\ getr R' 6 = zw (S + 112)   (*            1.4: t0 = &back, t1 = &offset *)
      /\ (forall q, reg_in q [5; 6; 13; 14; 15]%bv = false -> getr R' q = getr R q).
  Proof using H9 H12 H19 H21 H24 H7 H22 H25 HFA HS Hext Hbits Hnx Hhave DSF AmF AmS ZS C208 C248 C488 W8 Rf Rs Rsh.
    intros N0 GE. body_open. unfold ide_B, ide_T. symex_pc_lit.
    body_run [false; true] [RVal (EVar 40%nat); RVal (EVar 39%nat)].
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDES" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (14%bv : reg)|]. split; [regv HR (13%bv : reg)|]. split; [regv HR (15%bv : reg)|].
    split; [regv HR (5%bv : reg)|]. split; [regv HR (6%bv : reg)|].
    fr_done Hfr.
  Qed.

  (** extra <> 0, bits < extra: to the pull loop's head with a1 = a6 = next, a5 = bits, a3 = have *)
  Lemma ide_head : ext <> 0 -> bits < ext ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ide_B) M s6a_rom) (mkst R' (zw ide_H) M s6a_rom)
      /\ getr R' 11 = zw nx /\ getr R' 16 = zw nx /\ getr R' 15 = zw bits /\ getr R' 13 = zw have
      /\ getr R' 5 = zw (S + 7164) /\ getr R' 6 = zw (S + 112)   (*            1.4: t0 = &back, t1 = &offset *)
      /\ (forall q, reg_in q [5; 6; 11; 13; 15; 16]%bv = false -> getr R' q = getr R q).
  Proof using H9 H12 H19 H21 H24 H7 H22 H25 HFA HS Hext Hbits Hnx Hhave DSF AmF AmS ZS C208 C248 C488 W8 Rf Rs Rsh.
    intros N0 LT. body_open. unfold ide_B, ide_H. symex_pc_lit.
    body_run [false; false] [RVal (EVar 40%nat); RVal (EVar 39%nat)].
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDEH" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (11%bv : reg)|]. split; [regv HR (16%bv : reg)|]. split; [regv HR (15%bv : reg)|].
    split; [regv HR (13%bv : reg)|]. split; [regv HR (5%bv : reg)|]. split; [regv HR (6%bv : reg)|].
    fr_done Hfr.
  Qed.
End Body.

(** have = 0 at the head: s3 / s5 rebuilt from the entry's (s3 = bits0, s5 = next0, s8 = have0), to inf_leave *)
Section Dry.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA ZP nx0 bits0 have0 retu : Z).
  Variable RNG : footprint.
  Hypothesis H13 : getr R 13 = zw 0.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H19 : getr R 19 = zw bits0.
  Hypothesis H21 : getr R 26 = zw nx0.
  Hypothesis H24 : getr R 27 = zw have0.
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis Hb : 0 <= bits0 < 64.
  Hypothesis Hh : 0 <= have0 < 2 ^ 31.
  Hypothesis Hnx : 0 <= nx0 /\ nx0 + have0 < 2 ^ 63.
  Hypothesis Hret : 0 <= retu < 2 ^ 64.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis C296 : cell s6a_segs M (FA + 288) 8 retu.
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880).
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Lemma ide_dry :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ide_H) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ getr R' 19 = zw (bits0 + 8 * have0) /\ getr R' 26 = zw (nx0 + have0) /\ getr R' 27 = zw 0
      /\ getr R' 23 = zw retu /\ (forall q, reg_in q [11; 19; 26; 27; 23]%bv = false -> getr R' q = getr R q).
  Proof using H13 H9 H19 H21 H24 H25 HFA HZ Hb Hh Hnx Hret AmF AmZ ZZ C296 C368 Rf Rz Rzsh.
    assert (B24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    unfold ide_H, pca_leave. symex_pc_lit.
    symF_open s6a_segs ideL_C 20%nat [false; true]
      [RVal (EVar 37%nat); RVal (EAdd (EVar 38%nat) (ELit 2147450880)); RVal (ELit 0)]
      [(13, ELit 0); (9, EVar 32%nat); (19, EVar 33%nat); (26, EVar 34%nat); (27, EVar 35%nat);
       (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 64); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 1); (37%nat, 2^64); (38%nat, 2^57)]
      NoRegions [FA; bits0; nx0; have0; 0; retu; (ZP + 24) / 2 ^ 3] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x3700))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    5: symF_cut_sok.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    2: symF_cut_pins.
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    1: symF_cut_sc.
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    all: try sh_rd.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDED" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (19%bv : reg)|]. split; [regv HR (26%bv : reg)|]. split; [regv HR (27%bv : reg)|].
    split; [regv HR (23%bv : reg)|].
    fr_done Hfr.
  Qed.
End Dry.

(** one byte from the head: next x lies in an input range [P, P + L) with shz shadow *)
Section Step.
  Variables (M : word -> option byte) (R : bvmap 5 word) (x hold bits have ext b P L : Z).
  Variable RNG : footprint.
  Hypothesis H11 : getr R 11 = zw x.
  Hypothesis H16 : getr R 16 = zw x.
  Hypothesis H15 : getr R 15 = zw bits.
  Hypothesis H13 : getr R 13 = zw have.
  Hypothesis H12 : getr R 12 = zw ext.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits.
  Hypothesis Hbe : bits < ext <= 15.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hbb : 0 <= b < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= x < P + L.
  Hypothesis AmP : LayoutA.amem_rng P L.
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cb : cell s6a_segs M x 1 b.
  Hypothesis FpP : rng RNG P L.
  Hypothesis FpPs : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre :=
    pose proof (shadow_of_range x ltac:(lia)) as Rx; rewrite shadow_of_div in Rx;
    pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia)) as P0;
    pose proof (Z.pow_le_mono_r 2 bits 15 ltac:(lia) ltac:(lia)) as P15.

  Local Ltac post HR Hfr :=
    split; [regv HR (11%bv : reg)|]; split; [regv HR (16%bv : reg)|]; split; [regv HR (14%bv : reg)|];
    split; [regv HR (15%bv : reg)|]; split; [regv HR (13%bv : reg)|];
    split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; rewrite ?zalu_sll_small by nia; lia
                  | match goal with |- ?G => idtac "G26" G end; fail]|];
    fr_done Hfr.

  Local Ltac step_run cfg brs rds k :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symexF s6a_segs cfg 30%nat brs rds
      [(11, EVar 32%nat); (16, EVar 32%nat); (15, EVar 34%nat); (13, EVar 35%nat); (12, EVar 37%nat);
       (20, EVar 33%nat); (21, ELit 2147450880)]
      [(32%nat, 2^47); (33%nat, 2^15); (34%nat, 15); (35%nat, 2^31); (36%nat, 256); (37%nat, 16); (38%nat, 8)]
      NoRegions [x; hold; bits; have; b; ext; k] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x3700))) M s6a_rom) R' HR Hfr Hms.
  Local Ltac step_run_open cfg brs rds k :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symF_open s6a_segs cfg 30%nat brs rds
      [(11, EVar 32%nat); (16, EVar 32%nat); (15, EVar 34%nat); (13, EVar 35%nat); (12, EVar 37%nat);
       (20, EVar 33%nat); (21, ELit 2147450880)]
      [(32%nat, 2^47); (33%nat, 2^15); (34%nat, 15); (35%nat, 2^31); (36%nat, 256); (37%nat, 16); (38%nat, 8)]
      NoRegions [x; hold; bits; have; b; ext; k] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x3700))) M s6a_rom) R' HR Hfr Hms.

  (** bits + 8 < extra: back to the head *)
  Lemma ide_step_h : bits + 8 < ext ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ide_H) M s6a_rom) (mkst R' (zw ide_H) M s6a_rom)
      /\ getr R' 11 = zw (x + 1) /\ getr R' 16 = zw (x + 1) /\ getr R' 14 = zw (x + 1)
      /\ getr R' 15 = zw (bits + 8) /\ getr R' 13 = zw (have - 1) /\ getr R' 20 = zw (hold + b * 2 ^ bits)
      /\ (forall q, reg_in q [11; 13; 14; 15; 16; 17; 20]%bv = false -> getr R' q = getr R q).
  Proof using H11 H16 H15 H13 H12 H26 H25 Hh Hb Hbe Hhv Hbb HP HL HPL Hx AmP Zp Cb FpP FpPs.
    intros Hb8. pre. unfold ide_H. symex_pc_lit.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - step_run_open ideX_C [true; false; true] [RVal (ELit 0); RVal (EVar 36%nat)] 0.
      6: symF_cut_acc.
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: symF_cut_sok.
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: symF_cut_pins.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      1: symF_cut_sc.
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDEH0" G end.
      exists R'. split; [hms Hms|]. post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      step_run_open ideX_C [true; true; true; true] [RVal (EVar 38%nat); RVal (EVar 36%nat)] k.
      6: symF_cut_acc.
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: symF_cut_sok.
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: symF_cut_pins.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      1: symF_cut_sc.
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDEH1" G end.
      exists R'. split; [hms Hms|]. post HR Hfr.
  Qed.

  (** extra <= bits + 8: on to the tail *)
  Lemma ide_step_e : ext <= bits + 8 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ide_H) M s6a_rom) (mkst R' (zw ide_T) M s6a_rom)
      /\ getr R' 11 = zw (x + 1) /\ getr R' 16 = zw (x + 1) /\ getr R' 14 = zw (x + 1)
      /\ getr R' 15 = zw (bits + 8) /\ getr R' 13 = zw (have - 1) /\ getr R' 20 = zw (hold + b * 2 ^ bits)
      /\ (forall q, reg_in q [11; 13; 14; 15; 16; 17; 20]%bv = false -> getr R' q = getr R q).
  Proof using H11 H16 H15 H13 H12 H26 H25 Hh Hb Hbe Hhv Hbb HP HL HPL Hx AmP Zp Cb FpP FpPs.
    intros Hb8. pre. unfold ide_H, ide_T. symex_pc_lit.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - step_run_open ideX_C [true; false; false] [RVal (ELit 0); RVal (EVar 36%nat)] 0.
      6: symF_cut_acc.
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: symF_cut_sok.
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: symF_cut_pins.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      1: symF_cut_sc.
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDEE0" G end.
      exists R'. split; [hms Hms|]. post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      step_run_open ideX_C [true; true; true; false] [RVal (EVar 38%nat); RVal (EVar 36%nat)] k.
      6: symF_cut_acc.
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: symF_cut_sok.
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: symF_cut_pins.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      1: symF_cut_sc.
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDEE1" G end.
      exists R'. split; [hms Hms|]. post HR Hfr.
  Qed.
End Step.

(** the tail (+0x3868): a2 = extra <= a5 = bits, s10 = hold, a4 = next, a3 = have, t0 = &offset, t1 = &back;
    back's cell holds bku = back mod 2 ^ 32 (lw sign-extends it) *)
Section Tail.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S nx have bits hold ext off bku : Z).
  Variable RNG : footprint.
  Hypothesis H14 : getr R 14 = zw nx.
  Hypothesis H13 : getr R 13 = zw have.
  Hypothesis H15 : getr R 15 = zw bits.
  Hypothesis H12 : getr R 12 = zw ext.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H5 : getr R 5 = zw (S + 7164).   (*            1.4: t0 = &back, t1 = &offset (swapped from 1.3.1) *)
  Hypothesis H6 : getr R 6 = zw (S + 112).
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hext : 1 <= ext <= 15.
  Hypothesis Hbits : ext <= bits < 64.
  Hypothesis Hhold : 0 <= hold < 2 ^ 64.
  Hypothesis Hoff : 0 <= off /\ off + 2 ^ ext <= 2 ^ 31.
  Hypothesis Hback : 0 <= bku < 2 ^ 32.
  Hypothesis Hnx : 0 <= nx < 2 ^ 64.
  Hypothesis Hhave : 0 <= have < 2 ^ 31.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 BAD.
  Hypothesis COF : cell s6a_segs M (S + 112) 4 off.
  Hypothesis CBK : cell s6a_segs M (S + 7164) 4 bku.
  Hypothesis W96 : forall x : word, S + 112 <= bv_unsigned x < S + 116 -> M x <> None.
  Hypothesis W7148 : forall x : word, S + 7164 <= bv_unsigned x < S + 7168 -> M x <> None.
  Hypothesis W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Definition de_tail_mem : word -> option BvBase.byte :=
    wbytes (wbytes (wbytes M (zw (S + 112)) (Z_to_le_bytes 4 (off + hold mod 2 ^ ext))) (zw (S + 7164))
                   (Z_to_le_bytes 4 (szwrap 32 bku + ext)))
           (zw (S + 8)) (Z_to_le_bytes 4 (BAD + -5)).

  Lemma ide_tail :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ide_T) M s6a_rom) (mkst R' (zw ide_M) de_tail_mem s6a_rom)
      /\ getr R' 20 = zw (hold / 2 ^ ext) /\ getr R' 19 = zw (bits - ext) /\ getr R' 26 = zw nx
      /\ getr R' 27 = zw have /\ (forall q, reg_in q [11; 16; 19; 26; 27; 20]%bv = false -> getr R' q = getr R q).
  Proof using H14 H13 H15 H12 H26 H5 H6 H7 H22 H9 H25 HFA HS Hext Hbits Hhold Hoff Hback Hnx Hhave DSF AmF AmS ZS
              C488 COF CBK W96 W7148 W8 Rf Rs Rsh.
    assert (B8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    pose proof (Z.pow_le_mono_r 2 ext 15 ltac:(lia) ltac:(lia)) as P15.
    pose proof (Z.pow_pos_nonneg 2 ext ltac:(lia)) as P0.
    pose proof (Z.mod_pos_bound hold (2 ^ ext) ltac:(lia)) as Hm.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold ide_T, ide_M, de_tail_mem. symex_pc_lit.
    symF_open s6a_segs ideM_C 35%nat [false; false; false]
      [RVal (ELit 0); RVal (EVar 43%nat); RVal (ELit 0); RVal (EVar 44%nat); RVal (ELit 0); RVal (EVar 45%nat)]
      [(14, EVar 32%nat); (13, EVar 33%nat); (15, EVar 34%nat); (12, EVar 35%nat); (20, EVar 36%nat);
       (5, EVar 38%nat); (6, EVar 37%nat); (1, EVar 39%nat); (30, EAdd (EVar 40%nat) (ELit 2147450880));
       (9, EVar 41%nat); (21, ELit 2147450880)]
      [(32%nat, 2^64); (33%nat, 2^31); (34%nat, 64); (35%nat, 16); (36%nat, 2^64); (37%nat, 2^48); (38%nat, 2^48);
       (39%nat, 2^48); (40%nat, 2^57); (41%nat, 2^59); (43%nat, 2^31); (44%nat, 2^32); (45%nat, 2^15)]
      NoRegions [nx; have; bits; ext; hold; S + 112; S + 7164; S + 8; (S + 8) / 2 ^ 3; FA; 0; off; bku; BAD]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x37a4))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    14: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    13: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    5: symF_cut_sok.
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    28: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    27: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    26: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    25: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    24: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    23: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    2: symF_cut_pins.
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    1: symF_cut_sc.
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (unfold BAD; lia).
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDET" G end.
    rewrite ?ide_land_negmask in Hms by lia.
    exists R'. split; [hms Hms|].
    split; [let Q := fresh "Q" in symex_reg HR (20%bv : reg) as Q; rewrite Q, zalu_srl_small by lia; reflexivity|].
    split; [regv HR (19%bv : reg)|]. split; [regv HR (26%bv : reg)|].
    split; [regv HR (27%bv : reg)|].
    fr_done Hfr.
  Qed.
End Tail.
End FXG.

(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LenS1a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5 (g-residue,           ): LEN's slow path, the length code's first level (the twin of
   J6BA/IbA_LenSym1a for inflate;             ), in the footprint form:
   - ials_slow: from LEN's arm +0x2f10 with have < 6 or left < 258 to the slow entry +0x309c;
   - ials_entry_hit / ials_entry_miss: from +0x309c: state->back := 0 (frame 248, behind its shadow check), &lencode
     (frame 192) and &lenbits (frame 176) behind their shadow checks, ra := t2 (S + 8), lencode, lenbits, the entry at
     BITS(lenbits) (t2 = the mask) and its bits byte (shadow-checked); bits >= here.bits goes to here's decode point
     +0x31d4 with t0 = next, t1 = have, a5 = bits; else the pull loop's head +0x3140 with a2 = t0 = next, a5 = t3 =
     bits, t1 = have. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IbA_LenSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import SymSplitF6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(*     (         ,          's InflA_En2a method): symexF's access goals first by the rng fact of the address's own
   base, lia over that fact alone (the engine's path tries every rng fact with lia over the whole context). A shadow_of
   address is rewritten to P / 2 ^ 3 + c first (IbFp6a's form). When nothing fits, symexF_acc's own path runs as before. *)
Local Ltac acc_own :=
  lazymatch goal with
  | |- acc_in ?RNG (zw ?E, ?n) =>
      first
        [ match goal with
          | H : rng RNG ?lo ?len |- _ =>
              first [ constr_eq E lo | lazymatch E with lo + _ => idtac end ];
              eapply (rng_acc_litZ RNG lo len E n); [exact H | reflexivity | clear - H; lia | clear - H; lia]
          end
        | match goal with
          | H : rng RNG (?P / 2 ^ 3 + ?c) ?len |- _ =>
              lazymatch E with P / 2 ^ 3 + _ => idtac | (P + _) / 2 ^ 3 + _ => idtac end;
              eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n);
                [exact H | reflexivity | clear - H; lia | clear - H; Z.div_mod_to_equations; lia]
          end ]
  end.
Local Ltac symexF_acc_hook0 ::=
  first [ lazymatch goal with
          | |- acc_in _ (zw (shadow_of _), _) => rewrite ShadowSym.shadow_of_div; first [ acc_own | symexF_acc_div ]
          end
        | acc_own ].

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
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac idx := rewrite ?ls_idx0_probe, ?ls_idx0_probe' by lia; rewrite ?Z.mod_small by lia.
Local Ltac ls_side TAB :=
  idx;
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_bits _ =>
      apply (ctab_read_bits s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_op _ =>
      apply (ctab_read_op s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (ctab_read_val s6a_segs _ _ _ _ _ _ TAB); lia
  end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; first [reflexivity | idx; f_equal; rewrite ?szwrap32_small, ?szwrap64_small by lia; lia].

(* the code points: the slow entry, the pull loop's head, here's decode point *)
Definition ials_S : Z := (addr! (AddrA.f_inflate + 0x2fe4)).
Definition ials_H : Z := (addr! (AddrA.f_inflate + 0x3088)).
Definition ials_B : Z := (addr! (AddrA.f_inflate + 0x3124)).
Definition ialsS_C : cfg := CFG [] [] [] [ials_S] [].
Definition ialsH_C : cfg := CFG [] [] [] [ials_H] [].
Definition ialsB_C : cfg := CFG [] [] [] [ials_B] [].

(** LEN's arm, have < 6 or left < 258: to the slow entry *)
(*                      , zlib 1.4: LEN tests have, left, then bits (+0x2e64 li a1,7 ; bltu a1,s3: bits > 7 takes
   the slow entry too), so the slow path has a third case and the lemma takes bits (s3) *)
Lemma ials_slow : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (have left bits : Z),
  getr R 27 = zw have -> getr R 29 = zw left -> getr R 19 = zw bits -> 0 <= have < 2 ^ 31 -> 0 <= left < 2 ^ 31 ->
  0 <= bits < 64 -> (have < 6 \/ left < 258 \/ 8 <= bits) ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw (pca_arm LEN)) M s6a_rom) (mkst R' (zw ials_S) M s6a_rom)
    /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R have left bits H24 H30 H19 Hhv Hl Hb Hsl.
  unfold pca_arm, ials_S; cbn [Z.eqb Pos.eqb HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED
                               COPY_ COPY TABLE LENLENS CODELENS LEN_ LEN]. symex_pc_lit.
  destruct (Z_lt_le_dec have 6) as [L6|G6].
  - symF_open s6a_segs ialsS_C 10%nat [true] (@nil (option expr)) [(27, EVar 32%nat); (29, EVar 33%nat)]
      [(32%nat, 6); (33%nat, 2^31)] NoRegions [have; left] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2e54))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IALSA" G end.
    exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
  - destruct (Z_lt_le_dec left 258) as [L2|G2].
    + symF_open s6a_segs ialsS_C 12%nat [false; true] (@nil (option expr)) [(27, EVar 32%nat); (29, EVar 33%nat)]
        [(32%nat, 2^31); (33%nat, 258)] NoRegions [have; left] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2e54))) M s6a_rom) R' HR Hfr Hms.
      6: symF_ob_acc.
      5: symF_ob_sok.
      4: symF_ob_fb.
      3: symF_ob_vb.
      2: symF_ob_pins.
      1: symF_ob_sc.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IALSB" G end.
      exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
    + assert (B8 : 8 <= bits) by lia.
      symF_open s6a_segs ialsS_C 14%nat [false; false; true] (@nil (option expr))
        [(27, EVar 32%nat); (29, EVar 33%nat); (19, EVar 34%nat)]
        [(32%nat, 2^31); (33%nat, 2^31); (34%nat, 64)] NoRegions [have; left; bits] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2e54))) M s6a_rom) R' HR Hfr Hms.
      6: symF_ob_acc.
      5: symF_ob_sok.
      4: symF_ob_fb.
      3: symF_ob_vb.
      2: symF_ob_pins.
      1: symF_ob_sc.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IALSC" G end.
      exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
Qed.

Section Entry.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S A n hold bits lb nx have : Z) (tab : Z -> Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H21 : getr R 26 = zw nx.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis Hlb : 1 <= lb <= 15.
  Hypothesis Hix : BITSv hold lb < n.
  Hypothesis Hnx : 0 <= nx < 2 ^ 63.
  Hypothesis Hhv : 0 <= have < 2 ^ 31.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis DAF : A + 4 * n <= FA \/ FA + 512 <= A.
  Hypothesis DAB : A + 4 * n <= S + 7164 \/ S + 7168 <= A.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmA : LayoutA.amem_rng A (4 * n).
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis ZA : shz0 s6a_segs M A (4 * n).
  Hypothesis C248 : cell s6a_segs M (FA + 240) 8 (S + 7164).
  Hypothesis C192 : cell s6a_segs M (FA + 184) 8 (S + 120).
  Hypothesis C176 : cell s6a_segs M (FA + 176) 8 (S + 136).
  (*            1.4: the entry also loads s7 := frame 216 = &extra (+0x302c), and no longer copies ra := t2 *)
  Hypothesis C216 : cell s6a_segs M (FA + 216) 8 (S + 116).
  Hypothesis C104 : cell s6a_segs M (S + 120) 8 A.
  Hypothesis C120 : cell s6a_segs M (S + 136) 4 lb.
  Hypothesis TAB : cells s6a_segs M A 4 4 n tab.
  Hypothesis WB : forall x : word, S + 7164 <= bv_unsigned x < S + 7168 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis RA : rng RNG A (4 * n).
  Hypothesis RAsh : rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

  Local Ltac pre :=
    pose proof (BITSv_bound hold lb ltac:(lia)) as Bi;
    pose proof (code_bits_range (tab (BITSv hold lb))) as Rb;
    pose proof (shz0_cell s6a_segs M S 7176 (S + 7164) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as ShBk;
    pose proof (shz0_cell s6a_segs M S 7176 (S + 120) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh104;
    pose proof (shz0_cell s6a_segs M S 7176 (S + 136) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh120;
    assert (BBk : 0 <= (S + 7164) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B104 : 0 <= (S + 120) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B120 : 0 <= (S + 136) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    unfold SHB in H25;
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF; hide DAF; hide DAB;
    unfold ials_S; symex_pc_lit.

  Definition ials_mem : word -> option byte := wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 0).

  (** here.bits <= bits: to here's decode point, t0 = next, t1 = have, a5 = bits *)
  Lemma ials_entry_hit : code_bits (tab (BITSv hold lb)) <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ials_S) M s6a_rom) (mkst R' (zw ials_B) ials_mem s6a_rom)
      /\ getr R' 11 = zw (A + 4 * BITSv hold lb) /\ getr R' 17 = zw (code_bits (tab (BITSv hold lb)))
      /\ getr R' 16 = zw A /\ getr R' 1 = zw (S + 8) /\ getr R' 7 = zw (Z.lxor (zaluw ALU_SLL (-1) lb) (-1))
      /\ getr R' 5 = zw nx /\ getr R' 6 = zw have /\ getr R' 15 = zw bits
      /\ getr R' 14 = zw ((S + 7164) / 2 ^ 3 + 2147450880) /\ getr R' 23 = zw (S + 116)
      /\ (forall q, reg_in q [5; 6; 7; 11; 12; 13; 14; 15; 16; 17; 23]%bv = false -> getr R' q = getr R q).
  Proof using H9 H26 H19 H7 H21 H24 H25 HFA HS HA HAn Hh Hb Hlb Hix Hnx Hhv DSF DAF DAB AmF AmS AmA ZS ZA
              C248 C192 C176 C216 C104 C120 TAB WB Rf Rs Rsh RA RAsh.
    intros Hcb. pre. unfold ials_B, ials_mem.
    symF_open s6a_segs ialsB_C 40%nat [true; true; true; true; true]
      [RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (ELit 0);
       RVal (EVar 41%nat); RVal (EVar 44%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat)]
      [(9, EVar 32%nat); (20, EVar 33%nat); (19, EVar 34%nat); (1, EVar 35%nat); (26, EVar 36%nat);
       (27, EVar 37%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 64); (35%nat, 2^60); (36%nat, 2^63); (37%nat, 2^31);
       (38%nat, 2^60); (39%nat, 2^60); (40%nat, 2^60); (41%nat, 2^60); (42%nat, 16); (43%nat, 256); (44%nat, 2^60)]
      NoRegions [FA; hold; bits; S + 8; nx; have; S + 7164; S + 120; S + 136; A; lb; code_bits (tab (BITSv hold lb));
                 S + 116]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2fe4))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    (* acc: 12 conjuncts, sum 2.95 s u (round c6h); ranges of 2 from the last *)
    17: symF_go.
    16: symF_go.
    14-15: symF_go.
    12-13: symF_go.
    10-11: symF_go.
    8-9: symF_go.
    6-7: symF_go.
    5: symF_cut_sok.
    (* sok: 10 conjuncts, sum 2.06 s u (round c6h); ranges of 3 from the last *)
    12-14: symF_go.
    9-11: symF_go.
    6-8: symF_go.
    5: symF_go.
    4: symF_ob_fb.
    3: symF_cut_vb.
    (* vb: 26 conjuncts, sum 1.54 s u (round c6h); ranges of 11 from the last *)
    18-28: symF_go.
    7-17: symF_go.
    3-6: symF_go.
    2: symF_ob_pins.
    1: symF_cut_sc.
    (* sc: 23 conjuncts, sum 1.89 s u (round c6h); ranges of 8 from the last *)
    16-23: symF_go.
    8-15: symF_go.
    1-7: symF_go.
    (*     (         ): the sweeps one sentence per goal, last first (was try idx / try sh_rd / try sh_sep / try sh_sep1 / try side / try (ls_side TAB) / try (idx; symexF_acc) / try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end): 9.2 s) *)
    15: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    14: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    13: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    12: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    11: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    10: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    9: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    8: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    7: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    6: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    5: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    4: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    3: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    2: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    1: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IALEH" G end.
    exists R'.
    split; [symex_pc_lit; lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms
                                                          | |- _ => idtac "HMS-IALEH" T; fail end end|].
    split; [regv HR (11%bv : reg)|]. split; [regv HR (17%bv : reg)|]. split; [regv HR (16%bv : reg)|].
    split; [regv HR (1%bv : reg)|]. split; [regv HR (7%bv : reg)|].
    split; [regv HR (5%bv : reg)|]. split; [regv HR (6%bv : reg)|].
    split; [regv HR (15%bv : reg)|]. split; [regv HR (14%bv : reg)|]. split; [regv HR (23%bv : reg)|].
    fr_done Hfr.
  Qed.

  (** bits < here.bits: to the pull loop's head, a2 = t0 = next, a5 = t3 = bits, t1 = have *)
  Lemma ials_entry_miss : bits < code_bits (tab (BITSv hold lb)) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ials_S) M s6a_rom) (mkst R' (zw ials_H) ials_mem s6a_rom)
      /\ getr R' 11 = zw (A + 4 * BITSv hold lb) /\ getr R' 17 = zw (code_bits (tab (BITSv hold lb)))
      /\ getr R' 16 = zw A /\ getr R' 1 = zw (S + 8) /\ getr R' 7 = zw (Z.lxor (zaluw ALU_SLL (-1) lb) (-1))
      /\ getr R' 12 = zw nx /\ getr R' 5 = zw nx /\ getr R' 6 = zw have /\ getr R' 15 = zw bits
      /\ getr R' 28 = zw bits /\ getr R' 14 = zw ((S + 7164) / 2 ^ 3 + 2147450880) /\ getr R' 23 = zw (S + 116)
      /\ (forall q, reg_in q [5; 6; 7; 11; 12; 13; 14; 15; 16; 17; 23; 28]%bv = false -> getr R' q = getr R q).
  Proof using H9 H26 H19 H7 H21 H24 H25 HFA HS HA HAn Hh Hb Hlb Hix Hnx Hhv DSF DAF DAB AmF AmS AmA ZS ZA
              C248 C192 C176 C216 C104 C120 TAB WB Rf Rs Rsh RA RAsh.
    intros Hcb. pre. unfold ials_H, ials_mem.
    symF_open s6a_segs ialsH_C 40%nat [true; true; true; true; false]
      [RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (ELit 0);
       RVal (EVar 41%nat); RVal (EVar 44%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat)]
      [(9, EVar 32%nat); (20, EVar 33%nat); (19, EVar 34%nat); (1, EVar 35%nat); (26, EVar 36%nat);
       (27, EVar 37%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 64); (35%nat, 2^60); (36%nat, 2^63); (37%nat, 2^31);
       (38%nat, 2^60); (39%nat, 2^60); (40%nat, 2^60); (41%nat, 2^60); (42%nat, 16); (43%nat, 256); (44%nat, 2^60)]
      NoRegions [FA; hold; bits; S + 8; nx; have; S + 7164; S + 120; S + 136; A; lb; code_bits (tab (BITSv hold lb));
                 S + 116]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2fe4))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    (* acc: 12 conjuncts, sum 3.00 s u (round c6h); ranges of 2 from the last *)
    17: symF_go.
    16: symF_go.
    14-15: symF_go.
    12-13: symF_go.
    10-11: symF_go.
    8-9: symF_go.
    6-7: symF_go.
    5: symF_cut_sok.
    (* sok: 10 conjuncts, sum 2.21 s u (round c6h); ranges of 3 from the last *)
    12-14: symF_go.
    9-11: symF_go.
    6-8: symF_go.
    5: symF_go.
    4: symF_ob_fb.
    3: symF_cut_vb.
    (* vb: 26 conjuncts, sum 1.53 s u (round c6h); ranges of 11 from the last *)
    18-28: symF_go.
    7-17: symF_go.
    3-6: symF_go.
    2: symF_ob_pins.
    1: symF_cut_sc.
    (* sc: 23 conjuncts, sum 1.92 s u (round c6h); ranges of 8 from the last *)
    16-23: symF_go.
    8-15: symF_go.
    1-7: symF_go.
    (*     (         ): the sweeps one sentence per goal, last first (was try idx / try sh_rd / try sh_sep / try sh_sep1 / try side / try (ls_side TAB) / try (idx; symexF_acc) / try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end): 9.1 s) *)
    15: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    14: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    13: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    12: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    11: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    10: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    9: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    8: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    7: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    6: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    5: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    4: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    3: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    2: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    1: (try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IALEM" G end.
    exists R'.
    split; [symex_pc_lit; lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms
                                                          | |- _ => idtac "HMS-IALEM" T; fail end end|].
    split; [regv HR (11%bv : reg)|]. split; [regv HR (17%bv : reg)|]. split; [regv HR (16%bv : reg)|].
    split; [regv HR (1%bv : reg)|]. split; [regv HR (7%bv : reg)|].
    split; [regv HR (12%bv : reg)|]. split; [regv HR (5%bv : reg)|].
    split; [regv HR (6%bv : reg)|]. split; [regv HR (15%bv : reg)|]. split; [regv HR (28%bv : reg)|].
    split; [regv HR (14%bv : reg)|]. split; [regv HR (23%bv : reg)|].
    fr_done Hfr.
  Qed.
End Entry.
End FXG.

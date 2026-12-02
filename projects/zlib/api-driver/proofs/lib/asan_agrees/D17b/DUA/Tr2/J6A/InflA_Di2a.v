(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Di2a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5's distance half (       ,           ;          ): the DIST arm, machine level, part 2: here's
   decode point +0x3588 (a1 = the entry, a6 = here.bits, a7 = the input pointer, t0 = have, a4 = bits, a5 = distcode),
   the twins of g-residue's InflA_LenS4a / InflA_LenS6a / InflA_LenS7a / InflA_LenS8a for LEN:
   - idterm: here.val (t1) and here.op (a2) behind their shadow checks; op > 15 (not a link) goes through +0x36ac
     (s5 := a7, s8 := t0, a3 := here.bits, a7 := &back, frame 248) to the common tail +0x3730;
   - idlink: op <= 15: t3 = the mask of here.bits + op, the second-level entry at ((hold & t3) >> here.bits) +
     here.val (IbA_LenSym2p.ls_idx2) and its bits byte (shadow-checked), s5 := t5 (left); here.bits + here2.bits <=
     bits goes through +0x36c0 (s3 := a7, s8 := t0, t2 := a4) to the second level's end +0x36cc; else a2 = s3 = a7,
     t2 = t4 = a4, s8 = t0 and the second loop's head +0x361c;
   - idpull2: one turn of the second loop (a2 = s3 = the input pointer, t2 = t4 = bits, s8 = have; the byte's shadow
     byte 0 or a partial granule rechecked at +0x3694), t6 := frame 480; back to the head or to the end;
   - iddry2: have = 0 at the second loop's head: +0x4a50 rebuilds s3 / s5 from the first level's end (t0 / a4 / a7)
     and joins LEN's +0x4a98 (s11 := ret, t5 := left, t4 := S + 24, t2 := ra), to pca_leave;
   - idend2: from +0x36cc here2.val / here2.op behind their shadow checks, t4 / t3 := S + 24 / S + 92, back's shadow
     checked, hold >>= last.bits, a4 = bits - last.bits, back += last.bits (frame 248; its cell holds bku = back mod
     2 ^ 32), t5 := left, s5 := s3; to the common tail +0x3730. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym2p.   (*                  , driver world: the      tree's J6BP text again (J6S/IbA_LenSym2_free is absent there) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Di1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import SymSplitF6a.
(*     (         ): symF_go's access branch without symexF_acc, for access goals the sweep closes *)
Local Ltac symF_untag := lazymatch goal with |- symF_todo _ ?G => change G; cbv beta iota; symex_cbn end.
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
Local Ltac sums_small :=
  repeat match goal with |- context [(?a + ?b) mod 2 ^ 64] => rewrite (Z.mod_small (a + b) (2 ^ 64)) by lia end.
Local Ltac idx2 :=
  sums_small; rewrite ?ls_idx2_probe, ?ls_idx2_pull by lia;
  try match goal with H : zalu ALU_SLL _ _ = _ |- _ => rewrite !H end;
  try match goal with H : ?a + ?b = ?b + ?a |- _ => rewrite !H end;
  unfold ls_idx2 in *; rewrite ?Z.mod_small by lia.
(*     (         ): table reads (an address with ls_idx2 or a `mod 2 ^ 64` sum) normalised by idx2 first, then the
   rng fact of the address's base, the bound by lia without the context's disjunctions (symexF_acc tried every rng
   fact with lia over the whole context: 3-5 s per access goal); else the hook above, else symexF_acc's own path *)
Local Ltac acc_idx :=
  lazymatch goal with
  | |- acc_in _ (zw ?E0, _) =>
      first [ lazymatch E0 with context [ls_idx2] => idtac end
            | lazymatch E0 with context [_ mod 2 ^ 64] => idtac end ];
      idx2;
      lazymatch goal with
      | |- acc_in ?RNG (zw ?E, ?n) =>
          match goal with
          | H : rng RNG ?lo ?len |- _ =>
              lazymatch E with lo + _ => idtac end;
              eapply (rng_acc_litZ RNG lo len E n);
                [ exact H | reflexivity | clear - H; lia
                | first [ clear - H; lia
                        | (repeat match goal with H' : _ \/ _ |- _ => clear H' end); lia ] ]
          end
      end
  end.
Local Ltac symexF_acc_hook0 ::=
  first [ acc_idx
        | lazymatch goal with
          | |- acc_in _ (zw (shadow_of _), _) => rewrite ShadowSym.shadow_of_div; first [ acc_own | symexF_acc_div ]
          end
        | acc_own ].
Local Ltac ls_side TAB :=
  idx2;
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
  symex_reg HR r as Q; rewrite Q;
  first [reflexivity | rewrite ls_mask_reg by lia; reflexivity
        | idx2; f_equal; rewrite ?szwrap32_small, ?szwrap64_small, ?zalu_sll_small by nia; lia].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.
Local Ltac allside TAB :=
  try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc);
  try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).

Definition idi_T : Z := (addr! (AddrA.f_inflate + 0x3670)).    (* the common tail *)
Definition idi_C2 : Z := (addr! (AddrA.f_inflate + 0x360c)).   (* the second level's end *)
Definition idi_H2 : Z := (addr! (AddrA.f_inflate + 0x355c)).   (* the second loop's head *)
Definition idiT_C : cfg := CFG [] [] [] [idi_T] [].
Definition idiL_C : cfg := CFG [] [] [] [idi_C2; idi_H2] [].
Definition idiLv_C : cfg := CFG [] [] [] [pca_leave] [].

(** here's decode point: here = tab i at A + 4 i *)
Section Dec.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S A n i hold bits np have left : Z) (tab : Z -> Z).
  Variable RNG : footprint.
  Hypothesis H11 : getr R 11 = zw (A + 4 * i).
  Hypothesis H16 : getr R 16 = zw (code_bits (tab i)).
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H14 : getr R 14 = zw bits.
  Hypothesis H15 : getr R 15 = zw A.
  Hypothesis H17 : getr R 17 = zw np.
  Hypothesis H5 : getr R 5 = zw have.
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hi : 0 <= i < n.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : code_bits (tab i) <= bits < 64.
  Hypothesis Hnp : 0 <= np <= 2 ^ 47.
  Hypothesis Hhv : 0 <= have < 2 ^ 31.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmA : LayoutA.amem_rng A (4 * n).
  Hypothesis ZA : shz0 s6a_segs M A (4 * n).
  Hypothesis TAB : cells s6a_segs M A 4 4 n tab.
  Hypothesis C248 : cell s6a_segs M (FA + 240) 8 (S + 7164).
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis RA : rng RNG A (4 * n).
  Hypothesis RAsh : rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

  Local Ltac pre :=
    pose proof (code_bits_range (tab i)); pose proof (code_val_range (tab i)); pose proof (code_op_range (tab i));
    unfold SHB in H25; unfold idi_B; symex_pc_lit.

  (** op > 15: not a link, to the common tail *)
  Lemma idterm : 15 < code_op (tab i) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw idi_B) M s6a_rom) (mkst R' (zw idi_T) M s6a_rom)
      /\ getr R' 26 = zw np /\ getr R' 27 = zw have /\ getr R' 13 = zw (code_bits (tab i))
      /\ getr R' 17 = zw (S + 7164) /\ getr R' 6 = zw (code_val (tab i)) /\ getr R' 12 = zw (code_op (tab i))
      /\ (forall q, reg_in q [6; 11; 12; 13; 17; 26; 27]%bv = false -> getr R' q = getr R q).
  Proof using H11 H16 H26 H14 H15 H17 H5 H30 H9 H25 HFA HS HA HAn Hi Hh Hb Hnp Hhv Hl AmF AmA ZA TAB C248 Rf RA RAsh.
    intros Hop. pre. unfold idi_T.
    symF_open s6a_segs idiT_C 40%nat [false; false; true]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat)]
      [(11, EVar 32%nat); (16, EVar 33%nat); (20, EVar 34%nat); (14, EVar 35%nat); (15, EVar 36%nat);
       (17, EVar 37%nat); (5, EVar 38%nat); (29, EVar 39%nat); (9, EVar 40%nat); (21, ELit 2147450880)]
      [(32%nat, 2^48); (33%nat, 64); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^47); (37%nat, 2^48); (38%nat, 2^31);
       (39%nat, 2^31); (40%nat, 2^59); (41%nat, 65536); (42%nat, 256); (43%nat, 2^48)]
      NoRegions [A + 4 * i; code_bits (tab i); hold; bits; A; np; have; left; FA; code_val (tab i);
                 code_op (tab i); S + 7164]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x34c8))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: allside TAB.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDTM" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (26%bv : reg)|]. split; [regv HR (27%bv : reg)|]. split; [regv HR (13%bv : reg)|].
    split; [regv HR (17%bv : reg)|]. split; [regv HR (6%bv : reg)|]. split; [regv HR (12%bv : reg)|].
    fr_done Hfr.
  Qed.

  Hypothesis Hop : 0 <= code_op (tab i) <= 15.
  Hypothesis Hbo : 1 <= code_bits (tab i) + code_op (tab i) <= 15.
  Hypothesis Hix : ls_idx2 (tab i) hold < n.

  (** op <= 15, a link: the second-level entry; to the end when it needs no byte, else the second loop *)
  Lemma idlink : forall hit : bool,
    (if hit then code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) hold)) <= bits
     else bits < code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) hold))) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw idi_B) M s6a_rom)
                 (mkst R' (zw (if hit then idi_C2 else idi_H2)) M s6a_rom)
      /\ getr R' 11 = zw (A + 4 * ls_idx2 (tab i) hold) /\ getr R' 13 = zw (code_bits (tab (ls_idx2 (tab i) hold)))
      /\ getr R' 28 = zw (Z.ones (code_bits (tab i) + code_op (tab i))) /\ getr R' 6 = zw (code_val (tab i))
      /\ getr R' 22 = zw left /\ getr R' 26 = zw np /\ getr R' 27 = zw have /\ getr R' 7 = zw bits
      /\ (hit = false -> getr R' 12 = zw np /\ getr R' 29 = zw bits)
      (*            1.4 (+0x3538 ..): left saved in s6 (mv s6,t4); the mask t3, the bits copies t2 / t4 and val t1
         keep their 1.3.1 registers; next goes to s10, have to s11 *)
      /\ (forall q, reg_in q [6; 7; 11; 12; 13; 22; 26; 27; 28; 29]%bv = false -> getr R' q = getr R q).
  Proof using H11 H16 H26 H14 H15 H17 H5 H30 H9 H25 HFA HS HA HAn Hi Hh Hb Hnp Hhv Hl AmF AmA ZA TAB C248 Rf RA RAsh
              Hop Hbo Hix.
    intros hit Ht. pre.
    pose proof (ls_idx2_nonneg (tab i) hold) as I0.
    pose proof (code_bits_range (tab (ls_idx2 (tab i) hold))) as Rb2.
    unfold idi_C2, idi_H2.
    destruct hit.
    - symF_open s6a_segs idiL_C 43%nat [false; false; false; false; true]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat)]
        [(11, EVar 32%nat); (16, EVar 33%nat); (20, EVar 34%nat); (14, EVar 35%nat); (15, EVar 36%nat);
         (17, EVar 37%nat); (5, EVar 38%nat); (29, EVar 39%nat); (9, EVar 40%nat); (21, ELit 2147450880)]
        [(32%nat, 2^48); (33%nat, 16); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^47); (37%nat, 2^48); (38%nat, 2^31);
         (39%nat, 2^31); (40%nat, 2^59); (41%nat, 65536); (42%nat, 16); (43%nat, 256)]
        NoRegions [A + 4 * i; code_bits (tab i); hold; bits; A; np; have; left; FA; code_val (tab i);
                   code_op (tab i); code_bits (tab (ls_idx2 (tab i) hold))]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x34c8))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      (* acc: 6 conjuncts, sum 1.78 s u (round c6g); ranges of 2 from the last *)
      10-11: symF_go.
      8-9: symF_go.
      6-7: symF_go.
      5: symF_ob_sok.
      4: symF_ob_fb.
      3: symF_ob_vb.
      2: symF_ob_pins.
      1: symF_ob_sc.
      (*     (         ): the sweeps one sentence per goal, last first (was allside TAB: 2.5 s) *)
      13: (allside TAB).
      12: (allside TAB).
      11: (allside TAB).
      10: (allside TAB).
      9: (allside TAB).
      8: (allside TAB).
      7: (allside TAB).
      6: (allside TAB).
      5: (allside TAB).
      4: (allside TAB).
      3: (allside TAB).
      2: (allside TAB).
      1: (allside TAB).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDLH" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (11%bv : reg)|]. split; [regv HR (13%bv : reg)|]. split; [regv HR (28%bv : reg)|].
      split; [regv HR (6%bv : reg)|]. split; [regv HR (22%bv : reg)|]. split; [regv HR (26%bv : reg)|].
      split; [regv HR (27%bv : reg)|]. split; [regv HR (7%bv : reg)|].
      split; [intros E; discriminate E|]. fr_done Hfr.
    - symF_open s6a_segs idiL_C 45%nat [false; false; false; false; false]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat)]
        [(11, EVar 32%nat); (16, EVar 33%nat); (20, EVar 34%nat); (14, EVar 35%nat); (15, EVar 36%nat);
         (17, EVar 37%nat); (5, EVar 38%nat); (29, EVar 39%nat); (9, EVar 40%nat); (21, ELit 2147450880)]
        [(32%nat, 2^48); (33%nat, 16); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^47); (37%nat, 2^48); (38%nat, 2^31);
         (39%nat, 2^31); (40%nat, 2^59); (41%nat, 65536); (42%nat, 16); (43%nat, 256)]
        NoRegions [A + 4 * i; code_bits (tab i); hold; bits; A; np; have; left; FA; code_val (tab i);
                   code_op (tab i); code_bits (tab (ls_idx2 (tab i) hold))]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x34c8))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      (* acc: 6 conjuncts, sum 1.79 s u (round c6g); ranges of 2 from the last *)
      10-11: symF_go.
      8-9: symF_go.
      6-7: symF_go.
      5: symF_ob_sok.
      4: symF_ob_fb.
      3: symF_ob_vb.
      2: symF_ob_pins.
      1: symF_ob_sc.
      (*     (         ): the sweeps one sentence per goal, last first (was allside TAB: 2.5 s) *)
      13: (allside TAB).
      12: (allside TAB).
      11: (allside TAB).
      10: (allside TAB).
      9: (allside TAB).
      8: (allside TAB).
      7: (allside TAB).
      6: (allside TAB).
      5: (allside TAB).
      4: (allside TAB).
      3: (allside TAB).
      2: (allside TAB).
      1: (allside TAB).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDLM" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (11%bv : reg)|]. split; [regv HR (13%bv : reg)|]. split; [regv HR (28%bv : reg)|].
      split; [regv HR (6%bv : reg)|]. split; [regv HR (22%bv : reg)|]. split; [regv HR (26%bv : reg)|].
      split; [regv HR (27%bv : reg)|]. split; [regv HR (7%bv : reg)|].
      split; [intros _; split; [regv HR (12%bv : reg) | regv HR (29%bv : reg)]|]. fr_done Hfr.
  Qed.
End Dec.

(** one turn of the second loop: the byte at np (an input range [P, P + L) with shz shadow), have <> 0 *)
Section Pull2.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S A n i hold bits have np byte P L : Z) (tab : Z -> Z).
  Variable RNG : footprint.
  (*            1.4 (+0x355c ..): the input pointer is s10 (1.3.1 s3), the bits copies t2 / t4, the mask t3, as at
     1.3.1; each turn reloads t6 := frame 464 = S + 108 (1.3.1: t6 := 480 = S + 56) *)
  Hypothesis H12 : getr R 12 = zw np.
  Hypothesis H19 : getr R 26 = zw np.
  Hypothesis H7 : getr R 7 = zw bits.
  Hypothesis H29 : getr R 29 = zw bits.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H28 : getr R 28 = zw (Z.ones (code_bits (tab i) + code_op (tab i))).
  Hypothesis H16 : getr R 16 = zw (code_bits (tab i)).
  Hypothesis H6 : getr R 6 = zw (code_val (tab i)).
  Hypothesis H15 : getr R 15 = zw A.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hop : 0 <= code_op (tab i) <= 15.
  Hypothesis Hbo : 1 <= code_bits (tab i) + code_op (tab i) <= 15.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits <= 40.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hby : 0 <= byte < 256.
  Hypothesis Hix : ls_idx2 (tab i) (hold + byte * 2 ^ bits) < n.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= np < P + L.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmA : LayoutA.amem_rng A (4 * n).
  Hypothesis ZA : shz0 s6a_segs M A (4 * n).
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cby : cell s6a_segs M np 1 byte.
  Hypothesis TAB : cells s6a_segs M A 4 4 n tab.
  Hypothesis C480 : cell s6a_segs M (FA + 464) 8 (S + 108).
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis RA : rng RNG A (4 * n).
  Hypothesis RAsh : rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).
  Hypothesis Rp : rng RNG P L.
  Hypothesis Rpsh : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre :=
    pose proof (code_bits_range (tab i)); pose proof (code_val_range (tab i)); pose proof (code_op_range (tab i));
    pose proof (ls_idx2_nonneg (tab i) (hold + byte * 2 ^ bits)) as I0;
    pose proof (ls_ones_range15 (code_bits (tab i) + code_op (tab i)) ltac:(lia)) as O15;
    pose proof (code_bits_range (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits)))) as Rb2;
    assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia);
    assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia);
    assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia);
    assert (Hh2 : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by nia;
    assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia;
    pose proof (shadow_of_range np ltac:(lia)) as Rx; rewrite shadow_of_div in Rx;
    unfold SHB in H25, Rx;
    unfold idi_H2; symex_pc_lit.

  (*     (         ): p2_run as p2_open = SymSplitF6a's symF_open (same arguments, the four names passed in); the call
     sites run the six assertions one sentence each, branch 2 first (was one sentence with both walks, 17-23 s) *)
  Local Ltac p2_open brs rds k R' HR Hfr Hms :=
    symF_open s6a_segs idiL_C 60%nat brs rds
      [(12, EVar 32%nat); (26, EVar 32%nat); (7, EVar 33%nat); (29, EVar 33%nat); (27, EVar 34%nat);
       (20, EVar 35%nat); (28, EVar 36%nat); (16, EVar 37%nat); (6, EVar 38%nat); (15, EVar 39%nat);
       (9, EVar 40%nat); (21, ELit 2147450880)]
      [(32%nat, 2^47); (33%nat, 41); (34%nat, 2^31); (35%nat, 2^40); (36%nat, 2^15); (37%nat, 16);
       (38%nat, 65536); (39%nat, 2^47); (40%nat, 2^59); (41%nat, 8); (42%nat, 256); (43%nat, 256); (44%nat, 2^48)]
      NoRegions [np; bits; have; hold; Z.ones (code_bits (tab i) + code_op (tab i)); code_bits (tab i);
                 code_val (tab i); A; FA; k; byte; code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits))); S + 108]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x355c))) M s6a_rom) R' HR Hfr Hms.

  Local Ltac post HR Hfr :=
    split; [regv HR (20%bv : reg)|]; split; [regv HR (26%bv : reg)|]; split; [regv HR (12%bv : reg)|];
    split; [regv HR (7%bv : reg)|]; split; [regv HR (29%bv : reg)|]; split; [regv HR (27%bv : reg)|];
    split; [regv HR (11%bv : reg)|]; split; [regv HR (13%bv : reg)|]; split; [regv HR (30%bv : reg)|];
    split; [regv HR (31%bv : reg)|]; fr_done Hfr.

  Lemma idpull2 : forall hit : bool,
    (if hit then code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits))) <= bits + 8
     else bits + 8 < code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits)))) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw idi_H2) M s6a_rom)
                  (mkst R' (zw (if hit then idi_C2 else idi_H2)) M s6a_rom)
      /\ getr R' 20 = zw (hold + byte * 2 ^ bits) /\ getr R' 26 = zw (np + 1) /\ getr R' 12 = zw (np + 1)
      /\ getr R' 7 = zw (bits + 8) /\ getr R' 29 = zw (bits + 8) /\ getr R' 27 = zw (have - 1)
      /\ getr R' 11 = zw (A + 4 * ls_idx2 (tab i) (hold + byte * 2 ^ bits))
      /\ getr R' 13 = zw (code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits))))
      /\ getr R' 30 = zw (code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits))))
      /\ getr R' 31 = zw (S + 108)
      /\ (forall q, reg_in q [7; 11; 12; 13; 20; 26; 27; 29; 30; 31]%bv = false -> getr R' q = getr R q).
  Proof using H12 H19 H7 H29 H24 H26 H28 H16 H6 H15 H9 H25 HFA HS HA HAn Hop Hbo Hh Hb Hhv Hby Hix HP HL HPL Hx
              AmF AmA ZA Zp Cby TAB C480 Rf RA RAsh Rp Rpsh.
    intros hit Ht. pre. unfold idi_C2.
    destruct (sh_byte s6a_segs M P L np Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - destruct hit.
      2: p2_open [true; false; false; true]
            [RVal (ELit 0); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 44%nat)] 0 R' HR Hfr Hms.
      7: symF_cut_acc.
      (* acc: 5 conjuncts, sum 4.82 s u (round c6g); ranges of 1 from the last *)
      11: symF_go.
      10: symF_untag.
      9: symF_go.
      8: symF_go.
      7: symF_go.
      6: symF_cut_sok.
      (* sok: 5 conjuncts, sum 2.05 s u (round c6g); ranges of 1 from the last *)
      10: symF_go.
      9: symF_go.
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_ob_fb.
      4: symF_ob_vb.
      3: symF_ob_pins.
      2: symF_ob_sc.
      1: p2_open [true; false; false; false]
            [RVal (ELit 0); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 44%nat)] 0 R' HR Hfr Hms.
      6: symF_cut_acc.
      (* acc: 5 conjuncts, sum 4.72 s u (round c6g); ranges of 1 from the last *)
      10: symF_go.
      9: symF_untag.
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_cut_sok.
      (* sok: 5 conjuncts, sum 2.02 s u (round c6g); ranges of 1 from the last *)
      9: symF_go.
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_go.
      4: symF_ob_fb.
      3: symF_ob_vb.
      2: symF_ob_pins.
      1: symF_ob_sc.
      (*     (         ): the sweeps one sentence per goal, last first (was try exact Rk / allside TAB: 9.4 s) *)
      14: (try exact Rk; allside TAB).
      13: (try exact Rk; allside TAB).
      12: (try exact Rk; allside TAB).
      11: (try exact Rk; allside TAB).
      10: (try exact Rk; allside TAB).
      9: (try exact Rk; allside TAB).
      8: (try exact Rk; allside TAB).
      7: (try exact Rk; allside TAB).
      6: (try exact Rk; allside TAB).
      5: (try exact Rk; allside TAB).
      4: (try exact Rk; allside TAB).
      3: (try exact Rk; allside TAB).
      2: (try exact Rk; allside TAB).
      1: (try exact Rk; allside TAB).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDP20" G end.
      all: exists R'; split; [hms Hms|]; post HR Hfr.
    - pose proof (addr_slow1 np k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      destruct hit.
      2: p2_open [true; true; true; false; true]
            [RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 44%nat)] k R' HR Hfr Hms.
      7: symF_cut_acc.
      (* acc: 5 conjuncts, sum 6.62 s u (round c6g); ranges of 1 from the last *)
      11: symF_go.
      10: symF_untag.
      9: symF_go.
      8: symF_go.
      7: symF_go.
      6: symF_cut_sok.
      (* sok: 5 conjuncts, sum 3.02 s u (round c6g); ranges of 1 from the last *)
      10: symF_go.
      9: symF_go.
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_ob_fb.
      4: symF_ob_vb.
      3: symF_ob_pins.
      2: symF_ob_sc.
      1: p2_open [true; true; true; false; false]
            [RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 44%nat)] k R' HR Hfr Hms.
      6: symF_cut_acc.
      (* acc: 5 conjuncts, sum 6.71 s u (round c6g); ranges of 1 from the last *)
      10: symF_go.
      9: symF_untag.
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_cut_sok.
      (* sok: 5 conjuncts, sum 2.91 s u (round c6g); ranges of 1 from the last *)
      9: symF_go.
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_go.
      4: symF_ob_fb.
      3: symF_ob_vb.
      2: symF_ob_pins.
      1: symF_ob_sc.
      (*     (         ): the sweeps one sentence per goal, last first (was try exact Rk / allside TAB: 10.8 s) *)
      14: (try exact Rk; allside TAB).
      13: (try exact Rk; allside TAB).
      12: (try exact Rk; allside TAB).
      11: (try exact Rk; allside TAB).
      10: (try exact Rk; allside TAB).
      9: (try exact Rk; allside TAB).
      8: (try exact Rk; allside TAB).
      7: (try exact Rk; allside TAB).
      6: (try exact Rk; allside TAB).
      5: (try exact Rk; allside TAB).
      4: (try exact Rk; allside TAB).
      3: (try exact Rk; allside TAB).
      2: (try exact Rk; allside TAB).
      1: (try exact Rk; allside TAB).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDP2K" G end.
      all: exists R'; split; [hms Hms|]; post HR Hfr.
  Qed.
End Pull2.

(** have = 0 at the second loop's head: the first level's end in t0 (have) / a4 (bits) / a7 (next) *)
Section Dry2.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP h1 b1 p1 left retu : Z).
  Variable RNG : footprint.
  Hypothesis H24 : getr R 27 = zw 0.
  Hypothesis H5 : getr R 5 = zw h1.
  Hypothesis H14 : getr R 14 = zw b1.
  Hypothesis H17 : getr R 17 = zw p1.
  (*            1.4 (+0x4978 / +0x49e0): left comes back from s6 (mv t4,s6), ra keeps S + 8, and the fix-up reloads
     t5 := frame 448 = shadow_of (S + 8) and t3 := frame 456 = S + 28 *)
  Hypothesis H21 : getr R 22 = zw left.
  Hypothesis H1 : getr R 1 = zw (S + 8).
  Hypothesis C448 : cell s6a_segs M (FA + 448) 8 (shadow_of (S + 8)).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis Hh1 : 0 <= h1 < 2 ^ 31.
  Hypothesis Hb1 : 0 <= b1 < 64.
  Hypothesis Hp1 : 0 <= p1 /\ p1 + h1 <= 2 ^ 47.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis Hret : 0 <= retu < 2 ^ 64.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis C296 : cell s6a_segs M (FA + 288) 8 retu.
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880).
  Hypothesis C440 : cell s6a_segs M (FA + 456) 8 (S + 28).
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Lemma iddry2 :
    exists R', mstepsF s6a_segs RNG (mkst R (zw idi_H2) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ getr R' 19 = zw (b1 + 8 * h1) /\ getr R' 26 = zw (p1 + h1) /\ getr R' 23 = zw retu
      /\ getr R' 29 = zw left /\ getr R' 28 = zw (S + 28) /\ getr R' 1 = zw (S + 8)
      /\ getr R' 30 = zw (shadow_of (S + 8))
      /\ (forall q, reg_in q [5; 11; 19; 23; 26; 28; 29; 30]%bv = false -> getr R' q = getr R q).
  Proof using H24 H5 H14 H17 H21 H1 C448 H9 HFA HS HZ Hh1 Hb1 Hp1 Hl Hret AmF AmZ ZZ C296 C368 C440 Rf Rz Rzsh.
    assert (B24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    pose proof (shadow_of_range (S + 8) ltac:(lia)) as RS8. unfold SHB in RS8.
    unfold idi_H2, pca_leave. symex_pc_lit.
    symF_open s6a_segs idiLv_C 30%nat [false; true]
      [RVal (EVar 39%nat); RVal (EVar 42%nat); RVal (EVar 40%nat); RVal (EAdd (EVar 41%nat) (ELit 2147450880));
       RVal (ELit 0)]
      [(27, ELit 0); (5, EVar 32%nat); (14, EVar 33%nat); (17, EVar 34%nat); (22, EVar 35%nat); (1, EVar 36%nat);
       (9, EVar 37%nat)]
      [(32%nat, 2^31); (33%nat, 64); (34%nat, 2^48); (35%nat, 2^31); (36%nat, 2^48); (37%nat, 2^59);
       (38%nat, 1); (39%nat, 2^64); (40%nat, 2^48); (41%nat, 2^57); (42%nat, 2^60)]
      NoRegions [h1; b1; p1; left; S + 8; FA; 0; retu; S + 28; (ZP + 24) / 2 ^ 3; shadow_of (S + 8)] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x355c))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: try sh_rd.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDD2" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (19%bv : reg)|]. split; [regv HR (26%bv : reg)|]. split; [regv HR (23%bv : reg)|].
    split; [regv HR (29%bv : reg)|]. split; [regv HR (28%bv : reg)|]. split; [regv HR (1%bv : reg)|].
    split; [regv HR (30%bv : reg)|].
    fr_done Hfr.
  Qed.
End Dry2.

(** the second level's end: here2 = tab j at A + 4 j, last.bits hb in a6, bits in t2, the input pointer in s3 *)
Section End2.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S A n j hb hold bits np have left bku : Z)
    (tab : Z -> Z).
  Variable RNG : footprint.
  (*            1.4 (+0x360c .. +0x3670): bits in t2, np in s10, left in s6, t6 = S + 108 kept; the end reloads
     t4 := s6 (left), t3 := 456 (S + 28), t5 := 448 (shadow_of (S + 8)) and t2 := 480 (S + 56) *)
  Hypothesis H11 : getr R 11 = zw (A + 4 * j).
  Hypothesis H16 : getr R 16 = zw hb.
  Hypothesis H7 : getr R 7 = zw bits.
  Hypothesis H19 : getr R 26 = zw np.
  Hypothesis H21 : getr R 22 = zw left.
  Hypothesis H31 : getr R 31 = zw (S + 108).
  Hypothesis C448 : cell s6a_segs M (FA + 448) 8 (shadow_of (S + 8)).
  Hypothesis C480 : cell s6a_segs M (FA + 480) 8 (S + 56).
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hj : 0 <= j < n.
  Hypothesis Hhb : 0 <= hb <= bits /\ bits < 64.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hnp : 0 <= np <= 2 ^ 47.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis Hbk : 0 <= bku < 2 ^ 32.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmA : LayoutA.amem_rng A (4 * n).
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis ZA : shz0 s6a_segs M A (4 * n).
  Hypothesis TAB : cells s6a_segs M A 4 4 n tab.
  Hypothesis C440 : cell s6a_segs M (FA + 456) 8 (S + 28).
  Hypothesis C472 : cell s6a_segs M (FA + 464) 8 (S + 108).
  Hypothesis C248 : cell s6a_segs M (FA + 240) 8 (S + 7164).
  Hypothesis CBK : cell s6a_segs M (S + 7164) 4 bku.
  Hypothesis WBK : forall x : word, S + 7164 <= bv_unsigned x < S + 7168 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis RA : rng RNG A (4 * n).
  Hypothesis RAsh : rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

  Definition idend2_mem : word -> option BvBase.byte :=
    wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 (szwrap 32 bku + hb)).

  Lemma idend2 :
    exists R', mstepsF s6a_segs RNG (mkst R (zw idi_C2) M s6a_rom) (mkst R' (zw idi_T) idend2_mem s6a_rom)
      /\ getr R' 6 = zw (code_val (tab j)) /\ getr R' 28 = zw (S + 28) /\ getr R' 31 = zw (S + 108)
      /\ getr R' 17 = zw (S + 7164) /\ getr R' 12 = zw (code_op (tab j)) /\ getr R' 20 = zw (hold / 2 ^ hb)
      /\ getr R' 14 = zw (bits - hb) /\ getr R' 29 = zw left /\ getr R' 26 = zw np
      /\ getr R' 30 = zw (shadow_of (S + 8)) /\ getr R' 7 = zw (S + 56)
      /\ (forall q, reg_in q [6; 7; 11; 12; 14; 17; 20; 28; 29; 30]%bv = false -> getr R' q = getr R q).
  Proof using H11 H16 H7 H19 H21 H31 C448 C480 H26 H9 H25 HFA HS HA HAn Hj Hhb Hh Hnp Hl Hbk DSF AmF AmS AmA ZS ZA
              TAB C440 C472 C248 CBK WBK Rf Rs Rsh RA RAsh.
    pose proof (code_val_range (tab j)). pose proof (code_op_range (tab j)).
    assert (BB : 0 <= (S + 7164) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    pose proof (shadow_of_range (S + 8) ltac:(lia)) as RS8. unfold SHB in RS8.
    unfold SHB in H25.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold idi_C2, idi_T, idend2_mem. symex_pc_lit.
    symF_open s6a_segs idiT_C 40%nat [false; false; false]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 44%nat);
       RVal (ELit 0); RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat)]
      [(11, EVar 32%nat); (16, EVar 33%nat); (7, EVar 34%nat); (26, EVar 35%nat); (22, EVar 36%nat);
       (20, EVar 37%nat); (9, EVar 38%nat); (31, EVar 43%nat); (21, ELit 2147450880)]
      [(32%nat, 2^48); (33%nat, 64); (34%nat, 64); (35%nat, 2^48); (36%nat, 2^31); (37%nat, 2^64); (38%nat, 2^59);
       (41%nat, 65536); (42%nat, 2^48); (43%nat, 2^48); (44%nat, 2^48); (45%nat, 256); (46%nat, 2^32);
       (47%nat, 2^60); (48%nat, 2^48)]
      NoRegions [A + 4 * j; hb; bits; np; left; hold; FA; 0; 0; code_val (tab j); S + 28; S + 108; S + 7164;
                 code_op (tab j); bku; shadow_of (S + 8); S + 56]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x360c))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_cut_vb.
    (* vb: 30 conjuncts, sum 1.57 s u (round c6g); ranges of 13 from the last *)
    20-32: symF_go.
    7-19: symF_go.
    3-6: symF_go.
    2: symF_ob_pins.
    1: symF_ob_sc.
    (*     (         ): the sweeps one sentence per goal, last first (was allside TAB: 2.1 s) *)
    9: (allside TAB).
    8: (allside TAB).
    7: (allside TAB).
    6: (allside TAB).
    5: (allside TAB).
    4: (allside TAB).
    3: (allside TAB).
    2: (allside TAB).
    1: (allside TAB).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDE2" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (6%bv : reg)|]. split; [regv HR (28%bv : reg)|]. split; [regv HR (31%bv : reg)|].
    split; [regv HR (17%bv : reg)|]. split; [regv HR (12%bv : reg)|].
    split; [let Q := fresh "Q" in symex_reg HR (20%bv : reg) as Q; rewrite Q, zalu_srl_small by lia; reflexivity|].
    split; [regv HR (14%bv : reg)|]. split; [regv HR (29%bv : reg)|]. split; [regv HR (26%bv : reg)|].
    split; [regv HR (30%bv : reg)|]. split; [regv HR (7%bv : reg)|].
    fr_done Hfr.
  Qed.
End End2.
End FXG.

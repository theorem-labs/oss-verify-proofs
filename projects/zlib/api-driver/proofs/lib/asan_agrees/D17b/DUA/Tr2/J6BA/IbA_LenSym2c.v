(*            (shared C5               , rules               ):                                 ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ZIB_A, arm group LEN (g-residue,           ): LEN's slow path on the dsl ASan image, the second level's hit (the ASan
   twin of                  's ls_end2), in the footprint form: from ls_B2 (+0x1914; a0 = the second-level entry, a2 =
   its bits, s6 = the link's bits) here.val / here.op read behind their shadow checks, s4 = S + 144 (frame 360),
   hold >>= last.bits, bits -= last.bits; then IbA_LenSym2a's common tail (+0x194c): frame 344 = the shadow of &length,
   s6 = left, hold >>= here.bits, bits -= here.bits, length = here.val; to the op dispatch ls_E (+0x1974). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IbA_LenSp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_DistPre. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenSym1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenSym2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenSym2b.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* A08 speed kit step 6 (            ): lia over Z arithmetic only, the full lia as fallback. is_arithD / keep_arithD =
              's is_arithZ / keep_arith (                     ) plus the \/ case. *)
Local Ltac is_arithD T :=
  lazymatch T with
  | ?A /\ ?B => is_arithD A; is_arithD B
  | ?A \/ ?B => is_arithD A; is_arithD B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arithD :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithD T then fail else clear H
         end.
Local Ltac lia_k := first [ (keep_arithD; lia) | lia ].
(*             (    , proof only): keep only the Z-arithmetic facts before a whole-context Z.div_mod_to_equations
   (w55 Ltac profile: 72 percent of InitBlk6a's run-320 sentence was that tactic generalizing every division in the
   context). The 11-15 tactics stay as the fallback of each first [..]. *)
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* A08 speed kit step 6: D6A/ShadowSym.v's sh_rd / sh_sep word for word, `lia` -> `lia_k` (text-local). *)
Local Ltac sh_rd ::=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw (?x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      first [ match goal with
              | H : shz0 segs m ?P ?len |- _ => apply (sh0_rd segs m P len x H); lia_k
              end
            | match goal with
              | H : StackA.stk_shz0 segs m ?sp ?STK |- _ => apply (stk0_rd segs m sp STK x H); lia_k
              end ]
  end.
Local Ltac sh_sep ::=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : LayoutA.amem_rng ?a ?n, Hb : LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub a n b' m' x b c Ha Hb); lia_k
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub' a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : LayoutA.amem_rng ?a ?n, Hb : LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub' a n b' m' x b c Ha Hb); lia_k
              end ]
  end.
(* A08 speed kit v1 (            , shared with         ): TEXT-LOCAL symexF access-goal fast path, word for word the
   replay-free         IbA_Cl1a.v hooks (its l.41-83). Profile of IbA_DistSym2a.ds_link (round p6): symexF_acc 60% of the
   sentence (250 calls, every rng fact tried with lia). The hooks try only the rng fact whose base occurs in the address. *)
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (shadow_of _), _) => rewrite ShadowSym.shadow_of_div; symexF_acc_div
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [zaluw] => idtac
      | ?X / 2 ^ 3 + ?c =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                  lazymatch X with context [P] => idtac end;
                  apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n (Z.of_nat n));
                    [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
              end
          end
      | _ =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG ?lo ?len |- _ =>
                  lazymatch E with context [lo] => idtac end;
                  apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
              end
          end
      end
  end.
Local Ltac symexF_acc_hook ::=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?X / 2 ^ 3 + ?c), ?n) =>
      match goal with
      | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
          apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len (X / 2 ^ 3 + c) n (Z.of_nat n));
            [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  | |- acc_in ?RNG (zw ?E, ?n) =>
      match goal with
      | H : rng RNG ?lo ?len |- _ => apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
      end
  end.
(*      (           's              block, copied word for word by             's A08 kit): text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six side assertions are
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

Local Ltac lia_hd :=
  first [ lia_k
        | match goal with H : lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia_k end
        | match goal with H1 : lhd ?P1, H2 : lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia_k end ].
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
Local Ltac ls_side TAB :=
  rewrite ?Z.mod_small by lia;
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_op _ =>
      apply (ctab_read_op s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (ctab_read_val s6a_segs _ _ _ _ _ _ TAB); lia
  end.
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.


(* zlib 1.4 (unit-d           , read off                                 ; path FFF by                     ): from
   ls_B2 (+ 0x18d0; a0 = the second-level entry, a2 = its bits, s8 = the link's bits) the shadow bytes of entry + 2 and
   entry, s10 = here.val, s3 = left (frame 392), a0 = here.op, hold >>= last.bits, bits -= last.bits; then IbA_LenSym2a's
   tail + 0x1908 (s4 = &length's shadow byte from frame 240, hold >>= here.bits, bits -= here.bits, length = here.val)
   to the op dispatch ls_E = + 0x1928. No S + 144 reload at 1.4 *)
Section AtB2.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S A n j lb1 hold bits left : Z) (tab : Z -> Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H10 : getr R 10 = zw (A + 4 * j).
  Hypothesis H12 : getr R 12 = zw (code_bits (tab j)).
  Hypothesis H22 : getr R 24 = zw lb1.
  Hypothesis H26 : getr R 27 = zw hold.
  Hypothesis H18 : getr R 18 = zw bits.
  Hypothesis H24 : getr R 25 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hj : 0 <= j < n.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hlb1 : 0 <= lb1.
  Hypothesis Hb : lb1 + code_bits (tab j) <= bits < 64.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 472 <= S.
  Hypothesis DAF : A + 4 * n <= FA \/ FA + 472 <= A.
  Hypothesis AmF : LayoutA.amem_rng FA 472.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmA : LayoutA.amem_rng A (4 * n).
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis ZA : shz0 s6a_segs M A (4 * n).
  Hypothesis TAB : cells s6a_segs M A 4 4 n tab.
  Hypothesis C176 : cell s6a_segs M (FA + 240) 8 (Z.shiftr (S + 108) 3).
  Hypothesis C400 : cell s6a_segs M (FA + 392) 8 left.
  Hypothesis C416 : cell s6a_segs M (FA + 416) 8 (S + 108).
  Hypothesis W92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None.
  Hypothesis Rf : rng RNG FA 472.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis RA : rng RNG A (4 * n).
  Hypothesis RAsh : rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

  (** to the op dispatch: drop the link's bits and here's, length = here.val; a0 = op, s10 = val, s3 = left,
      s4 = &length's shadow byte (zlib 1.4) *)
  Lemma ls_end2 :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ls_B2) M s6a_rom) (mkst R' (zw OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IbA_DistPre.ls_E) (lt_mem M S j tab) s6a_rom)
      /\ getr R' 27 = zw (hold / 2 ^ lb1 / 2 ^ code_bits (tab j)) /\ getr R' 18 = zw (bits - lb1 - code_bits (tab j))
      /\ getr R' 26 = zw (code_val (tab j)) /\ getr R' 10 = zw (code_op (tab j)) /\ getr R' 19 = zw left
      /\ getr R' 20 = zw ((S + 108) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [10; 11; 13; 18; 19; 20; 26; 27]%bv = false -> getr R' q = getr R q).
  Proof using H9 H10 H12 H22 H26 H18 H24 HFA HS HA HAn Hj Hh Hlb1 Hb Hl DSF DAF AmF AmS AmA ZS ZA TAB C176 C400
              C416 W92 Rf Rs Rsh RA RAsh.
    pose proof (code_bits_range (tab j)). pose proof (code_val_range (tab j)). pose proof (code_op_range (tab j)).
    assert (B92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (C176' : cell s6a_segs M (FA + 240) 8 ((S + 108) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact C176).
    assert (Hh1 : 0 <= hold / 2 ^ lb1 < 2 ^ 64).
    { split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]|].
      apply (Z.le_lt_trans _ hold); [apply Z.div_le_upper_bound; [apply Z.pow_pos_nonneg; lia|] | lia].
      pose proof (Z.pow_pos_nonneg 2 lb1 ltac:(lia) ltac:(lia)). nia. }
    unfold SHB in H24.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF; hide DAF.
    unfold ls_B2, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IbA_DistPre.ls_E, lt_mem. symex_pc_lit.
    symexF_open s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IbA_DistPre.lsE_C 30%nat [false; false; false]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat);
       RVal (ELit 0); RVal (EVar 42%nat)]
      [(9, EVar 32%nat); (10, EVar 33%nat); (24, EVar 34%nat); (12, EVar 35%nat); (27, EVar 36%nat);
       (18, EVar 37%nat); (25, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 64); (35%nat, 64); (36%nat, 2^64); (37%nat, 64); (38%nat, 65536);
       (39%nat, 2^31); (40%nat, 256); (41%nat, 2^57); (42%nat, 2^60)]
      NoRegions [FA; A + 4 * j; lb1; code_bits (tab j); hold; bits; code_val (tab j); left; code_op (tab j);
                 (S + 108) / 2 ^ 3; S + 108]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x18d0))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (ls_side TAB).
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ] end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LE2" G end.
    exists R'. split; [hms Hms|].
    split; [symex_reg HR (27%bv : reg) as Q; rewrite Q; f_equal;
            rewrite (zalu_srl_small hold lb1) by lia; rewrite zalu_srl_small by lia; reflexivity|].
    split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (26%bv : reg) as Q; rewrite Q; reflexivity|].
    split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; reflexivity|].
    split; [symex_reg HR (19%bv : reg) as Q; rewrite Q; reflexivity|].
    split; [symex_reg HR (20%bv : reg) as Q; rewrite Q; first [reflexivity | f_equal; lia]|].
    fr_done Hfr.
  Qed.
End AtB2.
End FXG.

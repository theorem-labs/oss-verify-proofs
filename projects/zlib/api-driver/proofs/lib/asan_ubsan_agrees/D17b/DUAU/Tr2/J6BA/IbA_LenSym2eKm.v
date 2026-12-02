(* inflateBack, length code, second-level table: from the second-level entry, one input byte is pulled into the bit
   buffer and the second-level index is looked up again; the run ends at the hit exit (the code fits the bits now held) or
   the miss exit. The walk lemmas cover the byte's shadow value 0 and a partial granule, each with the hit and the miss. *)



 
 
(* ZIB_A, arm group LEN (g-residue,           ): LEN's slow path on the dsl ASan image, one trip of the second level's
   loop with input left (the ASan twin of                  's ls_pull2_hit / ls_pull2_miss), in the footprint form:
   from ls_P2 one byte off next (next + 1 stored, the byte's shadow checked: 0, or a partial granule the byte lies
   in), hold += byte << bits, lencode reloaded, the second-level entry at ((hold & mask) >> here.bits) + here.val,
   have - 1, bits + 8; the test: bits >= here.bits + here2.bits goes to ls_B2, else back to ls_H2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IbA_LenSp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_LenSym2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenSym1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenSym2b. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenSym2d.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** b2, both image, NEW (image-free): the second-level index after a pull, as the both code holds it in a2 (the
    32-bit sum, before its `sll 2`); the mask is a register (Z.ones) *)
Lemma ls2_y_pull : forall h b bits m k val,
  0 <= bits -> bits + 8 <= 64 -> 0 <= h < 2 ^ bits -> 0 <= b < 256 -> 0 <= m <= 15 -> 0 <= k <= 15 -> 0 <= val < 2 ^ 16 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zaluw ALU_SRL (Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zalu ALU_SLL b bits + h) (Z.ones m)) k + val
  = val + Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (h + b * 2 ^ bits) m) k.
Proof.
  intros h b bits m k val Hb0 Hb64 Hh Hby Hm Hk Hv.
  pose proof (ls_pull_hold_lt h b bits Hh Hb0 Hby) as P.
  assert (P64 : 2 ^ (bits + 8) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia).
  rewrite zalu_sll_small by lia. replace (b * 2 ^ bits + h) with (h + b * 2 ^ bits) by lia.
  set (H := h + b * 2 ^ bits) in *.
  rewrite Z.land_ones by lia. rewrite ls_BITSv_land, Z.land_ones by lia. rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.mod_pos_bound H (2 ^ m) ltac:(apply Z.pow_pos_nonneg; lia)) as B.
  assert (P15 : 2 ^ m <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  rewrite zaluw_srl_small by (cbn in P15 |- *; lia). lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

 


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
Local Ltac divlia := first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (shadow_of _), _) => rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div; symexF_acc_div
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
                    [exact H | reflexivity | lia | divlia]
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
            [exact H | reflexivity | lia | divlia]
      end
  | |- acc_in ?RNG (zw ?E, ?n) =>
      match goal with
      | H : rng RNG ?lo ?len |- _ => apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
      end
  end.
Local Ltac sfo_sc0 := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sfo_pins0 := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_vb0 := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_fb0 := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]).
Local Ltac sfo_sok0 := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac sfo_acc0 := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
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
  first [ lia
        | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P1, H2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac sums_small :=
  repeat match goal with |- context [(?a + ?b) mod 2 ^ 64] => rewrite (Z.mod_small (a + b) (2 ^ 64)) by lia end.
(* b2, both image: the entry's two halfwords (code_val; the low halfword by b3's IbA_Cl1a.cl_read_lo16) *)
Local Ltac ls_side TAB :=
  lazymatch goal with
  | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _) 2 = Some bs /\ bytes_le_to_Z bs = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val _ =>
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.ctab_read_val OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _) 2 = Some bs /\ bytes_le_to_Z bs = _ mod 65536 =>
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl1a.cl_read_lo16 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ _ _ _ _ _ TAB); lia
  end.
(* b2, both image: the UBSan null check of the entry's address: (table <> 0) xor (address = 0) *)
Local Ltac ub_null :=
  lazymatch goal with
  | |- Z.lxor (if _ <? _ then 1 else 0) (if _ <? _ then 1 else 0) <> 0 =>
      rewrite ?Z.mod_small by lia;
      match goal with |- Z.lxor (if ?a <? ?b then 1 else 0) (if ?c <? ?d then 1 else 0) <> 0 =>
        destruct (Z.ltb_spec a b), (Z.ltb_spec c d); vm_compute; lia end
  end.
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.
(* the side goals of one trip, after the index rewrites, in this order *)
Local Ltac trip_side TAB Rk :=
  try exact Rk;
  try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end; sh_rd);
  try sh_rd;
  try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end; sh_sep);
  try sh_sep;
  try sh_sep1;
  try side;
  try (ls_side TAB);
  try symexF_acc;
  try (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl1a.cl_reasm _) by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl1a.cl_bits_of; rewrite ?Z.mod_small by lia; lia);
  try ub_null;
  try (lazymatch goal with |- context [_ / 2 ^ 3] => divlia end).

Section Pull2.
  (* b2, both image: t = the first entry (the link); bits = the hold's bit count (s2), b5 = bits less the link's
     bits (s5) *)
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA NF S A n t hold bits b5 have nx byte P L FN : Z)
            (tab : Z -> Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H17 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32).
  Hypothesis H28 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2.
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis H20 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 120) / 2 ^ 3 + 2147450880).
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis H18 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis H21 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw b5.
  Hypothesis H24 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have.
  Hypothesis H27 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.ones (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t)).
  Hypothesis H26 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t).
  Hypothesis H19 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val t).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HNF : 0 < NF < 2 ^ 47.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hop : 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t <= 15.
  Hypothesis Hbo : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t <= 15.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits <= 40.
  Hypothesis Hb5 : 0 <= b5 <= bits.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hby : 0 <= byte < 256.
  Hypothesis Hix : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 t (hold + byte * 2 ^ bits) < n.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= nx < P + L.
  (* b2, both image: the UBSan check `bgeu next + 1, 2`: next is not null *)
  Hypothesis Hx0 : 0 < nx.
  Hypothesis DPN : P + L <= NF + 32 \/ NF + 40 <= P.
  Hypothesis DNS : NF + 40 <= S \/ S + 7176 <= NF + 32.
  Hypothesis DNA : NF + 40 <= A \/ A + 4 * n <= NF + 32.
  Hypothesis DNF : NF + 40 <= FA \/ FA + 504 <= NF + 32.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA FN.
  Hypothesis HFN : 504 <= FN.
  Hypothesis AmN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng NF 64.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng A (4 * n).
  Hypothesis AmP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng P L.
  Hypothesis ZS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis ZA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M A (4 * n).
  Hypothesis Zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M P L.
  Hypothesis Cnx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (NF + 32) 8 nx.
  Hypothesis Cby : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M nx 1 byte.
  Hypothesis C464 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 464) 8 (S + 120).
  Hypothesis C104 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 120) 8 A.
  Hypothesis TAB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M A 4 4 n tab.
  (* b2, both image: the entry is read as two halfwords and put together again: the entries' range *)
  Hypothesis TABr : forall i, 0 <= i < n -> 0 <= tab i < 2 ^ 32.
  Hypothesis WN : forall x : word, NF + 32 <= bv_unsigned x < NF + 40 -> M x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504.
  Hypothesis Rs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis RA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG A (4 * n).
  Hypothesis RAsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).
  Hypothesis Rn : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (NF + 32) 8.
  Hypothesis Rp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P L.
  Hypothesis Rpsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

   
  Local Ltac preA :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_bits_range t) as Rcb; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_val_range t) as Rcv; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_op_range t) as Rco;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenSym2b.ls2_range t (hold + byte * 2 ^ bits) Hbo) as I17;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_ones_range15 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t) ltac:(lia)) as O15;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_bits_range (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 t (hold + byte * 2 ^ bits)))) as Rb2;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_val_range (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 t (hold + byte * 2 ^ bits)))) as Rv2;
    pose proof (TABr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 t (hold + byte * 2 ^ bits)) ltac:(lia)) as Ce2;
    pose proof (Z.mod_pos_bound (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 t (hold + byte * 2 ^ bits))) 65536 ltac:(lia)) as Rl2;
    assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia);
    assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
   
  Local Ltac preB :=
    assert (Bb : 0 <= byte * 2 ^ bits <= 255 * 2 ^ 40)
      by (split; [apply Z.mul_nonneg_nonneg; lia | apply Z.mul_le_mono_nonneg; lia]);
    assert (Sll : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.zalu_sll_small; lia);
    assert (Hh2 : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by lia;
    assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  Local Ltac preB2 :=
    assert (Ey : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zaluw ALU_SRL (Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zalu ALU_SLL byte bits + hold) (Z.ones (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t)
                 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val t = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 t (hold + byte * 2 ^ bits)) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2; apply ls2_y_pull; lia).
  Local Ltac preB3 :=
    assert (B104 : 0 <= (S + 120) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  Local Ltac preC :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range nx ltac:(lia)) as Rx; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in Rx;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (A + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 t (hold + byte * 2 ^ bits) * 2 ^ 2) ltac:(lia)) as RE;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (A + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 t (hold + byte * 2 ^ bits) * 2 ^ 2 + 3) ltac:(lia)) as RE3;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in RE, RE3;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H23, Rx, RE, RE3;
    let hide H := (let T := type of H in change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd T) in H) in hide DPN; hide DNS; hide DNA; hide DNF;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenSym2d.ls_P2; symex_pc_lit.

  (* the index rewrites: the machine's forms first (they hold the raw `zalu ALU_SLL byte bits + hold`), then hold *)
  Local Ltac idx2 :=
    sums_small; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP.IbA_LenSp.ls_idx2_pull by lia;
    try match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zaluw ALU_SRL _ _ + _ = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 _ _ |- _ => rewrite ?H end;
    fold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 t (hold + byte * 2 ^ bits));
    try match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zalu ALU_SLL _ _ = _ |- _ => rewrite ?H end;
    try match goal with H : ?a + ?b = ?b + ?a |- _ => rewrite ?H end;
    rewrite ?Z.mod_small by lia.

   
  Local Ltac preD :=
    assert (EY4 : ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zaluw ALU_SRL (Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zalu ALU_SLL byte bits + hold) (Z.ones (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val t) * 2 ^ 32) mod 2 ^ 64 / 2 ^ 30
                  = 4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 t (hold + byte * 2 ^ bits))
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP.IbA_LenSp.ls_idx2_pull; lia);
    assert (EYm : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 t (hold + byte * 2 ^ bits) mod 2 ^ 32 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 t (hold + byte * 2 ^ bits))
      by (apply Z.mod_small; lia).
  

  Local Ltac p2sep I :=
    lazymatch goal with
    | |- ?x / 2 ^ 3 + 2147450881 <= NF + 32 \/ NF + 32 + 8 <= ?x / 2 ^ 3 + 2147450880 =>
        first [ apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.sh_apart_sub A (4 * n) NF 64 x (NF + 32) (NF + 32 + 8) AmA AmN); first [ (clear - I Hix HA HAn HNF; lia) | lia ]
              | apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.sh_apart_sub P L NF 64 x (NF + 32) (NF + 32 + 8) AmP AmN); first [ (clear - Hx HNF HP HL HPL; lia) | lia ]
              | apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.sh_apart_sub S 7176 NF 64 x (NF + 32) (NF + 32 + 8) AmS AmN); first [ (clear - HS HNF; lia) | lia ] ]
    | |- ?x / 2 ^ 3 + 2147450880 + 1 <= NF + 32 \/ NF + 32 + 8 <= ?x / 2 ^ 3 + 2147450880 =>
        replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia;
        first [ apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.sh_apart_sub S 7176 NF 64 x (NF + 32) (NF + 32 + 8) AmS AmN); first [ (clear - HS HNF; lia) | lia ]
              | apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.sh_apart_sub A (4 * n) NF 64 x (NF + 32) (NF + 32 + 8) AmA AmN); first [ (clear - I Hix HA HAn HNF; lia) | lia ]
              | apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.sh_apart_sub P L NF 64 x (NF + 32) (NF + 32 + 8) AmP AmN); first [ (clear - Hx HNF HP HL HPL; lia) | lia ] ]
    | |- _ <= NF + 32 \/ NF + 32 + 8 <= _ =>
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd in DPN, DNS, DNA, DNF;
        first [ (clear - DPN DNS DNA DNF Hx Hix I HAn HNF HA HFA HS HP HL; lia) | lia ]
    end.
  Local Ltac ixl E1 E2 E3 := rewrite ?E1; rewrite ?E2; rewrite ?E3.
  

   
  Local Ltac rng_sh := match goal with H : 2147450880 <= ?u < _ |- 0 <= ?u /\ _ => clear - H; lia end.
  Local Ltac nope := match goal with |- ?G => idtac "SDLEFT" G end; fail.
  Local Ltac sdl TAB Rk I E1 E2 E3 :=
    lazymatch goal with
    | |- @ex (bvmap _ _) _ => idtac
    | |- _ <= NF + 32 \/ NF + 32 + 8 <= _ =>
        first [ solve [ixl E1 E2 E3; p2sep I] | solve [idx2; p2sep I] | solve [idx2; trip_side TAB Rk] | nope ]
    | |- Z.lxor _ _ <> 0 => first [ solve [ixl E1 E2 E3; ub_null] | solve [idx2; ub_null] | solve [idx2; trip_side TAB Rk] | nope ]
    | |- context [Z.lor] =>
        first [ solve [ixl E1 E2 E3; idx2; rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl1a.cl_reasm _) by lia;
                       rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl1a.cl_bits_of; rewrite ?Z.mod_small by lia; lia]
              | solve [idx2; trip_side TAB Rk] | nope ]
    | |- acc_in _ _ => first [ solve [symexF_acc] | solve [ixl E1 E2 E3; symexF_acc] | solve [idx2; symexF_acc]
                             | solve [idx2; trip_side TAB Rk] | nope ]
    | |- @ex (list _) _ => first [ exact Rk | solve [ixl E1 E2 E3; trip_side TAB Rk] | solve [idx2; trip_side TAB Rk]
                                 | solve [symex_auto; idx2; trip_side TAB Rk] | nope ]
    | |- 0 <= _ /\ _ <= 2 ^ 64 =>
        first [ solve [ixl E1 E2 E3; rng_sh] | solve [ixl E1 E2 E3; (clear - I Hix HA HAn; lia)] | solve [ixl E1 E2 E3; lia]
              | exact Rk | solve [symex_auto] | solve [ixl E1 E2 E3; trip_side TAB Rk]
              | solve [idx2; trip_side TAB Rk] | solve [symex_auto; idx2; trip_side TAB Rk] | nope ]
    | |- _ => first [ exact Rk | solve [symex_auto] | solve [ixl E1 E2 E3; lia] | solve [ixl E1 E2 E3; trip_side TAB Rk]
                    | solve [idx2; trip_side TAB Rk] | solve [symex_auto; idx2; trip_side TAB Rk] | nope ]
    end.

  Definition lp2_mem : word -> option BvBase.byte := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)) (Z_to_le_bytes 8 (nx + 1)).

   
  Definition ls_pull2_post (hit : bool) : Prop :=
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenSym2d.ls_P2) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if hit then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenSym2b.ls_B2 else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenSym2b.ls_H2))
                        lp2_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold + byte * 2 ^ bits) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (b5 + 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (have - 1)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 t (hold + byte * 2 ^ bits)))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 t (hold + byte * 2 ^ bits)) / 2 ^ 8)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 13; 18; 21; 24; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).

  Lemma ls_pull2_km : forall k, 0 <= k < 8 -> k <> 0 -> addr_ok nx k -> (exists bs, rdn s6a_segs M (zw (nx / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = k) -> bits + 8 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 t (hold + byte * 2 ^ bits))) -> ls_pull2_post false.
  Proof using H9 H17 H28 H23 H20 H25 H18 H21 H24 H27 H26 H19 HFA HNF HS HA HAn Hop Hbo Hh Hb Hb5 Hhv Hby Hix HP HL HPL Hx Hx0 DPN DNS DNA DNF AmF HFN AmN AmS AmA AmP ZS ZA Zp Cnx Cby C464 C104 TAB TABr WN Rf Rs Rsh RA RAsh Rn Rp Rpsh.
    intros k Hk Hk0 Hok Rk Ht. unfold ls_pull2_post. preA. preB. preB2. preB3. preC. preD. unfold ls_B2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenSym2b.ls_H2, lp2_mem.
    pose proof (addr_slow1 nx k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
    symexF_open s6a_segs lsL_C 90%nat [true; true; true; true; true; true; true; false; false; false]
      [RVal (EVar 43%nat); RVal (EVar 49%nat); RVal (ELit 0); RVal (EVar 44%nat); RVal (EVar 45%nat);
       RVal (EVar 46%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 47%nat); RVal (EVar 48%nat)]
      [(9, EVar 32%nat); (17, EVar 33%nat); (28, ELit 2); (23, ELit 2147450880); (20, EVar 34%nat); (25, EVar 35%nat);
       (18, EVar 36%nat); (21, EVar 41%nat); (24, EVar 37%nat); (27, EVar 38%nat); (26, EVar 39%nat);
       (19, EVar 40%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^60); (35%nat, 2^40); (36%nat, 41); (37%nat, 2^31);
       (38%nat, 2^15); (39%nat, 16); (40%nat, 65536); (41%nat, 41); (43%nat, 2^47); (44%nat, 256); (45%nat, 2^48);
       (46%nat, 2^48); (47%nat, 65536); (48%nat, 65536); (49%nat, 8)]
      NoRegions [FA; NF + 32; (S + 120) / 2 ^ 3 + 2147450880; hold; bits; have;
                 Z.ones (code_bits t + code_op t); code_bits t; code_val t; b5; 0;
                 nx; byte; S + 120; A; code_val (tab (ls_idx2 t (hold + byte * 2 ^ bits)));
                 tab (ls_idx2 t (hold + byte * 2 ^ bits)) mod 65536; k]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x1a08))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc0. 5: sfo_sok0. 4: sfo_fb0. 3: sfo_vb0. 2: sfo_pins0. 1: sfo_sc0.
    1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm.
    1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm.
    1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm.
    1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm.
    1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm.
    1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm.
    1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm.
    1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm.
    1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm.
    1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm.
    1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm.
    1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm.
    1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm.
    1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm.
    1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm. 1: sdl TAB Rk I17 EY4 Ey EYm.
    all: lazymatch goal with |- @ex (bvmap _ _) _ => idtac | |- ?G => idtac "LEFT-L2P1M" G end.
      exists R'. split; [hms Hms|].
      split; [symex_reg HR (25%bv : reg) as Q; rewrite Q; idx2;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G25-L2P1M" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as Q; rewrite Q;
              first [f_equal; rewrite ?Z.mod_small by lia; lia | match goal with |- ?G => idtac "G18-L2P1M" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as Q; rewrite Q;
              first [f_equal; rewrite ?szwrap32_small, ?Z.mod_small by lia; lia
                    | match goal with |- ?G => idtac "G21-L2P1M" G end; fail]|].
      split; [symex_reg HR (24%bv : reg) as Q; rewrite Q;
              first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G24-L2P1M" G end; fail]|].
      split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; idx2;
              first [rewrite (cl_reasm _) by lia; reflexivity | match goal with |- ?G => idtac "G10-L2P1M" G end; fail]|].
      split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; idx2;
              first [rewrite (cl_reasm _) by lia; reflexivity | match goal with |- ?G => idtac "G12-L2P1M" G end; fail]|].
      fr_done Hfr.
  Qed.

End Pull2.
End FXG.

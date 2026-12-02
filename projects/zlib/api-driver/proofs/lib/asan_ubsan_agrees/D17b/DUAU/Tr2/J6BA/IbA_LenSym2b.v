(* ZIB_A, arm group LEN (g-residue,           ): LEN's slow path on the dsl ASan image, a link at here (the ASan twin
   of J6BP/IbA_LenSym2p's ls_link_hit / ls_link_miss), in the footprint form: from here (ls_B) with 1 <= op <= 15:
   the mask of here.bits + here.op, lencode, the second-level entry at ((hold & mask) >> here.bits) + here.val
   (IbA_LenSym2p.ls_idx2); here.bits + here2.bits <= bits goes to the second level's hit ls_B2, else to its loop
   head ls_H2. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateInvDec.   (* b2: BITSv_mod, for ls2_y *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IbA_LenSp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_LenSym2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenSym1a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** b2, both image, NEW (image-free): the UBSan check before the second lookup's shift: bits 13 .. 15 of the entry
    (bits 5 .. 7 of its bits byte) *)
Lemma ls_bits_top3 : forall t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t < 32 -> Z.land t 57344 = 0.
Proof.
  intros t H. pose proof (code_bits_range t) as Rb. rewrite code_bits_eq in H, Rb. change 256 with (2 ^ 8) in H, Rb.
  apply Z.bits_inj'. intros k Hk. rewrite Z.land_spec, Z.bits_0.
  destruct (Z_lt_le_dec k 13) as [L|G13].
  - change 57344 with (7 * 2 ^ 13). rewrite Z.mul_pow2_bits_low by lia. apply andb_false_r.
  - destruct (Z_lt_le_dec k 16) as [L16|G16].
    + replace k with ((k - 8) + 8) by lia. rewrite <- (Z.div_pow2_bits t 8 (k - 8)) by lia.
      rewrite <- (Z.mod_pow2_bits_low (t / 2 ^ 8) 8 (k - 8)) by lia.
      set (x := (t / 2 ^ 8) mod 2 ^ 8) in *.
      destruct (Z.eq_dec x 0) as [E|NZ]; [rewrite E, Z.bits_0; reflexivity|].
      assert (L2 : Z.log2 x < k - 8).
      { apply (Z.lt_le_trans _ 5); [| lia]. apply Z.log2_lt_pow2; [lia | change (2 ^ 5) with 32; lia]. }
      rewrite (Z.bits_above_log2 x (k - 8)); [reflexivity | lia | exact L2].
    + rewrite (Z.bits_above_log2 57344 k ltac:(lia) ltac:(change (Z.log2 57344) with 15; lia)). apply andb_false_r.
Qed.

(** b2, both image, NEW (image-free): the second-level index as the both code holds it in a2 (the 32-bit sum, before
    its `sll 2`), and its range *)
Lemma ls2_y : forall H m k val, 0 <= H < 2 ^ 64 -> 0 <= m <= 15 -> 0 <= k <= 15 -> 0 <= val < 2 ^ 16 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zaluw ALU_SRL (Z.land H (Z.lxor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zaluw ALU_SLL (-1) m) (-1))) k + val = val + Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv H m) k.
Proof.
  intros H m k val HH Hm Hk Hv.
  rewrite ls_mask_exec by lia. rewrite InflateInvDec.BITSv_mod by lia. rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.mod_pos_bound H (2 ^ m) ltac:(apply Z.pow_pos_nonneg; lia)) as B.
  assert (P15 : 2 ^ m <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  rewrite zaluw_srl_small by (cbn in P15 |- *; lia). lia.
Qed.
Lemma ls2_range : forall c hold, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits c + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op c <= 15 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 c hold < 2 ^ 17.
Proof.
  intros c hold Hbo. pose proof (ls_idx2_nonneg c hold) as N. split; [exact N|].
  unfold ls_idx2. pose proof (code_val_range c) as Rv. pose proof (code_bits_range c) as Rb.
  pose proof (code_op_range c) as Ro.
  pose proof (BITSv_bound hold (code_bits c + code_op c) ltac:(lia)) as Bv.
  assert (P15 : 2 ^ (code_bits c + code_op c) <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.pow_pos_nonneg 2 (code_bits c) ltac:(lia) ltac:(lia)) as Pk.
  assert (D : BITSv hold (code_bits c + code_op c) / 2 ^ code_bits c <= BITSv hold (code_bits c + code_op c)).
  { apply Z.div_le_upper_bound; [lia|]. nia. }
  cbn in P15 |- *. lia.
Qed.

(* b2: the two code points stand before Section FXG, so that ls_H2's whole path names it inside the section *)
Definition ls_B2 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x1ad0)).   (* the second level's hit *)
Definition ls_H2 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x19e4)).   (* its loop's have test *)

(* speed (tactic only): an access goal tries each rng fact with the arithmetic on a cleared context first *)
Local Ltac acc_fast :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in ?RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (_ / 2 ^ 3 + _), ?n) =>
      match goal with
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (?P / 2 ^ 3 + ?c) ?len |- _ =>
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n);
          [exact H | reflexivity | clear - H; lia | clear - H; Z.div_mod_to_equations; lia]
      end
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in ?RNG (?a, ?n) =>
      match goal with
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ?lo ?len |- _ =>
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | clear - H; lia | clear - H; lia]
      end
  end.
Local Ltac symexF_acc_hook0 ::= acc_fast.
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
Local Ltac ob_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_rg :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac acc_open := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn.
Local Ltac sc_open := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sc_closeC := lazymatch goal with |- context [_ / 2 ^ 3] => idtac | |- _ => symex_auto end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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

(* b2, both image (L124138 .. L124198): from here ls_B (+ 0x18fc; a0 = the entry, s10 = here.bits): op - 1 <= 14,
   the three UBSan checks, lencode's shadow (s4), s3 = here.val, lencode (frame 464), s11 = the mask of here.bits +
   here.op, the second-level index (IbA_LenSym2p.ls_idx2), bits -= here.bits (s5), the second-level entry behind its
   two shadow checks, as two halfwords; `bgeu s2, here.bits + here2.bits` goes to the second level's hit ls_B2 =
   + 0x1ad0, else falls into its have test ls_H2 = + 0x19e4 *)
Definition lsL_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [ls_B2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenSym2b.ls_H2] [].

Section Link.
  (* b2, both image: t = the entry at here *)
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S A n t hold bits : Z) (tab : Z -> Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H10 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw t.
  Hypothesis H26 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t).
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis H21 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis H18 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis H20 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 120) / 2 ^ 3 + 2147450880).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Ht : 0 <= t < 2 ^ 32.
  Hypothesis Hop : 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t <= 15.
  Hypothesis Hbo : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t <= 15.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t <= bits < 64.
  Hypothesis Hix : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 t hold < n.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng A (4 * n).
  Hypothesis ZS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis ZA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M A (4 * n).
  Hypothesis TAB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M A 4 4 n tab.
  (* b2, both image: the entry is read as two halfwords and put together again: the entries' range *)
  Hypothesis TABr : forall i, 0 <= i < n -> 0 <= tab i < 2 ^ 32.
  Hypothesis C464 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 464) 8 (S + 120).
  Hypothesis C104 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 120) 8 A.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504.
  Hypothesis Rs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis RA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG A (4 * n).
  Hypothesis RAsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

  (** the link's second-level entry: to ls_B2 when it needs no byte, else to ls_H2. b2, both image: a0 = the second
      entry, a2 = entry2 >> 8, s11 = the mask, s3 = here.val, s5 = bits - here.bits (s2 keeps bits) *)
  Lemma ls_link : forall hit : bool,
    (if hit then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 t hold)) <= bits
     else bits < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 t hold))) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenSym1a.ls_B) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if hit then ls_B2 else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenSym2b.ls_H2))
                       M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 t hold)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 t hold) / 2 ^ 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.ones (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val t)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 13; 14; 19; 21; 27]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using All.
    intros hit Hhit.
    pose proof (code_bits_range t) as Rcb. pose proof (code_val_range t) as Rcv. pose proof (code_op_range t) as Rco.
    pose proof (ls2_range t hold Hbo) as I17.
    pose proof (code_bits_range (tab (ls_idx2 t hold))) as Rb2.
    pose proof (code_val_range (tab (ls_idx2 t hold))) as Rv2.
    pose proof (TABr (ls_idx2 t hold) ltac:(lia)) as Ce2.
    pose proof (Z.mod_pos_bound (tab (ls_idx2 t hold)) 65536 ltac:(lia)) as Rl2.
    assert (Eop : t mod 2 ^ 8 = code_op t) by (rewrite code_op_eq; reflexivity).
    assert (Eval : t / 2 ^ 16 = code_val t) by (apply cl_val_top; exact Ht).
    assert (Ebt : t mod 2 ^ 16 / 2 ^ 8 = code_bits t) by (apply cl_lo16_bits; lia).
    assert (Etop : Z.land t 57344 = 0) by (apply ls_bits_top3; lia).
    assert (Ey : zaluw ALU_SRL (Z.land hold (Z.lxor (zaluw ALU_SLL (-1) (code_bits t + code_op t)) (-1))) (code_bits t)
                 + code_val t = ls_idx2 t hold) by (unfold ls_idx2; apply ls2_y; lia).
    pose proof (shadow_of_range (A + ls_idx2 t hold * 2 ^ 2) ltac:(lia)) as RE.
    pose proof (shadow_of_range (A + ls_idx2 t hold * 2 ^ 2 + 3) ltac:(lia)) as RE3.
    rewrite shadow_of_div in RE, RE3.
    unfold SHB in H23, RE, RE3.
    unfold ls_B, ls_B2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenSym2b.ls_H2. symex_pc_lit.
    (* THE RUN: zext.b a1,a0; add a2,a1,-1; li a3,14; bltu a3,a2 (not taken); lui a1,0xe; and a1,a0,a1; beqz (taken);
       zext.b a2,a0; add a2,s10,a2; li a1,31; bgeu a1,a2 (taken); lbu a1,0(s4) [0]; beqz (taken); srl s3,a0,16;
       ld a1,464(s1) [S + 120]; ld a1,0(a1) [A]; the mask (s11), the index; bgeu a3,a1 (taken: no wrap); the null
       check, bnez (taken); subw s5,s5,here.bits; lb [0]; bnez (not taken); lb [0]; bnez (not taken); lhu a1,2(a0);
       lhu a0,0(a0); or; srl a2,a0,8; zext.b a1,a2; add a1,a1,s10; bgeu s2,a1 (hit: taken) *)
    destruct hit.
    - symexF_open s6a_segs lsL_C 70%nat [false; true; true; true; true; true; false; false; true]
        [RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat);
         RVal (EVar 41%nat)]
        [(9, EVar 32%nat); (10, EVar 33%nat); (26, EVar 34%nat); (25, EVar 35%nat); (21, EVar 36%nat);
         (18, EVar 36%nat); (23, ELit 2147450880); (20, EVar 37%nat)]
        [(32%nat, 2^59); (33%nat, 2^32); (34%nat, 16); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^60);
         (38%nat, 2^48); (39%nat, 2^48); (40%nat, 65536); (41%nat, 65536)]
        NoRegions [FA; t; code_bits t; hold; bits; (S + 120) / 2 ^ 3 + 2147450880; S + 120; A;
                   code_val (tab (ls_idx2 t hold)); tab (ls_idx2 t hold) mod 65536]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x18fc))) M s6a_rom) R' HR Hfr Hms.
      6: acc_open.
      8: try symexF_acc.
      7: try symexF_acc.
      6: try symexF_acc.
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I).
      10: (unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto).
      9: (unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto).
      8: (unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto).
      7: (unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto).
      6: (unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto).
      5: (unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto).
      4: ob_fb.
      3: (cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I).
      13-22: symex_auto.
      3-12: symex_auto.
      2: ob_pins.
      1: sc_open.
      9-16: symex_auto.
      1-8: symex_auto.
      all: rewrite ?Eop, ?Eval, ?Ebt, ?Etop.
      17-19: sums_small; rewrite ?ls_idx2_probe by lia; rewrite ?Ey; fold (ls_idx2 t hold); rewrite ?Z.mod_small by lia.
      9-16: sums_small; rewrite ?ls_idx2_probe by lia; rewrite ?Ey; fold (ls_idx2 t hold); rewrite ?Z.mod_small by lia.
      1-8: sums_small; rewrite ?ls_idx2_probe by lia; rewrite ?Ey; fold (ls_idx2 t hold); rewrite ?Z.mod_small by lia.
      all: try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end; sh_rd).
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      16: try side.
      11-15: try side.
      6-10: try side.
      1-5: try side.
      all: try (ls_side TAB).
      7-9: try symexF_acc.
      4-6: try symexF_acc.
      1-3: try symexF_acc.
      all: try (rewrite (cl_reasm _) by lia; rewrite ?cl_bits_of; rewrite ?Z.mod_small by lia; lia).
      all: try ub_null.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LLH" G end.
      exists R'. split; [hms Hms|].
      split; [symex_reg HR (10%bv : reg) as Q; rewrite Q;
              first [rewrite (cl_reasm _) by lia; reflexivity | match goal with |- ?G => idtac "G10-LLH" G end; fail]|].
      split; [symex_reg HR (12%bv : reg) as Q; rewrite Q;
              first [rewrite (cl_reasm _) by lia; reflexivity | match goal with |- ?G => idtac "G12-LLH" G end; fail]|].
      split; [symex_reg HR (27%bv : reg) as Q; rewrite Q; rewrite ?Eop;
              first [rewrite ls_mask_reg by lia; reflexivity | match goal with |- ?G => idtac "G27-LLH" G end; fail]|].
      split; [symex_reg HR (19%bv : reg) as Q; rewrite Q; rewrite ?Eval;
              first [reflexivity | match goal with |- ?G => idtac "G19-LLH" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as Q; rewrite Q; rewrite ?Ebt;
              first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G21-LLH" G end; fail]|].
      fr_done Hfr.
    - symexF_open s6a_segs lsL_C 70%nat [false; true; true; true; true; true; false; false; false]
        [RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat);
         RVal (EVar 41%nat)]
        [(9, EVar 32%nat); (10, EVar 33%nat); (26, EVar 34%nat); (25, EVar 35%nat); (21, EVar 36%nat);
         (18, EVar 36%nat); (23, ELit 2147450880); (20, EVar 37%nat)]
        [(32%nat, 2^59); (33%nat, 2^32); (34%nat, 16); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^60);
         (38%nat, 2^48); (39%nat, 2^48); (40%nat, 65536); (41%nat, 65536)]
        NoRegions [FA; t; code_bits t; hold; bits; (S + 120) / 2 ^ 3 + 2147450880; S + 120; A;
                   code_val (tab (ls_idx2 t hold)); tab (ls_idx2 t hold) mod 65536]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x18fc))) M s6a_rom) R' HR Hfr Hms.
      6: acc_open.
      8: try symexF_acc.
      7: try symexF_acc.
      6: try symexF_acc.
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I).
      10: (unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto).
      9: (unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto).
      8: (unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto).
      7: (unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto).
      6: (unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto).
      5: (unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto).
      4: ob_fb.
      3: (cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I).
      14-22: symex_auto.
      3-13: symex_auto.
      2: ob_pins.
      1: sc_open.
      9-16: symex_auto.
      1-8: symex_auto.
      all: rewrite ?Eop, ?Eval, ?Ebt, ?Etop.
      19: sums_small; rewrite ?ls_idx2_probe by lia; rewrite ?Ey; fold (ls_idx2 t hold); rewrite ?Z.mod_small by lia.
      10-18: sums_small; rewrite ?ls_idx2_probe by lia; rewrite ?Ey; fold (ls_idx2 t hold); rewrite ?Z.mod_small by lia.
      1-9: sums_small; rewrite ?ls_idx2_probe by lia; rewrite ?Ey; fold (ls_idx2 t hold); rewrite ?Z.mod_small by lia.
      all: try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end; sh_rd).
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      16: try side.
      11-15: try side.
      6-10: try side.
      1-5: try side.
      all: try (ls_side TAB).
      7-9: try symexF_acc.
      4-6: try symexF_acc.
      1-3: try symexF_acc.
      all: try (rewrite (cl_reasm _) by lia; rewrite ?cl_bits_of; rewrite ?Z.mod_small by lia; lia).
      all: try ub_null.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LLM" G end.
      exists R'. split; [hms Hms|].
      split; [symex_reg HR (10%bv : reg) as Q; rewrite Q;
              first [rewrite (cl_reasm _) by lia; reflexivity | match goal with |- ?G => idtac "G10-LLM" G end; fail]|].
      split; [symex_reg HR (12%bv : reg) as Q; rewrite Q;
              first [rewrite (cl_reasm _) by lia; reflexivity | match goal with |- ?G => idtac "G12-LLM" G end; fail]|].
      split; [symex_reg HR (27%bv : reg) as Q; rewrite Q; rewrite ?Eop;
              first [rewrite ls_mask_reg by lia; reflexivity | match goal with |- ?G => idtac "G27-LLM" G end; fail]|].
      split; [symex_reg HR (19%bv : reg) as Q; rewrite Q; rewrite ?Eval;
              first [reflexivity | match goal with |- ?G => idtac "G19-LLM" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as Q; rewrite Q; rewrite ?Ebt;
              first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G21-LLM" G end; fail]|].
      fr_done Hfr.
  Qed.
End Link.
End FXG.

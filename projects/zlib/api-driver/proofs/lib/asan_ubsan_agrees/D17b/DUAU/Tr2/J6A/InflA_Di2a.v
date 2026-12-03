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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflDec6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IbA_LenSp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_LenSym2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_LenS1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Di1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A Require Import SymSplitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_Di2aT InflA_Di2aF.

Local Ltac symF_untag := lazymatch goal with |- symF_todo _ ?G => change G; cbv beta iota; symex_cbn end.
Import ListNotations.
Local Open Scope Z_scope.


Lemma here_w_add : forall t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val t * 2 ^ 16 + t mod 65536.
Proof.
  intros t. unfold here_w. symmetry. apply Z.add_nocarry_lor. apply Z.bits_inj'. intros k Hk.
  rewrite Z.land_spec, Z.bits_0. change 65536 with (2 ^ 16).
  destruct (Z.ltb_spec k 16) as [L|G].
  - rewrite Z.mul_pow2_bits_low by lia. reflexivity.
  - rewrite Z.mod_pow2_bits_high by lia. apply Bool.andb_false_r.
Qed.
Lemma here_w_op : forall t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t mod 2 ^ 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t.
Proof.
  intros t. rewrite here_w_add, code_op_eq. change (2 ^ 16) with 65536. change (2 ^ 8) with 256.
  Z.to_euclidean_division_equations. lia.
Qed.
Lemma here_w_op4 : forall t, 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t <= 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t mod 2 ^ 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t.
Proof.
  intros t. rewrite here_w_add, code_op_eq. change (2 ^ 16) with 65536. change (2 ^ 4) with 16.
  Z.to_euclidean_division_equations. lia.
Qed.
Lemma here_w_val : forall t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t / 2 ^ 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val t.
Proof.
  intros t. rewrite here_w_add. change (2 ^ 16) with 65536.
  pose proof (Z.mod_pos_bound t 65536 ltac:(lia)). Z.to_euclidean_division_equations. lia.
Qed.
Lemma here_w_bits : forall t, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t / 2 ^ 8) mod 2 ^ 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t.
Proof. intros t. unfold here_w. apply InflA_LenS1a.here_bits_lo16. Qed.
Lemma here_w_bits5 : forall t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t < 32 -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t / 2 ^ 8) mod 2 ^ 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t.
Proof.
  intros t Hb. rewrite <- (here_w_bits t) in Hb |- *. change (2 ^ 8) with 256 in *. change (2 ^ 5) with 32.
  Z.to_euclidean_division_equations. lia.
Qed.
Lemma here_w_range : forall t, 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t < 2 ^ 32.
Proof.
  intros t. rewrite here_w_add. pose proof (code_val_range t). pose proof (Z.mod_pos_bound t 65536 ltac:(lia)).
  change (2 ^ 16) with 65536. change (2 ^ 32) with 4294967296. lia.
Qed.

Lemma here_w_e000 : forall t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t < 32 -> Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t) 57344 = 0.
Proof.
  intros t Hb. pose proof (code_bits_range t) as Rcb.
  apply Z.bits_inj'. intros k Hk. rewrite Z.land_spec, Z.bits_0.
  destruct (Z_lt_le_dec k 13) as [L13|G13].
  - change 57344 with (7 * 2 ^ 13). rewrite Z.mul_pow2_bits_low by lia. apply Bool.andb_false_r.
  - destruct (Z_lt_le_dec k 16) as [L16|G16].
    + assert (E : Z.testbit (here_w t) k = false); [| rewrite E; reflexivity].
      replace k with ((k - 8) + 8) by lia. rewrite <- Z.div_pow2_bits by lia.
      rewrite <- (Z.mod_pow2_bits_low (here_w t / 2 ^ 8) 8 (k - 8)) by lia.
      rewrite here_w_bits. rewrite <- (Z.mod_small (code_bits t) (2 ^ 5)) by lia.
      apply Z.mod_pow2_bits_high. lia.
    + change 57344 with (7 * 2 ^ 13). rewrite Z.mul_pow2_bits by lia.
      replace (Z.testbit 7 (k - 13)) with false; [apply Bool.andb_false_r|].
      symmetry. change 7 with (7 mod 2 ^ 3). apply Z.mod_pow2_bits_high. lia.
Qed.


Lemma idx2_plain_core : forall H m k val, 0 <= H -> 0 <= m <= 15 -> 0 <= k <= 15 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zaluw ALU_SRL (Z.land H (Z.ones m)) k + val = val + Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv H m) k.
Proof.
  intros H m k val HH Hm Hk.
  rewrite Z.land_ones by lia. rewrite ls_BITSv_land, Z.land_ones by lia. rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.mod_pos_bound H (2 ^ m) ltac:(apply Z.pow_pos_nonneg; lia)) as B.
  assert (P15 : 2 ^ m <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  rewrite zaluw_srl_small by (cbn in P15 |- *; lia). lia.
Qed.
Lemma idx2_plain : forall H m k val, 0 <= H < 2 ^ 64 -> 0 <= m <= 15 -> 0 <= k <= 15 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zaluw ALU_SRL (Z.land H (Z.lxor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zaluw ALU_SLL (-1) m) (-1))) k + val = val + Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv H m) k.
Proof.
  intros H m k val HH Hm Hk. rewrite ls_mask_exec by lia. rewrite <- (Z.land_ones H m) by lia.
  apply idx2_plain_core; lia.
Qed.
Lemma idx2_plain_pull : forall h b bits m k val,
  0 <= bits -> bits + 8 <= 64 -> 0 <= h < 2 ^ bits -> 0 <= b < 256 -> 0 <= m <= 15 -> 0 <= k <= 15 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zaluw ALU_SRL (Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zalu ALU_SLL b bits + h) (Z.ones m)) k + val
  = val + Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (h + b * 2 ^ bits) m) k.
Proof.
  intros h b bits m k val Hb0 Hb64 Hh Hby Hm Hk.
  pose proof (ls_pull_hold_lt h b bits Hh Hb0 Hby) as P.
  assert (2 ^ (bits + 8) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia).
  rewrite zalu_sll_small by lia. replace (b * 2 ^ bits + h) with (h + b * 2 ^ bits) by lia.
  apply idx2_plain_core; lia.
Qed.


Lemma szwrap32_add_small : forall a c, - 2 ^ 31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 a + c < 2 ^ 31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 (a + c) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 a + c.
Proof.
  intros a c Hs. rewrite <- (szwrap32_small (szwrap 32 a + c)) by lia.
  apply szwrap_of_mod; [lia|].
  rewrite <- (Zplus_mod_idemp_l (szwrap 32 a) c). rewrite szwrap32_mod. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.


Lemma idx2_small : forall H m k val, 0 <= m <= 15 -> 0 <= k -> 0 <= val < 2 ^ 16 ->
  0 <= val + Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv H m) k < 2 ^ 17.
Proof.
  intros H m k val Hm Hk Hv.
  pose proof (BITSv_bound H m ltac:(lia)) as B.
  assert (P15 : 2 ^ m <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)) as Pk.
  assert (D : 0 <= BITSv H m / 2 ^ k <= BITSv H m).
  { split; [apply Z.div_pos; lia|]. apply Z.div_le_upper_bound; [lia|]. nia. }
  change (2 ^ 15) with 32768 in P15. change (2 ^ 16) with 65536 in Hv. change (2 ^ 17) with 131072. lia.
Qed.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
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

Local Ltac idx2 :=
  rewrite ?here_w_op, ?here_w_val, ?here_w_bits; rewrite ?here_w_op4 by lia; rewrite ?here_w_bits5 by lia;
  rewrite ?here_w_e000 by lia;
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP.IbA_LenSp.ls_idx2_probe, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP.IbA_LenSp.ls_idx2_pull by lia; rewrite ?idx2_plain, ?idx2_plain_pull by lia;
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.zalu_sll_small by lia; rewrite ?Z.mod_small by lia.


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
Local Ltac acc_idx :=
  lazymatch goal with
  | |- acc_in _ (zw ?E0, _) =>
      first [ lazymatch E0 with context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2] => idtac end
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
Local Ltac acc_prev :=
  first [ acc_idx
        | lazymatch goal with
          | |- acc_in _ (zw (shadow_of _), _) => rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div; first [ acc_own | symexF_acc_div ]
          end
        | acc_own ].


Local Ltac acc_bnd1 H := first [ clear - H; lia | clear - H; Z.div_mod_to_equations; lia ].
Local Ltac acc_bnd2 H x := first [ clear - H x; lia | clear - H x; Z.div_mod_to_equations; lia ].
Local Ltac acc_bnd3 H x y := first [ clear - H x y; lia | clear - H x y; Z.div_mod_to_equations; lia ].
Local Ltac acc_bnd H :=
  first [ acc_bnd1 H
        | match goal with Hx : _ + Z.shiftr _ _ < _, Hy : 0 <= _ + Z.shiftr _ _ < _ |- _ => acc_bnd3 H Hx Hy end
        | match goal with Hx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 _ _ < _ |- _ => acc_bnd2 H Hx end ].
Local Ltac acc_any :=
  lazymatch goal with
  | |- acc_in ?RNG (zw ?E, ?n) =>
      match goal with
      | H : rng RNG ?lo ?len |- _ => eapply (rng_acc_litZ RNG lo len E n); [exact H | reflexivity | acc_bnd H | acc_bnd H]
      end
  end.
Local Ltac acc_fast :=
  lazymatch goal with
  | |- acc_in _ (zw _, _) =>
      try idx2; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div; acc_any
  end.
Local Ltac symexF_acc_hook0 ::= first [ acc_fast | acc_prev ].
Local Ltac ls_side TAB :=
  idx2;
  lazymatch goal with
  | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _) 2 = Some bs /\ bytes_le_to_Z bs = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val _ =>
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.ctab_read_val OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _) 2 = Some bs /\ bytes_le_to_Z bs = _ mod 65536 =>
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.ctab_read_lo16 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ _ _ _ _ _ TAB); lia
  end.

Local Ltac ub_null :=
  idx2;
  lazymatch goal with
  | |- Z.lxor _ (if ?t <? 1 then 1 else 0) <> 0 => destruct (Z.ltb_spec t 1); [exfalso; lia | cbn; discriminate]
  end.
Local Ltac allside TAB :=
  try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc);
  try (idx2; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.here_bits_lo16; lia);
  try ub_null;
  try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).

Local Ltac allside_fast TAB :=
  try idx2;
  lazymatch goal with
  | |- exists bs, _ = Some bs /\ bytes_le_to_Z bs = 0 => first [ sh_rd | allside TAB ]
  | |- exists bs, _ = Some bs /\ _ => first [ ls_side TAB | allside TAB ]
  | |- Z.lxor _ _ <> 0 => first [ ub_null | allside TAB ]
  | |- _ /\ _ =>
      lazymatch goal with
      | |- context [_ / 2 ^ 3] => first [ (Z.div_mod_to_equations; lia) | side | allside TAB ]
      | |- _ => first [ side | allside TAB ]
      end
  | |- _ \/ _ =>
      lazymatch goal with
      | |- context [_ / 2 ^ 3] => first [ sh_sep | sh_sep1 | side | allside TAB ]
      | |- _ => first [ side | sh_sep | allside TAB ]
      end
  | |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits] => first [ (rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.here_bits_lo16; lia) | side | allside TAB ]
  | |- _ => first [ side | allside TAB ]
  end.

Local Ltac regq HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; idx2; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.here_bits_lo16;
  first [ reflexivity
        | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP.IbA_LenSp.ls_mask_reg by lia; reflexivity
        | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.zalu_srl_small by lia; reflexivity
        | f_equal; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; lia
        | match goal with |- ?G => idtac "REGQ" r G end; fail ].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Definition idi_T : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x3ff4)).
Definition idi_C2 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x3fa4)).
Definition idi_H2 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x3ed4)).
Definition idiT_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [idi_T] [].
Definition idiL_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [idi_C2; idi_H2] [].
Definition idiLv_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_leave] [].


Section Dec.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA A n i hold bits np have : Z) (tab : Z -> Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (tab i)).
  Hypothesis H29 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i)).
  Hypothesis H28 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (tab i) / 2 ^ 8).
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis H17 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis H15 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw A.
  Hypothesis H16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1.
  Hypothesis H7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw np.
  Hypothesis H30 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hi : 0 <= i < n.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) <= bits < 64.
  Hypothesis Hnp : 0 <= np <= 2 ^ 47.
  Hypothesis Hhv : 0 <= have < 2 ^ 31.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis AmA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng A (4 * n).
  Hypothesis ZA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb A (4 * n).
  Hypothesis TAB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb A 4 4 n tab.
  Hypothesis DAF : A + 4 * n <= FA \/ FA + 544 <= A.
  Hypothesis W536 : forall x : word, FA + 536 <= bv_unsigned x < FA + 544 -> Mb x <> None.
  Hypothesis W320 : forall x : word, FA + 320 <= bv_unsigned x < FA + 328 -> Mb x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.
  Hypothesis RA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG A (4 * n).
  Hypothesis RAsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

  Local Ltac pre :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_bits_range (tab i)) as Rcb; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_val_range (tab i)) as Rcv;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_op_range (tab i)) as Rco; pose proof (here_w_range (tab i)) as Rhw;
    assert (Rhs : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (tab i) / 2 ^ 8 < 2 ^ 24)
      by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H25; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.idi_B; symex_pc_lit;
    let hide H := (let T := type of H in change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd T) in H) in hide DAF.

  Local Ltac dec_run cfg brs rds vals :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symexF s6a_segs cfg 80%nat brs rds
      [(12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (29, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat); (28, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34%nat); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat);
       (15, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37%nat); (16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 1); (7, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38%nat); (30, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39%nat); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40%nat); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)]
      [(32%nat, 2^32); (33%nat, 256); (34%nat, 2^24); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^47); (38%nat, 2^48);
       (39%nat, 2^31); (40%nat, 2^59); (41%nat, 65536); (42%nat, 65536)]
      NoRegions vals
      NoVals F0 F0' RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x3e00))) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R' HR Hfr Hms.

  Local Ltac dec_open cfg brs rds vals R' HR Hfr Hms :=
    symF_open s6a_segs cfg 80%nat brs rds
      [(12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (29, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat); (28, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34%nat); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat);
       (15, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37%nat); (16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 1); (7, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38%nat); (30, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39%nat); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40%nat); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)]
      [(32%nat, 2^32); (33%nat, 256); (34%nat, 2^24); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^47); (38%nat, 2^48);
       (39%nat, 2^31); (40%nat, 2^59); (41%nat, 65536); (42%nat, 65536)]
      NoRegions vals
      NoVals F0 F0' RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x3e00))) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R' HR Hfr Hms.

  Definition di_term_mem : word -> option BvBase.byte := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 np).


  Lemma idterm : 15 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.idi_B) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idi_T) di_term_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (tab i) / 2 ^ 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i))
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 13; 19; 25; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof using H12 H15 H16 H17 H23 H25 H28 H29 H30 H7 H9 HA HAn HFA Hb Hh Hhv Hi Hnp Rf W536.
    intros Hop. pre. unfold idi_T, di_term_mem.

    dec_open idiT_C [true] (@nil (option expr))
      [here_w (tab i); code_bits (tab i); here_w (tab i) / 2 ^ 8; hold; bits; A; np; have; FA] R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_cut_vb. 14-24: symF_go. 3-13: symF_go.
    2: symF_ob_pins.
    1: symF_ob_sc.
    1: (allside_fast TAB).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDTM" G end.
    exists R'. split; [hms Hms|].
    split; [regq HR (25%bv : reg)|]. split; [regq HR (26%bv : reg)|]. split; [regq HR (19%bv : reg)|].
    split; [regq HR (13%bv : reg)|].
    fr_done Hfr.
  Qed.

  Hypothesis Hop : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i) <= 15.
  Hypothesis Hbo : 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i) <= 15.
  Hypothesis Hix : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) hold < n.

  Definition di_link_mem : word -> option BvBase.byte :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 320)) (Z_to_le_bytes 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab i)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 np).


  Lemma idlink : forall hit : bool,
    (if hit then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) hold)) <= bits
     else bits < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) hold))) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.idi_B) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if hit then idi_C2 else idi_H2)) di_link_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) hold)))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) hold)))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) hold)) / 2 ^ 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.ones (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 12; 13; 19; 20; 22; 25; 26; 30; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof using AmA AmF DAF H12 H15 H16 H17 H23 H25 H28 H29 H30 H7 H9 HA HAn HFA Hb Hbo Hh Hhv Hi Hix Hnp Hop RA RAsh Rf TAB W320 W536 ZA.
    intros hit Ht. pre.
    pose proof (ls_idx2_nonneg (tab i) hold) as I0.
    pose proof (code_bits_range (tab (ls_idx2 (tab i) hold))) as Rb2.
    pose proof (code_val_range (tab (ls_idx2 (tab i) hold))) as Rv2.
    pose proof (Z.mod_pos_bound (tab (ls_idx2 (tab i) hold)) 65536 ltac:(lia)) as Rlo2.
    unfold idi_C2, idi_H2, di_link_mem, here_w. unfold ls_idx2 in *.
    pose proof (idx2_small hold (code_bits (tab i) + code_op (tab i)) (code_bits (tab i)) (code_val (tab i))
                  ltac:(lia) ltac:(lia) ltac:(lia)) as Hsm.
    destruct hit.
    - dec_open idiL_C [false; true; true; true; true; false; false; true]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat)]
        [here_w (tab i); code_bits (tab i); here_w (tab i) / 2 ^ 8; hold; bits; A; np; have; FA;
         code_val (tab (code_val (tab i) + Z.shiftr (BITSv hold (code_bits (tab i) + code_op (tab i)))
                                             (code_bits (tab i))));
         tab (code_val (tab i) + Z.shiftr (BITSv hold (code_bits (tab i) + code_op (tab i))) (code_bits (tab i)))
           mod 65536] R' HR Hfr Hms.
      6: symF_cut_acc.
      11: symF_go.
      10: symF_go.
      9: symF_go.
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_cut_sok.
      10: symF_go.
      9: symF_go.
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_go.
      4: symF_ob_fb.
      3: symF_cut_vb. 14-24: symF_go. 3-13: symF_go.
      2: symF_ob_pins.
      1: symF_cut_sc.
      15: symF_go.
      14: symF_go.
      13: symF_go.
      12: symF_go.
      11: symF_go.
      10: symF_go.
      9: symF_go.
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_go.
      4: symF_go.
      3: symF_go.
      2: symF_go.
      1: symF_go.
      16: (allside_fast TAB).
      15: (allside_fast TAB).
      14: (allside_fast TAB).
      13: (allside_fast TAB).
      12: (allside_fast TAB).
      11: (allside_fast TAB).
      10: (allside_fast TAB).
      9: (allside_fast TAB).
      8: (allside_fast TAB).
      7: (allside_fast TAB).
      6: (allside_fast TAB).
      5: (allside_fast TAB).
      4: (allside_fast TAB).
      3: (allside_fast TAB).
      2: (allside_fast TAB).
      1: (allside_fast TAB).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDLH" G end.
      rewrite ?here_w_val in Hms.
      exists R'. split; [hms Hms|].
      split; [regq HR (12%bv : reg)|]. split; [regq HR (25%bv : reg)|]. split; [regq HR (26%bv : reg)|].
      split; [regq HR (20%bv : reg)|]. split; [regq HR (31%bv : reg)|]. split; [regq HR (22%bv : reg)|].
      split; [regq HR (19%bv : reg)|].
      fr_done Hfr.
    - dec_open idiL_C [false; true; true; true; true; false; false; false]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat)]
        [here_w (tab i); code_bits (tab i); here_w (tab i) / 2 ^ 8; hold; bits; A; np; have; FA;
         code_val (tab (code_val (tab i) + Z.shiftr (BITSv hold (code_bits (tab i) + code_op (tab i)))
                                             (code_bits (tab i))));
         tab (code_val (tab i) + Z.shiftr (BITSv hold (code_bits (tab i) + code_op (tab i))) (code_bits (tab i)))
           mod 65536] R' HR Hfr Hms.
      6: symF_cut_acc.
      11: symF_go.
      10: symF_go.
      9: symF_go.
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_cut_sok.
      10: symF_go.
      9: symF_go.
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_go.
      4: symF_ob_fb.
      3: symF_cut_vb. 14-24: symF_go. 3-13: symF_go.
      2: symF_ob_pins.
      1: symF_cut_sc.
      15: symF_go.
      14: symF_go.
      13: symF_go.
      12: symF_go.
      11: symF_go.
      10: symF_go.
      9: symF_go.
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_go.
      4: symF_go.
      3: symF_go.
      2: symF_go.
      1: symF_go.
      16: (allside_fast TAB).
      15: (allside_fast TAB).
      14: (allside_fast TAB).
      13: (allside_fast TAB).
      12: (allside_fast TAB).
      11: (allside_fast TAB).
      10: (allside_fast TAB).
      9: (allside_fast TAB).
      8: (allside_fast TAB).
      7: (allside_fast TAB).
      6: (allside_fast TAB).
      5: (allside_fast TAB).
      4: (allside_fast TAB).
      3: (allside_fast TAB).
      2: (allside_fast TAB).
      1: (allside_fast TAB).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDLM" G end.
      rewrite ?here_w_val in Hms.
      exists R'. split; [hms Hms|].
      split; [regq HR (12%bv : reg)|]. split; [regq HR (25%bv : reg)|]. split; [regq HR (26%bv : reg)|].
      split; [regq HR (20%bv : reg)|]. split; [regq HR (31%bv : reg)|]. split; [regq HR (22%bv : reg)|].
      split; [regq HR (19%bv : reg)|].
      fr_done Hfr.
  Qed.
End Dec.


Section Pull2.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA A n i hold b np h byte P L tb : Z) (tab : Z -> Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H19 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw h.
  Hypothesis H11 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw np.
  Hypothesis H22 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw b.
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis H20 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.ones (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i))).
  Hypothesis H29 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i)).
  Hypothesis H31 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (tb + -64).
  Hypothesis H15 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw A.
  Hypothesis H16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hh : 0 <= hold < 2 ^ b.
  Hypothesis Hb : 0 <= b <= 48.
  Hypothesis Hop : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i) <= 15.
  Hypothesis Hbo : 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i) <= 15.
  Hypothesis Hhv : 1 <= h < 2 ^ 31.
  Hypothesis Hby : 0 <= byte < 256.
  Hypothesis Htb : 0 <= tb < 2 ^ 8.
  Hypothesis Hix : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b) < n.
  Hypothesis HP : 0 < P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= np < P + L.
  Hypothesis Zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb P L.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis AmA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng A (4 * n).
  Hypothesis ZA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb A (4 * n).
  Hypothesis TAB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb A 4 4 n tab.
  Hypothesis DAF : A + 4 * n <= FA \/ FA + 544 <= A.
  Hypothesis Cp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb np 1 byte.
  Hypothesis C536 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 536) 8 np.
  Hypothesis C320 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 320) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab i)).
  Hypothesis W536 : forall x : word, FA + 536 <= bv_unsigned x < FA + 544 -> Mb x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.
  Hypothesis FpP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P L.
  Hypothesis FpPs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).
  Hypothesis RA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG A (4 * n).
  Hypothesis RAsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

  Local Ltac pre :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_bits_range (tab i)) as Rcb; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_val_range (tab i)) as Rcv;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_op_range (tab i)) as Rco;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2_nonneg (tab i) (hold + byte * 2 ^ b)) as I0;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_bits_range (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b)))) as Rb2;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_val_range (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b)))) as Rv2;
    pose proof (Z.mod_pos_bound (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b))) 65536 ltac:(lia)) as Rlo2;
    pose proof (idx2_small (hold + byte * 2 ^ b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i))
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab i)) ltac:(lia) ltac:(lia) ltac:(lia)) as Hsm;
    assert (Hb2 : 2 ^ b <= 2 ^ 48) by (apply Z.pow_le_mono_r; lia);
    assert (Hh' : 0 <= hold + byte * 2 ^ b < 2 ^ 56) by nia;
    assert (Hbb : 0 <= byte * 2 ^ b < 2 ^ 64) by nia;
    assert (Bm : 0 <= Z.ones (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)) < 2 ^ 16)
      by (rewrite Z.ones_equiv;
          assert (2 ^ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)) <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia);
          assert (0 < 2 ^ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i))) by (apply Z.pow_pos_nonneg; lia); lia);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range np ltac:(lia)) as Rx; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in Rx;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H25, Rx; unfold idi_H2; symex_pc_lit;
    let hide H := (let T := type of H in change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd T) in H) in hide DAF.

  Local Ltac pre_a :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_bits_range (tab i)) as Rcb; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_val_range (tab i)) as Rcv;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_op_range (tab i)) as Rco;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2_nonneg (tab i) (hold + byte * 2 ^ b)) as I0;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_bits_range (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b)))) as Rb2;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_val_range (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b)))) as Rv2;
    pose proof (Z.mod_pos_bound (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b))) 65536 ltac:(lia)) as Rlo2;
    pose proof (idx2_small (hold + byte * 2 ^ b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i))
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab i)) ltac:(lia) ltac:(lia) ltac:(lia)) as Hsm;
    assert (Hb2 : 2 ^ b <= 2 ^ 48) by (apply Z.pow_le_mono_r; lia).
  Local Ltac pre_b :=
    assert (Hh' : 0 <= hold + byte * 2 ^ b < 2 ^ 56) by nia;
    assert (Hbb : 0 <= byte * 2 ^ b < 2 ^ 64) by nia.
  Local Ltac pre_c :=
    assert (Bm : 0 <= Z.ones (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)) < 2 ^ 16)
      by (rewrite Z.ones_equiv;
          assert (2 ^ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)) <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia);
          assert (0 < 2 ^ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i))) by (apply Z.pow_pos_nonneg; lia); lia);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range np ltac:(lia)) as Rx; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in Rx;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H25, Rx; unfold idi_H2; symex_pc_lit;
    let hide H := (let T := type of H in change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd T) in H) in hide DAF.

  Definition di_pull2_mem : word -> option BvBase.byte := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 (np + 1)).


  Local Ltac pull_run brs rds kv :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symexF s6a_segs idiL_C 90%nat brs rds
      [(19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34%nat); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat); (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat);
       (29, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37%nat); (31, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-64))); (15, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39%nat); (16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 1);
       (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40%nat); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)]
      [(32%nat, 2^31); (33%nat, 2^47); (34%nat, 49); (35%nat, 2^48); (36%nat, 2^16); (37%nat, 256); (38%nat, 2^8);
       (39%nat, 2^47); (40%nat, 2^59); (41%nat, 256); (42%nat, 65536); (43%nat, 65536); (44%nat, 65536);
       (45%nat, 8)]
      NoRegions [h; np; b; hold; Z.ones (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i); tb; A; FA; byte;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab i);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab i)
                                + Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (hold + byte * 2 ^ b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)))
                                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i))));
                 tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab i)
                      + Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (hold + byte * 2 ^ b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)))
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i))) mod 65536;
                 kv]
      NoVals F0 F0' RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x3ed4))) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R' HR Hfr Hms.

  Local Ltac pull_open brs rds kv R' HR Hfr Hms :=
    symF_open s6a_segs idiL_C 90%nat brs rds
      [(19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34%nat); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat); (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat);
       (29, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37%nat); (31, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-64))); (15, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39%nat); (16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 1);
       (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40%nat); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)]
      [(32%nat, 2^31); (33%nat, 2^47); (34%nat, 49); (35%nat, 2^48); (36%nat, 2^16); (37%nat, 256); (38%nat, 2^8);
       (39%nat, 2^47); (40%nat, 2^59); (41%nat, 256); (42%nat, 65536); (43%nat, 65536); (44%nat, 65536);
       (45%nat, 8)]
      NoRegions [h; np; b; hold; Z.ones (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i); tb; A; FA; byte;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab i);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab i)
                                + Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (hold + byte * 2 ^ b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)))
                                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i))));
                 tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab i)
                      + Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (hold + byte * 2 ^ b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)))
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i))) mod 65536;
                 kv]
      NoVals F0 F0' RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x3ed4))) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R' HR Hfr Hms.

  Local Ltac pull_fin HR Hfr Hms :=
    split; [hms Hms|];
    split; [regq HR (23%bv : reg)|]; split; [regq HR (22%bv : reg)|]; split; [regq HR (19%bv : reg)|];
    split; [regq HR (11%bv : reg)|]; split; [regq HR (31%bv : reg)|]; split; [regq HR (12%bv : reg)|];
    split; [regq HR (25%bv : reg)|]; split; [regq HR (26%bv : reg)|];
    fr_done Hfr.

  Lemma idpull2 : forall hit : bool,
    (if hit then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b))) <= b + 8
     else b + 8 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b)))) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idi_H2) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if hit then idi_C2 else idi_H2)) di_pull2_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold + byte * 2 ^ b) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (b + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (h - 1)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (np + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (tb - 8 + -64)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b))))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b))))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b))) / 2 ^ 8)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 13; 19; 22; 23; 25; 26; 30; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof using AmA AmF C320 C536 Cp DAF FpP FpPs H11 H15 H16 H19 H20 H22 H23 H25 H29 H31 H9 HA HAn HFA HL HP HPL Hb Hbo Hby Hh Hhv Hix Htb Hx RA RAsh Rf TAB W536 ZA Zp.

    intros hit Ht.
    destruct (Bool.bool_dec hit true) as [Eh | Eh].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2aT.idpull2_t with (Mb := Mb) (Rb := Rb) (FA := FA) (A := A) (n := n) (i := i) (hold := hold) (b := b) (np := np) (h := h) (byte := byte) (P := P) (L := L) (tb := tb) (tab := tab) (RNG := RNG); first [exact Eh | exact Ht | eassumption].
    - apply Bool.not_true_is_false in Eh.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2aF.idpull2_f with (Mb := Mb) (Rb := Rb) (FA := FA) (A := A) (n := n) (i := i) (hold := hold) (b := b) (np := np) (h := h) (byte := byte) (P := P) (L := L) (tb := tb) (tab := tab) (RNG := RNG); first [exact Eh | exact Ht | eassumption].
  Qed.
End Pull2.


Section Dry2.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA ZP np1 hv1 bits1 retu : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H19 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw np1.
  Hypothesis H5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hv1.
  Hypothesis H6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (8 * hv1).
  Hypothesis H17 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits1.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis Hb : 0 <= bits1 < 64.
  Hypothesis Hh : 0 <= hv1 < 2 ^ 31.
  Hypothesis Hnx : 0 <= np1 /\ np1 + hv1 < 2 ^ 63.
  Hypothesis Hret : 0 <= retu < 2 ^ 64.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis AmZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112.
  Hypothesis ZZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb ZP 112.
  Hypothesis C264 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 264) 8 retu.
  Hypothesis C416 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 416) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ZP + 24)).
  Hypothesis W536 : forall x : word, FA + 536 <= bv_unsigned x < FA + 544 -> Mb x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.
  Hypothesis Rz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ZP 112.
  Hypothesis Rzsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Definition di_dry2_mem : word -> option BvBase.byte := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 (np1 + hv1)).


  Lemma iddry2 :
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idi_H2) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_leave) di_dry2_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits1 + 8 * hv1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw retu
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 10; 17; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof using AmF AmZ C264 C416 H17 H19 H5 H6 H7 H9 HFA HZ Hb Hh Hnx Hret Rf Rzsh W536 ZZ.
    assert (B24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (C416' : cell s6a_segs Mb (FA + 416) 8 ((ZP + 24) / 2 ^ 3 + 2147450880))
      by (rewrite <- shadow_of_div; exact C416).
    unfold idi_H2, pca_leave, di_dry2_mem. symex_pc_lit.
    symF_open s6a_segs idiLv_C 25%nat [false; true]
      [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0)]
      [(19, ELit 0); (9, EVar 32%nat); (7, EVar 33%nat); (5, EVar 34%nat); (6, EVar 35%nat); (17, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^34); (36%nat, 64); (37%nat, 2^64); (38%nat, 2^60)]
      NoRegions [FA; np1; hv1; 8 * hv1; bits1; retu; (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x3ed4))) Mb s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDD2" G end.
    exists R'. split; [hms Hms|].
    split; [regq HR (5%bv : reg)|]. split; [regq HR (17%bv : reg)|]. split; [regq HR (26%bv : reg)|].
    fr_done Hfr.
  Qed.
End Dry2.


Section End2.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA S t1 t2 hold b4 tb bku : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H29 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t1).
  Hypothesis H28 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t1 / 2 ^ 8).
  Hypothesis H12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t2).
  Hypothesis H14 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw b4.
  Hypothesis H31 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (tb + -64).
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hcb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t1 <= 15.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb4 : 0 <= b4 < 2 ^ 16.
  Hypothesis Htb : 0 <= tb < 2 ^ 8.
  Hypothesis Hback : 0 <= bku < 2 ^ 32.

  Hypothesis Hbk : - 2 ^ 31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 bku + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t1 < 2 ^ 31.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 544 <= S.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis ZS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176.
  Hypothesis C216 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 216) 8 (S + 7164).
  Hypothesis CBK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 7164) 4 bku.
  Hypothesis W7148 : forall x : word, S + 7164 <= bv_unsigned x < S + 7168 -> Mb x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.
  Hypothesis Rs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Definition idend2_mem : word -> option BvBase.byte :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 7164)) (Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 bku + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t1)).


  Lemma idend2 :
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idi_C2) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idi_T) idend2_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (b4 - (tb + -64)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t2)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold / 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t1)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 13; 14; 23]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof using C216 CBK H12 H14 H23 H25 H28 H29 H31 H9 HFA HS Hb4 Hback Hbk Hcb Hh Htb Rf Rs Rsh W7148 ZS.
    pose proof (code_bits_range t1) as Rcb. pose proof (here_w_range t1) as Rhw1. pose proof (here_w_range t2) as Rhw2.
    assert (Rhs : 0 <= here_w t1 / 2 ^ 8 < 2 ^ 24)
      by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (BBk : 0 <= (S + 7164) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    unfold SHB in H25.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold idi_C2, idi_T, idend2_mem. symex_pc_lit.
    symF_open s6a_segs idiT_C 30%nat [true; true; true]
      [RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat)]
      [(29, EVar 32%nat); (28, EVar 33%nat); (12, EVar 34%nat); (14, EVar 35%nat);
       (31, EAdd (EVar 36%nat) (ELit (-64))); (23, EVar 37%nat); (9, EVar 38%nat); (21, ELit 2147450880)]
      [(32%nat, 16); (33%nat, 2^24); (34%nat, 2^32); (35%nat, 2^16); (36%nat, 2^8); (37%nat, 2^64); (38%nat, 2^59);
       (39%nat, 2^48); (40%nat, 2^32)]
      NoRegions [code_bits t1; here_w t1 / 2 ^ 8; here_w t2; b4; tb; hold; FA; S + 7164; bku]
      NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x3fa4))) Mb s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_cut_vb. 12-20: symF_go. 3-11: symF_go.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: try idx2.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).

    all: try (rewrite szwrap32_add_small by lia; reflexivity).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDE2" G end.
    exists R'. split; [hms Hms|].
    split; [regq HR (14%bv : reg)|]. split; [regq HR (13%bv : reg)|]. split; [regq HR (23%bv : reg)|].
    fr_done Hfr.
  Qed.
End End2.
End FXG.

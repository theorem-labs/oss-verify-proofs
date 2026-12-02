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

Local Ltac symF_untag := lazymatch goal with |- symF_todo _ ?G => change G; cbv beta iota; symex_cbn end.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Di2a0.
Import ListNotations.
Local Open Scope Z_scope.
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
    fr_done Hfr. Local Ltac symF_untag0 := lazymatch goal with |- symF_todo _ ?G => change G end. Local Ltac acc_np := eapply (rng_acc_litZ RNG P L np 1%nat 1); [exact FpP | reflexivity | apply Z.le_refl | clear - Hx; lia]. Local Ltac acc_npsh := eapply (rng_acc_litZ RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1) (np / 2 ^ 3 + 2147450880) 1%nat 1); [exact FpPs | reflexivity | apply Z.le_refl | clear - Hx HP HL; Z.div_mod_to_equations; lia].


  Lemma idpull2_f : forall hit : bool, hit = false ->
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
    intros hit Eh Ht. subst hit. pre_a. assert (Hh' : 0 <= hold + byte * 2 ^ b < 2 ^ 56) by (clear - Hh Hby Hb Hb2; nia). assert (Hbb : 0 <= byte * 2 ^ b < 2 ^ 64) by (clear - Hh Hby Hb Hb2; nia). pre_c.
    destruct (sh_byte s6a_segs Mb P L np Zp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k & Hk & Hok & Rk).
    unfold idi_C2, di_pull2_mem, here_w. unfold ls_idx2 in *. assert (Eix : forall m, m = 2 ^ 32 -> (zaluw ALU_SRL (Z.land (zalu ALU_SLL byte b + hold) (Z.ones (code_bits (tab i) + code_op (tab i)))) (code_bits (tab i)) + code_val (tab i)) mod m = code_val (tab i) + Z.shiftr (BITSv (hold + byte * 2 ^ b) (code_bits (tab i) + code_op (tab i))) (code_bits (tab i))) by (intros m ->; idx2; reflexivity).
    destruct (Z.eq_dec k 0) as [E0 | Hk0]; try subst k.
    - pull_open [true; true; true; false; true; true; false; false; false]
        [RVal (ELit 0); RVal (EVar 33%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (ELit 0);
         RVal (EVar 43%nat); RVal (EVar 44%nat)] 0 R' HR Hfr Hms.
      6: symF_cut_acc.
      15: (symF_untag0; cbv beta iota; symex_cbn; rewrite ?(Eix _ eq_refl); try symexF_acc).
      14: (symF_untag0; cbv beta iota; symex_cbn; rewrite ?(Eix _ eq_refl); try symexF_acc).
      13: (symF_untag0; cbv beta iota; symex_cbn; rewrite ?(Eix _ eq_refl); try symexF_acc).
      12: (symF_untag0; cbv beta iota; symex_cbn; rewrite ?(Eix _ eq_refl); try symexF_acc).
      11: symF_go.
      10: symF_go.
      9: symF_go.
      8: (symF_untag0; cbv beta iota; symex_cbn; acc_np).
      7: symF_go.
      6: (symF_untag0; cbv beta iota; symex_cbn; acc_npsh).
      5: symF_cut_sok.
      11: symF_go.
      10: (symF_untag0; try (split; [lia|]); try (split; [lia|])).
      9: (symF_untag0; try (split; [lia|]); try (split; [lia|])).
      8: (symF_untag0; try (split; [lia|]); try (split; [lia|])).
      7: symF_go.
      6: symF_go.
      5: symF_go.
      4: symF_ob_fb.
      3: symF_cut_vb.
      30: symF_go.
      29: symF_go.
      28: symF_go.
      27: symF_go.
      26: symF_go.
      25: symF_go.
      24: symF_go.
      23: symF_go.
      22: symF_go.
      21: symF_go.
      20: symF_go.
      19: symF_go.
      18: symF_go.
      17: symF_go.
      16: symF_go.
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
      2: symF_ob_pins.
      1: symF_cut_sc.
      20: symF_go.
      19: symF_go.
      18: symF_go.
      17: symF_go.
      16: symF_go.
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
      13: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      12: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      11: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      10: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      9: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      8: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      7: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      6: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      5: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      4: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      3: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      2: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      1: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDP2M0" G end.
      exists R'. split; [hms Hms|]. split; [regq HR (23%bv : reg)|]. split; [regq HR (22%bv : reg)|]. split; [regq HR (19%bv : reg)|]. split; [regq HR (11%bv : reg)|]. split; [regq HR (31%bv : reg)|]. split; [regq HR (12%bv : reg)|]. split; [regq HR (25%bv : reg)|]. split; [regq HR (26%bv : reg)|]. fr_done Hfr.
    - pose proof (addr_slow1 np k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      pull_open [true; true; true; true; true; true; true; false; false; false]
        [RVal (EVar 45%nat); RVal (EVar 33%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0);
         RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 44%nat)] k R' HR Hfr Hms.
      6: symF_cut_acc.
      15: (symF_untag0; cbv beta iota; symex_cbn; rewrite ?(Eix _ eq_refl); try symexF_acc).
      14: (symF_untag0; cbv beta iota; symex_cbn; rewrite ?(Eix _ eq_refl); try symexF_acc).
      13: (symF_untag0; cbv beta iota; symex_cbn; rewrite ?(Eix _ eq_refl); try symexF_acc).
      12: (symF_untag0; cbv beta iota; symex_cbn; rewrite ?(Eix _ eq_refl); try symexF_acc).
      11: symF_go.
      10: symF_go.
      9: symF_go.
      8: (symF_untag0; cbv beta iota; symex_cbn; acc_np).
      7: symF_go.
      6: (symF_untag0; cbv beta iota; symex_cbn; acc_npsh).
      5: symF_cut_sok.
      11: symF_go.
      10: (symF_untag0; try (split; [lia|]); try (split; [lia|])).
      9: (symF_untag0; try (split; [lia|]); try (split; [lia|])).
      8: (symF_untag0; try (split; [lia|]); try (split; [lia|])).
      7: symF_go.
      6: symF_go.
      5: symF_go.
      4: symF_ob_fb.
      3: symF_cut_vb.
      30: symF_go.
      29: symF_go.
      28: symF_go.
      27: symF_go.
      26: symF_go.
      25: symF_go.
      24: symF_go.
      23: symF_go.
      22: symF_go.
      21: symF_go.
      20: symF_go.
      19: symF_go.
      18: symF_go.
      17: symF_go.
      16: symF_go.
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
      2: symF_ob_pins.
      1: symF_cut_sc.
      21: symF_go.
      20: symF_go.
      19: symF_go.
      18: symF_go.
      17: symF_go.
      16: symF_go.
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
      13: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      12: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      11: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      10: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      9: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      8: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      7: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      6: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      5: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      4: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      3: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      2: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      1: (try exact Rk; rewrite ?(Eix _ eq_refl); allside_fast TAB).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDP2MK" G end.
      exists R'. split; [hms Hms|]. split; [regq HR (23%bv : reg)|]. split; [regq HR (22%bv : reg)|]. split; [regq HR (19%bv : reg)|]. split; [regq HR (11%bv : reg)|]. split; [regq HR (31%bv : reg)|]. split; [regq HR (12%bv : reg)|]. split; [regq HR (25%bv : reg)|]. split; [regq HR (26%bv : reg)|]. fr_done Hfr.
  Qed.
End Pull2.
End FXG.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DS6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DKBase6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesRod6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesApi6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TrApi6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflBlkApi6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflBlkApi6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZsPtrsZin0S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKit6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import CalleeFk6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKitA6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TrSmallApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKitF6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflStgAE.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DKitDAE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflApiF6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DflA6a_1E.
Import DflA6a_1E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL. #[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast. Local Ltac Z.euclidean_division_equations_cleanup ::= idtac. Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.ds_ptrs) (zp : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zs_ptrs) (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (K : Z).
Local Abbreviation W := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p).
Local Abbreviation PV := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p).
Local Abbreviation HD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_head p).
Local Abbreviation PB := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p).
Local Abbreviation strm := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_strm p).
Local Abbreviation INP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zp_in zp).
Local Abbreviation OUTB := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zp_out zp).
Local Abbreviation ws := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_size ds).
Local Abbreviation hs := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_hash_size ds).
Local Abbreviation lbs := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_lit_bufsize ds).
Local Abbreviation PBL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_lit_bufsize ds * 4).
Local Abbreviation OLEN0 := (Z.of_nat (length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm ds)))).
Local Abbreviation AV0 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm ds)).
Local Abbreviation SP := (sp - 256).
Local Abbreviation FR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.DEFL_FR6a.
Hypothesis HA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitA6aE.DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitF6aE.DKF RNG K S sp p zp ds.
Let HH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DKH ROM mem S p zp ds flush ra sp K FR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitA6aE.dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitA6aE.AF6a S p zp ds sp K FR).
Let HL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflBlkApi6a.ZRH6a K mem S sp p (ZsPtrsZin0S.zin0 zp) ds := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflBlkApi6aE.ZRH6aE_L _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HI0 : arr_len (cs_input (ds_strm ds)) = 0 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflBlkApi6aE.ZRH6aE_I0 _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HWF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflSlow6_1_free.DWF ds := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Lemma FRf : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (sp - K) K.
Proof using HF. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo).
Proof using HF. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRis : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo).
Proof using HF. exact (dkf_imgsh _ _ _ _ _ _ _ HF). Qed.
Lemma FRs : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 5968.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRp : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG PB PBL.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG strm 112.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HF HH.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof using HF HWF.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof using HF HH.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.
Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.
Local Ltac acc_by H := eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_strm p] => eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p] => eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | div_lia0]
      end
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_strm p] => acc_by FRz
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.
Lemma AF_wbytes_topD : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw b) bs).
Proof using HL.
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. unfold DEFL_FR6a in *. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    rewrite ZRF_zin0_6a. unfold ZRF. cbn [in_franges]. left. unfold DEFL_FR6a in *. lia.
Qed.
Local Ltac spill_rd :=
  lazymatch goal with
  | |- exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn sg m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) n = Some (Z_to_le_bytes n _) |- _ =>
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.symex_read_le; [exact H |];
          rewrite Z.mod_small; [reflexivity |];
          repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
      end
  end.
Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap_small 32) by lia); repeat (rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?rs ?r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw _ |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?rs ?r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?rs ?r = ?w |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | symexF_acc
            | spill_rd ].
Definition dfVBA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].
Local Ltac run_cfg C0 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dfVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in C0 in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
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
Local Ltac sfo_acc_e := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac sfo_sc_e := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sfo_vb_e := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_sok_e := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac sfo_sok_r := try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.StepTac.vm_eval (bv_unsigned pcw) end in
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
Local Ltac run_cfgO C0 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dfVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in C0 in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom] =>
    symexF_open s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].
Lemma cell_write_same_eqD : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw b) (Z_to_le_bytes w v')) a w v.
Proof using . intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DflA6a_1E.land7_4D by lia; reflexivity
        | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DflA6a_1E.mod8_offD by assumption; reflexivity
        | repeat (rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | let E := fresh "E" in
          assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5)
            by (pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH); lia);
          destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity
        | apply bv_eq; vm_compute; reflexivity ].
Lemma cell_wo_offD : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (B + c1)) bs) (B + c2) w2 v.
Proof using .
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.
Lemma cell_wo_off0D : forall M (B c2 : Z) (w2 : nat) bs v,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw B) bs) (B + c2) w2 v.
Proof using .
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offD; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.
Local Ltac frame_cells :=
  repeat (first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BuildTreeLib.cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqD; [reflexivity | val_eq | lia | cbn; lia]
                | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BuildTreeLib.cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 256, HB1 : sp - 256 + 256 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.
Local Ltac own_agree :=
  repeat (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out_wbytes; [| lia | rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn; lia
                                 | rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.sub_franges_here; lia]);
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out_refl.
Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.apart, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflBlkApi6_free.zr_regions in H; cbn [nth fst snd ZsPtrsZin0S.zin0 ZSLayout.zp_in ZSLayout.zp_out] in H; rewrite ?ZsPtrsZin0S.zin0_out in H; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zsl_SIZE in H.
Lemma wbytes_localD : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m a bs x = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m' a bs x.
Proof using .
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.
Lemma DI_st_top2D : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) bs) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) bs) X.
Proof using HL.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold DEFL_FR6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DEFL_FR6a; lia | lia]|].
  split; [| exact HS3]. unfold RZ.
  split; [apartF 0%nat 2%nat A; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 0%nat 3%nat A; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 0%nat 4%nat A; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 0%nat 6%nat A; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apply zsl_input_nil_6a; rewrite Ein; exact HI0|].
  split; [apartF 0%nat 7%nat A; unfold zsl_outA6a in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  unfold RZmisc.
  split; [apply (trees_rod_clear_wr R6a _ _ HRC); (apply wr_ok_wbytes; [apply wr_ok_refl | intros x Hx; apply MF; lia | lia | lia])|].
  split.
  { refine (rom_agree6a ROM [(a, Z.of_nat (length bs))] m _ HRL HRD _ _).
    - apply agree_out_wbytes; try lia; [apply agree_out_refl | apply sub_franges_here; lia].
    - intros x Hx. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x). rewrite ZRF_zin0_6a. unfold ZRF. cbn [in_franges]. lia. }
  split; [intros x Hx; apply wbytes_localD; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
  intros x Hx. apply wbytes_grows. exact (HGR x Hx).
Qed.
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitA6aE.AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_top2D mb M1 X a bs H1 ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.DEFL_FR6a; lia)
                        ltac:(rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topD M1 a bs H1' ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.DEFL_FR6a; lia)
                        ltac:(rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.
Local Abbreviation BRm := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.BR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_l_desc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_d_desc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_bl_desc
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.Fd S p zp ds sp K) mem S p PBL).
Local Ltac other9D A := apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells_write_other; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; try (cbn; lia); exact A.
Local Ltac scalar_headD UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.BR, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE in *;
  split; [apply UPD; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE; try lia; exact A|];
  split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_arrays in *; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.arrays_write_gap; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9D D|];
  split; [dsred; exact E|];
  split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out_wbytes; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; try (cbn; lia);
          [exact G | intros x Hx; apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.HFS_d S p zp ds sp K); cbn in Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE; lia]|];
  split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped_wbytes; exact H|]; split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped_wbytes; exact I|];
  intros x Hx; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.StoreOk.wbytes_grows; exact (J x Hx).
Lemma BR_st_statusD : forall m s v, BRm m s -> BRm (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 v)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_status s v).
Proof using HH. scalar_headD (dsl_upd_status s6a_segs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_l_desc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_d_desc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_bl_desc). Qed.
Lemma BR_st_wrapD : forall m s v, BRm m s -> BRm (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 48)) (Z_to_le_bytes 4 v)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_wrap s v).
Proof using HH. scalar_headD (dsl_upd_wrap s6a_segs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_l_desc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_d_desc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_bl_desc). Qed.
Lemma BR_st_last_flushD : forall m s v, BRm m s -> BRm (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 76)) (Z_to_le_bytes 4 v)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_last_flush s v).
Proof using HH. scalar_headD (dsl_upd_last_flush s6a_segs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_l_desc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_d_desc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_bl_desc). Qed.
Local Ltac di_scalarD BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].
Lemma DI_st_statusD : forall m1 m X v a, DI m1 m X -> a = S + 8 -> DI m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) (Z_to_le_bytes 4 v)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_status X v).
Proof using HH. di_scalarD BR_st_statusD. Qed.
Lemma DI_st_wrapD : forall m1 m X v a, DI m1 m X -> a = S + 48 -> DI m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) (Z_to_le_bytes 4 v)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_wrap X v).
Proof using HH. di_scalarD BR_st_wrapD. Qed.
Lemma DI_st_last_flushD : forall m1 m X v a, DI m1 m X -> a = S + 76 ->
  DI m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) (Z_to_le_bytes 4 v)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_last_flush X v).
Proof using HH. di_scalarD BR_st_last_flushD. Qed.
Lemma zsl_upd_msgD : forall mem' strm' p' S' st v,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zsl_scalars OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs mem' strm' p' S' st -> 0 <= strm' -> strm' + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zsl_SIZE <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zsl_scalars OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes mem' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (strm' + 48)) (Z_to_le_bytes 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zp_msg p' v))) strm' p' S' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cset_msg st v).
Proof using .
  intros mem' strm' p' S' st v H HS0 HS1.
  exact (fields_write_field s6a_segs mem' strm' _ _ zsl_SIZE 6 48 8%nat (zp_msg p' v) H eq_refl
           ltac:(vm_compute; reflexivity) zsl_layout_within HS0 HS1).
Qed.
Lemma cset_msg_ioD : forall st v,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cset_msg st v) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_input st /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cset_msg st v) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_out_rev st /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cset_msg st v) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_avail_out st.
Proof using . intros st v. destruct st; repeat split; reflexivity. Qed.
Lemma DI_st_msgD : forall m1 m X v a, DI m1 m X -> a = strm + 48 ->
  DI m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) (Z_to_le_bytes 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zp_msg zp v))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_strm X (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cset_msg (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm X) v)).
Proof using HH.
  intros m1 m X v a HDI ->. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_msg_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_msgD m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.
Lemma cset_adler_ioD : forall st v,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cset_adler st v) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_input st /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cset_adler st v) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_out_rev st /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cset_adler st v) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_avail_out st.
Proof using . intros st v. destruct st; repeat split; reflexivity. Qed.
Lemma DI_st_adlerD : forall m1 m X v a, DI m1 m X -> a = strm + 96 -> 0 <= v < 2 ^ 64 ->
  DI m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) (Z_to_le_bytes 8 v)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_strm X (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cset_adler (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm X) v)).
Proof using HH.
  intros m1 m X v a HDI -> Hv. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_adler_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_adler s6a_segs m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.
Local Ltac the_DI := match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitA6aE.AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac gd_fin :=
  lazymatch goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-NM1" g; fail end.
Local Ltac dreg_in := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.dreg_of; cbv zeta; cbn [app In]; repeat (first [left; reflexivity | right]).
Definition dfCN1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflate + 0x1c60)); (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflate + 0x1d50)); (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflate + 0x1e60));
       (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflate + 0x1f38)); (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflate + 0x2c08)); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_crc32_z;
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_flush_pending] [].
Definition NFC (m : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (SP + 40) 8 (strm + 96)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (SP + 48) 8 ((strm + 96) / 2 ^ 3 + 2147450880).
Definition nregs_of : list (reg * Z) :=
  [(2%bv, SP); (21%bv, 2147450880); (19%bv, S); (8%bv, S + 40);
   (23%bv, (S + 56) / 2 ^ 3 + 2147450880); (27%bv, S + 24); (26%bv, S + 16); (18%bv, S + 64);
   (24%bv, (S + 24) / 2 ^ 3 + 2147450880); (20%bv, (S + 16) / 2 ^ 3 + 2147450880);
   (22%bv, (S + 64) / 2 ^ 3 + 2147450880); (25%bv, (strm + 96) / 2 ^ 3 + 2147450880); (9%bv, strm + 96)].
Definition NREGS (R : bvmap 5 word) : Prop := forall r v, In (r, v) nregs_of -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw v.
Definition nreg_of (beg : Z) : list (reg * Z) := nregs_of ++ [(12%bv, beg)].
Definition NREG (beg : Z) (R : bvmap 5 word) : Prop := forall r v, In (r, v) (nreg_of beg) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw v.
Lemma NREG_S : forall beg R, NREG beg R -> NREGS R.
Proof using . intros beg R H r v Hin. apply H. unfold nreg_of. apply in_or_app. left. exact Hin. Qed.
Lemma NREG_of_S : forall beg R, NREGS R -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw beg -> NREG beg R.
Proof using .
  intros beg R H H12 r v Hin. unfold nreg_of in Hin. apply in_app_or in Hin as [Hin|[Hin|[]]].
  - exact (H r v Hin).
  - injection Hin as <- <-. exact H12.
Qed.
Local Ltac nregs_in := unfold nregs_of; cbn [In]; repeat (first [left; reflexivity | right]).
Lemma frame_keepN : forall m M (regs0 : bvmap 5 word),
  (forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m a w v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M a w v) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.FRMSD sp m regs0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.SPLD S p flush sp m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.SPLD176 S sp m -> NFC m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.SPLD S p flush sp M /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.SPLD176 S sp M /\ NFC M.
Proof using .
  intros m M regs0 T HFR HSPL H176 HNF.
  assert (Tc : forall c (w : nat) v, 0 <= c -> c + Z.of_nat w <= 256 ->
                 cell s6a_segs m (sp - 256 + c) w v -> cell s6a_segs M (sp - 256 + c) w v)
    by (intros c w v H0 H1 Hc; apply T; [lia | lia | exact Hc]).
  clear T. unfold FRMSD, SPLD, SPLD176, NFC, DEFL_FR6a in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat split; (apply Tc; [vm_compute; congruence | vm_compute; congruence | assumption]).
Qed.
Local Ltac nreg_out HR Hfr :=
  unfold NREG, nreg_of, nregs_of; let r := fresh "r" in let v := fresh "v" in let Hin := fresh "Hin" in
  intros r v Hin; cbn [In app] in Hin;
  repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; reg1 HR Hfr|]); destruct Hin.
Local Ltac dreg_out HR Hfr :=
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.dregA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.dreg_of; cbv zeta; let r := fresh "r" in let v := fresh "v" in let Hin := fresh "Hin" in
  intros r v Hin; cbn [app In] in Hin;
  repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; reg1 HR Hfr|]); destruct Hin.
Local Ltac open_nregs HN rg :=
  assert (G2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr rg 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw SP) by (apply HN; nregs_in);
  assert (G21 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr rg 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2147450880) by (apply HN; nregs_in);
  assert (G19 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr rg 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw S) by (apply HN; nregs_in);
  assert (G8 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr rg 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 40)) by (apply HN; nregs_in);
  assert (G23 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr rg 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3 + 2147450880)) by (apply HN; nregs_in);
  assert (G27 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr rg 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 24)) by (apply HN; nregs_in);
  assert (G26 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr rg 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 16)) by (apply HN; nregs_in);
  assert (G18 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr rg 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 64)) by (apply HN; nregs_in);
  assert (G24 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr rg 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((S + 24) / 2 ^ 3 + 2147450880)) by (apply HN; nregs_in);
  assert (G20 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr rg 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((S + 16) / 2 ^ 3 + 2147450880)) by (apply HN; nregs_in);
  assert (G22 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr rg 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((S + 64) / 2 ^ 3 + 2147450880)) by (apply HN; nregs_in);
  assert (G25 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr rg 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((strm + 96) / 2 ^ 3 + 2147450880)) by (apply HN; nregs_in);
  assert (G9 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr rg 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (strm + 96)) by (apply HN; nregs_in).
Local Ltac fcells :=
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 256) by lia; assert (HB1 : sp - 256 + 256 <= 2 ^ 64) by lia;
  repeat split; frame_cells.
Local Ltac open_z HDI HAF :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Hsc := fresh "Hsc" in let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _);
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in let MF := fresh "MF" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & _) & _); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped in MF;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitA6aE.dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HHI;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitA6aE.dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.DEFL_FR6a in HFK, HKF;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitA6aE.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & AS5 & AS6 & _);
  let B47S := fresh "B47S" in let B47z := fresh "B47z" in let B47p := fresh "B47p" in
  assert (B47S : S + 5968 <= 2 ^ 47) by (clear - AS1; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DS6.ds6_SIZE in AS1; lia);
  assert (B47z : strm + 112 <= 2 ^ 47) by (clear - AS6; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zsl_SIZE in AS6; lia);
  assert (B47p : PB + PBL <= 2 ^ 47) by (clear - AS5; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in AS5; lia);
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DS6.ds6_SIZE in AS1; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zsl_SIZE in AS6;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SPB := fresh "SPB" in let SST := fresh "SST" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zsl_SIZE in SSS, SST;
  let C16 := fresh "C16" in let C40 := fresh "C40" in let C8 := fresh "C8" in let C64 := fresh "C64" in
  let C56 := fresh "C56" in let C24 := fresh "C24" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_pending_buf _ _ _ _ Hsc) as C16; pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_pending _ _ _ _ Hsc) as C40;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_status _ _ _ _ Hsc) as C8; pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DKitDAE.ds6a_gzindexD _ _ _ _ Hsc) as C64;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DKitDAE.ds6a_gzheadD _ _ _ _ Hsc) as C56;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.fields_nth OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs _ S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24;
  let Z96 := fresh "Z96" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zsl_adler OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs _ _ _ _ _ Zs) as Z96;
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell in C16, C40, C8, C64, C56, C24, Z96;
  let A01 := fresh "A01" in let A05 := fresh "A05" in let A06 := fresh "A06" in
  let A15 := fresh "A15" in let A16 := fresh "A16" in let A56 := fresh "A56" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56.
Local Ltac open_fs HDI HSPL HFR :=
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Eo & Ho & _)) & _);
  pose proof HSPL as HSPL0;
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.SPLD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.DEFL_FR6a in HSPL;
  pose proof HSPL as (L56 & L64 & L72 & L80 & L88 & L96 & L104 & L112 & L120 & L136 & L144);
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell in L56, L64, L72, L80, L88, L96, L104, L112, L120, L136, L144;
  pose proof HFR as (F1 & F8 & F9 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27).
Local Ltac open_176 H176 :=
  pose proof H176 as L128; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.SPLD176, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.DEFL_FR6a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell in L128.
Local Ltac open_nfc HNF :=
  pose proof HNF as HNF0;
  unfold NFC in HNF;
  pose proof HNF as (N40 & N48);
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell in N40, N48.
Local Ltac mapped_strm HDI :=
  let HRZ' := fresh "HRZ'" in let HGRm := fresh "HGRm" in let T6 := fresh "T6" in
  pose proof HDI as (_ & HRZ' & _); pose proof HRZ' as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGRm) & _);
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T6; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflBlkApi6_free.ZRF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zsl_SIZE in T6;
  cbn [nth fst snd] in T6;
  pose proof (fun x Hx => HGRm x (T6 x Hx)) as MZm; cbv beta in MZm; clear T6.
Lemma opt_caseN : forall {A : Type} (o : option A), (exists a, o = Some a) \/ o = None.
Proof using . intros A [a|]; [left; exists a; reflexivity | right; reflexivity]. Qed.
Lemma dsl_upd_gzindexN : forall m' S' p' ds' v,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_scalars OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_l_desc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_d_desc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_bl_desc m' S' p' ds' ->
  0 <= S' -> S' + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_scalars OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_l_desc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_d_desc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_bl_desc
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S' + 64)) (Z_to_le_bytes 8 v)) S' p' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzindex ds' v).
Proof using .
  intros m' S' p' ds' v H HS0 HS1.
  exact (fields_write_field s6a_segs m' S' _ _ dsl_SIZE 8 64 8%nat v H eq_refl
           ltac:(vm_compute; reflexivity) dsl_layout_within HS0 HS1).
Qed.
Lemma BR_st_gzindexN : forall m s v, BRm m s -> BRm (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 64)) (Z_to_le_bytes 8 v)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzindex s v).
Proof using HH. scalar_headD dsl_upd_gzindexN. Qed.
Lemma DI_st_gzindexN : forall m1 m X v a, DI m1 m X -> a = S + 64 ->
  DI m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) (Z_to_le_bytes 8 v)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzindex X v).
Proof using HH. di_scalarD BR_st_gzindexN. Qed.
Lemma nm_crA : forall regs (regs0 : bvmap 5 word) m1 m Y v,
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.FRMSD sp m regs0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.SPLD S p flush sp m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.SPLD176 S sp m -> NFC m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (strm + 96) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((strm + 96) / 2 ^ 3 + 2147450880) ->
  0 <= v < 2 ^ 64 ->
  exists R M,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflate + 0x1d1c)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_flush_pending) : word) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_strm Y (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cset_adler (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm Y) v)) /\ AF M /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.SPLD S p flush sp M
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.SPLD176 S sp M /\ NFC M
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflate + 0x1d34)) : word)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [1; 10; 11]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HF HH.
  intros regs regs0 m1 m Y v HDI HAF HFR HSPL H176 HNF P2 P10 P9 P25 Hv. open_z HDI HAF. open_fs HDI HSPL HFR.
  open_176 H176. open_nfc HNF. mapped_strm HDI.
  run_cfgO dfCN1 [(2, EVar 33%nat); (10, EVar 36%nat); (9, EAdd (EVar 35%nat) (ELit 96));
                 (25, EAdd (EShr (EAdd (EVar 35%nat) (ELit 96)) 3) (ELit 2147450880))]
    20%nat [true]
    [RVal (ELit 0); RVal (EVar 35%nat)]
    [(36%nat, 2 ^ 64)] [v].
  6: (sfo_acc; side_closer). 5: (sfo_sok; side_closer). 4: (sfo_fb; side_closer). 3: (sfo_vb; side_closer). 2: (sfo_pins; side_closer). 1: (sfo_sc; side_closer).
  all: try solve [spill_rd].
  all: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep].
  all: gd_fin.
  pose proof (DI_st_adlerD m1 m Y v (strm + 96) HDI eq_refl Hv) as D1.
  pose proof (AF_wbytes _ _ _ _ _ _ _ _ _ _ _ HA (ds_strm Y) m (strm + 96) (Z_to_le_bytes 8 v) HAF
                ltac:(lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                ltac:(rewrite ?length_Z_to_le_bytes; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.GDo; do 6 apply sub_franges_later;
                      apply sub_franges_here; unfold zsl_SIZE; cbn; lia) ltac:(lia)) as G1.
  lazymatch type of Hms with mstepsF _ _ _ (mkst ?R _ ?M _) => exists R, M end.
  split; [exact Hms|]. split; [exact D1|]. split; [exact G1|].
  clear A05 A15 A16 A56.
  split; [unfold FRMSD, DEFL_FR6a; fcells|].
  split; [unfold SPLD, DEFL_FR6a; fcells|].
  split; [unfold SPLD176, DEFL_FR6a; fcells|].
  split; [unfold NFC, DEFL_FR6a; fcells|].
  split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.
Definition nm_pf_pc (Y : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) : word :=
  if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending Y =? 0 then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflate + 0x1d50)) : word) else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.pc_epiA.
Lemma nm_pfA : forall regs (regs0 : bvmap 5 word) m1 m Y,
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.FRMSD sp m regs0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.SPLD S p flush sp m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.SPLD176 S sp m -> NFC m ->
  NREGS regs -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending Y < 2 ^ 63 ->
  exists R M,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflate + 0x1d34)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (nm_pf_pc Y) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending Y =? 0 then Y else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_last_flush Y (-1)) /\ AF M /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.FRMSD sp M regs0
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.SPLD S p flush sp M /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.SPLD176 S sp M /\ NFC M
    /\ ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending Y =? 0) = true -> NREG 0 R)
    /\ ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending Y =? 0) = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw SP)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 3 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 3 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 4 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 4.
Proof using HF HH.
  intros regs regs0 m1 m Y HDI HAF HFR HSPL H176 HNF HN Hp. open_nregs HN regs. open_z HDI HAF.
  open_fs HDI HSPL HFR. open_176 H176. open_nfc HNF.
  unfold nm_pf_pc, pc_epiA.
  destruct (Z.eqb_spec (ds_pending Y) 0) as [E0|E0].
  - rewrite E0 in C40.
    run_cfgO dfCN1 [(2, EVar 33%nat); (21, ELit 2147450880); (19, EVar 32%nat); (8, EAdd (EVar 32%nat) (ELit 40));
                   (23, EAdd (EShr (EAdd (EVar 32%nat) (ELit 56)) 3) (ELit 2147450880));
                   (27, EAdd (EVar 32%nat) (ELit 24)); (26, EAdd (EVar 32%nat) (ELit 16));
                   (18, EAdd (EVar 32%nat) (ELit 64));
                   (24, EAdd (EShr (EAdd (EVar 32%nat) (ELit 24)) 3) (ELit 2147450880));
                   (20, EAdd (EShr (EAdd (EVar 32%nat) (ELit 16)) 3) (ELit 2147450880));
                   (22, EAdd (EShr (EAdd (EVar 32%nat) (ELit 64)) 3) (ELit 2147450880));
                   (25, EAdd (EShr (EAdd (EVar 35%nat) (ELit 96)) 3) (ELit 2147450880));
                   (9, EAdd (EVar 35%nat) (ELit 96))]
      20%nat [true; false]
      [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (ELit 0)]
      (@nil (nat * Z)) (@nil Z).
    6: (sfo_acc; side_closer). 5: (sfo_sok; side_closer). 4: (sfo_fb; side_closer). 3: (sfo_vb; side_closer). 2: (sfo_pins; side_closer). 1: (sfo_sc; side_closer).
    all: try solve [spill_rd].
    all: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep].
    all: gd_fin.
    exists R, m. split; [exact Hms|]. split; [exact HDI|]. split; [exact HAF|]. split; [exact HFR|].
    split; [exact HSPL0|]. split; [exact H176|]. split; [exact HNF0|].
    split; [intros _; nreg_out HR Hfr|]. split; [intros Hc; discriminate Hc|].
    split; [exact (Hfr 3%bv eq_refl) | exact (Hfr 4%bv eq_refl)].
  - run_cfgO dfCN1 [(2, EVar 33%nat); (21, ELit 2147450880); (19, EVar 32%nat); (8, EAdd (EVar 32%nat) (ELit 40))]
      30%nat [true; true; true]
      [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 36%nat);
       RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 76)) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EAdd (EVar 32%nat) (ELit 76))]
      [(36%nat, 2 ^ 63)] [ds_pending Y].
    6: (sfo_acc; side_closer). 5: sfo_sok_e. 8-9: (sfo_sok_r; side_closer). 5-7: (sfo_sok_r; side_closer). 4: (sfo_fb; side_closer). 3: (sfo_vb; side_closer). 2: (sfo_pins; side_closer). 1: sfo_sc_e. 6-9: (symex_auto; side_closer). 1-5: (symex_auto; side_closer).
    all: try solve [spill_rd].
    all: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep].
    all: gd_fin.
    all: lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ (wbytes _ (zw _) (Z_to_le_bytes 4 ?v)) _) =>
           try rewrite (DeflSlow6_1_free.Z_to_le_bytes_mod_eq 4 v (-1)) in Hms by reflexivity end.
    pose proof (DI_st_last_flushD m1 m Y (-1) (S + 76) HDI eq_refl) as D1.
    pose proof (AF_wbytes _ _ _ _ _ _ _ _ _ _ _ HA (ds_strm Y) m (S + 76) (Z_to_le_bytes 4 (-1)) HAF
                  ltac:(lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                  ltac:(rewrite ?length_Z_to_le_bytes; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.GDo; apply sub_franges_later;
                        apply sub_franges_here; unfold ds6_SIZE; cbn; lia) ltac:(lia)) as G1.
    lazymatch type of Hms with mstepsF _ _ _ (mkst ?R _ ?M _) => exists R, M end.
    split; [exact Hms|]. split; [exact D1|]. split; [exact G1|].
    clear A06 A15 A16 A56.
    split; [unfold FRMSD, DEFL_FR6a; fcells|].
    split; [unfold SPLD, DEFL_FR6a; fcells|].
    split; [unfold SPLD176, DEFL_FR6a; fcells|].
    split; [unfold NFC, DEFL_FR6a; fcells|].
    split; [intros Hc; discriminate Hc|].
    split; [intros _; split; reg1 HR Hfr|].
    split; [exact (Hfr 3%bv eq_refl) | exact (Hfr 4%bv eq_refl)].
Qed.
Lemma nm_e2A : forall regs (regs0 : bvmap 5 word) m1 m Y v,
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.FRMSD sp m regs0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.SPLD S p flush sp m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.SPLD176 S sp m -> NFC m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 40) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (strm + 96) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((strm + 96) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 64) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((S + 64) / 2 ^ 3 + 2147450880) -> 0 <= v < 2 ^ 64 ->
  exists R M,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflate + 0x1f00)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.dstg_pc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.D_COM) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_status (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzindex (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_strm Y (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cset_adler (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm Y) v)) 0) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.COMMENT_STATE)
    /\ AF M /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.SPLD S p flush sp M /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.SPLD176 S sp M
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.dregA S p flush sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.D_COM (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_status (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_gzindex (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_strm Y (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cset_adler (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm Y) v)) 0) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.COMMENT_STATE) R
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 3 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 3 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 4 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 4.
Proof using HF HH.
  intros regs regs0 m1 m Y v HDI HAF HFR HSPL H176 HNF P2 P21 P19 P8 P10 P23 P20 P18 P22 Hv. open_z HDI HAF.
  open_fs HDI HSPL HFR. open_176 H176. open_nfc HNF. mapped_strm HDI.
  unfold dstg_pc.
  run_cfgO dfCN1 [(2, EVar 33%nat); (21, ELit 2147450880); (19, EVar 32%nat); (8, EAdd (EVar 32%nat) (ELit 40));
                 (10, EVar 36%nat); (23, EAdd (EVar 35%nat) (ELit 96));
                 (20, EAdd (EShr (EAdd (EVar 35%nat) (ELit 96)) 3) (ELit 2147450880));
                 (18, EAdd (EVar 32%nat) (ELit 64));
                 (22, EAdd (EShr (EAdd (EVar 32%nat) (ELit 64)) 3) (ELit 2147450880))]
    30%nat [true; true; false]
    [RVal (ELit 0); RVal (ELit 0); RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880));
     RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 8))]
    [(36%nat, 2 ^ 64)] [v].
  6: (sfo_acc; side_closer). 5: sfo_sok_e. 10-13: (sfo_sok_r; side_closer). 7-9: (sfo_sok_r; side_closer). 5-6: (sfo_sok_r; side_closer). 4: (sfo_fb; side_closer). 3: (sfo_vb; side_closer). 2: (sfo_pins; side_closer). 1: sfo_sc_e. 9-13: (symex_auto; side_closer). 8: (symex_auto; side_closer). 1-7: (symex_auto; side_closer).
  all: try solve [spill_rd].
  all: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep].
  all: gd_fin.
  pose proof (DI_st_adlerD m1 m Y v (strm + 96) HDI eq_refl Hv) as D1.
  pose proof (DI_st_gzindexN m1 _ _ 0 (S + 64) D1 eq_refl) as D2.
  pose proof (DI_st_statusD m1 _ _ 91 (S + 8) D2 eq_refl) as D3.
  pose proof (AF_wbytes _ _ _ _ _ _ _ _ _ _ _ HA (ds_strm Y) m (strm + 96) (Z_to_le_bytes 8 v) HAF
                ltac:(lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                ltac:(rewrite ?length_Z_to_le_bytes; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.GDo; do 6 apply sub_franges_later;
                      apply sub_franges_here; unfold zsl_SIZE; cbn; lia) ltac:(lia)) as G1.
  pose proof (AF_wbytes _ _ _ _ _ _ _ _ _ _ _ HA (ds_strm Y) _ (S + 64) (Z_to_le_bytes 8 0) G1
                ltac:(lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                ltac:(rewrite ?length_Z_to_le_bytes; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.GDo; apply sub_franges_later;
                      apply sub_franges_here; unfold ds6_SIZE; cbn; lia) ltac:(lia)) as G2.
  pose proof (AF_wbytes _ _ _ _ _ _ _ _ _ _ _ HA (ds_strm Y) _ (S + 8) (Z_to_le_bytes 4 91) G2
                ltac:(lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                ltac:(rewrite ?length_Z_to_le_bytes; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.GDo; apply sub_franges_later;
                      apply sub_franges_here; unfold ds6_SIZE; cbn; lia) ltac:(lia)) as G3.
  lazymatch type of Hms with mstepsF _ _ _ (mkst ?R _ ?M _) => exists R, M end.
  split; [exact Hms|]. split; [exact D3|]. split; [exact G3|].
  clear A05 A15 A16 A56.
  split; [unfold FRMSD, DEFL_FR6a; fcells|].
  split; [unfold SPLD, DEFL_FR6a; fcells|].
  split; [unfold SPLD176, DEFL_FR6a; fcells|].
  split; [dreg_out HR Hfr|].
  split; [exact (Hfr 3%bv eq_refl) | exact (Hfr 4%bv eq_refl)].
Qed.
Variable L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
Variables (G E N C : Z) (gzh : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header).
Hypothesis HGX : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflApiF6aE.gzx_cellsA mem G E N C gzh.
Hypothesis HGA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflApiF6aE.gzx_apartA S p zp ds sp K L G E N C gzh.
Hypothesis HGS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflPremA.gzx_shA mem RNG G E N C gzh.
Let FRg : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG G 80 := ltac:(pose proof HGS as ((_ & _ & H & _) & _); exact H).
Let FRgd : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (G / 2 ^ 3 + 2147450880) ((G + 80 - 1) / 2 ^ 3 - G / 2 ^ 3 + 1) :=
  ltac:(pose proof HGS as ((_ & _ & _ & H) & _); pose proof HGX as (G0 & _);
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitF6aE.wsr_divK RNG G 80 ltac:(lia) ltac:(lia) H)).
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_strm p] => eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p] => eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [G] => eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ FRgd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | div_lia0]
      end
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_strm p] => acc_by FRz
      | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p] => acc_by FRp
      | context [G] => acc_by FRg
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.
Local Ltac open_rec HDI m1 m Y :=
  let DA := fresh "DA" in
  assert (DA : forall o (w : nat), In (o, Z.of_nat w) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflApiF6aE.gzx_rcellsA ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DeflBlkApi6_free.ZRF K S sp p zp ds) (G + o) (Z.of_nat w))
    by (intros o w Hin; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DKitDAE.disj_zrf_of_gzxD; pose proof HGA as (AG & _); exact (AG o (Z.of_nat w) Hin));
  let SG := fresh "SG" in let WG := fresh "WG" in
  pose proof HGS as ((SG & WG & _ & _) & _);
  let WG1 := fresh "WG1" in
  assert (WG1 : G + 80 <= 2 ^ 47) by (destruct WG as (WG' & _); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in WG'; lia);
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DKitDAE.shz_mD ROM mem S p zp ds flush ra sp K HA m1 m Y) in SG; [| exact HDI | lia | lia | exact WG1];
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DKitDAE.shz_shz0D in SG; [| rewrite Zplus_mod; match goal with H : G mod 8 = 0 |- _ => rewrite H end; reflexivity
                                | lia | lia];
  clear WG.
Definition nm_ent_pc : word :=
  match OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gzh_name gzh with None => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.dstg_pc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.D_COM | Some _ => ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflate + 0x1c60)) : word) end.
Lemma nm_entA : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.FRMSD sp m regs0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.SPLD S p flush sp m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.SPLD176 S sp m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.dregA S p flush sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.D_NAME X regs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_gzhead X = G -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending X < 2 ^ 31 ->
  exists R M m1',
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.dstg_pc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.D_NAME) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R nm_ent_pc M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(SP, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.DEFL_FR6a)] m1 m1' /\ AF M /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.SPLD S p flush sp M /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.SPLD176 S sp M
    /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gzh_name gzh = None -> m1' = m1 /\ DI m1' M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_status X OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.COMMENT_STATE)
                               /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.dregA S p flush sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.D_COM (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_status X OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.COMMENT_STATE) R)
    /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gzh_name gzh <> None -> DI m1' M X /\ NFC M /\ NREG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending X) R
                               /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(SP, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflStgAE.DEFL_FR6a)] m M /\ (forall x, m x <> None -> M x <> None))
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 3 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 3 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 4 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 4.
Proof using FRg FRgd HF HGA HL.
  intros regs regs0 m1 m X HDI HAF HFR HSPL H176 HREG EG Hp.
  unfold dregA in HREG.
  assert (P2 : getr regs 2 = zw SP) by (apply HREG; dreg_in).
  assert (P21 : getr regs 21 = zw 2147450880) by (apply HREG; dreg_in).
  assert (P19 : getr regs 19 = zw S) by (apply HREG; dreg_in).
  assert (P8 : getr regs 8 = zw (S + 40)) by (apply HREG; dreg_in).
  clear HREG.
  open_z HDI HAF. open_fs HDI HSPL HFR. open_176 H176.
  pose proof HGX as (Gp0 & Gp1 & Gp8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & CN & RN & _ & _ & _ & _ & _ & SN & _).
  open_rec HDI m1 m X.
  (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DKitDAE.cell_mD ROM mem S p zp ds sp K m1 m X) in CN); [| exact HDI | (apply (DA 40 8%nat); cbn; repeat (first [left; reflexivity | right])) | lia | (cbn; lia)].
  rewrite EG in C56. unfold cell in CN.
  unfold nm_ent_pc, dstg_pc.
  destruct (opt_caseN (gzh_name gzh)) as [(l & EN)|EN]; rewrite EN in SN |- *.
  - destruct SN as (N0 & N1 & _).
    run_cfgO dfCN1 [(2, EVar 33%nat); (21, ELit 2147450880); (19, EVar 32%nat); (8, EAdd (EVar 32%nat) (ELit 40))]
      60%nat [true; true; true; true; false; true]
      [RVal (EAdd (EVar 32%nat) (ELit 56)); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat);
       RVal (EVar 35%nat); RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880));
       RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 38%nat)]
      [(36%nat, 2 ^ 64 - 80); (37%nat, 2 ^ 64); (38%nat, 2 ^ 31)] [G; N; ds_pending X].
    6: sfo_acc_e. 14-19: ((try symexF_acc); side_closer). 6-13: ((try symexF_acc); side_closer). 5: sfo_sok_e. 11-12: (sfo_sok_r; side_closer). 10: (sfo_sok_r; side_closer). 7-9: (sfo_sok_r; side_closer). 5-6: (sfo_sok_r; side_closer). 4: (sfo_fb; side_closer). 3: (sfo_vb; side_closer). 2: (sfo_pins; side_closer). 1: sfo_sc_e. 14-16: (symex_auto; side_closer). 13: (symex_auto; side_closer). 12: (symex_auto; side_closer). 11: (symex_auto; side_closer). 1-10: (symex_auto; side_closer).
    all: try solve [spill_rd].
    all: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep].
    all: gd_fin.
    clear_aparts.
    lazymatch type of Hms with mstepsF _ _ _ (mkst ?R _ ?M _) =>
      dia_top HDI HAF M;
      lazymatch goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ => exists R, M, mb end
    end.
    split; [exact Hms|].
    split; [unfold DEFL_FR6a; own_agree|].
    split; [the_AF|].
    split; [unfold FRMSD, DEFL_FR6a; fcells|].
    split; [unfold SPLD, DEFL_FR6a; fcells|].
    split; [unfold SPLD176, DEFL_FR6a; fcells|].
    split; [intros Hc; discriminate Hc|].
    split; [intros _; split; [the_DI|]; split; [unfold NFC, DEFL_FR6a; fcells|]; split; [nreg_out HR Hfr|];
            split; [unfold DEFL_FR6a; own_agree | let x := fresh "x" in let Hx := fresh "Hx" in
                                                     intros x Hx; repeat apply wbytes_grows; exact Hx]|].
    split; [exact (Hfr 3%bv eq_refl) | exact (Hfr 4%bv eq_refl)].
  - cbn in SN. rewrite SN in CN.
    run_cfgO dfCN1 [(2, EVar 33%nat); (21, ELit 2147450880); (19, EVar 32%nat); (8, EAdd (EVar 32%nat) (ELit 40))]
      60%nat [true; true; true; true; true; false]
      [RVal (EAdd (EVar 32%nat) (ELit 56)); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (ELit 0);
       RVal (EVar 35%nat); RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EAdd (EVar 32%nat) (ELit 8))]
      [(36%nat, 2 ^ 64 - 80)] [G].
    6: sfo_acc_e. 13-15: ((try symexF_acc); side_closer). 6-12: ((try symexF_acc); side_closer). 5: sfo_sok_e. 11: (sfo_sok_r; side_closer). 10: (sfo_sok_r; side_closer). 8-9: (sfo_sok_r; side_closer). 5-7: (sfo_sok_r; side_closer). 4: (sfo_fb; side_closer). 3: (sfo_vb; side_closer). 2: (sfo_pins; side_closer). 1: sfo_sc_e. 12-15: (symex_auto; side_closer). 11: (symex_auto; side_closer). 1-10: (symex_auto; side_closer).
    all: try solve [spill_rd].
    all: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep].
    all: gd_fin.
    pose proof (DI_st_statusD m1 m X 91 (S + 8) HDI eq_refl) as D1.
    pose proof (AF_wbytes _ _ _ _ _ _ _ _ _ _ _ HA (ds_strm X) m (S + 8) (Z_to_le_bytes 4 91) HAF
                  ltac:(lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                  ltac:(rewrite ?length_Z_to_le_bytes; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKit6aE.GDo; apply sub_franges_later;
                        apply sub_franges_here; unfold ds6_SIZE; cbn; lia) ltac:(lia)) as G1.
    lazymatch type of Hms with mstepsF _ _ _ (mkst ?R _ ?M _) => exists R, M, m1 end.
    split; [exact Hms|]. split; [apply agree_out_refl|]. split; [exact G1|].
    clear A05 A06 A15 A16 A56.
    split; [unfold FRMSD, DEFL_FR6a; fcells|].
    split; [unfold SPLD, DEFL_FR6a; fcells|].
    split; [unfold SPLD176, DEFL_FR6a; fcells|].
    split; [intros _; split; [reflexivity|]; split; [exact D1 | dreg_out HR Hfr]|].
    split; [intros Hc; exfalso; exact (Hc eq_refl)|].
    split; [exact (Hfr 3%bv eq_refl) | exact (Hfr 4%bv eq_refl)].
Qed.
End Walk.
End FXG.

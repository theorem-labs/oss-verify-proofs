(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DnmA6a_7E to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6S/Defl6_1.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflBlkApi6aE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZsPtrsZin0S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflKit6aE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflKitA6aE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflKitF6aE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflStgAE.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DKitDAE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DeflApiF6aE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DnmA6a_6E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DflA6a_1E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import DflA6a_1E.
From Ltac2 Require Ltac2.
Module KArith.
  Import Ltac2.Ltac2.
  Ltac2 rec is_arith (t : constr) : bool :=
    lazy_match! t with
    | ?a /\ ?b => if is_arith a then is_arith b else false
    | ?a \/ ?b => if is_arith a then is_arith b else false
    | ?a <-> ?b => if is_arith a then is_arith b else false
    | ~ ?a => is_arith a
    | @eq Z _ _ => true | @eq nat _ _ => true | @eq N _ _ => true | @eq positive _ _ => true | @eq bool _ _ => true
    | Z.le _ _ => true | Z.lt _ _ => true | Z.ge _ _ => true | Z.gt _ _ => true
    | le _ _ => true | lt _ _ => true | ge _ _ => true | gt _ _ => true
    | True => true | False => true
    | _ => false
    end.
  Ltac2 run () : unit :=
    Control.once (fun () =>
      Control.enter (fun () =>
        List.iter (fun (p : ident * constr option * constr) =>
                     let (h, _, t) := p in
                     if Constr.equal (Constr.type t) constr:(Prop) then
                       (if is_arith t then ()
                        else Control.once (fun () => Control.plus (fun () => Std.clear [h]) (fun _ => ())))
                     else ())
                  (List.rev (Control.hyps ())))).
End KArith.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 336).
Local Abbreviation FR := DEFL_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6aE.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p (zin0 zp) ds := ZRH6aE_L _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HI0 : arr_len (cs_input (ds_strm ds)) = 0 := ZRH6aE_I0 _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Lemma FRf : rng RNG (sp - K) K.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRis : rng RNG (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo).
Proof. exact (dkf_imgsh _ _ _ _ _ _ _ HF). Qed.
Lemma FRs : rng RNG S 5968.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRp : rng RNG PB PBL.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : rng RNG strm 112.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.
Local Ltac is_arith T :=
  lazymatch T with
  | ?A /\ ?B => is_arith A; is_arith B
  | ?A \/ ?B => is_arith A; is_arith B
  | ?A <-> ?B => is_arith A; is_arith B
  | ~ ?A => is_arith A
  | @eq Z _ _ => idtac | @eq nat _ _ => idtac | @eq N _ _ => idtac | @eq positive _ _ => idtac | @eq bool _ _ => idtac
  | Z.le _ _ => idtac | Z.lt _ _ => idtac | Z.ge _ _ => idtac | Z.gt _ _ => idtac
  | le _ _ => idtac | lt _ _ => idtac | ge _ _ => idtac | gt _ _ => idtac
  | True => idtac | False => idtac
  end.
Local Ltac keep_arith := idtac; ltac2:(KArith.run ()).
Local Ltac lia_c := keep_arith; lia.
Local Ltac sh_sep_c :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => apply (sh_apart_sub a n a n x b c Ha Ha); keep_arith; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => apply (sh_apart_sub a n b' m' x b c Ha Hb); keep_arith; lia
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => apply (sh_apart_sub' a n a n x b c Ha Ha); keep_arith; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => apply (sh_apart_sub' a n b' m' x b c Ha Hb); keep_arith; lia
              end ]
  end.
Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  keep_arith; Z.div_mod_to_equations; lia.
Local Ltac shadow_num :=
  repeat match goal with |- context [shadow_of ?x] =>
    let v := eval vm_compute in (shadow_of x) in change (shadow_of x) with v end.
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | shadow_num; lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | shadow_num; div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.
Lemma AF_wbytes_topD : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (wbytes m (zw b) bs).
Proof.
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
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : rdn sg m (zw a) n = Some (Z_to_le_bytes n _) |- _ =>
          eapply symex_read_le; [exact H |];
          rewrite Z.mod_small; [reflexivity |];
          repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
      end
  end.
Local Ltac side_closer :=
  try solve [ assumption
            | lazymatch goal with |- acc_in _ _ => symexF_acc end
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia
            | symexF_acc
            | spill_rd ].
Definition dfVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].
Local Ltac run_cfg C0 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dfVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in C0 in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].
Lemma cell_write_same_eqD : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite land7_4D by lia; reflexivity
        | rewrite mod8_offD by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | let E := fresh "E" in
          assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5)
            by (pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH); lia);
          destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity
        | apply bv_eq; vm_compute; reflexivity ].
Lemma cell_wo_offD : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 336) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 336)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 336 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof.
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.
Lemma cell_wo_off0D : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 336) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 336)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 336 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offD; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqD; [reflexivity | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 336, HB1 : sp - 336 + 336 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | val_eq | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.
Local Ltac own_agree :=
  repeat (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                 | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]);
  apply agree_out_refl.
Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd zin0 zp_in zp_out] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.
Lemma wbytes_localD : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.
Lemma DI_st_top2D : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof.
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
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : DeflKit6aE.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_top2D mb M1 X a bs H1 ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topD M1 a bs H1' ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.
Local Abbreviation BRm := (BR s6a_segs AddrAS.d_static_l_desc AddrAS.d_static_d_desc AddrAS.d_static_bl_desc
                              (DeflKit6aE.Fd S p zp ds sp K) mem S p PBL).
Local Ltac other9D A := apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.
Local Ltac scalar_headD UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact A|];
  split; [unfold ds6a_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9D D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact G | intros x Hx; apply (HFS_d S p zp ds sp K); cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).
Lemma BR_st_statusD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 8)) (Z_to_le_bytes 4 v)) (set_status s v).
Proof. scalar_headD (dsl_upd_status s6a_segs AddrAS.d_static_l_desc AddrAS.d_static_d_desc AddrAS.d_static_bl_desc). Qed.
Lemma BR_st_wrapD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 48)) (Z_to_le_bytes 4 v)) (set_wrap s v).
Proof. scalar_headD (dsl_upd_wrap s6a_segs AddrAS.d_static_l_desc AddrAS.d_static_d_desc AddrAS.d_static_bl_desc). Qed.
Lemma BR_st_last_flushD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 76)) (Z_to_le_bytes 4 v)) (set_last_flush s v).
Proof. scalar_headD (dsl_upd_last_flush s6a_segs AddrAS.d_static_l_desc AddrAS.d_static_d_desc AddrAS.d_static_bl_desc). Qed.
Local Ltac di_scalarD BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].
Lemma DI_st_statusD : forall m1 m X v a, DI m1 m X -> a = S + 8 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_status X v).
Proof. di_scalarD BR_st_statusD. Qed.
Lemma DI_st_wrapD : forall m1 m X v a, DI m1 m X -> a = S + 48 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_wrap X v).
Proof. di_scalarD BR_st_wrapD. Qed.
Lemma DI_st_last_flushD : forall m1 m X v a, DI m1 m X -> a = S + 76 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_last_flush X v).
Proof. di_scalarD BR_st_last_flushD. Qed.
Lemma zsl_upd_msgD : forall mem' strm' p' S' st v,
  zsl_scalars s6a_segs mem' strm' p' S' st -> 0 <= strm' -> strm' + zsl_SIZE <= 2 ^ 64 ->
  zsl_scalars s6a_segs (wbytes mem' (zw (strm' + 48)) (Z_to_le_bytes 8 (zp_msg p' v))) strm' p' S' (cset_msg st v).
Proof.
  intros mem' strm' p' S' st v H HS0 HS1.
  exact (fields_write_field s6a_segs mem' strm' _ _ zsl_SIZE 6 48 8%nat (zp_msg p' v) H eq_refl
           ltac:(vm_compute; reflexivity) zsl_layout_within HS0 HS1).
Qed.
Lemma cset_msg_ioD : forall st v,
  cs_input (cset_msg st v) = cs_input st /\ cs_out_rev (cset_msg st v) = cs_out_rev st /\ cs_avail_out (cset_msg st v) = cs_avail_out st.
Proof. intros st v. destruct st; repeat split; reflexivity. Qed.
Lemma DI_st_msgD : forall m1 m X v a, DI m1 m X -> a = strm + 48 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 (zp_msg zp v))) (set_strm X (cset_msg (ds_strm X) v)).
Proof.
  intros m1 m X v a HDI ->. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_msg_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_msgD m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.
Lemma cset_adler_ioD : forall st v,
  cs_input (cset_adler st v) = cs_input st /\ cs_out_rev (cset_adler st v) = cs_out_rev st /\ cs_avail_out (cset_adler st v) = cs_avail_out st.
Proof. intros st v. destruct st; repeat split; reflexivity. Qed.
Lemma DI_st_adlerD : forall m1 m X v a, DI m1 m X -> a = strm + 96 -> 0 <= v < 2 ^ 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_strm X (cset_adler (ds_strm X) v)).
Proof.
  intros m1 m X v a HDI -> Hv. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_adler_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_adler s6a_segs m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.
Local Ltac the_DI := match goal with H : DeflKit6aE.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac gd_fin :=
  lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-CM2" g; fail end.
Local Ltac side_closerN :=
  first [ solve [ sh_sep | rewrite Z.mod_small by lia; sh_sep ]
        | solve [ match goal with XR : exists bs, rdn _ _ _ 1 = Some bs /\ _ |- exists bs, rdn _ _ _ 1 = Some bs /\ _ =>
                    exact XR end ]
        | side_closer ].
Local Ltac clear_disj := repeat match goal with H : _ \/ _ |- _ => clear H end.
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
Local Ltac sxF_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sxF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_vb := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sxF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sxF_acc := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac sxF_sc_pre := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sxF_pins_pre :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sxF_vb_pre := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sxF_fb_pre :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sxF_sok_pre :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac sxF_acc_pre := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn.
Local Ltac run_cfgN C0 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dfVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in C0 in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closerN
  end.
Local Ltac run_cfgN_open C0 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dfVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in C0 in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Abbreviation CFC := (DnmA6a_6E.CFC S p sp).
Local Abbreviation CREG := (DnmA6a_6E.CREG S p sp).
Definition dfCC2 : cfg :=
  CFG [] [] [EVar 1%nat]
      [(addr! (AddrAS.f_deflate + 0x1d8c)); (addr! (AddrAS.f_deflate + 0x1c28)); AddrAS.f_crc32_z;
       (addr! (AddrAS.f_deflate + 0x1f40))] [].
Local Ltac creg_in := unfold DnmA6a_6E.creg_of; cbn [In]; repeat (first [left; reflexivity | right]).
Local Ltac open_creg HN beg :=
  pose proof (HN 2%bv SP ltac:(creg_in)) as P2; pose proof (HN 18%bv 2147450880 ltac:(creg_in)) as P18;
  pose proof (HN 13%bv strm ltac:(creg_in)) as P13;
  pose proof (HN 8%bv ((strm + 56) / 2 ^ 3 + 2147450880) ltac:(creg_in)) as P8;
  pose proof (HN 23%bv (strm + 56) ltac:(creg_in)) as P23; pose proof (HN 25%bv (S + 40) ltac:(creg_in)) as P25;
  pose proof (HN 22%bv ((S + 40) / 2 ^ 3 + 2147450880) ltac:(creg_in)) as P22;
  pose proof (HN 19%bv (S + 56) ltac:(creg_in)) as P19;
  pose proof (HN 21%bv ((S + 56) / 2 ^ 3 + 2147450880) ltac:(creg_in)) as P21;
  pose proof (HN 9%bv (strm + 96) ltac:(creg_in)) as P9;
  pose proof (HN 27%bv (S + 24) ltac:(creg_in)) as P27;
  pose proof (HN 20%bv (S + 16) ltac:(creg_in)) as P20;
  pose proof (HN 17%bv ((S + 16) / 2 ^ 3 + 2147450880) ltac:(creg_in)) as P17;
  pose proof (HN 26%bv (strm + 32) ltac:(creg_in)) as P26;
  pose proof (HN 24%bv (strm + 24) ltac:(creg_in)) as P24;
  pose proof (HN 12%bv beg ltac:(creg_in)) as P12.
Definition cm_pins : list (Z * expr) :=
  [(2, EVar 33%nat); (18, ELit 2147450880); (13, EVar 35%nat);
   (8, EAdd (EShr (EAdd (EVar 35%nat) (ELit 56)) 3) (ELit 2147450880)); (23, EAdd (EVar 35%nat) (ELit 56));
   (25, EAdd (EVar 32%nat) (ELit 40)); (22, EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880));
   (19, EAdd (EVar 32%nat) (ELit 56)); (21, EAdd (EShr (EAdd (EVar 32%nat) (ELit 56)) 3) (ELit 2147450880));
   (9, EAdd (EVar 35%nat) (ELit 96)); (27, EAdd (EVar 32%nat) (ELit 24)); (20, EAdd (EVar 32%nat) (ELit 16));
   (17, EAdd (EShr (EAdd (EVar 32%nat) (ELit 16)) 3) (ELit 2147450880));
   (26, EAdd (EVar 35%nat) (ELit 32)); (24, EAdd (EVar 35%nat) (ELit 24)); (12, EVar 36%nat)].
Local Ltac creg_out HR Hfr :=
  unfold DnmA6a_6E.CREG, DnmA6a_6E.creg_of; let r := fresh "r" in let v := fresh "v" in let Hin := fresh "Hin" in
  intros r v Hin; cbn [In] in Hin;
  repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; reg1 HR Hfr|]); destruct Hin.
Local Ltac dreg_out HR Hfr :=
  unfold dregA, dreg_of; cbv zeta; let r := fresh "r" in let v := fresh "v" in let Hin := fresh "Hin" in
  intros r v Hin; cbn [app In] in Hin;
  repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; reg1 HR Hfr|]); destruct Hin.
Local Ltac fcells :=
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 336) by lia; assert (HB1 : sp - 336 + 336 <= 2 ^ 64) by lia;
  repeat split; frame_cells.
Local Ltac open_z HDI HAF :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Hsc := fresh "Hsc" in let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _);
  unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in let MF := fresh "MF" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & _) & _); unfold mapped in MF;
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO in HHI;
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK; unfold DEFL_FR6a in HFK, HKF;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & AS5 & AS6 & _);
  let B47S := fresh "B47S" in let B47z := fresh "B47z" in let B47p := fresh "B47p" in
  assert (B47S : S + 5968 <= 2 ^ 47) by (clear - AS1; unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE in AS1; lia);
  assert (B47z : strm + 112 <= 2 ^ 47) by (clear - AS6; unfold amem_rng, SHB, HIGHMEM_LO, zsl_SIZE in AS6; lia);
  assert (B47p : PB + PBL <= 2 ^ 47) by (clear - AS5; unfold amem_rng, SHB, HIGHMEM_LO in AS5; lia);
  unfold ds6_SIZE in AS1; unfold zsl_SIZE in AS6;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SPB := fresh "SPB" in let SST := fresh "SST" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let C16 := fresh "C16" in let C40 := fresh "C40" in let C8 := fresh "C8" in let C64 := fresh "C64" in
  let C56 := fresh "C56" in let C24 := fresh "C24" in
  pose proof (ds6a_pending_buf _ _ _ _ Hsc) as C16; pose proof (ds6a_pending _ _ _ _ Hsc) as C40;
  pose proof (ds6a_status _ _ _ _ Hsc) as C8; pose proof (DKitDAE.ds6a_gzindexD _ _ _ _ Hsc) as C64;
  pose proof (DKitDAE.ds6a_gzheadD _ _ _ _ Hsc) as C56;
  pose proof (fields_nth s6a_segs _ S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24;
  let Z96 := fresh "Z96" in
  pose proof (zsl_adler s6a_segs _ _ _ _ _ Zs) as Z96;
  unfold cell in C16, C40, C8, C64, C56, C24, Z96;
  let A01 := fresh "A01" in let A05 := fresh "A05" in let A06 := fresh "A06" in
  let A15 := fresh "A15" in let A16 := fresh "A16" in let A56 := fresh "A56" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56;
  pose proof (wf_lbs _ HWF) as Wlbs.
Local Ltac open_fs HDI HSPL HFR :=
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Eo & Ho & _)) & _);
  pose proof HSPL as HSPL0;
  unfold SPLD, DEFL_FR6a in HSPL;
  pose proof HSPL as (L96 & L104 & L112 & L120 & L160 & L168 & L176 & L184 & L192 & L200 & L208 & L216 & L224);
  unfold cell in L96, L104, L112, L120, L160, L168, L176, L184, L192, L200, L208, L216, L224;
  pose proof HFR as (F1 & F8 & F9 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27).
Local Ltac open_cfc HNF :=
  pose proof HNF as HNF0;
  unfold DnmA6a_6E.CFC in HNF;
  pose proof HNF as (N40 & N48 & N56 & N64 & N72 & N80 & N88 & N128 & N136 & N144);
  unfold cell in N40, N48, N56, N64, N72, N80, N88, N128, N136, N144.
Variable L : ABase.alayout.
Variables (G E N C : Z) (gzh : gz_header).
Hypothesis HGX : DeflApiF6aE.gzx_cellsA mem G E N C gzh.
Hypothesis HGA : DeflApiF6aE.gzx_apartA S p zp ds sp K L G E N C gzh.
Hypothesis HGS : DeflPremA.gzx_shA mem RNG G E N C gzh.
Let FRg : rng RNG G 80 := ltac:(pose proof HGS as ((_ & _ & H & _) & _); exact H).
Let FRgd : rng RNG (G / 2 ^ 3 + 2147450880) ((G + 80 - 1) / 2 ^ 3 - G / 2 ^ 3 + 1) :=
  ltac:(pose proof HGS as ((_ & _ & _ & H) & _); pose proof HGX as (G0 & _);
        exact (wsr_divK RNG G 80 ltac:(lia) ltac:(lia) H)).
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [G] => eapply (rng_acc_litZ _ _ _ _ _ _ FRgd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | shadow_num; div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [G] => acc_by FRg
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.
Local Ltac open_rec HDI m1 m Y :=
  let DA := fresh "DA" in
  assert (DA : forall o (w : nat), In (o, Z.of_nat w) DeflApiF6aE.gzx_rcellsA ->
                 disj_franges (ZRF K S sp p zp ds) (G + o) (Z.of_nat w))
    by (intros o w Hin; eapply DKitDAE.disj_zrf_of_gzxD; pose proof HGA as (AG & _); exact (AG o (Z.of_nat w) Hin));
  let SG := fresh "SG" in let WG := fresh "WG" in
  pose proof HGS as ((SG & WG & _ & _) & _);
  let WG1 := fresh "WG1" in
  assert (WG1 : G + 80 <= 2 ^ 47) by (destruct WG as (WG' & _); unfold amem_rng, SHB, HIGHMEM_LO in WG'; lia);
  apply (DKitDAE.shz_mD ROM mem S p zp ds flush ra sp K HA m1 m Y) in SG; [| exact HDI | lia | lia | exact WG1];
  apply DKitDAE.shz_shz0D in SG; [| rewrite Zplus_mod; match goal with H : G mod 8 = 0 |- _ => rewrite H end; reflexivity
                                | lia | lia];
  clear WG.
Local Ltac open_hcrc HDI m1 m Y :=
  pose proof HGX as (Gp0 & Gp1 & Gp8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Chc & Rhc & _);
  open_rec HDI m1 m Y;
  apply (DKitDAE.cell_mD ROM mem S p zp ds sp K m1 m Y) in Chc;
    [| exact HDI | match goal with DA : forall o w, _ |- _ => apply (DA 68 4%nat); cbn; repeat (first [left; reflexivity | right]) end | lia | cbn; lia];
  pose proof (Z.mod_pos_bound (gzh_hcrc gzh) (2 ^ 32) ltac:(lia)) as Rhc32;
  destruct (ex_intro (fun v => v = gzh_hcrc gzh mod 2 ^ 32) _ eq_refl) as (hc32 & Ehc32);
  rewrite <- Ehc32 in Chc, Rhc32;
  unfold cell in Chc.
Definition cm_hd_pc (Y : deflate_state) (beg : Z) : word :=
  if ds_pending Y =? ds_pending_buf_size Y then
    (if negb (gzh_hcrc gzh =? 0) && (beg <? ds_pending Y) then ((waddr! AddrAS.f_crc32_z) : word)
     else ((waddr! (AddrAS.f_deflate + 0x1c28)) : word))
  else ((waddr! (AddrAS.f_deflate + 0x1d8c)) : word).
Lemma cm_hdA_c1 : forall regs m1 m Y beg,
  DI m1 m Y -> AF m -> CFC m -> CREG beg regs -> ds_gzhead Y = G ->
  0 <= beg <= ds_pending Y -> ds_pending Y < 2 ^ 31 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 ->
  0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  ds_pending Y <> ds_pending_buf_size Y ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate + 0x1b78)) : word) m s6a_rom)
            (mkst R (cm_hd_pc Y beg) m s6a_rom)
    /\ (ds_pending Y <> ds_pending_buf_size Y -> CREG beg R)
    /\ (ds_pending Y = ds_pending_buf_size Y -> negb (gzh_hcrc gzh =? 0) && (beg <? ds_pending Y) = true ->
        getr R 1 = ((waddr! (AddrAS.f_deflate + 0x1c00)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending Y - beg))
    /\ (ds_pending Y = ds_pending_buf_size Y -> negb (gzh_hcrc gzh =? 0) && (beg <? ds_pending Y) = false ->
        getr R 27 = zw (strm + 24) /\ getr R 21 = zw (strm + 96))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 14; 21; 27]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y beg HDI HAF HNF HN EG Hb Hp Hpb Had Ne0.
  open_creg HN beg. open_z HDI HAF. open_cfc HNF. open_hcrc HDI m1 m Y.
  rewrite EG in C56.
    unfold cm_hd_pc. destruct (Z.eqb_spec (ds_pending Y) (ds_pending_buf_size Y)) as [Eq|Ne].
  1: { exfalso; exact (Ne0 Eq). }
  clear Ne0.
  run_cfgN_open dfCC2 cm_pins 30%nat [true; true; true]
         [RVal (ELit 0); RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 24)) 3) (ELit 2147450880)); RVal (ELit 0);
          RVal (EVar 37%nat); RVal (EVar 38%nat)]
         [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [beg; ds_pending Y; ds_pending_buf_size Y].
       6: sxF_acc_pre.
       5: sxF_sok_pre.
       4: sxF_fb_pre.
       3: sxF_vb_pre.
       2: sxF_pins_pre.
       1: sxF_sc_pre.
       1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
       1: solve [ reflexivity ].
       1: first [ solve [ clear_disj; spill_rd ] | solve [ spill_rd ] ].
       1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
       1: solve [ reflexivity ].
       1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
       1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
       1: solve [ assumption ].
       1-16: solve [ assumption ].
       1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
       1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
       1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
       1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
       1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
       1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
       1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
       1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
       1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
       1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
       1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
       1: solve [ assumption ].
       1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
       1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
       1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] | solve [ try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] ].
       1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
       1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] | solve [ try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] ].
       1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
       1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
       1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
       1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
       1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
       1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
       all: try solve [spill_rd].
       all: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep].
       all: gd_fin.
       exists R. split; [exact Hms|]. split; [intros _; creg_out HR Hfr|].
       split; [intros Hc; lia|]. split; [intros Hc; lia|]. fr_weak Hfr.
Qed.
Lemma cm_hdA_c2 : forall regs m1 m Y beg,
  DI m1 m Y -> AF m -> CFC m -> CREG beg regs -> ds_gzhead Y = G ->
  0 <= beg <= ds_pending Y -> ds_pending Y < 2 ^ 31 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 ->
  0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  ds_pending Y = ds_pending_buf_size Y -> gzh_hcrc gzh = 0 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate + 0x1b78)) : word) m s6a_rom)
            (mkst R (cm_hd_pc Y beg) m s6a_rom)
    /\ (ds_pending Y <> ds_pending_buf_size Y -> CREG beg R)
    /\ (ds_pending Y = ds_pending_buf_size Y -> negb (gzh_hcrc gzh =? 0) && (beg <? ds_pending Y) = true ->
        getr R 1 = ((waddr! (AddrAS.f_deflate + 0x1c00)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending Y - beg))
    /\ (ds_pending Y = ds_pending_buf_size Y -> negb (gzh_hcrc gzh =? 0) && (beg <? ds_pending Y) = false ->
        getr R 27 = zw (strm + 24) /\ getr R 21 = zw (strm + 96))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 14; 21; 27]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y beg HDI HAF HNF HN EG Hb Hp Hpb Had Eq0 H00.
  open_creg HN beg. open_z HDI HAF. open_cfc HNF. open_hcrc HDI m1 m Y.
  rewrite EG in C56.
    unfold cm_hd_pc. destruct (Z.eqb_spec (ds_pending Y) (ds_pending_buf_size Y)) as [Eq|Ne].
  2: { exfalso; exact (Ne Eq0). }
  clear Eq0.
  destruct (Z.eqb_spec (gzh_hcrc gzh) 0) as [H0|H0]; cbn [negb andb].
  2: { exfalso; exact (H0 H00). }
  clear H00.
  assert (hc32 = 0) by (rewrite Ehc32, H0; reflexivity). subst hc32.
    run_cfgN_open dfCC2 cm_pins 40%nat [true; true; false; true; false; true; true]
      [RVal (ELit 0); RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 24)) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0); RVal (ELit 0);
       RVal (ELit 0)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 64 - 80)]
      [beg; ds_pending Y; ds_pending_buf_size Y; G].
    6: sxF_acc_pre.
    5: sxF_sok_pre.
    4: sxF_fb_pre.
    3: sxF_vb_pre.
    2: sxF_pins_pre.
    1: sxF_sc_pre.
    1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
    1: solve [ reflexivity ].
    1: first [ solve [ clear_disj; spill_rd ] | solve [ spill_rd ] ].
    1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
    1: solve [ reflexivity ].
    1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
    1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
    1: solve [ assumption ].
    1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
    1: solve [ reflexivity ].
    1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
    1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
    1: solve [ reflexivity ].
    1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
    1: solve [ reflexivity ].
    1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
    1: solve [ reflexivity ].
    1-16: solve [ assumption ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: solve [ assumption ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] | solve [ try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] | solve [ try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] | solve [ try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] | solve [ try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] | solve [ try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    all: try solve [spill_rd].
    all: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep].
    all: gd_fin.
    exists R. split; [exact Hms|]. split; [intros Hc; exfalso; exact (Hc Eq)|].
    split; [intros _ Hc; discriminate Hc|]. split; [intros _ _; split; reg1 HR Hfr|]. fr_weak Hfr.
Qed.
Lemma cm_hdA_c3 : forall regs m1 m Y beg,
  DI m1 m Y -> AF m -> CFC m -> CREG beg regs -> ds_gzhead Y = G ->
  0 <= beg <= ds_pending Y -> ds_pending Y < 2 ^ 31 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 ->
  0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  ds_pending Y = ds_pending_buf_size Y -> gzh_hcrc gzh <> 0 -> beg < ds_pending Y ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate + 0x1b78)) : word) m s6a_rom)
            (mkst R (cm_hd_pc Y beg) m s6a_rom)
    /\ (ds_pending Y <> ds_pending_buf_size Y -> CREG beg R)
    /\ (ds_pending Y = ds_pending_buf_size Y -> negb (gzh_hcrc gzh =? 0) && (beg <? ds_pending Y) = true ->
        getr R 1 = ((waddr! (AddrAS.f_deflate + 0x1c00)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending Y - beg))
    /\ (ds_pending Y = ds_pending_buf_size Y -> negb (gzh_hcrc gzh =? 0) && (beg <? ds_pending Y) = false ->
        getr R 27 = zw (strm + 24) /\ getr R 21 = zw (strm + 96))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 14; 21; 27]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y beg HDI HAF HNF HN EG Hb Hp Hpb Had Eq0 H00 Lb0.
  open_creg HN beg. open_z HDI HAF. open_cfc HNF. open_hcrc HDI m1 m Y.
  rewrite EG in C56.
    unfold cm_hd_pc. destruct (Z.eqb_spec (ds_pending Y) (ds_pending_buf_size Y)) as [Eq|Ne].
  2: { exfalso; exact (Ne Eq0). }
  clear Eq0.
  destruct (Z.eqb_spec (gzh_hcrc gzh) 0) as [H0|H0]; cbn [negb andb].
  1: { exfalso; exact (H00 H0). }
  clear H00.
  assert (Hhc : hc32 <> 0) by (intro E0; apply H0; rewrite Ehc32 in E0; clear - E0 Rhc; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 Hhc; Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec beg (ds_pending Y)) as [Lb|Lb].
  2: { exfalso; exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ Lb0 Lb)). }
  clear Lb0.
  run_cfgN_open dfCC2 cm_pins 50%nat [true; true; false; true; false; false; false; true; true]
        [RVal (ELit 0); RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 24)) 3) (ELit 2147450880)); RVal (ELit 0);
         RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat);
         RVal (EAdd (EShr (EAdd (EVar 35%nat) (ELit 96)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (ELit 0);
         RVal (EVar 41%nat); RVal (EVar 42%nat)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 64 - 80); (40%nat, 2 ^ 32);
         (41%nat, 2 ^ 63); (42%nat, 2 ^ 64)]
        [beg; ds_pending Y; ds_pending_buf_size Y; G; hc32; PB; cs_adler (ds_strm Y)].
      6: sxF_acc_pre.
      5: sxF_sok_pre.
      4: sxF_fb_pre.
      3: sxF_vb_pre.
      2: sxF_pins_pre.
      1: sxF_sc_pre.
      1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
      1: solve [ reflexivity ].
      1: first [ solve [ clear_disj; spill_rd ] | solve [ spill_rd ] ].
      1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
      1: solve [ reflexivity ].
      1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
      1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
      1: solve [ assumption ].
      1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
      1: solve [ reflexivity ].
      1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
      1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
      1: solve [ reflexivity ].
      1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
      1-2: solve [ assumption ].
      1: first [ solve [ clear_disj; spill_rd ] | solve [ spill_rd ] ].
      1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
      1: solve [ reflexivity ].
      1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
      1: solve [ reflexivity ].
      1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
      1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
      1-16: solve [ assumption ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: solve [ assumption ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] | solve [ try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] ].
      1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] | solve [ try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] ].
      1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] | solve [ try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] ].
      1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] | solve [ try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] ].
      1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] | solve [ try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] ].
      1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] | solve [ try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] ].
      1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      all: try solve [spill_rd].
      all: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep].
      all: gd_fin.
      exists R. split; [exact Hms|]. split; [intros Hc; exfalso; exact (Hc Eq)|].
      split; [intros _ _; repeat split; reg1 HR Hfr|]. split; [intros _ Hc; discriminate Hc|]. fr_weak Hfr.
Qed.
Lemma cm_hdA_c4 : forall regs m1 m Y beg,
  DI m1 m Y -> AF m -> CFC m -> CREG beg regs -> ds_gzhead Y = G ->
  0 <= beg <= ds_pending Y -> ds_pending Y < 2 ^ 31 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 ->
  0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  ds_pending Y = ds_pending_buf_size Y -> gzh_hcrc gzh <> 0 -> ds_pending Y <= beg ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate + 0x1b78)) : word) m s6a_rom)
            (mkst R (cm_hd_pc Y beg) m s6a_rom)
    /\ (ds_pending Y <> ds_pending_buf_size Y -> CREG beg R)
    /\ (ds_pending Y = ds_pending_buf_size Y -> negb (gzh_hcrc gzh =? 0) && (beg <? ds_pending Y) = true ->
        getr R 1 = ((waddr! (AddrAS.f_deflate + 0x1c00)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending Y - beg))
    /\ (ds_pending Y = ds_pending_buf_size Y -> negb (gzh_hcrc gzh =? 0) && (beg <? ds_pending Y) = false ->
        getr R 27 = zw (strm + 24) /\ getr R 21 = zw (strm + 96))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 14; 21; 27]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y beg HDI HAF HNF HN EG Hb Hp Hpb Had Eq0 H00 Lb0.
  open_creg HN beg. open_z HDI HAF. open_cfc HNF. open_hcrc HDI m1 m Y.
  rewrite EG in C56.
    unfold cm_hd_pc. destruct (Z.eqb_spec (ds_pending Y) (ds_pending_buf_size Y)) as [Eq|Ne].
  2: { exfalso; exact (Ne Eq0). }
  clear Eq0.
  destruct (Z.eqb_spec (gzh_hcrc gzh) 0) as [H0|H0]; cbn [negb andb].
  1: { exfalso; exact (H00 H0). }
  clear H00.
  assert (Hhc : hc32 <> 0) by (intro E0; apply H0; rewrite Ehc32 in E0; clear - E0 Rhc; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 Hhc; Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec beg (ds_pending Y)) as [Lb|Lb].
  1: { exfalso; exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ Lb Lb0)). }
  clear Lb0.
  run_cfgN_open dfCC2 cm_pins 40%nat [true; true; false; true; false; false; true; true]
        [RVal (ELit 0); RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 24)) 3) (ELit 2147450880)); RVal (ELit 0);
         RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat);
         RVal (ELit 0)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 64 - 80); (40%nat, 2 ^ 32)]
        [beg; ds_pending Y; ds_pending_buf_size Y; G; hc32].
      6: sxF_acc_pre.
      5: sxF_sok_pre.
      4: sxF_fb_pre.
      3: sxF_vb_pre.
      2: sxF_pins_pre.
      1: sxF_sc_pre.
      1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
      1: solve [ reflexivity ].
      1: first [ solve [ clear_disj; spill_rd ] | solve [ spill_rd ] ].
      1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
      1: solve [ reflexivity ].
      1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
      1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
      1: solve [ assumption ].
      1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
      1: solve [ reflexivity ].
      1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
      1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
      1: solve [ reflexivity ].
      1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
      1-2: solve [ assumption ].
      1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
      1: solve [ reflexivity ].
      1-16: solve [ assumption ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: solve [ assumption ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] | solve [ try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] ].
      1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] | solve [ try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] ].
      1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] | solve [ try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] ].
      1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] | solve [ try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] ].
      1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
      1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] | solve [ try (split; [lia|]); try (split; [lia|]); change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
      all: try solve [spill_rd].
      all: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep].
      all: gd_fin.
      exists R. split; [exact Hms|]. split; [intros Hc; exfalso; exact (Hc Eq)|].
      split; [intros _ Hc; discriminate Hc|]. split; [intros _ _; split; reg1 HR Hfr|]. fr_weak Hfr.
Qed.
Lemma cm_hdA : forall regs m1 m Y beg,
  DI m1 m Y -> AF m -> CFC m -> CREG beg regs -> ds_gzhead Y = G ->
  0 <= beg <= ds_pending Y -> ds_pending Y < 2 ^ 31 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 ->
  0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate + 0x1b78)) : word) m s6a_rom)
            (mkst R (cm_hd_pc Y beg) m s6a_rom)
    /\ (ds_pending Y <> ds_pending_buf_size Y -> CREG beg R)
    /\ (ds_pending Y = ds_pending_buf_size Y -> negb (gzh_hcrc gzh =? 0) && (beg <? ds_pending Y) = true ->
        getr R 1 = ((waddr! (AddrAS.f_deflate + 0x1c00)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending Y - beg))
    /\ (ds_pending Y = ds_pending_buf_size Y -> negb (gzh_hcrc gzh =? 0) && (beg <? ds_pending Y) = false ->
        getr R 27 = zw (strm + 24) /\ getr R 21 = zw (strm + 96))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 14; 21; 27]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y beg HDI HAF HNF HN EG Hb Hp Hpb Had.
  destruct (Z.eq_dec (ds_pending Y) (ds_pending_buf_size Y)) as [Eq|Ne].
  2: exact (cm_hdA_c1 regs m1 m Y beg HDI HAF HNF HN EG Hb Hp Hpb Had Ne).
  destruct (Z.eq_dec (gzh_hcrc gzh) 0) as [H0|H0].
  - exact (cm_hdA_c2 regs m1 m Y beg HDI HAF HNF HN EG Hb Hp Hpb Had Eq H0).
  - destruct (Z_lt_le_dec beg (ds_pending Y)) as [Lb|Lb].
    + exact (cm_hdA_c3 regs m1 m Y beg HDI HAF HNF HN EG Hb Hp Hpb Had Eq H0 Lb).
    + exact (cm_hdA_c4 regs m1 m Y beg HDI HAF HNF HN EG Hb Hp Hpb Had Eq H0 Lb).
Qed.
End Walk.
End FXG.

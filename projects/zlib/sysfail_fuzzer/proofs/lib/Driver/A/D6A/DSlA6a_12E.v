(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate DSlA6a_12E to the zlib scripted driver library from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflStored2.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require DeflSlow6_3_free DeflSlow6_5_free DeflSlow6_6_free DeflSlow6_7_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require TreesRodA6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require DeflSlow6_5b_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel TreesTab.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflBlkApi6aE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZsPtrsZin0S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflKit6aE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflKitA6aE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflKitF6aE.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac dsl_cells_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : cell sg m a n _ |- _ =>
          eapply (cell_read_at sg m a n _ v H); rewrite ?Z.mod_small by cells_range_auto;
          first [ lia | reflexivity | cbn [Z.of_nat Z.mul Pos.mul Pos.of_succ_nat]; reflexivity ]
      | H : cells sg m ?P 1 1%nat ?len ?f |- _ =>
          eapply (bytes_read_at sg m P len f (a - P) a v H);
            [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
      | H : cells sg m ?P 2 2%nat ?len ?f |- _ =>
          first
            [ lazymatch a with
              | ?Q + ?i * 2 ^ 1 =>
                  constr_eq Q P;
                  eapply (u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | change (2 ^ 1) with 2; lia | first [reflexivity | f_equal; lia] ]
              | ?Q + ?i * 2 =>
                  constr_eq Q P;
                  eapply (u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              end
            | eapply (u16_read_at sg m P len f ((a - P) / 2) a v H);
                [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ] ]
      end
  end.
Local Ltac symex_read_hook ::= first [ sh_rd | dsl_cells_rd ].
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DSlA6a_1E.
Import DSlA6a_1E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
From Ltac2 Require Ltac2.
Module A3Arith.
  Import Ltac2.Ltac2.
  Ltac2 rec is_arith (t : constr) : bool :=
    lazy_match! t with
    | ?a /\ ?b => if is_arith a then is_arith b else false
    | @eq Z _ _ => true
    | ~ (@eq Z _ _) => true
    | Z.le _ _ => true
    | Z.lt _ _ => true
    | Z.ge _ _ => true
    | Z.gt _ _ => true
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
End A3Arith.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section Walk.
Local Set Default Proof Using "All".
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation SP := (sp - 368).
Local Abbreviation K := DSLOW_FRAME6a.
Local Abbreviation FR := DSLOW_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HIS : rng RNG (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo) := dkf_imgsh _ _ _ _ _ _ _ HF.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6aE.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p (zin0 zp) ds := ZRH6aE_L _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HI0 : arr_len (cs_input (ds_strm ds)) = 0 := ZRH6aE_I0 _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Lemma FRf : rng RNG (sp - 5088) 5088.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRs : rng RNG S 5968.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRw : rng RNG W (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & H & _). exact H. Qed.
Lemma FRv : rng RNG PV (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRh : rng RNG HD (2 * hs).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & H & _). exact H. Qed.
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
Lemma FRwd : rng RNG (W / 2 ^ 3 + 2147450880) ((W + 2 * ws - 1) / 2 ^ 3 - W / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & HW & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG W (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRvd : rng RNG (PV / 2 ^ 3 + 2147450880) ((PV + 2 * ws - 1) / 2 ^ 3 - PV / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & HPV & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG PV (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRhd : rng RNG (HD / 2 ^ 3 + 2147450880) ((HD + 2 * hs - 1) / 2 ^ 3 - HD / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & HHD & _).
  pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  exact (wsr_divK RNG HD (2 * hs) ltac:(lia) ltac:(lia) H).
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
Local Ltac keep_arith := idtac; ltac2:(A3Arith.run ()).
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Local Ltac shadow_num :=
  repeat match goal with |- context [shadow_of ?x] =>
    let v := eval vm_compute in (shadow_of x) in change (shadow_of x) with v end.
Local Ltac acc_by H :=
  eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | first [lia | rewrite ?Z.mod_small by lia; lia]].
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | shadow_num; div_lia0].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_pending_buf p] => acc_div FRpd
      | context [p_window p] => acc_div FRwd
      | context [p_prev p] => acc_div FRvd
      | context [p_head p] => acc_div FRhd
      | context [p_strm p] => acc_div FRzd
      | context [S] => acc_div FRsd
      | _ => acc_div HIS
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_pending_buf p] => acc_by FRp
      | context [p_window p] => acc_by FRw
      | context [p_prev p] => acc_by FRv
      | context [p_head p] => acc_by FRh
      | context [p_strm p] => acc_by FRz
      | context [S] => acc_by FRs
      | _ => acc_by FRi
      end
  end.
Lemma AF_wbytes_topS : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (wbytes m (zw b) bs).
Proof.
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    rewrite ?ZRF_zin0_6a. unfold ZRF. cbn [in_franges]. left. lia.
Qed.
Local Ltac sh_close :=
  lazymatch goal with
  | |- ?a / 2 ^ 3 + 2147450881 <= ?lo \/ ?hi <= ?a / 2 ^ 3 + 2147450880 =>
      match goal with
      | H1 : amem_rng ?L _ |- _ =>
          match a with context [L] =>
          match goal with
          | H2 : amem_rng ?L2 _ |- _ =>
              match lo with context [L2] =>
                eapply (sh_apartS a lo hi _ _ _ _ H1);
                  [unfold ds6_SIZE, zsl_SIZE; lia | exact H2 | unfold ds6_SIZE, zsl_SIZE; lia
                  | unfold ds6_SIZE, zsl_SIZE; lia]
              end
          end end
      end
  end.
Local Ltac side_closer :=
  try solve [ assumption
            | sh_close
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
            | symexF_acc
            | lazymatch goal with |- context [_ / _] => div_lia0 end ].
Definition dslVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6)].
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
Local Ltac lia_bandE := lia.
Local Ltac sh_rd1 :=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw (?x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      first [ match goal with
              | H : shz0 segs m ?P ?len |- _ =>
                  let B := fresh "Bsh" in
                  assert (B : 0 <= P /\ 0 < len /\ P + len <= 2 ^ 60 /\ P <= x < P + len) by lia;
                  exact (sh0_rd segs m P len x H (proj1 B) (proj1 (proj2 B)) (proj1 (proj2 (proj2 B))) (proj2 (proj2 (proj2 B))))
              end
            | match goal with
              | H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_shz0 segs m ?sp ?STK |- _ =>
                  let B := fresh "Bsh" in
                  assert (B : 0 <= sp - STK /\ 0 < STK /\ sp <= 2 ^ 60 /\ sp - STK <= x < sp) by lia;
                  exact (stk0_rd segs m sp STK x H (proj1 B) (proj1 (proj2 B)) (proj1 (proj2 (proj2 B))) (proj2 (proj2 (proj2 B))))
              end ]
  end.
Local Ltac symex_read_hook ::= first [ sh_rd1 | dsl_cells_rd ].
Local Ltac rg_tailE := match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => side_closer end.
Local Ltac acc_oneE := symex_cbn; try symexF_acc; rg_tailE.
Local Ltac sok_preE := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac sok_oneE :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto; rg_tailE.
Local Ltac sto_fastE :=
  apply symex_store_ok;
  [ lia | lia | lia
  | let x := fresh "x" in let Hx := fresh "Hx" in
    intros x Hx; match goal with W : forall y, _ -> ?mm y <> None |- _ => apply W; clear - Hx; lia end ].
Local Ltac sto_bandE :=
  apply symex_store_ok;
  [ lia | lia | lia
  | let x := fresh "x" in let Hx := fresh "Hx" in
    intros x Hx; match goal with W : forall y, _ -> ?mm y <> None |- _ => apply W; lia_bandE end ].
Local Ltac le64_sh :=
  lazymatch goal with
  | |- (?P + ?k) / 2 ^ 3 + ?c <= 2 ^ 64 =>
      let Hq := fresh "Hq" in
      assert (Hq : (P + k) / 2 ^ 3 <= 2 ^ 61);
      [ apply Z.div_le_upper_bound;
        [ first [ exact eq_refl | lia ]
        | first [ match goal with B : P + _ <= _ |- _ => clear - B; lia end
                | match goal with B : P <= _ |- _ => clear - B; lia end
                | match goal with B : context [P] |- _ => clear - B; lia end ] ]
      | clear - Hq; lia ]
  end.
Local Ltac sok_stoE :=
  (unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]));
  first [ (solve [le64_sh]) | (solve [sto_fastE]) | (solve [sto_bandE]) | (symex_auto; rg_tailE) ].
Local Ltac fb_preE := cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac fb_oneE := try exact I; try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto; rg_tailE.
Local Ltac vb_preE := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac vb_oneE := try exact I; symex_auto; rg_tailE.
Local Ltac scgE := symex_cbn; symex_auto; rg_tailE.
Local Ltac run_genF pins fuel dirs rds vbx pvx F1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dslVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs dslCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_genF_open pins fuel dirs rds vbx pvx F1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dslVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs dslCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac run_gen pins fuel dirs rds vbx pvx := run_genF pins fuel dirs rds vbx pvx F0.
Local Ltac run_gen_open pins fuel dirs rds vbx pvx := run_genF_open pins fuel dirs rds vbx pvx F0.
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
Lemma cell_write_same_eqS : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite land7_4S by lia; reflexivity
        | rewrite mod8_offS by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | apply bv_eq; vm_compute; reflexivity ].
Lemma cell_wo_offS : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 368) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 368)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 368 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof.
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.
Lemma cell_wo_off0S : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 368) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 368)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 368 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offS; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqS; [reflexivity | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 368, HB1 : sp - 368 + 368 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offS; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0S; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqS; [lia | val_eq | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.
Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd zin0 zp_in zp_out] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DSLOW_FRAME6a in H.
Lemma wbytes_localS : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.
Lemma DI_st_topS : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  unfold DSLOW_FR6a, DSLOW_FRAME6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DSLOW_FR6a; lia | lia]|].
  split; [| exact HS3]. unfold RZ.
  split; [apartF 0%nat 2%nat A; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 0%nat 3%nat A; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 0%nat 4%nat A; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 0%nat 6%nat A; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apply zsl_input_nil_6a; rewrite Ein; first [exact HI0 | exact HIN]|].
  split; [apartF 0%nat 7%nat A; unfold zsl_outA6a in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  unfold RZmisc.
  split; [apply (trees_rod_clear_wr R6a _ _ HRC); (apply wr_ok_wbytes; [apply wr_ok_refl | intros x Hx; apply MF; lia | lia | lia])|].
  split.
  { refine (rom_agree6a ROM [(a, Z.of_nat (length bs))] m _ HRL HRD _ _).
    - apply agree_out_wbytes; try lia; [apply agree_out_refl | apply sub_franges_here; lia].
    - intros x Hx. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x). rewrite ?ZRF_zin0_6a. unfold ZRF. cbn [in_franges]. lia. }
  split; [intros x Hx; apply wbytes_localS; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
  intros x Hx. apply wbytes_grows. exact (HGR x Hx).
Qed.
Local Ltac wb_down n M :=
  lazymatch n with
  | Datatypes.O => M
  | Datatypes.S ?k => lazymatch M with wbytes ?M1 _ _ => wb_down k M1 | _ => M end
  end.
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      first [ lazymatch goal with _ : DeflKit6aE.DI _ _ _ _ _ _ _ _ _ _ M _, _ : AF6a _ _ _ _ _ _ _ M |- _ => idtac end
            | dia_top_up HDI HAF M M1 a bs ]
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end
with dia_top_up HDI HAF M M1 a bs :=
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : DeflKit6aE.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold DSLOW_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold DSLOW_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end.
Local Ltac frame_agree :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
          | let x := fresh "x" in let Hx := fresh "Hx" in
            intros x Hx; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; lia ]);
  apply agree_out_refl.
Local Ltac open_m HDI HAF HSPL :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in let HC := fresh "HC" in let MF := fresh "MF" in let HGRm := fresh "HGRm" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & HGRm) & HC); unfold mapped in MF;
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DSLOW_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L96 & L256 & L240 & L232 & L216 & L208 & L224 & L80 & L8 & L56 & L88 & L104 & L0 & L200
                      & L112 & L64 & L40 & L192 & L136 & L128 & L120 & L160 & L152 & L184 & L176 & L168 & L48
                      & L144 & L72);
  unfold cell in L96, L256, L240, L232, L216, L208, L224, L80, L8, L56, L88, L104, L0, L200, L112, L64, L40, L192,
    L136, L128, L120, L160, L152, L184, L176, L168, L48, L144, L72;
  pose proof (ubt_S8 _ _ (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH)) as US8;
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws; pose proof (wf_lbs _ HWF) as Wlbs;
  pose proof (DeflSlow6_1_free.wf_ao _ HWF) as Wao;
  let A01 := fresh "A01" in apartF 0%nat 1%nat A01.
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
Local Abbreviation FRMSL := (DSlA6a_1E.FRMSL sp).
Local Abbreviation SPLL := (DSlA6a_1E.SPLL S flush sp).
Local Abbreviation HREGSL := (DSlA6a_1E.HREGSL S sp).
Local Abbreviation IREGSL := (DSlA6a_1E.IREGSL S sp).
Local Abbreviation FRETL := (DSlA6a_1E.FRETL S sp).
Local Abbreviation FREGSL := (DSlA6a_1E.FREGSL S sp).
Local Abbreviation LREGSL := (DSlA6a_1E.LREGSL S sp).
Local Abbreviation DREGSL := (DSlA6a_1E.DREGSL S sp).
Local Abbreviation CRETL := (DSlA6a_1E.CRETL S sp).
Local Abbreviation ILREGSL := (DSlA6a_1E.ILREGSL S sp).
Local Abbreviation fp_towerL := (DSlA6a_1E.fp_towerL S p zp).
Local Abbreviation FNREGSL := (DSlA6a_1E.FNREGSL S sp).
Local Ltac the_DI := match goal with H : DeflKit6aE.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac region_sep :=
  lazymatch goal with
  | |- _ \/ _ =>
      change (2 ^ 1) with 2 in *;
      first [ let A := fresh "Ap" in apartF 1%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 3%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 2%nat A; lia
            | let A := fresh "Ap" in apartF 3%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 3%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 2%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 6%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 6%nat A; lia
            | let A := fresh "Ap" in apartF 5%nat 6%nat A; lia
            | change (2 ^ 2) with 4 in *; lia ]
  end.
Local Ltac bcond_close :=
  rewrite ?szwrap32_small by lia;
  repeat first [ rewrite (Z.mod_small _ (2 ^ 64)) by lia | rewrite mod64_negS by lia ];
  lia.
Local Ltac keep_frame HFRM HSPL :=
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold DSlA6a_1E.FRMSL in F;
  destruct F as (F360 & F352 & F344 & F336 & F328 & F320 & F312 & F304 & F296 & F288 & F280 & F272 & F264);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold DSlA6a_1E.SPLL in K;
  destruct K as (K96 & K256 & K240 & K232 & K216 & K208 & K224 & K80 & K8 & K56 & K88 & K104 & K0 & K200
                 & K112 & K64 & K40 & K192 & K136 & K128 & K120 & K160 & K152 & K184 & K176 & K168 & K48
                 & K144 & K72).
Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16
               | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].
Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].
Local Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6aE.DI _ _ _ _ _ _ _ _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_match ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_available ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | DeflSlow6_1_free.KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold DSLOW_FR6a; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Local Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.
Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6aE.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.
Local Ltac gdo_sub := unfold GDo; repeat first [ apply sub_franges_here; cbn; unfold ds6_SIZE, zsl_SIZE in *; lia
                                              | apply sub_franges_later ].
Local Ltac af_fwd_rec HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      af_fwd_rec HAF M1;
      lazymatch goal with H1 : AF6a _ _ _ _ _ _ _ M1 |- _ =>
        let H2 := fresh "HAF" in
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DSLOW_FR6a; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              | pose proof (AF_wbytes ROM mem S p zp ds flush ra sp K FR HA (ds_strm ds) M1 a bs H1 ltac:(lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; gdo_sub) ltac:(lia)) as H2 ];
        clear H1
      end
  | _ => let H := fresh "HAF" in pose proof HAF as H
  end.
Local Ltac st_fin HDI HAF EXTRA REGS :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 368) by lia; assert (HB1 : sp - 368 + 368 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : DeflKit6aE.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold DSlA6a_1E.FRMSL; repeat split; frame_cells|];
      split; [unfold DSlA6a_1E.SPLL; repeat split; frame_cells|];
      EXTRA; REGS HR Hfr
    end
  end.
Lemma img_SL : S + 5968 <= IMG6A_LO \/ IMG6A_HI <= S.
Proof.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _).
  apply img_apartL; [| lia]. intros x Hx Hi.
  exact (zrh_img _ _ _ _ _ _ _ HL x ltac:(rewrite ?ZRF_zin0_6a; unfold ZRF; cbn [in_franges]; right; left; unfold ds6_SIZE; lia) Hi).
Qed.
Lemma img_PBL : PB + PBL <= IMG6A_LO \/ IMG6A_HI <= PB.
Proof.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HPB & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  apply img_apartL; [| lia]. intros x Hx Hi.
  exact (zrh_img _ _ _ _ _ _ _ HL x
           ltac:(rewrite ?ZRF_zin0_6a; unfold ZRF; cbn [in_franges]; right; right; right; right; right; left; lia) Hi).
Qed.
Local Ltac img_sep :=
  lazymatch goal with
  | |- _ \/ _ =>
      pose proof img_SL as IS; pose proof img_PBL as IP;
      pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & AS5 & _);
      unfold amem_rng, SHB, HIGHMEM_LO, IMG6A_LO, IMG6A_HI, ds6_SIZE in IS, IP, AS1, AS5;
      change (2 ^ 3) with 8 in *; change (2 ^ 2) with 4 in *; Z.div_mod_to_equations; lia
  end.
Local Ltac got_rd :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 8 = Some bs /\ bytes_le_to_Z bs = ?v =>
    match goal with H : cell sg m ?a0 8 _ |- _ =>
      replace (zw a) with (zw a0) by (f_equal; lia);
      eapply (cell_read_at sg m a0 8 _ v H); rewrite Z.mod_small by (cbn; lia); reflexivity
    end
  end.
Local Ltac tab_rd C i :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 1 = Some bs /\ bytes_le_to_Z bs = ?v =>
    eapply (bytes_read_at sg m _ _ _ i a v C);
      [ lia | first [ pose proof (length_code_bound i); lia | pose proof (dist_code_bound i); lia ]
      | lia | first [ reflexivity | assumption | symmetry; assumption ] ]
  end.
Local Ltac tr_rd CF :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = ?v =>
    lazymatch type of CF with cell _ _ ?a0 _ _ =>
      replace (zw a) with (zw a0) by (f_equal; change (2 ^ 2) with 4 in *; lia);
      eapply (cell_read_at sg m a0 2 _ v CF); rewrite Z.mod_small by (change (8 * Z.of_nat 2) with 16; lia);
      reflexivity
    end
  end.
Local Ltac side_only tac := lazymatch goal with _ : regs_ok _ _ _ |- _ => idtac | |- _ => tac end.
Local Abbreviation OUTB := (zp_out zp).
Definition TREGSL (R : bvmap 5 word) : Prop :=
  getr R 29 = zw S /\ getr R 30 = zw (S + 96) /\ getr R 31 = zw (S + 5900) /\ getr R 1 = zw (S + 5888)
  /\ getr R 23 = zw 2147450880 /\ getr R 17 = zw (S + 160) /\ getr R 16 = zw (S + 176) /\ getr R 5 = zw (S + 164)
  /\ getr R 2 = zw SP /\ getr R 6 = zw ((S + 172) / 2 ^ 3 + 2147450880)
  /\ getr R 9 = zw (S + 172).
Definition FPDREGSL (R : bvmap 5 word) (len : Z) : Prop :=
  getr R 8 = zw S /\ getr R 24 = zw strm /\ getr R 26 = zw ((S + 172) / 2 ^ 3 + 2147450880)
  /\ getr R 23 = zw 2147450880 /\ getr R 2 = zw SP
  /\ getr R 27 = zw (S + 32) /\ getr R 20 = zw ((S + 32) / 2 ^ 3 + 2147450880)
  /\ getr R 25 = zw (S + 40) /\ getr R 18 = zw ((S + 40) / 2 ^ 3 + 2147450880)
  /\ getr R 22 = zw (strm + 32) /\ getr R 21 = zw ((strm + 32) / 2 ^ 3 + 2147450880)
  /\ getr R 19 = zw len /\ getr R 9 = zw (S + 172).
Lemma zext32_smallL : forall a, 0 <= a < 2 ^ 32 -> (a * 2 ^ 32) mod 2 ^ 64 / 2 ^ 32 = a.
Proof. intros a Ha. rewrite Z.mod_small by lia. rewrite Z.div_mul by lia. reflexivity. Qed.
Lemma fp_len_equL : forall X, 0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) ->
  fp_len X = (if cs_avail_out (ds_strm X) <? ds_pending X then cs_avail_out (ds_strm X) else ds_pending X)
  /\ 0 <= fp_len X <= ds_pending X /\ fp_len X <= cs_avail_out (ds_strm X).
Proof.
  intros X Hp Ha. unfold fp_len. rewrite wrap32_mod, Z.mod_small by lia.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia.
Qed.
Definition fpc_pcL (X : deflate_state) : word :=
  if fp_len X =? 0 then ((waddr! (AddrAS.f_deflate_slow + 0xd88)) : word) else ((waddr! AddrAS.f___asan_memcpy) : word).
Definition FPCPINSL : list (Z * expr) :=
  [(8, EVar 32%nat); (24, EVar 35%nat); (26, EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880));
   (23, ELit 2147450880); (2, EVar 33%nat); (9, EAdd (EVar 32%nat) (ELit 172))].
Definition FPC_CLOBL : list reg := [1; 5; 6; 9; 10; 11; 12; 16; 17; 18; 19; 20; 21; 22; 25; 27; 29; 30; 31]%bv.
Local Ltac fpc_fin :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [first [intros ?; exfalso; lia | intros _; unfold TREGSL; repeat split; reg1 HR Hfr]|];
    split; [first [intros ?; exfalso; lia | intros _; unfold FPDREGSL; repeat split; reg1 HR Hfr]|];
    fr_weak Hfr
  end.
Local Ltac fpc_run X dirs rds :=
  run_gen FPCPINSL 50%nat dirs rds
    [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
    [strm; ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)));
     PB + ds_pending_out X];
  try solve [spill_rd | region_sep | bcond_close].
Local Ltac fpc_run_open X dirs rds :=
  run_gen_open FPCPINSL 50%nat dirs rds
    [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
    [strm; ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)));
     PB + ds_pending_out X].
Local Ltac rg_tailF := rg_tailE; try solve [spill_rd | region_sep | bcond_close].
Local Ltac acc_oneF := symex_cbn; try symexF_acc; rg_tailF.
Local Ltac sok_oneF :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto; rg_tailF.
Local Ltac sok_stoF :=
  (unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]));
  first [ (solve [le64_sh]) | (solve [sto_fastE]) | (solve [sto_bandE]) | (symex_auto; rg_tailF) ].
Local Ltac fb_oneF := try exact I; try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto; rg_tailF.
Local Ltac vb_oneF := try exact I; symex_auto; rg_tailF.
Local Ltac scgF := symex_cbn; symex_auto; rg_tailF.
Lemma fpc_blkL_c1 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m ->
  getr regs 8 = zw S -> getr regs 24 = zw strm -> getr regs 26 = zw ((S + 172) / 2 ^ 3 + 2147450880) ->
  getr regs 23 = zw 2147450880 -> getr regs 2 = zw SP -> getr regs 9 = zw (S + 172) ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= ds_pending_out X <= PBL ->
  cs_avail_out (ds_strm X) < ds_pending X -> cs_avail_out (ds_strm X) = 0 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate_slow + 0xc40)) : word) m s6a_rom)
           (mkst R (fpc_pcL X) m s6a_rom)
    /\ (fp_len X = 0 -> TREGSL R)
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 1 = ((waddr! (AddrAS.f_deflate_slow + 0xce0)) : word)
        /\ FPDREGSL R (fp_len X))
    /\ (forall r : reg, reg_in r FPC_CLOBL = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL P8 P24 P26 P23 P2 P9 Hpd Hpo K1 K2. open_m HDI HAF HSPL.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof HC as (_ & _ & _ & _ & Eout & Hao & Hol).
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40. pose proof (ds6a_pending_out _ _ _ _ Hsc) as C32.
  pose proof (zsl_avail_out s6a_segs _ _ _ _ _ Zs) as Z32. pose proof (zsl_next_out s6a_segs _ _ _ _ _ Zs) as Z24.
  unfold cell in C40, C32, Z32, Z24.
  destruct (fp_len_equL X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  unfold fpc_pcL. rewrite Efl in *.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)) as [Hlt|Hge].
  - pose proof (zext32_smallL (cs_avail_out (ds_strm X)) ltac:(lia)) as Hzx.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + fpc_run_open X [true; false; false; true]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 36%nat); RVal (EAdd (EVar 32%nat) (ELit 96));
         RVal (EAdd (EVar 32%nat) (ELit 5900)); RVal (EAdd (EVar 32%nat) (ELit 5888));
         RVal (EAdd (EVar 32%nat) (ELit 160)); RVal (EAdd (EVar 32%nat) (ELit 176));
         RVal (EAdd (EVar 32%nat) (ELit 164)); RVal (EVar 37%nat); RVal (EVar 32%nat)].
      6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
      6-16: acc_oneF.
      5: sok_preE.
      7-9: sok_oneF.
      6: sok_stoF.
      5: sok_stoF.
      4: (sxF_fb; rg_tailF).
      3: (sxF_vb; rg_tailF).
      2: (sxF_pins; rg_tailF).
      1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
      2-15: scgF.
      1: (symex_cbn; first [ solve [symex_read_auto] | (symex_auto; rg_tailF) ]).
      all: try solve [rewrite Hz in *; first [lia | bcond_close]].
      fpc_fin.
    + exfalso; lia.
  - exfalso; lia.
Qed.
Lemma fpc_blkL_c2 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m ->
  getr regs 8 = zw S -> getr regs 24 = zw strm -> getr regs 26 = zw ((S + 172) / 2 ^ 3 + 2147450880) ->
  getr regs 23 = zw 2147450880 -> getr regs 2 = zw SP -> getr regs 9 = zw (S + 172) ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= ds_pending_out X <= PBL ->
  cs_avail_out (ds_strm X) < ds_pending X -> cs_avail_out (ds_strm X) <> 0 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate_slow + 0xc40)) : word) m s6a_rom)
           (mkst R (fpc_pcL X) m s6a_rom)
    /\ (fp_len X = 0 -> TREGSL R)
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 1 = ((waddr! (AddrAS.f_deflate_slow + 0xce0)) : word)
        /\ FPDREGSL R (fp_len X))
    /\ (forall r : reg, reg_in r FPC_CLOBL = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL P8 P24 P26 P23 P2 P9 Hpd Hpo K1 K2. open_m HDI HAF HSPL.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof HC as (_ & _ & _ & _ & Eout & Hao & Hol).
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40. pose proof (ds6a_pending_out _ _ _ _ Hsc) as C32.
  pose proof (zsl_avail_out s6a_segs _ _ _ _ _ Zs) as Z32. pose proof (zsl_next_out s6a_segs _ _ _ _ _ Zs) as Z24.
  unfold cell in C40, C32, Z32, Z24.
  destruct (fp_len_equL X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  unfold fpc_pcL. rewrite Efl in *.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)) as [Hlt|Hge].
  - pose proof (zext32_smallL (cs_avail_out (ds_strm X)) ltac:(lia)) as Hzx.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + exfalso; lia.
    + pose proof (sx32_u64_nz (cs_avail_out (ds_strm X)) ltac:(lia)) as Hsx.
      fpc_run_open X [true; false; false; false; true; true]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 36%nat); RVal (EAdd (EVar 32%nat) (ELit 96));
         RVal (EAdd (EVar 32%nat) (ELit 5900)); RVal (EAdd (EVar 32%nat) (ELit 5888));
         RVal (EAdd (EVar 32%nat) (ELit 160)); RVal (EAdd (EVar 32%nat) (ELit 176));
         RVal (EAdd (EVar 32%nat) (ELit 164)); RVal (EVar 37%nat); RVal (EVar 32%nat);
         RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat)].
      6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
      6-20: acc_oneF.
      5: sok_preE.
      11: sok_stoF.
      10: sok_stoF.
      7-9: sok_oneF.
      6: sok_stoF.
      5: sok_stoF.
      4: (sxF_fb; rg_tailF).
      3: (sxF_vb; rg_tailF).
      2: (sxF_pins; rg_tailF).
      1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
      21: (symex_cbn; first [ solve [symex_read_auto] | (symex_auto; rg_tailF) ]).
      20: (symex_cbn; first [ solve [symex_read_auto] | (symex_auto; rg_tailF) ]).
      19: scgF.
      18: (symex_cbn; first [ solve [symex_read_auto] | (symex_auto; rg_tailF) ]).
      2-17: scgF.
      1: (symex_cbn; first [ solve [symex_read_auto] | (symex_auto; rg_tailF) ]).
      fpc_fin.
  - exfalso; lia.
Qed.
Lemma fpc_blkL_c3 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m ->
  getr regs 8 = zw S -> getr regs 24 = zw strm -> getr regs 26 = zw ((S + 172) / 2 ^ 3 + 2147450880) ->
  getr regs 23 = zw 2147450880 -> getr regs 2 = zw SP -> getr regs 9 = zw (S + 172) ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= ds_pending_out X <= PBL ->
  ds_pending X <= cs_avail_out (ds_strm X) -> ds_pending X < cs_avail_out (ds_strm X) -> ds_pending X = 0 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate_slow + 0xc40)) : word) m s6a_rom)
           (mkst R (fpc_pcL X) m s6a_rom)
    /\ (fp_len X = 0 -> TREGSL R)
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 1 = ((waddr! (AddrAS.f_deflate_slow + 0xce0)) : word)
        /\ FPDREGSL R (fp_len X))
    /\ (forall r : reg, reg_in r FPC_CLOBL = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL P8 P24 P26 P23 P2 P9 Hpd Hpo K1 K2 K3. open_m HDI HAF HSPL.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof HC as (_ & _ & _ & _ & Eout & Hao & Hol).
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40. pose proof (ds6a_pending_out _ _ _ _ Hsc) as C32.
  pose proof (zsl_avail_out s6a_segs _ _ _ _ _ Zs) as Z32. pose proof (zsl_next_out s6a_segs _ _ _ _ _ Zs) as Z24.
  unfold cell in C40, C32, Z32, Z24.
  destruct (fp_len_equL X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  unfold fpc_pcL. rewrite Efl in *.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)) as [Hlt|Hge].
  - exfalso; lia.
  - pose proof (sx32_u64_ge (cs_avail_out (ds_strm X)) (ds_pending X) ltac:(lia) ltac:(lia) ltac:(lia)) as Hsx.
    pose proof (zext32_smallL (ds_pending X) ltac:(lia)) as Hzx.
    destruct (Z.ltb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Hplt|Hpeq].
    +
      destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
      * fpc_run_open X [true; false; true; true]
          [RVal (ELit 0); RVal (ELit 0); RVal (EVar 36%nat); RVal (EAdd (EVar 32%nat) (ELit 96));
           RVal (EAdd (EVar 32%nat) (ELit 5900)); RVal (EAdd (EVar 32%nat) (ELit 5888));
           RVal (EAdd (EVar 32%nat) (ELit 160)); RVal (EAdd (EVar 32%nat) (ELit 176));
           RVal (EAdd (EVar 32%nat) (ELit 164)); RVal (EVar 37%nat); RVal (EVar 32%nat)].
        6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
        6-16: acc_oneF.
        5: sok_preE.
        5-9: sok_oneF.
        4: (sxF_fb; rg_tailF).
        3: (sxF_vb; rg_tailF).
        2: (sxF_pins; rg_tailF).
        1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
        2-15: scgF.
        1: (symex_cbn; first [ solve [symex_read_auto] | (symex_auto; rg_tailF) ]).
        all: try solve [rewrite Hz in *; first [lia | bcond_close]].
        fpc_fin.
      * exfalso; lia.
    + exfalso; lia.
Qed.
Lemma fpc_blkL_c4 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m ->
  getr regs 8 = zw S -> getr regs 24 = zw strm -> getr regs 26 = zw ((S + 172) / 2 ^ 3 + 2147450880) ->
  getr regs 23 = zw 2147450880 -> getr regs 2 = zw SP -> getr regs 9 = zw (S + 172) ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= ds_pending_out X <= PBL ->
  ds_pending X <= cs_avail_out (ds_strm X) -> ds_pending X < cs_avail_out (ds_strm X) -> ds_pending X <> 0 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate_slow + 0xc40)) : word) m s6a_rom)
           (mkst R (fpc_pcL X) m s6a_rom)
    /\ (fp_len X = 0 -> TREGSL R)
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 1 = ((waddr! (AddrAS.f_deflate_slow + 0xce0)) : word)
        /\ FPDREGSL R (fp_len X))
    /\ (forall r : reg, reg_in r FPC_CLOBL = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL P8 P24 P26 P23 P2 P9 Hpd Hpo K1 K2 K3. open_m HDI HAF HSPL.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof HC as (_ & _ & _ & _ & Eout & Hao & Hol).
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40. pose proof (ds6a_pending_out _ _ _ _ Hsc) as C32.
  pose proof (zsl_avail_out s6a_segs _ _ _ _ _ Zs) as Z32. pose proof (zsl_next_out s6a_segs _ _ _ _ _ Zs) as Z24.
  unfold cell in C40, C32, Z32, Z24.
  destruct (fp_len_equL X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  unfold fpc_pcL. rewrite Efl in *.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)) as [Hlt|Hge].
  - exfalso; lia.
  - pose proof (sx32_u64_ge (cs_avail_out (ds_strm X)) (ds_pending X) ltac:(lia) ltac:(lia) ltac:(lia)) as Hsx.
    pose proof (zext32_smallL (ds_pending X) ltac:(lia)) as Hzx.
    destruct (Z.ltb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Hplt|Hpeq].
    +
      destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
      * exfalso; lia.
      * fpc_run_open X [true; false; true; false; true; true]
          [RVal (ELit 0); RVal (ELit 0); RVal (EVar 36%nat); RVal (EAdd (EVar 32%nat) (ELit 96));
           RVal (EAdd (EVar 32%nat) (ELit 5900)); RVal (EAdd (EVar 32%nat) (ELit 5888));
           RVal (EAdd (EVar 32%nat) (ELit 160)); RVal (EAdd (EVar 32%nat) (ELit 176));
           RVal (EAdd (EVar 32%nat) (ELit 164)); RVal (EVar 37%nat); RVal (EVar 32%nat);
           RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat)].
        6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
        6-20: acc_oneF.
        5: sok_preE.
        11: sok_stoF.
        10: sok_stoF.
        7-9: sok_oneF.
        6: sok_stoF.
        5: sok_oneF.
        4: (sxF_fb; rg_tailF).
        3: (sxF_vb; rg_tailF).
        2: (sxF_pins; rg_tailF).
        1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
        21: scgF.
        20: (symex_cbn; first [ solve [symex_read_auto] | (symex_auto; rg_tailF) ]).
        19: scgF.
        18: (symex_cbn; first [ solve [symex_read_auto] | (symex_auto; rg_tailF) ]).
        2-17: scgF.
        1: (symex_cbn; first [ solve [symex_read_auto] | (symex_auto; rg_tailF) ]).
        fpc_fin.
    + exfalso; lia.
Qed.
Lemma fpc_blkL_c5 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m ->
  getr regs 8 = zw S -> getr regs 24 = zw strm -> getr regs 26 = zw ((S + 172) / 2 ^ 3 + 2147450880) ->
  getr regs 23 = zw 2147450880 -> getr regs 2 = zw SP -> getr regs 9 = zw (S + 172) ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= ds_pending_out X <= PBL ->
  ds_pending X <= cs_avail_out (ds_strm X) -> cs_avail_out (ds_strm X) <= ds_pending X -> ds_pending X = 0 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate_slow + 0xc40)) : word) m s6a_rom)
           (mkst R (fpc_pcL X) m s6a_rom)
    /\ (fp_len X = 0 -> TREGSL R)
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 1 = ((waddr! (AddrAS.f_deflate_slow + 0xce0)) : word)
        /\ FPDREGSL R (fp_len X))
    /\ (forall r : reg, reg_in r FPC_CLOBL = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL P8 P24 P26 P23 P2 P9 Hpd Hpo K1 K2 K3. open_m HDI HAF HSPL.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof HC as (_ & _ & _ & _ & Eout & Hao & Hol).
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40. pose proof (ds6a_pending_out _ _ _ _ Hsc) as C32.
  pose proof (zsl_avail_out s6a_segs _ _ _ _ _ Zs) as Z32. pose proof (zsl_next_out s6a_segs _ _ _ _ _ Zs) as Z24.
  unfold cell in C40, C32, Z32, Z24.
  destruct (fp_len_equL X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  unfold fpc_pcL. rewrite Efl in *.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)) as [Hlt|Hge].
  - exfalso; lia.
  - pose proof (sx32_u64_ge (cs_avail_out (ds_strm X)) (ds_pending X) ltac:(lia) ltac:(lia) ltac:(lia)) as Hsx.
    pose proof (zext32_smallL (ds_pending X) ltac:(lia)) as Hzx.
    destruct (Z.ltb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Hplt|Hpeq].
    + exfalso; lia.
    +
      assert (Epa : ds_pending X = cs_avail_out (ds_strm X)) by lia.
      destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
      * fpc_run_open X [true; false; false; true]
          [RVal (ELit 0); RVal (ELit 0); RVal (EVar 36%nat); RVal (EAdd (EVar 32%nat) (ELit 96));
           RVal (EAdd (EVar 32%nat) (ELit 5900)); RVal (EAdd (EVar 32%nat) (ELit 5888));
           RVal (EAdd (EVar 32%nat) (ELit 160)); RVal (EAdd (EVar 32%nat) (ELit 176));
           RVal (EAdd (EVar 32%nat) (ELit 164)); RVal (EVar 37%nat); RVal (EVar 32%nat)].
        6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
        6-16: acc_oneF.
        5: sok_preE.
        5-9: sok_oneF.
        4: (sxF_fb; rg_tailF).
        3: (sxF_vb; rg_tailF).
        2: (sxF_pins; rg_tailF).
        1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
        2-15: scgF.
        1: (symex_cbn; first [ solve [symex_read_auto] | (symex_auto; rg_tailF) ]).
        all: try solve [rewrite Hz in *; first [lia | bcond_close]].
        all: try solve [rewrite Epa in *; first [lia | bcond_close]].
        fpc_fin.
      * exfalso; lia.
Qed.
Lemma fpc_blkL_c6 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m ->
  getr regs 8 = zw S -> getr regs 24 = zw strm -> getr regs 26 = zw ((S + 172) / 2 ^ 3 + 2147450880) ->
  getr regs 23 = zw 2147450880 -> getr regs 2 = zw SP -> getr regs 9 = zw (S + 172) ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= ds_pending_out X <= PBL ->
  ds_pending X <= cs_avail_out (ds_strm X) -> cs_avail_out (ds_strm X) <= ds_pending X -> ds_pending X <> 0 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate_slow + 0xc40)) : word) m s6a_rom)
           (mkst R (fpc_pcL X) m s6a_rom)
    /\ (fp_len X = 0 -> TREGSL R)
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 1 = ((waddr! (AddrAS.f_deflate_slow + 0xce0)) : word)
        /\ FPDREGSL R (fp_len X))
    /\ (forall r : reg, reg_in r FPC_CLOBL = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL P8 P24 P26 P23 P2 P9 Hpd Hpo K1 K2 K3. open_m HDI HAF HSPL.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof HC as (_ & _ & _ & _ & Eout & Hao & Hol).
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40. pose proof (ds6a_pending_out _ _ _ _ Hsc) as C32.
  pose proof (zsl_avail_out s6a_segs _ _ _ _ _ Zs) as Z32. pose proof (zsl_next_out s6a_segs _ _ _ _ _ Zs) as Z24.
  unfold cell in C40, C32, Z32, Z24.
  destruct (fp_len_equL X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  unfold fpc_pcL. rewrite Efl in *.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)) as [Hlt|Hge].
  - exfalso; lia.
  - pose proof (sx32_u64_ge (cs_avail_out (ds_strm X)) (ds_pending X) ltac:(lia) ltac:(lia) ltac:(lia)) as Hsx.
    pose proof (zext32_smallL (ds_pending X) ltac:(lia)) as Hzx.
    destruct (Z.ltb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Hplt|Hpeq].
    + exfalso; lia.
    +
      assert (Epa : ds_pending X = cs_avail_out (ds_strm X)) by lia.
      destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
      * exfalso; lia.
      * fpc_run_open X [true; false; false; false; true; true]
          [RVal (ELit 0); RVal (ELit 0); RVal (EVar 36%nat); RVal (EAdd (EVar 32%nat) (ELit 96));
           RVal (EAdd (EVar 32%nat) (ELit 5900)); RVal (EAdd (EVar 32%nat) (ELit 5888));
           RVal (EAdd (EVar 32%nat) (ELit 160)); RVal (EAdd (EVar 32%nat) (ELit 176));
           RVal (EAdd (EVar 32%nat) (ELit 164)); RVal (EVar 37%nat); RVal (EVar 32%nat);
           RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat)].
        6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
        6-20: acc_oneF.
        5: sok_preE.
        11: sok_stoF.
        6-10: sok_oneF.
        5: sok_stoF.
        4: (sxF_fb; rg_tailF).
        3: (sxF_vb; rg_tailF).
        2: (sxF_pins; rg_tailF).
        1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
        21: scgF.
        20: (symex_cbn; first [ solve [symex_read_auto] | (symex_auto; rg_tailF) ]).
        19: scgF.
        18: (symex_cbn; first [ solve [symex_read_auto] | (symex_auto; rg_tailF) ]).
        2-17: scgF.
        1: (symex_cbn; first [ solve [symex_read_auto] | (symex_auto; rg_tailF) ]).
        all: try solve [rewrite Epa in *; first [lia | bcond_close]].
        rewrite Epa. fpc_fin.
Qed.
Lemma fpc_blkL : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m ->
  getr regs 8 = zw S -> getr regs 24 = zw strm -> getr regs 26 = zw ((S + 172) / 2 ^ 3 + 2147450880) ->
  getr regs 23 = zw 2147450880 -> getr regs 2 = zw SP -> getr regs 9 = zw (S + 172) ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= ds_pending_out X <= PBL ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate_slow + 0xc40)) : word) m s6a_rom)
           (mkst R (fpc_pcL X) m s6a_rom)
    /\ (fp_len X = 0 -> TREGSL R)
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 1 = ((waddr! (AddrAS.f_deflate_slow + 0xce0)) : word)
        /\ FPDREGSL R (fp_len X))
    /\ (forall r : reg, reg_in r FPC_CLOBL = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL P8 P24 P26 P23 P2 P9 Hpd Hpo.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)) as [Hlt|Hge].
  - destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + exact (fpc_blkL_c1 regs m1 m X HDI HAF HSPL P8 P24 P26 P23 P2 P9 Hpd Hpo Hlt Hz).
    + exact (fpc_blkL_c2 regs m1 m X HDI HAF HSPL P8 P24 P26 P23 P2 P9 Hpd Hpo Hlt Hnz).
  - destruct (Z.ltb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Hplt|Hpeq].
    + destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
      * exact (fpc_blkL_c3 regs m1 m X HDI HAF HSPL P8 P24 P26 P23 P2 P9 Hpd Hpo Hge Hplt Hz).
      * exact (fpc_blkL_c4 regs m1 m X HDI HAF HSPL P8 P24 P26 P23 P2 P9 Hpd Hpo Hge Hplt Hnz).
    + destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
      * exact (fpc_blkL_c5 regs m1 m X HDI HAF HSPL P8 P24 P26 P23 P2 P9 Hpd Hpo Hge Hpeq Hz).
      * exact (fpc_blkL_c6 regs m1 m X HDI HAF HSPL P8 P24 P26 P23 P2 P9 Hpd Hpo Hge Hpeq Hnz).
Qed.
Lemma le_bytes_sx32L : forall x, Z_to_le_bytes 4 (szwrap 32 x) = Z_to_le_bytes 4 x.
Proof. intros x. apply DeflSlow6_1_free.Z_to_le_bytes_mod_eq. apply szwrap_eqm. lia. Qed.
Definition FPDPINSL : list (Z * expr) :=
  [(8, EVar 32%nat); (24, EVar 35%nat); (26, EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880));
   (23, ELit 2147450880); (2, EVar 33%nat);
   (27, EAdd (EVar 32%nat) (ELit 32)); (20, EAdd (EShr (EAdd (EVar 32%nat) (ELit 32)) 3) (ELit 2147450880));
   (25, EAdd (EVar 32%nat) (ELit 40)); (18, EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880));
   (22, EAdd (EVar 35%nat) (ELit 32)); (21, EAdd (EShr (EAdd (EVar 35%nat) (ELit 32)) 3) (ELit 2147450880));
   (19, EVar 36%nat); (9, EAdd (EVar 32%nat) (ELit 172))].
Local Ltac fpd_fin :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    rewrite ?le_bytes_sx32L in Hms;
    exists R; split; [exact Hms|]; split; [unfold TREGSL; repeat split; reg1 HR Hfr | fr_weak Hfr]
  end.
Local Ltac fpd_run X len dirs rds :=
  run_gen FPDPINSL 70%nat dirs rds
    [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64);
     (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
    [strm; len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X);
     cs_total_out (ds_strm X); ds_pending X; PB];
  try solve [spill_rd | region_sep | bcond_close].
Local Ltac fpd_run_open X len dirs rds :=
  run_gen_open FPDPINSL 70%nat dirs rds
    [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64);
     (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
    [strm; len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X);
     cs_total_out (ds_strm X); ds_pending X; PB].
Local Ltac rg_tailD := rg_tailE; try solve [spill_rd | region_sep | bcond_close].
Local Ltac acc_oneD := symex_cbn; try symexF_acc; rg_tailD.
Local Ltac sok_oneD :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto; rg_tailD.
Local Ltac sok_stoD :=
  (unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]));
  first [ (solve [le64_sh]) | (solve [sto_fastE]) | (solve [sto_bandE]) | (symex_auto; rg_tailD) ].
Local Ltac fb_oneD := try exact I; try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto; rg_tailD.
Local Ltac vb_oneD := try exact I; symex_auto; rg_tailD.
Local Ltac scgD := symex_cbn; symex_auto; rg_tailD.
Lemma fpd_blkL_c1 : forall regs m1 M0 X len,
  DI m1 M0 X -> AF M0 -> SPLL M0 -> FPDREGSL regs len ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  ds_pending X - len = 0 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate_slow + 0xce0)) : word) M0 s6a_rom)
           (mkst R ((waddr! (AddrAS.f_deflate_slow + 0xd88)) : word) (fp_towerL M0 X len) s6a_rom)
    /\ TREGSL R
    /\ (forall r : reg, reg_in r [1; 5; 6; 10; 11; 16; 17; 29; 30; 31]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 M0 X len HDI HAF HSPL (P8 & P24 & P26 & P23 & P2 & P27 & P20 & P25 & P18 & P22 & P21 & P19 & P9)
         Hlen Hpd Hav Hpo0 Hpo1 Htot K1.
  open_m HDI HAF HSPL.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof HC as (_ & _ & _ & _ & Eout & Hao & Hol).
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T6. unfold ZRF in T6. cbn [nth fst snd] in T6.
  unfold mapped, zsl_SIZE in T6.
  pose proof (fun x Hx => HGRm x (T6 x Hx)) as MZm. cbv beta in MZm. clear T6.
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40. pose proof (ds6a_pending_out _ _ _ _ Hsc) as C32.
  pose proof (ds6a_pending_buf _ _ _ _ Hsc) as C16.
  pose proof (zsl_avail_out s6a_segs _ _ _ _ _ Zs) as Z32. pose proof (zsl_next_out s6a_segs _ _ _ _ _ Zs) as Z24.
  pose proof (zsl_total_out s6a_segs _ _ _ _ _ Zs) as Z40.
  unfold cell in C40, C32, C16, Z32, Z24, Z40.
  unfold DSlA6a_1E.fp_towerL.
  destruct (Z.eqb_spec (ds_pending X - len) 0) as [Hz|Hnz].
  - fpd_run_open X len [false; false; false; false; false; false]
      [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 32%nat);
       RVal (EAdd (EVar 32%nat) (ELit 96)); RVal (EAdd (EVar 32%nat) (ELit 5900)); RVal (EAdd (EVar 32%nat) (ELit 5888));
       RVal (EAdd (EVar 32%nat) (ELit 160)); RVal (EAdd (EVar 32%nat) (ELit 176)); RVal (EAdd (EVar 32%nat) (ELit 164));
       RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 42%nat)].
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
    6-29: acc_oneD.
    5: sok_preE.
    13-17: sok_oneD.
    9-12: sok_oneD.
    5-8: sok_oneD.
    4: (sxF_fb; rg_tailD).
    3: (sxF_vb; rg_tailD).
    2: (sxF_pins; rg_tailD).
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
    36-37: scgD.
    35: (symex_cbn; first [ solve [symex_read_auto] | (symex_auto; rg_tailD) ]).
    32-34: scgD.
    31: (symex_cbn; first [ solve [symex_read_auto] | (symex_auto; rg_tailD) ]).
    26-30: scgD.
    25: (symex_cbn; first [ solve [symex_read_auto] | (symex_auto; rg_tailD) ]).
    13-24: scgD.
    12: (symex_cbn; try solve [spill_rd | region_sep | bcond_close]).
    8-11: scgD.
    7: (symex_cbn; try solve [spill_rd | region_sep | bcond_close]).
    2-6: scgD.
    1: (symex_cbn; first [ solve [symex_read_auto] | (symex_auto; rg_tailD) ]).
    clear_aparts. fpd_fin.
  - exfalso; lia.
Qed.
Lemma fpd_blkL_c2 : forall regs m1 M0 X len,
  DI m1 M0 X -> AF M0 -> SPLL M0 -> FPDREGSL regs len ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  ds_pending X - len <> 0 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate_slow + 0xce0)) : word) M0 s6a_rom)
           (mkst R ((waddr! (AddrAS.f_deflate_slow + 0xd88)) : word) (fp_towerL M0 X len) s6a_rom)
    /\ TREGSL R
    /\ (forall r : reg, reg_in r [1; 5; 6; 10; 11; 16; 17; 29; 30; 31]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 M0 X len HDI HAF HSPL (P8 & P24 & P26 & P23 & P2 & P27 & P20 & P25 & P18 & P22 & P21 & P19 & P9)
         Hlen Hpd Hav Hpo0 Hpo1 Htot K1.
  open_m HDI HAF HSPL.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof HC as (_ & _ & _ & _ & Eout & Hao & Hol).
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T6. unfold ZRF in T6. cbn [nth fst snd] in T6.
  unfold mapped, zsl_SIZE in T6.
  pose proof (fun x Hx => HGRm x (T6 x Hx)) as MZm. cbv beta in MZm. clear T6.
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40. pose proof (ds6a_pending_out _ _ _ _ Hsc) as C32.
  pose proof (ds6a_pending_buf _ _ _ _ Hsc) as C16.
  pose proof (zsl_avail_out s6a_segs _ _ _ _ _ Zs) as Z32. pose proof (zsl_next_out s6a_segs _ _ _ _ _ Zs) as Z24.
  pose proof (zsl_total_out s6a_segs _ _ _ _ _ Zs) as Z40.
  unfold cell in C40, C32, C16, Z32, Z24, Z40.
  unfold DSlA6a_1E.fp_towerL.
  destruct (Z.eqb_spec (ds_pending X - len) 0) as [Hz|Hnz].
  - exfalso; lia.
  - fpd_run_open X len [false; false; false; true]
      [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 32%nat);
       RVal (EAdd (EVar 32%nat) (ELit 96)); RVal (EAdd (EVar 32%nat) (ELit 5900)); RVal (EAdd (EVar 32%nat) (ELit 5888));
       RVal (EAdd (EVar 32%nat) (ELit 160)); RVal (EAdd (EVar 32%nat) (ELit 176)); RVal (EAdd (EVar 32%nat) (ELit 164));
       RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 41%nat)].
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
    6-25: acc_oneD.
    5: sok_preE.
    11-15: sok_oneD.
    5-10: sok_oneD.
    4: (sxF_fb; rg_tailD).
    3: (sxF_vb; rg_tailD).
    2: (sxF_pins; rg_tailD).
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
    26-28: scgD.
    25: (symex_cbn; first [ solve [symex_read_auto] | (symex_auto; rg_tailD) ]).
    13-24: scgD.
    12: (symex_cbn; try solve [spill_rd | region_sep | bcond_close]).
    8-11: scgD.
    7: (symex_cbn; try solve [spill_rd | region_sep | bcond_close]).
    1-6: scgD.
    clear_aparts. fpd_fin.
Qed.
Lemma fpd_blkL : forall regs m1 M0 X len,
  DI m1 M0 X -> AF M0 -> SPLL M0 -> FPDREGSL regs len ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate_slow + 0xce0)) : word) M0 s6a_rom)
           (mkst R ((waddr! (AddrAS.f_deflate_slow + 0xd88)) : word) (fp_towerL M0 X len) s6a_rom)
    /\ TREGSL R
    /\ (forall r : reg, reg_in r [1; 5; 6; 10; 11; 16; 17; 29; 30; 31]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 M0 X len HDI HAF HSPL HREG Hlen Hpd Hav Hpo0 Hpo1 Htot.
  destruct (Z.eqb_spec (ds_pending X - len) 0) as [Hz|Hnz].
  - exact (fpd_blkL_c1 regs m1 M0 X len HDI HAF HSPL HREG Hlen Hpd Hav Hpo0 Hpo1 Htot Hz).
  - exact (fpd_blkL_c2 regs m1 M0 X len HDI HAF HSPL HREG Hlen Hpd Hav Hpo0 Hpo1 Htot Hnz).
Qed.
Definition TPINSL : list (Z * expr) :=
  [(29, EVar 32%nat); (30, EAdd (EVar 32%nat) (ELit 96)); (31, EAdd (EVar 32%nat) (ELit 5900));
   (1, EAdd (EVar 32%nat) (ELit 5888)); (23, ELit 2147450880); (17, EAdd (EVar 32%nat) (ELit 160));
   (16, EAdd (EVar 32%nat) (ELit 176)); (5, EAdd (EVar 32%nat) (ELit 164)); (2, EVar 33%nat);
   (6, EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880)); (9, EAdd (EVar 32%nat) (ELit 172))].
Lemma ltail_blkL : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> cell s6a_segs m (SP + 248) 8 (S / 2 ^ 3) -> TREGSL regs ->
  0 <= ds_strstart X < 2 ^ 31 - 1 -> 1 <= ds_lookahead X < 2 ^ 31 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate_slow + 0xd88)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrAS.f_deflate_slow + 0x15c)) : word) M s6a_rom)
    /\ DI m1 M (ltail_st X) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ HREGSL R /\ getr R 10 = zw (strm + 32)
    /\ (forall r : reg, reg_in r [8; 9; 10; 11; 18; 26]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL H248 HRG Hst Hlk. open_m HDI HAF HSPL. unfold cell in H248.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof HRG as (Q29 & Q30 & Q31 & Q1 & Q23 & Q17 & Q16 & Q5 & Q2 & Q6 & Q9).
  pose proof (ds6a_strstart _ _ _ _ Hsc) as C172. pose proof (ds6a_lookahead _ _ _ _ Hsc) as C180.
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0.
  unfold cell in C172, C180, C0. rewrite Z.add_0_r in C0.
  run_gen_open TPINSL 40%nat [false; false; false; true]
    [RVal (ELit 0); RVal (EVar 35%nat);
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 180)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EAdd (EVar 32%nat) (ELit 168)); RVal (EAdd (EVar 32%nat) (ELit 180)); RVal (EAdd (EVar 32%nat) (ELit 184));
     RVal (EVar 36%nat); RVal (EShr (EVar 32%nat) 3); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0)]
    [(35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 2 ^ 63)] [ds_strstart X; ds_lookahead X; strm].
  6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
  6-19: acc_oneE.
  5: sok_preE.
  9-12: sok_oneE.
  5-8: sok_oneE.
  4: (sxF_fb; rg_tailE).
  3: (sxF_vb; rg_tailE).
  2: (sxF_pins; rg_tailE).
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
  16-20: scgE.
  15: (symex_cbn; first [ solve [symex_read_auto] | (symex_auto; rg_tailE) ]).
  14: scgE.
  13: symex_cbn.
  6-12: scgE.
  5: symex_cbn.
  1-4: scgE.
  all: try solve [spill_rd | region_sep | bcond_close].
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    di_fwd HDI M [KStrstart; KLookahead]; af_fwd_rec HAF M;
    exists R, M; split; [exact Hms|];
    split; [eq_DI; unfold ltail_st; st_close idtac|];
    split; [the_AF|];
    split; [intros a0 w0 v0 Hc Ha1 Ha2;
            repeat (apply cell_write_other;
                    [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                    | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
            exact Hc |];
    split; [unfold DSlA6a_1E.HREGSL; repeat split; reg1 HR Hfr|];
    split; [reg1 HR Hfr | fr_weak Hfr]
  end.
Qed.
End Walk.
End FXG.

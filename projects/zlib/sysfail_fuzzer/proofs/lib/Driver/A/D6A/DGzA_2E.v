(* SPDX-License-Identifier: MIT *)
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
  ZIface GzHeader DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate DeflateGz LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflBlkApi6aE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZsPtrsZin0S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflKit6aE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflKitA6aE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflKitF6aE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflStgAE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflChainA_ME. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflPreAE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DKitDAE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import CkNullF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DGzA_1E.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac symex_read_hook ::= sh_rd.
Lemma sh_top_leS : forall x, x <= 2 ^ 64 -> x / 2 ^ 3 + 2147450881 <= 2 ^ 64.
Proof. intros x Hx. assert (x / 2 ^ 3 <= 2 ^ 61) by (apply Z.div_le_upper_bound; lia). lia. Qed.
Lemma sh_bot_leS : forall x, 0 <= x -> 0 <= x / 2 ^ 3 + 2147450880.
Proof. intros x Hx. assert (0 <= x / 2 ^ 3) by (apply Z.div_pos; lia). lia. Qed.
#[local] Ltac symex_auto ::=
  try solve [ lazymatch goal with
              | |- ?x / 2 ^ 3 + 2147450881 <= 2 ^ 64 => apply (sh_top_leS x); lia
              | |- 0 <= ?x / 2 ^ 3 + 2147450880 => apply (sh_bot_leS x); lia
              end
            | assumption
            | reflexivity
            | (lazymatch goal with |- ?G => symex_arith_prop G end); lia
            | symex_ret_auto
            | symex_read_auto
            | symex_store_auto
            | symex_sok_auto
            | lia
            | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock).
Local Abbreviation strm := (p_strm p).
Local Abbreviation SP := (sp - 336).
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K DEFL_FR6a.
Hypothesis HF : DKF RNG K S sp p zp ds.
Hypothesis HKM : forall m', agree_out (ZRF K S sp p zp ds) mem m' -> (forall x, mem x <> None -> m' x <> None) ->
  AHEAPa L RNG st LB m'.
Hypothesis CRCNF : crc32_null_run6aF.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis HROMI : forall m, ROM m -> Mem.mem_inv s6a_segs m.
Hypothesis HKW : DEFL_FR6a + 96 + 4096 <= K.
Let HH : DKH ROM mem S p zp ds flush ra sp K DEFL_FR6a := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HL : ZRH6a K mem S sp p (zin0 zp) ds := ZRH6aE_L _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HI0 : arr_len (cs_input (ds_strm ds)) = 0 := ZRH6aE_I0 _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Local Abbreviation DI := (DeflKit6aE.DI ROM mem S p zp ds sp K DEFL_FR6a).
Local Abbreviation AF := (AF6a S p zp ds sp K DEFL_FR6a).
Local Abbreviation STMT := (dstg_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB).
Local Abbreviation DREG := (dregA S p flush sp).
Let FRf : rng RNG (sp - K) K := ltac:(eapply FRfD; eassumption).
Let FRi : rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) := ltac:(eapply FRiD; eassumption).
Let FRs : rng RNG S 5968 := ltac:(eapply FRsD; eassumption).
Let FRp : rng RNG (p_pending_buf p) (ds_lit_bufsize ds * 4) := ltac:(eapply FRpD; eassumption).
Let FRz : rng RNG strm 112 := ltac:(eapply FRzD; eassumption).
Let FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1) :=
  ltac:(eapply FRsdD; eassumption).
Let FRpd : rng RNG (p_pending_buf p / 2 ^ 3 + 2147450880)
             ((p_pending_buf p + ds_lit_bufsize ds * 4 - 1) / 2 ^ 3 - p_pending_buf p / 2 ^ 3 + 1) :=
  ltac:(eapply FRpdD; eassumption).
Let FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1) :=
  ltac:(eapply FRzdD; eassumption).
Let FRis : rng RNG (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo) := ltac:(eapply FRisD; eassumption).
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
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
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
Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd zin0 zp_in zp_out] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.
Local Ltac apart_close :=
  lazymatch goal with |- _ \/ _ => idtac end;
  let A01 := fresh "A" in let A05 := fresh "A" in let A06 := fresh "A" in
  let A15 := fresh "A" in let A16 := fresh "A" in let A56 := fresh "A" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56; lia.
Local Ltac side_closer :=
  try solve [ assumption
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
            | first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]
            | symexF_acc
            | spill_rd
            | apart_close ].
Local Ltac side_fast :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= 2 ^ 64 => first [ apply (sh_top_leS x); lia | side_closer ]
  | |- 0 <= ?x / 2 ^ 3 + 2147450880 => first [ apply (sh_bot_leS x); lia | side_closer ]
  | |- _ => side_closer
  end.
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
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCA in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_fast
  end.
Local Ltac run_gen_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCA in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac reg1 HR Hfr :=
  first [ lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].
Local Ltac dreg_at HREG r v H := pose proof (HREG r v ltac:(cbn [dreg_of app In]; tauto)) as H.
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqD; [reflexivity | first [reflexivity | lia] | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | first [reflexivity | lia] | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 336, HB1 : sp - 336 + 336 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end ]);
  try assumption.
Local Ltac lia_nd0 := repeat match goal with H : _ \/ _ |- _ => clear H end; lia.
Local Ltac lia_nd := first [ lia_nd0 | lia ].
Local Ltac clear_band := repeat match goal with H : _ \/ _ |- _ =>
  match type of H with context [17594333495296] => clear H end end.
Local Ltac gzsc :=
  first [ reflexivity | (rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status; lia_nd0) | (rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status; clear_band; lia) | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status;
          lia
        | vm_compute; reflexivity ].
Local Ltac in_zrf :=
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; unfold ZRF, ds6_SIZE, zsl_SIZE; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; first [ (clear - Hx; lia) | lia_nd0 | (clear_band; lia) | lia ].
Local Ltac kit_side :=
  lazymatch goal with
  | |- DKHA _ _ _ _ _ _ _ _ _ _ _ => exact HA
  | |- DKF _ _ _ _ _ _ _ => exact HF
  | |- DeflKit6aE.DI _ _ _ _ _ _ _ _ _ _ _ _ => idtac
  | |- AF6a _ _ _ _ _ _ _ _ => idtac
  | |- FRMSD _ _ _ /\ _ => idtac
  | |- forall x, _ <= x < _ -> in_franges _ x => in_zrf
  | |- _ <= _ \/ _ <= _ => rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; first [ lia_nd0 | (clear_band; lia) | lia ]
  | |- _ => first [ (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia_nd0) | gzsc | (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia) ]
  end.
Local Ltac af_chain := repeat (eapply AF_wbytes_ZD; kit_side).
Local Ltac fr_chain := repeat (eapply frame_keep3D; kit_side).
Local Ltac aparts :=
  let A01 := fresh "A01" in let A05 := fresh "A05" in let A06 := fresh "A06" in
  let A15 := fresh "A15" in let A16 := fresh "A16" in let A56 := fresh "A56" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56.
Definition gz_xflA (Y : deflate_state) : Z :=
  if Z.eqb (ds_level Y) 9 then 2
  else if Z.leb Z_HUFFMAN_ONLY (ds_strategy Y) || Z.ltb (ds_level Y) 2 then 4 else 0.
Definition gzn_st (Y : deflate_state) : deflate_state :=
  set_status (put_byte (put_byte (put_byte (put_byte (put_byte (put_byte (put_byte Y 0) 0) 0) 0) 0) (gz_xflA Y))
    OS_CODE) BUSY_STATE.
Lemma xfl_machA : forall Y, ds_level Y <> 9 -> 0 <= ds_level Y <= 9 -> 0 <= ds_strategy Y <= 4 ->
  gz_xflA Y = Z.lor (if ds_level Y <? 2 then 1 else 0) (Z.lxor (if ds_strategy Y <? 2 then 1 else 0) 1) * 2 ^ 2.
Proof.
  intros Y H9 Hl Hs. unfold gz_xflA, Z_HUFFMAN_ONLY. rewrite (proj2 (Z.eqb_neq _ _) H9).
  destruct (Z.ltb_spec (ds_level Y) 2), (Z.leb_spec 2 (ds_strategy Y)), (Z.ltb_spec (ds_strategy Y) 2);
    cbn [orb]; first [lia | reflexivity].
Qed.
Lemma gzn_mem : forall m1 m Y (regs0 : bvmap 5 word) c,
  DI m1 m Y -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m ->
  0 <= ds_pending Y -> ds_pending Y + 7 <= ds_lit_bufsize ds * 4 -> gz_xflA Y mod 2 ^ 8 = c mod 2 ^ 8 ->
  let M :=
    wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes
      (wbytes m (zw (S + 40)) (Z_to_le_bytes 8 (ds_pending Y + 1)))
      (zw (p_pending_buf p + ds_pending Y)) (Z_to_le_bytes 1 0))
      (zw (S + 40)) (Z_to_le_bytes 8 (ds_pending Y + 2))) (zw (p_pending_buf p + ds_pending Y + 1)) (Z_to_le_bytes 1 0))
      (zw (S + 40)) (Z_to_le_bytes 8 (ds_pending Y + 3))) (zw (p_pending_buf p + ds_pending Y + 2)) (Z_to_le_bytes 1 0))
      (zw (S + 40)) (Z_to_le_bytes 8 (ds_pending Y + 4))) (zw (p_pending_buf p + ds_pending Y + 3)) (Z_to_le_bytes 1 0))
      (zw (S + 40)) (Z_to_le_bytes 8 (ds_pending Y + 5))) (zw (p_pending_buf p + ds_pending Y + 4)) (Z_to_le_bytes 1 0))
      (zw (S + 40)) (Z_to_le_bytes 8 (ds_pending Y + 6))) (zw (p_pending_buf p + ds_pending Y + 5)) (Z_to_le_bytes 1 c))
      (zw (S + 40)) (Z_to_le_bytes 8 (ds_pending Y + 7))) (zw (p_pending_buf p + ds_pending Y + 6)) (Z_to_le_bytes 1 3))
      (zw (S + 8)) (Z_to_le_bytes 4 113) in
  DI m1 M (gzn_st Y) /\ AF M /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M).
Proof.
  intros m1 m Y regs0 c HDI HAF HFR3 Hp0 Hp7 Hc M.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO, DEFL_FR6a in *. subst M.
  split.
  { unfold gzn_st. eapply DI_st_statusD; first [exact HA | reflexivity | idtac].
    do 7 (eapply DI_put_byteD; kit_side).
    exact HDI. }
  split; [eapply AF_wbytes_ZD; kit_side|].
  eapply AF_wbytes_ZD; kit_side.
  eapply AF_wbytes_ZD; kit_side.
  eapply AF_wbytes_ZD; kit_side.
  eapply AF_wbytes_ZD; kit_side.
  eapply AF_wbytes_ZD; kit_side.
  eapply AF_wbytes_ZD; kit_side.
  eapply AF_wbytes_ZD; kit_side.
  eapply AF_wbytes_ZD; kit_side.
  eapply AF_wbytes_ZD; kit_side.
  eapply AF_wbytes_ZD; kit_side.
  eapply AF_wbytes_ZD; kit_side.
  eapply AF_wbytes_ZD; kit_side.
  eapply AF_wbytes_ZD; kit_side.
  eapply AF_wbytes_ZD; kit_side.
  af_chain; exact HAF.
  aparts. clear A06 A15 A16 A56. fr_chain. exact HFR3.
Qed.
Local Ltac rg_tailC := match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => side_fast end.
Local Ltac acc_oneC := symex_cbn; try symexF_acc; rg_tailC.
Local Ltac sok_preC := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac sok_oneC :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto; rg_tailC.
Local Ltac lia_bandC := repeat match goal with H : _ \/ _ |- _ => lazymatch type of H with context [17594333495296] => fail | _ => clear H end end; lia.
Local Ltac sto_fastC :=
  apply symex_store_ok;
  [ lia | lia | lia
  | let x := fresh "x" in let Hx := fresh "Hx" in
    intros x Hx; match goal with W : forall y, _ -> ?mm y <> None |- _ => apply W; clear - Hx; lia end ].
Local Ltac sto_bandC :=
  apply symex_store_ok;
  [ lia | lia | lia
  | let x := fresh "x" in let Hx := fresh "Hx" in
    intros x Hx; match goal with W : forall y, _ -> ?mm y <> None |- _ => apply W; lia_bandC end ].
Local Ltac sok_stoC :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]);
  first [ solve [sto_fastC] | solve [sto_bandC] | (symex_auto; rg_tailC) ].
Local Ltac scgC := symex_cbn; symex_auto; rg_tailC.
Local Ltac apCnd i j := let A := fresh "A" in apartF i j A; revert A; repeat match goal with H : _ \/ _ |- _ => clear H end; intro A; lia.
Local Ltac dv_bd := repeat match goal with H : context [_ / _] |- _ => clear H end; repeat match goal with H : _ \/ _ |- _ => lazymatch type of H with context [17594333495296] => fail | _ => clear H end end;
                    change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia.
Local Lemma gzn_hdr_9 : forall regs m1 m Y (regs0 : bvmap 5 word),
  DI m1 m Y -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 27 = zw S -> getr regs 25 = zw (S + 40) ->
  getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) -> getr regs 11 = zw 0 -> getr regs 10 = zw (S + 16) ->
  getr regs 13 = zw strm -> getr regs 14 = zw ((S + 16) / 2 ^ 3 + 2147450880) ->
  0 <= ds_pending Y -> ds_pending Y + 7 <= ds_lit_bufsize ds * 4 -> 0 <= ds_level Y <= 9 -> 0 <= ds_strategy Y <= 4 ->
  ds_level Y = 9 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate + 0x9b4)) : word) m s6a_rom)
      (mkst R ((waddr! AddrAS.f_flush_pending) : word) M s6a_rom)
    /\ DI m1 M (gzn_st Y) /\ AF M /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M)
    /\ getr R 1 = ((waddr! (AddrAS.f_deflate + 0x1090)) : word) /\ getr R 10 = zw strm /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y regs0 HDI HAF HFR3 P2 P18 P27 P25 P22 P11 P10 P13 P14 Hp0 Hp7 Hlv Hsg L9.
  pose proof HFR3 as (HFRM & HSPL & H176).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof HDI as (HB & HRZ & HS3). pose proof HRZ as (_ & _ & _ & _ & _ & _ & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _).
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40. pose proof (ds6a_pending_buf _ _ _ _ Hsc) as C16.
  pose proof (ds6a_level _ _ _ _ Hsc) as C196. pose proof (ds6a_strategy _ _ _ _ Hsc) as C200.
  pose proof HSPL as (_ & _ & _ & _ & _ & _ & Q176 & Q184 & _).
  unfold cell in C40, C16, C196, C200, Q176, Q184.
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _). unfold ds6_SIZE, zsl_SIZE in SSS, SST.
  pose proof (DeflKitA6aE.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _).
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in A0, A1, A5, A6.
  unfold mapped, ds6_SIZE, dsl_SIZE in MF, MS, MP. unfold HIGHMEM_LO, DEFL_FR6a in *.
  rewrite L9 in C196.
    run_gen_open ([(2, EVar 33%nat); (18, ELit 2147450880); (27, EVar 32%nat); (25, EAdd (EVar 32%nat) (ELit 40));
              (22, EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880)); (11, ELit 0);
              (10, EAdd (EVar 32%nat) (ELit 16)); (13, EVar 35%nat);
              (14, EAdd (EShr (EAdd (EVar 32%nat) (ELit 16)) 3) (ELit 2147450880))]) 120%nat
      [true; true; true; true; true; true; true; true; true; false; true; true; true; true; true]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat);
       RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0);
       RVal (ELit 0); RVal (ELit 9);
       RVal (ELit 0); RVal (ELit 0);
       RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EAdd (EVar 32%nat) (ELit 8))]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 63)] [ds_pending Y; p_pending_buf p].
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
    45-50: acc_oneC.
    39-44: acc_oneC.
    33-38: acc_oneC.
    27-32: acc_oneC.
    21-26: acc_oneC.
    15-20: acc_oneC.
    9-14: acc_oneC.
    6-8: acc_oneC.
    5: sok_preC.
    27: sok_stoC.
    26: sok_stoC.
    25: sok_stoC.
    24: sok_stoC.
    23: sok_stoC.
    22: sok_stoC.
    21: sok_stoC.
    20: sok_stoC.
    19: sok_stoC.
    18: sok_stoC.
    17: sok_stoC.
    16: sok_stoC.
    15: sok_stoC.
    14: sok_stoC.
    13: sok_stoC.
    12: sok_stoC.
    11: sok_stoC.
    10: sok_stoC.
    9: sok_stoC.
    8: sok_stoC.
    7: sok_stoC.
    6: sok_stoC.
    5: sok_stoC.
    4: (sxF_fb; rg_tailC).
    3: (sxF_vb; rg_tailC).
    2: (sxF_pins; rg_tailC).
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
    53-55: scgC.
    52: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
    51: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
    50: (symex_cbn; first [ solve [spill_rd] | (symex_auto; rg_tailC) ]).
    49: (symex_cbn; first [ solve [apCnd 0%nat 1%nat] | (symex_auto; rg_tailC) ]).
    48: (symex_cbn; first [ solve [apCnd 0%nat 5%nat] | (symex_auto; rg_tailC) ]).
    47: scgC.
    46: (symex_cbn; first [ solve [(rewrite Z.mod_small by lia; sh_rd)] | (symex_auto; rg_tailC) ]).
    45: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
    44: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
    43: scgC.
    42: (symex_cbn; first [ solve [(rewrite Z.mod_small by lia; sh_rd)] | (symex_auto; rg_tailC) ]).
    41: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
    40: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
    39: scgC.
    38: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
    37: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
    36: scgC.
    35: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
    34: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
    30-33: scgC.
    29: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
    28: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
    27: scgC.
    26: (symex_cbn; first [ solve [(rewrite Z.mod_small by lia; sh_rd)] | (symex_auto; rg_tailC) ]).
    25: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
    24: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
    23: scgC.
    22: (symex_cbn; first [ solve [(rewrite Z.mod_small by lia; sh_rd)] | (symex_auto; rg_tailC) ]).
    21: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
    20: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
    19: scgC.
    18: (symex_cbn; first [ solve [(rewrite Z.mod_small by lia; sh_rd)] | (symex_auto; rg_tailC) ]).
    17: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
    16: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
    14-15: scgC.
    13: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
    12: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
    11: (symex_cbn; first [ solve [apCnd 1%nat 5%nat] | (symex_auto; rg_tailC) ]).
    9-10: scgC.
    8: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
    2-7: scgC.
    1: scgC.
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-GZN9" g; fail end.
    pose proof (gzn_mem m1 m Y regs0 2 HDI HAF HFR3 Hp0 Hp7 ltac:(unfold gz_xflA; rewrite L9; reflexivity)) as G.
    cbv zeta in G. destruct G as (D1 & D2 & D3).
    exists R. eexists. split; [exact Hms|].
    split; [exact D1|]. split; [exact D2|]. split; [exact D3|].
    repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.
Local Lemma gzn_hdr_X : forall regs m1 m Y (regs0 : bvmap 5 word),
  DI m1 m Y -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 27 = zw S -> getr regs 25 = zw (S + 40) ->
  getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) -> getr regs 11 = zw 0 -> getr regs 10 = zw (S + 16) ->
  getr regs 13 = zw strm -> getr regs 14 = zw ((S + 16) / 2 ^ 3 + 2147450880) ->
  0 <= ds_pending Y -> ds_pending Y + 7 <= ds_lit_bufsize ds * 4 -> 0 <= ds_level Y <= 9 -> 0 <= ds_strategy Y <= 4 ->
  ds_level Y <> 9 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate + 0x9b4)) : word) m s6a_rom)
      (mkst R ((waddr! AddrAS.f_flush_pending) : word) M s6a_rom)
    /\ DI m1 M (gzn_st Y) /\ AF M /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M)
    /\ getr R 1 = ((waddr! (AddrAS.f_deflate + 0x1090)) : word) /\ getr R 10 = zw strm /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y regs0 HDI HAF HFR3 P2 P18 P27 P25 P22 P11 P10 P13 P14 Hp0 Hp7 Hlv Hsg L9.
  pose proof HFR3 as (HFRM & HSPL & H176).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof HDI as (HB & HRZ & HS3). pose proof HRZ as (_ & _ & _ & _ & _ & _ & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _).
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40. pose proof (ds6a_pending_buf _ _ _ _ Hsc) as C16.
  pose proof (ds6a_level _ _ _ _ Hsc) as C196. pose proof (ds6a_strategy _ _ _ _ Hsc) as C200.
  pose proof HSPL as (_ & _ & _ & _ & _ & _ & Q176 & Q184 & _).
  unfold cell in C40, C16, C196, C200, Q176, Q184.
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _). unfold ds6_SIZE, zsl_SIZE in SSS, SST.
  pose proof (DeflKitA6aE.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _).
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in A0, A1, A5, A6.
  unfold mapped, ds6_SIZE, dsl_SIZE in MF, MS, MP. unfold HIGHMEM_LO, DEFL_FR6a in *.
  run_gen_open ([(2, EVar 33%nat); (18, ELit 2147450880); (27, EVar 32%nat); (25, EAdd (EVar 32%nat) (ELit 40));
              (22, EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880)); (11, ELit 0);
              (10, EAdd (EVar 32%nat) (ELit 16)); (13, EVar 35%nat);
              (14, EAdd (EShr (EAdd (EVar 32%nat) (ELit 16)) 3) (ELit 2147450880))]) 120%nat
      [true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat);
       RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0);
       RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat);
       RVal (ELit 0); RVal (ELit 0);
       RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EAdd (EVar 32%nat) (ELit 8))]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 63); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31)]
      [ds_pending Y; p_pending_buf p; ds_level Y; ds_strategy Y].
  6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
  47-52: acc_oneC.
  41-46: acc_oneC.
  35-40: acc_oneC.
  29-34: acc_oneC.
  23-28: acc_oneC.
  17-22: acc_oneC.
  11-16: acc_oneC.
  6-10: acc_oneC.
  5: sok_preC.
  28: sok_stoC.
  27: sok_stoC.
  26: sok_stoC.
  25: sok_stoC.
  24: sok_stoC.
  23: sok_stoC.
  22: sok_stoC.
  21: sok_stoC.
  20: sok_stoC.
  19: sok_stoC.
  18: sok_stoC.
  17: sok_stoC.
  16: sok_stoC.
  15: sok_stoC.
  14: sok_stoC.
  13: sok_stoC.
  12: sok_stoC.
  11: sok_stoC.
  10: sok_stoC.
  9: sok_stoC.
  8: sok_stoC.
  7: sok_stoC.
  6: sok_stoC.
  5: sok_stoC.
  4: (sxF_fb; rg_tailC).
  3: (sxF_vb; rg_tailC).
  2: (sxF_pins; rg_tailC).
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
  58-60: scgC.
  57: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
  56: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
  55: (symex_cbn; first [ solve [spill_rd] | (symex_auto; rg_tailC) ]).
  54: (symex_cbn; first [ solve [apCnd 0%nat 1%nat] | (symex_auto; rg_tailC) ]).
  53: (symex_cbn; first [ solve [apCnd 0%nat 5%nat] | (symex_auto; rg_tailC) ]).
  52: scgC.
  51: (symex_cbn; first [ solve [(rewrite Z.mod_small by lia; sh_rd)] | (symex_auto; rg_tailC) ]).
  50: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
  49: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
  48: scgC.
  47: (symex_cbn; first [ solve [(rewrite Z.mod_small by lia; sh_rd)] | (symex_auto; rg_tailC) ]).
  46: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
  45: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
  44: scgC.
  43: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
  42: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
  41: scgC.
  40: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
  39: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
  36-38: scgC.
  35: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
  34: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
  30-33: scgC.
  29: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
  28: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
  27: scgC.
  26: (symex_cbn; first [ solve [(rewrite Z.mod_small by lia; sh_rd)] | (symex_auto; rg_tailC) ]).
  25: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
  24: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
  23: scgC.
  22: (symex_cbn; first [ solve [(rewrite Z.mod_small by lia; sh_rd)] | (symex_auto; rg_tailC) ]).
  21: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
  20: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
  19: scgC.
  18: (symex_cbn; first [ solve [(rewrite Z.mod_small by lia; sh_rd)] | (symex_auto; rg_tailC) ]).
  17: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
  16: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
  14-15: scgC.
  13: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
  12: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
  11: (symex_cbn; first [ solve [apCnd 1%nat 5%nat] | (symex_auto; rg_tailC) ]).
  9-10: scgC.
  8: (symex_cbn; first [ solve [dv_bd] | (symex_auto; rg_tailC) ]).
  2-7: scgC.
  1: scgC.
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-GZNX" g; fail end.
    pose proof (gzn_mem m1 m Y regs0
                  (Z.lor (if ds_level Y <? 2 then 1 else 0) (Z.lxor (if ds_strategy Y <? 2 then 1 else 0) 1) * 2 ^ 2)
                  HDI HAF HFR3 Hp0 Hp7 ltac:(rewrite (xfl_machA Y L9 Hlv Hsg); reflexivity)) as G.
    cbv zeta in G. destruct G as (D1 & D2 & D3).
    exists R. eexists. split; [exact Hms|].
    split; [exact D1|]. split; [exact D2|]. split; [exact D3|].
    repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.
Lemma gzn_hdr : forall regs m1 m Y (regs0 : bvmap 5 word),
  DI m1 m Y -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 27 = zw S -> getr regs 25 = zw (S + 40) ->
  getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) -> getr regs 11 = zw 0 -> getr regs 10 = zw (S + 16) ->
  getr regs 13 = zw strm -> getr regs 14 = zw ((S + 16) / 2 ^ 3 + 2147450880) ->
  0 <= ds_pending Y -> ds_pending Y + 7 <= ds_lit_bufsize ds * 4 -> 0 <= ds_level Y <= 9 -> 0 <= ds_strategy Y <= 4 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_deflate + 0x9b4)) : word) m s6a_rom)
      (mkst R ((waddr! AddrAS.f_flush_pending) : word) M s6a_rom)
    /\ DI m1 M (gzn_st Y) /\ AF M /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M)
    /\ getr R 1 = ((waddr! (AddrAS.f_deflate + 0x1090)) : word) /\ getr R 10 = zw strm /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y regs0 HDI HAF HFR3 P2 P18 P27 P25 P22 P11 P10 P13 P14 Hp0 Hp7 Hlv Hsg.
  destruct (Z.eqb_spec (ds_level Y) 9) as [L9|L9].
  - exact (gzn_hdr_9 regs m1 m Y regs0 HDI HAF HFR3 P2 P18 P27 P25 P22 P11 P10 P13 P14 Hp0 Hp7 Hlv Hsg L9).
  - exact (gzn_hdr_X regs m1 m Y regs0 HDI HAF HFR3 P2 P18 P27 P25 P22 P11 P10 P13 P14 Hp0 Hp7 Hlv Hsg L9).
Qed.
End Walk.
End FXG.

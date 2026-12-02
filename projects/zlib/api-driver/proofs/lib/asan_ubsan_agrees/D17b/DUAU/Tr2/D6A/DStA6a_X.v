From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require L1SymSplitE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkStmtF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ReadBufB6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflCallTsbF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_E. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_H. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_K. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_L. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_N. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_O. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_R. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_T. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_V. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_W.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6A Require Import K34A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_1.
Import DStA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint).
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
Local Abbreviation SP := (sp - 240).
Local Abbreviation K := DSTORED_FRAME6a.
Local Abbreviation FR := DSTORED_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

Lemma FRf : rng RNG (sp - 4480) 4480.
Proof using HF. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
Proof using HF. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRs : rng RNG S 5968.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRp : rng RNG PB PBL.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : rng RNG strm 112.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HF HH.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof using HF HWF.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof using HF HH.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ?A \/ ?B => is_arithZ A; is_arithZ B
  | ~ ?A => is_arithZ A
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith := LiaFastL.prune_arith_ctx.
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => acc_by FRi
      end
  end.

Lemma AF_wbytes_top : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (wbytes m (zw b) bs).
Proof using HL.
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    unfold ZRF. cbn [in_franges]. left. lia.
Qed.

Local Ltac side_closer :=
  try solve [ assumption
            | lazymatch goal with |- ex _ => fail | |- context [_ / 2 ^ 3] => div_lia0 end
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
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | symexF_acc ].

Definition dsVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

Local Definition fp_hid (P : Prop) : Prop := P.
Local Ltac fp_hide :=
  repeat match goal with
         | H : ?P |- _ =>
             lazymatch P with
             | fp_hid _ => fail
             | context [_ \/ _] => change (fp_hid P) in H
             end
         end.
Local Ltac fp_unhide := unfold fp_hid in *.
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fp_hide; symexF s6a_segs DStA6a_2.dsCB fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  try fp_unhide;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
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
Local Ltac obF_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac scm :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac obF_acc_cut :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac run_open_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs DStA6a_2.dsCB fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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

Lemma cell_write_same_eq : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof using . intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite land7_4 by lia; reflexivity
        | rewrite mod8_off by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | lazymatch goal with |- context [ds_pending_buf_size ds - 5 <? ds_w_size ds] =>
            destruct (Z.ltb_spec (ds_pending_buf_size ds - 5) (ds_w_size ds));
            repeat (rewrite (szwrap_small 32) by lia); lia end
        | let E := fresh "E" in
          assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5)
            by (pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH); lia);
          destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity
        | apply bv_eq; vm_compute; reflexivity ].

Lemma cell_wo_off : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 240) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 240)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 240 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (B + c1)) bs) (B + c2) w2 v.
Proof using .
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0 : forall M (B c2 : Z) (w2 : nat) bs v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 240) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 240)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 240 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw B) bs) (B + c2) w2 v.
Proof using .
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_off; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eq; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eq; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 240, HB1 : sp - 240 + 240 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_off; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DSTORED_FRAME6a in H.

Lemma wbytes_localA : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof using .
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

Lemma DI_st_top2 : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof using HL.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  unfold DSTORED_FR6a, DSTORED_FRAME6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DSTORED_FR6a; lia | lia]|].
  split; [| exact HS3]. unfold RZ.
  split; [apartF 0%nat 2%nat A; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 0%nat 3%nat A; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 0%nat 4%nat A; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 0%nat 6%nat A; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apartF 0%nat 8%nat A; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; try lia; exact Zi|].
  split; [apartF 0%nat 7%nat A; unfold zsl_outA6a in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  unfold RZmisc.
  split; [apply (trees_rod_clear_wr R6a _ _ HRC); (apply wr_ok_wbytes; [apply wr_ok_refl | intros x Hx; apply MF; lia | lia | lia])|].
  split.
  { refine (rom_agree6a ROM [(a, Z.of_nat (length bs))] m _ HRL HRD _ _).
    - apply agree_out_wbytes; try lia; [apply agree_out_refl | apply sub_franges_here; lia].
    - intros x Hx. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x). unfold ZRF. cbn [in_franges]. lia. }
  split; [intros x Hx; apply wbytes_localA; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
  intros x Hx. apply wbytes_grows. exact (HGR x Hx).
Qed.

Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_top2 mb M1 X a bs H1 ltac:(unfold DSTORED_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_top M1 a bs H1' ltac:(unfold DSTORED_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

Local Ltac the_DI := match goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.

Local Abbreviation FRMSA := (DStA6a_1.FRMSA sp).
Local Abbreviation SPLA := (DStA6a_1.SPLA S ds flush sp).
Local Abbreviation HREGSA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_1.HREGSA S sp).

Local Ltac open_m HDI HAF HSPL HRG :=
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
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DSTORED_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L112 & L48 & L56 & L32 & L24 & L40 & L72 & L120 & L88 & L128 & L16 & L64 & L96 & L104 & L8
                      & L80);
  unfold cell in *;
  pose proof HRG as (Q8 & Q24 & Q18 & Q9 & Q20 & Q25 & Q26 & Q19 & Q2);
  let U := fresh "U" in pose proof (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH) as U;
  pose proof (ubt_S1 _ _ U) as US1; pose proof (ubt_S8 _ _ U) as US8; pose proof (ubt_strm1 _ _ U) as UT1;
  pose proof (ubt_strm8 _ _ U) as UT8; pose proof (ubt_pb1 _ _ U) as UPB; pose proof (ubt_win1 _ _ U) as UW1;
  clear U;
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws; pose proof (wf_lbs _ HWF) as Wlbs;
  let A01 := fresh "A01" in let A06 := fresh "A06" in let A16 := fresh "A16" in
  apartF 0%nat 1%nat A01; apartF 0%nat 6%nat A06; apartF 1%nat 6%nat A16.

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

Local Ltac u64_side :=
  try change (2 ^ 3) with 8 in *; rewrite ?szw_subA; repeat (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64 by lia);
  repeat match goal with |- context [(?a - ?b) mod 2 ^ 32] => rewrite (Z.mod_small (a - b) (2 ^ 32)) by lia end;
  repeat match goal with |- context [?a <? 2 ^ 31] => destruct (Z.ltb_spec a (2 ^ 31)) end; lia.

Local Ltac blk_fin1 :=
  cbn beta iota;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [unfold DStA6a_1.HREGSA; repeat split; reg1 HR Hfr|];
    repeat (split; [first [reg1 HR Hfr | match goal with |- ?g => idtac "REGFAIL" g end; fail] |]);
    first [fr_weak Hfr | match goal with |- ?g => idtac "FRFAIL" g end; fail]
  end.

Hypothesis HPBS : 5 <= ds_pending_buf_size ds < 2 ^ 31.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis HTABF : CkStmtF6a.ck_tabs_rngF RNG.
Hypothesis RBR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.read_buf_run6aF.
Local Abbreviation loop_runA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_H.loop_runA ROM mem S p zp ds flush ra sp RNG HA HF HPBS TFBITS AMEMCPY HTABF RBR).
Local Abbreviation used_runA := (DStA6a_N.used_runA ROM mem S p zp ds flush ra sp RNG HA HF AMEMCPY).
Local Abbreviation u10A := (DStA6a_K.u10A ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation mid_runA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_T.mid_runA ROM mem S p zp ds flush ra sp RNG HA HF AMEMCPY HTABF RBR).
Local Abbreviation fin_runA := (DStA6a_W.fin_runA ROM mem S p zp ds flush ra sp RNG HA HF TFBITS AMEMCPY).
Local Abbreviation epiA := (DStA6a_V.epiA ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation DI_st_bi_usedA := (DStA6a_W.DI_st_bi_usedA ROM mem S p zp ds flush ra sp HA).
Local Abbreviation AF_wbytes_S := (DStA6a_L.AF_wbytes_S ROM mem S p zp ds flush ra sp HA).
Local Abbreviation TOPA_wbytes_S := (DStA6a_L.TOPA_wbytes_S ROM mem S p zp ds flush ra sp HA).
Local Abbreviation FRMSA_top := (DStA6a_4.FRMSA_top sp).
Local Abbreviation SRA := (DStA6a_E.SRA mem S p zp ds sp).
Local Abbreviation MINBM := (wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds))).
Local Abbreviation AI0 := (cs_avail_in (ds_strm ds)).
Local Abbreviation NF := (Z.to_nat (cs_avail_out (ds_strm ds) + 1)).

Local Ltac kref := match goal with |- ?a = _ => exact_no_check (eq_refl a) end.

Local Ltac own_agree :=
  repeat (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                 | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]);
  apply agree_out_refl.

Local Ltac pro_fin2 HDI HAF :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 240) by lia; assert (HB1 : sp - 240 + 240 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M; exists R, M; split; [exact Hms|];
    split; [the_DI|]; split; [the_AF|];
    split; [unfold DStA6a_1.FRMSA; repeat split; frame_cells|];
    split; [unfold DStA6a_1.SPLA; repeat split; frame_cells|];
    split; [unfold DStA6a_1.HREGSA; repeat split; reg1 HR Hfr|];
    split; [own_agree | fr_weak Hfr]
  end.

Local Ltac pro_fin2_open HDI HAF :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 240) by lia; assert (HB1 : sp - 240 + 240 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M; exists R, M; split; [exact Hms|];
    split; [|split; [|split; [|split; [|split; [|split]]]]]
  end.
Local Ltac pf2_pre :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 240) by lia; assert (HB1 : sp - 240 + 240 <= 2 ^ 64) by lia.
Local Ltac pf2_dia HDI HAF :=
  lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ => dia_top HDI HAF M end.
Local Ltac dia_base HDI HAF :=
  let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'.
Local Ltac dia_step :=
  lazymatch goal with Hms : mstepsF _ _ _ (mkst _ _ ?M _) |- _ =>
  lazymatch goal with H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb ?M1 ?X |- _ =>
  lazymatch goal with H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
  lazymatch M with context [wbytes M1 (zw ?a) ?bs] =>
    let H2 := fresh "HDI" in let H2' := fresh "HAF" in
    pose proof (DI_st_top2 mb M1 X a bs H1 ltac:(unfold DSTORED_FR6a; lia)
                  ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
    pose proof (AF_wbytes_top M1 a bs H1' ltac:(unfold DSTORED_FR6a; lia)
                  ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
    clear H1 H1'
  end end end end.
Local Ltac dia_done :=
  lazymatch goal with Hms : mstepsF _ _ _ (mkst _ _ ?M _) |- _ =>
  lazymatch goal with _ : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ M _ |- _ => idtac
  | _ => fail 1 "dia_step did not reach the run's memory" end end.
Local Ltac pf2_rest :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    exists R, M; split; [exact Hms|];
    split; [|split; [|split; [|split; [|split; [|split]]]]]
  end.
Local Ltac pf2_regs :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
    unfold DStA6a_1.HREGSA; repeat split; reg1 HR Hfr end.
Local Ltac pf2_fr := lazymatch goal with Hfr : forall r : reg, _ |- _ => fr_weak Hfr end.

Lemma pro_blk2A_lt : forall regs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra ->
  5 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size ds < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds) < 2 ^ 32 ->
  ds_pending_buf_size ds - 5 < ws ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored) : word) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x174)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI M M ds /\ AF M /\ FRMSA M regs /\ SPLA M /\ HREGSA R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP, 240)] mem M
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [2; 8; 9; 10; 11; 12; 13; 14; 18; 19; 20; 24; 25; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HL HPBS HWF.
  intros regs P10 P11 P2 P1 Hpbs Hai T.
  pose proof (DI_init _ _ _ _ _ _ _ _ _ _ _ HH) as HDI. pose proof (dka_af _ _ _ _ _ _ _ _ _ _ _ HA) as HAF.
  pose proof HDI as (HB & HRZ & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & HGRm) & _). unfold mapped in MF.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO in HHI.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & _ & A6 & _).
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in A0, A1, A6.
  pose proof HAF as (RTC & SSS & _ & _ & _ & _ & SST & _). pose proof (proj1 RTC) as SB.
  unfold ds6_SIZE, zsl_SIZE in SSS, SST.
  destruct (shbase_cells s6a_segs _ SB) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs mem (zw (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs mem (zw (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  pose proof (fields_nth s6a_segs mem S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24. cbn in C24.
  pose proof (ds6a_w_size _ _ _ _ Hsc) as C80. pose proof (ds6a_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8. unfold cell in C24, C80, C0, C8.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH) as U.
  pose proof (ubt_S1 _ _ U) as US1. pose proof (ubt_S8 _ _ U) as US8. pose proof (ubt_strm1 _ _ U) as UT1.
  pose proof (ubt_strm8 _ _ U) as UT8. pose proof (ubt_pb1 _ _ U) as UPB. clear U.
  pose proof (u64_range (getr regs 1)) as U1. pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9.
  pose proof (u64_range (getr regs 18)) as U18. pose proof (u64_range (getr regs 19)) as U19. pose proof (u64_range (getr regs 20)) as U20.
  pose proof (u64_range (getr regs 21)) as U21. pose proof (u64_range (getr regs 22)) as U22. pose proof (u64_range (getr regs 23)) as U23.
  pose proof (u64_range (getr regs 24)) as U24. pose proof (u64_range (getr regs 25)) as U25. pose proof (u64_range (getr regs 26)) as U26.
  pose proof (u64_range (getr regs 27)) as U27.
  apartF 0%nat 1%nat A01. apartF 0%nat 6%nat A06.
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 0 ltac:(lia)) as M0. unfold ZRF in M0. cbn [nth fst snd] in M0.
  unfold mapped, DSTORED_FRAME6a in M0. unfold DSTORED_FRAME6a in HHI, Hsp.
  destruct (Z.ltb_spec (ds_pending_buf_size ds - 5) ws) as [T'|T']; [clear T' | exfalso; clear - T T'; lia].
  run_open_gen ([(10, EVar 32%nat); (11, EVar 34%nat); (2, EAdd (EVar 33%nat) (ELit 240))]) 120%nat
      [false; false; true; false; true; true; false; false; false]
      [RVal (ELit OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (ELit 0); RVal (EVar 36); RVal (EVar 37);
       RVal (ELit 0); RVal (EVar 35); RVal (ELit 0); RVal (EVar 38)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 32)]
      [ds_pending_buf_size ds; ws; cs_avail_in (ds_strm ds)].
    6: (fp_hide; obF_acc_cut).
    44: (try symexF_acc; try fp_unhide; scm).
    25-43: (try symexF_acc; try fp_unhide; scm).
    6-24: (try symexF_acc; try fp_unhide; scm).
    5: (fp_hide; L1SymSplitE1.l1sx_cut_sok).
    35-41: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    26-34: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    18-25: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    11-17: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    5-10: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
    3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
    2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
    1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
    23-26: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    17-22: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    11-16: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    6-10: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    1-5: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    pf2_pre.
    dia_base HDI HAF.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    dia_done.
    pf2_rest.
    7: pf2_fr.
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: own_agree.
    5: pf2_regs.
    4: { unfold DStA6a_1.SPLA; repeat split.
      16: frame_cells.
      10-15: frame_cells.
      7-9: frame_cells.
      5-6: frame_cells.
      3-4: frame_cells.
      1-2: frame_cells. }
    3: { unfold DStA6a_1.FRMSA; repeat split.
      13: frame_cells.
      12: frame_cells.
      11: frame_cells.
      10: frame_cells.
      9: frame_cells.
      8: frame_cells.
      7: frame_cells.
      6: frame_cells.
      5: frame_cells.
      4: frame_cells.
      3: frame_cells.
      2: frame_cells.
      1: frame_cells. }
    2: the_AF.
    1: the_DI.
Qed.

Lemma pro_blk2A_ge : forall regs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra ->
  5 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size ds < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds) < 2 ^ 32 ->
  ws <= ds_pending_buf_size ds - 5 ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored) : word) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x174)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI M M ds /\ AF M /\ FRMSA M regs /\ SPLA M /\ HREGSA R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP, 240)] mem M
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [2; 8; 9; 10; 11; 12; 13; 14; 18; 19; 20; 24; 25; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HL HPBS HWF.
  intros regs P10 P11 P2 P1 Hpbs Hai T.
  pose proof (DI_init _ _ _ _ _ _ _ _ _ _ _ HH) as HDI. pose proof (dka_af _ _ _ _ _ _ _ _ _ _ _ HA) as HAF.
  pose proof HDI as (HB & HRZ & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & HGRm) & _). unfold mapped in MF.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO in HHI.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & _ & A6 & _).
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in A0, A1, A6.
  pose proof HAF as (RTC & SSS & _ & _ & _ & _ & SST & _). pose proof (proj1 RTC) as SB.
  unfold ds6_SIZE, zsl_SIZE in SSS, SST.
  destruct (shbase_cells s6a_segs _ SB) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs mem (zw (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs mem (zw (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  pose proof (fields_nth s6a_segs mem S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24. cbn in C24.
  pose proof (ds6a_w_size _ _ _ _ Hsc) as C80. pose proof (ds6a_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8. unfold cell in C24, C80, C0, C8.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH) as U.
  pose proof (ubt_S1 _ _ U) as US1. pose proof (ubt_S8 _ _ U) as US8. pose proof (ubt_strm1 _ _ U) as UT1.
  pose proof (ubt_strm8 _ _ U) as UT8. pose proof (ubt_pb1 _ _ U) as UPB. clear U.
  pose proof (u64_range (getr regs 1)) as U1. pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9.
  pose proof (u64_range (getr regs 18)) as U18. pose proof (u64_range (getr regs 19)) as U19. pose proof (u64_range (getr regs 20)) as U20.
  pose proof (u64_range (getr regs 21)) as U21. pose proof (u64_range (getr regs 22)) as U22. pose proof (u64_range (getr regs 23)) as U23.
  pose proof (u64_range (getr regs 24)) as U24. pose proof (u64_range (getr regs 25)) as U25. pose proof (u64_range (getr regs 26)) as U26.
  pose proof (u64_range (getr regs 27)) as U27.
  apartF 0%nat 1%nat A01. apartF 0%nat 6%nat A06.
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 0 ltac:(lia)) as M0. unfold ZRF in M0. cbn [nth fst snd] in M0.
  unfold mapped, DSTORED_FRAME6a in M0. unfold DSTORED_FRAME6a in HHI, Hsp.
  destruct (Z.ltb_spec (ds_pending_buf_size ds - 5) ws) as [T'|T']; [exfalso; clear - T T'; lia | clear T'].
  run_open_gen ([(10, EVar 32%nat); (11, EVar 34%nat); (2, EAdd (EVar 33%nat) (ELit 240))]) 120%nat
      [false; false; true; false; false; true; false; false; false]
      [RVal (ELit OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (ELit 0); RVal (EVar 36); RVal (EVar 37);
       RVal (ELit 0); RVal (EVar 35); RVal (ELit 0); RVal (EVar 38)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 32)]
      [ds_pending_buf_size ds; ws; cs_avail_in (ds_strm ds)].
    6: (fp_hide; obF_acc_cut).
    25-44: (try symexF_acc; try fp_unhide; scm).
    6-24: (try symexF_acc; try fp_unhide; scm).
    5: (fp_hide; L1SymSplitE1.l1sx_cut_sok).
    38-41: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    29-37: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    20-28: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    12-19: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    5-11: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
    3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
    2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
    1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
    21-26: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    16-20: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    8-15: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    1-7: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    pf2_pre.
    dia_base HDI HAF.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    do 10 try dia_step.
    dia_done.
    pf2_rest.
    7: pf2_fr.
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: try (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                    | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]).
    6: own_agree.
    5: pf2_regs.
    4: { unfold DStA6a_1.SPLA; repeat split.
      14-16: frame_cells.
      9-13: frame_cells.
      6-8: frame_cells.
      4-5: frame_cells.
      2-3: frame_cells.
      1: frame_cells. }
    3: { unfold DStA6a_1.FRMSA; repeat split.
      13: frame_cells.
      12: frame_cells.
      11: frame_cells.
      10: frame_cells.
      9: frame_cells.
      8: frame_cells.
      7: frame_cells.
      6: frame_cells.
      5: frame_cells.
      4: frame_cells.
      3: frame_cells.
      2: frame_cells.
      1: frame_cells. }
    2: the_AF.
    1: the_DI.
Qed.

Lemma pro_blk2A : forall regs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra ->
  5 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size ds < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds) < 2 ^ 32 ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored) : word) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x174)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI M M ds /\ AF M /\ FRMSA M regs /\ SPLA M /\ HREGSA R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP, 240)] mem M
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [2; 8; 9; 10; 11; 12; 13; 14; 18; 19; 20; 24; 25; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HL HPBS HWF.
  intros regs P10 P11 P2 P1 Hpbs Hai.
  destruct (Z_lt_le_dec (ds_pending_buf_size ds - 5) ws) as [T|T].
  - exact (pro_blk2A_lt regs P10 P11 P2 P1 Hpbs Hai T).
  - exact (pro_blk2A_ge regs P10 P11 P2 P1 Hpbs Hai T).
Qed.

Lemma uslide_strmA : forall X, ds_strm (DStA6a_L.USLIDEA X) = ds_strm X.
Proof using .
  intros X. unfold DStA6a_L.USLIDEA. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma used_strmA : forall X u, ds_strm (deflate_stored_used X u) = ds_strm X.
Proof using .
  intros X u. rewrite DStA6a_L.dsu_splitA. unfold DStA6a_L.DSUA, DStA6a_K.u9_st, DStA6a_L.SBSA.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    first [reflexivity | exact (uslide_strmA X)].
Qed.

Lemma rbw_outA : forall s off n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.read_buf s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.RB_window off) n))) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s).
Proof using .
  intros s off n. unfold read_buf. cbv zeta.
  destruct (_ =? 0); [reflexivity|].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma mrd_outA : forall Z0 h, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_R.MRDA Z0 h)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Z0).
Proof using .
  intros Z0 h. unfold DStA6a_R.MRDA. destruct (negb (h =? 0)); [| reflexivity].
  pose proof (rbw_outA Z0 (ds_strstart Z0) h) as E.
  destruct (read_buf Z0 (RB_window (ds_strstart Z0)) h) as [s' n']. cbn [fst] in E. exact E.
Qed.

Lemma mids_outA : forall X, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_T.MIDSA X)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X).
Proof using .
  intros X. unfold DStA6a_T.MIDSA. destruct (DStA6a_T.MSCA X).
  - rewrite DStA6a_T.slide_splitA. cbv beta iota. rewrite mrd_outA.
    rewrite (DStA6a_M.e3_keepA ds_strm (fun _ _ => eq_refl) (fun _ _ => eq_refl)). reflexivity.
  - cbv beta iota. apply mrd_outA.
Qed.

Lemma fin_outA : forall X, (length (cs_out_rev (ds_strm X)) <= length (cs_out_rev (ds_strm (fst (deflate_stored_fin X flush)))))%nat.
Proof using .
  intros X. rewrite (DStA6a_U.fin_splitA flush X). unfold DStA6a_U.FIN2A.
  assert (EU : ds_strm (DStA6a_K.u9_st X) = ds_strm X) by (unfold DStA6a_K.u9_st; destruct (_ <? _); reflexivity).
  destruct (DStA6a_U.FCONDA flush (DStA6a_K.u9_st X)); cbn [fst]; [| rewrite EU; lia].
  unfold DStA6a_U.FBLKA.
  pose proof (DStA6a_E.fp_out_monoA
                (set_block_start (DStA6a_U.FTSBA flush (DStA6a_K.u9_st X))
                   (ds_block_start (DStA6a_U.FTSBA flush (DStA6a_K.u9_st X)) + DStA6a_U.FLENA (DStA6a_K.u9_st X)))) as F.
  cbn [ds_strm set_block_start] in F. unfold DStA6a_U.FTSBA in F. rewrite DeflCallTsbF6a.tsbg_strmA, EU in F. exact F.
Qed.

Lemma DI_fin_stA : forall m1 m X olen,
  DI m1 m X -> agree_out (ZRFo K S sp p zp ds olen) mem m1 -> olen <= Z.of_nat (length (cs_out_rev (ds_strm X))) ->
  ZR6a m S p zp X /\ agree_out (ZRFo K S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m /\ rod6a m
  /\ ROM m /\ (forall x, mem x <> None -> m x <> None) /\ lzk ds X.
Proof using .
  intros m1 m X olen (HB & HR & HS3) Hag1 Hol1.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  assert (HagO : agree_out (ZRFo K S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m).
  { eapply agree_out_trans.
    - eapply agree_out_weaken; [exact Hag1|]. unfold ZRFo. cbn [in_franges]. intros x Hx. lia.
    - eapply agree_out_weaken; [exact HAG|].
      unfold DeflKit6a.GDo, ZRFo, DSTORED_FRAME6a, DSTORED_FR6a, ds6_SIZE, zsl_SIZE. cbn [in_franges]. intros x Hx. lia. }
  split; [| split; [exact HagO | split; [exact HRC | split; [exact HRD | split; [exact HGR0|]]]]].
  - unfold ZR6a. repeat (split; [assumption|]). exact Zo.
  - destruct HS3 as (E1 & E2 & E3). destruct HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
    pose proof HB as (_ & _ & _ & _ & Epbl & _). unfold lzk.
    repeat (split; [first [assumption | lia]|]). exact Hol.
Qed.

Local Ltac regback :=
  repeat (first
    [ reflexivity
    | assumption
    | symmetry; assumption
    | lazymatch goal with |- getr ?RA ?r = _ =>
        first [ match goal with H : forall x : reg, reg_in x _ = false -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : getr RA r = _ |- _ => rewrite H end ]
      end
    | lazymatch goal with |- _ = getr ?RB ?r => match goal with H : getr RB r = _ |- _ => rewrite H end end ]).
Local Ltac reg_frame :=
  let r := fresh "r" in let Hr := fresh "Hr" in let E := fresh "E" in
  intros r Hr; pose proof (CalleeKits6_free.reg_enum r) as E; unfold CalleeKits6_free.all_regs in E; cbn [In] in E;
  repeat (destruct E as [<-|E]; [first [discriminate Hr | solve [regback] | solve [unfold getr; cbn; reflexivity]] |]); destruct E.

Definition SPREA : Prop :=
  0 <= AI0 < 2 ^ 32 /\ DStA6a_H.lpreA ds flush NF ds
  /\ let XL := fst (deflate_stored_loop NF ds flush MINBM) in
     let lst := negb (snd (deflate_stored_loop NF ds flush MINBM) =? 0) in
     let XU := deflate_stored_used XL AI0 in
     DStA6a_N.UPREA ds XL
     /\ 0 <= ds_strstart XU < 2 ^ 31 /\ 0 <= cs_avail_in (ds_strm XU) < 2 ^ 32 /\ 0 <= ds_block_start XU < 2 ^ 63
     /\ 0 <= ds_wrap XU <= 2
     /\ (DStA6a_K.u10_ret flush XU lst = false -> DStA6a_T.MPREA ds XU /\ DStA6a_W.FPREA ds flush (DStA6a_T.MIDSA XU)).

Theorem deflate_stored_runA : forall regs,
  SPREA -> getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f_deflate_stored) : word) mem s6a_rom) (mkst R ra M s6a_rom)
    /\ DI m1' M (fst (deflate_stored ds flush)) /\ AF M /\ SRA m1' (fst (deflate_stored ds flush))
    /\ getr R 10 = zw (bs_code (snd (deflate_stored ds flush))) /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r).
Proof using AMEMCPY HF HL HPBS HTABF HWF RBR TFBITS.
  intros regs (HA0 & Hlp & HS) P10 P11 P2 P1. cbv zeta in HS.
  assert (EM : forall XL last, deflate_stored_loop NF ds flush MINBM = (XL, last) ->
            deflate_stored ds flush =
            if negb (last =? 0) then (deflate_stored_used XL AI0, finish_done)
            else if negb (flush =? 0) && negb (flush =? 4) && (cs_avail_in (ds_strm (deflate_stored_used XL AI0)) =? 0)
                    && (ds_strstart (deflate_stored_used XL AI0) =? ds_block_start (deflate_stored_used XL AI0))
                 then (deflate_stored_used XL AI0, block_done)
                 else deflate_stored_fin (DStA6a_T.MIDSA (deflate_stored_used XL AI0)) flush).
  { intros XL last EL. unfold deflate_stored. rewrite EL.
    rewrite (DStA6a_T.mid_splitA flush), (DStA6a_T.mid2_finA flush). kref. }
  destruct (deflate_stored_loop NF ds flush MINBM) as [XL last] eqn:EL. cbn [fst snd] in HS.
  rewrite (EM XL last eq_refl). clear EM.
  destruct HS as (HU & Hss & Hai & Hbs & Hwr & Hmid).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DSTORED_FRAME6a in Hsp.
  destruct (pro_blk2A regs P10 P11 P2 P1 HPBS HA0) as (R0 & M0 & Hms0 & HDI0 & HAF0 & HFRM0 & HSPL0 & HRG0 & Hag0 & Hfr0).
  assert (HSR0 : SRA M0 ds).
  { unfold DStA6a_E.SRA. eapply agree_out_weaken; [exact Hag0|]. unfold ZRFo, DSTORED_FRAME6a. cbn [in_franges].
    intros x Hx. lia. }
  destruct (loop_runA NF R0 regs M0 M0 ds HDI0 HAF0 HSPL0 HFRM0 HRG0 HSR0 Hlp)
    as (R1 & M1 & m1 & Hms1 & HDI1 & HAF1 & HSPL1 & HFRM1 & HRG1 & HSR1 & B27 & K1).
  rewrite EL in HDI1, HSR1, B27. cbn [fst snd] in HDI1, HSR1, B27.
  destruct (used_runA R1 regs m1 M1 XL HDI1 HAF1 HSPL1 HFRM1 HRG1 HU)
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & HSPL2 & HFRM2 & HRK2 & C11 & C22 & C19 & C27 & K2).
  set (XU := deflate_stored_used XL AI0) in *.
  assert (HSR2 : SRA m1 XU) by (apply (DStA6a_E.SRA_mono mem S p zp ds sp m1 XL XU HSR1); unfold XU; rewrite used_strmA; lia).
  assert (P27 : getr R2 27 = zw (if negb (last =? 0) then 0 else 1)) by (rewrite C27, B27; destruct (last =? 0); reflexivity).
  assert (C2 : getr R2 2 = zw SP) by (destruct HRK2 as (_ & _ & _ & _ & _ & _ & _ & C2 & _); exact C2).
  destruct (u10A R2 m1 M2 XU (negb (last =? 0)) HDI2 HAF2 HSPL2 HRK2 P27 C11 Hss Hai Hbs)
    as (R3 & Hms3 & D10 & D11 & Hfr3).
  assert (K3 : K34A regs R3) by k34A_chain.
  assert (FIN : forall R M m1x X (code : Z),
            DI m1x M X -> AF M -> FRMSA M regs -> SRA m1x X -> K34A regs R -> getr R 10 = zw code -> getr R 2 = zw SP ->
            mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f_deflate_stored) : word) mem s6a_rom)
                   (mkst R ((waddr! (AddrAU.f_deflate_stored + 0xf24)) : word) M s6a_rom) ->
            exists R' M' m1',
              mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f_deflate_stored) : word) mem s6a_rom) (mkst R' ra M' s6a_rom)
              /\ DI m1' M' X /\ AF M' /\ SRA m1' X /\ getr R' 10 = zw code /\ getr R' 2 = zw sp
              /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R' r = getr regs r)).
  { intros R M m1x X code HDI HAF HFRM HSR (K3' & K4') A10 A2 Hms.
    destruct (epiA R regs M ra HFRM A2 P1 (dsh_ret _ _ _ _ _ _ _ _ _ _ _ HH))
      as (R9 & Hms9 & B2 & B1 & B8' & B9 & B18' & B19 & B20 & B21 & B22 & B23 & B24 & B25 & B26 & B27' & Hfr9).
    exists R9, M, m1x. split; [eapply mstepsF_trans; [exact Hms | exact Hms9]|].
    split; [exact HDI|]. split; [exact HAF|]. split; [exact HSR|].
    split; [rewrite (Hfr9 10%bv eq_refl); exact A10|]. split; [exact B2|].
    unfold LZ_CLOB. reg_frame. }
  assert (A2 : getr R3 2 = zw SP) by (rewrite (Hfr3 2%bv eq_refl); exact C2).
  revert Hms3 D10 D11. unfold DStA6a_K.u10_pc, DStA6a_K.u10_mem.
  destruct (DStA6a_K.u10_ret flush XU (negb (last =? 0))) eqn:Hret; cbv beta iota; intros Hms3 D10 D11.
  -
    pose proof Hret as Hret'. unfold DStA6a_K.u10_ret in Hret'.
    destruct (negb (last =? 0)) eqn:Hl; cbn [orb] in Hret'; try rewrite Hl in Hms3; cbv beta iota in Hms3.
    + assert (T3 : DStA6a_4.TOPA sp M2 (wbytes M2 (zw (S + 5944)) (Z_to_le_bytes 4 8)))
        by (apply TOPA_wbytes_S; [lia | rewrite length_Z_to_le_bytes; cbn; lia]).
      destruct (FIN R3 _ m1 XU 3 (DI_st_bi_usedA m1 M2 XU 8 HDI2)
                  ltac:(apply AF_wbytes_S; [exact HAF2 | lia | rewrite length_Z_to_le_bytes; cbn; lia])
                  (FRMSA_top _ _ regs HFRM2 T3) HSR2 K3 (D10 eq_refl) A2
                  ltac:(eapply mstepsF_trans; [exact Hms0|]; eapply mstepsF_trans; [exact Hms1|];
                        eapply mstepsF_trans; [exact Hms2 | exact Hms3]))
        as (R' & M' & m1' & H1 & H2 & H3 & H4 & H5 & H6 & H7).
      exists R', M', m1'. cbn [fst snd bs_code]. repeat (split; [assumption|]). assumption.
    + rewrite Hret'.
      destruct (FIN R3 M2 m1 XU 1 HDI2 HAF2 HFRM2 HSR2 K3 (D10 eq_refl) A2
                  ltac:(eapply mstepsF_trans; [exact Hms0|]; eapply mstepsF_trans; [exact Hms1|];
                        eapply mstepsF_trans; [exact Hms2 | exact Hms3]))
        as (R' & M' & m1' & H1 & H2 & H3 & H4 & H5 & H6 & H7).
      exists R', M', m1'. cbn [fst snd bs_code]. repeat (split; [assumption|]). assumption.
  -
    destruct (Hmid eq_refl) as (HMP & HFP).
    unfold DStA6a_K.u10_ret in Hret. apply Bool.orb_false_elim in Hret. destruct Hret as [Hl Hc].
    rewrite Hl in Hms3 |- *. rewrite Hc. cbv beta iota in Hms3.
    destruct (D11 eq_refl) as (HRK3 & E11).
    assert (HRQ3 : DStA6a_O.HREGQ S sp R3 (S + 16)).
    { pose proof HRK3 as (Q8 & Q24 & Q18 & Q9 & Q20 & Q25 & Q26 & Q2 & Q21).
      unfold DStA6a_O.HREGQ. rewrite (Hfr3 22%bv eq_refl), (Hfr3 19%bv eq_refl), C22, C19.
      repeat split; assumption. }
    destruct (mid_runA R3 regs m1 M2 XU HDI2 HAF2 HSPL2 HFRM2 HRQ3 E11 HMP)
      as (R4 & M4 & Hms4 & HDI4 & HAF4 & HSPL4 & HFRM4 & HRF4 & K4).
    destruct (fin_runA R4 regs m1 M4 (DStA6a_T.MIDSA XU) HDI4 HAF4 HSPL4 HFRM4 HRF4 HFP)
      as (R5 & M5 & Hms5 & HDI5 & HAF5 & HSPL5 & HFRM5 & F10 & F2 & K5).
    assert (HSR5 : SRA m1 (fst (deflate_stored_fin (DStA6a_T.MIDSA XU) flush))).
    { apply (DStA6a_E.SRA_mono mem S p zp ds sp m1 XU _ HSR2).
      pose proof (fin_outA (DStA6a_T.MIDSA XU)) as F. rewrite mids_outA in F. lia. }
    assert (K5' : K34A regs R5) by k34A_chain.
    destruct (FIN R5 M5 m1 _ _ HDI5 HAF5 HFRM5 HSR5 K5' F10 F2
                ltac:(eapply mstepsF_trans; [exact Hms0|]; eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|];
                      eapply mstepsF_trans; [exact Hms3|]; eapply mstepsF_trans; [exact Hms4 | exact Hms5]))
      as (R' & M' & m1' & H1 & H2 & H3 & H4 & H5 & H6 & H7).
    exists R', M', m1'. repeat (split; [assumption|]). assumption.
Qed.

End Walk.
End FXG.

(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 4e6bd84652ab7e8aa0544755db9c99b5 *)
(* unit-d            (ASan deflate() G3a, EXTRA_STATE;                (b)): the inline flush_pending of EXTRA's
   copy loop as one piece, an instance of DeflIfpA.ifp_stmtA r1 at +0x24a4 -> +0x25d0: DGzA_O's fxaL, _tr_flush_bits
   (DeflKitF6a.call_bits6aF), fxcL, __asan_memcpy (call_amc6aF) and its return to the join (fxdL), against the model's
   flush_pending;        's DflA6a_U (fxdA, ifp_extA) at the loop copy, with EXTRA's spill cells in PRE / OUT. Head and
   kit: DflA6a_U's (DflA6a_1's,                  ), copied whole. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflStgA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_E. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DGzA_O. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflIfpA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FlushPendF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_Y. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflBlkApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DGzA_9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DGzA_J.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_1.
Import DflA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : rng RNG (sp - K) K.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRis : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo).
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

Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.
(* r2: FRis's bounds are shadow_of terms over AddrA numerals; computed before lia (11-15 had literals) *)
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

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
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
    unfold ZRF. cbn [in_franges]. left. unfold DEFL_FR6a in *. lia.
Qed.

(* a spill read whose value is a shadow address: its bound goes through the division *)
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
            | symexF_acc
            | spill_rd ].

(* the value variables 32 .. 35 every run carries: S, SP, flush, strm *)
Definition dfVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

(*               speed (            , statements unchanged): E1.SymEx2F.symexF word for word, but each of its six assert
   branches is left OPEN (idtac) and closed afterwards by one sentence per branch (sxF_* below = the branch tactics word
   for word), last goal first: `symexF_open .. . 6: sxF_acc. 5: sxF_sok. 4: sxF_fb. 3: sxF_vb. 2: sxF_pins. 1: sxF_sc.`
   (the open-assert split of                      ; no engine change). *)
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
Local Ltac sxF_acc_a := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac sxF_acc_b := cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac sxF_sok_a := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac sxF_sok_b := try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sxF_sc_a := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac sxF_sc_b := symex_cbn; symex_auto.
Local Ltac rg_tail := match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => side_closer end.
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
Local Ltac run_cfg_open C0 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dfVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in C0 in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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

(* a stored value against the frame fact's: arithmetic, the alignment of S, the six flush values *)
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

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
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
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 336, HB1 : sp - 336 + 336 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(* the base memory's change across a run's own-frame stores *)
Local Ltac own_agree :=
  repeat (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                 | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]);
  apply agree_out_refl.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

Lemma wbytes_localD : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a's DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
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
  split; [apartF 0%nat 8%nat A; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; try lia; exact Zi|].
  split; [apartF 0%nat 7%nat A; unfold zsl_outA6a in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  unfold RZmisc.
  split; [apply (trees_rod_clear_wr R6a _ _ HRC); (apply wr_ok_wbytes; [apply wr_ok_refl | intros x Hx; apply MF; lia | lia | lia])|].
  split.
  { refine (rom_agree6a ROM [(a, Z.of_nat (length bs))] m _ HRL HRD _ _).
    - apply agree_out_wbytes; try lia; [apply agree_out_refl | apply sub_franges_here; lia].
    - intros x Hx. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x). unfold ZRF. cbn [in_franges]. lia. }
  split; [intros x Hx; apply wbytes_localD; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
  intros x Hx. apply wbytes_grows. exact (HGR x Hx).
Qed.

(* DI and AF across the stores of a run into the walk's own frame *)
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_top2D mb M1 X a bs H1 ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topD M1 a bs H1' ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(** * The scalar stores the front and the stages make: status (S + 8), wrap (S + 48), last_flush (S + 76), and the
    stream's msg (strm + 48) and adler (strm + 96) (U: Defl6u_1's BR_st / DI_st, Defl6u_E8's DI_st_msg) *)
Local Abbreviation BRm := (BR s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc
                              (DeflKit6a.Fd S p zp ds sp K) mem S p PBL).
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
Proof. scalar_headD (dsl_upd_status s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma BR_st_wrapD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 48)) (Z_to_le_bytes 4 v)) (set_wrap s v).
Proof. scalar_headD (dsl_upd_wrap s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma BR_st_last_flushD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 76)) (Z_to_le_bytes 4 v)) (set_last_flush s v).
Proof. scalar_headD (dsl_upd_last_flush s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.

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

Local Ltac the_DI := match goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.



Local Ltac gd_fin :=
  lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FXD" g; fail end.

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
  let A01 := fresh "A01" in let A05 := fresh "A05" in let A06 := fresh "A06" in
  let A15 := fresh "A15" in let A16 := fresh "A16" in let A56 := fresh "A56" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56.

Local Ltac open_fs HDI HSPL :=
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (Lw & Lp & Lh & Ein & Eout & Hao & Hol)) & _);
  pose proof HSPL as HSPL0;
  unfold SPLD, DEFL_FR6a in HSPL;
  pose proof HSPL as (L96 & L104 & L112 & L120 & L160 & L168 & L176 & L184 & L192 & L200 & L208 & L216 & L224);
  unfold cell in L96, L104, L112, L120, L160, L168, L176, L184, L192, L200, L208, L216, L224.

(** * The loop copy's __asan_memcpy return (+0x2530): next_out, pending_out, total_out, avail_out, pending (and
    pending_out again when the buffer empties; s2 := S + 56 back from the frame), to the join +0x25d0 (DflA6a_U.fxdA
    at the loop copy; the same six stores in the same order, so the same memory tower). zlib 1.4 (                  ,
    a14.dis +0x2500 .. +0x2598): the return is +0x2500, the join +0x259c; len is s3, s4 = &s->pending, s5 = s, s8 =
    &strm->next_out, s9 = &s->pending_out; &strm->total_out and its shadow come from SP + 40 / 16 (EXSPL); nothing is
    reloaded at the end (1.3.1 reloaded &s->gzhead) *)
Definition fx_towerL (M0 : word -> option byte) (X : deflate_state) (len : Z) : word -> option byte :=
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let M1 := wbytes M0 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len)) in
  let M2 := wbytes M1 (zw (S + 32)) (Z_to_le_bytes 8 (PB + ds_pending_out X + len)) in
  let M3 := wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (cs_total_out (ds_strm X) + len)) in
  let M4 := wbytes M3 (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X) - len)) in
  let M5 := wbytes M4 (zw (S + 40)) (Z_to_le_bytes 8 (ds_pending X - len)) in
  if ds_pending X - len =? 0 then wbytes M5 (zw (S + 32)) (Z_to_le_bytes 8 PB) else M5.

Lemma fxdL : forall regs m1 M0 X len,
  DI m1 M0 X -> AF M0 -> SPLD S p flush sp M0 -> cell s6a_segs M0 (SP + 40) 8 (strm + 40) ->
  cell s6a_segs M0 (SP + 16) 8 ((strm + 40) / 2 ^ 3 + 2147450880) ->
  getr regs 2 = zw SP -> getr regs 21 = zw S -> getr regs 18 = zw 2147450880 ->
  getr regs 24 = zw (strm + 24) -> getr regs 25 = zw (S + 32) -> getr regs 19 = zw len ->
  getr regs 20 = zw (S + 40) -> getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) ->
  getr regs 26 = zw ((S + 32) / 2 ^ 3 + 2147450880) ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x2500)) : word) M0 s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate + 0x259c)) : word) (fx_towerL M0 X len) s6a_rom)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 M0 X len HDI HAF HSPL C40f C16f P2 P21 P18 P24 P25 P19 P20 P22 P26 Hlen Hpd Hav Hpo0 Hpo1 Htot.
  open_z HDI HAF. open_fs HDI HSPL.
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof HDI as (_ & HRZ' & _). pose proof HRZ' as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGRm) & _).
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T6. unfold ZRF, zsl_SIZE in T6. cbn [nth fst snd] in T6.
  pose proof (fun x Hx => HGRm x (T6 x Hx)) as MZm. cbv beta in MZm. clear T6.
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40. pose proof (ds6a_pending_out _ _ _ _ Hsc) as C32.
  pose proof (ds6a_pending_buf _ _ _ _ Hsc) as C16.
  pose proof (zsl_avail_out s6a_segs _ _ _ _ _ Zs) as Z32. pose proof (zsl_next_out s6a_segs _ _ _ _ _ Zs) as Z24.
  pose proof (zsl_total_out s6a_segs _ _ _ _ _ Zs) as Z40.
  unfold cell in C40, C32, C16, Z32, Z24, Z40, C40f, C16f.
  unfold fx_towerL.
  Local Ltac fxdL_fin :=
    lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      rewrite ?FlushPendF6a.le_bytes_sx32a in Hms;
      exists R; split; [exact Hms | fr_weak Hfr]
    end.
  destruct (Z.eqb_spec (ds_pending X - len) 0) as [Hz|Hnz].
  - run_cfg_open DGzA_O.dfCAL
      [(2, EVar 33%nat); (21, EVar 32%nat); (18, ELit 2147450880); (24, EAdd (EVar 35%nat) (ELit 24));
       (25, EAdd (EVar 32%nat) (ELit 32)); (19, EVar 36%nat); (20, EAdd (EVar 32%nat) (ELit 40));
       (22, EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880));
       (26, EAdd (EShr (EAdd (EVar 32%nat) (ELit 32)) 3) (ELit 2147450880))]
      80%nat [true; false; true; false; true; true]
      [RVal (EVar 37%nat); RVal (EVar 38%nat);
       RVal (EAdd (EShr (EAdd (EVar 35%nat) (ELit 40)) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EAdd (EVar 35%nat) (ELit 40)); RVal (EVar 40%nat);
       RVal (EAdd (EShr (EAdd (EVar 35%nat) (ELit 32)) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EAdd (EVar 35%nat) (ELit 32)); RVal (EVar 39%nat); RVal (ELit 0);
       RVal (EVar 41%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 42%nat)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31);
       (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X);
       cs_total_out (ds_strm X); ds_pending X; PB].
    6: sxF_acc_a. 26: sxF_acc_b; rg_tail. 25: sxF_acc_b; rg_tail. 24: sxF_acc_b; rg_tail. 23: sxF_acc_b; rg_tail. 22: sxF_acc_b; rg_tail. 21: sxF_acc_b; rg_tail. 20: sxF_acc_b; rg_tail. 19: sxF_acc_b; rg_tail. 18: sxF_acc_b; rg_tail. 17: sxF_acc_b; rg_tail. 16: sxF_acc_b; rg_tail. 15: sxF_acc_b; rg_tail. 14: sxF_acc_b; rg_tail. 13: sxF_acc_b; rg_tail. 12: sxF_acc_b; rg_tail. 11: sxF_acc_b; rg_tail. 10: sxF_acc_b; rg_tail. 9: sxF_acc_b; rg_tail. 8: sxF_acc_b; rg_tail. 7: sxF_acc_b; rg_tail. 6: sxF_acc_b; rg_tail. 5: sxF_sok_a. 18: sxF_sok_b; rg_tail. 17: sxF_sok_b; rg_tail. 16: sxF_sok_b; rg_tail. 15: sxF_sok_b; rg_tail. 14: sxF_sok_b; rg_tail. 13: sxF_sok_b; rg_tail. 12: sxF_sok_b; rg_tail. 11: sxF_sok_b; rg_tail. 10: sxF_sok_b; rg_tail. 9: sxF_sok_b; rg_tail. 8: sxF_sok_b; rg_tail. 7: sxF_sok_b; rg_tail. 6: sxF_sok_b; rg_tail. 5: sxF_sok_b; rg_tail. 4: sxF_fb; rg_tail. 3: sxF_vb; rg_tail. 2: sxF_pins; rg_tail. 1: sxF_sc_a. 34: sxF_sc_b; rg_tail. 33: sxF_sc_b; rg_tail. 32: sxF_sc_b; rg_tail. 31: sxF_sc_b; rg_tail. 30: sxF_sc_b; rg_tail. 29: sxF_sc_b; rg_tail. 28: sxF_sc_b; rg_tail. 27: sxF_sc_b; rg_tail. 26: sxF_sc_b; rg_tail. 25: sxF_sc_b; rg_tail. 24: sxF_sc_b; rg_tail. 23: sxF_sc_b; rg_tail. 22: sxF_sc_b; rg_tail. 21: sxF_sc_b; rg_tail. 20: sxF_sc_b; rg_tail. 19: sxF_sc_b; rg_tail. 18: sxF_sc_b; rg_tail. 17: sxF_sc_b; rg_tail. 16: sxF_sc_b; rg_tail. 15: sxF_sc_b; rg_tail. 14: sxF_sc_b; rg_tail. 13: sxF_sc_b; rg_tail. 12: sxF_sc_b; rg_tail. 11: sxF_sc_b; rg_tail. 10: sxF_sc_b; rg_tail. 9: sxF_sc_b; rg_tail. 8: sxF_sc_b; rg_tail. 7: sxF_sc_b; rg_tail. 6: sxF_sc_b; rg_tail. 5: sxF_sc_b; rg_tail. 4: sxF_sc_b; rg_tail. 3: sxF_sc_b; rg_tail. 2: sxF_sc_b; rg_tail. 1: sxF_sc_b; rg_tail.
    all: try solve [spill_rd].
    11: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep]. 10: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep]. 9: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep]. 8: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep]. 7: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep]. 6: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep]. 5: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep]. 4: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep]. 3: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep]. 2: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep]. 1: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep].
    all: gd_fin.
    clear_aparts. fxdL_fin.
  - run_cfg_open DGzA_O.dfCAL
      [(2, EVar 33%nat); (21, EVar 32%nat); (18, ELit 2147450880); (24, EAdd (EVar 35%nat) (ELit 24));
       (25, EAdd (EVar 32%nat) (ELit 32)); (19, EVar 36%nat); (20, EAdd (EVar 32%nat) (ELit 40));
       (22, EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880));
       (26, EAdd (EShr (EAdd (EVar 32%nat) (ELit 32)) 3) (ELit 2147450880))]
      80%nat [true; false; true; true]
      [RVal (EVar 37%nat); RVal (EVar 38%nat);
       RVal (EAdd (EShr (EAdd (EVar 35%nat) (ELit 40)) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EAdd (EVar 35%nat) (ELit 40)); RVal (EVar 40%nat);
       RVal (EAdd (EShr (EAdd (EVar 35%nat) (ELit 32)) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EAdd (EVar 35%nat) (ELit 32)); RVal (EVar 39%nat); RVal (ELit 0);
       RVal (EVar 41%nat)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31);
       (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X);
       cs_total_out (ds_strm X); ds_pending X; PB].
    6: sxF_acc_a. 22: sxF_acc_b; rg_tail. 21: sxF_acc_b; rg_tail. 20: sxF_acc_b; rg_tail. 19: sxF_acc_b; rg_tail. 18: sxF_acc_b; rg_tail. 17: sxF_acc_b; rg_tail. 16: sxF_acc_b; rg_tail. 15: sxF_acc_b; rg_tail. 14: sxF_acc_b; rg_tail. 13: sxF_acc_b; rg_tail. 12: sxF_acc_b; rg_tail. 11: sxF_acc_b; rg_tail. 10: sxF_acc_b; rg_tail. 9: sxF_acc_b; rg_tail. 8: sxF_acc_b; rg_tail. 7: sxF_acc_b; rg_tail. 6: sxF_acc_b; rg_tail. 5: sxF_sok_a. 16: sxF_sok_b; rg_tail. 15: sxF_sok_b; rg_tail. 14: sxF_sok_b; rg_tail. 13: sxF_sok_b; rg_tail. 12: sxF_sok_b; rg_tail. 11: sxF_sok_b; rg_tail. 10: sxF_sok_b; rg_tail. 9: sxF_sok_b; rg_tail. 8: sxF_sok_b; rg_tail. 7: sxF_sok_b; rg_tail. 6: sxF_sok_b; rg_tail. 5: sxF_sok_b; rg_tail. 4: sxF_fb; rg_tail. 3: sxF_vb; rg_tail. 2: sxF_pins; rg_tail. 1: sxF_sc_a. 25: sxF_sc_b; rg_tail. 24: sxF_sc_b; rg_tail. 23: sxF_sc_b; rg_tail. 22: sxF_sc_b; rg_tail. 21: sxF_sc_b; rg_tail. 20: sxF_sc_b; rg_tail. 19: sxF_sc_b; rg_tail. 18: sxF_sc_b; rg_tail. 17: sxF_sc_b; rg_tail. 16: sxF_sc_b; rg_tail. 15: sxF_sc_b; rg_tail. 14: sxF_sc_b; rg_tail. 13: sxF_sc_b; rg_tail. 12: sxF_sc_b; rg_tail. 11: sxF_sc_b; rg_tail. 10: sxF_sc_b; rg_tail. 9: sxF_sc_b; rg_tail. 8: sxF_sc_b; rg_tail. 7: sxF_sc_b; rg_tail. 6: sxF_sc_b; rg_tail. 5: sxF_sc_b; rg_tail. 4: sxF_sc_b; rg_tail. 3: sxF_sc_b; rg_tail. 2: sxF_sc_b; rg_tail. 1: sxF_sc_b; rg_tail.
    all: try solve [spill_rd].
    7: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep]. 6: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep]. 5: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep]. 4: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep]. 3: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep]. 2: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep]. 1: try solve [sh_sep | rewrite Z.mod_small by lia; sh_sep].
    all: gd_fin.
    clear_aparts. fxdL_fin.
Qed.
(** * The heap and the frame cells across changes confined away from them *)
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock) (CI : list (Z * Z)).
Hypothesis HFRAME : FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis HATOP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.ATOP + 4096 + K <= sp.
Hypothesis HLIVE : DeflBlkApiF6a.lz_live LB S p zp ds.
Hypothesis HK96 : FR + 96 + 4096 <= K.
Local Abbreviation HEAP := (AHEAPa L RNG st LB).

(* the heap across writes inside deflate()'s own frame (DflA6a_E.heap_stepA's argument, with the frame for GD) *)
Lemma heap_frameH : forall m M, HEAP m -> agree_out [(SP, DEFL_FR6a)] m M -> (forall x, m x <> None -> M x <> None) ->
  HEAP M.
Proof.
  intros m M HHP Hag Hgr.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO in HHI.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof (DeflSlow6_1_free.wf_ao _ HWF) as Wao.
  assert (HagO : agree_out (ZRFo K S sp p zp ds (OLEN0 + AV0)) m M).
  { eapply agree_out_weaken; [exact Hag|]. unfold ZRFo, DEFL_FR6a in *. cbn [in_franges]. intros x Hx. lia. }
  apply (HFRAME L RNG st LB m M (DStA6a_Y.lz_ivlsA (ZRFo K S sp p zp ds (OLEN0 + AV0))) HHP).
  - exact (DStA6a_Y.munch_of_agreeA _ _ _ HagO).
  - exact (ShadowKitA.wmono_grow s6a_segs m M Hgr).
  - apply (DStA6a_Y.forall_ivlsA (AMalloc_iface.aclient_range CI LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.ATOP + 4096))).
    apply (DStA6a_Y.lz_client_rngA CI LB K S sp p zp ds (OLEN0 + AV0)); [exact HATOP | lia | lia | exact HLIVE].
Qed.

(* a cell in deflate()'s frame [SP, sp) across a change confined elsewhere *)
Lemma top_cellH : forall F m M, agree_out F m M -> (forall x, in_franges F x -> ~ (SP <= x < sp)) ->
  forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs M a w v.
Proof.
  intros F m M Hag HFx a w v Ha0 Ha1 Hc. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold HIGHMEM_LO, DEFL_FR6a in *.
  apply (cell_agree_out s6a_segs F m M a w v Hag); [| lia | lia | exact Hc].
  intros x Hx Hin. apply (HFx x Hin). lia.
Qed.

(* FRMSD and SPLD from cell to cell *)
Lemma frame_cellsH : forall m M (regs0 : bvmap 5 word),
  (forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs M a w v) ->
  FRMSD sp m regs0 -> SPLD S p flush sp m -> FRMSD sp M regs0 /\ SPLD S p flush sp M.
Proof.
  intros m M regs0 T HFR HSPL. unfold FRMSD, SPLD, DEFL_FR6a in *.
  destruct HFR as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13).
  destruct HSPL as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13).
  split; repeat split; (apply T; [lia | lia | assumption]).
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

(** * EXTRA's loop copy, the instance of DeflIfpA.ifp_stmtA at +0x24a4 -> +0x25d0: s7 = &strm->state, s5 = the
    shadow base, s8 = &s->pending, s4 = &strm->avail_out, s10 = the trip's copy, s2 = &s->gzhead at entry, and
    EXTRA's spill cells; s8 kept, s2 = &s->gzhead and the spills with SP + 56 := the copy at the join. zlib 1.4
    (                  , a14.dis +0x2484 .. +0x2598): +0x2484 -> +0x259c; s7 = &strm->state, s2 = the shadow base,
    s10 = &strm->avail_out, s8 = &strm->next_out at entry; the trip's copy stays in s1 and left in s11 (both kept);
    the flush stores nothing in the frame, so every spill cell (SPLD176, EXSP0, EXSP2, EXSPL, SPLD144) rides through *)
Definition LPRE (regs : bvmap 5 word) (m : word -> option byte) : Prop :=
  getr regs 23 = zw (strm + 56) /\ getr regs 18 = zw 2147450880 /\ getr regs 26 = zw (strm + 32)
  /\ getr regs 24 = zw (strm + 24)
  /\ SPLD176 S sp m /\ DGzA_9.EXSP0 S sp m /\ DGzA_9.EXSP2 S p sp m /\ DGzA_J.EXSPL S p sp m /\ SPLD144 p sp m.
Definition LCLOB : list reg :=
  [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 21; 22; 25; 26; 28; 29; 30; 31]%bv.
Definition LOUT (regs R : bvmap 5 word) (M : word -> option byte) : Prop :=
  SPLD176 S sp M /\ DGzA_9.EXSP0 S sp M /\ DGzA_9.EXSP2 S p sp M /\ DGzA_J.EXSPL S p sp M /\ SPLD144 p sp M.

(* the loop's cells at the join, from the entry's through a transfer that keeps every cell of [SP, sp) *)
Local Ltac lout_cells T :=
  unfold SPLD176, DGzA_9.EXSP0, DGzA_9.EXSP2, DGzA_J.EXSPL, SPLD144;
  repeat match goal with |- _ /\ _ => split end;
  (apply T; [unfold DEFL_FR6a in *; lia | unfold DEFL_FR6a in *; cbn; lia | eassumption]).

Theorem ifp_extLA : DeflIfpA.ifp_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB
  ((waddr! (AddrA.f_deflate + 0x2484)) : word) ((waddr! (AddrA.f_deflate + 0x259c)) : word) LPRE LCLOB LOUT.
Proof.
  intros regs regs0 m1 m Y HDI HAF HFR HSPL HHP P2
    (P23 & P18 & P26 & P24 & H176 & HX0 & HX2 & HXL & H144)
    (HBI & Hp1 & Hp31 & Hpo0 & Hpo1 & Hav & Htot).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (wf_lbs _ HWF) as Wlbs. pose proof HK96 as HK96'.
  unfold HIGHMEM_LO, DEFL_FR6a in HHI, HFK, HKF, HK96'.
  pose proof H176 as (C152 & C32). pose proof H144 as C144. unfold SPLD144 in C144.
  pose proof HX0 as (X80 & X136 & X128 & X88). pose proof HX2 as (X72 & X48).
  pose proof HXL as (XL8 & XL16 & XL24 & XL40 & XL64 & XL56).
  (* s = strm->state, to the _tr_flush_bits call *)
  destruct (DGzA_O.fxaL ROM mem S p zp ds flush ra sp RNG K HA HF regs m1 m Y HDI HAF P23 P2)
    as (R1 & Hms1 & A10 & A21 & A1 & Hfr1).
  (* _tr_flush_bits *)
  destruct (call_bits6aF ROM mem S p zp ds flush ra sp K DEFL_FR6a RNG HA HF TFBITS R1 m1 m Y
              ((waddr! (AddrA.f_deflate + 0x2490)) : word) SP
              HDI HAF ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) ltac:(unfold FB_FRAME6a, DEFL_FR6a; lia) A10 A1
              ltac:(rewrite (Hfr1 2%bv eq_refl); exact P2))
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & Hfr2 & Hag2).
  pose proof (DflA6a_E.heap_stepA ROM mem S p zp ds flush ra sp RNG K HA AHEAPa L st LB CI HFRAME HATOP HLIVE
                _ _ _ _ _ HHP HDI HDI2) as HHP2.
  apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05.
  destruct (DflA6a_E.frame_keepD ROM mem S p zp ds flush ra sp K HA m M2 _ regs0 Hag2
              ltac:(unfold Fbits6a, FB_FRAME6a, ds6_SIZE, DEFL_FR6a in *; intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; lia)
              HFR HSPL) as (HFR2 & HSPL2).
  assert (TB : forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs M2 a w v).
  { apply (top_cellH _ _ _ Hag2).
    unfold Fbits6a, FB_FRAME6a, ds6_SIZE, DEFL_FR6a in *; intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; lia. }
  set (X1 := tr_flush_bits Y) in *.
  pose proof (FlushPendF6a.fp_len_equa X1 ltac:(lia) ltac:(lia)) as (_ & Gfl1 & Gfl2).
  (* the return, to the __asan_memcpy call or the join (nothing stored) *)
  destruct (DGzA_O.fxcL ROM mem S p zp ds flush ra sp RNG K HA HF R2 m1 M2 X1 HDI2 HAF2 HSPL2
              ltac:(rewrite (Hfr2 21%bv eq_refl); exact A21)
              ltac:(rewrite (Hfr2 18%bv eq_refl), (Hfr1 18%bv eq_refl); exact P18)
              ltac:(rewrite (Hfr2 2%bv eq_refl), (Hfr1 2%bv eq_refl); exact P2)
              ltac:(rewrite (Hfr2 26%bv eq_refl), (Hfr1 26%bv eq_refl); exact P26)
              ltac:(rewrite (Hfr2 24%bv eq_refl), (Hfr1 24%bv eq_refl); exact P24)
              ltac:(lia) ltac:(lia) ltac:(lia))
    as (R3 & Hms3 & B20 & B22 & B19 & Bnz & B0 & Hfr3).
  assert (K24 : getr R3 24 = getr regs 24)
    by (rewrite (Hfr3 24%bv eq_refl), (Hfr2 24%bv eq_refl), (Hfr1 24%bv eq_refl); reflexivity).
  assert (K21 : getr R3 21 = zw S) by (rewrite (Hfr3 21%bv eq_refl), (Hfr2 21%bv eq_refl); exact A21).
  assert (K18 : getr R3 18 = zw 2147450880)
    by (rewrite (Hfr3 18%bv eq_refl), (Hfr2 18%bv eq_refl), (Hfr1 18%bv eq_refl); exact P18).
  rewrite DeflM.flush_pending_eq. cbv zeta. fold X1. unfold DGzA_O.fxcL_pc in Hms3.
  destruct (fp_len X1 =? 0) eqn:Efl.
  - (* nothing to copy *)
    exists R3, M2, m1. split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
    split; [apply agree_out_refl|]. split; [exact HDI2|]. split; [exact HAF2|]. split; [exact HFR2|].
    split; [exact HSPL2|]. split; [exact HHP2|].
    split; [unfold LCLOB; reg_frame|].
    unfold LOUT. lout_cells TB.
  - apply Z.eqb_neq in Efl.
    destruct (Bnz Efl) as (B10 & B11 & B12 & B25 & B26 & B1).
    remember (Z.to_nat (fp_len X1)) as n eqn:En. assert (EL : fp_len X1 = Z.of_nat n) by lia. rewrite EL in *.
    (* __asan_memcpy(next_out, pending_out, len) *)
    destruct (call_amc6aF ROM mem S p zp ds flush ra sp K DEFL_FR6a RNG HA HF AMEMCPY R3 m1 M2 X1 n
                ((waddr! (AddrA.f_deflate + 0x2500)) : word) SP
                HDI2 HAF2 ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold AM_STK, DEFL_FR6a; lia) B1
                ltac:(rewrite (Hfr3 2%bv eq_refl), (Hfr2 2%bv eq_refl), (Hfr1 2%bv eq_refl); exact P2) B10 B11 B12)
      as (R4 & M3' & Hms4 & Hag4 & C10 & C2 & Hfr4 & HGR4).
    set (olen := Z.of_nat (length (cs_out_rev (ds_strm X1)))) in *.
    set (bs := fbytes (arr_get (ds_pending_buf X1)) (ds_pending_out X1) n) in *.
    set (M3o := wbytes M2 (zw (OUTB + olen)) bs) in *.
    assert (LB0 : Z.of_nat (length bs) = Z.of_nat n) by (subst bs; rewrite fbytes_length; reflexivity).
    pose proof HDI2 as (_ & (_ & _ & _ & _ & _ & _ & _ & HC3) & _).
    pose proof HC3 as (_ & _ & _ & _ & Eout & Hao & Hol).
    apartF 0%nat 7%nat A07. apartF 0%nat 6%nat A06. apartF 1%nat 6%nat A16.
    assert (HDI3o : DI M3o M3o X1).
    { apply (DI_out_self _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 bs HDI2). lia. }
    assert (HAF3o : AF M3o).
    { apply (AF_wbytes_out _ _ _ _ _ _ _ _ _ _ _ HA M2 (OUTB + olen) bs HAF2); lia. }
    assert (WIN : forall x, in_franges [(SP - AM_STK, AM_STK)] x -> sp - K <= x < sp - FR)
      by (intros x [Hx|[]]; unfold AM_STK, DEFL_FR6a in *; lia).
    assert (HG3 : forall x, M3o x <> None -> M3' x <> None).
    { intros x Hx. destruct (in_franges_dec [(SP - AM_STK, AM_STK)] (bv_unsigned x)) as [Hin|Hout].
      - apply HGR4. subst M3o. cbn in Hin. unfold AM_STK in Hin.
        rewrite (wbytes_inside M2 (OUTB + olen) bs x) in Hx; [exact Hx | lia | lia | lia].
      - rewrite (Hag4 x Hout). exact Hx. }
    assert (HDI3' : DI M3o M3' X1).
    { apply (DI_agree6a ROM mem S p zp ds flush ra sp K DEFL_FR6a HA M3o M3o M3' X1 _ HDI3o Hag4 WIN); [| exact HG3].
      pose proof HDI3o as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MF3 & _) & _) & _).
      intros x [Hin|[]]. apply MF3. unfold AM_STK in Hin. lia. }
    assert (HAF3' : AF M3').
    { apply (AF_agree _ _ _ _ _ _ _ _ _ _ _ HA _ (ds_strm X1) M3o M3' HAF3o Hag4); [| lia].
      intros x Hx. specialize (WIN x Hx). unfold DeflKit6a.GDo. cbn [in_franges]. left. lia. }
    (* the frame cells across memcpy: it writes below SP and in the output buffer *)
    assert (T3 : forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M2 a w v -> cell s6a_segs M3' a w v).
    { intros a w v Ha0 Ha1 Hc.
      apply (top_cellH _ _ _ Hag4); [intros x [Hx|[]]; cbn in Hx; unfold AM_STK in Hx; lia | lia | lia |].
      subst M3o. apply cell_write_other; [exact Hc | lia | lia | lia | lia | lia]. }
    destruct (frame_cellsH M2 M3' regs0 T3 HFR2 HSPL2) as (HFR3' & HSPL3').
    pose proof (T3 (SP + 40) 8%nat (strm + 40) ltac:(lia) ltac:(cbn; lia)
                  (TB (SP + 40) 8%nat (strm + 40) ltac:(lia) ltac:(cbn; lia) XL40)) as C40f'.
    pose proof (T3 (SP + 16) 8%nat _ ltac:(lia) ltac:(cbn; lia)
                  (TB (SP + 16) 8%nat _ ltac:(lia) ltac:(cbn; lia) XL16)) as C16f'.
    (* the copy's tail *)
    destruct (fxdL R4 M3o M3' X1 (Z.of_nat n) HDI3' HAF3' HSPL3' C40f' C16f' C2
                ltac:(rewrite (Hfr4 21%bv eq_refl); exact K21) ltac:(rewrite (Hfr4 18%bv eq_refl); exact K18)
                ltac:(rewrite (Hfr4 24%bv eq_refl), K24; exact P24) ltac:(rewrite (Hfr4 25%bv eq_refl); exact B25)
                ltac:(rewrite (Hfr4 19%bv eq_refl); exact B19) ltac:(rewrite (Hfr4 20%bv eq_refl); exact B20)
                ltac:(rewrite (Hfr4 22%bv eq_refl); exact B22) ltac:(rewrite (Hfr4 26%bv eq_refl); exact B26)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R5 & Hms5 & Hfr5).
    (* the final memory: fp_finish's tower over memcpy's write, carried across the window and reordered *)
    pose proof (fp_finish _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 n (cs_total_out (ds_strm X1) + Z.of_nat n) HDI2
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(reflexivity)) as HD6.
    cbv zeta in HD6.
    set (TU := fun B : word -> option byte =>
      wbytes (wbytes (wbytes (wbytes (wbytes B (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + Z.of_nat n)))
                (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X1) - Z.of_nat n)))
                (zw (strm + 40)) (Z_to_le_bytes 8 (cs_total_out (ds_strm X1) + Z.of_nat n)))
                (zw (S + 32)) (Z_to_le_bytes 8 (PB + ds_pending_out X1 + Z.of_nat n)))
                (zw (S + 40)) (Z_to_le_bytes 8 (ds_pending X1 - Z.of_nat n))).
    set (TC := fun B : word -> option byte =>
      if ds_pending X1 - Z.of_nat n =? 0 then wbytes B (zw (S + 32)) (Z_to_le_bytes 8 PB) else B).
    assert (HD6' : DI m1 (TC (TU M3o)) (fp_tail X1 (Z.of_nat n))) by exact HD6.
    assert (AGU : agree_out [(SP - AM_STK, AM_STK)] (TC (TU M3o)) (TC (TU M3'))).
    { unfold TC, TU. destruct (_ =? 0); repeat apply FlushPendF6a.agree_out_wbytes2; exact Hag4. }
    assert (GRU : forall x, TC (TU M3o) x <> None -> TC (TU M3') x <> None).
    { unfold TC, TU. destruct (_ =? 0); repeat apply FlushPendF6a.grows_wbytes2; exact HG3. }
    assert (MFU : forall x : word, in_franges [(SP - AM_STK, AM_STK)] (bv_unsigned x) -> TC (TU M3o) x <> None).
    { pose proof HD6' as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MFu & _) & _) & _).
      intros x [Hin|[]]. apply MFu. unfold AM_STK in Hin. lia. }
    pose proof (DI_agree6a ROM mem S p zp ds flush ra sp K DEFL_FR6a HA m1 _ _ _ _ HD6' AGU WIN MFU GRU) as HDu.
    assert (EQT : forall x, fx_towerL M3' X1 (Z.of_nat n) x = TC (TU M3') x).
    { intros x. unfold fx_towerL, TC, TU. cbv zeta. fold olen.
      destruct (_ =? 0).
      - apply FlushPendF6a.wbytes_local. apply FlushPendF6a.wbytes_local.
        apply FlushPendF6a.wbytes_perm3; rewrite ?length_Z_to_le_bytes; cbn; lia.
      - apply FlushPendF6a.wbytes_local. apply FlushPendF6a.wbytes_perm3; rewrite ?length_Z_to_le_bytes; cbn; lia. }
    pose proof (FlushPendF6a.DI_ext6a ROM mem S p zp ds flush ra sp K DEFL_FR6a HA m1 _ _ _ HDu EQT) as HDI5.
    assert (AGT : agree_out [(strm, 112); (S, 5968)] M3' (fx_towerL M3' X1 (Z.of_nat n))).
    { unfold fx_towerL. cbv zeta. destruct (_ =? 0);
        repeat (apply agree_out_wbytes;
                [ | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                  | rewrite ?length_Z_to_le_bytes; cbn;
                    first [ apply sub_franges_here; lia | apply sub_franges_later; apply sub_franges_here; lia ] ]);
        apply agree_out_refl. }
    assert (HAF5 : AF (fx_towerL M3' X1 (Z.of_nat n))).
    { pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & _ & AS6 & _).
      unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in AS1, AS6.
      apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA _ M3' _ HAF3' AGT).
      - intros x [Hx|[Hx|[]]]; unfold SHB, HIGHMEM_LO; lia.
      - intros x Hx Hi. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi]. unfold ZRF. cbn [in_franges].
        destruct Hx as [Hx|[Hx|[]]]; [do 6 right; left | right; left]; unfold ds6_SIZE, zsl_SIZE; lia. }
    assert (T5 : forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp ->
                 cell s6a_segs M3' a w v -> cell s6a_segs (fx_towerL M3' X1 (Z.of_nat n)) a w v).
    { apply (top_cellH _ _ _ AGT). intros x [Hx|[Hx|[]]]; cbn in Hx; lia. }
    destruct (frame_cellsH _ _ regs0 T5 HFR3' HSPL3') as (HFR5 & HSPL5).
    pose proof (DflA6a_E.heap_stepA ROM mem S p zp ds flush ra sp RNG K HA AHEAPa L st LB CI HFRAME HATOP HLIVE
                  _ _ _ _ _ HHP2 HDI2 HDI5) as HHP5.
    assert (T35 : forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp ->
                  cell s6a_segs m a w v -> cell s6a_segs (fx_towerL M3' X1 (Z.of_nat n)) a w v).
    { intros a w v Ha0 Ha1 Hc. apply T5; [exact Ha0 | exact Ha1 |]. apply T3; [exact Ha0 | exact Ha1 |].
      exact (TB a w v Ha0 Ha1 Hc). }
    exists R5, (fx_towerL M3' X1 (Z.of_nat n)), m1. split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
      eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
    split; [apply agree_out_refl|]. split; [exact HDI5|]. split; [exact HAF5|]. split; [exact HFR5|].
    split; [exact HSPL5|]. split; [exact HHP5|].
    split; [unfold LCLOB; reg_frame|].
    unfold LOUT. lout_cells T35.
Qed.

End Walk.
End FXG.

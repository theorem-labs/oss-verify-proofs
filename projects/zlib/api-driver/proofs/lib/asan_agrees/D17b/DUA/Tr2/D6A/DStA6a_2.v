(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                          (claim                     the              re-proof row;                  ,        
                 ): the     /      DONOR route. Donor                                                          
   77f6826c (0 replay lines; its 109 statement sentences equal        's, replay filtered; AddrA 7817ecab in both),
             port_r4 +           , retarget_r5 (no literal changed). BYTECMP: deflate_stored ASan 6300 / 6300 RELOC-UB.
   RETARGET (one value): FRi is r2 DeflKitF6a's image range, rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)
   (11-15: the literals 65536        ). The other decimal 65536s are numeric bounds (len < 65536, register bounds).
       edits, proof only (every statement of the donor kept; new lemmas b2aA_ge / _lt, b2b2A_tz / _fz / _tn / _fn):
   text-local LiaFastL (    );            's keep_arith fix of div_lia0 / side_closer (11-15 tactics as fallback);
   the OPEN-ASSERT split of the symexF runs (symexF_open below, closers word for word, part-wise in chunks);
   b2aA / b2b2A cut into case lemmas (one Qed each). 152.3 -> 69.6 s u, slowest sentence 20.85 -> 1.67 s u. *)
(* zlib 1.4 head re-walked by mmap-port            (frame 320, DStA6a_1's 1.4 SPLA / HREGSA); was reloc14                                  *)
(*                    (ASan deflate kit, footprint form): deflate_stored on the dsl ASan image, the loop head: have = (bi_valid + 42) >> 3 against avail_out (lhA), then U's b2a / b2b / b2d / b2e on the ASan code. Kit: DStA6a_1's (               ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_1.
Import DStA6a_1.
(*      step 3, text-local (              r2 port: the walk runs' cost is lia in their side conditions) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
Local Abbreviation SP := (sp - 320).
Local Abbreviation K := DSTORED_FRAME6a.
Local Abbreviation FR := DSTORED_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : rng RNG (sp - 4480) 4480.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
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

(*            's speed fix (    , proof only; relayed by                ): keep only the Z-arithmetic facts before a
   whole-context Z.div_mod_to_equations. The 11-15 tactics stay as the fallback of each first [..]. *)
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

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
Lemma AF_wbytes_top : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (wbytes m (zw b) bs).
Proof.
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
            | symexF_acc ].

Definition dsVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs dsCA fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(**     OPEN-ASSERT SPLIT (              r2 port; the method of                       "ENGINE ROWS", here for
    E1.SymEx2F's symexF): symexF_open is symexF word for word with its six side-condition asserts left OPEN, as goals
    1-6 (scs, pins, vb, fb, rg, accs; the walk's main goal is 7). ob_sc .. ob_acc are symexF's own closers for them,
    word for word; ob_side is what run_gen / b2a_runA applied to the goals symexF left over. Use: one sentence for the
    run, then `6: (ob_acc; ob_side). 5: (ob_rg; ob_side). 4: (ob_fb; ob_side). 3: (ob_vb; ob_side).
    2: (ob_pins; ob_side). 1: (ob_sc; ob_side).` (last first, so the numbers stay put). *)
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
Local Ltac run_gen_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs dsCA fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

(* a stored value against the frame fact's: arithmetic, the alignment of S, the six flush values *)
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

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_off : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 320) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 320)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 320 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof.
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0 : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 320) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 320)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 320 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_off; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eq; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eq; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 320, HB1 : sp - 320 + 320 <= 2 ^ 64 |- _ =>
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
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a.DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_top2 : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof.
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

(* DI and AF across the stores of a run into the walk's own frame *)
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
Local Abbreviation HREGSA := (DStA6a_1.HREGSA S flush sp).

(* the facts a run reads: DI and AF on the run's memory, the frame's spills, the loop's registers *)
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
  pose proof HSPL as (L40 & L48 & L16 & L24 & L32 & L72 & L64 & L104 & L152 & L176 & L96 & L160 & L8 & L184
                      & L120 & L112 & L0 & L208 & L80 & L128 & L144 & L88 & L136 & L56);
  unfold cell in *;
  pose proof HRG as (Q27 & Q25 & Q23 & Q9 & Q26 & Q24 & Q20 & Q2);
  pose proof (ubt_S8 _ _ (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH)) as US8;
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws; pose proof (wf_lbs _ HWF) as Wlbs;
  let A01 := fresh "A01" in let A06 := fresh "A06" in let A16 := fresh "A16" in
  apartF 0%nat 1%nat A01; apartF 0%nat 6%nat A06; apartF 1%nat 6%nat A16.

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

(* a lw-loaded value compared unsigned: for values >= 2^31 the 64-bit value is huge *)
Local Ltac u64_side :=
  try change (2 ^ 3) with 8 in *; rewrite ?szw_subA; repeat (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.szwrap32_u64 by lia);
  repeat match goal with |- context [(?a - ?b) mod 2 ^ 32] => rewrite (Z.mod_small (a - b) (2 ^ 32)) by lia end;
  repeat match goal with |- context [?a <? 2 ^ 31] => destruct (Z.ltb_spec a (2 ^ 31)) end; lia.
(* what run_gen / b2a_runA apply to the goals a run leaves over (the open split's ob_* sentences end with it) *)
Local Ltac ob_side := side_closer; try solve [spill_rd]; try u64_side.
(* the three classes still over 2 s as one sentence, CUT into their parts: `j: ob_X_cut.` leaves the class's K parts
   as goals j .. j + K - 1 (ob_X = ob_X_cut; ob_X_one part by part, word for word), then `j-(j+c-1): ob_X_one.` in
   chunks (K counted once by a        one idtac per part) *)
Local Ltac ob_sc_cut := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac ob_sc_one := symex_auto; ob_side.
Local Ltac ob_rg_cut :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac ob_rg_one := try (split; [lia|]); try (split; [lia|]); symex_auto; ob_side.
Local Ltac ob_acc_cut := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn.
Local Ltac ob_acc_one := try symexF_acc; ob_side.

(* a register-only run's end: the registers it keeps (HREGSA), the values it sets, its frame *)
Local Ltac blk_fin1 :=
  cbn beta iota;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [unfold DStA6a_1.HREGSA; repeat split; reg1 HR Hfr|];
    repeat (split; [first [reg1 HR Hfr | match goal with |- ?g => idtac "REGFAIL" g end; fail] |]);
    first [fr_weak Hfr | match goal with |- ?g => idtac "FRFAIL" g end; fail]
  end.



Lemma hdrb_rngA : forall b, 0 <= b <= 16 -> 5 <= (b + 42) / 2 ^ 3 <= 7.
Proof. intros b Hb. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. Qed.

(* zlib 1.4 (mmap-port           ): the loop-head registers as pins (DStA6a_1.HREGSA): s11 = S, s9 = SHB, s7 = sh(S),
   s1 = S + 96, s10 = S + 5928, s8 = 65535, s4 = flush, sp = SP *)
Definition PHA : list (Z * expr) :=
  [(27, EVar 32%nat); (25, ELit 2147450880); (23, EAdd (EShr (EVar 32%nat) 3) (ELit 2147450880));
   (9, EAdd (EVar 32%nat) (ELit 96)); (26, EAdd (EVar 32%nat) (ELit 5928)); (24, ELit 65535); (20, EVar 34%nat);
   (2, EVar 33%nat)].

(** * +0x18c: the loop head: have = (bi_valid + 42) >> 3 (`srlw`); s0 = 1; avail_out <u have ? +0x934 (out) : +0x1d8.
    zlib 1.4: a1 = strm, a2 = avail_out (lw), a3 = have; the reads and directions are 1.3.1's *)
Definition lhA_pc (X : deflate_state) : word :=
  if cs_avail_out (ds_strm X) <? hdrb X then ((waddr! (AddrA.f_deflate_stored + 0x934)) : word)
  else ((waddr! (AddrA.f_deflate_stored + 0x1d8)) : word).

Lemma lhA : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGSA regs -> 0 <= ds_bi_valid X <= 16 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x18c)) : word) m s6a_rom) (mkst R (lhA_pc X) m s6a_rom)
    /\ HREGSA R /\ getr R 8 = zw 1 /\ getr R 11 = zw strm
    /\ getr R 12 = zw (szwrap 32 (cs_avail_out (ds_strm X))) /\ getr R 13 = zw (hdrb X)
    /\ (forall r : reg, reg_in r [8; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL HRG Hbv Hao. open_m HDI HAF HSPL HRG.
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (dsl_bi_valid s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc _ _ _ _ Hsc) as C5940.
  pose proof (zsl_avail_out s6a_segs _ _ _ _ _ Zs) as C32. unfold cell in C0, C5940, C32.
  pose proof (hdrb_rngA _ Hbv) as Hh.
  unfold lhA_pc, hdrb.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) ((ds_bi_valid X + 42) / 2 ^ 3)) as [Hlt|Hge].
  - run_gen_open PHA 40%nat [false; true; false; true]
      [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 5940)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (ELit 0);
       RVal (EVar 35%nat); RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 5940)); RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(36%nat, 17); (37%nat, 2 ^ 32)] [ds_bi_valid X; cs_avail_out (ds_strm X)].
    6: ob_acc_cut. 6-9: ob_acc_one. 6-9: ob_acc_one. 5: ob_rg_cut. 5-6: ob_rg_one. 5-6: ob_rg_one. 5-6: ob_rg_one. 4: (ob_fb; ob_side). 3: (ob_vb; ob_side). 2: (ob_pins; ob_side). 1: ob_sc_cut. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-3: ob_sc_one.
    blk_fin1.
  - run_gen_open PHA 40%nat [false; true; false; false]
      [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 5940)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (ELit 0);
       RVal (EVar 35%nat); RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 5940)); RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(36%nat, 17); (37%nat, 2 ^ 32)] [ds_bi_valid X; cs_avail_out (ds_strm X)].
    6: ob_acc_cut. 6-9: ob_acc_one. 6-9: ob_acc_one. 5: ob_rg_cut. 5-6: ob_rg_one. 5-6: ob_rg_one. 5-6: ob_rg_one. 4: (ob_fb; ob_side). 3: (ob_vb; ob_side). 2: (ob_pins; ob_side). 1: ob_sc_cut. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-3: ob_sc_one.
    blk_fin1.
Qed.

(** * +0x1d8 -> +0x244: left = strstart - block_start (both lw, `subw`), len = MAX_STORED limited to left + avail_in
    (`+0x210           ,left`; `+0x230 bltu avail_in, 65535 - left` -> +0x740: len = left + avail_in) and then to
    have' = avail_out - have (`+0x23c bltu` / `+0x748 bgeu`). zlib 1.4's form of the model's slen (RefDeflStored2) *)
Definition b2_l (X : deflate_state) : Z := ds_strstart X - ds_block_start X.
Definition b2_hv (X : deflate_state) : Z := cs_avail_out (ds_strm X) - hdrb X.

(* the model's slen with the wrap32 of a sum below 65535 removed *)
Lemma slen_valA : forall X, 0 <= ds_block_start X <= ds_strstart X -> 0 <= cs_avail_in (ds_strm X) ->
  slen X = (let s := (if ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X) <? 65535
                       then ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X) else 65535) in
            if cs_avail_out (ds_strm X) - hdrb X <? s then cs_avail_out (ds_strm X) - hdrb X else s).
Proof.
  intros X Hb Ha. unfold slen, sL1, sleft, MAX_STORED. cbv zeta.
  destruct (Z.ltb_spec (ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X)) 65535); [|reflexivity].
  rewrite wrap32_mod, Z.mod_small by lia. reflexivity.
Qed.

Local Ltac b2a_runA dirs rds X :=
  run_gen (PHA ++ [(8, ELit 1); (11, EVar 35%nat); (12, EVar 36%nat); (13, EVar 37%nat)]) 40%nat dirs rds
    [(37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32)]
    [szwrap 32 (cs_avail_out (ds_strm X)); hdrb X; ds_block_start X; ds_strstart X; cs_avail_in (ds_strm X)];
  try solve [spill_rd]; try u64_side.
Local Ltac b2a_runA_open dirs rds X :=
  run_gen_open (PHA ++ [(8, ELit 1); (11, EVar 35%nat); (12, EVar 36%nat); (13, EVar 37%nat)]) 40%nat dirs rds
    [(37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32)]
    [szwrap 32 (cs_avail_out (ds_strm X)); hdrb X; ds_block_start X; ds_strstart X; cs_avail_in (ds_strm X)].

Definition RDS1 : list (option expr) :=
  [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880)); RVal (ELit 0);
   RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 152)) 3) (ELit 2147450880)); RVal (ELit 0);
   RVal (EAdd (EVar 32%nat) (ELit 172)); RVal (EVar 39%nat); RVal (EAdd (EVar 32%nat) (ELit 152)); RVal (EVar 38%nat);
   RVal (ELit 65534)].
Definition RDS2 : list (option expr) := RDS1 ++ [RVal (ELit 0); RVal (EVar 40%nat)].

(* a register whose value nests the lw-loaded fields' sign extensions: drop the inner ones first (in range), then
   the outer ones *)
Local Ltac szreg X HR :=
  lazymatch goal with |- getr _ ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
    rewrite ?(szwrap_small 32 (cs_avail_out (ds_strm X))) by lia;
    rewrite ?(szwrap_small 32 (ds_strstart X)) by lia;
    rewrite ?(szwrap_small 32 (ds_block_start X)) by lia;
    rewrite ?(szwrap_small 32 (cs_avail_in (ds_strm X))) by lia;
    rewrite ?szw_subA;
    repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
  end.
Local Ltac seqz_reg HR := fail.
Local Ltac b2a_fin X :=
  cbn beta iota;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [unfold DStA6a_1.HREGSA; repeat split; reg1 HR Hfr|];
    repeat (split; [first [reg1 HR Hfr | szreg X HR | seqz_reg HR
                          | match goal with |- getr _ ?r = ?g =>
                              let A := fresh "A" in symex_reg HR r as A;
                              match type of A with ?T => idtac "REGFAIL" g "VAL" T end end; fail] |]);
    first [fr_weak Hfr | match goal with |- ?g => idtac "FRFAIL" g end; fail]
  end.

(*     (              r2 port): b2aA's six runs as two lemmas by its first test (left >= 65535 | < 65535), one
   Qed each, the branches word for word; b2aA, its statement unchanged, picks one. *)
Local Ltac slen_by X :=
  rewrite slen_valA by lia; cbv zeta;
  destruct (Z.ltb_spec (ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X)) 65535); match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end; lia.
Local Abbreviation B2A_STMT c :=
  (forall regs m1 m X, c X ->
  DI m1 m X -> AF m -> SPLA m -> HREGSA regs -> getr regs 8 = zw 1 -> getr regs 11 = zw strm ->
  getr regs 12 = zw (szwrap 32 (cs_avail_out (ds_strm X))) -> getr regs 13 = zw (hdrb X) ->
  0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  hdrb X <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= hdrb X < 2 ^ 31 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x1d8)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_stored + 0x244)) : word) m s6a_rom)
    /\ HREGSA R /\ getr R 8 = zw 1 /\ getr R 11 = zw strm /\ getr R 18 = zw (slen X) /\ getr R 19 = zw (b2_l X)
    /\ getr R 21 = zw (ds_strstart X) /\ getr R 22 = zw (ds_block_start X)
    /\ (forall r : reg, reg_in r [10; 12; 14; 18; 19; 21; 22]%bv = false -> getr R r = getr regs r)).
Lemma b2aA_ge : B2A_STMT (fun X => 65535 <= ds_strstart X - ds_block_start X).
Proof.
  intros regs m1 m X C1 HDI HAF HSPL HRG P8 P11 P12 P13 Hbs Hss Hai Hao Hhv. cbv beta in C1. open_m HDI HAF HSPL HRG.
  pose proof (ds6a_block_start _ _ _ _ Hsc) as C152. pose proof (ds6a_strstart _ _ _ _ Hsc) as C172.
  pose proof (cell_low4A _ _ _ _ C152 ltac:(lia) ltac:(lia)) as C152l. clear C152.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8. unfold cell in C152l, C172, C8.
  unfold b2_l.
  (* left >= 65535: len = 65535, then have' *)
  destruct (Z.ltb_spec 65535 (cs_avail_out (ds_strm X) - hdrb X)) as [D|D].
  + assert (Es : slen X = 65535) by (slen_by X).
    rewrite Es. b2a_runA_open [false; true; true; true] RDS1 X.
        6: ob_acc_cut. 6-9: ob_acc_one. 6-9: ob_acc_one. 6-6: ob_acc_one. 5: ob_rg_cut. 5-6: ob_rg_one. 5-6: ob_rg_one. 4: (ob_fb; ob_side). 3: (ob_vb; ob_side). 2: (ob_pins; ob_side). 1: ob_sc_cut. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-1: ob_sc_one.
        (b2a_fin X).
  + assert (Es : slen X = cs_avail_out (ds_strm X) - hdrb X) by (slen_by X).
    rewrite Es. b2a_runA_open [false; true; true; false] RDS1 X.
        6: ob_acc_cut. 6-9: ob_acc_one. 6-9: ob_acc_one. 6-6: ob_acc_one. 5: ob_rg_cut. 5-6: ob_rg_one. 5-6: ob_rg_one. 4: (ob_fb; ob_side). 3: (ob_vb; ob_side). 2: (ob_pins; ob_side). 1: ob_sc_cut. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-1: ob_sc_one.
        (b2a_fin X).
Qed.
Lemma b2aA_lt : B2A_STMT (fun X => ds_strstart X - ds_block_start X < 65535).
Proof.
  intros regs m1 m X C1 HDI HAF HSPL HRG P8 P11 P12 P13 Hbs Hss Hai Hao Hhv. cbv beta in C1. open_m HDI HAF HSPL HRG.
  pose proof (ds6a_block_start _ _ _ _ Hsc) as C152. pose proof (ds6a_strstart _ _ _ _ Hsc) as C172.
  pose proof (cell_low4A _ _ _ _ C152 ltac:(lia) ltac:(lia)) as C152l. clear C152.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8. unfold cell in C152l, C172, C8.
  unfold b2_l.
  destruct (Z.ltb_spec (ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X)) 65535) as [C2|C2].
  + (* left + avail_in < 65535: len = left + avail_in (+0x740), then have' (+0x748 bgeu) *)
    destruct (Z.ltb_spec (ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X)) (cs_avail_out (ds_strm X) - hdrb X))
      as [D|D].
    * assert (Es : slen X = ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X)) by (slen_by X).
      rewrite Es. b2a_runA_open [false; true; false; false; true; false] RDS2 X.
        6: ob_acc_cut. 6-9: ob_acc_one. 6-9: ob_acc_one. 6-8: ob_acc_one. 5: ob_rg_cut. 5-6: ob_rg_one. 5-6: ob_rg_one. 5-6: ob_rg_one. 4: (ob_fb; ob_side). 3: (ob_vb; ob_side). 2: (ob_pins; ob_side). 1: ob_sc_cut. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-1: ob_sc_one. 1-1: ob_sc_one.
        (b2a_fin X).
    * assert (Es : slen X = cs_avail_out (ds_strm X) - hdrb X) by (slen_by X).
      rewrite Es. b2a_runA_open [false; true; false; false; true; true] RDS2 X.
        6: ob_acc_cut. 6-9: ob_acc_one. 6-9: ob_acc_one. 6-8: ob_acc_one. 5: ob_rg_cut. 5-6: ob_rg_one. 5-6: ob_rg_one. 5-6: ob_rg_one. 4: (ob_fb; ob_side). 3: (ob_vb; ob_side). 2: (ob_pins; ob_side). 1: ob_sc_cut. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-1: ob_sc_one. 1-1: ob_sc_one.
        (b2a_fin X).
  + (* left + avail_in >= 65535: len = 65535 (+0x234), then have' (+0x23c bltu) *)
    destruct (Z.ltb_spec 65535 (cs_avail_out (ds_strm X) - hdrb X)) as [D|D].
    * assert (Es : slen X = 65535) by (slen_by X).
      rewrite Es. b2a_runA_open [false; true; false; false; false; true] RDS2 X.
        6: ob_acc_cut. 6-9: ob_acc_one. 6-9: ob_acc_one. 6-8: ob_acc_one. 5: ob_rg_cut. 5-6: ob_rg_one. 5-6: ob_rg_one. 5-6: ob_rg_one. 4: (ob_fb; ob_side). 3: (ob_vb; ob_side). 2: (ob_pins; ob_side). 1: ob_sc_cut. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-1: ob_sc_one. 1-1: ob_sc_one.
        (b2a_fin X).
    * assert (Es : slen X = cs_avail_out (ds_strm X) - hdrb X) by (slen_by X).
      rewrite Es. b2a_runA_open [false; true; false; false; false; false] RDS2 X.
        6: ob_acc_cut. 6-9: ob_acc_one. 6-9: ob_acc_one. 6-8: ob_acc_one. 5: ob_rg_cut. 5-6: ob_rg_one. 5-6: ob_rg_one. 5-6: ob_rg_one. 4: (ob_fb; ob_side). 3: (ob_vb; ob_side). 2: (ob_pins; ob_side). 1: ob_sc_cut. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-3: ob_sc_one. 1-1: ob_sc_one. 1-1: ob_sc_one.
        (b2a_fin X).

Qed.

Lemma b2aA : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGSA regs -> getr regs 8 = zw 1 -> getr regs 11 = zw strm ->
  getr regs 12 = zw (szwrap 32 (cs_avail_out (ds_strm X))) -> getr regs 13 = zw (hdrb X) ->
  0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  hdrb X <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= hdrb X < 2 ^ 31 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x1d8)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_stored + 0x244)) : word) m s6a_rom)
    /\ HREGSA R /\ getr R 8 = zw 1 /\ getr R 11 = zw strm /\ getr R 18 = zw (slen X) /\ getr R 19 = zw (b2_l X)
    /\ getr R 21 = zw (ds_strstart X) /\ getr R 22 = zw (ds_block_start X)
    /\ (forall r : reg, reg_in r [10; 12; 14; 18; 19; 21; 22]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X.
  destruct (Z.leb_spec 65535 (ds_strstart X - ds_block_start X)) as [C1|C1].
  - exact (b2aA_ge regs m1 m X C1).
  - exact (b2aA_lt regs m1 m X C1).
Qed.

(** * +0x244 -> +0x934 (break) | +0x2a8 (the block): zlib 1.4's `all = len >= left && len - left == avail_in`
    (`+0x244 bgeu len,left`, else all = 0; `+0x274 subw`, `+0x278 xor`, `+0x27c seqz`), then len <u min_block
    (`+0x254` / `+0x288`) and the break test (+0x28c: flush != 0 && all && (flush == 4 || len != 0), `+0x2a4 beqz`).
    a0 = all, a1 = flush - 4 for +0x2a8 *)
Local Abbreviation MINBA := (if ds_pending_buf_size ds - 5 <? ds_w_size ds then ds_pending_buf_size ds - 5 else ds_w_size ds).
Hypothesis HPBS : 5 <= ds_pending_buf_size ds < 2 ^ 31.

Lemma MINBA_rng : 0 <= MINBA < 2 ^ 31.
Proof. pose proof (DeflSlow6_1_free.wf_wsz _ HWF). destruct (Z.ltb_spec (ds_pending_buf_size ds - 5) ws); lia. Qed.

Definition all_c (len lft ai : Z) : bool := (lft <=? len) && (len - lft =? ai).
Definition brk_c (len lft ai : Z) : bool :=
  (len <? MINBA) && negb (negb (flush =? 0) && all_c len lft ai && ((flush =? 4) || negb (len =? 0))).
Local Ltac b2b_runA dirs rds len lft ai :=
  run_gen (PHA ++ [(8, ELit 1); (11, EVar 35%nat); (18, EVar 36%nat); (19, EVar 37%nat)]) 24%nat dirs rds
    [(36%nat, 65536); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 32)] [len; lft; MINBA; ai];
  try solve [spill_rd]; try u64_side.

(* the all bit: seqz ((len - left) ^ avail_in), both 32-bit values sign-extended *)
Lemma allbitA : forall d ai, 0 <= d < 2 ^ 31 -> 0 <= ai < 2 ^ 32 ->
  (if Z.lxor (szwrap 32 d) (szwrap 32 ai) mod 2 ^ 64 <? 1 then 1 else 0) = (if d =? ai then 1 else 0).
Proof.
  intros d ai Hd Ha. rewrite (szwrap_small 32 d) by lia.
  rewrite lxor_mod_pow2 by lia. rewrite (Z.mod_small d (2 ^ 64)) by lia.
  assert (Hb : (szwrap 32 ai) mod 2 ^ 64 = if ai <? 2 ^ 31 then ai else ai - 2 ^ 32 + 2 ^ 64).
  { unfold szwrap. change (2 ^ (32 - 1)) with (2 ^ 31). destruct (Z.ltb_spec ai (2 ^ 31)) as [L|L].
    - rewrite (Z.mod_small (ai + 2 ^ 31) (2 ^ 32)) by lia. rewrite Z.mod_small by lia. lia.
    - rewrite <- (Z.mod_add (ai + 2 ^ 31) (-1) (2 ^ 32)) by lia.
      rewrite (Z.mod_small (ai + 2 ^ 31 + -1 * 2 ^ 32) (2 ^ 32)) by lia.
      rewrite <- (Z.mod_add (ai + 2 ^ 31 + -1 * 2 ^ 32 - 2 ^ 31) 1 (2 ^ 64)) by lia.
      rewrite Z.mod_small by lia. lia. }
  rewrite Hb.
  destruct (Z.eqb_spec d ai) as [E|E].
  - subst ai. rewrite (proj2 (Z.ltb_lt d (2 ^ 31)) ltac:(lia)), Z.lxor_nilpotent. reflexivity.
  - destruct (Z.ltb_spec (Z.lxor d (if ai <? 2 ^ 31 then ai else ai - 2 ^ 32 + 2 ^ 64)) 1) as [T|T]; [|reflexivity].
    exfalso.
    assert (Hn : 0 <= Z.lxor d (if ai <? 2 ^ 31 then ai else ai - 2 ^ 32 + 2 ^ 64)).
    { apply Z.lxor_nonneg. destruct (Z.ltb_spec ai (2 ^ 31)); split; intros; lia. }
    assert (E0 : Z.lxor d (if ai <? 2 ^ 31 then ai else ai - 2 ^ 32 + 2 ^ 64) = 0) by lia.
    apply (proj1 (Z.lxor_eq_0_iff _ _)) in E0. clear T Hn Hb. revert E0. destruct (Z.ltb_spec ai (2 ^ 31)) as [L|L]; intros E0; [exact (E E0) | clear - Hd L E0; lia].
Qed.

(** * +0x244 -> +0x28c (len <u min_block: the break test) | +0x2a8 (the block): the all bit in a0
    (`+0x244 bgeu len,left`: else `+0x248 li a0,0`; `+0x274 subw`, `+0x278 xor`, `+0x27c seqz`), a1 = flush - 4 *)
Definition b2b1A_pc (len : Z) : word :=
  if len <? MINBA then ((waddr! (AddrA.f_deflate_stored + 0x28c)) : word)
  else ((waddr! (AddrA.f_deflate_stored + 0x2a8)) : word).

Lemma b2b1A : forall regs m1 m X len lft,
  DI m1 m X -> AF m -> SPLA m -> HREGSA regs -> getr regs 8 = zw 1 -> getr regs 11 = zw strm ->
  getr regs 18 = zw len -> getr regs 19 = zw lft -> 0 <= len < 65536 -> 0 <= lft < 2 ^ 31 ->
  0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x244)) : word) m s6a_rom)
           (mkst R (b2b1A_pc len) m s6a_rom)
    /\ HREGSA R /\ getr R 8 = zw 1 /\ getr R 18 = zw len /\ getr R 19 = zw lft
    /\ getr R 10 = zw (if all_c len lft (cs_avail_in (ds_strm X)) then 1 else 0) /\ getr R 11 = zw (flush - 4)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X len lft HDI HAF HSPL HRG P8 P11 P18 P19 Hl Hf Hai. open_m HDI HAF HSPL HRG.
  pose proof MINBA_rng as HMB.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8. unfold cell in C8.
  unfold b2b1A_pc, all_c.
  destruct (Z.leb_spec lft len) as [PL|PL]; cbn [andb].
  - rewrite <- (allbitA (len - lft) (cs_avail_in (ds_strm X))) by lia.
    destruct (Z.ltb_spec len MINBA) as [TM|TM].
    + b2b_runA [true; false; false] [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 38%nat)]
        len lft (cs_avail_in (ds_strm X)).
      (b2a_fin X).
    + b2b_runA [true; false; true] [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 38%nat)]
        len lft (cs_avail_in (ds_strm X)).
      (b2a_fin X).
  - destruct (Z.ltb_spec len MINBA) as [TM|TM].
    + b2b_runA [false; true] [RVal (EVar 38%nat)] len lft (cs_avail_in (ds_strm X)). (b2a_fin X).
    + b2b_runA [false; false] [RVal (EVar 38%nat)] len lft (cs_avail_in (ds_strm X)). (b2a_fin X).
Qed.

(** * +0x28c: the break test: a2 = (flush != 0) & all & ((flush == 4) | (len != 0)) (`snez`, `seqz`, `or`, two
    `and`s); `+0x2a4 beqz a2` -> +0x934 (out, s0 = 1) : on to +0x2a8. Decided case by case on literal pins *)
Definition PHAk (k : Z) : list (Z * expr) :=
  [(27, EVar 32%nat); (25, ELit 2147450880); (23, EAdd (EShr (EVar 32%nat) 3) (ELit 2147450880));
   (9, EAdd (EVar 32%nat) (ELit 96)); (26, EAdd (EVar 32%nat) (ELit 5928)); (24, ELit 65535); (20, ELit k);
   (2, EVar 33%nat)].

Definition b2b2A_pc (b : bool) (len : Z) : word :=
  if negb (negb (flush =? 0) && b && ((flush =? 4) || negb (len =? 0)))
  then ((waddr! (AddrA.f_deflate_stored + 0x934)) : word) else ((waddr! (AddrA.f_deflate_stored + 0x2a8)) : word).

Local Ltac b2b2_run k bv l18 pvl dirs :=
  run_gen (PHAk k ++ [(8, ELit 1); (10, ELit bv); (11, ELit (k - 4)); (18, l18)]) 12%nat dirs (@nil (option expr))
    [(36%nat, 65536)] pvl;
  try solve [zcond_close].

(*     (              r2 port): b2b2A's 24 flush x b x (len = 0) cases, as four lemmas b2b2A_tz / _tn / _fz / _fn
   (b = true / false, len = 0 / <> 0; one Qed each) whose cases are the original proof's, word for word; b2b2A, its
   statement unchanged, picks one. The per-case tactic is the original `all: lazymatch ..` body as a Local Ltac
   (the proof-local P11 passed as an argument). *)
(* the pattern names only section variables (flush) and pattern variables: a proof-local name in a pattern is not
   found *)
Local Ltac b2b2_c0 P11 :=
  lazymatch goal with
  | E : flush = ?k, P10 : getr ?rg 10 = zw ?v |- _ =>
      let v11 := eval vm_compute in (k - 4) in let v10 := eval vm_compute in v in
      change (getr rg 11 = zw v11) in P11; change (getr rg 10 = zw v10) in P10;
      first [ b2b2_run k v10 (ELit 0) (@nil Z) [true]; blk_fin1
            | b2b2_run k v10 (ELit 0) (@nil Z) [false]; blk_fin1 ]
  end.
Local Ltac b2b2_c1 P11 :=
  lazymatch goal with
  | E : flush = ?k, P10 : getr ?rg 10 = zw ?v, P18 : getr _ 18 = zw ?l |- _ =>
      let v11 := eval vm_compute in (k - 4) in let v10 := eval vm_compute in v in
      change (getr rg 11 = zw v11) in P11; change (getr rg 10 = zw v10) in P10;
      first [ b2b2_run k v10 (EVar 36%nat) [l] [true]; blk_fin1
            | b2b2_run k v10 (EVar 36%nat) [l] [false]; blk_fin1 ]
  end.
Local Ltac b2b2_pre HRG :=
  pose proof HRG as (Q27 & Q25 & Q23 & Q9 & Q26 & Q24 & Q20 & Q2);
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI;
  unfold HIGHMEM_LO, DSTORED_FRAME6a, DSTORED_FR6a in *;
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  unfold b2b2A_pc.
Local Abbreviation B2B2_STMT b0 lz :=
  (forall regs m (b : bool) len lft, b = b0 -> lz len ->
  HREGSA regs -> getr regs 8 = zw 1 -> getr regs 10 = zw (if b then 1 else 0) -> getr regs 11 = zw (flush - 4) ->
  getr regs 18 = zw len -> getr regs 19 = zw lft -> 0 <= len < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x28c)) : word) m s6a_rom)
           (mkst R (b2b2A_pc b len) m s6a_rom)
    /\ HREGSA R /\ getr R 8 = zw 1 /\ getr R 18 = zw len /\ getr R 19 = zw lft
    /\ getr R 10 = zw (if b then 1 else 0) /\ getr R 11 = zw (flush - 4)
    /\ (forall r : reg, reg_in r [12; 13; 14]%bv = false -> getr R r = getr regs r)).
Lemma b2b2A_tz : B2B2_STMT true (fun len => len = 0).
Proof.
  intros regs m b len lft EB LZ HRG P8 P10 P11 P18 P19 Hl. subst b. cbv beta in LZ. b2b2_pre HRG.
  assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  rewrite LZ in P18 |- *.
  destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E in P11, Q20 |- *; cbn [Z.eqb andb orb negb Pos.eqb] in P10 |- *.
  1-3: b2b2_c0 P11. all: b2b2_c0 P11.
Qed.
Lemma b2b2A_fz : B2B2_STMT false (fun len => len = 0).
Proof.
  intros regs m b len lft EB LZ HRG P8 P10 P11 P18 P19 Hl. subst b. cbv beta in LZ. b2b2_pre HRG.
  assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  rewrite LZ in P18 |- *.
  destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E in P11, Q20 |- *; cbn [Z.eqb andb orb negb Pos.eqb] in P10 |- *.
  1-3: b2b2_c0 P11. all: b2b2_c0 P11.
Qed.
Lemma b2b2A_tn : B2B2_STMT true (fun len => len <> 0).
Proof.
  intros regs m b len lft EB LZ HRG P8 P10 P11 P18 P19 Hl. subst b. cbv beta in LZ. b2b2_pre HRG.
  (* what the original's destruct (Z.eqb_spec len 0) did to the goal *)
  rewrite (proj2 (Z.eqb_neq len 0) LZ).
  assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E in P11, Q20 |- *; cbn [Z.eqb andb orb negb Pos.eqb] in P10 |- *.
  1-2: b2b2_c1 P11. 1-2: b2b2_c1 P11. all: b2b2_c1 P11.
Qed.
Lemma b2b2A_fn : B2B2_STMT false (fun len => len <> 0).
Proof.
  intros regs m b len lft EB LZ HRG P8 P10 P11 P18 P19 Hl. subst b. cbv beta in LZ. b2b2_pre HRG.
  (* what the original's destruct (Z.eqb_spec len 0) did to the goal *)
  rewrite (proj2 (Z.eqb_neq len 0) LZ).
  assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E in P11, Q20 |- *; cbn [Z.eqb andb orb negb Pos.eqb] in P10 |- *.
  1-2: b2b2_c1 P11. 1-2: b2b2_c1 P11. all: b2b2_c1 P11.
Qed.

Lemma b2b2A : forall regs m (b : bool) len lft,
  HREGSA regs -> getr regs 8 = zw 1 -> getr regs 10 = zw (if b then 1 else 0) -> getr regs 11 = zw (flush - 4) ->
  getr regs 18 = zw len -> getr regs 19 = zw lft -> 0 <= len < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x28c)) : word) m s6a_rom)
           (mkst R (b2b2A_pc b len) m s6a_rom)
    /\ HREGSA R /\ getr R 8 = zw 1 /\ getr R 18 = zw len /\ getr R 19 = zw lft
    /\ getr R 10 = zw (if b then 1 else 0) /\ getr R 11 = zw (flush - 4)
    /\ (forall r : reg, reg_in r [12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m b len lft.
  destruct b; destruct (Z.eqb_spec len 0) as [LZ|LZ].
  - exact (b2b2A_tz regs m true len lft eq_refl LZ).
  - exact (b2b2A_tn regs m true len lft eq_refl LZ).
  - exact (b2b2A_fz regs m false len lft eq_refl LZ).
  - exact (b2b2A_fn regs m false len lft eq_refl LZ).
Qed.

(** * +0x244 -> +0x934 (break) | +0x2a8 (the block), the two pieces composed *)
Definition b2bA_pc (len lft ai : Z) : word :=
  if brk_c len lft ai then ((waddr! (AddrA.f_deflate_stored + 0x934)) : word)
  else ((waddr! (AddrA.f_deflate_stored + 0x2a8)) : word).

Lemma b2bA : forall regs m1 m X len lft,
  DI m1 m X -> AF m -> SPLA m -> HREGSA regs -> getr regs 8 = zw 1 -> getr regs 11 = zw strm ->
  getr regs 18 = zw len -> getr regs 19 = zw lft -> 0 <= len < 65536 -> 0 <= lft < 2 ^ 31 ->
  0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x244)) : word) m s6a_rom)
           (mkst R (b2bA_pc len lft (cs_avail_in (ds_strm X))) m s6a_rom)
    /\ HREGSA R /\ getr R 8 = zw 1 /\ getr R 18 = zw len /\ getr R 19 = zw lft
    /\ getr R 10 = zw (if all_c len lft (cs_avail_in (ds_strm X)) then 1 else 0) /\ getr R 11 = zw (flush - 4)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X len lft HDI HAF HSPL HRG P8 P11 P18 P19 Hl Hf Hai.
  destruct (b2b1A regs m1 m X len lft HDI HAF HSPL HRG P8 P11 P18 P19 Hl Hf Hai)
    as (R1 & Hms1 & HRG1 & A8 & A18 & A19 & A10 & A11 & Hfr1).
  unfold b2b1A_pc in Hms1. unfold b2bA_pc, brk_c.
  destruct (Z.ltb_spec len MINBA) as [TM|TM]; cbn [andb].
  - destruct (b2b2A R1 m (all_c len lft (cs_avail_in (ds_strm X))) len lft HRG1 A8 A10 A11 A18 A19 Hl)
      as (R2 & Hms2 & HRG2 & B8 & B18 & B19 & B10 & B11 & Hfr2).
    unfold b2b2A_pc in Hms2.
    exists R2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    repeat (split; [assumption|]).
    intros r Hr. rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity). exact (Hfr1 r Hr).
  - exists R1. split; [exact Hms1|]. repeat (split; [assumption|]). exact Hfr1.
Qed.

End Walk.
End FXG.

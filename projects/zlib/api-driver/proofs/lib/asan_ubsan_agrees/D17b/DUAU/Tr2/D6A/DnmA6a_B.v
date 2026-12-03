(* Composed walk of deflate() for the gzip header comment stage, part 5: the flush block (the loop head with a full pending buffer, the HCRC_UPDATE crc32 call and the inline flush) up to the join. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflStgA.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DnmA6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DnmA6a_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DnmA6a_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DnmA6a_6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DnmA6a_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DnmA6a_8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DnmA6a_A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_S. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_E. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflIfpA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflChainA_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FlushPendF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkStmtF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkZF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_Y.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require KeepA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_1.
Import DflA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
Local Abbreviation SP := (sp - 256).
Local Abbreviation FR := DEFL_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

Lemma FRf : rng RNG (sp - K) K.
Proof using HF. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo).
Proof using HF. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRis : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo).
Proof using HF. exact (dkf_imgsh _ _ _ _ _ _ _ HF). Qed.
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

Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | div_lia0]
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
Proof using HL.
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. unfold DEFL_FR6a in *. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    unfold ZRF. cbn [in_franges]. left. unfold DEFL_FR6a in *. lia.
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
Proof using . intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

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
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof using .
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0D : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof using .
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offD; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqD; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 256, HB1 : sp - 256 + 256 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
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
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

Lemma wbytes_localD : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof using .
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

Lemma DI_st_top2D : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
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

Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_top2D mb M1 X a bs H1 ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topD M1 a bs H1' ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

Local Abbreviation BRm := (BR s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.Fd S p zp ds sp K) mem S p PBL).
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
Proof using HH. scalar_headD (dsl_upd_status s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.
Lemma BR_st_wrapD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 48)) (Z_to_le_bytes 4 v)) (set_wrap s v).
Proof using HH. scalar_headD (dsl_upd_wrap s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.
Lemma BR_st_last_flushD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 76)) (Z_to_le_bytes 4 v)) (set_last_flush s v).
Proof using HH. scalar_headD (dsl_upd_last_flush s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.

Local Ltac di_scalarD BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].

Lemma DI_st_statusD : forall m1 m X v a, DI m1 m X -> a = S + 8 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_status X v).
Proof using HH. di_scalarD BR_st_statusD. Qed.
Lemma DI_st_wrapD : forall m1 m X v a, DI m1 m X -> a = S + 48 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_wrap X v).
Proof using HH. di_scalarD BR_st_wrapD. Qed.
Lemma DI_st_last_flushD : forall m1 m X v a, DI m1 m X -> a = S + 76 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_last_flush X v).
Proof using HH. di_scalarD BR_st_last_flushD. Qed.

Lemma zsl_upd_msgD : forall mem' strm' p' S' st v,
  zsl_scalars s6a_segs mem' strm' p' S' st -> 0 <= strm' -> strm' + zsl_SIZE <= 2 ^ 64 ->
  zsl_scalars s6a_segs (wbytes mem' (zw (strm' + 48)) (Z_to_le_bytes 8 (zp_msg p' v))) strm' p' S' (cset_msg st v).
Proof using .
  intros mem' strm' p' S' st v H HS0 HS1.
  exact (fields_write_field s6a_segs mem' strm' _ _ zsl_SIZE 6 48 8%nat (zp_msg p' v) H eq_refl
           ltac:(vm_compute; reflexivity) zsl_layout_within HS0 HS1).
Qed.

Lemma cset_msg_ioD : forall st v,
  cs_input (cset_msg st v) = cs_input st /\ cs_out_rev (cset_msg st v) = cs_out_rev st /\ cs_avail_out (cset_msg st v) = cs_avail_out st.
Proof using . intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_msgD : forall m1 m X v a, DI m1 m X -> a = strm + 48 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 (zp_msg zp v))) (set_strm X (cset_msg (ds_strm X) v)).
Proof using HH.
  intros m1 m X v a HDI ->. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_msg_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_msgD m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

Lemma cset_adler_ioD : forall st v,
  cs_input (cset_adler st v) = cs_input st /\ cs_out_rev (cset_adler st v) = cs_out_rev st /\ cs_avail_out (cset_adler st v) = cs_avail_out st.
Proof using . intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_adlerD : forall m1 m X v a, DI m1 m X -> a = strm + 96 -> 0 <= v < 2 ^ 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_strm X (cset_adler (ds_strm X) v)).
Proof using HH.
  intros m1 m X v a HDI -> Hv. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_adler_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_adler s6a_segs m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

Local Ltac the_DI := match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.


Definition str_res_pcC (r : (deflate_state * Z) + deflate_state) : word :=
  match r with inl _ => ((waddr! (AddrAU.f_deflate + 0x21b8)) : word) | inr _ => pc_epiA end.

Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Variable AHEAPa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout -> footprint -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate -> list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate) (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (CI : list (Z * Z)).
Hypothesis HFRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis HATOP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 + K <= sp.
Hypothesis HLIVE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflBlkApiF6a.lz_live LB S p zp ds.
Hypothesis HK96 : FR + 112 + 4096 <= K.
Hypothesis HROMI : forall m, ROM m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs m.
Hypothesis CRCZF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CkZF6a.crc32_z_run6aF.
Variables (G E N C : Z) (gzh : gz_header).
Hypothesis HGX : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflApiF6a.gzx_cellsA mem G E N C gzh.
Hypothesis HGA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflApiF6a.gzx_apartA S p zp ds sp K L G E N C gzh.
Hypothesis HGS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.gzx_shA mem RNG G E N C gzh.
Hypothesis HGd : ds_gzhead ds = G.
Local Abbreviation HEAP := (AHEAPa L RNG st LB).
Local Abbreviation CREG := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.CREG S p sp).
Local Abbreviation CREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.CREGS S p sp).

Lemma heap_frameN : forall m M, HEAP m -> agree_out [(SP, DEFL_FR6a)] m M -> (forall x, m x <> None -> M x <> None) ->
  HEAP M.
Proof using HATOP HFRAME HK96 HLIVE HWF.
  intros m M HHP Hag Hgr.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO in HHI.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof (DeflSlow6_1_free.wf_ao _ HWF) as Wao.
  assert (HagO : agree_out (ZRFo K S sp p zp ds (OLEN0 + AV0)) m M).
  { eapply agree_out_weaken; [exact Hag|]. unfold ZRFo, DEFL_FR6a in *. cbn [in_franges]. intros x Hx. lia. }
  apply (HFRAME L RNG st LB m M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_Y.lz_ivlsA (ZRFo K S sp p zp ds (OLEN0 + AV0))) HHP).
  - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_Y.munch_of_agreeA _ _ _ HagO).
  - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.wmono_grow s6a_segs m M Hgr).
  - apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_Y.forall_ivlsA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range CI LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096))).
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_Y.lz_client_rngA CI LB K S sp p zp ds (OLEN0 + AV0)); [exact HATOP | lia | lia | exact HLIVE].
Qed.

Local Ltac hstep HHP HDI HDI' H' :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_E.heap_stepA ROM mem S p zp ds flush ra sp RNG K HA AHEAPa L st LB CI HFRAME HATOP HLIVE
                _ _ _ _ _ HHP HDI HDI') as H'.

Local Ltac creg_in := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.creg_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.cregs_of; cbn [In app];
  repeat (first [left; reflexivity | right]).
Local Ltac cregs_in := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.cregs_of; cbn [In]; repeat (first [left; reflexivity | right]).

Definition FCC (m : word -> option byte) : Prop := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m.

Lemma FCC_keep : forall m M,
  (forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v) ->
  FCC m -> FCC M.
Proof using rc.
  intros m M Hk H176. unfold FCC, SPLD176 in *.
  apply Hk; [unfold DEFL_FR6a; lia | unfold DEFL_FR6a; cbn; lia | assumption].
Qed.

Definition CPRE (r : word) (regs : bvmap 5 word) (m : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = r /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m.
Definition COUT (r : word) (regs R : bvmap 5 word) (M : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = r /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp M.

Theorem ifp_comLA : forall r : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok r ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflIfpA.ifp_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB
    ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending) : word) r (CPRE r) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FlushPendF6a.FP_CLOB6a (COUT r).
Proof using AMEMCPY HATOP HF HFRAME HK96 HL HLIVE TFBITS.
  intros r Hret. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflIfpA.ifp_stmtA.
  intros regs regs0 m1 m Y HDI HAF HFR HSPL HHP P2 (P10 & P1 & H176) Hpre.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FlushPendF6a.call_fpA ROM mem S p zp ds flush ra sp K DEFL_FR6a RNG HA HK96 TFBITS AMEMCPY HF
              (zrh_O _ _ _ _ _ _ _ HL)
              regs m1 m Y r HDI HAF P10 P2 P1 Hret Hpre)
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & B2 & B1 & Hfr2).
  assert (HagG : agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.GD S p zp ds sp K FR) m M2) by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_E.di_agreeD; eassumption).
  assert (HFo : forall x, in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.GD S p zp ds sp K FR) x -> ~ (SP <= x < sp))
    by (intros x Hx; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_E.gd_frameD; eassumption).
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_E.frame_keepD ROM mem S p zp ds flush ra sp K HA m M2 _ regs0 HagG HFo HFR HSPL)
    as (HFR2 & HSPL2).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_E.heap_stepA ROM mem S p zp ds flush ra sp RNG K HA AHEAPa L st LB CI HFRAME HATOP HLIVE
                m1 m M2 Y _ HHP HDI HDI2) as HHP2.
  assert (CELLS : SPLD176 S sp M2).
  { pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
    pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
    unfold DEFL_FR6a, HIGHMEM_LO in *. unfold SPLD176, DEFL_FR6a in *.
    eapply cell_agree_out; [exact HagG | intros x Hx Hin; apply (HFo x Hin); cbn in Hx; lia | lia | lia
                           | exact H176]. }
  exists R2, M2, m1.
  split; [exact Hms2|]. split; [apply agree_out_refl|]. split; [exact HDI2|]. split; [exact HAF2|].
  split; [exact HFR2|]. split; [exact HSPL2|]. split; [exact HHP2|]. split; [exact Hfr2|].
  split; [exact B1 | exact CELLS].
Qed.

Lemma FCC_agree : forall m M, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.CRC_FR6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.CRC_FR6A)] m M -> FCC m -> FCC M.
Proof using HATOP HH HK96.
  intros m M Hag. apply FCC_keep. intros a w v Ha Hw Hc.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold HIGHMEM_LO, DEFL_FR6a in *.
  apply (cell_agree_out s6a_segs _ m M a w v Hag); [| lia | lia | exact Hc].
  intros x Hx Hin. cbn [in_franges] in Hin. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.CRC_FR6A in Hin. lia.
Qed.

Lemma CREGS_keep : forall (R R' : bvmap 5 word) (Lw : list reg), CREGS R ->
  (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r Lw = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r) ->
  forallb (fun rv : reg * Z => negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in (fst rv) Lw)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.cregs_of S p sp) = true -> CREGS R'.
Proof using .
  intros R R' Lw H Hfr Hb r v Hin. rewrite forallb_forall in Hb. specialize (Hb (r, v) Hin). cbn [fst] in Hb.
  apply negb_true_iff in Hb. rewrite (Hfr r Hb). exact (H r v Hin).
Qed.

Lemma cm_hfA : forall regs (regs0 : bvmap 5 word) m1 m Y beg,
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m -> FCC m -> HEAP m -> CREG beg regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead Y = G -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI ds Y beg -> PBL < 2 ^ 31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size Y ->
  exists R M m1',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1fc8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x208c)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.DEFL_FR6a)] m1 m1' /\ DI m1' M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.flush_pending (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateGz.hcrc_update gzh Y beg))
    /\ AF M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp M /\ FCC M /\ HEAP M
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI ds (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateGz.hcrc_update gzh Y beg) beg
    /\ CREGS R
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4.
Proof using AMEMCPY CRCZF HATOP HF HFRAME HGA HGS HGX HK96 HL HLIVE HROMI HWF TFBITS.
  intros regs regs0 m1 m Y beg HDI HAF HFR HSPL HFC HHP HN EG HSI HPL Eq.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (HFC : SPLD176 S sp m) as H176.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.CREG_S S p sp beg regs HN) as HNS.
  pose proof (wf_lbs _ HWF) as Wlbs.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_7.cm_hdA ROM mem S p zp ds flush ra sp RNG K HA HF L G E N C gzh HGX HGA HGS regs m1 m Y beg
              HDI HAF HSPL H176 HN EG ltac:(lia) ltac:(lia) ltac:(lia) Had)
    as (R1 & Hms1 & _ & Hcr & Hfl & Hfr1).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_7.cm_hd_pc in Hms1. rewrite (proj2 (Z.eqb_eq _ _) Eq) in Hms1.
  assert (KS1 : CREGS R1) by (apply (CREGS_keep regs R1 _ HNS Hfr1); reflexivity).
  destruct (Bool.bool_dec (negb (gzh_hcrc gzh =? 0) && (beg <? ds_pending Y)) true) as [Ec|Ec].
  -
    destruct (Hcr Eq Ec) as (A1 & A10 & A11 & A12).
    rewrite Ec in Hms1.
    pose proof Ec as Ec2. apply andb_prop in Ec2 as (_ & Ec2). apply Z.ltb_lt in Ec2.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_4.call_crczN ROM mem S p zp ds flush ra sp RNG K HA HF HROMI ltac:(lia) CRCZF R1 m1 m Y beg
                ((waddr! (AddrAU.f_deflate + 0x2074)) : word) HDI HAF ltac:(apply ret_ok_even; reflexivity) A1
                (KS1 2%bv SP ltac:(cregs_in)) A10 A11 A12 ltac:(lia) ltac:(lia) Had Hby)
      as (R2 & M2 & Hms2 & HDI2 & HAF2 & Hag2 & B10 & B2 & Hfr2 & Rcr).
    hstep HHP HDI HDI2 HHP2.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_E.frame_keepD ROM mem S p zp ds flush ra sp K HA m M2 _ regs0 Hag2
                ltac:(intros x Hx; cbn [in_franges] in Hx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.CRC_FR6A in Hx; lia) HFR HSPL)
      as (HFR2 & HSPL2).
    pose proof (FCC_agree m M2 Hag2 HFC : SPLD176 S sp M2) as H1762.
    assert (KS2 : CREGS R2) by (apply (CREGS_keep R1 R2 _ KS1 Hfr2); reflexivity).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.cm_crA ROM mem S p zp ds flush ra sp RNG K HA HF R2 regs0 m1 M2 Y _ HDI2 HAF2 HFR2 HSPL2 H1762
                B2 B10 (KS2 18%bv (strm + 96) ltac:(cregs_in))
                (KS2 9%bv ((strm + 96) / 2 ^ 3 + 2147450880) ltac:(cregs_in)) ltac:(lia))
      as (R3 & M3 & Hms3 & HDI3 & HAF3 & HFR3 & HSPL3 & H1763 & C10 & C1 & Hfr3).
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.crc_pending_eqN in HDI3.
    hstep HHP2 HDI2 HDI3 HHP3.
    assert (SIc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI ds (crc_pending Y beg) beg)
      by (rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.crc_pending_eqN; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI_adler; [exact HSI | lia]).
    pose proof SIc as (HYc & Hbc & Hpc & _).
    assert (KS3 : CREGS R3) by (apply (CREGS_keep R2 R3 _ KS2 Hfr3); reflexivity).
    destruct (ifp_comLA ((waddr! (AddrAU.f_deflate + 0x208c)) : word) ltac:(apply ret_ok_even; reflexivity)
                R3 regs0 m1 M3 (crc_pending Y beg) HDI3 HAF3 HFR3 HSPL3 HHP3 (KS3 2%bv SP ltac:(cregs_in))
                (conj C10 (conj C1 H1763))
                (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_S.fp_preA_HI ds rc _ HYc ltac:(lia) HPL))
      as (R4 & M4 & m1' & Hms4 & Hag4 & HDI4 & HAF4 & HFR4 & HSPL4 & HHP4 & Hfr4 & (O1 & O176)).
    exists R4, M4, m1'.
    unfold hcrc_update. rewrite Ec.
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|];
            eapply mstepsF_trans; [exact Hms3 | exact Hms4]|].
    split; [exact Hag4|]. split; [exact HDI4|]. split; [exact HAF4|]. split; [exact HFR4|]. split; [exact HSPL4|].
    split; [exact O176|]. split; [exact HHP4|]. split; [exact SIc|].
    split; [apply (CREGS_keep R3 R4 _ KS3 Hfr4); reflexivity|].
    split; [rewrite (Hfr4 3%bv), (Hfr3 3%bv), (Hfr2 3%bv), (Hfr1 3%bv) by reflexivity; reflexivity|].
    rewrite (Hfr4 4%bv), (Hfr3 4%bv), (Hfr2 4%bv), (Hfr1 4%bv) by reflexivity; reflexivity.
  -
    apply Bool.not_true_is_false in Ec.
    destruct (Hfl Eq Ec) as (A1 & A10).
    rewrite Ec in Hms1.
    destruct (ifp_comLA ((waddr! (AddrAU.f_deflate + 0x208c)) : word) ltac:(apply ret_ok_even; reflexivity)
                R1 regs0 m1 m Y HDI HAF HFR HSPL HHP (KS1 2%bv SP ltac:(cregs_in))
                (conj A10 (conj A1 H176))
                (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_S.fp_preA_HI ds rc _ HY ltac:(lia) HPL))
      as (R4 & M4 & m1' & Hms4 & Hag4 & HDI4 & HAF4 & HFR4 & HSPL4 & HHP4 & Hfr4 & (O1 & O176)).
    exists R4, M4, m1'.
    unfold hcrc_update. rewrite Ec.
    split; [eapply mstepsF_trans; [exact Hms1 | exact Hms4]|].
    split; [exact Hag4|]. split; [exact HDI4|]. split; [exact HAF4|]. split; [exact HFR4|]. split; [exact HSPL4|].
    split; [exact O176|]. split; [exact HHP4|]. split; [exact HSI|].
    split; [apply (CREGS_keep R1 R4 _ KS1 Hfr4); reflexivity|].
    split; [rewrite (Hfr4 3%bv), (Hfr1 3%bv) by reflexivity; reflexivity|].
    rewrite (Hfr4 4%bv), (Hfr1 4%bv) by reflexivity; reflexivity.
Qed.

Lemma cm_loopA : forall n regs (regs0 : bvmap 5 word) m1 m Y beg l,
  DI m1 m Y -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> FCC m -> HEAP m -> CREG beg regs ->
  ds_gzhead Y = G -> gzh_comment gzh = Some l -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI ds Y beg -> PBL < 2 ^ 31 ->
  0 <= ds_gzindex Y <= Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.nul_lenA l) ->
  Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.nul_lenA l) - ds_gzindex Y < Z.of_nat n ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_deflate + 0x1fc8)) : word) m s6a_rom)
            (mkst R (str_res_pcC (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.str_loopm n gzh l Y beg)) M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] m1 m1' /\ DI m1' M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.str_res_stA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.str_loopm n gzh l Y beg))
    /\ AF M /\ FRMSD sp M regs0 /\ SPLD S p flush sp M /\ HEAP M
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4
    /\ match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.str_loopm n gzh l Y beg with
       | inl (s1, beg1) => FCC M /\ CREG beg1 R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI ds s1 beg1 /\ ds_gzhead s1 = G
       | inr _ => getr R 10 = zw 0 /\ getr R 2 = zw SP
       end.
Proof using AMEMCPY CRCZF HATOP HF HFRAME HGA HGS HGX HK96 HL HLIVE HROMI HWF TFBITS.
  induction n as [|n IH]; intros regs regs0 m1 m Y beg l HDI HAF HFR HSPL HFC HHP HN EG EC HSI HPL Hgz Hfu.
  { cbn [Z.of_nat] in Hfu. lia. }
  pose proof (wf_lbs _ HWF) as Wlbs.
  assert (CP : forall regs' m1' m' Y' beg', DI m1' m' Y' -> AF m' -> FRMSD sp m' regs0 -> SPLD S p flush sp m' ->
                 FCC m' -> HEAP m' -> CREG beg' regs' -> ds_gzhead Y' = G -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI ds Y' beg' ->
                 ds_pending Y' < PBL -> 0 <= ds_gzindex Y' <= Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.nul_lenA l) ->
                 Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.nul_lenA l) - ds_gzindex Y' < Z.of_nat (Datatypes.S n) ->
                 exists R M m1'',
                   mstepsF s6a_segs RNG (mkst regs' ((waddr! (AddrAU.f_deflate + 0x20a8)) : word) m' s6a_rom)
                           (mkst R (str_res_pcC (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.cp_resN gzh n l Y' beg')) M s6a_rom)
                   /\ agree_out [(SP, DEFL_FR6a)] m1' m1''
                   /\ DI m1'' M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.str_res_stA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.cp_resN gzh n l Y' beg'))
                   /\ AF M /\ FRMSD sp M regs0 /\ SPLD S p flush sp M /\ HEAP M
                   /\ getr R 3 = getr regs' 3 /\ getr R 4 = getr regs' 4
                   /\ match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.cp_resN gzh n l Y' beg' with
                      | inl (s1, beg1) => FCC M /\ CREG beg1 R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI ds s1 beg1 /\ ds_gzhead s1 = G
                      | inr _ => getr R 10 = zw 0 /\ getr R 2 = zw SP
                      end).
  { intros regs' m1' m' Y' beg' HDI' HAF' HFR' HSPL' HFC' HHP' HN' EG' HSI' Hlt Hgz' Hfu'.
    pose proof HSI' as (HY' & Hb' & Hp' & Hpbs' & Had' & Hby' & Hlen').
    pose proof (HFC' : SPLD176 S sp m') as H176'.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_8.cm_cpA ROM mem S p zp ds flush ra sp RNG K HA HF L G E N C gzh HGX HGA HGS regs' regs0 m1' m'
                Y' beg' l HDI' HAF' HFR' HSPL' H176' HN' EG' EC Hgz' ltac:(lia) ltac:(lia) ltac:(lia))
      as (R1 & M1 & Hms1 & HDI1 & HAF1 & HFR1 & HSPL1 & H1761 & HN1 & K31 & K41).
    hstep HHP' HDI' HDI1 HHP1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.gzi_put_gziN Y' (ds_gzindex Y' + 1) (buf_get l (ds_gzindex Y'))) as (EG2 & Gz2 & Pp2).
    assert (SI2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI ds (put_byte (set_gzindex Y' (ds_gzindex Y' + 1)) (buf_get l (ds_gzindex Y'))) beg')
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI_copy; [exact HSI' | lia]).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_8.cm_cp_pc in Hms1.
    destruct (Z.eq_dec (buf_get l (ds_gzindex Y')) 0) as [Z0|Z0].
    - rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.cp_resN_t gzh n l Y' beg' Z0). rewrite (proj2 (Z.eqb_eq _ _) Z0) in Hms1.
      exists R1, M1, m1'. cbn [str_res_pcC OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.str_res_stA].
      split; [exact Hms1|]. split; [apply agree_out_refl|]. split; [exact HDI1|]. split; [exact HAF1|].
      split; [exact HFR1|]. split; [exact HSPL1|]. split; [exact HHP1|]. split; [exact K31|]. split; [exact K41|].
      split; [exact H1761|]. split; [exact HN1|]. split; [exact SI2|]. rewrite EG2. exact EG'.
    - rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.cp_resN_f gzh n l Y' beg' Z0). rewrite (proj2 (Z.eqb_neq _ _) Z0) in Hms1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.buf_nz_ltN l (ds_gzindex Y') Hgz' Z0) as Hlt'.
      destruct (IH R1 regs0 m1' M1 _ beg' l HDI1 HAF1 HFR1 HSPL1 (H1761 : FCC M1) HHP1 HN1
                  ltac:(rewrite EG2; exact EG') EC SI2 HPL ltac:(rewrite Gz2; lia) ltac:(rewrite Gz2; lia))
        as (R2 & M2 & m1'' & Hms2 & Hag2 & HDI2 & HAF2 & HFR2 & HSPL2 & HHP2 & K32 & K42 & Hpost).
      exists R2, M2, m1''.
      split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact Hag2|]. split; [exact HDI2|].
      split; [exact HAF2|]. split; [exact HFR2|]. split; [exact HSPL2|]. split; [exact HHP2|].
      split; [rewrite K32; exact K31|]. split; [rewrite K42; exact K41|]. exact Hpost. }
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  destruct (Z.eq_dec (ds_pending Y) (ds_pending_buf_size Y)) as [Eq|Ne].
  2: {
       rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.str_loopm_roomN gzh n l Y beg Ne).
       pose proof (HFC : SPLD176 S sp m) as H176.
       destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_7.cm_hdA ROM mem S p zp ds flush ra sp RNG K HA HF L G E N C gzh HGX HGA HGS regs m1 m Y beg
                   HDI HAF HSPL H176 HN EG ltac:(lia) ltac:(lia) ltac:(lia) Had)
         as (R1 & Hms1 & Hne & _ & _ & Hfr1).
       unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_7.cm_hd_pc in Hms1. rewrite (proj2 (Z.eqb_neq _ _) Ne) in Hms1.
       destruct (CP R1 m1 m Y beg HDI HAF HFR HSPL HFC HHP (Hne Ne) EG HSI ltac:(lia) Hgz Hfu)
         as (R2 & M2 & m1' & Hms2 & Hag2 & HDI2 & HAF2 & HFR2 & HSPL2 & HHP2 & K32 & K42 & Hpost).
       exists R2, M2, m1'.
       split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact Hag2|]. split; [exact HDI2|].
       split; [exact HAF2|]. split; [exact HFR2|]. split; [exact HSPL2|]. split; [exact HHP2|].
       split; [rewrite K32; exact (Hfr1 3%bv eq_refl)|]. split; [rewrite K42; exact (Hfr1 4%bv eq_refl)|].
       exact Hpost. }
  destruct (cm_hfA regs regs0 m1 m Y beg HDI HAF HFR HSPL HFC HHP HN EG HSI HPL Eq)
    as (R1 & M1 & m1a & Hms1 & Hag1 & HDI1 & HAF1 & HFR1 & HSPL1 & HFC1 & HHP1 & SIu & KS1 & K31 & K41).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.hcrc_update_keepsN gzh Y beg) as (EGu & Gzu).
  pose proof SIu as (HYu & Hbu & Hpu & _).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.fp_counts (hcrc_update gzh Y beg) HYu ltac:(lia)) as (Fp & _).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.fp_keeps (hcrc_update gzh Y beg) HYu) as (_ & _ & Kg & Kz).
  pose proof (HFC1 : SPLD176 S sp M1) as H1761.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.cm_pfA ROM mem S p zp ds flush ra sp RNG K HA HF R1 regs0 m1a M1
              (flush_pending (hcrc_update gzh Y beg)) HDI1 HAF1 HFR1 HSPL1 H1761 KS1 ltac:(lia))
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & HFR2 & HSPL2 & H1762 & Hz & Hnz & K32 & K42).
  hstep HHP1 HDI1 HDI2 HHP2.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.cm_pf_pc in Hms2.
  destruct (Z.eq_dec (ds_pending (flush_pending (hcrc_update gzh Y beg))) 0) as [Z0|Z0].
  -
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.str_loopm_fl0N gzh n l Y beg Eq Z0).
    rewrite (proj2 (Z.eqb_eq _ _) Z0) in Hms2, HDI2, Hz.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI_flush0 ds _ beg SIu HPL Z0) as SIx.
    destruct (CP R2 m1a M2 (flush_pending (hcrc_update gzh Y beg)) 0 HDI2 HAF2 HFR2 HSPL2 (H1762 : FCC M2) HHP2
                (Hz eq_refl) ltac:(rewrite Kg, EGu; exact EG) SIx ltac:(lia) ltac:(rewrite Kz, Gzu; exact Hgz)
                ltac:(rewrite Kz, Gzu; lia))
      as (R3 & M3 & m1b & Hms3 & Hag3 & HDI3 & HAF3 & HFR3 & HSPL3 & HHP3 & K33 & K43 & Hpost).
    exists R3, M3, m1b.
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
    split; [eapply agree_out_trans; [exact Hag1 | exact Hag3]|]. split; [exact HDI3|].
    split; [exact HAF3|]. split; [exact HFR3|]. split; [exact HSPL3|]. split; [exact HHP3|].
    split; [rewrite K33, K32; exact K31|]. split; [rewrite K43, K42; exact K41|]. exact Hpost.
  -
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.str_loopm_flNN gzh n l Y beg Eq Z0).
    rewrite (proj2 (Z.eqb_neq _ _) Z0) in Hms2, HDI2, Hnz.
    exists R2, M2, m1a. cbn [str_res_pcC OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.str_res_stA].
    split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact Hag1|]. split; [exact HDI2|].
    split; [exact HAF2|]. split; [exact HFR2|]. split; [exact HSPL2|]. split; [exact HHP2|].
    split; [rewrite K32; exact K31|]. split; [rewrite K42; exact K41|]. exact (Hnz eq_refl).
Qed.

Lemma gzx_com_noneN : forall X, gzh_comment gzh = None -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.gzx_comment gzh X = (set_status X HCRC_STATE, false).
Proof using . intros X H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.gzx_comment. rewrite H. reflexivity. Qed.
Lemma gzx_com_someN : forall X l, gzh_comment gzh = Some l ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.gzx_comment gzh X =
  match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.str_loopm (Datatypes.S (length l)) gzh l X (ds_pending X) with
  | inl (s1, beg1) => (set_status (hcrc_update gzh s1 beg1) HCRC_STATE, false)
  | inr x => (x, true)
  end.
Proof using . intros X l H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.gzx_comment. rewrite H. reflexivity. Qed.
Lemma stg_com_eqN : forall X, ds_status X = COMMENT_STATE ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflChainA_M.stg_com gzh X =
  (let '(st0, b) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.gzx_comment gzh X in if b then (set_last_flush st0 (-1), Some Z_OK) else (st0, None)).
Proof using . intros X Hs. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflChainA_M.stg_com. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.gzx_comment_eq gzh X Hs). Qed.

Local Ltac weaken_out Hag :=
  let y := fresh "y" in let Hy := fresh "Hy" in
  eapply agree_out_weaken; [exact Hag | intros y [Hy|[]]; left; exact Hy].

Theorem st_comA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.dstg_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB D_COM
  (fun X => ds_status X = COMMENT_STATE /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPreA.P_COMA gzh ds X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflChainA_M.stg_com gzh)
  (fun _ => D_HCRC) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPreA.Q_COMA ds).
Proof using AMEMCPY CRCZF HATOP HF HFRAME HGA HGS HGX HGd HK96 HL HLIVE HROMI HWF TFBITS.
  intros regs regs0 m1 m X HDI (HAF & HFR & HSPL & H176 & HHP) HREG (Hst & (HSI & Hok & EG)).
  specialize (H176 eq_refl). rewrite HGd in EG.
  pose proof HSI as (HX & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ HWF) as Wlbs.
  assert (HPL : PBL < 2 ^ 31) by lia.
  rewrite (stg_com_eqN X Hst).
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.cm_entA ROM mem S p zp ds flush ra sp RNG K HA HF L G E N C gzh HGX HGA HGS regs regs0 m1 m X
              HDI HAF HFR HSPL H176 HREG EG ltac:(lia))
    as (R1 & M1 & m1a & Hms1 & Hag1 & HAF1 & HFR1 & HSPL1 & H1761 & Hno & Hso & K31 & K41).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.cm_ent_pc in Hms1.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_1.opt_caseN (gzh_comment gzh)) as [(l & EC)|EC].
  2: {
       rewrite EC in Hms1. destruct (Hno EC) as (Em1 & HDI1 & HR1). subst m1a.
       hstep HHP HDI HDI1 HHP1.
       rewrite (gzx_com_noneN X EC). cbn [fst snd].
       pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.set_status_keepsN X HCRC_STATE) as (Sg & _).
       exists R1, M1, m1.
       split; [exact Hms1|]. split; [weaken_out Hag1|]. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.KeepA6a.keep_reflA|]. split; [exact HDI1|].
       split; [exact K31|]. split; [exact K41|].
       split; [split; [exact HAF1|]; split; [exact HFR1|]; split; [exact HSPL1|];
               split; [intros _; exact H1761 | exact HHP1]|].
       split; [exact HR1|].
       unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPreA.Q_COMA. split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI_s; exact HSI | exact Sg]. }
  rewrite EC in Hms1. destruct (Hso ltac:(rewrite EC; discriminate)) as (HDI1 & HN1 & HagE & HgrE).
  pose proof (heap_frameN m M1 HHP HagE HgrE) as HHP1.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_T0.hstr_okx in Hok. rewrite EC in Hok. cbv beta iota in Hok. rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.nul_lenAN in Hok.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.nul_len_leN l) as Hnl.
  rewrite (gzx_com_someN X l EC).
  destruct (cm_loopA (Datatypes.S (length l)) R1 regs0 m1a M1 X (ds_pending X) l HDI1 HAF1 HFR1 HSPL1
              (H1761 : FCC M1) HHP1 HN1 EG EC HSI HPL Hok ltac:(lia))
    as (R2 & M2 & m1b & Hms2 & Hag2 & HDI2 & HAF2 & HFR2 & HSPL2 & HHP2 & K32 & K42 & Hpost).
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.sum_caseN (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.str_loopm (Datatypes.S (length l)) gzh l X (ds_pending X)))
    as [((s1 & beg1) & Er)|(x & Er)];
    rewrite Er in Hms2, HDI2, Hpost |- *; cbn [str_res_pcC OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.str_res_stA fst snd] in Hms2, HDI2 |- *.
  2: {
       exists R2, M2, m1b.
       split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
       split; [weaken_out (agree_out_trans _ _ _ _ Hag1 Hag2)|].
       split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.KeepA6a.keep_of_agreeA _ LB _ _ (agree_out_trans _ _ _ _ Hag1 Hag2))|]. split; [exact HDI2|].
       split; [rewrite K32; exact K31|]. split; [rewrite K42; exact K41|].
       destruct Hpost as (A10 & A2).
       split; [exact HAF2|]. split; [exact HFR2|]. split; [exact HHP2|]. split; [exact A2 | exact A10]. }
  destruct Hpost as (HFC2 & HN2 & SI1 & EG1).
  pose proof (HFC2 : SPLD176 S sp M2) as H1762.
  pose proof SI1 as (HY1 & Hb1 & Hp1 & Hpbs1 & Had1 & Hby1 & Hlen1).
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_A.cm_enA ROM mem S p zp ds flush ra sp RNG K HA HF L G E N C gzh HGX HGA HGS R2 regs0 m1b M2 s1 beg1
              HDI2 HAF2 HFR2 HSPL2 H1762 HN2 EG1 ltac:(lia) ltac:(lia) Had1)
    as (R3 & M3 & Hms3 & HAF3 & HFR3 & HSPL3 & H1763 & Hdc & Hcr & Hfr3).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_A.cm_en_pc in Hms3.
  pose proof (HN2 2%bv SP ltac:(creg_in)) as P2. pose proof (HN2 21%bv 2147450880 ltac:(creg_in)) as P21.
  pose proof (HN2 19%bv S ltac:(creg_in)) as P19. pose proof (HN2 8%bv (S + 40) ltac:(creg_in)) as P8.
  destruct (Bool.bool_dec (negb (gzh_hcrc gzh =? 0) && (beg1 <? ds_pending s1)) true) as [Ec|Ec].
  -
    rewrite Ec in Hms3. destruct (Hcr Ec) as (HDI3 & A1 & A10 & A11 & A12 & A18 & A9).
    hstep HHP2 HDI2 HDI3 HHP3.
    pose proof Ec as Ec2. apply andb_prop in Ec2 as (_ & Ec2). apply Z.ltb_lt in Ec2.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_4.call_crczN ROM mem S p zp ds flush ra sp RNG K HA HF HROMI ltac:(lia) CRCZF R3 m1b M3 s1 beg1
                ((waddr! (AddrAU.f_deflate + 0x224c)) : word) HDI3 HAF3 ltac:(apply ret_ok_even; reflexivity) A1
                ltac:(rewrite Hfr3 by reflexivity; exact P2) A10 A11 A12 ltac:(lia) ltac:(lia) Had1 Hby1)
      as (R4 & M4 & Hms4 & HDI4 & HAF4 & Hag4 & B10 & B2 & Hfr4 & Rcr).
    hstep HHP3 HDI3 HDI4 HHP4.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_E.frame_keepD ROM mem S p zp ds flush ra sp K HA M3 M4 _ regs0 Hag4
                ltac:(intros x Hx; cbn [in_franges] in Hx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.CRC_FR6A in Hx; lia) HFR3 HSPL3)
      as (HFR4 & HSPL4).
    pose proof (FCC_agree M3 M4 Hag4 (H1763 : FCC M3) : SPLD176 S sp M4) as H1764.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_6.cm_e2A ROM mem S p zp ds flush ra sp RNG K HA HF R4 regs0 m1b M4 s1 _ HDI4 HAF4 HFR4 HSPL4
                H1764 B2 ltac:(rewrite Hfr4, Hfr3 by reflexivity; exact P21)
                ltac:(rewrite Hfr4, Hfr3 by reflexivity; exact P19) ltac:(rewrite Hfr4, Hfr3 by reflexivity; exact P8)
                B10 ltac:(rewrite (Hfr4 18%bv) by reflexivity; exact A18)
                ltac:(rewrite (Hfr4 9%bv) by reflexivity; exact A9) ltac:(lia))
      as (R5 & M5 & Hms5 & HDI5 & HAF5 & HFR5 & HSPL5 & H1765 & HR5 & K35 & K45).
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.crc_pending_eqN in HDI5, HR5.
    hstep HHP4 HDI4 HDI5 HHP5.
    unfold hcrc_update. rewrite Ec.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.set_status_keepsN (crc_pending s1 beg1) HCRC_STATE) as (Sg & _).
    assert (EGc : ds_gzhead (crc_pending s1 beg1) = G)
      by (unfold crc_pending; rewrite DeflateSetters.gzhead_set_strm; exact EG1).
    exists R5, M5, m1b.
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|];
            eapply mstepsF_trans; [exact Hms3|]; eapply mstepsF_trans; [exact Hms4 | exact Hms5]|].
    split; [weaken_out (agree_out_trans _ _ _ _ Hag1 Hag2)|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.KeepA6a.keep_of_agreeA _ LB _ _ (agree_out_trans _ _ _ _ Hag1 Hag2))|]. split; [exact HDI5|].
    split; [rewrite K35, Hfr4, Hfr3, K32 by reflexivity; exact K31|].
    split; [rewrite K45, Hfr4, Hfr3, K42 by reflexivity; exact K41|].
    split; [split; [exact HAF5|]; split; [exact HFR5|]; split; [exact HSPL5|];
            split; [intros _; exact H1765 | exact HHP5]|].
    split; [exact HR5|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPreA.Q_COMA.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI_s; rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.crc_pending_eqN; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI_adler; [exact SI1 | lia]|].
    rewrite Sg, EGc. symmetry. exact EG.
  - apply Bool.not_true_is_false in Ec. rewrite Ec in Hms3.
    destruct (Hdc Ec) as (HDI3 & HR3).
    hstep HHP2 HDI2 HDI3 HHP3.
    unfold hcrc_update. rewrite Ec.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DnmA6a_5.set_status_keepsN s1 HCRC_STATE) as (Sg & _).
    exists R3, M3, m1b.
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
    split; [weaken_out (agree_out_trans _ _ _ _ Hag1 Hag2)|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.KeepA6a.keep_of_agreeA _ LB _ _ (agree_out_trans _ _ _ _ Hag1 Hag2))|]. split; [exact HDI3|].
    split; [rewrite Hfr3, K32 by reflexivity; exact K31|]. split; [rewrite Hfr3, K42 by reflexivity; exact K41|].
    split; [split; [exact HAF3|]; split; [exact HFR3|]; split; [exact HSPL3|];
            split; [intros _; exact H1763 | exact HHP3]|].
    split; [exact HR3|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPreA.Q_COMA.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.SI_s; exact SI1|].
    rewrite Sg, EG1. symmetry. exact EG.
Qed.

End Walk.
End FXG.

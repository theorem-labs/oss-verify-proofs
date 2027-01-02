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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflStored2 RefDeflStored3 RefDeflStored4 RefDeflStored5 ZChkAdl AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrStoredApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkStmtF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ReadBufB6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FlushPendF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_E. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_G.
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

Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs DStA6a_2.dsCB fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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
Local Abbreviation headA := (DStA6a_3.headA ROM mem S p zp ds flush ra sp RNG HA HF HPBS).
Local Abbreviation hstopA := (DStA6a_3.hstopA ds flush).
Local Abbreviation hlastA := (DStA6a_3.hlastA flush).
Local Abbreviation trip_frontA := (DStA6a_E.trip_frontA ROM mem S p zp ds flush ra sp RNG HA HF HPBS TFBITS AMEMCPY).
Local Abbreviation trip_backA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_F.trip_backA ROM mem S p zp ds flush ra sp RNG HA HF AMEMCPY HTABF RBR).
Local Abbreviation l0A := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_G.l0A ROM mem S p zp ds flush ra sp RNG HA).
Local Abbreviation SRA := (DStA6a_E.SRA mem S p zp ds sp).
Local Abbreviation stripA := DStA6a_G.stripA.
Local Abbreviation MINBM := (wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds))).

Definition lbA (X : deflate_state) : Prop :=
  0 <= ds_bi_valid X <= 16 /\ 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 /\ 0 <= cs_avail_in (ds_strm X) < 2 ^ 32
  /\ 0 <= ds_block_start X <= ds_strstart X /\ ds_strstart X < 2 ^ 31.

Definition trip_preA (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (last : Z) : Prop :=
  forall s3 s4 len',
  s3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.flush_pending (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored2.hdr4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_stored_block X None 0 last) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored2.slen X)) ->
  s4 = (if negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored2.sleft X =? 0) then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored2.awpost s3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored3.sL X) else s3) ->
  len' = (if negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored2.sleft X =? 0) then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored2.slen X - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored3.sL X else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored2.slen X) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.BINV PBL X /\ 4 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_stored_block X None 0 last) <= PBL
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FlushPendF6a.fp_preA ds (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored2.hdr4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_stored_block X None 0 last) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored2.slen X))
  /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored2.sleft X <> 0 -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored2.slen X /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start s3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored3.sL X <= 2 * ws
                      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflStored3.sL X <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s3) < 2 ^ 32 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_total_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s3) < 2 ^ 64)
  /\ (len' <> 0 ->
      0 < len' < 65536 /\ len' <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s4) < 2 ^ 32 /\ len' <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s4) < 2 ^ 32
      /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s4) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s4) + len' <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds))
      /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap s4 <= 2 /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap s4 = 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.AdlerModel.adler_canon (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s4))) /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s4) < 2 ^ 64
      /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_total_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s4) < 2 ^ 64 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_total_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s4) < 2 ^ 64
      /\ (forall j, 0 <= j < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds)) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds)) j < 256)).

Definition trip_pcA (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : word :=
  if hstopA X then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x708)) : word)
  else if hlastA X =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x174)) : word)
  else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x708)) : word).
Definition trip_stA (X : deflate_state) : deflate_state := if hstopA X then X else stripA X (hlastA X).

Lemma lc_st_neg : forall Y len lft,
  DStA6a_7.lc_st Y len lft = (if negb (lft =? 0) then awpost Y (DStA6a_7.lc_L len lft) else Y).
Proof using . intros Y len lft. unfold DStA6a_7.lc_st. destruct (lft =? 0); reflexivity. Qed.
Lemma lc_len_neg : forall len lft,
  DStA6a_7.lc_len len lft = (if negb (lft =? 0) then len - DStA6a_7.lc_L len lft else len).
Proof using . intros len lft. unfold DStA6a_7.lc_len. destruct (lft =? 0); reflexivity. Qed.
Lemma lcL_sL : forall X, DStA6a_7.lc_L (slen X) (sleft X) = sL X.
Proof using . intros X. reflexivity. Qed.

Lemma goA_cp : forall X,
  let Y := flush_pending (hdr4 (tr_stored_block X None 0 (hlastA X)) (slen X)) in
  trip_preA X (hlastA X) -> ds_strstart Y - ds_block_start Y = sleft X ->
  (ds_strstart Y - ds_block_start Y <> 0 ->
     0 < slen X /\ ds_block_start Y + DStA6a_7.lc_L (slen X) (ds_strstart Y - ds_block_start Y) <= 2 * ws
     /\ DStA6a_7.lc_L (slen X) (ds_strstart Y - ds_block_start Y) <= cs_avail_out (ds_strm Y) < 2 ^ 32
     /\ 0 <= cs_total_out (ds_strm Y) < 2 ^ 64)
  /\ (let s4 := DStA6a_7.lc_st Y (slen X) (ds_strstart Y - ds_block_start Y) in
      let len' := DStA6a_7.lc_len (slen X) (ds_strstart Y - ds_block_start Y) in
      len' <> 0 ->
      0 < len' < 65536 /\ len' <= cs_avail_in (ds_strm s4) < 2 ^ 32 /\ len' <= cs_avail_out (ds_strm s4) < 2 ^ 32
      /\ 0 <= cs_next_in (ds_strm s4) /\ cs_next_in (ds_strm s4) + len' <= arr_len (cs_input (ds_strm ds))
      /\ 0 <= ds_wrap s4 <= 2 /\ (ds_wrap s4 = 1 -> adler_canon (cs_adler (ds_strm s4))) /\ 0 <= cs_adler (ds_strm s4) < 2 ^ 64
      /\ 0 <= cs_total_in (ds_strm s4) < 2 ^ 64 /\ 0 <= cs_total_out (ds_strm s4) < 2 ^ 64
      /\ (forall j, 0 <= j < arr_len (cs_input (ds_strm ds)) -> 0 <= arr_get (cs_input (ds_strm ds)) j < 256)).
Proof using .
  intros X Y Hpre Elft.
  destruct (Hpre _ _ _ eq_refl eq_refl eq_refl) as (_ & _ & _ & Hcp & Hrd). fold Y in Hcp, Hrd.
  rewrite Elft, lcL_sL. split; [exact Hcp|].
  cbv zeta. rewrite lc_st_neg, lc_len_neg, lcL_sL. exact Hrd.
Qed.

Lemma trip_goA : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> SPLA m -> FRMSA m regs0 -> HREGSA regs -> SRA m1 X -> lbA X ->
  hstopA X = false -> trip_preA X (hlastA X) ->
  exists R M m1',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x174)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x170)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1' M (stripA X (hlastA X)) /\ AF M /\ SPLA M /\ FRMSA M regs0 /\ HREGSA R /\ SRA m1' (stripA X (hlastA X))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hlastA X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6A.K34A.K34A regs R.
Proof using AMEMCPY HA HF HPBS HTABF RBR TFBITS.
  intros regs regs0 m1 m X HDI HAF HSPL HFRM HRG HSR (Hbv & Hao & Hai & Hbs & Hss) EH Hpre.
  pose proof Hpre as Hpre'.
  destruct (Hpre _ _ _ eq_refl eq_refl eq_refl) as (HBI & Hroom & Hfp & _ & _).
  destruct (trip_frontA regs regs0 m1 m X HDI HAF HSPL HFRM HRG HSR Hbv Hao Hai Hbs Hss EH HBI Hroom Hfp)
    as (R1 & M1 & Hms1 & HDI1 & HAF1 & HSPL1 & HFRM1 & HRG1 & P22 & P23 & P21 & P27 & HSR1 & K1).
  set (Y := flush_pending (hdr4 (tr_stored_block X None 0 (hlastA X)) (slen X))) in *.
  destruct (DStA6a_G.Y_sleft X (hlastA X)) as (E1 & E2). fold Y in E1, E2.
  assert (Elft : ds_strstart Y - ds_block_start Y = sleft X) by (unfold sleft; lia).
  assert (Hsl : 0 <= sleft X) by (unfold sleft; lia).
  pose proof (hdrb_range X Hbv) as Hh.
  assert (Hgo : hdrb X <= cs_avail_out (ds_strm X)).
  { unfold DStA6a_3.hstopA in EH. apply Bool.orb_false_elim in EH. destruct EH as [EH _]. apply Z.ltb_ge in EH. lia. }
  pose proof (slen_range X Hsl ltac:(lia) Hgo) as (Rs0 & _).
  pose proof (sL1_range X Hsl ltac:(lia)) as (Rs1 & _).
  assert (Hsln : 0 <= slen X < 65536) by (unfold MAX_STORED in Rs1; lia).
  destruct (goA_cp X Hpre' Elft) as (Hcp & Hrd).
  destruct (trip_backA R1 regs0 m1 M1 Y (slen X) (ds_strstart Y - ds_block_start Y) HDI1 HAF1 HSPL1 HFRM1 HRG1 P21
              ltac:(rewrite Elft; exact P23) eq_refl HSR1 ltac:(lia) ltac:(lia) Hsln Hcp Hrd)
    as (R2 & M2 & m1b & Hms2 & HDI2 & HAF2 & HSPL2 & HFRM2 & TOP2 & HRG2 & HSR2 & B22 & K2).
  replace (DStA6a_F.back_st Y (slen X) (ds_strstart Y - ds_block_start Y)) with (stripA X (hlastA X)) in HDI2, HSR2
    by exact (DStA6a_G.strip_backA X (hlastA X) Elft).
  exists R2, M2, m1b. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
  split; [exact HDI2|]. split; [exact HAF2|]. split; [exact HSPL2|]. split; [exact HFRM2|]. split; [exact HRG2|].
  split; [exact HSR2|]. split; [rewrite B22; exact P22 | k34A_chain].
Qed.

Theorem trip_runA : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> SPLA m -> FRMSA m regs0 -> HREGSA regs -> SRA m1 X -> lbA X ->
  (hstopA X = false -> trip_preA X (hlastA X)) ->
  exists R M m1',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x174)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (trip_pcA X) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1' M (trip_stA X) /\ AF M /\ SPLA M /\ FRMSA M regs0 /\ HREGSA R /\ SRA m1' (trip_stA X)
    /\ (hstopA X = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1) /\ (hstopA X = false -> hlastA X <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6A.K34A.K34A regs R.
Proof using AMEMCPY HA HF HPBS HTABF RBR TFBITS.
  intros regs regs0 m1 m X HDI HAF HSPL HFRM HRG HSR Hlb Hpre.
  pose proof Hlb as (Hbv & Hao & Hai & Hbs & Hss).
  unfold trip_pcA, trip_stA.
  destruct (hstopA X) eqn:EH; cbv beta iota.
  - destruct (headA regs m1 m X HDI HAF HSPL HRG Hbv Hao Hai Hbs Hss)
      as (R1 & Hms1 & HRG1 & P27 & _ & Hfr1).
    unfold DStA6a_3.head_pc in Hms1. rewrite EH in Hms1. cbv beta iota in Hms1.
    exists R1, m, m1. split; [exact Hms1|]. split; [exact HDI|]. split; [exact HAF|]. split; [exact HSPL|].
    split; [exact HFRM|]. split; [exact HRG1|]. split; [exact HSR|].
    split; [intros _; exact P27|]. split; [intros Hc; discriminate Hc | k34A_chain].
  - destruct (trip_goA regs regs0 m1 m X HDI HAF HSPL HFRM HRG HSR Hlb EH (Hpre eq_refl))
      as (R2 & M2 & m1b & Hms2 & HDI2 & HAF2 & HSPL2 & HFRM2 & HRG2 & HSR2 & P22 & K2).
    destruct (l0A R2 m1b M2 _ (hlastA X) HDI2 HAF2 HSPL2 HRG2 P22 (DStA6a_E.hlastA_range flush X))
      as (R3 & Hms3 & HRG3 & D27 & Hfr3).
    unfold DStA6a_G.l0_pc in Hms3.
    exists R3, M2, m1b. split; [eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI2|]. split; [exact HAF2|]. split; [exact HSPL2|]. split; [exact HFRM2|]. split; [exact HRG3|].
    split; [exact HSR2|]. split; [intros Hc; discriminate Hc|]. split; [intros _; exact D27 | k34A_chain].
Qed.

Lemma MINBA_M : (if ds_pending_buf_size ds - 5 <? ds_w_size ds then ds_pending_buf_size ds - 5 else ds_w_size ds) = MINBM.
Proof using HPBS HWF.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF). unfold MIN. rewrite wrap32_mod.
  destruct (Z.ltb_spec (ds_pending_buf_size ds - 5) (ds_w_size ds)), (Z.ltb_spec (ds_w_size ds) (ds_pending_buf_size ds - 5));
    rewrite Z.mod_small by lia; lia.
Qed.

Lemma hbrk_modelA : forall X, DStA6a_3.hbrkA ds flush X = (if flush =? 4 then sbrkB MINBM X else sbrk flush MINBM X).
Proof using . reflexivity. Qed.

Lemma hlast_modelA : forall X, DStA6a_3.hlastA flush X = (if flush =? 4 then slast X else 0).
Proof using . reflexivity. Qed.

Lemma body_eq_hA : forall X,
  0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 32 ->
  deflate_stored_body X flush MINBM = if hstopA X then (X, 0, true) else (stripA X (hlastA X), hlastA X, false).
Proof using .
  intros X Hbs Hss. unfold DStA6a_3.hstopA.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (hdrb X)) as [T|T]; cbn [orb].
  - apply body_brkA. exact T.
  - rewrite hbrk_modelA, hlast_modelA. destruct (Z.eqb_spec flush 4) as [F4|F4].
    + assert (E : deflate_stored_body X flush MINBM = deflate_stored_body X Z_FINISH MINBM) by (rewrite F4; reflexivity).
      rewrite E, (body_eqB MINBM X Hbs Hss ltac:(lia)). destruct (sbrkB MINBM X); reflexivity.
    + rewrite (body_eqA flush MINBM X ltac:(unfold Z_FINISH; exact F4) Hbs Hss ltac:(lia)).
      destruct (sbrk flush MINBM X); reflexivity.
Qed.

Fixpoint lpreA (n : nat) (X : deflate_state) : Prop :=
  lbA X /\
  match n with
  | O => hstopA X = true
  | Datatypes.S f => hstopA X = false -> trip_preA X (hlastA X) /\ (hlastA X = 0 -> lpreA f (stripA X (hlastA X)))
  end.

Theorem loop_runA : forall n regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> SPLA m -> FRMSA m regs0 -> HREGSA regs -> SRA m1 X -> lpreA n X ->
  exists R M m1',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x174)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x708)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1' M (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.deflate_stored_loop n X flush MINBM)) /\ AF M /\ SPLA M /\ FRMSA M regs0 /\ HREGSA R
    /\ SRA m1' (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.deflate_stored_loop n X flush MINBM))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.deflate_stored_loop n X flush MINBM) =? 0 then 1 else 0) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6A.K34A.K34A regs R.
Proof using AMEMCPY HA HF HPBS HTABF RBR TFBITS.
  induction n as [|f IH]; intros regs regs0 m1 m X HDI HAF HSPL HFRM HRG HSR HLp.
  - destruct HLp as (Hlb & Hst).
    destruct (trip_runA regs regs0 m1 m X HDI HAF HSPL HFRM HRG HSR Hlb ltac:(intros Hc; rewrite Hst in Hc; discriminate Hc))
      as (R & M & m1' & Hms & HDI' & HAF' & HSPL' & HFRM' & HRG' & HSR' & Hstop & _ & K').
    unfold trip_pcA, trip_stA in Hms, HDI', HSR'. rewrite Hst in Hms, HDI', HSR'. cbv beta iota in Hms, HDI', HSR'.
    exists R, M, m1'. cbn [deflate_stored_loop fst snd].
    split; [exact Hms|]. split; [exact HDI'|]. split; [exact HAF'|]. split; [exact HSPL'|]. split; [exact HFRM'|].
    split; [exact HRG'|]. split; [exact HSR'|]. split; [exact (Hstop Hst) | exact K'].
  - destruct HLp as (Hlb & Hnext). pose proof Hlb as (Hbv & Hao & Hai & Hbs & Hss).
    cbn [deflate_stored_loop]. rewrite (body_eq_hA X Hbs ltac:(lia)).
    destruct (trip_runA regs regs0 m1 m X HDI HAF HSPL HFRM HRG HSR Hlb ltac:(intros Hc; exact (proj1 (Hnext Hc))))
      as (R & M & m1' & Hms & HDI' & HAF' & HSPL' & HFRM' & HRG' & HSR' & Hstop & Hlast & K').
    unfold trip_pcA, trip_stA in Hms, HDI', HSR'.
    destruct (hstopA X) eqn:EH.
    + cbv beta iota in Hms, HDI', HSR'.
      exists R, M, m1'. cbn [fst snd].
      split; [exact Hms|]. split; [exact HDI'|]. split; [exact HAF'|]. split; [exact HSPL'|]. split; [exact HFRM'|].
      split; [exact HRG'|]. split; [exact HSR'|]. split; [exact (Hstop eq_refl) | exact K'].
    + destruct (Hnext eq_refl) as (_ & Hrec).
      cbn [fst snd]. destruct (hlastA X =? 0) eqn:EL; cbv beta iota in Hms, HDI', HSR'; cbn [fst snd].
      * destruct (IH R regs0 m1' M (stripA X (hlastA X)) HDI' HAF' HSPL' HFRM' HRG' HSR' (Hrec (proj1 (Z.eqb_eq _ _) EL)))
          as (R2 & M2 & m1'' & Hms2 & HDI2 & HAF2 & HSPL2 & HFRM2 & HRG2 & HSR2 & B27 & K2).
        exists R2, M2, m1''. split; [eapply mstepsF_trans; [exact Hms | exact Hms2]|].
        split; [exact HDI2|]. split; [exact HAF2|]. split; [exact HSPL2|]. split; [exact HFRM2|].
        split; [exact HRG2|]. split; [exact HSR2|]. split; [exact B27 | k34A_chain].
      * exists R, M, m1'.
        split; [exact Hms|]. split; [exact HDI'|]. split; [exact HAF'|]. split; [exact HSPL'|]. split; [exact HFRM'|].
        split; [exact HRG'|]. split; [exact HSR'|].
        split; [rewrite EL; exact (Hlast eq_refl (proj1 (Z.eqb_neq _ _) EL)) | exact K'].
Qed.
End Walk.
End FXG.

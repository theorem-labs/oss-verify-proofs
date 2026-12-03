(* The second helper module of DStA6a_U. fc2A_b1 .. fc2A_b7 are the seven cases of DStA6a_U.fc2A (the tests from
   deflate_stored+0xdbc: left >= min_block, flush == 0, left == 0 && flush != 4, avail_in != 0), each with fc2A's
   statement word for word plus the case's premises; DStA6a_U proves fc2A from them. The head (Requires, Section preamble,
   small lemmas, Ltacs, the open-assert block), the Definitions m6_hA, FLEFTA, FCONDA and the fc2 Definitions, lemma and
   Ltacs are DStA6a_U's, word for word. *)
(* zlib 1.4 walk (frame 320, DStA6a_1's 1.4 SPLA / HREGSA) *)
(* walked on the both image (frame 240, HREGF): f0A +0xd08 -> +0xd38, fbA -> +0xd80, fc1A -> +0xdbc, fc2A -> +0xe2c / +0xf24, fdA -> _tr_stored_block (ret +0xec4). *)
(* (ASan deflate kit, footprint form): deflate_stored on the dsl ASan image, the fin's walks before the stored block: high_water (+0xf8c -> +0xfbc, f0A), have = MIN(pending_buf_size - ((bi_valid + 42) >> 3), MAX_STORED) and min_block (+0xfbc -> +0x102c, fbA), the block test (+0x102c -> +0x10a4 or the epilogue +0x1268 with a0 = 0, fcA), and len / last into the _tr_stored_block call (+0x10a4 -> _tr_stored_block, ret +0x1114, fdA); deflate_stored_fin through names (FIN2A). U: DeflStored6u_7 / _9. Kit: DStA6a_1's. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require L1SymSplitE1.   (* open-assert closers, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (* keep_arith (prune_arith_ctx), no lia override *)
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_I. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_K. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_O. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_P.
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

(** * The footprint facts as the walk's accesses meet them *)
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

(* keep only the Z-arithmetic facts before a whole-context div_mod_to_equations / lia; the port's
   tactic stays the fallback *)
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

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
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
            (* shadow-address divisions first, over the Z-arithmetic context *)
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

(* the disjunctive facts hidden while symexF
   runs (unhidden right after) *)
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

(* DeflKit6a.DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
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
Local Abbreviation HREGSA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_1.HREGSA S sp).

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
  try change (2 ^ 3) with 8 in *; rewrite ?szw_subA; repeat (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64 by lia);
  repeat match goal with |- context [(?a - ?b) mod 2 ^ 32] => rewrite (Z.mod_small (a - b) (2 ^ 32)) by lia end;
  repeat match goal with |- context [?a <? 2 ^ 31] => destruct (Z.ltb_spec a (2 ^ 31)) end; lia.

(* a register-only run's end: the registers it keeps (HREGSA), the values it sets, its frame *)
Local Ltac blk_fin1 :=
  cbn beta iota;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [unfold DStA6a_1.HREGSA; repeat split; reg1 HR Hfr|];
    repeat (split; [first [reg1 HR Hfr | match goal with |- ?g => idtac "REGFAIL" g end; fail] |]);
    first [fr_weak Hfr | match goal with |- ?g => idtac "FRFAIL" g end; fail]
  end.


(* both: the fin's stops: have (+0xd38), the block test (+0xd80), min_block's join (+0xdbc),
   len (+0xe2c), _tr_stored_block's return (+0xec4), flush_pending's return (+0xf00), the epilogue (+0xf24), and the
   callees *)
Definition dsCAu : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xd38)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xd80));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xdbc)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xe2c));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xec4)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xf00));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xf24));
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_stored_block; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_bits; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_read_buf;
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending] [].

Local Ltac run_genu pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dsCAu in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fp_hide; symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  try fp_unhide;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* the open-assert block of the placed ASan InitBlk6a, word for word *)
(* the OPEN-ASSERT split for E1/SymEx2F's symexF,
   as Lib/L1SymSplitE1 does it for SymEx2Tac's symex. symexF_open = SymEx2F.symexF WORD FOR WORD with
   its six side-condition asserts LEFT OPEN as goals 1-6 (scs, pins, vb, fb, rg, acc) and the main branch (symexF_sound,
   R HR Hfr Hms) finished in the same sentence. Asserts 1-5 are SymEx2's scs_denot / pins_ok / vb_goals / fb_goals /
   rg_goals, so L1SymSplitE1's l1sx_ob_* (= symexF's branch tactics word for word) close them; obF_acc = symexF's acc
   branch word for word. run_open = this text's run with symexF_open; scm = the match run puts after symexF, applied to
   each assert's leftover goals in the same context symexF would. *)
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
Local Ltac run_open_genu pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dsCAu in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.

Local Ltac u_norm := rewrite ?DStA6a_I.szw_m64l, ?DStA6a_I.szw_m64r, ?DStA6a_I.szw_szl, ?DStA6a_I.szw_szr, ?DStA6a_I.szw64_m32.

Local Ltac shd_close :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?lo \/ ?hi <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with H1 : amem_rng ?a ?n, H2 : amem_rng ?b ?k |- _ =>
                apply (DStA6a_I.shadow_apart_amemI a n b k x lo hi H1 H2); clear_aparts; unfold zsl_SIZE, ds6_SIZE, dsl_SIZE; lia
              end
            | match goal with H1 : amem_rng ?a ?n |- _ =>
                apply (DStA6a_I.shadow_apart_amemI a n a n x lo hi H1 H1); clear_aparts; unfold zsl_SIZE, ds6_SIZE, dsl_SIZE; lia
              end ]
  end.
Local Ltac open_amem :=
  let AS1 := fresh "AS1" in let AS6 := fresh "AS6" in
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & _ & AS6 & _).

Local Ltac m_side :=
  try u_norm;
  first [ repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | rewrite !Z.mod_small by lia; lia
        | change (2 ^ 3) with 8; rewrite ?Z.mod_small by lia; lia
        | u64_side ].

(* ubsan's signed-overflow test on a 64-bit add / sub: the two 0 / 1 flags agree *)
Local Ltac ovf_side :=
  lazymatch goal with
  | |- (if _ <? _ then 1 else 0) = (if _ <? _ then 1 else 0) =>
      rewrite ?(szwrap_small 64) by lia;
      repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
      first [reflexivity | exfalso; lia]
  end.

Local Ltac regM HR Hfr :=
  first [ reg1 HR Hfr
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; try u_norm;
            first [ f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | f_equal; rewrite ?Z.mod_small by lia; lia
                  | f_equal; rewrite ?Z.mod_small by lia; repeat (rewrite (szwrap_small 32) by lia);
                    rewrite ?Z.mod_small by lia; lia
                  | f_equal; change (2 ^ 3) with 8; rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity] ] end ].

(* a register whose value is a 0 / 1 test of two known Z's *)
Local Ltac reg_bit HR :=
  lazymatch goal with |- getr ?R ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A; try u_norm; f_equal;
    repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
    first [reflexivity | exfalso; repeat (rewrite (szwrap_small 32) in * by lia); rewrite ?Z.mod_small in * by lia; lia]
  end.

Local Ltac kref := match goal with |- ?a = _ => exact_no_check (eq_refl a) end.

Local Abbreviation HREGF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_P.HREGF S sp).

(* the fin's registers (HREGF) as the facts open_m reads *)
Local Ltac f_open HDI HAF HSPL HRF regs :=
  let P8 := fresh "P8" in let P24 := fresh "P24" in let P18 := fresh "P18" in let P9 := fresh "P9" in
  let P20 := fresh "P20" in let P26 := fresh "P26" in let P2 := fresh "P2" in let P21 := fresh "P21" in
  let P22 := fresh "P22" in let P19 := fresh "P19" in
  pose proof HRF as (P8 & P24 & P18 & P9 & P20 & P26 & P2 & P21 & P22 & P19);
  let HRG0 := fresh "HRG0" in
  assert (HRG0 : getr regs 8 = zw S /\ getr regs 24 = zw 2147450880 /\ getr regs 18 = zw (S / 2 ^ 3 + 2147450880)
                 /\ getr regs 9 = zw (S + 152) /\ getr regs 20 = zw ((S + 152) / 2 ^ 3 + 2147450880)
                 /\ getr regs 22 = zw (S + 5952) /\ getr regs 26 = zw (S + 40)
                 /\ getr regs 19 = zw ((S + 5952) / 2 ^ 3 + 2147450880) /\ getr regs 2 = zw SP)
    by (split; [exact P8|]; split; [exact P24|]; split; [exact P18|]; split; [exact P9|]; split; [exact P20|];
        split; [exact P22|]; split; [exact P26|]; split; [exact P19 | exact P2]);
  open_m HDI HAF HSPL HRG0.

Local Ltac f_fin tag :=
  clear_aparts;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    first [ solve [ exists R; split; [exact Hms|];
                    split; [unfold DStA6a_P.HREGF; repeat split; regM HR Hfr|];
                    repeat (split; [first [regM HR Hfr | reg_bit HR]|]); fr_weak Hfr ]
          | match goal with H : mstepsF _ _ _ ?g |- _ => idtac "FIN-U-MS" tag g end;
            match goal with |- ?g => idtac "FIN-U" tag g end; fail ]
  end.

(* the Definitions fc2A's statement and its cases name, as in DStA6a_U *)
Definition m6_hA (s : deflate_state) : Z := MIN (ds_pending_buf_size s - Z.shiftr (ds_bi_valid s + 42) 3) MAX_STORED.
Definition FLEFTA (s : deflate_state) : Z := wrap32 (ds_strstart s - ds_block_start s).
Definition FCONDA (s : deflate_state) : bool :=
  (MIN (m6_hA s) (ds_w_size s) <=? FLEFTA s)
  || ((negb (FLEFTA s =? 0) || (flush =? 4)) && negb (flush =? 0) && (cs_avail_in (ds_strm s) =? 0) && (FLEFTA s <=? m6_hA s)).

(** * +0xdbc (both): left >= min_block ? +0xe2c (the block, `+0xdc0 bgeu`) : flush == 0 ? return need_more
    (`+0xdc8 beqz a7`) : (left == 0 && flush != 4) ? return need_more (`+0xde0`) : avail_in != 0 ? return need_more
    (`+0xe18`, with ubsan's null / alignment tests on strm) : have < left ? return need_more (`+0xe28`) : +0xe2c.
    The returns reach the epilogue +0xf24 with a0 = 0 *)
Definition fc_pc (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : word :=
  if FCONDA X then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xe2c)) : word) else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xf24)) : word).

(* FCONDA by the code's order of tests (a small context: no memory facts) *)
Lemma fcond_spec : forall X,
  0 <= FLEFTA X -> MIN (m6_hA X) (ds_w_size X) <= m6_hA X ->
  FCONDA X = if MIN (m6_hA X) (ds_w_size X) <=? FLEFTA X then true
             else if flush =? 0 then false
             else if (FLEFTA X =? 0) && negb (flush =? 4) then false
             else (cs_avail_in (ds_strm X) =? 0).
Proof using .
  intros X H0 H1. unfold FCONDA.
  destruct (Z.leb_spec (MIN (m6_hA X) (ds_w_size X)) (FLEFTA X)); destruct (Z.eqb_spec flush 0);
  destruct (Z.eqb_spec (FLEFTA X) 0); destruct (Z.eqb_spec flush 4); destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0);
  destruct (Z.leb_spec (FLEFTA X) (m6_hA X)); cbn [orb andb negb]; first [reflexivity | exfalso; lia].
Qed.

(* the test at +0xde0: (flush != 4) & (left == 0), from a7 - 4 and a seqz *)
Local Ltac land_side :=
  lazymatch goal with
  | |- context [Z.land (if 0 <? ?v then 1 else 0) (if ?a <? 1 then 1 else 0)] =>
      let E1 := fresh "E1" in
      assert (E1 : (0 <? v) = negb (flush =? 4))
        by (let E := fresh "E" in
            assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia;
            destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity);
      rewrite E1;
      destruct (Z.ltb_spec a 1); destruct (Z.eqb_spec flush 4); cbn;
      first [reflexivity | discriminate | lia | exfalso; lia]
  end.

Local Ltac fc2_run X dirs rds :=
  run_genu (DStA6a_O.PHQ ++ [(10, EVar 36%nat); (11, EVar 37%nat); (13, EVar 38%nat); (17, EVar 34%nat)]) 40%nat dirs rds
    [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 32)]
    [MIN (m6_hA X) (ds_w_size X); m6_hA X; FLEFTA X; cs_avail_in (ds_strm X)];
  try solve [spill_rd]; try solve [shd_close]; try solve [land_side]; try solve [m_side].
Local Ltac fc2_run_open X dirs rds :=
  run_open_genu (DStA6a_O.PHQ ++ [(10, EVar 36%nat); (11, EVar 37%nat); (13, EVar 38%nat); (17, EVar 34%nat)]) 40%nat dirs rds
    [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 32)]
    [MIN (m6_hA X) (ds_w_size X); m6_hA X; FLEFTA X; cs_avail_in (ds_strm X)].

(* FCONDA X in one case of fc2A: fcond_spec, then the case's facts *)
Local Ltac fc_bool X Hl Hmb :=
  rewrite (fcond_spec X (proj1 Hl) (proj2 Hmb));
  repeat first
    [ match goal with H : ?a <= ?b |- context [?a <=? ?b] => rewrite (proj2 (Z.leb_le a b) H) end
    | match goal with H : ?b < ?a |- context [?a <=? ?b] => rewrite (proj2 (Z.leb_gt a b) H) end
    | match goal with H : ?a = ?b |- context [?a =? ?b] => rewrite (proj2 (Z.eqb_eq a b) H) end
    | match goal with H : ?a <> ?b |- context [?a =? ?b] => rewrite (proj2 (Z.eqb_neq a b) H) end ];
  cbn [negb andb orb]; reflexivity.

Local Ltac fc_fin tag :=
  clear_aparts;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    first [ solve [ exists R; split; [exact Hms|];
                    split; [unfold DStA6a_P.HREGF; repeat split; regM HR Hfr|];
                    split; [first [intros Hx; discriminate Hx | intros _; repeat split; regM HR Hfr]|];
                    split; [first [intros Hx; discriminate Hx | intros _; regM HR Hfr]|]; fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-FC" tag g end;
            let t := type of HR in idtac "HRVAL" tag t; fail ]
  end.

(* a leaf of the case split, as its own lemma (a short Qed) *)
Lemma fc2A_b1 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGF regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (m6_hA X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X)
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
  0 <= FLEFTA X < 2 ^ 31 -> 1 <= m6_hA X <= 65535 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X) <= FLEFTA X ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xdbc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fc_pc X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGF R
    /\ (FCONDA X = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush)
    /\ (FCONDA X = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 14; 15; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.
  intros regs m1 m X HDI HAF HSPL HRF P10 P11 P13 P17 Hl Hh Hai Hws GA_p.
  assert (Hmb : 0 <= MIN (m6_hA X) (ds_w_size X) <= m6_hA X).
  { unfold MIN. destruct (Z.ltb_spec (ds_w_size X) (m6_hA X)) as [T|T]; split; lia. }
  f_open HDI HAF HSPL HRF regs.
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (destruct A1; lia).
  assert (BT : 0 <= strm /\ strm + 112 <= 2 ^ 47) by (destruct A6; lia).
  clear A0 A1 A5 A6 A06 A16. open_amem.
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8. unfold cell in C0, C8.
  unfold fc_pc.
  pose proof GA_p as GA. clear GA_p.
    assert (Hc : FCONDA X = true) by fc_bool X Hl Hmb.
    rewrite Hc. cbv beta iota.
    fc2_run_open X [true] (@nil (option expr)).
    (* the six open asserts, one sentence each *)
    6: (fp_hide; obF_acc; try fp_unhide; scm).
    5: (fp_hide; L1SymSplitE1.l1sx_ob_sok; try fp_unhide; scm).
    4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
    3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
    2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
    (* sc: 1 goals, in goal ranges *)
    1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
    1: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    all: try solve [spill_rd]; try solve [shd_close]; try solve [land_side]; try solve [m_side].
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FC2A" g; fail end.
    fc_fin 1.
Qed.

(* a leaf of the case split, as its own lemma (a short Qed) *)
Lemma fc2A_b2 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGF regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (m6_hA X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X)
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
  0 <= FLEFTA X < 2 ^ 31 -> 1 <= m6_hA X <= 65535 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X < 2 ^ 31 ->
  FLEFTA X < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X) ->
  flush = 0 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xdbc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fc_pc X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGF R
    /\ (FCONDA X = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush)
    /\ (FCONDA X = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 14; 15; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.
  intros regs m1 m X HDI HAF HSPL HRF P10 P11 P13 P17 Hl Hh Hai Hws GA_p FZ_p.
  assert (Hmb : 0 <= MIN (m6_hA X) (ds_w_size X) <= m6_hA X).
  { unfold MIN. destruct (Z.ltb_spec (ds_w_size X) (m6_hA X)) as [T|T]; split; lia. }
  f_open HDI HAF HSPL HRF regs.
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (destruct A1; lia).
  assert (BT : 0 <= strm /\ strm + 112 <= 2 ^ 47) by (destruct A6; lia).
  clear A0 A1 A5 A6 A06 A16. open_amem.
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8. unfold cell in C0, C8.
  unfold fc_pc.
  pose proof GA_p as GA. clear GA_p.
  pose proof FZ_p as FZ. clear FZ_p.
      assert (Hc : FCONDA X = false) by fc_bool X Hl Hmb.
      rewrite Hc. cbv beta iota.
      fc2_run_open X [false; true] (@nil (option expr)).
      (* the six open asserts, one sentence each *)
      6: (fp_hide; obF_acc; try fp_unhide; scm).
      5: (fp_hide; L1SymSplitE1.l1sx_ob_sok; try fp_unhide; scm).
      4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
      3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
      2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
      (* sc: 2 goals, in goal ranges *)
      1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
      1-2: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      all: try solve [spill_rd]; try solve [shd_close]; try solve [land_side]; try solve [m_side].
      all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FC2B" g; fail end.
      fc_fin 2.
Qed.

(* a leaf of the case split, as its own lemma (a short Qed) *)
Lemma fc2A_b3 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGF regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (m6_hA X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X)
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
  0 <= FLEFTA X < 2 ^ 31 -> 1 <= m6_hA X <= 65535 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X < 2 ^ 31 ->
  FLEFTA X < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X) ->
  flush <> 0 ->
  FLEFTA X = 0 ->
  flush = 4 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) = 0 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xdbc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fc_pc X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGF R
    /\ (FCONDA X = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush)
    /\ (FCONDA X = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 14; 15; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.
  intros regs m1 m X HDI HAF HSPL HRF P10 P11 P13 P17 Hl Hh Hai Hws GA_p FZ_p LZ_p FF_p AZ_p.
  assert (Hmb : 0 <= MIN (m6_hA X) (ds_w_size X) <= m6_hA X).
  { unfold MIN. destruct (Z.ltb_spec (ds_w_size X) (m6_hA X)) as [T|T]; split; lia. }
  f_open HDI HAF HSPL HRF regs.
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (destruct A1; lia).
  assert (BT : 0 <= strm /\ strm + 112 <= 2 ^ 47) by (destruct A6; lia).
  clear A0 A1 A5 A6 A06 A16. open_amem.
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8. unfold cell in C0, C8.
  unfold fc_pc.
  pose proof GA_p as GA. clear GA_p.
  pose proof FZ_p as FZ. clear FZ_p.
  pose proof LZ_p as LZ. clear LZ_p.
  pose proof FF_p as FF. clear FF_p.
  pose proof AZ_p as AZ. clear AZ_p.
          assert (Hc : FCONDA X = true) by fc_bool X Hl Hmb.
           rewrite Hc. cbv beta iota.
           fc2_run_open X [false; false; false; false; false; false; false; false; false]
             [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 34%nat)].
           (* the six open asserts, one sentence each *)
           6: (fp_hide; obF_acc; try fp_unhide; scm).
           5: (fp_hide; L1SymSplitE1.l1sx_ob_sok; try fp_unhide; scm).
           4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
           3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
           2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
           (* sc: 14 goals, in goal ranges *)
           1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
           12-14: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
           1-11: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
           all: try solve [spill_rd]; try solve [shd_close]; try solve [land_side]; try solve [m_side].
           all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FC2C" g; fail end.
           fc_fin 3.
Qed.

(* a leaf of the case split, as its own lemma (a short Qed) *)
Lemma fc2A_b4 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGF regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (m6_hA X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X)
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
  0 <= FLEFTA X < 2 ^ 31 -> 1 <= m6_hA X <= 65535 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X < 2 ^ 31 ->
  FLEFTA X < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X) ->
  flush <> 0 ->
  FLEFTA X = 0 ->
  flush = 4 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) <> 0 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xdbc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fc_pc X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGF R
    /\ (FCONDA X = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush)
    /\ (FCONDA X = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 14; 15; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.
  intros regs m1 m X HDI HAF HSPL HRF P10 P11 P13 P17 Hl Hh Hai Hws GA_p FZ_p LZ_p FF_p AZ_p.
  assert (Hmb : 0 <= MIN (m6_hA X) (ds_w_size X) <= m6_hA X).
  { unfold MIN. destruct (Z.ltb_spec (ds_w_size X) (m6_hA X)) as [T|T]; split; lia. }
  f_open HDI HAF HSPL HRF regs.
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (destruct A1; lia).
  assert (BT : 0 <= strm /\ strm + 112 <= 2 ^ 47) by (destruct A6; lia).
  clear A0 A1 A5 A6 A06 A16. open_amem.
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8. unfold cell in C0, C8.
  unfold fc_pc.
  pose proof GA_p as GA. clear GA_p.
  pose proof FZ_p as FZ. clear FZ_p.
  pose proof LZ_p as LZ. clear LZ_p.
  pose proof FF_p as FF. clear FF_p.
  pose proof AZ_p as AZ. clear AZ_p.
          assert (Hc : FCONDA X = false) by fc_bool X Hl Hmb.
           rewrite Hc. cbv beta iota.
           fc2_run_open X [false; false; false; false; false; false; false; true]
             [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 39%nat)].
           (* the six open asserts, one sentence each *)
           6: (fp_hide; obF_acc; try fp_unhide; scm).
           5: (fp_hide; L1SymSplitE1.l1sx_ob_sok; try fp_unhide; scm).
           4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
           3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
           2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
           (* sc: 12 goals, in goal ranges *)
           1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
           12: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
           1-11: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
           all: try solve [spill_rd]; try solve [shd_close]; try solve [land_side]; try solve [m_side].
           all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FC2D" g; fail end.
           fc_fin 4.
Qed.

(* a leaf of the case split, as its own lemma (a short Qed) *)
Lemma fc2A_b5 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGF regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (m6_hA X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X)
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
  0 <= FLEFTA X < 2 ^ 31 -> 1 <= m6_hA X <= 65535 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X < 2 ^ 31 ->
  FLEFTA X < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X) ->
  flush <> 0 ->
  FLEFTA X = 0 ->
  flush <> 4 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xdbc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fc_pc X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGF R
    /\ (FCONDA X = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush)
    /\ (FCONDA X = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 14; 15; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.
  intros regs m1 m X HDI HAF HSPL HRF P10 P11 P13 P17 Hl Hh Hai Hws GA_p FZ_p LZ_p FF_p.
  assert (Hmb : 0 <= MIN (m6_hA X) (ds_w_size X) <= m6_hA X).
  { unfold MIN. destruct (Z.ltb_spec (ds_w_size X) (m6_hA X)) as [T|T]; split; lia. }
  f_open HDI HAF HSPL HRF regs.
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (destruct A1; lia).
  assert (BT : 0 <= strm /\ strm + 112 <= 2 ^ 47) by (destruct A6; lia).
  clear A0 A1 A5 A6 A06 A16. open_amem.
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8. unfold cell in C0, C8.
  unfold fc_pc.
  pose proof GA_p as GA. clear GA_p.
  pose proof FZ_p as FZ. clear FZ_p.
  pose proof LZ_p as LZ. clear LZ_p.
  pose proof FF_p as FF. clear FF_p.
        (* left == 0, flush != 4: return *)
        assert (Hc : FCONDA X = false) by fc_bool X Hl Hmb.
        rewrite Hc. cbv beta iota.
        fc2_run_open X [false; false; true] (@nil (option expr)).
        (* the six open asserts, one sentence each *)
        6: (fp_hide; obF_acc; try fp_unhide; scm).
        5: (fp_hide; L1SymSplitE1.l1sx_ob_sok; try fp_unhide; scm).
        4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
        3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
        2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
        (* sc: 3 goals, in goal ranges *)
        1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
        1-3: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
        all: try solve [spill_rd]; try solve [shd_close]; try solve [land_side]; try solve [m_side].
        all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FC2E" g; fail end.
        fc_fin 5.
Qed.

(* a leaf of the case split, as its own lemma (a short Qed) *)
Lemma fc2A_b6 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGF regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (m6_hA X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X)
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
  0 <= FLEFTA X < 2 ^ 31 -> 1 <= m6_hA X <= 65535 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X < 2 ^ 31 ->
  FLEFTA X < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X) ->
  flush <> 0 ->
  FLEFTA X <> 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) = 0 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xdbc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fc_pc X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGF R
    /\ (FCONDA X = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush)
    /\ (FCONDA X = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 14; 15; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.
  intros regs m1 m X HDI HAF HSPL HRF P10 P11 P13 P17 Hl Hh Hai Hws GA_p FZ_p LZ_p AZ_p.
  assert (Hmb : 0 <= MIN (m6_hA X) (ds_w_size X) <= m6_hA X).
  { unfold MIN. destruct (Z.ltb_spec (ds_w_size X) (m6_hA X)) as [T|T]; split; lia. }
  f_open HDI HAF HSPL HRF regs.
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (destruct A1; lia).
  assert (BT : 0 <= strm /\ strm + 112 <= 2 ^ 47) by (destruct A6; lia).
  clear A0 A1 A5 A6 A06 A16. open_amem.
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8. unfold cell in C0, C8.
  unfold fc_pc.
  pose proof GA_p as GA. clear GA_p.
  pose proof FZ_p as FZ. clear FZ_p.
  pose proof LZ_p as LZ. clear LZ_p.
  pose proof AZ_p as AZ. clear AZ_p.
          assert (Hc : FCONDA X = true) by fc_bool X Hl Hmb.
           rewrite Hc. cbv beta iota.
           fc2_run_open X [false; false; false; false; false; false; false; false; false]
             [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 34%nat)].
           (* the six open asserts, one sentence each *)
           6: (fp_hide; obF_acc; try fp_unhide; scm).
           5: (fp_hide; L1SymSplitE1.l1sx_ob_sok; try fp_unhide; scm).
           4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
           3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
           2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
           (* sc: 14 goals, in goal ranges *)
           1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
           4-14: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
           1-3: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
           all: try solve [spill_rd]; try solve [shd_close]; try solve [land_side]; try solve [m_side].
           all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FC2F" g; fail end.
           fc_fin 6.
Qed.

(* a leaf of the case split, as its own lemma (a short Qed) *)
Lemma fc2A_b7 : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLA m -> HREGF regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (m6_hA X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X)
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
  0 <= FLEFTA X < 2 ^ 31 -> 1 <= m6_hA X <= 65535 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X < 2 ^ 31 ->
  FLEFTA X < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.MIN (m6_hA X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X) ->
  flush <> 0 ->
  FLEFTA X <> 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) <> 0 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xdbc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fc_pc X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ HREGF R
    /\ (FCONDA X = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FLEFTA X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush)
    /\ (FCONDA X = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 14; 15; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HWF.
  intros regs m1 m X HDI HAF HSPL HRF P10 P11 P13 P17 Hl Hh Hai Hws GA_p FZ_p LZ_p AZ_p.
  assert (Hmb : 0 <= MIN (m6_hA X) (ds_w_size X) <= m6_hA X).
  { unfold MIN. destruct (Z.ltb_spec (ds_w_size X) (m6_hA X)) as [T|T]; split; lia. }
  f_open HDI HAF HSPL HRF regs.
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (destruct A1; lia).
  assert (BT : 0 <= strm /\ strm + 112 <= 2 ^ 47) by (destruct A6; lia).
  clear A0 A1 A5 A6 A06 A16. open_amem.
  pose proof (ds6a_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as C8. unfold cell in C0, C8.
  unfold fc_pc.
  pose proof GA_p as GA. clear GA_p.
  pose proof FZ_p as FZ. clear FZ_p.
  pose proof LZ_p as LZ. clear LZ_p.
  pose proof AZ_p as AZ. clear AZ_p.
          assert (Hc : FCONDA X = false) by fc_bool X Hl Hmb.
           rewrite Hc. cbv beta iota.
           fc2_run_open X [false; false; false; false; false; false; false; true]
             [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 39%nat)].
           (* the six open asserts, one sentence each *)
           6: (fp_hide; obF_acc; try fp_unhide; scm).
           5: (fp_hide; L1SymSplitE1.l1sx_ob_sok; try fp_unhide; scm).
           4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
           3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
           2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
           (* sc: 12 goals, in goal ranges *)
           1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
           12: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
           4-11: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
           1-3: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
           all: try solve [spill_rd]; try solve [shd_close]; try solve [land_side]; try solve [m_side].
           all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FC2G" g; fail end.
           fc_fin 7.
Qed.

End Walk.
End FXG.
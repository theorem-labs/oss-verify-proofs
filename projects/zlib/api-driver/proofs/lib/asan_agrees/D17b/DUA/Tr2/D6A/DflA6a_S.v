(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 903dc2423cf11a0a7e3f9b3abbde19ea *)
(*                    (ASan deflate() G3c, footprint form): the HCRC stage, composed: D_HCRC at status 103 under unit-d's P_HCRCA, against DeflChainA_M.stg_hcrc gzh (DeflateGz.deflate_hcrc_state, in D6U/Defl6x_2's gzx_hcrc form): the hcrc and room tests, the first flush and its test, the two crc bytes, crc32(0, 0, 0), adler := 0, status := BUSY_STATE, the last flush and its test, to D_BLK or Z_OK (st_hcrcA, DeflStgA's form). Kit: DflA6a_1's (                 ). DeflStgA r2: hc_closeA's post keeps LB with m1' = m1 (KeepA6a.keep_reflA). *)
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
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_E. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_Q. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_R.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflPreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflChainA_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FlushPendF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkNullF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Defl6x_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require KeepA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*      step 3: LAST import, text-local *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 *)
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



Local Ltac dreg_in := unfold dreg_of; cbv zeta; cbn [app In]; repeat (first [left; reflexivity | right]).

Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock).
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Variable CI : list (Z * Z).
Hypothesis HFRAME : FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis HATOP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.ATOP + 4096 + K <= sp.
Hypothesis HLIVE : DeflBlkApiF6a.lz_live LB S p zp ds.
Hypothesis HK96 : FR + 96 + 4096 <= K.
Variables (G E N C : Z) (gzh : gz_header).
Hypothesis HGX : DeflApiF6a.gzx_cellsA mem G E N C gzh.
Hypothesis HGA : DeflApiF6a.gzx_apartA S p zp ds sp K L G E N C gzh.
Hypothesis HGS : DeflPremA.gzx_shA mem RNG G E N C gzh.
Hypothesis HGd : ds_gzhead ds = G.
Hypothesis CRCNF : CkNullF6a.crc32_null_run6aF.
Local Abbreviation HEAP := (AHEAPa L RNG st LB).

Local Ltac hstep HHP HDI HDI' H' :=
  pose proof (DflA6a_E.heap_stepA ROM mem S p zp ds flush ra sp RNG K HA AHEAPa L st LB CI HFRAME HATOP HLIVE
                _ _ _ _ _ HHP HDI HDI') as H'.
Local Ltac fp_frame M M' HFR HSPL HFR' HSPL' :=
  destruct (DflA6a_E.frame_keepD ROM mem S p zp ds flush ra sp K HA M M' _ _
              ltac:(eapply DflA6a_E.di_agreeD; eassumption)
              ltac:(intros x Hx; eapply DflA6a_E.gd_frameD; eassumption) HFR HSPL) as (HFR' & HSPL').

(** * Model facts, each at a variable (equations rewritten, never unfolded at a big term: see G1's note) *)
Lemma fp_preA_HI : forall X, Defl6x_2.HI X -> 0 <= ds_pending X <= PBL -> PBL < 2 ^ 31 -> FlushPendF6a.fp_preA ds X.
Proof.
  intros X (B1 & B2 & Po & Av & Tt) Hp HPb. unfold FlushPendF6a.fp_preA. cbv zeta. rewrite (Defl6x_2.tfb_id X B1).
  destruct (FlushPendF6a.fp_len_equa X ltac:(lia) ltac:(lia)) as (_ & F1 & _).
  unfold BINV. repeat split; lia.
Qed.

Lemma hc_bytes_eqH : forall Y,
  Defl6x_2.hc_bytes Y =
  set_strm (put_byte (put_byte Y (Z.land (cs_adler (ds_strm Y)) 255)) (Z.land (Z.shiftr (cs_adler (ds_strm Y)) 8) 255))
           (cset_adler (ds_strm (put_byte (put_byte Y (Z.land (cs_adler (ds_strm Y)) 255))
                                          (Z.land (Z.shiftr (cs_adler (ds_strm Y)) 8) 255))) 0).
Proof. intros Y. reflexivity. Qed.

Lemma hc_bytes_HI : forall Y, Defl6x_2.HI Y -> Defl6x_2.HI (Defl6x_2.hc_bytes Y).
Proof. intros Y HY. rewrite hc_bytes_eqH. apply Defl6x_2.HI_adler, Defl6x_2.HI_put_byte, Defl6x_2.HI_put_byte, HY. Qed.

Lemma hc_bytes_pending : forall Y, ds_pending (Defl6x_2.hc_bytes Y) = ds_pending Y + 2.
Proof.
  intros Y. rewrite hc_bytes_eqH, DeflateSetters.pending_set_strm, !DeflateSetters.pending_put_byte. lia.
Qed.

Lemma hc_pc0H : forall Y, gzh_hcrc gzh = 0 -> DflA6a_Q.hc_pc gzh Y = ((waddr! (AddrA.f_deflate + 0x20ac)) : word).
Proof. intros Y H. unfold DflA6a_Q.hc_pc. rewrite H. reflexivity. Qed.
Lemma hc_pc1H : forall Y, gzh_hcrc gzh <> 0 -> ds_pending_buf_size Y < ds_pending Y + 2 ->
  DflA6a_Q.hc_pc gzh Y = ((waddr! AddrA.f_flush_pending) : word).
Proof.
  intros Y H Hl. unfold DflA6a_Q.hc_pc. rewrite (proj2 (Z.eqb_neq _ _) H), (proj2 (Z.ltb_lt _ _) Hl). reflexivity.
Qed.
Lemma hc_pc2H : forall Y, gzh_hcrc gzh <> 0 -> ds_pending Y + 2 <= ds_pending_buf_size Y ->
  DflA6a_Q.hc_pc gzh Y = ((waddr! (AddrA.f_deflate + 0x1fe8)) : word).
Proof.
  intros Y H Hl. unfold DflA6a_Q.hc_pc. rewrite (proj2 (Z.eqb_neq _ _) H), (proj2 (Z.ltb_ge _ _) Hl). reflexivity.
Qed.
Lemma hce_pc_eqH : forall Y, DflA6a_R.hce_pc Y = if ds_pending Y =? 0 then dstg_pc D_BLK else pc_epiA.
Proof. intros Y. reflexivity. Qed.
Lemma hcb_pc0H : forall Y, ds_pending Y = 0 -> DflA6a_R.hcb_pc Y = ((waddr! (AddrA.f_deflate + 0x1fe8)) : word).
Proof. intros Y H. unfold DflA6a_R.hcb_pc. rewrite H. reflexivity. Qed.
Lemma hcb_pc1H : forall Y, ds_pending Y <> 0 -> DflA6a_R.hcb_pc Y = pc_epiA.
Proof. intros Y H. unfold DflA6a_R.hcb_pc. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.

(* the stage's model when it goes on to the last flush from the state s (hc_fin s) *)
Lemma hc_model_finH : forall X s, ds_status X = HCRC_STATE -> Defl6x_2.gzx_hcrc gzh X = Defl6x_2.hc_fin s ->
  DeflChainA_M.stg_hcrc gzh X =
  (if ds_pending (flush_pending (set_status s BUSY_STATE)) =? 0 then (flush_pending (set_status s BUSY_STATE), None)
   else (set_last_flush (flush_pending (set_status s BUSY_STATE)) (-1), Some Z_OK)).
Proof.
  intros X s Hs Eg. unfold DeflChainA_M.stg_hcrc. rewrite (Defl6x_2.gzx_hcrc_eq gzh X Hs), Eg.
  unfold Defl6x_2.hc_fin. cbv zeta.
  destruct (ds_pending (flush_pending (set_status s BUSY_STATE)) =? 0); reflexivity.
Qed.

(* ... and when the first flush leaves pending output: Z_OK with last_flush := -1 *)
Lemma hc_model_retH : forall X, ds_status X = HCRC_STATE -> gzh_hcrc gzh <> 0 ->
  ds_pending_buf_size X < ds_pending X + 2 -> ds_pending (flush_pending X) <> 0 ->
  DeflChainA_M.stg_hcrc gzh X = (set_last_flush (flush_pending X) (-1), Some Z_OK).
Proof.
  intros X Hs H0 Hl Hz. unfold DeflChainA_M.stg_hcrc. rewrite (Defl6x_2.gzx_hcrc_eq gzh X Hs).
  unfold Defl6x_2.gzx_hcrc.
  rewrite (proj2 (Z.eqb_neq _ _) H0), (proj2 (Z.ltb_lt _ _) Hl), (proj2 (Z.eqb_neq _ _) Hz). reflexivity.
Qed.

Lemma gzx0_eqH : forall X, gzh_hcrc gzh = 0 -> Defl6x_2.gzx_hcrc gzh X = Defl6x_2.hc_fin X.
Proof. intros X H. unfold Defl6x_2.gzx_hcrc. rewrite H. reflexivity. Qed.
Lemma gzx1_eqH : forall X, gzh_hcrc gzh <> 0 -> ds_pending X + 2 <= ds_pending_buf_size X ->
  Defl6x_2.gzx_hcrc gzh X = Defl6x_2.hc_fin (Defl6x_2.hc_bytes X).
Proof.
  intros X H Hl. unfold Defl6x_2.gzx_hcrc. rewrite (proj2 (Z.eqb_neq _ _) H), (proj2 (Z.ltb_ge _ _) Hl). reflexivity.
Qed.
Lemma gzx2_eqH : forall X, gzh_hcrc gzh <> 0 -> ds_pending_buf_size X < ds_pending X + 2 ->
  ds_pending (flush_pending X) = 0 ->
  Defl6x_2.gzx_hcrc gzh X = Defl6x_2.hc_fin (Defl6x_2.hc_bytes (flush_pending X)).
Proof.
  intros X H Hl Hz. unfold Defl6x_2.gzx_hcrc.
  rewrite (proj2 (Z.eqb_neq _ _) H), (proj2 (Z.ltb_lt _ _) Hl), Hz. reflexivity.
Qed.

(** * The common end: from the state Y at the last flush's test to D_BLK or the epilogue (DeflStgA's conclusion) *)
Lemma hc_closeA : forall regs (regs0 : bvmap 5 word) m1 m X Y R M,
  DeflChainA_M.stg_hcrc gzh X = (if ds_pending Y =? 0 then (Y, None) else (set_last_flush Y (-1), Some Z_OK)) ->
  mstepsF s6a_segs RNG (mkst regs (dstg_pc D_HCRC) m s6a_rom)
          (mkst R (if ds_pending Y =? 0 then dstg_pc D_BLK else pc_epiA) M s6a_rom) ->
  DI m1 M (if ds_pending Y =? 0 then Y else set_last_flush Y (-1)) -> AF M -> FRMSD sp M regs0 ->
  SPLD S p flush sp M -> HEAP M ->
  ((ds_pending Y =? 0) = true -> dregA S p flush sp D_BLK Y R) ->
  ((ds_pending Y =? 0) = false -> getr R 10 = zw 0 /\ getr R 2 = zw SP) ->
  getr R 3 = getr regs 3 -> getr R 4 = getr regs 4 ->
  exists R' M' m1',
    mstepsF s6a_segs RNG (mkst regs (dstg_pc D_HCRC) m s6a_rom)
            (mkst R' (match snd (DeflChainA_M.stg_hcrc gzh X) with
                      | None => dstg_pc ((fun _ => D_BLK) (fst (DeflChainA_M.stg_hcrc gzh X))) | Some _ => pc_epiA end)
                  M' s6a_rom)
    /\ agree_out ((sp - DEFL_FR6a, DEFL_FR6a) :: FrameA.fake_out L) m1 m1'
    /\ FrameA.fk_keep_out [(sp - DEFL_FR6a, DEFL_FR6a)] LB m1 m1'
    /\ DI m1' M' (fst (DeflChainA_M.stg_hcrc gzh X))
    /\ getr R' 3 = getr regs 3 /\ getr R' 4 = getr regs 4
    /\ match snd (DeflChainA_M.stg_hcrc gzh X) with
       | None => AFD S p zp ds flush sp RNG K AHEAPa L st LB ((fun _ => D_BLK) (fst (DeflChainA_M.stg_hcrc gzh X))) M' regs0
                 /\ dregA S p flush sp ((fun _ => D_BLK) (fst (DeflChainA_M.stg_hcrc gzh X)))
                          (fst (DeflChainA_M.stg_hcrc gzh X)) R'
                 /\ (fun _ _ => True) X (fst (DeflChainA_M.stg_hcrc gzh X))
       | Some rc => AF M' /\ FRMSD sp M' regs0 /\ HEAP M' /\ getr R' 2 = zw (sp - DEFL_FR6a) /\ getr R' 10 = zw rc
       end.
Proof.
  intros regs regs0 m1 m X Y R M Estg Hms HDI6 HAF6 HFR6 HSPL6 HHP6 F0 F1 K3 K4.
  rewrite Estg.
  destruct (ds_pending Y =? 0) eqn:EP; cbn [fst snd] in Hms, HDI6 |- *.
  - exists R, M, m1. split; [exact Hms|]. split; [apply agree_out_refl|]. split; [apply KeepA6a.keep_reflA|]. split; [exact HDI6|].
    split; [exact K3|]. split; [exact K4|].
    split; [split; [exact HAF6|]; split; [exact HFR6|]; split; [exact HSPL6|];
            split; [split; intros Hc; discriminate Hc | exact HHP6]|].
    split; [exact (F0 eq_refl) | exact I].
  - exists R, M, m1. split; [exact Hms|]. split; [apply agree_out_refl|]. split; [apply KeepA6a.keep_reflA|]. split; [exact HDI6|].
    split; [exact K3|]. split; [exact K4|].
    destruct (F1 eq_refl) as (A10 & A2).
    split; [exact HAF6|]. split; [exact HFR6|]. split; [exact HHP6|]. split; [exact A2 | exact A10].
Qed.

(** * +0x20ac on, from the state Y: status := BUSY_STATE, the last flush, +0x20cc's test. zlib 1.4 (       
              ): the merge point is +0x20ac (DflA6a_Q.hc_stA reads S + 8 and its shadow from SP + 184 / 176), and the
    registers are D_HCRC's 1.4 ones (DeflStgA.dreg_of): s2 = the shadow base, s10 = strm + 32, s9 = S + 40, s6 its
    shadow, s5 = S + 76 *)
Lemma hc_finA : forall regs (regs0 : bvmap 5 word) m1 m Y,
  DI m1 m Y -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> HEAP m ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 27 = zw S -> getr regs 13 = zw strm ->
  getr regs 26 = zw (strm + 32) -> getr regs 25 = zw (S + 40) ->
  getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) -> getr regs 21 = zw (S + 76) ->
  Defl6x_2.HI Y -> 0 <= ds_pending Y <= PBL -> PBL < 2 ^ 31 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x20ac)) : word) m s6a_rom)
            (mkst R (if ds_pending (flush_pending (set_status Y BUSY_STATE)) =? 0 then dstg_pc D_BLK else pc_epiA)
                  M s6a_rom)
    /\ DI m1 M (if ds_pending (flush_pending (set_status Y BUSY_STATE)) =? 0 then flush_pending (set_status Y BUSY_STATE)
                else set_last_flush (flush_pending (set_status Y BUSY_STATE)) (-1))
    /\ AF M /\ FRMSD sp M regs0 /\ SPLD S p flush sp M /\ HEAP M
    /\ ((ds_pending (flush_pending (set_status Y BUSY_STATE)) =? 0) = true ->
        dregA S p flush sp D_BLK (flush_pending (set_status Y BUSY_STATE)) R)
    /\ ((ds_pending (flush_pending (set_status Y BUSY_STATE)) =? 0) = false -> getr R 10 = zw 0 /\ getr R 2 = zw SP)
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4.
Proof.
  intros regs regs0 m1 m Y HDI HAF HFR HSPL HHP P2 P18 P27 P13 P26 P25 P22 P21 HY Hp HPL.
  destruct (DflA6a_Q.hc_stA ROM mem S p zp ds flush ra sp RNG K HA HF regs regs0 m1 m Y HDI HAF HFR HSPL
              P2 P18 P13)
    as (R1 & M1 & Hms1 & HDI1 & HAF1 & HFR1 & HSPL1 & A10 & A1 & A2 & Hfr1).
  hstep HHP HDI HDI1 HHP1.
  change (set_status Y 113) with (set_status Y BUSY_STATE) in HDI1.
  destruct (FlushPendF6a.call_fpA ROM mem S p zp ds flush ra sp K DEFL_FR6a RNG HA HK96 TFBITS AMEMCPY HF
              R1 m1 M1 (set_status Y BUSY_STATE) ((waddr! (AddrA.f_deflate + 0x20cc)) : word) HDI1 HAF1 A10 A2 A1
              ltac:(apply ret_ok_even; reflexivity)
              (fp_preA_HI _ (Defl6x_2.HI_status _ _ HY) ltac:(rewrite DeflateSetters.pending_set_status; lia) HPL))
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & B2 & B1 & Hfr2).
  hstep HHP1 HDI1 HDI2 HHP2.
  fp_frame M1 M2 HFR1 HSPL1 HFR2 HSPL2.
  pose proof (Defl6x_2.fp_counts (set_status Y BUSY_STATE) (Defl6x_2.HI_status _ _ HY)
                ltac:(rewrite DeflateSetters.pending_set_status; lia)) as (Fp & _).
  rewrite DeflateSetters.pending_set_status in Fp.
  assert (Q : forall r : reg, reg_in r FlushPendF6a.FP_CLOB6a = false -> reg_in r [1; 10; 11]%bv = false ->
                getr R2 r = getr regs r).
  { intros r H1 H2. rewrite (Hfr2 r H1), (Hfr1 r H2). reflexivity. }
  destruct (DflA6a_R.hceA ROM mem S p zp ds flush ra sp RNG K HA HF R2 regs0 m1 M2 _ HDI2 HAF2 HFR2 HSPL2 B2
              ltac:(rewrite Q by reflexivity; exact P18) ltac:(rewrite Q by reflexivity; exact P27)
              ltac:(rewrite Q by reflexivity; exact P26) ltac:(rewrite Q by reflexivity; exact P25)
              ltac:(rewrite Q by reflexivity; exact P22) ltac:(rewrite Q by reflexivity; exact P21) ltac:(lia))
    as (R3 & M3 & Hms3 & HDI3 & HAF3 & HFR3 & HSPL3 & F0 & F1 & K33 & K43).
  hstep HHP2 HDI2 HDI3 HHP3.
  rewrite hce_pc_eqH in Hms3.
  exists R3, M3.
  split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
  split; [exact HDI3|]. split; [exact HAF3|]. split; [exact HFR3|]. split; [exact HSPL3|]. split; [exact HHP3|].
  split; [exact F0|]. split; [exact F1|].
  split; [rewrite K33, Q by reflexivity; reflexivity | rewrite K43, Q by reflexivity; reflexivity].
Qed.

(** * +0x1fe8 on: the two crc bytes, crc32(0, 0, 0), adler := 0, then hc_finA from hc_bytes Y. zlib 1.4 (       
              ): D_HCRC's 1.4 registers; crc32's return +0x2098 goes on to +0x20ac *)
Lemma hc_tailA : forall regs (regs0 : bvmap 5 word) m1 m Y,
  DI m1 m Y -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> HEAP m ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 27 = zw S -> getr regs 13 = zw strm ->
  getr regs 26 = zw (strm + 32) -> getr regs 25 = zw (S + 40) ->
  getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) -> getr regs 21 = zw (S + 76) ->
  Defl6x_2.HI Y -> 0 <= ds_pending Y -> ds_pending Y + 2 <= PBL -> PBL < 2 ^ 31 -> 0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x1fe8)) : word) m s6a_rom)
            (mkst R (if ds_pending (flush_pending (set_status (Defl6x_2.hc_bytes Y) BUSY_STATE)) =? 0
                     then dstg_pc D_BLK else pc_epiA) M s6a_rom)
    /\ DI m1 M (if ds_pending (flush_pending (set_status (Defl6x_2.hc_bytes Y) BUSY_STATE)) =? 0
                then flush_pending (set_status (Defl6x_2.hc_bytes Y) BUSY_STATE)
                else set_last_flush (flush_pending (set_status (Defl6x_2.hc_bytes Y) BUSY_STATE)) (-1))
    /\ AF M /\ FRMSD sp M regs0 /\ SPLD S p flush sp M /\ HEAP M
    /\ ((ds_pending (flush_pending (set_status (Defl6x_2.hc_bytes Y) BUSY_STATE)) =? 0) = true ->
        dregA S p flush sp D_BLK (flush_pending (set_status (Defl6x_2.hc_bytes Y) BUSY_STATE)) R)
    /\ ((ds_pending (flush_pending (set_status (Defl6x_2.hc_bytes Y) BUSY_STATE)) =? 0) = false ->
        getr R 10 = zw 0 /\ getr R 2 = zw SP)
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4.
Proof.
  intros regs regs0 m1 m Y HDI HAF HFR HSPL HHP P2 P18 P27 P13 P26 P25 P22 P21 HY Hp0 Hp2 HPL Had.
  destruct (DflA6a_R.hccA ROM mem S p zp ds flush ra sp RNG K HA HF regs regs0 m1 m Y HDI HAF HFR HSPL
              P2 P18 P27 P13 P25 P22 Hp0 Hp2 Had)
    as (R1 & M1 & Hms1 & HDI1 & HAF1 & HFR1 & HSPL1 & A1 & A11 & A2 & A9 & A8 & Hfr1).
  hstep HHP HDI HDI1 HHP1.
  destruct (DflA6a_Q.crc0_callH ROM mem S p zp ds flush ra sp RNG K HA HF CRCNF HK96 R1 m1 M1 _
              ((waddr! (AddrA.f_deflate + 0x2098)) : word) HDI1 HAF1 A1 ltac:(apply ret_ok_even; reflexivity) A2 A11)
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & Hag2 & B10 & B2 & Hfr2).
  hstep HHP1 HDI1 HDI2 HHP2.
  destruct (DflA6a_E.frame_keepD ROM mem S p zp ds flush ra sp K HA M1 M2 _ regs0 Hag2
              ltac:(intros x Hx; cbn [in_franges] in Hx; unfold Ck6aStmt.CRC_FR6A in Hx; lia) HFR1 HSPL1)
    as (HFR2 & HSPL2).
  destruct (DflA6a_Q.hc_crcretA ROM mem S p zp ds flush ra sp RNG K HA HF R2 regs0 m1 M2 _ HDI2 HAF2 HFR2 HSPL2 B10
              ltac:(rewrite (Hfr2 9%bv eq_refl); exact A9) ltac:(rewrite (Hfr2 8%bv eq_refl); exact A8) B2)
    as (R3 & M3 & Hms3 & HDI3 & HAF3 & HFR3 & HSPL3 & C13 & Hfr3).
  hstep HHP2 HDI2 HDI3 HHP3.
  rewrite <- hc_bytes_eqH in HDI3.
  assert (Q : forall r : reg, reg_in r [11; 13]%bv = false -> reg_in r Ck6aStmt.ck_clob6a = false ->
                reg_in r [1; 8; 9; 10; 11; 12; 13]%bv = false -> getr R3 r = getr regs r).
  { intros r H1 H2 H3. rewrite (Hfr3 r H1), (Hfr2 r H2), (Hfr1 r H3). reflexivity. }
  destruct (hc_finA R3 regs0 m1 M3 (Defl6x_2.hc_bytes Y) HDI3 HAF3 HFR3 HSPL3 HHP3
              ltac:(rewrite (Hfr3 2%bv eq_refl); exact B2) ltac:(rewrite Q by reflexivity; exact P18)
              ltac:(rewrite Q by reflexivity; exact P27) C13
              ltac:(rewrite Q by reflexivity; exact P26) ltac:(rewrite Q by reflexivity; exact P25)
              ltac:(rewrite Q by reflexivity; exact P22) ltac:(rewrite Q by reflexivity; exact P21)
              (hc_bytes_HI Y HY) ltac:(rewrite hc_bytes_pending; lia) HPL)
    as (R4 & M4 & Hms4 & HDI4 & HAF4 & HFR4 & HSPL4 & HHP4 & F0 & F1 & K34 & K44).
  exists R4, M4.
  split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|];
          eapply mstepsF_trans; [exact Hms3 | exact Hms4]|].
  split; [exact HDI4|]. split; [exact HAF4|]. split; [exact HFR4|]. split; [exact HSPL4|]. split; [exact HHP4|].
  split; [exact F0|]. split; [exact F1|].
  split; [rewrite K34, Q by reflexivity; reflexivity | rewrite K44, Q by reflexivity; reflexivity].
Qed.

(** * D_HCRC, status 103: the gzip header's CRC, to D_BLK or Z_OK *)
Theorem st_hcrcA : DeflStgA.dstg_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB D_HCRC
  (fun X => ds_status X = HCRC_STATE /\ DeflPreA.P_HCRCA ds X) (DeflChainA_M.stg_hcrc gzh)
  (fun _ => D_BLK) (fun _ _ => True).
Proof.
  intros regs regs0 m1 m X HDI (HAF & HFR & HSPL & _ & HHP) HREG (Hst & (HX & Hb & Hp & Hpbs & Had & _ & _) & EG).
  pose proof (wf_lbs _ HWF) as Wlbs.
  assert (HPL : PBL < 2 ^ 31) by lia.
  assert (HPL4 : 4 <= PBL) by lia.
  rewrite HGd in EG.
  pose proof HREG as HREG0. unfold dregA in HREG.
  assert (P2 : getr regs 2 = zw SP) by (apply HREG; dreg_in).
  assert (P18 : getr regs 18 = zw 2147450880) by (apply HREG; dreg_in).
  assert (P27 : getr regs 27 = zw S) by (apply HREG; dreg_in).
  assert (P13 : getr regs 13 = zw strm) by (apply HREG; dreg_in).
  assert (P21 : getr regs 21 = zw (S + 76)) by (apply HREG; dreg_in).
  assert (P26 : getr regs 26 = zw (strm + 32)) by (apply HREG; dreg_in).
  assert (P25 : getr regs 25 = zw (S + 40)) by (apply HREG; dreg_in).
  assert (P22 : getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880)) by (apply HREG; dreg_in).
  clear HREG.
  destruct (DflA6a_Q.hc_testA ROM mem S p zp ds flush ra sp RNG K HA HF L G E N C gzh HGX HGA HGS
              regs regs0 m1 m X HDI HAF HFR HSPL HREG0 EG ltac:(lia) ltac:(lia))
    as (R1 & Hms1 & A1x & Hfr1).
  destruct (Z.eqb_spec (gzh_hcrc gzh) 0) as [H0|H0].
  - (* hcrc = 0: straight to status := BUSY_STATE *)
    rewrite (hc_pc0H X H0) in Hms1.
    destruct (hc_finA R1 regs0 m1 m X HDI HAF HFR HSPL HHP
                ltac:(rewrite (Hfr1 2%bv eq_refl); exact P2) ltac:(rewrite (Hfr1 18%bv eq_refl); exact P18)
                ltac:(rewrite (Hfr1 27%bv eq_refl); exact P27) ltac:(rewrite (Hfr1 13%bv eq_refl); exact P13)
                ltac:(rewrite (Hfr1 26%bv eq_refl); exact P26) ltac:(rewrite (Hfr1 25%bv eq_refl); exact P25)
                ltac:(rewrite (Hfr1 22%bv eq_refl); exact P22) ltac:(rewrite (Hfr1 21%bv eq_refl); exact P21)
                HX ltac:(lia) HPL)
      as (R2 & M2 & Hms2 & HDI2 & HAF2 & HFR2 & HSPL2 & HHP2 & F0 & F1 & K32 & K42).
    exact (hc_closeA regs regs0 m1 m X _ R2 M2 (hc_model_finH X X Hst (gzx0_eqH X H0))
             ltac:(eapply mstepsF_trans; [exact Hms1 | exact Hms2]) HDI2 HAF2 HFR2 HSPL2 HHP2 F0 F1
             ltac:(rewrite K32, (Hfr1 3%bv eq_refl); reflexivity)
             ltac:(rewrite K42, (Hfr1 4%bv eq_refl); reflexivity)).
  - destruct (Z.ltb_spec (ds_pending_buf_size X) (ds_pending X + 2)) as [Lb|Lb].
    + (* no room: the first flush, then its test *)
      rewrite (hc_pc1H X H0 Lb) in Hms1. destruct (A1x H0 Lb) as (A10 & A1).
      destruct (FlushPendF6a.call_fpA ROM mem S p zp ds flush ra sp K DEFL_FR6a RNG HA HK96 TFBITS AMEMCPY HF
                  R1 m1 m X ((waddr! (AddrA.f_deflate + 0x1fb0)) : word) HDI HAF A10
                  ltac:(rewrite (Hfr1 2%bv eq_refl); exact P2) A1
                  ltac:(apply ret_ok_even; reflexivity) (fp_preA_HI X HX ltac:(lia) HPL))
        as (R2 & M2 & Hms2 & HDI2 & HAF2 & B2 & B1 & Hfr2).
      hstep HHP HDI HDI2 HHP2.
      fp_frame m M2 HFR HSPL HFR2 HSPL2.
      pose proof (Defl6x_2.fp_counts X HX ltac:(lia)) as (Fp & Fa).
      assert (Q2 : forall r : reg, reg_in r FlushPendF6a.FP_CLOB6a = false -> reg_in r [1; 10; 11]%bv = false ->
                     getr R2 r = getr regs r).
      { intros r H1 H2. rewrite (Hfr2 r H1), (Hfr1 r H2). reflexivity. }
      destruct (DflA6a_R.hcbA ROM mem S p zp ds flush ra sp RNG K HA HF R2 regs0 m1 M2 _ HDI2 HAF2 HFR2 HSPL2 B2
                  ltac:(rewrite Q2 by reflexivity; exact P18) ltac:(rewrite Q2 by reflexivity; exact P25)
                  ltac:(rewrite Q2 by reflexivity; exact P22) ltac:(rewrite Q2 by reflexivity; exact P21) ltac:(lia))
        as (R3 & M3 & Hms3 & HDI3 & HAF3 & HFR3 & HSPL3 & C13 & C10x & Hfr3).
      hstep HHP2 HDI2 HDI3 HHP3.
      assert (Q3 : forall r : reg, reg_in r [10; 11; 12; 13]%bv = false -> reg_in r FlushPendF6a.FP_CLOB6a = false ->
                     reg_in r [1; 10; 11]%bv = false -> getr R3 r = getr regs r).
      { intros r H1 H2 H3. rewrite (Hfr3 r H1), (Q2 r H2 H3). reflexivity. }
      destruct (Z.eqb_spec (ds_pending (flush_pending X)) 0) as [Hz|Hz].
      * (* nothing left: the two bytes and the rest, from flush_pending X *)
        rewrite (hcb_pc0H _ Hz) in Hms3.
        cbv beta iota in HDI3.
        destruct (hc_tailA R3 regs0 m1 M3 (flush_pending X) HDI3 HAF3 HFR3 HSPL3 HHP3
                    ltac:(rewrite (Hfr3 2%bv eq_refl); exact B2) ltac:(rewrite Q3 by reflexivity; exact P18)
                    ltac:(rewrite Q3 by reflexivity; exact P27) C13
                    ltac:(rewrite Q3 by reflexivity; exact P26) ltac:(rewrite Q3 by reflexivity; exact P25)
                    ltac:(rewrite Q3 by reflexivity; exact P22) ltac:(rewrite Q3 by reflexivity; exact P21)
                    (Defl6x_2.HI_flush X HX ltac:(lia) Hz) ltac:(lia) ltac:(rewrite Hz; lia) HPL
                    ltac:(rewrite Fa; exact Had))
          as (R4 & M4 & Hms4 & HDI4 & HAF4 & HFR4 & HSPL4 & HHP4 & F0 & F1 & K34 & K44).
        exact (hc_closeA regs regs0 m1 m X _ R4 M4
                 (hc_model_finH X (Defl6x_2.hc_bytes (flush_pending X)) Hst (gzx2_eqH X H0 Lb Hz))
                 ltac:(eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|];
                       eapply mstepsF_trans; [exact Hms3 | exact Hms4])
                 HDI4 HAF4 HFR4 HSPL4 HHP4 F0 F1
                 ltac:(rewrite K34, Q3 by reflexivity; reflexivity)
                 ltac:(rewrite K44, Q3 by reflexivity; reflexivity)).
      * (* pending output left: Z_OK with last_flush := -1 *)
        rewrite (hcb_pc1H _ Hz) in Hms3.
        apply (hc_closeA regs regs0 m1 m X (flush_pending X) R3 M3).
        -- rewrite (proj2 (Z.eqb_neq _ _) Hz). exact (hc_model_retH X Hst H0 Lb Hz).
        -- rewrite (proj2 (Z.eqb_neq _ _) Hz).
           eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2 | exact Hms3].
        -- rewrite (proj2 (Z.eqb_neq _ _) Hz). exact HDI3.
        -- exact HAF3.
        -- exact HFR3.
        -- exact HSPL3.
        -- exact HHP3.
        -- intros Hc. rewrite (proj2 (Z.eqb_neq _ _) Hz) in Hc. discriminate Hc.
        -- intros _. split; [exact (C10x eq_refl) | rewrite (Hfr3 2%bv eq_refl); exact B2].
        -- rewrite Q3 by reflexivity. reflexivity.
        -- rewrite Q3 by reflexivity. reflexivity.
    + (* room: the two bytes and the rest, from X *)
      rewrite (hc_pc2H X H0 Lb) in Hms1.
      destruct (hc_tailA R1 regs0 m1 m X HDI HAF HFR HSPL HHP
                  ltac:(rewrite (Hfr1 2%bv eq_refl); exact P2) ltac:(rewrite (Hfr1 18%bv eq_refl); exact P18)
                  ltac:(rewrite (Hfr1 27%bv eq_refl); exact P27) ltac:(rewrite (Hfr1 13%bv eq_refl); exact P13)
                  ltac:(rewrite (Hfr1 26%bv eq_refl); exact P26) ltac:(rewrite (Hfr1 25%bv eq_refl); exact P25)
                  ltac:(rewrite (Hfr1 22%bv eq_refl); exact P22) ltac:(rewrite (Hfr1 21%bv eq_refl); exact P21)
                  HX ltac:(lia) ltac:(lia) HPL Had)
        as (R2 & M2 & Hms2 & HDI2 & HAF2 & HFR2 & HSPL2 & HHP2 & F0 & F1 & K32 & K42).
      exact (hc_closeA regs regs0 m1 m X _ R2 M2 (hc_model_finH X (Defl6x_2.hc_bytes X) Hst (gzx1_eqH X H0 Lb))
               ltac:(eapply mstepsF_trans; [exact Hms1 | exact Hms2]) HDI2 HAF2 HFR2 HSPL2 HHP2 F0 F1
               ltac:(rewrite K32, (Hfr1 3%bv eq_refl); reflexivity)
               ltac:(rewrite K42, (Hfr1 4%bv eq_refl); reflexivity)).
Qed.

End Walk.
End FXG.

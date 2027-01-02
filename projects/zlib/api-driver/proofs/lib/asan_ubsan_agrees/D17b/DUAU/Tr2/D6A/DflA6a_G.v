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
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_E. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflStgAX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtFrameFk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrAlignApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FlushPendF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require KeepA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflateHdr5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6x_G Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Defl6_M_free.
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

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : rng RNG (sp - K) K.
Proof using HF. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
Proof using HF. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRis : rng RNG (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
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

Local Ltac frisN :=
  let a := eval vm_compute in (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in
  let b := eval vm_compute in (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi
                              - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in
  constr:(FRis : rng RNG a b).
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
      | _ => let F := frisN in eapply (rng_acc_litZ _ _ _ _ _ _ F); [reflexivity | lia | div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | let F := frisN in acc_by F]
      end
  end.

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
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
Proof using . intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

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
Proof using .
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a's DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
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

(* DI and AF across the stores of a run into the walk's own frame *)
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

(** * The scalar stores the front and the stages make: status (S + 8), wrap (S + 48), last_flush (S + 76), and the
    stream's msg (strm + 48) and adler (strm + 96) (U: Defl6u_1's BR_st / DI_st, Defl6u_E8's DI_st_msg) *)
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



(** * The stage function (unit-d's stg_blkA, DeflChainA_M r2) and the model's block part after the test *)
Definition stg_blkG (X : deflate_state) : deflate_state * option Z :=
  if negb (RefDeflateHdr5.blocks_cond X flush) && (flush =? Z_NO_FLUSH) then (X, Some Z_OK) else deflate_blocks X flush.

Lemma blocks_eqG : forall X,
  deflate_blocks X flush =
  if RefDeflateHdr5.blocks_cond X flush
  then DflA6a_F.post_res flush (snd (run_compress_func X flush)) (fst (run_compress_func X flush))
  else (X, None).
Proof using .
  intros X. unfold deflate_blocks, RefDeflateHdr5.blocks_cond.
  destruct (_ || _ || _); [|reflexivity].
  destruct (run_compress_func X flush) as [s bs]. cbn [fst snd]. destruct bs; reflexivity.
Qed.

Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Hypothesis SMALLOC : BtFrameFk6a.stack_malloc_run6aPFk AHEAPa 1.
Hypothesis FREL : FrameA.fake_release_a AHEAPa.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock).
Variables (SST SHU SRL SFA SSL : deflate_state -> Z -> Prop).
Hypothesis AST : DflA6a_F.lz_armA ROM K AHEAPa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored deflate_stored SST.
Hypothesis AHU : DflA6a_F.lz_armA ROM K AHEAPa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff deflate_huff SHU.
Hypothesis ARL : DflA6a_F.lz_armA ROM K AHEAPa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle deflate_rle SRL.
Hypothesis AFA : DflA6a_F.lz_armA ROM K AHEAPa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast deflate_fast SFA.
Hypothesis ASL : DflA6a_F.lz_armA ROM K AHEAPa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_slow deflate_slow SSL.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis TALIGN : TrAlignApi6a.tr_align_run6aF.
Hypothesis AMSET : asan_memset_run6aFk.
Variable CI : list (Z * Z).
Hypothesis HFRAME : FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis HATOP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 + K <= sp.
Hypothesis HLIVE : DeflBlkApiF6a.lz_live LB S p zp ds.
(* both: flush_pending's frame is 112 bytes (l.103781 add sp,sp,-112; ASan 96); the name is the citers' *)
Hypothesis HK96 : FR + 112 + 4096 <= K.
(* GMEM: the call's memory facts *)
Hypothesis GFAKE : DflA6a_9.FAKEA S p zp ds sp K L LB.
Hypothesis GTT : TreesApiF6a.trees_tab_shz mem.
Hypothesis GRO : DeflPremA.relro_noneA mem.
Hypothesis GSW : forall Kc, 0 < Kc <= K - 256 -> ShadowWrA.stk_shw s6a_segs mem SP Kc.
Hypothesis GCFG : shz0 s6a_segs mem DeflPremA.CFG_TBL_A 160.
Hypothesis GRW : rwin mem HD (2 * hs).
(* lz_contract6aF r3's (a) (                ): the state's own window; deflate_run6agF's premise beside DKHA *)
Hypothesis GRWS : rwin mem S dsl_SIZE.
Hypothesis GAFR : AFake_iface.afake_rng L RNG.
(* lz_contract6aF r4's W2 - W5 at the call: the input apart from the fake region, the stack window's shadow in the
   footprint (deflate_run6agF r3's), the trees tables left to the image, the fake region's geometry *)
Hypothesis GW2 : INP + arr_len (cs_input (ds_strm ds)) <= ABase.al_fake L
                 \/ ABase.al_fake L + AFake_iface.FAKESZ <= INP.
Hypothesis GW3 : rng RNG (shadow_of (sp - K)) (Z.of_nat (nshz (sp - K) K)).
Hypothesis GRCA : TreesRodA6a.trees_rod_clearA mem.
Hypothesis GGEO : AFake_iface.afake_geom L.
Hypothesis GTOP : sp <= ABase.al_top L.
Hypothesis GLAF : DeflBlkApiF6a.lz_apart_fake L LB S p zp ds.
Local Abbreviation HEAP := (AHEAPa L RNG st LB).

(** * The call's memory facts at the stage memory *)
Lemma gmem_keepG : forall m1 m X, DI m1 m X ->
  TreesApiF6a.trees_tab_shz m /\ DeflPremA.relro_noneA m
  /\ (forall Kc, 0 < Kc <= K - 256 -> ShadowWrA.stk_shw s6a_segs m SP Kc)
  /\ shz0 s6a_segs m DeflPremA.CFG_TBL_A 160 /\ rwin m HD (2 * hs) /\ rwin m S dsl_SIZE
  /\ TreesRodA6a.trees_rod_clearA m.
Proof using GCFG GRCA GRO GRW GRWS GSW GTT HL rc.
  intros m1 m X HDI.
  pose proof HDI as (HB & _ & _).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & HagF & _ & _ & HGR0).
  assert (NG : forall x, in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.Fd S p zp ds sp K) x -> x < SHB \/ HIGHMEM_LO <= x).
  { intros x Hx. pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.Fd, ZRF in Hx. cbn [in_franges] in Hx. unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in *.
    destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]];
      [clear - Hx A0 | clear - Hx A1 | clear - Hx A2 | clear - Hx A3 | clear - Hx A4 | clear - Hx A5 | clear - Hx A6
      | clear - Hx A7]; lia. }
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - pose proof GTT as GT. unfold TreesApiF6a.trees_tab_shz in GT |- *.
    repeat match type of GT with _ /\ _ => let T := fresh "T" in destruct GT as [T GT] end.
    repeat match goal with |- _ /\ _ => split end;
      first [ eapply shz0_agree; [exact HagF | apply nogap_apart_shadow; [exact NG | lia | lia | lia] | eassumption]
            | eapply shz_agree; [lia | lia | exact HagF | apply nogap_apart_shadow; [exact NG | lia | lia | lia]
                                | eassumption] ].
  - intros i Hi. rewrite (HagF (Mem.wa i)); [apply GRO; exact Hi|].
    change (Mem.wa i) with (zw i). unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi. rewrite u_zw_small by lia.
    intros Hin. apply (zrh_img _ _ _ _ _ _ _ HL i Hin). unfold IMG6A_LO, IMG6A_HI. lia.
  - intros Kc HKc. pose proof (GSW Kc HKc) as H.
    unfold ShadowWrA.stk_shw, ShadowWrA.shw, Mem.wr_at in *. destruct H as (W0 & W1 & Wh).
    split; [exact W0|]. split; [exact W1|]. intros i Hi.
    exact (ShadowKitA.wmono_grow s6a_segs mem m HGR0 _ (Wh i Hi)).
  - eapply shz0_agree; [exact HagF | apply nogap_apart_shadow; [exact NG | unfold DeflPremA.CFG_TBL_A; lia
                                                                | lia | unfold DeflPremA.CFG_TBL_A; lia] | exact GCFG].
  - exact (DflA6a_9.rwin_growA mem m HD (2 * hs) GRW HGR0).
  - exact (DflA6a_9.rwin_growA mem m S dsl_SIZE GRWS HGR0).
  - (* r4 W4: the trees tables and descriptors lie in the image, outside every kit region *)
    pose proof GRCA as [R1 R2].
    assert (NI : forall x : word, IMG6A_LO <= bv_unsigned x < IMG6A_HI -> m x = mem x).
    { intros x Hx. apply HagF. intros Hin. apply (zrh_img _ _ _ _ _ _ _ HL (bv_unsigned x) Hin). exact Hx. }
    unfold TreesRodA6a.trees_rod_clearA, rom_clear in *.
    split; intros x Hx; rewrite NI.
    + apply R1. exact Hx.
    + clear - Hx. unfold R6a in Hx. cbn [tr_lo tr_hi] in Hx. unfold IMG6A_LO, IMG6A_HI. lia.
    + apply R2. exact Hx.
    + clear - Hx. unfold TreesRodA6a.SDL_A in Hx. unfold IMG6A_LO, IMG6A_HI. lia.
Qed.

(** * The pre: what the walks read of the model *)
Definition G4PRE (X : deflate_state) : Prop :=
  DflA6a_8.GBT X
  /\ (RefDeflateHdr5.blocks_cond X flush = true ->
      0 <= ds_level X <= 9 /\ 0 <= ds_strategy X < 2 ^ 31
      /\ DflA6a_F.strat_safeA SST SHU SRL SFA SSL X flush
      /\ DflA6a_F.POSTOK ds flush (snd (run_compress_func X flush)) (fst (run_compress_func X flush))).

(** * Both block stages from their block test: the call at the test's +0x2148 (gb_callA) and the rest at the call's
    anchor m0 (post_callA); Z_OK or D_TRL at mem when the test fails *)
Lemma st_genG : forall (g : dstgA) (pre : deflate_state -> Prop),
  (g = D_BLK \/ g = D_BLKF) -> (forall X, pre X -> G4PRE X) ->
  (forall regs m1 m X, DI m1 m X -> AF m -> SPLD S p flush sp m -> DflA6a_8.GBR S p flush sp regs -> pre X ->
     exists R,
       mstepsF s6a_segs RNG (mkst regs (dstg_pc g) m s6a_rom) (mkst R (DflA6a_8.gb_test_pc flush X) m s6a_rom)
       /\ DflA6a_8.GBR S p flush sp R /\ (RefDeflateHdr5.blocks_cond X flush = false -> flush = 0 -> getr R 10 = zw 0)
       /\ (forall r : reg, reg_in r [10; 13]%bv = false -> getr R r = getr regs r)) ->
  DeflStgAX.dstg_stmtAX ROM mem S p zp ds flush ra sp RNG K AHEAPa L st LB g pre stg_blkG (fun _ => D_TRL)
    (fun _ _ => True).
Proof using AFA AHU AMEMCPY AMSET ARL ASL AST FREL GAFR GCFG GFAKE GGEO GLAF GRCA GRO GRW GRWS GSW GTOP GTT GW2 GW3 HATOP HF HFRAME HK96 HL HLIVE SMALLOC TALIGN TFBITS.
  intros g pre Hg HPRE TEST regs regs0 m1 m X P4 HDI (HAF & HFR & HSPL & _ & HHP) HREG Hpre.
  pose proof (HPRE X Hpre) as (HGT & HBC).
  pose proof (DflA6a_8.GBR_of_dreg S p flush sp g X regs Hg HREG) as HGR.
  destruct (TEST regs m1 m X HDI HAF HSPL HGR Hpre) as (R1 & Hms1 & HGR1 & Z10 & Hfr1).
  assert (K3 : getr R1 3 = getr regs 3) by exact (Hfr1 3%bv eq_refl).
  assert (K4 : getr R1 4 = getr regs 4) by exact (Hfr1 4%bv eq_refl).
  assert (P41 : getr R1 4 = zw RTlsA.RATP_A) by (rewrite K4; exact P4).
  cbv beta. unfold stg_blkG, Z_NO_FLUSH. rewrite blocks_eqG.
  unfold DflA6a_8.gb_test_pc in Hms1.
  destruct (RefDeflateHdr5.blocks_cond X flush) eqn:BC; try rewrite BC in Hms1; cbn [negb andb].
  - (* the call, then the rest at the anchor m0 *)
    destruct (HBC eq_refl) as (Hlv & Hsg & HSS & HPOK).
    destruct (gmem_keepG m1 m X HDI) as (TT & RO & SW & CS & _ & RWS & RCA).
    destruct (DflA6a_F.gb_callA ROM mem S p zp ds flush ra sp RNG K HA HF AHEAPa SMALLOC FREL L st LB
                SST SHU SRL SFA SSL AST AHU ARL AFA ASL R1 regs0 m1 m X HDI HAF HFR HSPL HHP
                (conj GFAKE (conj TT (conj RO (conj SW (conj GAFR (conj HATOP (conj GTOP (conj GLAF (conj HLIVE
                   (conj RWS (conj GW2 (conj GW3 (conj RCA GGEO)))))))))))))
                HGR1 P41 (conj Hlv (conj Hsg (conj RO CS))) HSS)
      as (R2 & M2 & m1' & m0 & Hms2 & (A10 & HGK2 & A3 & A4 & Hag1 & Hkp1 & Hag0 & G0 & HA0 & HDI0 & HAF2 & HFR2
                                        & HSPL2 & HHP2)).
    pose proof HDI0 as (HB0 & _ & _).
    pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB0) as (_ & _ & _ & _ & _ & _ & _ & HGR2).
    pose proof (DflA6a_9.rwin_growA m0 M2 HD (2 * hs) (DflA6a_9.rwin_growA mem m0 HD (2 * hs) GRW G0) HGR2) as HRW2.
    destruct (DflA6a_F.post_callA ROM m0 S p zp ds flush ra sp RNG K HA0 HF AHEAPa L st LB TFBITS AMEMCPY TALIGN AMSET
                CI HFRAME HATOP HLIVE HK96 regs0 m1' R2 M2 _ _ HDI0 HAF2 HFR2 HSPL2 HHP2 HGK2 A10 HRW2 HPOK)
      as (R3 & M3 & Hms3 & HDI3 & HAF3 & HFR3 & HSPL3 & HHP3 & B3 & B4 & Hpost).
    exists R3, M3, m1', m0.
    split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]|].
    split; [exact Hag1|]. split; [exact Hkp1|]. split; [exact (conj Hag0 (conj G0 HA0))|]. split; [exact HDI3|].
    split; [rewrite B3, A3; exact K3|]. split; [rewrite B4, A4; exact K4|].
    revert Hpost.
    destruct (snd (DflA6a_F.post_res flush (snd (run_compress_func X flush)) (fst (run_compress_func X flush))))
      as [rc0|]; intros Hpost.
    + destruct Hpost as (Q2 & Q10).
      split; [exact HAF3|]. split; [exact HFR3|]. split; [exact HHP3|]. split; [exact Q2 | exact Q10].
    + split; [split; [exact HAF3|]; split; [exact HFR3|]; split; [exact HSPL3|];
              split; [intros Hc; discriminate Hc | exact HHP3]|].
      split; [exact Hpost | exact I].
  - (* the test fails: Z_OK at the epilogue (no flush) or D_TRL, at mem *)
    pose proof (Z10 eq_refl) as Z10'.
    destruct (flush =? 0) eqn:F0; try rewrite F0 in Hms1; cbn [fst snd].
    + pose proof (proj1 (Z.eqb_eq _ _) F0) as F0'.
      exists R1, m, m1, mem.
      split; [exact Hms1|]. split; [apply agree_out_refl|]. split; [apply KeepA6a.keep_reflA|].
      split; [split; [apply agree_out_refl | split; [intros x Hx; exact Hx | exact HA]]|].
      split; [exact HDI|]. split; [exact K3|]. split; [exact K4|].
      split; [exact HAF|]. split; [exact HFR|]. split; [exact HHP|].
      destruct HGR1 as (Q2 & _). split; [exact Q2 | exact (Z10' F0')].
    + exists R1, m, m1, mem.
      split; [exact Hms1|]. split; [apply agree_out_refl|]. split; [apply KeepA6a.keep_reflA|].
      split; [split; [apply agree_out_refl | split; [intros x Hx; exact Hx | exact HA]]|].
      split; [exact HDI|]. split; [exact K3|]. split; [exact K4|].
      split; [split; [exact HAF|]; split; [exact HFR|]; split; [exact HSPL|];
              split; [intros Hc; discriminate Hc | exact HHP]|].
      split; [|exact I].
      destruct HGR1 as (Q2 & Q21 & Q19 & Q8 & Q11 & Q12 & _).
      unfold dregA, dreg_of. intros r v Hin. cbn [app In] in Hin.
      destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]]]; injection Hin as <- <-; assumption.
Qed.

(** * ST_BLK and ST_BLKF (DeflStgAX form, unit-d's stg_blkA, next D_TRL, post True) *)
Theorem st_blkA : DeflStgAX.dstg_stmtAX ROM mem S p zp ds flush ra sp RNG K AHEAPa L st LB D_BLK G4PRE stg_blkG
  (fun _ => D_TRL) (fun _ _ => True).
Proof using AFA AHU AMEMCPY AMSET ARL ASL AST FREL GAFR GCFG GFAKE GGEO GLAF GRCA GRO GRW GRWS GSW GTOP GTT GW2 GW3 HATOP HF HFRAME HK96 HL HLIVE SMALLOC TALIGN TFBITS.
  apply st_genG; [left; reflexivity | intros X H; exact H |].
  intros regs m1 m X HDI HAF HSPL HGR (HGT & _).
  exact (DflA6a_8.gb_testA ROM mem S p zp ds flush ra sp RNG K HA HF regs m1 m X HDI HAF HSPL HGR HGT).
Qed.

Theorem st_blkfA : DeflStgAX.dstg_stmtAX ROM mem S p zp ds flush ra sp RNG K AHEAPa L st LB D_BLKF
  (fun X => ds_status X = FINISH_STATE /\ cs_avail_in (ds_strm X) = 0 /\ G4PRE X) stg_blkG
  (fun _ => D_TRL) (fun _ _ => True).
Proof using AFA AHU AMEMCPY AMSET ARL ASL AST FREL GAFR GCFG GFAKE GGEO GLAF GRCA GRO GRW GRWS GSW GTOP GTT GW2 GW3 HATOP HF HFRAME HK96 HL HLIVE SMALLOC TALIGN TFBITS.
  apply st_genG; [right; reflexivity | intros X (_ & _ & H); exact H |].
  intros regs m1 m X HDI HAF HSPL HGR (_ & A0 & HGT & _).
  exact (DflA6a_8.gb_testfA ROM mem S p zp ds flush ra sp RNG K HA HF regs m1 m X HDI HAF HSPL HGR HGT A0).
Qed.

(** * G6's form: unit-d's pre P_BLKA (DeflPreA: Defl6x_G.bsafe_f CSAFE ds flush) for both stages, given that the
    call's SAFE (CSAFE) gives the dispatched function's SAFE *)
Lemma bd_stg_eqG : forall X, Defl6h_M.bd_stg flush X = DflA6a_E.bd_stgA flush X.
Proof using .
  intros X. unfold Defl6h_M.bd_stg, DflA6a_E.bd_stgA.
  destruct (flush =? 1); [reflexivity|]. destruct (flush =? 5); [reflexivity|]. cbn [negb].
  destruct (flush =? 3); reflexivity.
Qed.

Lemma fp_preG : forall X, Defl6_M_free.fp_pre6 PBL X -> FlushPendF6a.fp_preA ds X.
Proof using rc.
  intros X H. unfold Defl6_M_free.fp_pre6 in H. unfold FlushPendF6a.fp_preA. cbv zeta in *.
  destruct H as (B & P1 & P2 & P3 & P4 & A1 & T1).
  split; [exact B|]. split; [exact P1|]. split; [exact P2|]. split; [exact P3|].
  split; [| split; [lia | exact T1]].
  (* fp_len = min (avail_out, wrap32 pending), and pending < 2 ^ 31 *)
  unfold DeflM.fp_len. cbv zeta.
  rewrite (wrap32_id (ds_pending (tr_flush_bits X))) by lia.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm (tr_flush_bits X))) (ds_pending (tr_flush_bits X))) as [Hl|Hl];
    cbv iota; lia.
Qed.

Variable CSAFE : deflate_state -> Z -> Prop.
Hypothesis HCSAFE : forall X f, CSAFE X f -> DflA6a_F.strat_safeA SST SHU SRL SFA SSL X f.

Lemma g4pre_ofG : forall X, Defl6x_G.bsafe_f CSAFE ds flush X -> G4PRE X.
Proof using HCSAFE rc.
  intros X H. unfold Defl6x_G.bsafe_f in H. cbv zeta in H.
  destruct H as (_ & Hai & Hlk & Hst & Hlv & Hsg & Hbc & _).
  split; [exact (conj Hai (conj Hlk Hst))|].
  intros BC. destruct (Hbc BC) as (Hcs & Hao & Hbd).
  split; [exact Hlv|]. split; [lia|]. split; [exact (HCSAFE X flush Hcs)|].
  unfold DflA6a_F.POSTOK. split; [exact Hao|].
  intros Hbs. destruct (Hbd Hbs) as (_ & Hta & Htsb & Hfp & Hao2 & Hla).
  unfold Defl6x_G.X6ff, Defl6x_G.X6df in Hfp, Hao2. rewrite bd_stg_eqG in Hfp, Hao2.
  split; [exact Hta|]. split; [exact Htsb|]. split; [exact Hla|]. split; [exact (fp_preG _ Hfp) | exact Hao2].
Qed.

Theorem st_blkH : DeflStgAX.dstg_stmtAX ROM mem S p zp ds flush ra sp RNG K AHEAPa L st LB D_BLK
  (Defl6x_G.bsafe_f CSAFE ds flush) stg_blkG (fun _ => D_TRL) (fun _ _ => True).
Proof using AFA AHU AMEMCPY AMSET ARL ASL AST FREL GAFR GCFG GFAKE GGEO GLAF GRCA GRO GRW GRWS GSW GTOP GTT GW2 GW3 HATOP HCSAFE HF HFRAME HK96 HL HLIVE SMALLOC TALIGN TFBITS.
  intros regs regs0 m1 m X P4 HDI HAF HREG Hpre.
  exact (st_blkA regs regs0 m1 m X P4 HDI HAF HREG (g4pre_ofG X Hpre)).
Qed.

Theorem st_blkfH : DeflStgAX.dstg_stmtAX ROM mem S p zp ds flush ra sp RNG K AHEAPa L st LB D_BLKF
  (fun X => ds_status X = FINISH_STATE /\ cs_avail_in (ds_strm X) = 0 /\ Defl6x_G.bsafe_f CSAFE ds flush X) stg_blkG
  (fun _ => D_TRL) (fun _ _ => True).
Proof using AFA AHU AMEMCPY AMSET ARL ASL AST FREL GAFR GCFG GFAKE GGEO GLAF GRCA GRO GRW GRWS GSW GTOP GTT GW2 GW3 HATOP HCSAFE HF HFRAME HK96 HL HLIVE SMALLOC TALIGN TFBITS.
  intros regs regs0 m1 m X P4 HDI HAF HREG (E6 & A0 & Hpre).
  exact (st_blkfA regs regs0 m1 m X P4 HDI HAF HREG (conj E6 (conj A0 (g4pre_ofG X Hpre)))).
Qed.

End Walk.
End FXG.

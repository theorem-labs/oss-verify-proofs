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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_Y.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflChainA_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflChainA.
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



Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock) (CI : list (Z * Z)).
Hypothesis HFRAME : FrameHeapA.aheap_frame_a AHEAPa CI.

Local Abbreviation FB3SPL := (DflA6a_3.FB3SPL S p flush sp).
(* both: DflA6a_4 is not made (the front calls flush_pending); the registers before the call are       's *)
Local Abbreviation FIREGS := (DflA6a_5.FIREGS S p sp).
Local Abbreviation HEAP := (AHEAPa L RNG st LB).

(** * The heap, kept by every run of the front: what changes lies in the stack window and the kit's regions *)
Lemma heap_keepD : forall m1 M X,
  AHEAPa L RNG st LB mem -> RunConst.ATOP + 4096 + K <= sp -> DeflBlkApiF6a.lz_live LB S p zp ds ->
  agree_out [(SP, 256)] mem m1 -> DI m1 M X -> HEAP M.
Proof using HA HFRAME.
  intros m1 M X HHP HAT HLV Hag1 HDI.
  pose proof HDI as (HB & HR & HS3).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & _ & _ & HGR0).
  pose proof HR as (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _ & _) & HC).
  pose proof HC as (_ & _ & _ & _ & Eout & Hao & _).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO in HHI.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. unfold DEFL_FR6a in HFK.
  set (ol := Z.of_nat (length (cs_out_rev (ds_strm X)))) in *.
  assert (HagO : agree_out (ZRFo K S sp p zp ds ol) mem M).
  { eapply agree_out_trans.
    - eapply agree_out_weaken; [exact Hag1|]. unfold ZRFo. cbn [in_franges]. intros x Hx. lia.
    - eapply agree_out_weaken; [exact HAG|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.GDo, ZRFo, DEFL_FR6a, ds6_SIZE, zsl_SIZE. cbn [in_franges]. intros x Hx. lia. }
  apply (HFRAME L RNG st LB mem M (DStA6a_Y.lz_ivlsA (ZRFo K S sp p zp ds ol)) HHP).
  - exact (DStA6a_Y.munch_of_agreeA _ _ _ HagO).
  - exact (ShadowKitA.wmono_grow s6a_segs mem M HGR0).
  - apply (DStA6a_Y.forall_ivlsA (AMalloc_iface.aclient_range CI LB (RunConst.ATOP + 4096))).
    apply (DStA6a_Y.lz_client_rngA CI LB K S sp p zp ds ol); [exact HAT | lia | subst ol; lia | exact HLV].
Qed.

(** * The front's end, from any point: the rest of the run to the stage entry or the epilogue, and the facts there *)
Definition FEND (regs0 : bvmap 5 word) (m1a : word -> option byte) (R0 : bvmap 5 word) (pc : word)
    (m : word -> option byte) (r : deflate_state * option Z) : Prop :=
  exists R M m1,
    mstepsF s6a_segs RNG (mkst R0 pc m s6a_rom)
      (mkst R (match snd r with None => dstg_pc (DeflChainA_M.nx_front (fst r)) | Some _ => pc_epiA end) M s6a_rom)
    /\ agree_out [(SP, 256)] m1a m1 /\ DI m1 M (fst r)
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4
    /\ match snd r with
       | None => AFD S p zp ds flush sp RNG K AHEAPa L st LB (DeflChainA_M.nx_front (fst r)) M regs0
                 /\ dregA S p flush sp (DeflChainA_M.nx_front (fst r)) (fst r) R
       | Some rc => AF M /\ FRMSD sp M regs0 /\ HEAP M /\ getr R 2 = zw SP /\ getr R 10 = zw rc
       end.

Lemma fend_trans : forall regs0 m1a m1b R0 pc0 m0 R1 pc1 m' r,
  mstepsF s6a_segs RNG (mkst R0 pc0 m0 s6a_rom) (mkst R1 pc1 m' s6a_rom) -> agree_out [(SP, 256)] m1a m1b ->
  getr R1 3 = getr R0 3 -> getr R1 4 = getr R0 4 -> FEND regs0 m1b R1 pc1 m' r -> FEND regs0 m1a R0 pc0 m0 r.
Proof using .
  intros regs0 m1a m1b R0 pc0 m0 R1 pc1 m' r Hms Hag K3 K4 (R & M & m1 & Hms2 & Hag2 & HDI & K3' & K4' & Hpost).
  exists R, M, m1. split; [eapply mstepsF_trans; [exact Hms | exact Hms2]|].
  split; [eapply agree_out_trans; [exact Hag | exact Hag2]|]. split; [exact HDI|].
  split; [rewrite K3'; exact K3|]. split; [rewrite K4'; exact K4 | exact Hpost].
Qed.

Lemma nx_front_eqD : forall X, DeflChainA_M.nx_front X = DflA6a_5.dfront_nxA X.
Proof using . intros X. unfold DeflChainA_M.nx_front, DflA6a_5.dfront_nxA, INIT_STATE, FINISH_STATE. reflexivity. Qed.

(** * What the front's runs leave alone: the write set ZRFo against the call's memory, RELRO, z_errmsg's shadow *)
Lemma zrfo_keepD : forall m1 M X,
  agree_out [(SP, 256)] mem m1 -> DI m1 M X ->
  agree_out (ZRFo K S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem M
  /\ Z.of_nat (length (cs_out_rev (ds_strm X))) <= OLEN0 + AV0.
Proof using HA.
  intros m1 M X Hag1 HDI.
  pose proof HDI as (HB & HR & HS3).
  pose proof HR as (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _ & _) & HC).
  pose proof HC as (_ & _ & _ & _ & Eout & Hao & _).
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. unfold DEFL_FR6a in HFK.
  split; [| lia].
  eapply agree_out_trans.
  - eapply agree_out_weaken; [exact Hag1|]. unfold ZRFo. cbn [in_franges]. intros x Hx. lia.
  - eapply agree_out_weaken; [exact HAG|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.GDo, ZRFo, DEFL_FR6a, ds6_SIZE, zsl_SIZE. cbn [in_franges]. intros x Hx. lia.
Qed.

Lemma relro_keepD : forall m1 M X,
  DeflPremA.relro_noneA mem -> agree_out [(SP, 256)] mem m1 -> DI m1 M X -> DeflPremA.relro_noneA M.
Proof using HL.
  intros m1 M X HRO Hag1 HDI.
  destruct (zrfo_keepD m1 M X Hag1 HDI) as (HagO & Hle).
  intros i Hi. unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi.
  rewrite (HagO (Mem.wa i)); [apply HRO; unfold ABase.ARELRO_LO, ABase.ARELRO_HI; lia|].
  change (Mem.wa i) with (zw i). rewrite u_zw_small by lia.
  intros Hin. apply (zrh_img _ _ _ _ _ _ _ HL i); [| unfold IMG6A_LO, IMG6A_HI; lia].
  unfold ZRFo in Hin. unfold ZRF. cbn [in_franges] in Hin |- *.
  destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]; [left | do 1 right; left | do 2 right; left | do 3 right; left
    | do 4 right; left | do 5 right; left | do 6 right; left | do 7 right; left]; unfold ds6_SIZE, zsl_SIZE in *; lia.
Qed.

Lemma zerr_keepD : forall m1 M X,
  shz0 s6a_segs mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 80 -> agree_out [(SP, 256)] mem m1 -> DI m1 M X -> shz0 s6a_segs M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 80.
Proof using HA.
  intros m1 M X HZE Hag1 HDI.
  destruct (zrfo_keepD m1 M X Hag1 HDI) as (HagO & Hle).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  eapply ShadowE1.shz0_agree; [exact HagO | | exact HZE].
  apply DeflKitA6a.nogap_apart_shadow; [| lia | lia | lia].
  intros x Hx. pose proof (DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  unfold ZRFo in Hx. cbn [in_franges] in Hx. unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in *.
  destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]];
    [clear - Hx A0 | clear - Hx A1 | clear - Hx A2 | clear - Hx A3 | clear - Hx A4 | clear - Hx A5 | clear - Hx A6
    | clear - Hx A7 Hle]; lia.
Qed.

(* the front's exits are not header stages *)
Lemma nx_hdrD : forall X, dhdr (DflA6a_5.dfront_nxA X) = false.
Proof using . intros X. unfold DflA6a_5.dfront_nxA. destruct (_ =? 42); [reflexivity|]. destruct (_ =? 666); reflexivity. Qed.

Local Ltac heap_tac HHP HAT HLV :=
  match goal with
  | Hag : agree_out [(SP, 256)] mem ?mb, Hag' : agree_out [(SP, 256)] ?mb ?mc, HD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mc ?M ?X
    |- HEAP ?M => exact (heap_keepD mc M X HHP HAT HLV (agree_out_trans _ _ _ _ Hag Hag') HD)
  | Hag : agree_out [(SP, 256)] mem ?mc, HD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mc ?M ?X
    |- HEAP ?M => exact (heap_keepD mc M X HHP HAT HLV Hag HD)
  end.

(** * +0x384 -> the end (FK) *)
Lemma seg468D : forall (regs0 R0 : bvmap 5 word) m1b m Xs,
  AHEAPa L RNG st LB mem -> RunConst.ATOP + 4096 + K <= sp -> DeflBlkApiF6a.lz_live LB S p zp ds ->
  agree_out [(SP, 256)] mem m1b -> DI m1b m Xs -> AF m -> FRMSD sp m regs0 -> FB3SPL m ->
  DflA6a_5.FKREGS S p flush sp R0 ->
  0 <= ds_status Xs < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm Xs) < 2 ^ 31 ->
  DeflPremA.relro_noneA m -> shz0 s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 80 -> zp_msg zp (MSG_ERR Z_BUF_ERROR) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__7 ->
  FEND regs0 m1b R0 ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x384)) : word) m
    (if (ds_status Xs =? FINISH_STATE) && negb (cs_avail_in (ds_strm Xs) =? 0)
     then (set_strm Xs (cset_msg (ds_strm Xs) (MSG_ERR Z_BUF_ERROR)), Some Z_BUF_ERROR) else (Xs, None)).
Proof using HA HF HFRAME.
  intros regs0 R0 m1b m Xs HHP HAT HLV Hag HDI HAF HFR HSPL HRG Hst Hai HRO HZE Emsg.
  unfold FINISH_STATE.
  destruct (Z.eqb_spec (ds_status Xs) 666) as [E666|N666].
  - destruct (Z.eqb_spec (cs_avail_in (ds_strm Xs)) 0) as [A0|A0]; cbn [andb negb fst snd].
    + destruct (DflA6a_5.fk_stgA ROM mem S p zp ds flush ra sp RNG K HA HF R0 regs0 m1b m Xs HDI HAF HFR HSPL HRG Hst Hai
                  (fun _ => A0)) as (R & M & m1' & Hms & HDI' & HAF' & HFR' & HSPL' & Hag' & Hdr & Hfr).
      exists R, M, m1'. rewrite nx_front_eqD. split; [exact Hms|].
      split; [exact Hag'|]. split; [exact HDI'|]. split; [apply Hfr; reflexivity|]. split; [apply Hfr; reflexivity|].
      split; [| exact Hdr].
      split; [exact HAF'|]. split; [exact HFR'|]. split; [exact HSPL'|].
      split; [rewrite nx_hdrD; intros Hc; discriminate Hc | heap_tac HHP HAT HLV].
    + destruct (DflA6a_5.fk_errA ROM mem S p zp ds flush ra sp RNG K HA HF R0 regs0 m1b m Xs HDI HAF HFR HSPL HRG
                  E666 ltac:(lia) HRO HZE Emsg)
        as (R & M & m1' & Hms & HDI' & HAF' & HFR' & Hag' & R2 & R10 & K3 & K4).
      exists R, M, m1'. split; [exact Hms|].
      split; [exact Hag'|]. split; [exact HDI'|]. split; [exact K3|]. split; [exact K4|].
      split; [exact HAF'|]. split; [exact HFR'|]. split; [heap_tac HHP HAT HLV|]. split; [exact R2 | exact R10].
  - cbn [andb negb fst snd].
    destruct (DflA6a_5.fk_stgA ROM mem S p zp ds flush ra sp RNG K HA HF R0 regs0 m1b m Xs HDI HAF HFR HSPL HRG Hst Hai
                (fun E => False_ind _ (N666 E))) as (R & M & m1' & Hms & HDI' & HAF' & HFR' & HSPL' & Hag' & Hdr & Hfr).
    exists R, M, m1'. rewrite nx_front_eqD. split; [exact Hms|].
    split; [exact Hag'|]. split; [exact HDI'|]. split; [apply Hfr; reflexivity|]. split; [apply Hfr; reflexivity|].
    split; [| exact Hdr].
    split; [exact HAF'|]. split; [exact HFR'|]. split; [exact HSPL'|].
    split; [rewrite nx_hdrD; intros Hc; discriminate Hc | heap_tac HHP HAT HLV].
Qed.

(** * +0x380 (pending = 0) -> the end (FJ, then FK). The both code holds avail_in in a3 there *)
Lemma seg_rankD : forall (regs0 R0 : bvmap 5 word) m1b m Xp (lf : Z),
  AHEAPa L RNG st LB mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 + K <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflBlkApiF6a.lz_live LB S p zp ds ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.relro_noneA mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 80 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_msg zp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_ERR OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__7 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP, 256)] mem m1b -> DI m1b m Xp -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 -> FB3SPL m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_5.FJREGS S p flush sp R0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lf -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Xp)) ->
  - 2 ^ 30 <= lf < 2 ^ 30 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Xp) < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status Xp < 2 ^ 31 ->
  FEND regs0 m1b R0 ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x380)) : word) m
    (if (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Xp) =? 0) && (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.RANK flush <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.RANK lf) && negb (flush =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_FINISH)
     then (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm Xp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_msg (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Xp) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_ERR OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR)), Some OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR)
     else if (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status Xp =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.FINISH_STATE) && negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Xp) =? 0)
          then (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm Xp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_msg (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Xp) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_ERR OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR)), Some OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR) else (Xp, None)).
Proof using HF HFRAME HL.
  intros regs0 R0 m1b m Xp lf HHP HAT HLV HRO0 HZE0 Emsg Hag HDI HAF HFR HSPL HRG P10 P13 Hlf Hai Hst.
  pose proof (relro_keepD m1b m Xp HRO0 Hag HDI) as HRO. pose proof (zerr_keepD m1b m Xp HZE0 Hag HDI) as HZE.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  destruct ((cs_avail_in (ds_strm Xp) =? 0) && (RANK flush <=? RANK lf) && negb (flush =? Z_FINISH)) eqn:Ec.
  - apply andb_prop in Ec as [Ec E4]. apply andb_prop in Ec as [E0 Erk].
    apply Z.eqb_eq in E0. apply Z.leb_le in Erk. apply negb_true_iff, Z.eqb_neq in E4. unfold Z_FINISH in E4.
    rewrite E0 in P13.
    destruct (DflA6a_5.fj_errA ROM mem S p zp ds flush ra sp RNG K HA HF R0 regs0 m1b m Xp lf HDI HAF HFR HSPL HRG P10 P13
                Hlf E4 Erk HRO HZE Emsg) as (R & M & Hms & HDI' & HAF' & HFR' & R2 & R10 & K3 & K4).
    exists R, M, m1b. cbn [fst snd]. split; [exact Hms|]. split; [apply agree_out_refl|]. split; [exact HDI'|].
    split; [exact K3|]. split; [exact K4|]. split; [exact HAF'|]. split; [exact HFR'|].
    split; [exact (heap_keepD m1b M _ HHP HAT HLV Hag HDI') | split; [exact R2 | exact R10]].
  - assert (Hgo : cs_avail_in (ds_strm Xp) <> 0 \/ flush = 4 \/ RANK lf < RANK flush).
    { destruct (Z.eqb_spec (cs_avail_in (ds_strm Xp)) 0) as [A0|A0]; [|left; exact A0].
      destruct (Z.leb_spec (RANK flush) (RANK lf)) as [Rk|Rk]; [|right; right; exact Rk].
      destruct (Z.eqb_spec flush Z_FINISH) as [F4|F4]; [right; left; exact F4|].
      cbn [andb negb] in Ec. discriminate Ec. }
    destruct (DflA6a_5.fj_goA ROM mem S p zp ds flush ra sp RNG K HA R0 m lf (cs_avail_in (ds_strm Xp)) HSPL HRG P10 P13
                Hlf Hai Hgo) as (R1 & Hms1 & HFK1 & Hfr1).
    apply (fend_trans regs0 m1b m1b R0 _ m R1 _ m _ Hms1 (agree_out_refl _ _)
             ltac:(apply Hfr1; reflexivity) ltac:(apply Hfr1; reflexivity)).
    apply seg468D; assumption.
Qed.

(** * The flush_pending call (pending <> 0) -> the end (the call, FI, then FK or the Z_OK return). The both code
    calls flush_pending (ra = +0x2e0); the ASan image ran _tr_flush_bits and an inline flush *)
Lemma seg_flushD : forall (regs0 R0 : bvmap 5 word) m1b m Xp,
  AHEAPa L RNG st LB mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 + K <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflBlkApiF6a.lz_live LB S p zp ds ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.relro_noneA mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 80 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_msg zp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_ERR OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__7 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP, 256)] mem m1b -> DI m1b m Xp -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 -> FB3SPL m ->
  FIREGS R0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2e0)) : word) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_6.fpf_pre ds Xp -> FR + 112 + 4096 <= K ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.flush_pending Xp)) < 2 ^ 31 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.flush_pending Xp) < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.flush_pending Xp)) < 2 ^ 31 ->
  FEND regs0 m1b R0 ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending) : word) m
    (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.flush_pending Xp)) =? 0 then (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_last_flush (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.flush_pending Xp) (-1), Some OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_OK)
     else if (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.flush_pending Xp) =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.FINISH_STATE) && negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.flush_pending Xp)) =? 0)
          then (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.flush_pending Xp) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_msg (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.flush_pending Xp)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_ERR OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR)), Some OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR)
          else (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.flush_pending Xp, None)).
Proof using AMEMCPY HF HFRAME HL TFBITS.
  intros regs0 R0 m1b m Xp HHP HAT HLV HRO0 HZE0 Emsg Hag HDI HAF HFR HSPL HK P10 P1 Hfp KFP Hav Hst Hai.
  destruct (DflA6a_6.fp_frontA ROM mem S p zp ds flush ra sp RNG K HA HF TFBITS AMEMCPY R0 regs0 m1b m Xp
              HDI HAF HFR HSPL HK P10 P1 Hfp KFP)
    as (R1 & M1 & m1' & Hms1 & HDI1 & HAF1 & HFR1 & HSPL1 & Hag1 & FK1 & K3 & K4).
  set (Xs := flush_pending Xp) in *.
  pose proof (agree_out_trans _ _ _ _ Hag Hag1) as Hag01.
  apply (fend_trans regs0 m1b m1' R0 _ m R1 _ M1 _ Hms1 Hag1 K3 K4).
  destruct (Z.eqb_spec (cs_avail_out (ds_strm Xs)) 0) as [Z0|Z0]; cbn iota.
  - destruct (DflA6a_5.fi_zeroA ROM mem S p zp ds flush ra sp RNG K HA HF R1 regs0 m1' M1 Xs HDI1 HAF1 HFR1 HSPL1 FK1 Z0)
      as (R & M & Hms & HDI' & HAF' & HFR' & R10 & R2 & K3' & K4').
    exists R, M, m1'. cbn [fst snd]. split; [exact Hms|]. split; [apply agree_out_refl|]. split; [exact HDI'|].
    split; [exact K3'|]. split; [exact K4'|]. split; [exact HAF'|]. split; [exact HFR'|].
    split; [exact (heap_keepD m1' M _ HHP HAT HLV Hag01 HDI') | split; [exact R2 | exact R10]].
  - destruct (DflA6a_5.fi_goA ROM mem S p zp ds flush ra sp RNG K HA HF R1 m1' M1 Xs HDI1 HAF1 HSPL1 FK1 ltac:(lia))
      as (R2 & Hms2 & HFK2 & Hfr2).
    apply (fend_trans regs0 m1' m1' R1 _ M1 R2 _ M1 _ Hms2 (agree_out_refl _ _)
             ltac:(apply Hfr2; reflexivity) ltac:(apply Hfr2; reflexivity)).
    pose proof (relro_keepD m1' M1 Xs HRO0 Hag01 HDI1) as HRO1. pose proof (zerr_keepD m1' M1 Xs HZE0 Hag01 HDI1) as HZE1.
    apply seg468D; assumption.
Qed.

(** * The model's front in the order the code tests it *)
Definition front_altA : deflate_state * option Z :=
  if (ds_status ds =? 666) && negb (flush =? 4)
  then (set_strm ds (cset_msg (ds_strm ds) (MSG_ERR Z_STREAM_ERROR)), Some Z_STREAM_ERROR)
  else if cs_avail_out (ds_strm ds) =? 0
  then (set_strm ds (cset_msg (ds_strm ds) (MSG_ERR Z_BUF_ERROR)), Some Z_BUF_ERROR)
  else
    if negb (ds_pending (set_last_flush ds flush) =? 0) then
      (if cs_avail_out (ds_strm (flush_pending (set_last_flush ds flush))) =? 0
       then (set_last_flush (flush_pending (set_last_flush ds flush)) (-1), Some Z_OK)
       else if (ds_status (flush_pending (set_last_flush ds flush)) =? FINISH_STATE)
               && negb (cs_avail_in (ds_strm (flush_pending (set_last_flush ds flush))) =? 0)
       then (set_strm (flush_pending (set_last_flush ds flush))
               (cset_msg (ds_strm (flush_pending (set_last_flush ds flush))) (MSG_ERR Z_BUF_ERROR)), Some Z_BUF_ERROR)
       else (flush_pending (set_last_flush ds flush), None))
    else
      (if (cs_avail_in (ds_strm (set_last_flush ds flush)) =? 0) && (RANK flush <=? RANK (ds_last_flush ds))
          && negb (flush =? Z_FINISH)
       then (set_strm (set_last_flush ds flush) (cset_msg (ds_strm (set_last_flush ds flush)) (MSG_ERR Z_BUF_ERROR)),
             Some Z_BUF_ERROR)
       else if (ds_status (set_last_flush ds flush) =? FINISH_STATE)
               && negb (cs_avail_in (ds_strm (set_last_flush ds flush)) =? 0)
       then (set_strm (set_last_flush ds flush) (cset_msg (ds_strm (set_last_flush ds flush)) (MSG_ERR Z_BUF_ERROR)),
             Some Z_BUF_ERROR)
       else (set_last_flush ds flush, None)).

Lemma front_altA_eq : deflateStateCheck ds = false -> 0 <= flush <= 5 -> DeflChainA_M.front_g flush ds = front_altA.
Proof using .
  intros Hc Hf. unfold DeflChainA_M.front_g, front_altA. rewrite Hc.
  replace (Z_BLOCK <? flush) with false by (symmetry; apply Z.ltb_ge; unfold Z_BLOCK; lia).
  replace (flush <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  cbn [orb]. unfold FINISH_STATE, Z_FINISH, err_return.
  destruct ((ds_status ds =? 666) && negb (flush =? 4)); [reflexivity|].
  destruct (cs_avail_out (ds_strm ds) =? 0); [reflexivity|].
  destruct (negb (ds_pending (set_last_flush ds flush) =? 0)).
  - destruct (cs_avail_out (ds_strm (flush_pending (set_last_flush ds flush))) =? 0); reflexivity.
  - destruct ((cs_avail_in (ds_strm (set_last_flush ds flush)) =? 0) && (RANK flush <=? RANK (ds_last_flush ds))
                && negb (flush =? 4)); reflexivity.
Qed.

(** * The front's premise: the model facts the walk reads, the two messages, RELRO and z_errmsg's shadow, the stack
    room for flush_pending (the both front calls it: one premise, FR + 112 + 4096 <= K), the heap and the client
    view of what the front writes *)
Definition DFPRE : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_2.dstat_anyA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status ds) /\ 0 < S /\ 0 < strm /\ 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_zalloc zp < 2 ^ 64 /\ 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_zfree zp < 2 ^ 64
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_3.FBPRE zp ds /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_3.FB3P ds /\ - 2 ^ 30 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_last_flush ds < 2 ^ 30
  /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending ds <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds) <> 0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_6.fpf_pre ds (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_last_flush ds flush)
      /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.flush_pending (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_last_flush ds flush))) < 2 ^ 31
      /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.flush_pending (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_last_flush ds flush)) < 2 ^ 31
      /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.flush_pending (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_last_flush ds flush))) < 2 ^ 31)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.relro_noneA mem /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 80
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_msg zp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_ERR OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_STREAM_ERROR) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__4 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_msg zp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_ERR OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__7
  /\ FR + 112 + 4096 <= K
  /\ AHEAPa L RNG st LB mem /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 + K <= sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflBlkApiF6a.lz_live LB S p zp ds.

(** * G0's front: unit-d's DeflChainA.dfront_stmtK *)
Theorem dfront_okA : DeflChainA.dfront_stmtK ROM mem S p zp ds flush ra sp RNG K AHEAPa L st LB DFPRE.
Proof using AMEMCPY HF HFRAME HL TFBITS.
  intros regs P10 P11 P2 P1 HPRE.
  destruct HPRE as (Hst & HS0 & Hstrm0 & Hza & Hzf & HFB & HFB3 & Hlf & Hfp & HRO0 & HZE0 & EmsgS & EmsgB & KFP
                    & HHP & HAT & HLV).
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  assert (Hdsc : deflateStateCheck ds = false).
  { unfold deflateStateCheck, INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE,
      FINISH_STATE.
    destruct Hst as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; reflexivity. }
  rewrite (front_altA_eq Hdsc Hfl).
  change (FEND regs mem regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate) : word) mem front_altA).
  (* FA *)
  destruct (DflA6a_2.fa_blkA ROM mem S p zp ds flush ra sp RNG K HA HF regs P10 P11 P2 P1 Hst HS0 Hstrm0 Hza Hzf)
    as (R0 & M0 & Hms0 & HDI0 & HAF0 & HFR0 & HFA & Hag0 & Hfr0).
  apply (fend_trans regs mem M0 regs _ mem R0 _ M0 _ Hms0 Hag0 ltac:(apply Hfr0; reflexivity)
           ltac:(apply Hfr0; reflexivity)).
  pose proof (relro_keepD M0 M0 ds HRO0 Hag0 HDI0) as HRO. pose proof (zerr_keepD M0 M0 ds HZE0 Hag0 HDI0) as HZE.
  unfold front_altA.
  destruct ((ds_status ds =? 666) && negb (flush =? 4)) eqn:Ef.
  - (* FINISH with flush <> Z_FINISH: ERR_RETURN(Z_STREAM_ERROR) *)
    apply andb_prop in Ef as [E666 F4]. apply Z.eqb_eq in E666. apply negb_true_iff, Z.eqb_neq in F4.
    destruct (DflA6a_3.fb_errA ROM mem S p zp ds flush ra sp RNG K HA HF R0 regs M0 M0 ds HDI0 HAF0 HFR0 HFA HFB F4 E666
                HRO HZE EmsgS)
      as (R & M & m1' & Hms & HDI1 & HAF1 & HFR1 & Hag1 & R2 & R10 & K3 & K4).
    exists R, M, m1'. cbn [fst snd].
    split; [exact Hms|]. split; [exact Hag1|]. split; [exact HDI1|]. split; [exact K3|]. split; [exact K4|].
    split; [exact HAF1|]. split; [exact HFR1|].
    split; [exact (heap_keepD m1' _ _ HHP HAT HLV (agree_out_trans _ _ _ _ Hag0 Hag1) HDI1)|].
    split; [exact R2 | exact R10].
  - assert (Hok : flush = 4 \/ ds_status ds <> 666).
    { destruct (Z.eqb_spec flush 4) as [F4|F4]; [left; exact F4|]. right. intros E.
      rewrite E in Ef. cbn in Ef. destruct (Z.eqb_spec flush 4); [contradiction | discriminate Ef]. }
    (* both: fb_okA stores the frame's slots, so the memory moves on (M1) *)
    destruct (DflA6a_3.fb_okA ROM mem S p zp ds flush ra sp RNG K HA HF R0 regs M0 M0 ds HDI0 HAF0 HFR0 HFA HFB Hok)
      as (R1 & M1 & m1a & Hms1 & HDI1 & HAF1 & HFR1 & HFBS & Hag1 & HFBR & Hfr1).
    apply (fend_trans regs M0 m1a R0 _ M0 R1 _ M1 _ Hms1 Hag1 ltac:(apply Hfr1; reflexivity)
             ltac:(apply Hfr1; reflexivity)).
    pose proof (agree_out_trans _ _ _ _ Hag0 Hag1) as Hag01.
    pose proof (relro_keepD m1a M1 ds HRO0 Hag01 HDI1) as HRO1. pose proof (zerr_keepD m1a M1 ds HZE0 Hag01 HDI1) as HZE1.
    destruct (cs_avail_out (ds_strm ds) =? 0) eqn:Eo.
    + (* avail_out = 0: ERR_RETURN(Z_BUF_ERROR) *)
      apply Z.eqb_eq in Eo.
      destruct (DflA6a_3.fb3_bufA ROM mem S p zp ds flush ra sp RNG K HA HF R1 regs m1a M1 ds HDI1 HAF1 HFR1 HFBS HFBR HFB3
                  Eo HRO1 HZE1 EmsgB) as (R & M & m1' & Hms & HDI2 & HAF2 & HFR2 & Hag2 & R2 & R10 & K3 & K4).
      exists R, M, m1'. cbn [fst snd].
      split; [exact Hms|]. split; [exact Hag2|]. split; [exact HDI2|]. split; [exact K3|]. split; [exact K4|].
      split; [exact HAF2|]. split; [exact HFR2|].
      split; [exact (heap_keepD m1' _ _ HHP HAT HLV (agree_out_trans _ _ _ _ Hag01 Hag2) HDI2)|].
      split; [exact R2 | exact R10].
    + apply Z.eqb_neq in Eo.
      destruct (DflA6a_3.fb3_goA ROM mem S p zp ds flush ra sp RNG K HA HF R1 regs m1a M1 ds HDI1 HAF1 HFR1 HFBS HFBR HFB3
                  Eo)
        as (R2 & M2 & m1' & Hms2 & HDI2 & HAF2 & HFR2 & HSPL2 & Hag2 & HR3 & A10z & A10p & Hfr2).
      pose proof (agree_out_trans _ _ _ _ Hag01 Hag2) as Hag02.
      pose proof HR3 as (Q11 & Q12 & Q2 & Q21 & Q13 & Q19 & Q23 & Q24 & Q8 & Q20 & Q22).
      change (ds_pending (set_last_flush ds flush)) with (ds_pending ds).
      destruct (Z.eqb_spec (ds_pending ds) 0) as [P0|P0]; cbn [negb]; cbn iota.
      * (* pending = 0: FJ, FK *)
        try rewrite (proj2 (Z.eqb_eq _ _) P0) in Hms2. try rewrite (proj2 (Z.eqb_eq _ _) P0) in A10z. cbn iota in Hms2.
        apply (fend_trans regs m1a m1' R1 _ M1 R2 _ M2 _ Hms2 Hag2 ltac:(apply Hfr2; reflexivity)
                 ltac:(apply Hfr2; reflexivity)).
        apply (seg_rankD regs R2 m1' M2 (set_last_flush ds flush) (ds_last_flush ds) HHP HAT HLV HRO0 HZE0 EmsgB Hag02
                 HDI2 HAF2 HFR2 HSPL2); [| exact (A10z eq_refl) | exact Q13 | exact Hlf | | ].
        -- unfold DflA6a_5.FJREGS, DflA6a_5.FIREGS. repeat split; assumption.
        -- destruct HFB as (Hai & _). exact Hai.
        -- destruct HFB as (_ & _ & _ & _ & Hst2). exact Hst2.
      * (* pending <> 0: the flush_pending call, FI, FK *)
        try rewrite (proj2 (Z.eqb_neq _ _) P0) in Hms2. try rewrite (proj2 (Z.eqb_neq _ _) P0) in A10p. cbn iota in Hms2.
        destruct (A10p eq_refl) as (B10 & B1).
        destruct (Hfp P0 Eo) as (Hfpp & Hav' & Hst' & Hai').
        apply (fend_trans regs m1a m1' R1 _ M1 R2 _ M2 _ Hms2 Hag2 ltac:(apply Hfr2; reflexivity)
                 ltac:(apply Hfr2; reflexivity)).
        apply (seg_flushD regs R2 m1' M2 (set_last_flush ds flush) HHP HAT HLV HRO0 HZE0 EmsgB Hag02 HDI2 HAF2 HFR2 HSPL2);
          try assumption.
        unfold DflA6a_5.FIREGS. repeat split; assumption.
Qed.

(** * G0's epilogue in unit-d's depi_stmtK form, with the saved ra a return address *)
Theorem depi_okA : forall R (regs0 : bvmap 5 word) M,
  AF M -> FRMSD sp M regs0 -> getr R 2 = zw SP -> ret_ok (getr regs0 1) ->
  exists R',
    mstepsF s6a_segs RNG (mkst R pc_epiA M s6a_rom) (mkst R' (getr regs0 1) M s6a_rom)
    /\ getr R' 2 = zw sp
    /\ (forall r : reg, reg_in r DeflChainA.SAVEDA = true -> getr R' r = getr regs0 r)
    /\ (forall r : reg, reg_in r (2%bv :: DeflChainA.SAVEDA) = false -> getr R' r = getr R r).
Proof using HA HF.
  intros R regs0 M _ HFR P2 Hret.
  destruct (DflA6a_1.epi_dA ROM mem S p zp ds flush ra sp RNG K HA HF R regs0 M HFR P2 Hret)
    as (R' & Hms & B2 & B1 & B8 & B9 & B18 & B19 & B20 & B21 & B22 & B23 & B24 & B25 & B26 & B27 & Hfr).
  exists R'. split; [exact Hms|]. split; [exact B2|]. split; [| exact Hfr].
  intros r Hr. pose proof (CalleeKits6_free.reg_enum r) as E. unfold CalleeKits6_free.all_regs in E. cbn [In] in E.
  repeat (destruct E as [<-|E]; [first [discriminate Hr | assumption] |]); destruct E.
Qed.

End Walk.
End FXG.

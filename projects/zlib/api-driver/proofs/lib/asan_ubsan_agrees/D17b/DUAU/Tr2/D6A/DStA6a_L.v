(* zlib 1.4 re-walk by mmap-port            (frame 320, DStA6a_1's 1.4 SPLA / HREGSA); was reloc14                                  *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflStWinF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_I. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_J. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_K.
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


Local Abbreviation AI0 := (cs_avail_in (ds_strm ds)).

(** * the model's deflate_stored_used, case by case (U's DSU, by the kernel's lazy conversion) *)
Definition UWSA (s : deflate_state) : deflate_state :=
  let s := set_matches s 2 in
  let st := ds_strm s in
  let s := set_window s (arr_upd (ds_window s) 0 (arr_slice (cs_input st) (cs_next_in st - ds_w_size s) (ds_w_size s))) in
  let s := set_strstart s (ds_w_size s) in
  set_insert s (ds_strstart s).

Definition USLIDEA (s : deflate_state) : deflate_state :=
  let s := set_strstart s (ds_strstart s - ds_w_size s) in
  let s := set_window s (arr_blit (ds_window s) 0 (ds_window s) (ds_w_size s) (ds_strstart s)) in
  let s := if Z.ltb (ds_matches s) 2 then set_matches s (ds_matches s + 1) else s in
  if Z.ltb (ds_strstart s) (ds_insert s) then set_insert s (ds_strstart s) else s.

Definition UCOPYA (s : deflate_state) (used : Z) : deflate_state :=
  let st := ds_strm s in
  let s := set_window s (arr_upd (ds_window s) (ds_strstart s) (arr_slice (cs_input st) (cs_next_in st - used) used)) in
  let s := set_strstart s (ds_strstart s + used) in
  set_insert s (ds_insert s + MIN used (wrap32 (ds_w_size s - ds_insert s))).

Definition SBSA (s : deflate_state) : deflate_state := set_block_start s (ds_strstart s).

Definition DSUA (s : deflate_state) (used : Z) : deflate_state :=
  DStA6a_K.u9_st (if negb (Z.eqb used 0) then
           SBSA (if Z.leb (ds_w_size s) used then UWSA s
                 else UCOPYA (if Z.leb (ds_window_size s - ds_strstart s) used then USLIDEA s else s) used)
         else s).

(* the unifier (reflexivity) hangs comparing the model's let nests; the kernel's lazy conversion at Qed does not *)
Local Ltac kref := match goal with |- ?a = _ => exact_no_check (eq_refl a) end.

Lemma dsu_splitA : forall s used, deflate_stored_used s used = DSUA s (wrap32 (used - cs_avail_in (ds_strm s))).
Proof using . intros s used. kref. Qed.

Lemma used_dsuA : forall X, 0 <= AI0 - cs_avail_in (ds_strm X) < 2 ^ 32 ->
  deflate_stored_used X AI0 = DSUA X (AI0 - cs_avail_in (ds_strm X)).
Proof using . intros X H. rewrite dsu_splitA, wrap32_mod, (Z.mod_small (AI0 - cs_avail_in (ds_strm X))) by lia. reflexivity. Qed.

Lemma used_eq_zeroA : forall X, AI0 - cs_avail_in (ds_strm X) = 0 -> deflate_stored_used X AI0 = DStA6a_K.u9_st X.
Proof using . intros X H. rewrite used_dsuA by lia. rewrite H. kref. Qed.

Lemma used_eq_wsA : forall X, AI0 - cs_avail_in (ds_strm X) <> 0 -> ds_w_size X <= AI0 - cs_avail_in (ds_strm X) ->
  0 <= AI0 - cs_avail_in (ds_strm X) < 2 ^ 32 -> deflate_stored_used X AI0 = DStA6a_K.u9_st (SBSA (UWSA X)).
Proof using .    
  intros X U0 U1 U2. rewrite used_dsuA by lia. unfold DSUA.
  rewrite (proj2 (Z.eqb_neq _ 0) U0), (proj2 (Z.leb_le _ _) U1). kref.
Qed.

Lemma used_eq_copyA : forall X, AI0 - cs_avail_in (ds_strm X) <> 0 -> AI0 - cs_avail_in (ds_strm X) < ds_w_size X ->
  0 <= AI0 - cs_avail_in (ds_strm X) < 2 ^ 32 -> AI0 - cs_avail_in (ds_strm X) < ds_window_size X - ds_strstart X ->
  deflate_stored_used X AI0 = DStA6a_K.u9_st (SBSA (UCOPYA X (AI0 - cs_avail_in (ds_strm X)))).
Proof using .    
  intros X U0 U1 U2 Hsl. rewrite used_dsuA by lia. unfold DSUA.
  rewrite (proj2 (Z.eqb_neq _ 0) U0), (proj2 (Z.leb_gt _ _) U1), (proj2 (Z.leb_gt _ _) Hsl). kref.
Qed.

Lemma used_eq_slideA : forall X, AI0 - cs_avail_in (ds_strm X) <> 0 -> AI0 - cs_avail_in (ds_strm X) < ds_w_size X ->
  0 <= AI0 - cs_avail_in (ds_strm X) < 2 ^ 32 -> ds_window_size X - ds_strstart X <= AI0 - cs_avail_in (ds_strm X) ->
  deflate_stored_used X AI0 = DStA6a_K.u9_st (SBSA (UCOPYA (USLIDEA X) (AI0 - cs_avail_in (ds_strm X)))).
Proof using .    
  intros X U0 U1 U2 Hsl. rewrite used_dsuA by lia. unfold DSUA.
  rewrite (proj2 (Z.eqb_neq _ 0) U0), (proj2 (Z.leb_gt _ _) U1), (proj2 (Z.leb_le _ _) Hsl). kref.
Qed.

Lemma upd_slice_getA : forall (w a : arr) off src n i, 0 <= n -> 0 <= i < arr_len w ->
  arr_get (arr_upd w off (arr_slice a src n)) i = if (off <=? i) && (i <? off + n) then arr_get a (src + (i - off)) else arr_get w i.
Proof using .    
  intros w a off src n i Hn Hi. rewrite (arr_get_upd _ _ _ _ 0). rewrite arr_slice_length. unfold arr_inb.
  destruct (Z.leb_spec off i), (Z.ltb_spec i (off + Z.max 0 n)), (Z.ltb_spec i (off + n)), (Z.leb_spec 0 i), (Z.ltb_spec i (arr_len w));
    cbn [andb]; try reflexivity; try lia.
  unfold arr_slice. rewrite arr_slice_nat_nth by lia. f_equal; lia.
Qed.

Lemma blit_getA : forall (w a : arr) off src n i, 0 <= n -> 0 <= i < arr_len w ->
  arr_get (arr_blit w off a src n) i = if (off <=? i) && (i <? off + n) then arr_get a (src + (i - off)) else arr_get w i.
Proof using .    
  intros w a off src n i Hn Hi. rewrite arr_get_blit. unfold arr_inb.
  destruct (Z.leb_spec off i), (Z.ltb_spec i (off + Z.max 0 n)), (Z.ltb_spec i (off + n)), (Z.leb_spec 0 i), (Z.ltb_spec i (arr_len w));
    cbn [andb]; try reflexivity; lia.
Qed.

(** * AF and the frame facts across stores into S *)
Lemma AF_wbytes_S : forall (m : word -> option byte) (b : Z) bs,
  AF m -> S <= b -> b + Z.of_nat (length bs) <= S + 5968 -> AF (wbytes m (zw b) bs).
Proof using HL.    
  intros m b bs HAF Hb0 Hb1. pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _).
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE in AS1.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. unfold SHB, HIGHMEM_LO. lia.
  - intros x [Hx|[]] Hi. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi]. unfold ZRF. cbn [in_franges]. right; left.
    unfold ds6_SIZE. lia.
Qed.

Lemma TOPA_wbytes_S : forall (m : word -> option byte) (b : Z) bs,
  S <= b -> b + Z.of_nat (length bs) <= S + 5968 -> DStA6a_4.TOPA sp m (wbytes m (zw b) bs).
Proof using HH.    
  intros m b bs Hb0 Hb1 a w v Ha0 Ha1 Hc.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & _).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. apartF 0%nat 1%nat A01.
  unfold DSTORED_FRAME6a in *.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia | lia].
Qed.

Local Ltac s_post :=
  repeat first [ apply AF_wbytes_S; [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia]
               | eapply DStA6a_4.TOPA_trans; [ | apply TOPA_wbytes_S; [lia | rewrite ?length_Z_to_le_bytes; cbn; lia]] ].

Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Local Abbreviation call_amcww := (DeflStWinF6a.call_amcww6aF ROM mem S p zp ds flush ra sp K FR RNG HA HF AMEMCPY).
Local Abbreviation call_amciw := (DeflStWinF6a.call_amciw6aF ROM mem S p zp ds flush ra sp K FR RNG HA HF AMEMCPY).
Local Abbreviation DI_st_win_f := (DeflStWinF6a.DI_st_win_f ROM mem S p zp ds flush ra sp K FR HA).
Local Abbreviation DI_st_matches := (DeflStWinF6a.DI_st_matches ROM mem S p zp ds flush ra sp K FR HA).
Local Abbreviation DI_st_high_water := (DeflStWinF6a.DI_st_high_water ROM mem S p zp ds flush ra sp K FR HA).
Local Abbreviation AF_win := (DeflStWinF6a.AF_win ROM mem S p zp ds flush ra sp K FR HA).
Local Abbreviation top_agreeA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_7.top_agreeA ROM mem S p zp ds flush ra sp HA).
Local Abbreviation SPLA_top := (DStA6a_4.SPLA_top S ds flush sp).
Local Abbreviation FRMSA_top := (DStA6a_4.FRMSA_top sp).
Local Abbreviation DI_eqst := (DeflKit6a.DI_eqst ROM mem S p zp ds sp K FR).

(** * after an __asan_memcpy into the window made at SP: DI (from the written memory's), AF, the frame facts *)
Lemma win_postA : forall m1 m m' X X' (off : Z) bs regs0,
  DI m1 m X -> AF m -> SPLA m -> FRMSA m regs0 -> 0 <= off -> off + Z.of_nat (length bs) <= 2 * ws ->
  DI m1 (wbytes m (zw (W + off)) bs) X' ->
  agree_out [(SP - AM_STK, AM_STK)] (wbytes m (zw (W + off)) bs) m' -> (forall x, m x <> None -> m' x <> None) ->
  DI m1 m' X' /\ AF m' /\ SPLA m' /\ FRMSA m' regs0.
Proof using HH.    
  intros m1 m m' X X' off bs regs0 HDI HAF HSPL HFRM Hoff Hon HDIw Hag HG.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & _).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  apartF 0%nat 2%nat A02.
  unfold DSTORED_FRAME6a, DSTORED_FR6a, HIGHMEM_LO, AM_STK in *.
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MF0 & _) & _) & _).
  pose proof HDIw as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MF3 & _) & HC3) & _).
  unfold mapped, DSTORED_FRAME6a in MF0, MF3.
  assert (WIN : forall x, in_franges [(SP - 4096, 4096)] x -> sp - DSTORED_FRAME6a <= x < sp - DSTORED_FR6a)
    by (intros x [Hx|[]]; unfold DSTORED_FRAME6a, DSTORED_FR6a; lia).
  assert (HGw : forall x, wbytes m (zw (W + off)) bs x <> None -> m' x <> None).
  { intros x Hx. destruct (in_franges_dec [(SP - 4096, 4096)] (bv_unsigned x)) as [Hin|Hout].
    - apply HG. apply MF0. destruct Hin as [Hin|[]]. lia.
    - rewrite (Hag x Hout). exact Hx. }
  split.
  { apply (DI_agree6a ROM mem S p zp ds flush ra sp K FR HA m1 _ m' X' _ HDIw Hag WIN); [| exact HGw].
    intros x [Hin|[]]. apply MF3. lia. }
  split.
  { apply (AF_agree _ _ _ _ _ _ _ _ _ _ _ HA _ (ds_strm X') _ m' (AF_win m1 m X off bs HDI HAF Hoff Hon) Hag).
    - intros x Hx. specialize (WIN x Hx). unfold DeflKit6a.GDo. cbn [in_franges]. left. unfold DSTORED_FRAME6a, DSTORED_FR6a in WIN. lia.
    - pose proof HC3 as (_ & _ & _ & _ & Eo & Ha & _). lia. }
  assert (T : DStA6a_4.TOPA sp m m').
  { intros a w v Ha0 Ha1 Hc. apply (top_agreeA _ _ _ Hag); [intros x [Hx|[]]; cbn in Hx; lia | lia | lia |].
    apply cell_write_other; [exact Hc | lia | lia | lia | lia | lia]. }
  split; [exact (SPLA_top m m' HSPL T) | exact (FRMSA_top m m' regs0 HFRM T)].
Qed.

Local Abbreviation u5A := (DStA6a_J.u5A ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation u9A := (DStA6a_K.u9A ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation HREGU := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_I.HREGU S sp).
Local Abbreviation HREGK := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_I.HREGK S sp).

(* u9A's store at the DI level *)
Lemma u9_postA : forall m1 m Y regs0,
  DI m1 m Y -> AF m -> SPLA m -> FRMSA m regs0 ->
  DI m1 (DStA6a_K.u9_mem S m Y) (DStA6a_K.u9_st Y) /\ AF (DStA6a_K.u9_mem S m Y) /\ SPLA (DStA6a_K.u9_mem S m Y)
  /\ FRMSA (DStA6a_K.u9_mem S m Y) regs0.
Proof using HL.    
  intros m1 m Y regs0 HDI HAF HSPL HFRM. unfold DStA6a_K.u9_mem, DStA6a_K.u9_st.
  destruct (ds_high_water Y <? ds_strstart Y).
  - assert (T : DStA6a_4.TOPA sp m (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (ds_strstart Y))))
      by (apply TOPA_wbytes_S; [lia | rewrite length_Z_to_le_bytes; cbn; lia]).
    split; [apply DI_st_high_water; [exact HDI | reflexivity]|].
    split; [apply AF_wbytes_S; [exact HAF | lia | rewrite length_Z_to_le_bytes; cbn; lia]|].
    split; [exact (SPLA_top _ _ HSPL T) | exact (FRMSA_top _ _ regs0 HFRM T)].
  - split; [exact HDI|]. split; [exact HAF|]. split; [exact HSPL | exact HFRM].
Qed.

(** * the used copy from its __asan_memcpy call (U's copy_run): __asan_memcpy(window + strstart, next_in - u, u), ret
    +0x8d8 (u5A: strstart += u, insert, block_start), +0xa04 (u9A: high_water), on to the exit tests +0xa40.
    both: used in s3 / s6 (HREGU); the loop's out flag s11 rides through *)
Lemma copy_runA : forall regs (regs0 : bvmap 5 word) m1 m X u,
  DI m1 m X -> AF m -> SPLA m -> FRMSA m regs0 -> HREGU regs u ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (INP + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) - u)
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw u -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0x8d8)) : word) ->
  0 < u < ws -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X + u <= 2 * ws ->
  u <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X)) ->
  (forall j, 0 <= j < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X)) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X)) j < 256) ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert X <= 2 * ws -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water X < 2 ^ 63 ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored + 0xa40)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_K.u9_st (SBSA (UCOPYA X u))) /\ AF M /\ SPLA M /\ FRMSA M regs0 /\ HREGK R
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X + u) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5952) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5952) / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6A.K34A.K34A regs R.
Proof using AMEMCPY HF HL HWF.    
  intros regs regs0 m1 m X u HDI HAF HSPL HFRM HRU P10 P11 P12 P1 Hu Hss0 Hss1 Hni Hib Hins Hhw.
  pose proof HRU as (P8 & P24 & P18 & P9 & P20 & P25 & P26 & P2 & P21 & P19).
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (Lw & _ & _ & Ein & _)) & (Ews & _ & _)).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  rewrite Ein in Hni, Hib.
  (* the call *)
  destruct (call_amciw regs m1 m X (ds_strstart X) (cs_next_in (ds_strm X) - u) (Z.to_nat u)
              ((waddr! (AddrAU.f_deflate_stored + 0x8d8)) : word) SP
              HDI HAF ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(unfold AM_STK, DSTORED_FRAME6a, DSTORED_FR6a; lia) P1 P2 P10
              ltac:(rewrite P11; f_equal; lia) ltac:(rewrite P12, Z2Nat.id by lia; reflexivity) ltac:(rewrite Z2Nat.id by lia; lia))
    as (R1 & M1 & Hms1 & Hag1 & C10 & C2 & Hfr1 & HG1).
  set (w' := arr_upd (ds_window X) (ds_strstart X) (arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X) - u) u)).
  assert (HDIw : DI m1 (wbytes m (zw (W + ds_strstart X))
                         (fbytes (arr_get (cs_input (ds_strm ds))) (cs_next_in (ds_strm X) - u) (Z.to_nat u)))
                    (set_window X w')).
  { apply DI_st_win_f; [exact HDI | lia | lia | | | ].
    - intros j Hj. apply Hib. lia.
    - subst w'. rewrite arr_len_upd. reflexivity.
    - intros i Hi. subst w'. rewrite Ein, (upd_slice_getA (ds_window X)) by lia. rewrite Z2Nat.id by lia. reflexivity. }
  destruct (win_postA m1 m M1 X (set_window X w') (ds_strstart X) (fbytes (arr_get (cs_input (ds_strm ds))) (cs_next_in (ds_strm X) - u) (Z.to_nat u)) regs0 HDI HAF HSPL HFRM ltac:(lia)
              ltac:(rewrite fbytes_length, Z2Nat.id by lia; lia) HDIw Hag1 HG1)
    as (HDI1 & HAF1 & HSPL1 & HFRM1).
  set (Xw := set_window X w') in *.
  assert (HRU1 : HREGU R1 u).
  { unfold DStA6a_I.HREGU. rewrite (Hfr1 8%bv eq_refl), (Hfr1 24%bv eq_refl), (Hfr1 18%bv eq_refl),
      (Hfr1 9%bv eq_refl), (Hfr1 20%bv eq_refl), (Hfr1 25%bv eq_refl), (Hfr1 26%bv eq_refl), (Hfr1 2%bv eq_refl),
      (Hfr1 21%bv eq_refl), (Hfr1 19%bv eq_refl). repeat split; assumption. }
  (* +0x8d8 *)
  destruct (u5A R1 m1 M1 Xw u HDI1 HAF1 HSPL1 HRU1 Hu Hins Hss0 Hss1) as (R2 & Hms2 & HRG2 & Hfr2).
  set (Y := set_block_start (set_insert (set_strstart Xw (ds_strstart Xw + u)) (DStA6a_J.u5_ins ds Xw u)) (ds_strstart Xw + u)).
  assert (HDI5 : DI m1 (DStA6a_J.u5_mem S ds M1 Xw u) Y).
  { unfold DStA6a_J.u5_mem.
    apply (DeflKit6a.DI_st_block_start _ _ _ _ _ _ _ _ _ _ _ HH); [| reflexivity].
    apply (DeflKit6a.DI_st_insert _ _ _ _ _ _ _ _ _ _ _ HH); [| reflexivity].
    apply (DeflKit6a.DI_st_strstart _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI1 | reflexivity]. }
  assert (HAF5 : AF (DStA6a_J.u5_mem S ds M1 Xw u)) by (unfold DStA6a_J.u5_mem; s_post; exact HAF1).
  assert (T5 : DStA6a_4.TOPA sp M1 (DStA6a_J.u5_mem S ds M1 Xw u)) by (unfold DStA6a_J.u5_mem; s_post; exact (DStA6a_4.TOPA_refl sp M1)).
  pose proof (SPLA_top _ _ HSPL1 T5) as HSPL5. pose proof (FRMSA_top _ _ regs0 HFRM1 T5) as HFRM5.
  (* +0xa04 *)
  destruct (u9A R2 m1 _ Y HDI5 HAF5 HSPL5 HRG2 Hhw ltac:(change (0 <= ds_strstart X + u < 2 ^ 31); lia))
    as (R3 & Hms3 & HRG3 & D11 & D22 & D19 & Hfr3).
  destruct (u9_postA m1 _ Y regs0 HDI5 HAF5 HSPL5 HFRM5) as (HDI9 & HAF9 & HSPL9 & HFRM9).
  exists R3, (DStA6a_K.u9_mem S (DStA6a_J.u5_mem S ds M1 Xw u) Y). split.
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2 | exact Hms3]. }
  split.
  { eapply DI_eqst; [exact HDI9|]. f_equal. subst Y Xw w'. unfold SBSA, UCOPYA, DStA6a_J.u5_ins. rewrite <- Ews. kref. }
  split; [exact HAF9|]. split; [exact HSPL9|]. split; [exact HFRM9|]. split; [exact HRG3|].
  split; [exact D11|]. split; [exact D22|]. split; [exact D19|].
  split; [rewrite (Hfr3 27%bv eq_refl), (Hfr2 27%bv eq_refl), (Hfr1 27%bv eq_refl); reflexivity | k34A_chain].
Qed.

End Walk.
End FXG.

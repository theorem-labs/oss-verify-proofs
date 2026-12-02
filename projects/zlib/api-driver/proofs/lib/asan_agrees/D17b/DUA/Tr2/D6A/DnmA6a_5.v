(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* zlib 1.4 re-walk by mmap-port            (frame 336,        's DeflStgA         ); was reloc14                                  *)
(*                    (ASan deflate() G3b, footprint form): NAME (D_NAME), part 5, composed: the flush block (nm_hfA: the loop head with a full pending buffer, HCRC_UPDATE(beg) by DnmA6a_4.call_crcN and DnmA6a_1.nm_crA, the inline flush DflA6a_W.ifp_nameA with FC := FCN (NFC and the SP + 176 spill), to the join +0x18b0); the loop from its head +0x16d8 by induction on str_loopm's fuel (nm_loopA); the stage st_nameA (DeflStgA's form) against DeflChainA_M.stg_name gzh under unit-d's P_NAMEA, posting Q_HDRA (U: D6U/Defl6x_2's nm_loop / name_blk). Kit: DflA6a_1's (                 ). DeflStgA r2: st_nameA's post keeps LB in m1 -> m1' (the frame-only agree_out, KeepA6a.keep_of_agreeA; m1' = m1 when there is no name). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DnmA6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DnmA6a_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DnmA6a_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DnmA6a_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DnmA6a_9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_W. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_S. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_E.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflPreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflChainA_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FlushPendF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkStmtF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkZF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Defl6x_1 Defl6x_2 Defl6x_T0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_Y.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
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



(** * Model facts (at variables; see G1's note on the kernel) *)
Lemma nul_lenAN : forall l, DeflPremA.nul_lenA l = Defl6x_1.nul_len l.
Proof. induction l as [|b l IH]; [reflexivity|]. cbn. destruct (b =? 0); [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma nul_len_leN : forall l, (DeflPremA.nul_lenA l <= length l)%nat.
Proof. induction l as [|b l IH]; [reflexivity|]. cbn [DeflPremA.nul_lenA length]. destruct (b =? 0); lia. Qed.

Lemma buf_nz_ltN : forall l i, 0 <= i <= Z.of_nat (DeflPremA.nul_lenA l) -> buf_get l i <> 0 ->
  i < Z.of_nat (DeflPremA.nul_lenA l).
Proof. intros l i. rewrite nul_lenAN. apply Defl6x_2.buf_nz_lt. Qed.

Lemma crc_pending_eqN : forall Y beg,
  set_strm Y (cset_adler (ds_strm Y) (cs_adler (ds_strm (crc_pending Y beg)))) = crc_pending Y beg.
Proof.
  intros Y beg. unfold crc_pending at 1. rewrite DeflateSetters.strm_set_strm, DeflateSetters.cs_adler_cset_adler.
  reflexivity.
Qed.

Lemma hcrc_update_keepsN : forall h Y beg,
  ds_gzhead (hcrc_update h Y beg) = ds_gzhead Y /\ ds_gzindex (hcrc_update h Y beg) = ds_gzindex Y.
Proof.
  intros h Y beg. unfold hcrc_update, crc_pending.
  destruct (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y)); [|split; reflexivity].
  split; [apply DeflateSetters.gzhead_set_strm | apply DeflateSetters.gzindex_set_strm].
Qed.

Lemma gzi_put_gziN : forall Y g c,
  ds_gzhead (put_byte (set_gzindex Y g) c) = ds_gzhead Y /\ ds_gzindex (put_byte (set_gzindex Y g) c) = g
  /\ ds_pending (put_byte (set_gzindex Y g) c) = ds_pending Y + 1.
Proof.
  intros Y g c. rewrite DeflateSetters.gzhead_put_byte, DeflateSetters.gzindex_put_byte, DeflateSetters.pending_put_byte.
  destruct Y. repeat split; reflexivity.
Qed.

(* one copy step of the string loop, and str_loopm's first step (U: D6U/Defl6x_2.str_loopm) *)
Definition cp_resN (h : gz_header) (n : nat) (l : list Z) (Y : deflate_state) (beg : Z)
    : (deflate_state * Z) + deflate_state :=
  if buf_get l (ds_gzindex Y) =? 0 then inl (put_byte (set_gzindex Y (ds_gzindex Y + 1)) (buf_get l (ds_gzindex Y)), beg)
  else Defl6x_2.str_loopm n h l (put_byte (set_gzindex Y (ds_gzindex Y + 1)) (buf_get l (ds_gzindex Y))) beg.

Lemma str_loopm_SN : forall h n l Y beg,
  Defl6x_2.str_loopm (Datatypes.S n) h l Y beg =
  if ds_pending Y =? ds_pending_buf_size Y then
    (if ds_pending (flush_pending (hcrc_update h Y beg)) =? 0 then cp_resN h n l (flush_pending (hcrc_update h Y beg)) 0
     else inr (flush_pending (hcrc_update h Y beg)))
  else cp_resN h n l Y beg.
Proof.
  intros h n l Y beg. cbn [Defl6x_2.str_loopm]. unfold cp_resN.
  destruct (ds_pending Y =? ds_pending_buf_size Y); [|reflexivity].
  destruct (ds_pending (flush_pending (hcrc_update h Y beg)) =? 0); reflexivity.
Qed.

(* where the loop leaves, and in what state: the end +0x19e0, or the epilogue after last_flush := -1 *)
Definition str_res_pcA (r : (deflate_state * Z) + deflate_state) : word :=
  match r with inl _ => ((waddr! (AddrA.f_deflate + 0x19e0)) : word) | inr _ => pc_epiA end.
Definition str_res_stA (r : (deflate_state * Z) + deflate_state) : deflate_state :=
  match r with inl (s1, _) => s1 | inr x => set_last_flush x (-1) end.

(** * The Section: the inline flush's callees and heap (DflA6a_W's), crc32 (DnmA6a_4's), the gzip record *)
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Variable AHEAPa : ABase.alayout -> footprint -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate) (LB : list ABase.ablock) (CI : list (Z * Z)).
Hypothesis HFRAME : FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis HATOP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.ATOP + 4096 + K <= sp.
Hypothesis HLIVE : DeflBlkApiF6a.lz_live LB S p zp ds.
Hypothesis HK96 : FR + 96 + 4096 <= K.
Hypothesis HROMI : forall m, ROM m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs m.
Hypothesis CRCZF : CkZF6a.crc32_z_run6aF.
Variables (G E N C : Z) (gzh : gz_header).
Hypothesis HGX : DeflApiF6a.gzx_cellsA mem G E N C gzh.
Hypothesis HGA : DeflApiF6a.gzx_apartA S p zp ds sp K L G E N C gzh.
Hypothesis HGS : DeflPremA.gzx_shA mem RNG G E N C gzh.
Hypothesis HGd : ds_gzhead ds = G.
Local Abbreviation HEAP := (AHEAPa L RNG st LB).
Local Abbreviation NFC := (DnmA6a_1.NFC S p sp).
Local Abbreviation NREG := (DnmA6a_1.NREG S p sp).


(* the heap across the entry's spills (DflA6a_U's heap_frameH, restated): every change is inside deflate()'s frame *)
Lemma heap_frameN : forall m M, HEAP m -> agree_out [(SP, DEFL_FR6a)] m M -> (forall x, m x <> None -> M x <> None) ->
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

Local Ltac hstep HHP HDI HDI' H' :=
  pose proof (DflA6a_E.heap_stepA ROM mem S p zp ds flush ra sp RNG K HA AHEAPa L st LB CI HFRAME HATOP HLIVE
                _ _ _ _ _ HHP HDI HDI') as H'.

Local Ltac nreg_in := unfold DnmA6a_1.nreg_of; cbn [In]; repeat (first [left; reflexivity | right]).

(** * The stage's frame-cell fact, ifp_nameA's FC (zlib 1.4): NFC, SPLD176 (&s->gzhead at SP + 152, &last_flush at
    SP + 32) and SPLD144 (next_out's address, which the 1.4 flush reads at +0x1800) *)
Definition FCN (m : word -> option byte) : Prop := NFC m /\ SPLD176 S sp m /\ SPLD144 p sp m.

Lemma FCN_keep : forall m M,
  (forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs M a w v) ->
  FCN m -> FCN M.
Proof.
  intros m M Hk (HN & H176 & H144). unfold FCN, DnmA6a_1.NFC, SPLD176, SPLD144 in *.
  destruct HN as (N40 & N48 & N56 & N64 & N72 & N80 & N88 & N128 & N136).
  destruct H176 as (L152 & L32).
  repeat split; (apply Hk; [unfold DEFL_FR6a; lia | unfold DEFL_FR6a; cbn; lia | assumption]).
Qed.

(* the cells the 1.4 inline flush reads from FC (       's HFCc,       ): total_out's shadow / address (SP + 40 / 48)
   and &pending_buf (SP + 56); next_out's address (SP + 144) goes in NAME_PRE as SPLD144 *)
Lemma FCN_cells : forall m, FCN m ->
  cell s6a_segs m (SP + 40) 8 ((strm + 40) / 2 ^ 3 + 2147450880) /\ cell s6a_segs m (SP + 48) 8 (strm + 40)
  /\ cell s6a_segs m (SP + 56) 8 (S + 16).
Proof. intros m ((N40 & N48 & N56 & _) & _ & _). repeat split; assumption. Qed.

(* across crc32_z's frame below SP *)
Lemma FCN_agree : forall m M, agree_out [(SP - Ck6aStmt.CRC_FR6A, Ck6aStmt.CRC_FR6A)] m M -> FCN m -> FCN M.
Proof. pose proof HATOP as HATOP_keep; clear HATOP_keep.
  intros m M Hag. apply FCN_keep. intros a w v Ha Hw Hc.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold HIGHMEM_LO, DEFL_FR6a in *.
  apply (cell_agree_out s6a_segs _ m M a w v Hag); [| lia | lia | exact Hc].
  intros x Hx Hin. cbn [in_franges] in Hin. unfold Ck6aStmt.CRC_FR6A in Hin. lia.
Qed.

(** * The flush block (zlib 1.4): from the loop head with a full pending buffer (pending = pending_buf_size),
    HCRC_UPDATE(beg) (crc32_z and adler := the crc, when hcrc and beg < pending), then the inline flush, to the join
    +0x18b8 *)
Lemma nm_hfA : forall regs (regs0 : bvmap 5 word) m1 m Y beg,
  DI m1 m Y -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> FCN m -> HEAP m -> NREG beg regs ->
  ds_gzhead Y = G -> Defl6x_2.SI ds Y beg -> PBL < 2 ^ 31 -> ds_pending Y = ds_pending_buf_size Y ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x16d8)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_deflate + 0x18b8)) : word) M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] m1 m1' /\ DI m1' M (flush_pending (hcrc_update gzh Y beg))
    /\ AF M /\ FRMSD sp M regs0 /\ SPLD S p flush sp M /\ FCN M /\ HEAP M
    /\ Defl6x_2.SI ds (hcrc_update gzh Y beg) beg
    /\ getr R 2 = zw SP /\ getr R 18 = zw 2147450880 /\ getr R 21 = zw (S + 16) /\ getr R 13 = zw strm
    /\ getr R 24 = zw (strm + 96) /\ getr R 26 = zw ((S + 56) / 2 ^ 3 + 2147450880)
    /\ getr R 8 = zw ((strm + 56) / 2 ^ 3 + 2147450880) /\ getr R 23 = zw (strm + 56)
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4.
Proof.
  intros regs regs0 m1 m Y beg HDI HAF HFR HSPL HFC HHP HN EG HSI HPL Eq.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof HFC as (HNF & H176 & H144).
  pose proof (HN 2%bv SP ltac:(nreg_in)) as P2. pose proof (HN 18%bv 2147450880 ltac:(nreg_in)) as P18.
  pose proof (HN 8%bv ((strm + 56) / 2 ^ 3 + 2147450880) ltac:(nreg_in)) as P8.
  pose proof (HN 23%bv (strm + 56) ltac:(nreg_in)) as P23.
  pose proof (HN 20%bv ((S + 56) / 2 ^ 3 + 2147450880) ltac:(nreg_in)) as P20.
  pose proof (HN 9%bv (strm + 96) ltac:(nreg_in)) as P9.
  pose proof (HN 21%bv (S + 16) ltac:(nreg_in)) as P21.
  pose proof (wf_lbs _ HWF) as Wlbs.
  destruct (DnmA6a_2.nm_hdA ROM mem S p zp ds flush ra sp RNG K HA HF L G E N C gzh HGX HGA HGS regs m1 m Y beg
              HDI HAF HNF HN EG ltac:(lia) ltac:(lia) ltac:(lia) Had)
    as (R1 & Hms1 & _ & Hcr & Hfl & Hfr1).
  unfold DnmA6a_2.nm_hd_pc in Hms1. rewrite (proj2 (Z.eqb_eq _ _) Eq) in Hms1.
  assert (Q1 : forall r : reg, reg_in r [1; 10; 11; 12; 14; 24; 26]%bv = false -> getr R1 r = getr regs r) by exact Hfr1.
  destruct (Bool.bool_dec (negb (gzh_hcrc gzh =? 0) && (beg <? ds_pending Y)) true) as [Ec|Ec].
  - (* HCRC_UPDATE(beg): crc32_z from the head, adler := the crc, then the flush *)
    destruct (Hcr Eq Ec) as (A1 & A10 & A11 & A12).
    rewrite Ec in Hms1.
    pose proof Ec as Ec2. apply andb_prop in Ec2 as (_ & Ec2). apply Z.ltb_lt in Ec2.
    destruct (DnmA6a_4.call_crczN ROM mem S p zp ds flush ra sp RNG K HA HF HROMI HK96 CRCZF R1 m1 m Y beg
                ((waddr! (AddrA.f_deflate + 0x1764)) : word) HDI HAF ltac:(apply ret_ok_even; reflexivity) A1
                ltac:(rewrite Q1 by reflexivity; exact P2) A10 A11 A12 ltac:(lia) ltac:(lia) Had Hby)
      as (R2 & M2 & Hms2 & HDI2 & HAF2 & Hag2 & B10 & B2 & Hfr2 & Rcr).
    hstep HHP HDI HDI2 HHP2.
    destruct (DflA6a_E.frame_keepD ROM mem S p zp ds flush ra sp K HA m M2 _ regs0 Hag2
                ltac:(intros x Hx; cbn [in_franges] in Hx; unfold Ck6aStmt.CRC_FR6A in Hx; lia) HFR HSPL)
      as (HFR2 & HSPL2).
    pose proof (FCN_agree m M2 Hag2 HFC) as HFC2. pose proof HFC2 as (HNF2 & H1762 & H1442).
    assert (Q2 : forall r : reg, reg_in r Ck6aStmt.ck_clob6a = false -> reg_in r [1; 10; 11; 12; 14; 24; 26]%bv = false ->
                   getr R2 r = getr regs r).
    { intros r H1 H2. rewrite (Hfr2 r H1), (Q1 r H2). reflexivity. }
    destruct (DnmA6a_1.nm_crA ROM mem S p zp ds flush ra sp RNG K HA HF R2 regs0 m1 M2 Y _ HDI2 HAF2 HFR2 HSPL2 H1762
                H1442 HNF2 B2 B10 ltac:(rewrite Q2 by reflexivity; exact P9) ltac:(rewrite Q2 by reflexivity; exact P8)
                ltac:(rewrite Q2 by reflexivity; exact P20) ltac:(lia))
      as (R3 & M3 & Hms3 & HDI3 & HAF3 & HFR3 & HSPL3 & H1763 & H1443 & HNF3 & C26 & C24 & Hfr3).
    rewrite crc_pending_eqN in HDI3.
    hstep HHP2 HDI2 HDI3 HHP3.
    assert (SIc : Defl6x_2.SI ds (crc_pending Y beg) beg)
      by (rewrite <- crc_pending_eqN; apply Defl6x_2.SI_adler; [exact HSI | lia]).
    pose proof SIc as (HYc & Hbc & Hpc & _).
    assert (Q3 : forall r : reg, reg_in r [10; 11; 24; 26]%bv = false -> reg_in r Ck6aStmt.ck_clob6a = false ->
                   reg_in r [1; 10; 11; 12; 14; 24; 26]%bv = false -> getr R3 r = getr regs r).
    { intros r H1 H2 H3. rewrite (Hfr3 r H1), (Q2 r H2 H3). reflexivity. }
    destruct (DflA6a_W.ifp_nameA ROM mem S p zp ds flush ra sp RNG K HA HF TFBITS AMEMCPY AHEAPa L st LB CI HFRAME HATOP
                HLIVE HK96 FCN FCN_keep FCN_cells R3 regs0 m1 M3 (crc_pending Y beg) HDI3 HAF3 HFR3 HSPL3 HHP3
                ltac:(rewrite Q3 by reflexivity; exact P2)
                (conj (eq_trans (Q3 23%bv eq_refl eq_refl eq_refl) P23) (conj (eq_trans (Q3 18%bv eq_refl eq_refl eq_refl) P18)
                   (conj (eq_trans (Q3 21%bv eq_refl eq_refl eq_refl) P21) (conj H1443 (conj HNF3 (conj H1763 H1443))))))
                (@DflA6a_S.fp_preA_HI ds rc _ HYc ltac:(lia) HPL))
      as (R4 & M4 & m1' & Hms4 & Hag4 & HDI4 & HAF4 & HFR4 & HSPL4 & HHP4 & Hfr4 & (O20 & O9 & O27 & O21 & O13 & O144 & HFC4)).
    exists R4, M4, m1'.
    unfold hcrc_update. rewrite Ec.
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|];
            eapply mstepsF_trans; [exact Hms3 | exact Hms4]|].
    split; [exact Hag4|]. split; [exact HDI4|]. split; [exact HAF4|]. split; [exact HFR4|]. split; [exact HSPL4|].
    split; [exact HFC4|]. split; [exact HHP4|]. split; [exact SIc|].
    assert (Q4 : forall r : reg, reg_in r DflA6a_W.NAME_CLOB = false -> reg_in r [10; 11; 24; 26]%bv = false ->
                   reg_in r Ck6aStmt.ck_clob6a = false -> reg_in r [1; 10; 11; 12; 14; 24; 26]%bv = false ->
                   getr R4 r = getr regs r).
    { intros r H1 H2 H3 H4. rewrite (Hfr4 r H1), (Q3 r H2 H3 H4). reflexivity. }
    split; [rewrite Q4 by reflexivity; exact P2|]. split; [rewrite Q4 by reflexivity; exact P18|].
    split; [exact O21|]. split; [exact O13|].
    split; [rewrite (Hfr4 24%bv eq_refl); exact C24|]. split; [rewrite (Hfr4 26%bv eq_refl); exact C26|].
    split; [rewrite Q4 by reflexivity; exact P8|]. split; [rewrite Q4 by reflexivity; exact P23|].
    split; [rewrite Q4 by reflexivity; reflexivity | rewrite Q4 by reflexivity; reflexivity].
  - (* no update: the flush straight from the head *)
    apply Bool.not_true_is_false in Ec.
    destruct (Hfl Eq Ec) as (A26 & A24).
    rewrite Ec in Hms1.
    destruct (DflA6a_W.ifp_nameA ROM mem S p zp ds flush ra sp RNG K HA HF TFBITS AMEMCPY AHEAPa L st LB CI HFRAME HATOP
                HLIVE HK96 FCN FCN_keep FCN_cells R1 regs0 m1 m Y HDI HAF HFR HSPL HHP
                ltac:(rewrite Q1 by reflexivity; exact P2)
                (conj (eq_trans (Q1 23%bv eq_refl) P23) (conj (eq_trans (Q1 18%bv eq_refl) P18)
                   (conj (eq_trans (Q1 21%bv eq_refl) P21) (conj H144 HFC))))
                (@DflA6a_S.fp_preA_HI ds rc _ HY ltac:(lia) HPL))
      as (R4 & M4 & m1' & Hms4 & Hag4 & HDI4 & HAF4 & HFR4 & HSPL4 & HHP4 & Hfr4 & (O20 & O9 & O27 & O21 & O13 & O144 & HFC4)).
    exists R4, M4, m1'.
    unfold hcrc_update. rewrite Ec.
    split; [eapply mstepsF_trans; [exact Hms1 | exact Hms4]|].
    split; [exact Hag4|]. split; [exact HDI4|]. split; [exact HAF4|]. split; [exact HFR4|]. split; [exact HSPL4|].
    split; [exact HFC4|]. split; [exact HHP4|]. split; [exact HSI|].
    assert (Q4 : forall r : reg, reg_in r DflA6a_W.NAME_CLOB = false -> reg_in r [1; 10; 11; 12; 14; 24; 26]%bv = false ->
                   getr R4 r = getr regs r).
    { intros r H1 H2. rewrite (Hfr4 r H1), (Q1 r H2). reflexivity. }
    split; [rewrite Q4 by reflexivity; exact P2|]. split; [rewrite Q4 by reflexivity; exact P18|].
    split; [exact O21|]. split; [exact O13|].
    split; [rewrite (Hfr4 24%bv eq_refl); exact A24|]. split; [rewrite (Hfr4 26%bv eq_refl); exact A26|].
    split; [rewrite Q4 by reflexivity; exact P8|]. split; [rewrite Q4 by reflexivity; exact P23|].
    split; [rewrite Q4 by reflexivity; reflexivity | rewrite Q4 by reflexivity; reflexivity].
Qed.

(** * The loop from its head +0x16d8 (a2 = beg) over str_loopm's fuel n: the end +0x19e0 with the loop's registers
    and frame cells, or the epilogue with last_flush := -1 and Z_OK (U: D6U/Defl6x_2.nm_loop) *)
Lemma cp_resN_t : forall h n l Y beg, buf_get l (ds_gzindex Y) = 0 ->
  cp_resN h n l Y beg = inl (put_byte (set_gzindex Y (ds_gzindex Y + 1)) (buf_get l (ds_gzindex Y)), beg).
Proof. intros h n l Y beg H. unfold cp_resN. rewrite H. reflexivity. Qed.
Lemma cp_resN_f : forall h n l Y beg, buf_get l (ds_gzindex Y) <> 0 ->
  cp_resN h n l Y beg = Defl6x_2.str_loopm n h l (put_byte (set_gzindex Y (ds_gzindex Y + 1)) (buf_get l (ds_gzindex Y))) beg.
Proof. intros h n l Y beg H. unfold cp_resN. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.
Lemma str_loopm_roomN : forall h n l Y beg, ds_pending Y <> ds_pending_buf_size Y ->
  Defl6x_2.str_loopm (Datatypes.S n) h l Y beg = cp_resN h n l Y beg.
Proof. intros h n l Y beg H. rewrite str_loopm_SN, (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.
Lemma str_loopm_fl0N : forall h n l Y beg, ds_pending Y = ds_pending_buf_size Y ->
  ds_pending (flush_pending (hcrc_update h Y beg)) = 0 ->
  Defl6x_2.str_loopm (Datatypes.S n) h l Y beg = cp_resN h n l (flush_pending (hcrc_update h Y beg)) 0.
Proof. intros h n l Y beg H H0. rewrite str_loopm_SN, (proj2 (Z.eqb_eq _ _) H), H0. reflexivity. Qed.
Lemma str_loopm_flNN : forall h n l Y beg, ds_pending Y = ds_pending_buf_size Y ->
  ds_pending (flush_pending (hcrc_update h Y beg)) <> 0 ->
  Defl6x_2.str_loopm (Datatypes.S n) h l Y beg = inr (flush_pending (hcrc_update h Y beg)).
Proof.
  intros h n l Y beg H H0. rewrite str_loopm_SN, (proj2 (Z.eqb_eq _ _) H), (proj2 (Z.eqb_neq _ _) H0). reflexivity.
Qed.

Lemma nm_loopA : forall n regs (regs0 : bvmap 5 word) m1 m Y beg l,
  DI m1 m Y -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> FCN m -> HEAP m -> NREG beg regs ->
  ds_gzhead Y = G -> gzh_name gzh = Some l -> Defl6x_2.SI ds Y beg -> PBL < 2 ^ 31 ->
  0 <= ds_gzindex Y <= Z.of_nat (DeflPremA.nul_lenA l) ->
  Z.of_nat (DeflPremA.nul_lenA l) - ds_gzindex Y < Z.of_nat n ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x16d8)) : word) m s6a_rom)
            (mkst R (str_res_pcA (Defl6x_2.str_loopm n gzh l Y beg)) M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] m1 m1' /\ DI m1' M (str_res_stA (Defl6x_2.str_loopm n gzh l Y beg))
    /\ AF M /\ FRMSD sp M regs0 /\ SPLD S p flush sp M /\ HEAP M
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4
    /\ match Defl6x_2.str_loopm n gzh l Y beg with
       | inl (s1, beg1) => FCN M /\ NREG beg1 R /\ Defl6x_2.SI ds s1 beg1 /\ ds_gzhead s1 = G
       | inr _ => getr R 10 = zw 0 /\ getr R 2 = zw SP
       end.
Proof.
  induction n as [|n IH]; intros regs regs0 m1 m Y beg l HDI HAF HFR HSPL HFC HHP HN EG EN HSI HPL Hgz Hfu.
  { cbn [Z.of_nat] in Hfu. lia. }
  pose proof (wf_lbs _ HWF) as Wlbs.
  (* the copy at +0x18f8 and what follows it, for any state the head hands on *)
  assert (CP : forall regs' m1' m' Y' beg', DI m1' m' Y' -> AF m' -> FRMSD sp m' regs0 -> SPLD S p flush sp m' ->
                 FCN m' -> HEAP m' -> NREG beg' regs' -> ds_gzhead Y' = G -> Defl6x_2.SI ds Y' beg' ->
                 ds_pending Y' < PBL -> 0 <= ds_gzindex Y' <= Z.of_nat (DeflPremA.nul_lenA l) ->
                 Z.of_nat (DeflPremA.nul_lenA l) - ds_gzindex Y' < Z.of_nat (Datatypes.S n) ->
                 exists R M m1'',
                   mstepsF s6a_segs RNG (mkst regs' ((waddr! (AddrA.f_deflate + 0x18f8)) : word) m' s6a_rom)
                           (mkst R (str_res_pcA (cp_resN gzh n l Y' beg')) M s6a_rom)
                   /\ agree_out [(SP, DEFL_FR6a)] m1' m1'' /\ DI m1'' M (str_res_stA (cp_resN gzh n l Y' beg'))
                   /\ AF M /\ FRMSD sp M regs0 /\ SPLD S p flush sp M /\ HEAP M
                   /\ getr R 3 = getr regs' 3 /\ getr R 4 = getr regs' 4
                   /\ match cp_resN gzh n l Y' beg' with
                      | inl (s1, beg1) => FCN M /\ NREG beg1 R /\ Defl6x_2.SI ds s1 beg1 /\ ds_gzhead s1 = G
                      | inr _ => getr R 10 = zw 0 /\ getr R 2 = zw SP
                      end).
  { intros regs' m1' m' Y' beg' HDI' HAF' HFR' HSPL' HFC' HHP' HN' EG' HSI' Hlt Hgz' Hfu'.
    pose proof HSI' as (HY' & Hb' & Hp' & Hpbs' & Had' & Hby' & Hlen').
    pose proof HFC' as (HNF' & H176' & H144').
    destruct (DnmA6a_3.nm_cpA ROM mem S p zp ds flush ra sp RNG K HA HF L G E N C gzh HGX HGA HGS regs' regs0 m1' m'
                Y' beg' l HDI' HAF' HFR' HSPL' H176' H144' HNF' HN' EG' EN Hgz' ltac:(lia) ltac:(lia) ltac:(lia))
      as (R1 & M1 & Hms1 & HDI1 & HAF1 & HFR1 & HSPL1 & H1761 & H1441 & HNF1 & HN1 & K31 & K41).
    hstep HHP' HDI' HDI1 HHP1.
    pose proof (gzi_put_gziN Y' (ds_gzindex Y' + 1) (buf_get l (ds_gzindex Y'))) as (EG2 & Gz2 & Pp2).
    assert (SI2 : Defl6x_2.SI ds (put_byte (set_gzindex Y' (ds_gzindex Y' + 1)) (buf_get l (ds_gzindex Y'))) beg')
      by (apply Defl6x_2.SI_copy; [exact HSI' | lia]).
    unfold DnmA6a_3.nm_cp_pc in Hms1.
    destruct (Z.eq_dec (buf_get l (ds_gzindex Y')) 0) as [Z0|Z0].
    - rewrite (cp_resN_t gzh n l Y' beg' Z0). rewrite (proj2 (Z.eqb_eq _ _) Z0) in Hms1.
      exists R1, M1, m1'. cbn [str_res_pcA str_res_stA].
      split; [exact Hms1|]. split; [apply agree_out_refl|]. split; [exact HDI1|]. split; [exact HAF1|].
      split; [exact HFR1|]. split; [exact HSPL1|]. split; [exact HHP1|]. split; [exact K31|]. split; [exact K41|].
      split; [exact (conj HNF1 (conj H1761 H1441))|]. split; [exact HN1|]. split; [exact SI2|]. rewrite EG2. exact EG'.
    - rewrite (cp_resN_f gzh n l Y' beg' Z0). rewrite (proj2 (Z.eqb_neq _ _) Z0) in Hms1.
      pose proof (buf_nz_ltN l (ds_gzindex Y') Hgz' Z0) as Hlt'.
      destruct (IH R1 regs0 m1' M1 _ beg' l HDI1 HAF1 HFR1 HSPL1 (conj HNF1 (conj H1761 H1441)) HHP1 HN1
                  ltac:(rewrite EG2; exact EG') EN SI2 HPL ltac:(rewrite Gz2; lia) ltac:(rewrite Gz2; lia))
        as (R2 & M2 & m1'' & Hms2 & Hag2 & HDI2 & HAF2 & HFR2 & HSPL2 & HHP2 & K32 & K42 & Hpost).
      exists R2, M2, m1''.
      split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact Hag2|]. split; [exact HDI2|].
      split; [exact HAF2|]. split; [exact HFR2|]. split; [exact HSPL2|]. split; [exact HHP2|].
      split; [rewrite K32; exact K31|]. split; [rewrite K42; exact K41|]. exact Hpost. }
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  destruct (Z.eq_dec (ds_pending Y) (ds_pending_buf_size Y)) as [Eq|Ne].
  2: { (* room: the head goes straight to the copy *)
       rewrite (str_loopm_roomN gzh n l Y beg Ne).
       pose proof HFC as (HNF & H176 & H144).
       destruct (DnmA6a_2.nm_hdA ROM mem S p zp ds flush ra sp RNG K HA HF L G E N C gzh HGX HGA HGS regs m1 m Y beg
                   HDI HAF HNF HN EG ltac:(lia) ltac:(lia) ltac:(lia) Had)
         as (R1 & Hms1 & Hne & _ & _ & Hfr1).
       unfold DnmA6a_2.nm_hd_pc in Hms1. rewrite (proj2 (Z.eqb_neq _ _) Ne) in Hms1.
       destruct (CP R1 m1 m Y beg HDI HAF HFR HSPL HFC HHP (Hne Ne) EG HSI ltac:(lia) Hgz Hfu)
         as (R2 & M2 & m1' & Hms2 & Hag2 & HDI2 & HAF2 & HFR2 & HSPL2 & HHP2 & K32 & K42 & Hpost).
       exists R2, M2, m1'.
       split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact Hag2|]. split; [exact HDI2|].
       split; [exact HAF2|]. split; [exact HFR2|]. split; [exact HSPL2|]. split; [exact HHP2|].
       split; [rewrite K32; exact (Hfr1 3%bv eq_refl)|]. split; [rewrite K42; exact (Hfr1 4%bv eq_refl)|].
       exact Hpost. }
  (* a full pending buffer: HCRC_UPDATE(beg) and the inline flush, then the join +0x18b0 *)
  destruct (nm_hfA regs regs0 m1 m Y beg HDI HAF HFR HSPL HFC HHP HN EG HSI HPL Eq)
    as (R1 & M1 & m1a & Hms1 & Hag1 & HDI1 & HAF1 & HFR1 & HSPL1 & HFC1 & HHP1 & SIu
        & Q2 & Q18 & Q21 & Q13 & Q24 & Q26 & Q8 & Q23 & K31 & K41).
  pose proof (hcrc_update_keepsN gzh Y beg) as (EGu & Gzu).
  pose proof SIu as (HYu & Hbu & Hpu & _).
  pose proof (Defl6x_2.fp_counts (hcrc_update gzh Y beg) HYu ltac:(lia)) as (Fp & _).
  pose proof (Defl6x_2.fp_keeps (hcrc_update gzh Y beg) HYu) as (_ & _ & Kg & Kz).
  pose proof HFC1 as (HNF1 & H1761 & H1441).
  destruct (DnmA6a_1.nm_pfA ROM mem S p zp ds flush ra sp RNG K HA HF R1 regs0 m1a M1
              (flush_pending (hcrc_update gzh Y beg)) HDI1 HAF1 HFR1 HSPL1 H1761 H1441 HNF1 Q2 Q18 Q21 Q13 Q24 Q26 Q8 Q23
              ltac:(lia))
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & HFR2 & HSPL2 & H1762 & H1442 & HNF2 & Hz & Hnz & K32 & K42).
  hstep HHP1 HDI1 HDI2 HHP2.
  unfold DnmA6a_1.nm_pf_pc in Hms2.
  destruct (Z.eq_dec (ds_pending (flush_pending (hcrc_update gzh Y beg))) 0) as [Z0|Z0].
  - (* nothing left: beg := 0, the copy *)
    rewrite (str_loopm_fl0N gzh n l Y beg Eq Z0).
    rewrite (proj2 (Z.eqb_eq _ _) Z0) in Hms2, HDI2, Hz.
    pose proof (Defl6x_2.SI_flush0 ds _ beg SIu HPL Z0) as SIx.
    destruct (CP R2 m1a M2 (flush_pending (hcrc_update gzh Y beg)) 0 HDI2 HAF2 HFR2 HSPL2 (conj HNF2 (conj H1762 H1442)) HHP2
                (Hz eq_refl) ltac:(rewrite Kg, EGu; exact EG) SIx ltac:(lia) ltac:(rewrite Kz, Gzu; exact Hgz)
                ltac:(rewrite Kz, Gzu; lia))
      as (R3 & M3 & m1b & Hms3 & Hag3 & HDI3 & HAF3 & HFR3 & HSPL3 & HHP3 & K33 & K43 & Hpost).
    exists R3, M3, m1b.
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
    split; [eapply agree_out_trans; [exact Hag1 | exact Hag3]|]. split; [exact HDI3|].
    split; [exact HAF3|]. split; [exact HFR3|]. split; [exact HSPL3|]. split; [exact HHP3|].
    split; [rewrite K33, K32; exact K31|]. split; [rewrite K43, K42; exact K41|]. exact Hpost.
  - (* output left: last_flush := -1, Z_OK, the epilogue *)
    rewrite (str_loopm_flNN gzh n l Y beg Eq Z0).
    rewrite (proj2 (Z.eqb_neq _ _) Z0) in Hms2, HDI2, Hnz.
    exists R2, M2, m1a. cbn [str_res_pcA str_res_stA].
    split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact Hag1|]. split; [exact HDI2|].
    split; [exact HAF2|]. split; [exact HFR2|]. split; [exact HSPL2|]. split; [exact HHP2|].
    split; [rewrite K32; exact K31|]. split; [rewrite K42; exact K41|]. exact (Hnz eq_refl).
Qed.

(** * D_NAME, status 73: the name, against stg_name gzh (DeflateGz.deflate_name_state, in D6U/Defl6x_2's gzx_name
    form) under unit-d's P_NAMEA, posting Q_HDRA *)
Lemma set_status_keepsN : forall Y v,
  ds_gzhead (set_status Y v) = ds_gzhead Y /\ ds_gzindex (set_status Y v) = ds_gzindex Y.
Proof. intros [] v. split; reflexivity. Qed.
Lemma set_gzindex_keepsN : forall Y v, ds_gzhead (set_gzindex Y v) = ds_gzhead Y /\ ds_gzindex (set_gzindex Y v) = v.
Proof. intros [] v. split; reflexivity. Qed.

Lemma sum_caseN : forall {A B : Type} (r : A + B), (exists a, r = inl a) \/ (exists b, r = inr b).
Proof. intros A B [a|b]; [left; exists a | right; exists b]; reflexivity. Qed.

Lemma gzx_name_noneN : forall X, gzh_name gzh = None -> Defl6x_2.gzx_name gzh X = (set_status X COMMENT_STATE, false).
Proof. intros X H. unfold Defl6x_2.gzx_name. rewrite H. reflexivity. Qed.
Lemma gzx_name_someN : forall X l, gzh_name gzh = Some l ->
  Defl6x_2.gzx_name gzh X =
  match Defl6x_2.str_loopm (Datatypes.S (length l)) gzh l X (ds_pending X) with
  | inl (s1, beg1) => (set_status (set_gzindex (hcrc_update gzh s1 beg1) 0) COMMENT_STATE, false)
  | inr x => (x, true)
  end.
Proof. intros X l H. unfold Defl6x_2.gzx_name. rewrite H. reflexivity. Qed.
Lemma stg_name_eqN : forall X, ds_status X = NAME_STATE ->
  DeflChainA_M.stg_name gzh X =
  (let '(st0, b) := Defl6x_2.gzx_name gzh X in if b then (set_last_flush st0 (-1), Some Z_OK) else (st0, None)).
Proof. intros X Hs. unfold DeflChainA_M.stg_name. exact (Defl6x_2.gzx_name_eq gzh X Hs). Qed.

Local Ltac weaken_out Hag :=
  let y := fresh "y" in let Hy := fresh "Hy" in
  eapply agree_out_weaken; [exact Hag | intros y [Hy|[]]; left; exact Hy].

Theorem st_nameA : DeflStgA.dstg_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB D_NAME
  (fun X => ds_status X = NAME_STATE /\ DeflPreA.P_NAMEA gzh ds X) (DeflChainA_M.stg_name gzh)
  (fun _ => D_COM) (DeflPreA.Q_HDRA ds).
Proof.
  intros regs regs0 m1 m X HDI (HAF & HFR & HSPL & (H176 & H144) & HHP) HREG (Hst & (HSI & Hok & EG)).
  specialize (H176 eq_refl). specialize (H144 eq_refl). rewrite HGd in EG.
  pose proof HSI as (HX & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ HWF) as Wlbs.
  assert (HPL : PBL < 2 ^ 31) by lia.
  rewrite (stg_name_eqN X Hst).
  destruct (DnmA6a_1.nm_entA ROM mem S p zp ds flush ra sp RNG K HA HF L G E N C gzh HGX HGA HGS regs regs0 m1 m X
              HDI HAF HFR HSPL H176 H144 HREG EG ltac:(lia))
    as (R1 & M1 & m1a & Hms1 & Hag1 & HAF1 & HFR1 & HSPL1 & H1761 & H1441 & Hno & Hso & K31 & K41).
  unfold DnmA6a_1.nm_ent_pc in Hms1.
  destruct (DnmA6a_1.opt_caseN (gzh_name gzh)) as [(l & EN)|EN].
  2: { (* no name: status := COMMENT_STATE, D_COM *)
       rewrite EN in Hms1. destruct (Hno EN) as (Em1 & HDI1 & HR1). subst m1a.
       hstep HHP HDI HDI1 HHP1.
       rewrite (gzx_name_noneN X EN). cbn [fst snd].
       unfold Defl6x_T0.hstr_okx in Hok. rewrite EN in Hok.
       pose proof (set_status_keepsN X COMMENT_STATE) as (Sg & Sz).
       exists R1, M1, m1.
       split; [exact Hms1|]. split; [weaken_out Hag1|]. split; [apply KeepA6a.keep_reflA|]. split; [exact HDI1|]. split; [exact K31|]. split; [exact K41|].
       split; [split; [exact HAF1|]; split; [exact HFR1|]; split; [exact HSPL1|];
               split; [split; intros _; [exact H1761 | exact H1441] | exact HHP1]|].
       split; [exact HR1|].
       unfold DeflPreA.Q_HDRA. split; [eapply Defl6x_2.SI_s; exact HSI|]. split; [exact Sg|]. rewrite Sz. exact Hok. }
  (* a name: the loop from the head, then its end *)
  rewrite EN in Hms1. destruct (Hso ltac:(rewrite EN; discriminate)) as (HDI1 & HNF1 & HN1 & HagE & HgrE).
  pose proof (heap_frameN m M1 HHP HagE HgrE) as HHP1.
  unfold Defl6x_T0.hstr_okx in Hok. rewrite EN in Hok. cbv beta iota in Hok. rewrite <- nul_lenAN in Hok.
  pose proof (nul_len_leN l) as Hnl.
  rewrite (gzx_name_someN X l EN).
  destruct (nm_loopA (Datatypes.S (length l)) R1 regs0 m1a M1 X (ds_pending X) l HDI1 HAF1 HFR1 HSPL1
              (conj HNF1 (conj H1761 H1441)) HHP1 HN1 EG EN HSI HPL Hok ltac:(lia))
    as (R2 & M2 & m1b & Hms2 & Hag2 & HDI2 & HAF2 & HFR2 & HSPL2 & HHP2 & K32 & K42 & Hpost).
  destruct (sum_caseN (Defl6x_2.str_loopm (Datatypes.S (length l)) gzh l X (ds_pending X))) as [((s1 & beg1) & Er)|(x & Er)];
    rewrite Er in Hms2, HDI2, Hpost |- *; cbn [str_res_pcA str_res_stA fst snd] in Hms2, HDI2 |- *.
  2: { (* output left after a flush: Z_OK *)
       exists R2, M2, m1b.
       split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
       split; [weaken_out (agree_out_trans _ _ _ _ Hag1 Hag2)|].
    split; [exact (KeepA6a.keep_of_agreeA _ LB _ _ (agree_out_trans _ _ _ _ Hag1 Hag2))|]. split; [exact HDI2|].
       split; [rewrite K32; exact K31|]. split; [rewrite K42; exact K41|].
       destruct Hpost as (A10 & A2).
       split; [exact HAF2|]. split; [exact HFR2|]. split; [exact HHP2|]. split; [exact A2 | exact A10]. }
  (* the string's NUL: HCRC_UPDATE(beg1), gzindex := 0, status := COMMENT_STATE, D_COM *)
  destruct Hpost as ((HNF2 & H1762 & H1442) & HN2 & SI1 & EG1).
  pose proof SI1 as (HY1 & Hb1 & Hp1 & Hpbs1 & Had1 & Hby1 & Hlen1).
  destruct (DnmA6a_9.nm_enA ROM mem S p zp ds flush ra sp RNG K HA HF L G E N C gzh HGX HGA HGS R2 regs0 m1b M2 s1 beg1
              HDI2 HAF2 HFR2 HSPL2 H1762 H1442 HNF2 HN2 EG1 ltac:(lia) ltac:(lia) Had1)
    as (R3 & M3 & Hms3 & HAF3 & HFR3 & HSPL3 & H1763 & H1443 & HNF3 & Hdc & Hcr & Hfr3).
  unfold DnmA6a_9.nm_en_pc in Hms3.
  pose proof (hcrc_update_keepsN gzh s1 beg1) as (EGu & _).
  pose proof (HN2 2%bv SP ltac:(nreg_in)) as P2. pose proof (HN2 18%bv 2147450880 ltac:(nreg_in)) as P18.
  pose proof (HN2 8%bv ((strm + 56) / 2 ^ 3 + 2147450880) ltac:(nreg_in)) as P8.
  pose proof (HN2 23%bv (strm + 56) ltac:(nreg_in)) as P23.
  destruct (Bool.bool_dec (negb (gzh_hcrc gzh =? 0) && (beg1 <? ds_pending s1)) true) as [Ec|Ec].
  - (* crc32 over [beg1, pending), then adler, gzindex, status *)
    rewrite Ec in Hms3. destruct (Hcr Ec) as (HDI3 & A1 & A10 & A11 & A12 & A9).
    hstep HHP2 HDI2 HDI3 HHP3.
    pose proof Ec as Ec2. apply andb_prop in Ec2 as (_ & Ec2). apply Z.ltb_lt in Ec2.
    destruct (DnmA6a_4.call_crczN ROM mem S p zp ds flush ra sp RNG K HA HF HROMI HK96 CRCZF R3 m1b M3 s1 beg1
                ((waddr! (AddrA.f_deflate + 0x1a58)) : word) HDI3 HAF3 ltac:(apply ret_ok_even; reflexivity) A1
                ltac:(rewrite Hfr3 by reflexivity; exact P2) A10 A11 A12 ltac:(lia) ltac:(lia) Had1 Hby1)
      as (R4 & M4 & Hms4 & HDI4 & HAF4 & Hag4 & B10 & B2 & Hfr4 & Rcr).
    hstep HHP3 HDI3 HDI4 HHP4.
    destruct (DflA6a_E.frame_keepD ROM mem S p zp ds flush ra sp K HA M3 M4 _ regs0 Hag4
                ltac:(intros x Hx; cbn [in_franges] in Hx; unfold Ck6aStmt.CRC_FR6A in Hx; lia) HFR3 HSPL3)
      as (HFR4 & HSPL4).
    pose proof (FCN_agree M3 M4 Hag4 (conj HNF3 (conj H1763 H1443))) as (HNF4 & H1764 & H1444).
    destruct (DnmA6a_1.nm_e2A ROM mem S p zp ds flush ra sp RNG K HA HF R4 regs0 m1b M4 s1 _ HDI4 HAF4 HFR4 HSPL4
                H1764 H1444 HNF4 B2 ltac:(rewrite Hfr4, Hfr3 by reflexivity; exact P18) B10
                ltac:(rewrite (Hfr4 9%bv eq_refl); exact A9) ltac:(rewrite Hfr4, Hfr3 by reflexivity; exact P8)
                ltac:(rewrite Hfr4, Hfr3 by reflexivity; exact P23) ltac:(lia))
      as (R5 & M5 & Hms5 & HDI5 & HAF5 & HFR5 & HSPL5 & H1765 & H1445 & HR5 & K35 & K45).
    rewrite crc_pending_eqN in HDI5, HR5.
    hstep HHP4 HDI4 HDI5 HHP5.
    unfold hcrc_update. rewrite Ec.
    pose proof (set_status_keepsN (set_gzindex (crc_pending s1 beg1) 0) COMMENT_STATE) as (Sg & Sz).
    pose proof (set_gzindex_keepsN (crc_pending s1 beg1) 0) as (Sg' & Sz').
    assert (EGc : ds_gzhead (crc_pending s1 beg1) = G)
      by (unfold crc_pending; rewrite DeflateSetters.gzhead_set_strm; exact EG1).
    exists R5, M5, m1b.
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|];
            eapply mstepsF_trans; [exact Hms3|]; eapply mstepsF_trans; [exact Hms4 | exact Hms5]|].
    split; [weaken_out (agree_out_trans _ _ _ _ Hag1 Hag2)|].
    split; [exact (KeepA6a.keep_of_agreeA _ LB _ _ (agree_out_trans _ _ _ _ Hag1 Hag2))|]. split; [exact HDI5|].
    split; [rewrite K35, Hfr4, Hfr3, K32 by reflexivity; exact K31|].
    split; [rewrite K45, Hfr4, Hfr3, K42 by reflexivity; exact K41|].
    split; [split; [exact HAF5|]; split; [exact HFR5|]; split; [exact HSPL5|];
            split; [split; intros _; [exact H1765 | exact H1445] | exact HHP5]|].
    split; [exact HR5|].
    unfold DeflPreA.Q_HDRA.
    split; [eapply Defl6x_2.SI_sg; rewrite <- crc_pending_eqN; apply Defl6x_2.SI_adler; [exact SI1 | lia]|].
    split; [rewrite Sg, Sg', EGc; symmetry; exact EG|]. rewrite Sz, Sz'. reflexivity.
  - apply Bool.not_true_is_false in Ec. rewrite Ec in Hms3.
    destruct (Hdc Ec) as (HDI3 & HR3).
    hstep HHP2 HDI2 HDI3 HHP3.
    unfold hcrc_update. rewrite Ec.
    pose proof (set_status_keepsN (set_gzindex s1 0) COMMENT_STATE) as (Sg & Sz).
    pose proof (set_gzindex_keepsN s1 0) as (Sg' & Sz').
    exists R3, M3, m1b.
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
    split; [weaken_out (agree_out_trans _ _ _ _ Hag1 Hag2)|].
    split; [exact (KeepA6a.keep_of_agreeA _ LB _ _ (agree_out_trans _ _ _ _ Hag1 Hag2))|]. split; [exact HDI3|].
    split; [rewrite Hfr3, K32 by reflexivity; exact K31|]. split; [rewrite Hfr3, K42 by reflexivity; exact K41|].
    split; [split; [exact HAF3|]; split; [exact HFR3|]; split; [exact HSPL3|];
            split; [split; intros _; [exact H1763 | exact H1443] | exact HHP3]|].
    split; [exact HR3|].
    unfold DeflPreA.Q_HDRA.
    split; [eapply Defl6x_2.SI_sg; exact SI1|].
    split; [rewrite Sg, Sg', EG1; symmetry; exact EG|]. rewrite Sz, Sz'. reflexivity.
Qed.

End Walk.
End FXG.

(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 4cf59d6bba6f58349039154f114caac2 *)
(*                    (ASan deflate() G0, footprint form): deflate()'s front, block FB: from the flush test (+0x11c) through the pointer checks (next_out, next_in when avail_in <> 0) and the FINISH test to +0x218 (fb_okA), or with status FINISH and flush <> Z_FINISH to ERR_RETURN(Z_STREAM_ERROR) and the epilogue (fb_errA: strm->msg := z_errmsg[4], a0 = -2). U: DeflEarly6u's class (b). Kit: DflA6a_1's (               ). *)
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
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DflA6a_2.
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

(* speed (tactic only): lia uses only arithmetic hypotheses, but zify scans all of them and Z.div_mod_to_equations
   generalizes the divisions inside all of them; keep_arith keeps exactly the ones lia can use (BtA_1 profile) *)
Local Ltac is_arith T :=
  lazymatch T with
  | ?A /\ ?B => is_arith A; is_arith B
  | ?A \/ ?B => is_arith A; is_arith B
  | ?A <-> ?B => is_arith A; is_arith B
  | ~ ?A => is_arith A
  | @eq Z _ _ => idtac | @eq nat _ _ => idtac | @eq N _ _ => idtac | @eq positive _ _ => idtac | @eq bool _ _ => idtac
  | Z.le _ _ => idtac | Z.lt _ _ => idtac | Z.ge _ _ => idtac | Z.gt _ _ => idtac
  | le _ _ => idtac | lt _ _ => idtac | ge _ _ => idtac | gt _ _ => idtac
  | True => idtac | False => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with H : ?T |- _ =>
    lazymatch type of T with Prop => tryif is_arith T then fail else clear H end
  end.
Local Ltac lia_c := keep_arith; lia.
(* ShadowSym.sh_sep word for word, with keep_arith before each lia *)
Local Ltac sh_sep_c :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => apply (sh_apart_sub a n a n x b c Ha Ha); keep_arith; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => apply (sh_apart_sub a n b' m' x b c Ha Hb); keep_arith; lia
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => apply (sh_apart_sub' a n a n x b c Ha Ha); keep_arith; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => apply (sh_apart_sub' a n b' m' x b c Ha Hb); keep_arith; lia
              end ]
  end.
Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  keep_arith; Z.div_mod_to_equations; lia.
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
            | change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia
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



(* the stops of the front after +0x11c *)
Definition dfCA1 : cfg :=
  CFG [] [] [EVar 1%nat]
      [(addr! (AddrA.f_deflate + 0x218)); (addr! (AddrA.f_deflate + 0x3d0)); (addr! (AddrA.f_deflate + 0x448));
       (addr! (AddrA.f_deflate + 0x450)); (addr! (AddrA.f_deflate + 0x4e4)); (addr! (AddrA.f_deflate + 0x8a0));
       (addr! (AddrA.f_deflate + 0x2120)); (addr! (AddrA.f_deflate + 0x29d0));
       AddrA.f__tr_flush_bits; AddrA.f___asan_memcpy] [].

Local Abbreviation FAREGS := (DflA6a_2.FAREGS p flush sp).

(* the .got cell and the two z_errmsg entries ERR_RETURN reads (RELRO: the ROM's bytes) *)
Lemma zmsg_cellsD : forall m, DeflPremA.relro_noneA m ->
  cell s6a_segs m AddrA.a_deflate_3 8 AddrA.d_z_errmsg
  /\ cell s6a_segs m (AddrA.d_z_errmsg + 32) 8 AddrA.d_zutil____str__4 /\ cell s6a_segs m (AddrA.d_z_errmsg + 56) 8 AddrA.d_zutil____str__7.
Proof.
  intros m HR. unfold cell.
  split; [|split];
    rewrite (DeflPremA.relro_rdnA m) by (exact HR || (unfold ABase.ARELRO_LO, ABase.ARELRO_HI; lia));
    (etransitivity; [vm_compute; reflexivity|]); f_equal;
    apply STower.bytes_eq_of_unsigned'; vm_compute; reflexivity.
Qed.

(* the registers at +0x218 (zlib 1.4,        's defl_symb run from FA's exit: t0 / t1 = strm + 8 and its shadow,
   s8 / s1 = strm + 24 and its shadow, a6 / a7 = S + 8 and its shadow, s2 the shadow base) *)
Definition FBREGS (X : deflate_state) (R : bvmap 5 word) : Prop :=
  getr R 11 = zw flush /\ getr R 12 = zw strm /\ getr R 2 = zw SP /\ getr R 18 = zw 2147450880
  /\ getr R 14 = zw (cs_avail_in (ds_strm X))
  /\ getr R 5 = zw (strm + 8) /\ getr R 6 = zw ((strm + 8) / 2 ^ 3 + 2147450880)
  /\ getr R 24 = zw (strm + 24) /\ getr R 9 = zw ((strm + 24) / 2 ^ 3 + 2147450880)
  /\ getr R 27 = zw S /\ getr R 16 = zw (S + 8) /\ getr R 17 = zw ((S + 8) / 2 ^ 3 + 2147450880)
  /\ getr R 8 = zw ((strm + 56) / 2 ^ 3 + 2147450880) /\ getr R 23 = zw (strm + 56) /\ getr R 10 = zw (-2).

(* the model facts FB reads: the stream's pointers, avail_in, the status *)
Definition FBPRE (X : deflate_state) : Prop :=
  0 <= cs_avail_in (ds_strm X) < 2 ^ 31 /\ 0 < zp_out zp
  /\ 0 <= zp_in zp + cs_next_in (ds_strm X) < 2 ^ 64
  /\ (cs_avail_in (ds_strm X) <> 0 -> 0 < zp_in zp + cs_next_in (ds_strm X))
  /\ 0 <= ds_status X < 2 ^ 31.

Local Ltac open_fb HDI HAF :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Hsc := fresh "Hsc" in
  let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _);
  unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in let HC := fresh "HC" in let MF := fresh "MF" in let HGRm := fresh "HGRm" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & HGRm) & HC); unfold mapped in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in let Ein := fresh "Ein" in
  let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol);
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO in HHI;
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK; unfold DEFL_FR6a in HFK, HKF;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & _ & A6 & A7);
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in A0, A1, A6, A7;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & _ & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let C8 := fresh "C8" in
  pose proof (ds6a_status _ _ _ _ Hsc) as C8;
  let C76 := fresh "C76" in let C40 := fresh "C40" in let Z32 := fresh "Z32" in
  pose proof (ds6a_last_flush _ _ _ _ Hsc) as C76; pose proof (ds6a_pending _ _ _ _ Hsc) as C40;
  pose proof (zsl_avail_out s6a_segs _ _ _ _ _ Zs) as Z32; unfold cell in C76, C40, Z32;
  let Z0 := fresh "Z0" in let Z8 := fresh "Z8" in let Z24 := fresh "Z24" in let Z56 := fresh "Z56" in
  pose proof (zsl_next_in s6a_segs _ _ _ _ _ Zs) as Z0; pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as Z8;
  pose proof (zsl_next_out s6a_segs _ _ _ _ _ Zs) as Z24; pose proof (zsl_state s6a_segs _ _ _ _ _ Zs) as Z56;
  rewrite Z.add_0_r in Z0;
  unfold cell in C8, Z0, Z8, Z24, Z56;
  let T := fresh "T" in let MZm := fresh "MZm" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGRm x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let A06 := fresh "A06" in apartF 0%nat 6%nat A06.

Local Ltac fb_run dirs rds vbx pvx :=
  run_cfg dfCA1 ([(11, EVar 34%nat); (12, EVar 35%nat); (2, EVar 33%nat); (18, ELit 2147450880);
                  (8, EAdd (EShr (EAdd (EVar 35%nat) (ELit 56)) 3) (ELit 2147450880))]) 120%nat dirs rds vbx pvx.

(** * FB, no error: +0x11c -> +0x218 *)
Lemma fb_okA : forall regs m1 m X,
  DI m1 m X -> AF m -> FAREGS regs -> FBPRE X -> (flush = 4 \/ ds_status X <> 666) ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x11c)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate + 0x218)) : word) m s6a_rom)
    /\ FBREGS X R
    /\ (forall r : reg, reg_in r [5; 6; 9; 13; 14; 15; 16; 17; 24; 27]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF (P10 & P11 & P12 & P2 & P21 & P8 & P23) (Hai & Hout & Hin & Hin0 & Hst) Hcase.
  open_fb HDI HAF.
  assert (Hno : 0 < zp_out zp + Z.of_nat (length (cs_out_rev (ds_strm X))) < 2 ^ 64) by lia.
  destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0) as [E0|E0];
    destruct (Z.eqb_spec flush 4) as [F4|F4].
  - fb_run [true; true; true; false; true; true; true; true]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 32%nat); RVal (EVar 37%nat);
       RVal (ELit 0)]
      [(36%nat, 2 ^ 64); (37%nat, 2 ^ 31)]
      [zp_out zp + Z.of_nat (length (cs_out_rev (ds_strm X))); cs_avail_in (ds_strm X)].
    exists R. split; [exact Hms|]. split; [unfold FBREGS; repeat split; reg1 HR Hfr | fr_weak Hfr].
  - destruct Hcase as [Hc|Hc]; [lia|].
    fb_run [true; true; true; false; true; true; true; false; true]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 32%nat); RVal (EVar 37%nat);
       RVal (ELit 0); RVal (EVar 38%nat)]
      [(36%nat, 2 ^ 64); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)]
      [zp_out zp + Z.of_nat (length (cs_out_rev (ds_strm X))); cs_avail_in (ds_strm X); ds_status X].
    exists R. split; [exact Hms|]. split; [unfold FBREGS; repeat split; reg1 HR Hfr | fr_weak Hfr].
  - pose proof (Hin0 E0) as Hin1.
    fb_run [true; true; true; false; true; false; true; false; true; true]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 32%nat); RVal (EVar 37%nat);
       RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0)]
      [(36%nat, 2 ^ 64); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64)]
      [zp_out zp + Z.of_nat (length (cs_out_rev (ds_strm X))); cs_avail_in (ds_strm X);
       zp_in zp + cs_next_in (ds_strm X)].
    exists R. split; [exact Hms|]. split; [unfold FBREGS; repeat split; reg1 HR Hfr | fr_weak Hfr].
  - destruct Hcase as [Hc|Hc]; [lia|]. pose proof (Hin0 E0) as Hin1.
    fb_run [true; true; true; false; true; false; true; false; true; false; true]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 32%nat); RVal (EVar 37%nat);
       RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat)]
      [(36%nat, 2 ^ 64); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64); (39%nat, 2 ^ 31)]
      [zp_out zp + Z.of_nat (length (cs_out_rev (ds_strm X))); cs_avail_in (ds_strm X);
       zp_in zp + cs_next_in (ds_strm X); ds_status X].
    exists R. split; [exact Hms|]. split; [unfold FBREGS; repeat split; reg1 HR Hfr | fr_weak Hfr].
Qed.

(* the shadow bytes of z_errmsg[4] and z_errmsg[7] (the engine folds the constant address) *)
Lemma zerr_shD : forall m, shz0 s6a_segs m AddrA.d_z_errmsg 80 ->
  (exists bs, rdn s6a_segs m (zw (0 + ltac:(let v := eval vm_compute in ((AddrA.d_z_errmsg + 32) / 2 ^ 3 + 2147450880) in exact v))) 1 = Some bs /\ bytes_le_to_Z bs = 0)
  /\ (exists bs, rdn s6a_segs m (zw (0 + ltac:(let v := eval vm_compute in ((AddrA.d_z_errmsg + 56) / 2 ^ 3 + 2147450880) in exact v))) 1 = Some bs /\ bytes_le_to_Z bs = 0).
Proof.
  intros m H. split.
  - lazymatch goal with |- context [zw (0 + ?a)] => change (0 + a) with ((AddrA.d_z_errmsg + 32) / 2 ^ 3 + 2147450880) end. apply (sh0_rd s6a_segs m AddrA.d_z_errmsg 80 (AddrA.d_z_errmsg + 32) H); lia.
  - lazymatch goal with |- context [zw (0 + ?a)] => change (0 + a) with ((AddrA.d_z_errmsg + 56) / 2 ^ 3 + 2147450880) end. apply (sh0_rd s6a_segs m AddrA.d_z_errmsg 80 (AddrA.d_z_errmsg + 56) H); lia.
Qed.

(** * FB, status FINISH and flush <> Z_FINISH: +0x11c -> ERR_RETURN(Z_STREAM_ERROR) -> the epilogue *)
Lemma fb_errA : forall regs m1 m X,
  DI m1 m X -> AF m -> FAREGS regs -> FBPRE X -> flush <> 4 -> ds_status X = 666 ->
  DeflPremA.relro_noneA m -> shz0 s6a_segs m AddrA.d_z_errmsg 80 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x11c)) : word) m s6a_rom)
           (mkst R pc_epiA (wbytes m (zw (strm + 48)) (Z_to_le_bytes 8 AddrA.d_zutil____str__4)) s6a_rom)
    /\ getr R 2 = zw SP /\ getr R 10 = zw (-2) /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4.
Proof.
  intros regs m1 m X HDI HAF (P10 & P11 & P12 & P2 & P21 & P8 & P23) (Hai & Hout & Hin & Hin0 & Hst) F4 E666 HRO HZE.
  open_fb HDI HAF. rewrite E666 in C8. destruct (zerr_shD m HZE) as (SZ32 & SZ56).
  destruct (zmsg_cellsD m HRO) as (Q1 & Q2 & Q3). unfold cell in Q1, Q2, Q3.
  assert (Q1' : rdn s6a_segs m (zw (0 + AddrA.a_deflate_3)) 8 = Some (Z_to_le_bytes 8 AddrA.d_z_errmsg)) by exact Q1.
  assert (Q2' : rdn s6a_segs m (zw (0 + ltac:(let v := eval vm_compute in (AddrA.d_z_errmsg + 32) in exact v))) 8 = Some (Z_to_le_bytes 8 AddrA.d_zutil____str__4)) by exact Q2.
  assert (Hno : 0 < zp_out zp + Z.of_nat (length (cs_out_rev (ds_strm X))) < 2 ^ 64) by lia.
  unfold pc_epiA.
  destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0) as [E0|E0].
  - fb_run [true; true; true; false; true; true; true; false; false; true; true]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 32%nat); RVal (EVar 37%nat);
       RVal (ELit 0); RVal (ELit 666); RVal (ELit AddrA.d_z_errmsg); RVal (ELit 0); RVal (ELit 0); RVal (ELit AddrA.d_zutil____str__4)]
      [(36%nat, 2 ^ 64); (37%nat, 2 ^ 31)]
      [zp_out zp + Z.of_nat (length (cs_out_rev (ds_strm X))); cs_avail_in (ds_strm X)].
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FBE0" g; fail end.
    exists R. split; [exact Hms|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|]. split; apply Hfr; reflexivity.
  - pose proof (Hin0 E0) as Hin1.
    fb_run [true; true; true; false; true; false; true; false; true; false; false; true; true]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 32%nat); RVal (EVar 37%nat);
       RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0); RVal (ELit 666); RVal (ELit AddrA.d_z_errmsg); RVal (ELit 0);
       RVal (ELit 0); RVal (ELit AddrA.d_zutil____str__4)]
      [(36%nat, 2 ^ 64); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64)]
      [zp_out zp + Z.of_nat (length (cs_out_rev (ds_strm X))); cs_avail_in (ds_strm X);
       zp_in zp + cs_next_in (ds_strm X)].
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FBE1" g; fail end.
    exists R. split; [exact Hms|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|]. split; apply Hfr; reflexivity.
Qed.

(** * ERR_RETURN's store at the kit's level: strm->msg := zp_msg (MSG_ERR e) keeps DI (at the model's err_return),
    AF and the frame *)
Lemma err_postD : forall m1 m X (e v : Z) (regs0 : bvmap 5 word),
  DI m1 m X -> AF m -> FRMSD sp m regs0 -> zp_msg zp (MSG_ERR e) = v ->
  DI m1 (wbytes m (zw (strm + 48)) (Z_to_le_bytes 8 v)) (set_strm X (cset_msg (ds_strm X) (MSG_ERR e)))
  /\ AF (wbytes m (zw (strm + 48)) (Z_to_le_bytes 8 v))
  /\ FRMSD sp (wbytes m (zw (strm + 48)) (Z_to_le_bytes 8 v)) regs0.
Proof.
  intros m1 m X e v regs0 HDI HAF HFR Ev. subst v.
  split; [apply DI_st_msgD; [exact HDI | reflexivity]|].
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Eout & Hao & _)) & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  split.
  - apply (AF_agree _ _ _ _ _ _ _ _ _ _ _ HA [(strm + 48, 8)] (ds_strm X) m); [exact HAF | | | lia].
    + apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia
                              | rewrite length_Z_to_le_bytes; apply sub_franges_here; cbn; lia].
    + intros x [Hx|[]]. cbn in Hx. unfold DeflKit6a.GDo. cbn [in_franges]. unfold zsl_SIZE. lia.
  - apartF 0%nat 6%nat A06. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
    pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
    destruct HFR as (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27).
    unfold FRMSD, DEFL_FR6a in *.
    repeat split; (apply cell_write_other; [assumption | lia | cbn; lia | lia
                                           | rewrite ?length_Z_to_le_bytes; cbn; lia
                                           | rewrite ?length_Z_to_le_bytes; cbn; lia]).
Qed.

(** * FB3: +0x218 -> avail_out = 0: ERR_RETURN(Z_BUF_ERROR) -> the epilogue; else last_flush := flush and the
    pending test: pending <> 0 -> the inline flush_pending's _tr_flush_bits call; pending = 0 -> +0x460 *)

(* DI and AF across a run's stores: frame stores (both memories), and the last_flush store (S + 76) *)
Local Ltac dia_mix HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_mix HDI HAF M1;
      lazymatch goal with
      | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          first
          [ pose proof (DI_st_top2D mb M1 X a bs H1 ltac:(unfold DEFL_FR6a; lia)
                          ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
            pose proof (AF_wbytes_topD M1 a bs H1' ltac:(unfold DEFL_FR6a; lia)
                          ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
            clear H1 H1'
          | lazymatch bs with Z_to_le_bytes 4 ?v =>
              pose proof (DI_st_last_flushD mb M1 X v a H1 ltac:(lia)) as H2;
              pose proof (AF_wbytes _ _ _ _ _ _ _ _ _ _ _ HA (ds_strm X) M1 a bs H1' ltac:(lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; unfold DeflKit6a.GDo;
                                  apply sub_franges_later; apply sub_franges_here; unfold ds6_SIZE; cbn; lia)
                            ltac:(match goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ X |- _ =>
                                    let Eo := fresh in let Ho := fresh in
                                    pose proof H as (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Eo & Ho & _)) & _); lia
                                  end)) as H2';
              clear H1 H1'
            end ]
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(* the spill cells FB3 writes *)
Definition FB3SPL (m : word -> option byte) : Prop :=
  cell s6a_segs m (SP + 216) 8 ((strm + 32) / 2 ^ 3 + 2147450880)
  /\ cell s6a_segs m (SP + 96) 8 ((strm + 8) / 2 ^ 3 + 2147450880) /\ cell s6a_segs m (SP + 104) 8 (strm + 8)
  /\ cell s6a_segs m (SP + 176) 8 ((S + 8) / 2 ^ 3 + 2147450880) /\ cell s6a_segs m (SP + 184) 8 (S + 8)
  /\ cell s6a_segs m (SP + 112) 8 ((S + 76) / 2 ^ 3 + 2147450880)
  /\ cell s6a_segs m (SP + 224) 8 strm /\ cell s6a_segs m (SP + 160) 8 flush
  /\ cell s6a_segs m (SP + 168) 8 ((strm + 24) / 2 ^ 3 + 2147450880).

(* the registers at the exits that go on (the _tr_flush_bits call, +0x460) *)
Definition FB3REGS (X : deflate_state) (R : bvmap 5 word) : Prop :=
  getr R 11 = zw flush /\ getr R 2 = zw SP /\ getr R 18 = zw 2147450880
  /\ getr R 14 = zw (cs_avail_in (ds_strm X))
  /\ getr R 27 = zw S /\ getr R 16 = zw (S + 8) /\ getr R 17 = zw ((S + 8) / 2 ^ 3 + 2147450880)
  /\ getr R 8 = zw ((strm + 56) / 2 ^ 3 + 2147450880) /\ getr R 23 = zw (strm + 56)
  /\ getr R 26 = zw (strm + 32) /\ getr R 25 = zw (S + 40) /\ getr R 22 = zw ((S + 40) / 2 ^ 3 + 2147450880)
  /\ getr R 21 = zw (S + 76) /\ getr R 5 = zw (strm + 8) /\ getr R 6 = zw ((strm + 8) / 2 ^ 3 + 2147450880)
  /\ getr R 24 = zw (strm + 24) /\ getr R 9 = zw ((strm + 24) / 2 ^ 3 + 2147450880).

(* FB3's model facts *)
Definition FB3P (X : deflate_state) : Prop :=
  0 <= cs_avail_out (ds_strm X) < 2 ^ 31 /\ - 2 ^ 31 <= ds_last_flush X < 2 ^ 31 /\ 0 <= ds_pending X < 2 ^ 63.

Local Ltac fb3_open HDI HAF := open_fb HDI HAF.

Local Ltac fb3_run dirs rds vbx pvx :=
  run_cfg dfCA1 ([(11, EVar 34%nat); (12, EVar 35%nat); (2, EVar 33%nat); (18, ELit 2147450880);
                  (27, EVar 32%nat); (16, EAdd (EVar 32%nat) (ELit 8));
                  (17, EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880));
                  (5, EAdd (EVar 35%nat) (ELit 8)); (6, EAdd (EShr (EAdd (EVar 35%nat) (ELit 8)) 3) (ELit 2147450880));
                  (24, EAdd (EVar 35%nat) (ELit 24)); (9, EAdd (EShr (EAdd (EVar 35%nat) (ELit 24)) 3) (ELit 2147450880))])
    120%nat dirs rds vbx pvx.

Lemma fb3_bufA : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> FRMSD sp m regs0 -> FBREGS X regs -> FB3P X -> cs_avail_out (ds_strm X) = 0 ->
  DeflPremA.relro_noneA m -> shz0 s6a_segs m AddrA.d_z_errmsg 80 -> zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrA.d_zutil____str__7 ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x218)) : word) m s6a_rom) (mkst R pc_epiA M s6a_rom)
    /\ DI m1' M (set_strm X (cset_msg (ds_strm X) (MSG_ERR Z_BUF_ERROR))) /\ AF M /\ FRMSD sp M regs0
    /\ agree_out [(SP, 336)] m1 m1'
    /\ getr R 2 = zw SP /\ getr R 10 = zw (-5) /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4.
Proof.
  intros regs regs0 m1 m X HDI HAF HFR (P11 & P12 & P2 & P21 & P14 & P16 & P17 & P5 & P18 & P27 & P9 & P26 & P8 & P23 & P10)
         (Hao0 & Hlf & Hpd) Eao HRO HZE Emsg.
  fb3_open HDI HAF. rewrite Eao in Z32. destruct (zerr_shD m HZE) as (SZ32 & SZ56).
  pose proof HFR as (F1 & F8 & F9 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27).
  destruct (zmsg_cellsD m HRO) as (Q1 & Q2 & Q3). unfold cell in Q1, Q2, Q3.
  assert (Q1' : rdn s6a_segs m (zw (0 + AddrA.a_deflate_3)) 8 = Some (Z_to_le_bytes 8 AddrA.d_z_errmsg)) by exact Q1.
  assert (Q3' : rdn s6a_segs m (zw (0 + ltac:(let v := eval vm_compute in (AddrA.d_z_errmsg + 56) in exact v))) 8 = Some (Z_to_le_bytes 8 AddrA.d_zutil____str__7)) by exact Q3.
  unfold pc_epiA.
  fb3_run [true; true; true; true]
    [RVal (ELit 0); RVal (ELit 0); RVal (ELit AddrA.d_z_errmsg); RVal (ELit 0); RVal (ELit 0); RVal (ELit AddrA.d_zutil____str__7)]
    (@nil (nat * Z)) (@nil Z).
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FB3E" g; fail end.
  clear_aparts.
  assert (HB0 : 0 <= sp - 336) by lia. assert (HB1 : sp - 336 + 336 <= 2 ^ 64) by lia.
  lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ (wbytes ?M1 (zw ?a) ?bs) _) |- _ =>
    dia_mix HDI HAF M1;
    lazymatch goal with H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 _, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
      assert (HFR1 : FRMSD sp M1 regs0) by (unfold FRMSD, DEFL_FR6a in *; repeat split; frame_cells);
      destruct (err_postD mb M1 X Z_BUF_ERROR AddrA.d_zutil____str__7 regs0 H1 H1' HFR1 Emsg) as (HDI2 & HAF2 & HFR2);
      exists R, (wbytes M1 (zw (strm + 48)) (Z_to_le_bytes 8 AddrA.d_zutil____str__7)), mb;
      split; [exact Hms|]; split; [exact HDI2|]; split; [exact HAF2|]; split; [exact HFR2|];
      split; [own_agree|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; apply Hfr; reflexivity
    end
  end.
Qed.

Lemma fb3_goA : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> FRMSD sp m regs0 -> FBREGS X regs -> FB3P X -> cs_avail_out (ds_strm X) <> 0 ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x218)) : word) m s6a_rom)
      (mkst R (if ds_pending X =? 0 then ((waddr! (AddrA.f_deflate + 0x448)) : word)
               else ((waddr! AddrA.f__tr_flush_bits) : word)) M s6a_rom)
    /\ DI m1' M (set_last_flush X flush) /\ AF M /\ FRMSD sp M regs0 /\ FB3SPL M /\ agree_out [(SP, 336)] m1 m1'
    /\ FB3REGS X R
    /\ ((ds_pending X =? 0) = true -> getr R 10 = zw (ds_last_flush X))
    /\ ((ds_pending X =? 0) = false -> getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrA.f_deflate + 0x2a4)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 12; 21; 22; 25; 26]%bv = false -> getr R r = getr regs r).

Proof.
  intros regs regs0 m1 m X HDI HAF HFR (P11 & P12 & P2 & P21 & P14 & P16 & P17 & P5 & P18 & P27 & P9 & P26 & P8 & P23 & P10)
         (Hao0 & Hlf & Hpd) Eao.
  fb3_open HDI HAF. apartF 0%nat 1%nat A01.
  assert (C76r : exists bs, rdn s6a_segs m (zw (S + 76)) 4 = Some bs /\ bytes_le_to_Z bs = ds_last_flush X mod 2 ^ 32)
    by (eapply symex_read_le; [exact C76 | reflexivity]).
  pose proof HFR as (F1 & F8 & F9 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27).
  assert (LF : szwrap 32 (ds_last_flush X mod 2 ^ 32) = ds_last_flush X).
  { rewrite (szwrap_of_mod 32 _ (ds_last_flush X)) by (lia || (rewrite Z.mod_mod by lia; reflexivity)).
    apply szwrap_small; lia. }
  destruct (Z.eqb_spec (ds_pending X) 0) as [P0|P0].
  - fb3_run [true; false; true; true; true]
      [RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 63)]
      [cs_avail_out (ds_strm X); ds_last_flush X mod 2 ^ 32; ds_pending X].
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FB3Z" g; fail end.
    clear_aparts. apartF 0%nat 1%nat A01b.
    assert (HB0 : 0 <= sp - 336) by lia. assert (HB1 : sp - 336 + 336 <= 2 ^ 64) by lia.
    lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      dia_mix HDI HAF M;
      lazymatch goal with H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
        exists R, M, mb; split; [exact Hms|]; split; [the_DI|]; split; [the_AF|];
        split; [unfold FRMSD, DEFL_FR6a in *; repeat split; frame_cells|];
        split; [unfold FB3SPL; repeat split; frame_cells|];
        split; [own_agree|];
        split; [unfold FB3REGS; repeat split; reg1 HR Hfr|];
        split; [intros _; let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; exact LF|];
        split; [intros Hc; discriminate Hc | fr_weak Hfr]
      end
    end.
  - fb3_run [true; false; true; true; false]
      [RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 63)]
      [cs_avail_out (ds_strm X); ds_last_flush X mod 2 ^ 32; ds_pending X].
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FB3P" g; fail end.
    clear_aparts. apartF 0%nat 1%nat A01b.
    assert (HB0 : 0 <= sp - 336) by lia. assert (HB1 : sp - 336 + 336 <= 2 ^ 64) by lia.
    lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      dia_mix HDI HAF M;
      lazymatch goal with H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
        exists R, M, mb; split; [exact Hms|]; split; [the_DI|]; split; [the_AF|];
        split; [unfold FRMSD, DEFL_FR6a in *; repeat split; frame_cells|];
        split; [unfold FB3SPL; repeat split; frame_cells|];
        split; [own_agree|];
        split; [unfold FB3REGS; repeat split; reg1 HR Hfr|];
        split; [intros Hc; discriminate Hc|];
        split; [intros _; split; reg1 HR Hfr | fr_weak Hfr]
      end
    end.
Qed.

End Walk.
End FXG.

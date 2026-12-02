(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (                              ,             ; as my DSlA6a_1         , the same two lines): the 11-15 image
   literals as AddrA names: l.88 the image shadow `rng RNG                  ` -> rng RNG (shadow_of AddrA.img_lo)
   (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) (dkf_imgsh's type); l.98 FRi `rng RNG 65536        ` -> rng RNG
   AddrA.img_lo (AddrA.img_hi - AddrA.img_lo),           's approved forms. The other decimals decscan lists
   (2 ^ 16, the 65537 value bounds, hash bounds) are arithmetic, not addresses. Names only *)
(* reloc14 c78be22be8b782a5088aa606646d006f *)
               
(*                    (ASan deflate side, footprint form;           item 3): deflate_slow on the dsl ASan image, the
   match arm's first block (f + 0x764 -> f + 0x86c): _tr_tally_dist's three sym_buf bytes (dist lo, dist hi, len - 3)
   and _length_code[len - 3] through its .got slot        . State mdistA = DeflSlow6_5_free.dist_st's first six stores.
   The tables' shadow and the .got slot are TABFL (       's        /        fit question). Kit: DSlA6a_1's
   (               ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require DeflSlow6_3_free DeflSlow6_5_free DeflSlow6_6_free DeflSlow6_7_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require DeflSlow6_5b_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel TreesTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a.
Import ListNotations.
Local Open Scope Z_scope.
(*                                (    's                  via         ,                                  class A): the 11-15 zify flag
   redefinition made local, so no importer sees it (proof only) *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(* MemRel's cell / cells reads (Lmatch6aA.lma_cells_rd's text): the window's bytes, head's and prev's entries *)
Local Ltac dsl_cells_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : cell sg m a n _ |- _ =>
          eapply (cell_read_at sg m a n _ v H); rewrite ?Z.mod_small by cells_range_auto;
          first [ lia | reflexivity | cbn [Z.of_nat Z.mul Pos.mul Pos.of_succ_nat]; reflexivity ]
      | H : cells sg m ?P 1 1%nat ?len ?f |- _ =>
          eapply (bytes_read_at sg m P len f (a - P) a v H);
            [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
      | H : cells sg m ?P 2 2%nat ?len ?f |- _ =>
          first
            [ lazymatch a with
              | ?Q + ?i * 2 ^ 1 =>
                  constr_eq Q P;
                  eapply (u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | change (2 ^ 1) with 2; lia | first [reflexivity | f_equal; lia] ]
              | ?Q + ?i * 2 =>
                  constr_eq Q P;
                  eapply (u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              end
            | eapply (u16_read_at sg m P len f ((a - P) / 2) a v H);
                [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ] ]
      end
  end.
Local Ltac symex_read_hook ::= first [ sh_rd | dsl_cells_rd ].
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DSlA6a_1.
Import DSlA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
(* every block lemma takes the whole section (all variables and hypotheses) at the closing, so the composition names
   each as `<file>.<lemma> ROM mem S p zp ds flush ra sp RNG HA HF` *)
Local Set Default Proof Using "All".
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation SP := (sp - 368).
Local Abbreviation K := DSLOW_FRAME6a.
Local Abbreviation FR := DSLOW_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
(* the image's shadow: DKF's last conjunct since DeflKitF6a r2 (                ,               ) *)
Let HIS : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) := dkf_imgsh _ _ _ _ _ _ _ HF.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : rng RNG (sp - 5088) 5088.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRs : rng RNG S 5968.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRw : rng RNG W (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & H & _). exact H. Qed.
Lemma FRv : rng RNG PV (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRh : rng RNG HD (2 * hs).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & H & _). exact H. Qed.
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
Lemma FRwd : rng RNG (W / 2 ^ 3 + 2147450880) ((W + 2 * ws - 1) / 2 ^ 3 - W / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & HW & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG W (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRvd : rng RNG (PV / 2 ^ 3 + 2147450880) ((PV + 2 * ws - 1) / 2 ^ 3 - PV / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & HPV & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG PV (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRhd : rng RNG (HD / 2 ^ 3 + 2147450880) ((HD + 2 * hs - 1) / 2 ^ 3 - HD / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & HHD & _).
  pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  exact (wsr_divK RNG HD (2 * hs) ltac:(lia) ltac:(lia) H).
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

(*                                (    , proof only):            's D6A speed fix (                     , relayed by
            from           ): keep only the Z-arithmetic facts before a whole-context Z.div_mod_to_equations. The 11-15
   tactic stays as the fallback of the first [..]. This text's side_closer has no division branch of its own (its last
   branch calls div_lia0), so only div_lia0 changes. *)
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
Local Ltac acc_by H :=
  eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | first [lia | rewrite ?Z.mod_small by lia; lia]].
(*                                (proof only; as       DflA6a_8 / DflA6a_A): the relabelled image shadow HIS has shadow_of bounds
   over AddrA numerals, which lia cannot read (shadow_of is a Z.shiftr Definition; 11-15 had literals): computed first.
   A no-op on goals without shadow_of. mA_blkL's shadow read of a _length_code byte needs it (left open in round b2p1) *)
Local Ltac shadow_num :=
  repeat match goal with |- context [shadow_of ?x] =>
    let v := eval vm_compute in (shadow_of x) in change (shadow_of x) with v end.
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | shadow_num; lia | shadow_num; div_lia0].
(* an access by its address: a shadow byte of the pending buffer, the window, prev, head, the z_stream, the state or a
   table of the image; else the frame, the pending buffer, the window, prev, head, the z_stream, the state, the image *)
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_pending_buf p] => acc_div FRpd
      | context [p_window p] => acc_div FRwd
      | context [p_prev p] => acc_div FRvd
      | context [p_head p] => acc_div FRhd
      | context [p_strm p] => acc_div FRzd
      | context [S] => acc_div FRsd
      | _ => acc_div HIS
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_pending_buf p] => acc_by FRp
      | context [p_window p] => acc_by FRw
      | context [p_prev p] => acc_by FRv
      | context [p_head p] => acc_by FRh
      | context [p_strm p] => acc_by FRz
      | context [S] => acc_by FRs
      | _ => acc_by FRi
      end
  end.

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
Lemma AF_wbytes_topS : forall (m : word -> option byte) (b : Z) bs,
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

(* a separation goal (a shadow byte against a stored range): sh_apartS over the folded amem_rng facts of the two
   regions, chosen by the base each address contains *)
Local Ltac sh_close :=
  lazymatch goal with
  | |- ?a / 2 ^ 3 + 2147450881 <= ?lo \/ ?hi <= ?a / 2 ^ 3 + 2147450880 =>
      (* two nested matches: one match goal never binds two patterns to the same hypothesis, and both addresses are
         often in the same region *)
      match goal with
      | H1 : amem_rng ?L _ |- _ =>
          match a with context [L] =>
          match goal with
          | H2 : amem_rng ?L2 _ |- _ =>
              match lo with context [L2] =>
                eapply (sh_apartS a lo hi _ _ _ _ H1);
                  [unfold ds6_SIZE, zsl_SIZE; lia | exact H2 | unfold ds6_SIZE, zsl_SIZE; lia
                  | unfold ds6_SIZE, zsl_SIZE; lia]
              end
          end end
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | sh_close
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
            | symexF_acc
            | lazymatch goal with |- context [_ / _] => div_lia0 end ].

Definition dslVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6)].

Local Ltac run_genF pins fuel dirs rds vbx pvx F1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dslVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs dslCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_gen pins fuel dirs rds vbx pvx := run_genF pins fuel dirs rds vbx pvx F0.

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

Lemma cell_write_same_eqS : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

(* a stored value against the frame fact's: arithmetic, the alignment of S, the flush values *)
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite land7_4S by lia; reflexivity
        | rewrite mod8_offS by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offS : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 368) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 368)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 368 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof.
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0S : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 368) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 368)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 368 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offS; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

(*                                (speed, proof only,     ; as in my DSlA6a_1         , where the finish's FRMSL / SPLL sentences
   went 17.2 / 16.8 -> 4.5 / 8.4 s u): the computed frame-offset step (cell_wo_offS / cell_wo_off0S, no lia) is tried
   before the two branches that prove the address equality with lia, so a store that misses the cell costs no failing
   lia. Every branch is the 11-15 one; only their order changed *)
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqS; [reflexivity | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 368, HB1 : sp - 368 + 368 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offS; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0S; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqS; [lia | val_eq | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DSLOW_FRAME6a in H.

Lemma wbytes_localS : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a.DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_topS : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  unfold DSLOW_FR6a, DSLOW_FRAME6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DSLOW_FR6a; lia | lia]|].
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
  split; [intros x Hx; apply wbytes_localS; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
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
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold DSLOW_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold DSLOW_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(* the DI base after dia_top's frame stores agrees with the old one outside the frame [sp - 368, sp) (the
   composition carries the base's agreement with the entry memory,        's SRA) *)
Local Ltac frame_agree :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
          | let x := fresh "x" in let Hx := fresh "Hx" in
            intros x Hx; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; lia ]);
  apply agree_out_refl.

(* the facts a block's reads need, from DI / AF / the spill slots (SPLL, destructed in its order) *)
Local Ltac open_m HDI HAF HSPL :=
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
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DSLOW_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L96 & L256 & L240 & L232 & L216 & L208 & L224 & L80 & L8 & L56 & L88 & L104 & L0 & L200
                      & L112 & L64 & L40 & L192 & L136 & L128 & L120 & L160 & L152 & L184 & L176 & L168 & L48
                      & L144 & L72);
  unfold cell in L96, L256, L240, L232, L216, L208, L224, L80, L8, L56, L88, L104, L0, L200, L112, L64, L40, L192,
    L136, L128, L120, L160, L152, L184, L176, L168, L48, L144, L72;
  pose proof (ubt_S8 _ _ (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH)) as US8;
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws; pose proof (wf_lbs _ HWF) as Wlbs;
  pose proof (DeflSlow6_1_free.wf_ao _ HWF) as Wao;
  let A01 := fresh "A01" in apartF 0%nat 1%nat A01.

(* a spill read whose value is a shadow address: its bound goes through the division *)
Local Ltac spill_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : rdn sg m (zw a) n = Some (Z_to_le_bytes n _) |- _ =>
          eapply symex_read_le; [exact H |];
          rewrite Z.mod_small; [reflexivity |];
          repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end;
          (*                                (speed, proof only): keep_arith first before the whole-context division equations, the
             11-15 form the fallback *)
          change (2 ^ 3) with 8; first [ solve [keep_arith; Z.div_mod_to_equations; lia] | (Z.div_mod_to_equations; lia) ]
      end
  end.


Local Abbreviation FRMSL := (DSlA6a_1.FRMSL sp).
Local Abbreviation SPLL := (DSlA6a_1.SPLL S flush sp).
Local Abbreviation HREGSL := (DSlA6a_1.HREGSL S sp).
Local Abbreviation IREGSL := (DSlA6a_1.IREGSL S sp).
Local Abbreviation FRETL := (DSlA6a_1.FRETL S sp).
Local Abbreviation FREGSL := (DSlA6a_1.FREGSL S sp).
Local Abbreviation LREGSL := (DSlA6a_1.LREGSL S sp).
Local Abbreviation DREGSL := (DSlA6a_1.DREGSL S sp).
Local Abbreviation CRETL := (DSlA6a_1.CRETL S sp).
Local Abbreviation ILREGSL := (DSlA6a_1.ILREGSL S sp).
Local Abbreviation fp_towerL := (DSlA6a_1.fp_towerL S p zp).
Local Abbreviation FNREGSL := (DSlA6a_1.FNREGSL S sp).
Local Ltac the_DI := match goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.

(* a separation goal between two of the kit's regions (an array entry against a state store): one apart fact, posed
   only inside this goal (an apart disjunction in the run's context would slow every failed lia) *)
Local Ltac region_sep :=
  lazymatch goal with
  | |- _ \/ _ =>
      change (2 ^ 1) with 2 in *;
      first [ let A := fresh "Ap" in apartF 1%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 3%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 2%nat A; lia
            | let A := fresh "Ap" in apartF 3%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 3%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 2%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 6%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 6%nat A; lia
            | let A := fresh "Ap" in apartF 5%nat 6%nat A; lia
            | change (2 ^ 2) with 4 in *; lia ]
  end.

(*                                (speed, proof only,     ; a timed       of mA_blkL's sweep, never published: region_sep took 3.3 s u to
   close one separation and 3.7 s u to fail on each of four image separations, its lias case-splitting on every
   disjunction of the context): region_sep_k = region_sep's tries in the same order, each lia keeping only the apart fact
   that try made (the last try without disjunctions). The sweep tries it first; img_sep and the 11-15 region_sep stay as
   the next closers *)
Local Ltac lia_keep K :=
  repeat match goal with H : _ \/ _ |- _ => tryif constr_eq H K then fail else clear H end; lia.
Local Ltac region_sep_k :=
  lazymatch goal with
  | |- _ \/ _ =>
      change (2 ^ 1) with 2 in *;
      first [ let A := fresh "Ap" in apartF 1%nat 4%nat A; lia_keep A
            | let A := fresh "Ap" in apartF 1%nat 3%nat A; lia_keep A
            | let A := fresh "Ap" in apartF 1%nat 2%nat A; lia_keep A
            | let A := fresh "Ap" in apartF 3%nat 4%nat A; lia_keep A
            | let A := fresh "Ap" in apartF 0%nat 3%nat A; lia_keep A
            | let A := fresh "Ap" in apartF 0%nat 4%nat A; lia_keep A
            | let A := fresh "Ap" in apartF 1%nat 5%nat A; lia_keep A
            | let A := fresh "Ap" in apartF 0%nat 5%nat A; lia_keep A
            | let A := fresh "Ap" in apartF 2%nat 5%nat A; lia_keep A
            | let A := fresh "Ap" in apartF 1%nat 6%nat A; lia_keep A
            | let A := fresh "Ap" in apartF 0%nat 6%nat A; lia_keep A
            | let A := fresh "Ap" in apartF 5%nat 6%nat A; lia_keep A
            | change (2 ^ 2) with 4 in *; repeat match goal with H : _ \/ _ |- _ => clear H end; lia ]
  end.

(* a branch condition over 32-bit values read back as 64-bit (subw / addw / lw, then an unsigned compare) *)
Local Ltac bcond_close :=
  rewrite ?szwrap32_small by lia;
  repeat first [ rewrite (Z.mod_small _ (2 ^ 64)) by lia | rewrite mod64_negS by lia ];
  lia.

(* the frame facts as cells, for frame_cells across a run's frame stores *)
Local Ltac keep_frame HFRM HSPL :=
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold DSlA6a_1.FRMSL in F;
  destruct F as (F360 & F352 & F344 & F336 & F328 & F320 & F312 & F304 & F296 & F288 & F280 & F272 & F264);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold DSlA6a_1.SPLL in K;
  destruct K as (K96 & K256 & K240 & K232 & K216 & K208 & K224 & K80 & K8 & K56 & K88 & K104 & K0 & K200
                 & K112 & K64 & K40 & K192 & K136 & K128 & K120 & K160 & K152 & K184 & K176 & K168 & K48
                 & K144 & K72).

(* D6U/DeflSlow6u_2's value normalisation, DI forwarding over a run's stores (the keys name each store, last one
   first in the run's order: the list is reversed), and the state equation's closer, on DeflKit6a; here KFrame is a
   store into this walk's own frame (DI_st_topS, both memories) *)
Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16
               | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].
Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].
(*                                (speed, proof only,       mA_blkL's finish was one 20.34 s u sentence in round b2r1): a store level
   whose DI fact is already in the context is not walked again (the first branch below), so the walk can be given one
   store per sentence (wb_down). In one call, as in 11-15, the first branch never fires (each level's fact is made on
   the way up) *)
Local Ltac wb_down n M :=
  lazymatch n with
  | Datatypes.O => M
  | Datatypes.S ?k => lazymatch M with wbytes ?M1 _ _ => wb_down k M1 | _ => M end   (* S is the Section's state *)
  end.
Local Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      first [ lazymatch goal with _ : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ M _ |- _ => idtac end
            |
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_match ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_available ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              (* qualified: E1.BuildTreeLib (imported) has its own KFc *)
              | DeflSlow6_1_free.KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold DSLOW_FR6a; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              end;
              clear H1
          end
      end ]
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Local Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.
Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

(* AF across a run's stores: into this walk's frame, or inside GDo (the state, the arrays, the pending buffer) *)
Local Ltac gdo_sub := unfold GDo; repeat first [ apply sub_franges_here; cbn; unfold ds6_SIZE, zsl_SIZE in *; lia
                                              | apply sub_franges_later ].
(*                                (speed, proof only,       mA_blkL's finish was one 20.34 s u sentence in round b2r1): a store level
   whose AF fact is already in the context is not walked again (the first branch below), so the walk can be given one
   store per sentence (wb_down). In one call, as in 11-15, the first branch never fires *)
Local Ltac af_fwd_rec HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      first [ lazymatch goal with _ : AF6a _ _ _ _ _ _ _ M |- _ => idtac end
            |
      af_fwd_rec HAF M1;
      lazymatch goal with H1 : AF6a _ _ _ _ _ _ _ M1 |- _ =>
        let H2 := fresh "HAF" in
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DSLOW_FR6a; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              | pose proof (AF_wbytes ROM mem S p zp ds flush ra sp K FR HA (ds_strm ds) M1 a bs H1 ltac:(lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; gdo_sub) ltac:(lia)) as H2 ];
        clear H1
      end ]
  | _ => let H := fresh "HAF" in pose proof HAF as H
  end.

(* a run's end with frame stores: DI / AF across them, FRMSL / SPLL / the extra cells, the register facts *)
Local Ltac st_fin HDI HAF EXTRA REGS :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 368) by lia; assert (HB1 : sp - 368 + 368 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold DSlA6a_1.FRMSL; repeat split; frame_cells|];
      split; [unfold DSlA6a_1.SPLL; repeat split; frame_cells|];
      EXTRA; REGS HR Hfr
    end
  end.

(* the state and the pending buffer lie on one side of the image *)
Lemma img_SL : S + 5968 <= IMG6A_LO \/ IMG6A_HI <= S.
Proof.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _).
  apply img_apartL; [| lia]. intros x Hx Hi.
  exact (zrh_img _ _ _ _ _ _ _ HL x ltac:(unfold ZRF; cbn [in_franges]; right; left; unfold ds6_SIZE; lia) Hi).
Qed.
Lemma img_PBL : PB + PBL <= IMG6A_LO \/ IMG6A_HI <= PB.
Proof.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HPB & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  apply img_apartL; [| lia]. intros x Hx Hi.
  exact (zrh_img _ _ _ _ _ _ _ HL x
           ltac:(unfold ZRF; cbn [in_franges]; right; right; right; right; right; left; lia) Hi).
Qed.

(* a separation goal against the image or its shadow: the state's and the pending buffer's sides of the image, and
   their amem ranges against the shadow *)
(*                                (speed, proof only,       mA_blkL's side-goal sweep took 27.4 s u in round b2r2): img_sep's
   whole-context Z.div_mod_to_equations generalizes every division of the context (           's finding): first try it
   over the arithmetic facts only (keep_arithd: keep_arith that also keeps disjunctions of arithmetic, as IS / IP are),
   after the four facts it poses; the 11-15 body is the fallback *)
Local Ltac is_arithZd T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZd A; is_arithZd B
  | ?A \/ ?B => is_arithZd A; is_arithZd B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arithd :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZd T then fail else clear H
         end.
Local Ltac img_sep_body KEEP :=
      pose proof img_SL as IS; pose proof img_PBL as IP;
      pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & AS5 & _);
      unfold amem_rng, SHB, HIGHMEM_LO, IMG6A_LO, IMG6A_HI, ds6_SIZE in IS, IP, AS1, AS5;
      KEEP;
      change (2 ^ 3) with 8 in *; change (2 ^ 2) with 4 in *; Z.div_mod_to_equations; lia.
Local Ltac img_sep :=
  lazymatch goal with
  | |- _ \/ _ => first [ solve [img_sep_body ltac:(keep_arithd)] | img_sep_body idtac ]
  end.
(*                      (speed, proof only,       mA_blkL's frame-preservation split took 11.4 s u in b2r2): DeflCall6u's lia helper
   (as in DeflCallFwF6a): lia with the context's disjunctions cleared, then keeping one at a time, then plain lia *)
Local Ltac lia_nd :=
  first [ solve [ repeat match goal with H : _ \/ _ |- _ => clear H end; lia ]
        | match goal with D : _ \/ _ |- _ =>
            solve [ repeat match goal with H : _ \/ _ |- _ => tryif constr_eq H D then fail else clear H end; lia ] end
        | lia ].

(* a read of one of the two .got slots *)
Local Ltac got_rd :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 8 = Some bs /\ bytes_le_to_Z bs = ?v =>
    match goal with H : cell sg m ?a0 8 _ |- _ =>
      replace (zw a) with (zw a0) by (f_equal; lia);
      eapply (cell_read_at sg m a0 8 _ v H); rewrite Z.mod_small by (cbn; lia); reflexivity
    end
  end.

(* a read of a code table's byte at index i, by its cells fact C (the hook's cells_range_auto has no table bound) *)
Local Ltac tab_rd C i :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 1 = Some bs /\ bytes_le_to_Z bs = ?v =>
    eapply (bytes_read_at sg m _ _ _ i a v C);
      [ lia | first [ pose proof (length_code_bound i); lia | pose proof (dist_code_bound i); lia ]
      | lia | first [ reflexivity | assumption | symmetry; assumption ] ]
  end.

(* a 2-byte tree count read (stride 4: the hook reads strides 1 and 2 only), by its cell fact CF *)
Local Ltac tr_rd CF :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = ?v =>
    lazymatch type of CF with cell _ _ ?a0 _ _ =>
      replace (zw a) with (zw a0) by (f_equal; change (2 ^ 2) with 4 in *; lia);
      (* no cbn here: it would unfold a table inside the index *)
      eapply (cell_read_at sg m a0 2 _ v CF); rewrite Z.mod_small by (change (8 * Z.of_nat 2) with 16; lia);
      reflexivity
    end
  end.

(* a closer for a run's side goals only, never the main goal (the one with the run's regs_ok): a failing lia on the
   main goal searches the whole open_m context *)
Local Ltac side_only tac := lazymatch goal with _ : regs_ok _ _ _ |- _ => idtac | |- _ => tac end.

(* the tally's first six stores (DeflSlow6_5_free.dist_st's X1 .. X6) *)
Definition mdistA (X : deflate_state) : deflate_state :=
  let sn := ds_sym_next X in
  let lb := ds_lit_bufsize X in
  let dist := DeflSlow6_5_free.sdist X in
  let len := wrap8 (ds_prev_length X - 3) in
  let X1 := set_sym_next X (sn + 1) in
  let X2 := set_pending_buf X1 (arr_set (ds_pending_buf X) (lb + sn) (wrap8 dist)) in
  let X3 := set_sym_next X2 (sn + 2) in
  let X4 := set_pending_buf X3 (arr_set (ds_pending_buf X2) (lb + sn + 1) (wrap8 (Z.shiftr dist 8))) in
  let X5 := set_sym_next X4 (sn + 3) in
  set_pending_buf X5 (arr_set (ds_pending_buf X4) (lb + sn + 2) (wrap8 len)).

(* IREGSL, prev_length (a3) and match_length's shadow byte (a2) as pins *)
Definition MPINSL : list (Z * expr) :=
  [(29, EVar 32%nat); (30, EAdd (EVar 32%nat) (ELit 96)); (31, EAdd (EVar 32%nat) (ELit 5900));
   (1, EAdd (EVar 32%nat) (ELit 5888)); (8, EAdd (EVar 32%nat) (ELit 168)); (9, EAdd (EVar 32%nat) (ELit 172));
   (18, EAdd (EVar 32%nat) (ELit 180)); (23, ELit 2147450880); (26, EAdd (EVar 32%nat) (ELit 184));
   (17, EAdd (EVar 32%nat) (ELit 160)); (16, EAdd (EVar 32%nat) (ELit 176)); (5, EAdd (EVar 32%nat) (ELit 164));
   (2, EVar 33%nat);
   (19, EShr (EAdd (EVar 32%nat) (ELit 128)) 3); (22, EShr (EAdd (EVar 32%nat) (ELit 144)) 3);
   (6, EShr (EAdd (EVar 32%nat) (ELit 172)) 3); (25, EShr (EAdd (EVar 32%nat) (ELit 140)) 3);
   (27, EShr (EAdd (EVar 32%nat) (ELit 120)) 3); (20, EShr (EAdd (EVar 32%nat) (ELit 112)) 3);
   (21, EShr (EAdd (EVar 32%nat) (ELit 88)) 3); (7, EShr (EAdd (EVar 32%nat) (ELit 160)) 3);
   (13, EVar 41%nat); (12, EAdd (EShr (EAdd (EVar 32%nat) (ELit 160)) 3) (ELit 2147450880))].

(* vars: 35 strstart, 36 lookahead, 37 PB, 38 lit_bufsize, 39 prev_match, 40 sym_next, 41 prev_length, 42 lc *)
(*                       zlib 1.4's ASan code (        ..        ) reloads sym_next (lwu 12(ra), the value it just
   stored) and sym_buf (ld 0(ra)) before the second and the third byte store (re-reads of a known cell: the
   executor takes no read value for them), and computes &_length_code pc-relatively (auipc; 1.3.1 read it from the
   .got slot: the        read is gone) *)
Definition MARDL : list (option expr) :=
  [RVal (ELit 0); RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 180)) 3) (ELit 2147450880)); RVal (ELit 0);
   RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (ELit 0);
   RVal (EAdd (EVar 37%nat) (EVar 38%nat)); RVal (EVar 39%nat); RVal (EVar 40%nat);
   RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 42%nat)].

(* the stored dist bytes against the model's: addw(strstart, ~prev_match) and its srlw 8 *)
Lemma tdloL : forall a b, (wrap16 (wrap32 (a - 1 - b))) mod 2 ^ 8 = (szwrap 32 (a + Z.lxor b (-1))) mod 2 ^ 8.
Proof.
  intros a b. rewrite DeflSlow6_5b_free.lxor_m1, wrap16_mod, wrap32_mod.
  rewrite !DeflSlow6_5_free.mod_pow2_le by lia.
  rewrite <- (DeflSlow6_5_free.mod_pow2_le (szwrap 32 (a + (- b - 1))) 8 32) by lia.
  rewrite szwrap_eqm by lia. rewrite DeflSlow6_5_free.mod_pow2_le by lia.
  f_equal. lia.
Qed.
Lemma tdhiL : forall a b,
  (Z.shiftr (wrap16 (wrap32 (a - 1 - b))) 8) mod 2 ^ 8 = ((a + Z.lxor b (-1)) mod 2 ^ 32 / 2 ^ 8) mod 2 ^ 8.
Proof.
  intros a b. rewrite Z.shiftr_div_pow2 by lia. rewrite !DeflSlow6_5b_free.shr8_mod8. f_equal.
  rewrite DeflSlow6_5b_free.lxor_m1, wrap16_mod, wrap32_mod. rewrite !DeflSlow6_5_free.mod_pow2_le by lia.
  f_equal. lia.
Qed.

(* lw sign-extends prev_match (which may be >= 2^31); addw / the byte stores see it only mod 2^32 *)
Lemma lx_sxL : forall a b, (a + Z.lxor (szwrap 32 b) (-1)) mod 2 ^ 32 = (a + Z.lxor b (-1)) mod 2 ^ 32.
Proof.
  intros a b. rewrite !DeflSlow6_5b_free.lxor_m1.
  replace (a + (- szwrap 32 b - 1)) with ((a - 1) - szwrap 32 b) by lia.
  replace (a + (- b - 1)) with ((a - 1) - b) by lia.
  rewrite Zminus_mod, (Zminus_mod (a - 1) b), szwrap_eqm by lia. reflexivity.
Qed.
Lemma lx_sx2L : forall a b, szwrap 32 (a + Z.lxor (szwrap 32 b) (-1)) = szwrap 32 (a + Z.lxor b (-1)).
Proof.
  intros a b. rewrite <- (szwrap_mod 32 (a + Z.lxor (szwrap 32 b) (-1))) by lia. rewrite lx_sxL.
  apply szwrap_mod. lia.
Qed.
Local Ltac reg1x HR Hfr :=
  first [ reg1 HR Hfr
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            rewrite ?lx_sx2L, ?lx_sxL;
            first [ reflexivity | f_equal; lia ] end ].

Lemma mA_blkL : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> TABFL m -> IREGSL regs ->
  getr regs 13 = zw (ds_prev_length X) -> getr regs 12 = zw ((S + 160) / 2 ^ 3 + 2147450880) ->
  3 <= ds_prev_length X <= 258 -> 0 <= ds_strstart X < 2 ^ 31 -> 0 <= ds_lookahead X < 2 ^ 31 ->
  0 <= ds_prev_match X < 2 ^ 32 ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * ds_lit_bufsize X ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_slow + 0x760)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_slow + 0x868)) : word) M s6a_rom)
    /\ DI m1 M (mdistA X) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ getr R 10 = zw (arr_get length_code_a (ds_prev_length X - 3) * 2 ^ 2)
    /\ getr R 14 = zw (szwrap 32 (ds_strstart X + Z.lxor (ds_prev_match X) (-1)))
    /\ getr R 11 = zw (ds_strstart X) /\ getr R 15 = zw (ds_lookahead X)
    /\ getr R 24 = zw ((S + 172) / 2 ^ 3 + 2147450880)
    /\ (forall r : reg, reg_in r [10; 11; 13; 14; 15; 16; 17; 24]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL HTAB HRG P13 P12 Hpl Hstr Hlk Hpm Hsn0 Hsn3.
  open_m HDI HAF HSPL.
  pose proof HRG as ((Q29 & Q30 & Q31 & Q1 & Q8 & Q9 & Q18 & Q23 & Q26 & Q17 & Q16 & Q5 & Q2)
                     & Q19 & Q22 & Q6 & Q25 & Q27 & Q20 & Q21 & Q7).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof HTAB as (TL1 & TD1).
  pose proof HRZ as (_ & _ & _ & _ & _ & _ & (HROD & _) & _).
  unfold rod6a, trees_rod_clear6a, trees_rod_clear in HROD.
  pose proof (lc_cellsL m (proj1 HROD)) as LCc.
  pose proof (ds6a_strstart _ _ _ _ Hsc) as C172. pose proof (ds6a_lookahead _ _ _ _ Hsc) as C180.
  pose proof (ds6a_prev_match _ _ _ _ Hsc) as C164.
  pose proof (ds6a_sym_buf _ _ _ _ Hsc) as C5888. pose proof (ds6a_sym_next _ _ _ _ Hsc) as C5900.
  unfold cell in C172, C180, C164, C5888, C5900.
  pose proof (length_code_bound (ds_prev_length X - 3)) as Hlc.
  assert (Hm8 : (ds_prev_length X + -3) mod 2 ^ 8 = ds_prev_length X - 3) by (rewrite Z.mod_small by lia; lia).
  pose proof (tdloL (ds_strstart X) (ds_prev_match X)) as Ed0. pose proof (tdhiL (ds_strstart X) (ds_prev_match X)) as Ed1.
  change (wrap16 (wrap32 (ds_strstart X - 1 - ds_prev_match X))) with (DeflSlow6_5_free.sdist X) in Ed0, Ed1.
  run_gen MPINSL 80%nat [false; false; false; true; false; false; false; false; false] MARDL
    [(35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 2 ^ 63); (38%nat, 2 ^ 16); (39%nat, 2 ^ 32); (40%nat, 2 ^ 18);
     (41%nat, 259); (42%nat, 29)]
    [ds_strstart X; ds_lookahead X; PB; ds_lit_bufsize X; ds_prev_match X; ds_sym_next X; ds_prev_length X;
     arr_get length_code_a (ds_prev_length X - 3)].
  (*                                (speed, proof only,       this sweep took 28.79 s u in round b2r1): the same six closers, the
     syntactic readers first (got_rd / tab_rd / spill_rd match the read goal's shape and fail at once on others), the
     lia-based ones after, so a read goal no longer pays bcond_close's failing whole-context lia or region_sep's apart
     tries. solve [..] keeps a closer only where it closes the goal, so the order changes speed, not what is proved *)
  (*                       and not on the run's main goal (the one with regs_ok in its context, run_gen's own test): there the closers
     cannot close it, and bcond_close's rewrites ran a lia per mod 2 ^ 64 subterm of the end state (22.3 s u in b2r3) *)
  (*                       one sentence per side goal (the        7 side goals before the main goal, each closed; a plain sentence works on
     the first goal), region_sep_k before img_sep, the 11-15 region_sep after it; the all: sentence after them is the
     fallback for any goal left (on the main goal it stops at once) *)
  (*                       each of the 7 sentences tries first the closer that closed its goal in the timed       (goal 1 spill_rd,
     2 region_sep, 3-6 img_sep, 7 tab_rd; 3.5 - 4.0 s u per image goal in b2r5 with region_sep_k first), then the
     full list, so another goal order only costs time *)
  try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ =>
         solve [spill_rd | got_rd | tab_rd LCc (ds_prev_length X - 3) | region_sep_k | img_sep | region_sep | bcond_close] end).
  try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ =>
         solve [region_sep_k | spill_rd | got_rd | tab_rd LCc (ds_prev_length X - 3) | img_sep | region_sep | bcond_close] end).
  try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ =>
         solve [img_sep | spill_rd | got_rd | tab_rd LCc (ds_prev_length X - 3) | region_sep_k | region_sep | bcond_close] end).
  try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ =>
         solve [img_sep | spill_rd | got_rd | tab_rd LCc (ds_prev_length X - 3) | region_sep_k | region_sep | bcond_close] end).
  try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ =>
         solve [img_sep | spill_rd | got_rd | tab_rd LCc (ds_prev_length X - 3) | region_sep_k | region_sep | bcond_close] end).
  try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ =>
         solve [img_sep | spill_rd | got_rd | tab_rd LCc (ds_prev_length X - 3) | region_sep_k | region_sep | bcond_close] end).
  try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ =>
         solve [tab_rd LCc (ds_prev_length X - 3) | spill_rd | got_rd | region_sep_k | img_sep | region_sep | bcond_close] end).
  all: try (lazymatch goal with
            | _ : regs_ok _ _ _ |- _ => fail
            | |- _ => solve [spill_rd | got_rd | tab_rd LCc (ds_prev_length X - 3) | region_sep_k | img_sep | region_sep | bcond_close]
            end).
  apartF 0%nat 5%nat A05.
  lazymatch goal with Hms : mstepsF _ _ _ _ |- _ => rewrite ?lx_sx2L, ?lx_sxL in Hms end.
  (*                                (speed, proof only,       this finish was one 20.34 s u sentence in round b2r1): its steps in the
     same order, one sentence each; di_fwd and af_fwd_rec one store per sentence over the 6-store tower, bottom first
     (their first branches stop at a level whose fact exists); the lazymatch's three hypotheses are renamed first *)
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    rename HR into pfHR; rename Hfr into pfHfr; rename Hms into pfHms end.
  lazymatch type of pfHms with mstepsF _ _ _ (mkst ?R _ ?M _) =>
    let M5 := wb_down constr:(5%nat) M in di_fwd HDI M5 [KSymNext] end.
  lazymatch type of pfHms with mstepsF _ _ _ (mkst ?R _ ?M _) =>
    let M4 := wb_down constr:(4%nat) M in
    di_fwd HDI M4 [KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X) (DeflSlow6_5_free.sdist X)] end.
  lazymatch type of pfHms with mstepsF _ _ _ (mkst ?R _ ?M _) =>
    let M3 := wb_down constr:(3%nat) M in
    di_fwd HDI M3 [KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X) (DeflSlow6_5_free.sdist X); KSymNext] end.
  lazymatch type of pfHms with mstepsF _ _ _ (mkst ?R _ ?M _) =>
    let M2 := wb_down constr:(2%nat) M in
    di_fwd HDI M2
      [KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X) (DeflSlow6_5_free.sdist X);
       KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X + 1) (Z.shiftr (DeflSlow6_5_free.sdist X) 8)] end.
  lazymatch type of pfHms with mstepsF _ _ _ (mkst ?R _ ?M _) =>
    let M1 := wb_down constr:(1%nat) M in
    di_fwd HDI M1
      [KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X) (DeflSlow6_5_free.sdist X);
       KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X + 1) (Z.shiftr (DeflSlow6_5_free.sdist X) 8);
       KSymNext] end.
  lazymatch type of pfHms with mstepsF _ _ _ (mkst ?R _ ?M _) =>
    di_fwd HDI M
      [KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X) (DeflSlow6_5_free.sdist X);
       KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X + 1) (Z.shiftr (DeflSlow6_5_free.sdist X) 8);
       KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X + 2) (wrap8 (ds_prev_length X - 3))] end.
  lazymatch type of pfHms with mstepsF _ _ _ (mkst ?R _ ?M _) =>
    let M5 := wb_down constr:(5%nat) M in af_fwd_rec HAF M5 end.
  lazymatch type of pfHms with mstepsF _ _ _ (mkst ?R _ ?M _) =>
    let M4 := wb_down constr:(4%nat) M in af_fwd_rec HAF M4 end.
  lazymatch type of pfHms with mstepsF _ _ _ (mkst ?R _ ?M _) =>
    let M3 := wb_down constr:(3%nat) M in af_fwd_rec HAF M3 end.
  lazymatch type of pfHms with mstepsF _ _ _ (mkst ?R _ ?M _) =>
    let M2 := wb_down constr:(2%nat) M in af_fwd_rec HAF M2 end.
  lazymatch type of pfHms with mstepsF _ _ _ (mkst ?R _ ?M _) =>
    let M1 := wb_down constr:(1%nat) M in af_fwd_rec HAF M1 end.
  lazymatch type of pfHms with mstepsF _ _ _ (mkst ?R _ ?M _) => af_fwd_rec HAF M end.
  lazymatch type of pfHms with mstepsF _ _ _ (mkst ?R _ ?M _) => exists R, M end.
  split; [exact pfHms|].
  split; [eq_DI; unfold mdistA; st_close idtac |].
  split; [the_AF|].
  (*                       the frame-preservation side goals by lia_nd (the context's disjunctions dropped first) *)
  (*                       one store level per sentence (the 6-store tower; 4.10 s u as one sentence in b2r3), then the cell itself *)
  split.
  { intros a0 w0 v0 Hc Ha1 Ha2.
    apply cell_write_other; [ | lia_nd | cbn; lia_nd | lia_nd | rewrite ?length_Z_to_le_bytes; cbn; lia_nd
                            | rewrite ?length_Z_to_le_bytes; cbn; lia_nd ].
    apply cell_write_other; [ | lia_nd | cbn; lia_nd | lia_nd | rewrite ?length_Z_to_le_bytes; cbn; lia_nd
                            | rewrite ?length_Z_to_le_bytes; cbn; lia_nd ].
    apply cell_write_other; [ | lia_nd | cbn; lia_nd | lia_nd | rewrite ?length_Z_to_le_bytes; cbn; lia_nd
                            | rewrite ?length_Z_to_le_bytes; cbn; lia_nd ].
    apply cell_write_other; [ | lia_nd | cbn; lia_nd | lia_nd | rewrite ?length_Z_to_le_bytes; cbn; lia_nd
                            | rewrite ?length_Z_to_le_bytes; cbn; lia_nd ].
    apply cell_write_other; [ | lia_nd | cbn; lia_nd | lia_nd | rewrite ?length_Z_to_le_bytes; cbn; lia_nd
                            | rewrite ?length_Z_to_le_bytes; cbn; lia_nd ].
    apply cell_write_other; [ | lia_nd | cbn; lia_nd | lia_nd | rewrite ?length_Z_to_le_bytes; cbn; lia_nd
                            | rewrite ?length_Z_to_le_bytes; cbn; lia_nd ].
    exact Hc. }
  repeat (split; [reg1x pfHR pfHfr|]).
  fr_weak pfHfr.
Qed.

End Walk.
End FXG.

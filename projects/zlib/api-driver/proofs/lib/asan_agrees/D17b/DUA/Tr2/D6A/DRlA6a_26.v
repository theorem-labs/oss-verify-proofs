(*                     (claim              ; planner                WRITTEN             ):
   D17b/DUA/Tr2/D6A/DRlA6a_26.v, the r2 port of         /       D17b/D6A/DRlA6a_26.v (replay-free by grep -c) through
             's relabel_a1 + repath_a1 and my w9_fix pass (stage md5             ). EDITS (                , counted):
   RETARGET of the image range, 1 x the 11-15 literal range (its img_lo and span as numerals) -> `rng RNG AddrA.img_lo
   (AddrA.img_hi - AddrA.img_lo)`, r2 DeflKitF6a's form (as the placed DStA6a_2); the other decimals of that value are
   numeric bounds and stay; the Zify flag Ltac is #[local] (                  ). Every other line is the relabelled
   11-15 text.
   SECOND PASS (                 , in the placed sibling DRlA6a_7's forms): RETARGET of HIS (the image's shadow range,
   1 x two numerals) -> `rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo)`;
   PROOF ONLY: div_lia0 takes            's keep_arith block (    ),                 sibling. *)
(* reloc14 d00b5191eb8d181509ba4c1b8622d22d *)
               
(*                   (ASan deflate side, footprint form;           item 3, the rle lz arm): deflate_rle on the dsl
   ASan image, the composition, part 6: the tail (tail_runR, DSlA6a_32.tail_runL's shape: insert := 0, then
   FLUSH_BLOCK(s, 1) on Z_FINISH or FLUSH_BLOCK(s, 0) when sym_next != 0, each through _tr_flush_block (FBDI),
   block_start := strstart, _tr_flush_bits and the inline flush_pending (fp_tail1R / fp_tail0R, fp_loopR's shape)), to
   the epilogue with a0 = bs_code. Generated from drl26.pre + drl26site.part (x2) + drl26tail.part by
                             Kit: DRlA6a_1's (                      ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require DeflBlkApi6_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA FrameHeapA DeflBlkApiF6a DStA6a_Y TreesApiF6a FlushPendF6a.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2 RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel TreesTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DS6a DKBase6a TreesRod6a TreesApi6a TrApi6a DeflBlkApi6a DeflKit6a ShadowE1 ShadowSym Callee6a CalleeF6a CalleeFk6a DeflKitA6a TrSmallApiF6a DeflKitF6a.
Import ListNotations.
Local Open Scope Z_scope.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require DeflRle6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DRlA6a_1.
Import DRlA6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DRlA6a_9 DRlA6a_11 DRlA6a_12 DRlA6a_13 DRlA6a_20 DRlA6a_21 DRlA6a_22.
(*                     , zlib 1.4: the wrap / pending preservation lemmas of the finish test (as DSlA6a_32) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require DeflSlow6_9p.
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
Local Abbreviation SP := (sp - 256).
Local Abbreviation K := DRLE_FRAME6a.
Local Abbreviation FR := DRLE_FR6a.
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
Lemma FRf : rng RNG (sp - 4992) 4992.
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

(*             (    , proof only): keep only the Z-arithmetic facts before a whole-context Z.div_mod_to_equations
   (w55 Ltac profile: 72 percent of InitBlk6a's run-320 sentence was that tactic generalizing every division in the
   context). The 11-15 tactics stay as the fallback of each first [..]. *)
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
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0].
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
    symexF s6a_segs drlCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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
        | rewrite land7_kS by lia; reflexivity
        | rewrite mod8_offS by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offS : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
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
  ((Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offS; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqS; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqS; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 256, HB1 : sp - 256 + 256 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offS; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0S; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DRLE_FRAME6a in H.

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
  unfold DRLE_FR6a, DRLE_FRAME6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DRLE_FR6a; lia | lia]|].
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
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold DRLE_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold DRLE_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(* the DI base after dia_top's frame stores agrees with the old one outside the frame [sp - 256, sp) (the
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
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DRLE_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L112 & L32 & L40 & L24 & L8 & L16 & L160 & L128 & L152 & L136 & L144 & L104 & L96 & L88
                      & L80 & L72 & L64 & L56 & L48);
  unfold cell in L112, L32, L40, L24, L8, L16, L160, L128, L152, L136, L144, L104, L96, L88, L80, L72, L64, L56, L48;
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
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
      end
  end.


Local Abbreviation FRMSL := (DRlA6a_1.FRMSL sp).
Local Abbreviation SPLL := (DRlA6a_1.SPLL S flush sp).
Local Abbreviation HREGSL := (DRlA6a_1.HREGSL S sp).
Local Abbreviation fp_towerL := (DRlA6a_1.fp_towerL S p zp).
Local Abbreviation FRETR := (DRlA6a_1.FRETR S sp).
Local Abbreviation FREGSR := (DRlA6a_1.FREGSR S sp).
Local Abbreviation TREGSR := (DRlA6a_1.TREGSR S sp).
Local Abbreviation SREGSR := (DRlA6a_1.SREGSR S sp).
Local Abbreviation LREGSR := (DRlA6a_1.LREGSR S p sp).
Local Ltac k34 Hfr := unfold DRlA6a_1.K34;
  split; [rewrite (Hfr 3%bv eq_refl); reflexivity | rewrite (Hfr 4%bv eq_refl); reflexivity].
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

(* a branch condition over 32-bit values read back as 64-bit (subw / addw / lw, then an unsigned compare) *)
Local Ltac bcond_close :=
  rewrite ?szwrap32_small by lia;
  repeat first [ rewrite (Z.mod_small _ (2 ^ 64)) by lia | rewrite mod64_negS by lia ];
  lia.

(* the frame facts as cells, for frame_cells across a run's frame stores *)
Local Ltac keep_frame HFRM HSPL :=
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold DRlA6a_1.FRMSL in F;
  destruct F as (F264 & F256 & F248 & F240 & F232 & F224 & F216 & F208 & F200 & F192 & F184 & F176 & F168);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold DRlA6a_1.SPLL in K;
  destruct K as (K112 & K32 & K40 & K24 & K8 & K16 & K160 & K128 & K152 & K136 & K144 & K104 & K96 & K88
                 & K80 & K72 & K64 & K56 & K48).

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
Local Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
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
              | KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold DRLE_FR6a; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              end;
              clear H1
          end
      end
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
Local Ltac af_fwd_rec HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      af_fwd_rec HAF M1;
      lazymatch goal with H1 : AF6a _ _ _ _ _ _ _ M1 |- _ =>
        let H2 := fresh "HAF" in
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DRLE_FR6a; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              | pose proof (AF_wbytes ROM mem S p zp ds flush ra sp K FR HA (ds_strm ds) M1 a bs H1 ltac:(lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; gdo_sub) ltac:(lia)) as H2 ];
        clear H1
      end
  | _ => let H := fresh "HAF" in pose proof HAF as H
  end.

(* a run's end with frame stores: DI / AF across them, FRMSL / SPLL / the extra cells, the register facts *)
Local Ltac st_fin HDI HAF EXTRA REGS :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 256) by lia; assert (HB1 : sp - 256 + 256 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold DRlA6a_1.FRMSL; repeat split; frame_cells|];
      split; [unfold DRlA6a_1.SPLL; repeat split; frame_cells|];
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
Local Ltac img_sep :=
  lazymatch goal with
  | |- _ \/ _ =>
      pose proof img_SL as IS; pose proof img_PBL as IP;
      pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & AS5 & _);
      unfold amem_rng, SHB, HIGHMEM_LO, IMG6A_LO, IMG6A_HI, ds6_SIZE in IS, IP, AS1, AS5;
      change (2 ^ 3) with 8 in *; change (2 ^ 2) with 4 in *; Z.div_mod_to_equations; lia
  end.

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

(** * The heap of lz_contract6aF r2, the model's flush_block safety, the callees (DRlA6a_21 / _22's) *)
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.
(* Spec.AsanCtrl in full: DeflCallFwF6a's imports bring another AsanCtrl into scope (DRlA6a_25 on) *)
Variable AHEAPa : ABase.alayout -> footprint -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate ->
                  list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate) (LB : list ABase.ablock)
          (CI : list (Z * Z)).
Hypothesis HFRAME : FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis HATOP : RunConst.ATOP + 4096 + K <= sp.
Hypothesis HLIVE : DeflBlkApiF6a.lz_live LB S p zp ds.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
Hypothesis HFB : DRlA6a_21.FBDI ROM mem S p zp ds flush ra sp RNG AHEAPa L st LB FBSAFE.

Local Abbreviation LINV := (DRlA6a_20.LINV ROM mem S p zp ds flush ra sp RNG AHEAPa L st LB).
Local Abbreviation FKEEP := (DRlA6a_20.FKEEP sp).
Local Abbreviation KEEP := DRlA6a_20.KEEP.
Local Abbreviation FTREGSR := (DRlA6a_9.FTREGSR S sp).
Local Abbreviation flush_ok := (DeflSlow6_M_free.flush_ok6 FBSAFE).
Local Abbreviation linv_step1 := (DRlA6a_20.linv_step1 ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                    HFRAME HATOP HLIVE).
Local Abbreviation linv_step := (DRlA6a_20.linv_step ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                   HFRAME HATOP HLIVE).
Local Abbreviation FKEEP_all := (DRlA6a_20.FKEEP_all ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                   HFRAME HATOP HLIVE).
Local Abbreviation SPLL_keep2 := (DRlA6a_20.SPLL_keep2 ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                    HFRAME HATOP HLIVE).
Local Abbreviation KEEP_via := (DRlA6a_20.KEEP_via ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                  HFRAME HATOP HLIVE).
Local Abbreviation loop_flushR := (@DRlA6a_22.loop_flushR _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                     LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB).
Local Abbreviation fbdi_atR := (@DRlA6a_22.fbdi_atR _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                  LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB).
Local Notation olenX X := (Z.of_nat (length (cs_out_rev (ds_strm X)))).
Local Abbreviation fbo_fpR := (@DRlA6a_22.fbo_fpR _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB).
Local Abbreviation fp_copy_tailR := (@DRlA6a_21.fp_copy_tailL _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                      LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE).
Local Abbreviation fp_out_monoR := (@DRlA6a_21.fp_out_monoL _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                     LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE).
Local Abbreviation tfb_strmR := (@DRlA6a_21.tfb_strmL _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                  LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE).
Local Abbreviation fkeep_agreeR := (@DRlA6a_21.fkeep_agree _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                     LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE).
Local Abbreviation fp_len_equR := (DRlA6a_9.fp_len_equR ROM mem S p zp ds flush ra sp RNG HA HF).

Local Ltac via1 H := lazymatch goal with |- getr _ ?r = _ => rewrite (H r eq_refl) end.

Local Ltac apartH HH0 i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH0 i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE in H.

(** * The tail's model (DSlA6a_32's tail_finL / tail_nfL / tail_noneL) *)
(*                     , zlib 1.4: the model's deflate_tail (spec/zmodel/DeflateBlk.v, fin14) turns finish_started
   into finish_done when nothing is pending and the stream is raw (as DFsA6a_33.tail_finF) *)
Lemma tail_finR : forall s fl, fl = 4 ->
  deflate_tail s fl = (flush_block_only s 1,
                       if cs_avail_out (ds_strm (flush_block_only s 1)) =? 0
                       then (if negb (ds_pending (flush_block_only s 1) =? 0)
                                || negb (ds_wrap (flush_block_only s 1) =? 0) then finish_started else finish_done)
                       else finish_done).
Proof.
  intros s fl ->. unfold deflate_tail. replace (Z.eqb 4 Z_FINISH) with true by reflexivity. cbv beta iota.
  pose proof (DeflSlow6_M_free.flush_block_fst s 1) as E1. pose proof (DeflSlow6_M_free.flush_block_snd s 1) as E2.
  rewrite E1 in E2. destruct (flush_block s 1) as [s' o]. cbn [fst snd] in E1, E2. subst s' o.
  destruct (cs_avail_out (ds_strm (flush_block_only s 1)) =? 0); [|reflexivity].
  destruct (negb (ds_pending (flush_block_only s 1) =? 0) || negb (ds_wrap (flush_block_only s 1) =? 0)); reflexivity.
Qed.

(*                       set_block_start and set_insert keep the wrapper (for the 1.4 finish test) *)
Lemma sbs_wrapR : forall s v, ds_wrap (set_block_start s v) = ds_wrap s.
Proof. intros s v. destruct s; reflexivity. Qed.
Lemma sins_wrapR : forall s v, ds_wrap (set_insert s v) = ds_wrap s.
Proof. intros s v. destruct s; reflexivity. Qed.

Lemma tail_nfR : forall s fl, fl <> 4 -> ds_sym_next s <> 0 ->
  deflate_tail s fl = (flush_block_only s 0,
                       if cs_avail_out (ds_strm (flush_block_only s 0)) =? 0 then need_more else block_done).
Proof.
  intros s fl Hf Hs. unfold deflate_tail, Z_FINISH.
  destruct (Z.eqb_spec fl 4) as [E|E]; [lia|]. destruct (Z.eqb_spec (ds_sym_next s) 0) as [E'|E']; [lia|].
  cbn [negb].
  pose proof (DeflSlow6_M_free.flush_block_fst s 0) as E1. pose proof (DeflSlow6_M_free.flush_block_snd s 0) as E2.
  rewrite E1 in E2. destruct (flush_block s 0) as [s' o]. cbn [fst snd] in E1, E2. subst s' o.
  destruct (cs_avail_out (ds_strm (flush_block_only s 0)) =? 0); reflexivity.
Qed.

Lemma tail_noneR : forall s fl, fl <> 4 -> ds_sym_next s = 0 -> deflate_tail s fl = (s, block_done).
Proof.
  intros s fl Hf Hs. unfold deflate_tail, Z_FINISH. destruct (Z.eqb_spec fl 4) as [E|E]; [lia|]. rewrite Hs.
  reflexivity.
Qed.

(** * Site 1's inline flush_pending: _tr_flush_bits (ret f + 0xbec), len = min(pending, avail_out), the copy
    (__asan_memcpy, ret f + 0xc70) and its stores, to f + 0xcfc (fp_loopR's shape) *)
Lemma fp_tail1R : forall mem0 m1 m X9 regs0 regs,
  LINV mem0 m1 m X9 regs0 -> KEEP regs0 regs ->
  getr regs 10 = zw S -> getr regs 9 = zw S -> getr regs 19 = zw 2147450880 -> getr regs 24 = zw strm ->
  getr regs 22 = zw (S / 2 ^ 3 + 2147450880) ->
  getr regs 1 = ((waddr! (AddrA.f_deflate_rle + 0xbdc)) : word) -> getr regs 2 = zw SP ->
  getr regs 27 = zw S ->
  BINV PBL X9 -> ds_pending (tr_flush_bits X9) <= PBL ->
  0 <= ds_pending (tr_flush_bits X9) < 2 ^ 31 -> 0 <= ds_pending_out (tr_flush_bits X9) ->
  ds_pending_out (tr_flush_bits X9) + fp_len (tr_flush_bits X9) <= PBL ->
  0 <= cs_total_out (ds_strm (tr_flush_bits X9)) < 2 ^ 64 ->
  exists R m1' M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f__tr_flush_bits) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_rle + 0xce4)) : word) M s6a_rom)
    /\ LINV mem0 m1' M (flush_pending X9) regs0 /\ KEEP regs0 R
    /\ getr R 13 = zw 2147450880 /\ getr R 22 = zw (S / 2 ^ 3 + 2147450880) /\ getr R 2 = zw SP
    (*                     , zlib 1.4: S stays in s11 for the return test (DRlA6a_12.tret1_blkR) *)
    /\ getr R 27 = zw S.
Proof.
  intros mem0 m1 m X9 regs0 regs HL0 HK P10 P9 P19 P24 P22 P1 P2 P27 HBI Hroom Hpd Hpo0 Hpo1 Htot.
  pose proof HL0 as (HA0 & _ & _ & HDI & HAF & HSPL & HFRM & _ & _).
  pose proof (dka_h _ _ _ _ _ _ _ _ _ _ _ HA0) as HH0.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH0) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA0) as HHI. unfold HIGHMEM_LO, DRLE_FRAME6a, DRLE_FR6a in *.
  apartH HH0 0%nat 1%nat A01. apartH HH0 0%nat 5%nat A05.
  (* _tr_flush_bits *)
  destruct (DeflKitF6a.call_bits6aF ROM mem0 S p zp ds flush ra sp K FR RNG HA0 HF TFBITS regs m1 m X9
              ((waddr! (AddrA.f_deflate_rle + 0xbdc)) : word) SP HDI HAF ltac:(apply ret_ok_even; reflexivity)
              HBI Hroom ltac:(unfold FB_FRAME6a, DRLE_FRAME6a, DRLE_FR6a; lia) P10 P1 P2)
    as (R1 & M1 & Hms1 & HDI1 & HAF1 & Hfr1 & Hag1).
  assert (FB1 : forall x, in_franges (Fbits6a S p ds SP) x -> ~ (sp - 256 <= x < sp)).
  { intros x Hx. unfold Fbits6a, FB_FRAME6a in Hx. cbn [in_franges] in Hx. unfold ds6_SIZE in *. lia. }
  pose proof (fkeep_agreeR _ m M1 Hag1 FB1) as Kp1.
  assert (HL1 : LINV mem0 m1 M1 (tr_flush_bits X9) regs0).
  { apply (linv_step1 mem0 m1 m X9 regs0 M1 _ HL0 HDI1 HAF1 (FKEEP_all m M1 Kp1)).
    rewrite tfb_strmR. lia. }
  assert (HK1 : KEEP regs0 R1) by (apply (KEEP_via _ _ _ _ HK Hfr1); reflexivity).
  pose proof (tfb_strmR X9) as ES.
  set (X10 := tr_flush_bits X9) in *.
  pose proof HDI1 as (_ & (_ & _ & _ & _ & _ & _ & _ & HC1) & _). pose proof HC1 as (_ & _ & _ & _ & Eout & Hao & Hol).
  pose proof (DeflSlow6_1_free.wf_ao _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH0)) as Wao.
  pose proof (fp_len_equR X10 ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
  pose proof (SPLL_keep2 m M1 HSPL (FKEEP_all m M1 Kp1)) as HSPL1.
  (* the length and the dispatch *)
  destruct (DRlA6a_12.tfpc1_blkR ROM mem0 S p zp ds flush ra sp RNG HA0 HF R1 m1 M1 X10 HDI1 HAF1 HSPL1
              ltac:(via1 Hfr1; exact P9) ltac:(via1 Hfr1; exact P19) ltac:(via1 Hfr1; exact P22)
              ltac:(via1 Hfr1; exact P24) ltac:(via1 Hfr1; exact P2) ltac:(lia) ltac:(lia))
    as (R2 & Hms2 & T0 & TN & Hfr2).
  assert (HK2 : KEEP regs0 R2) by (apply (KEEP_via _ _ _ _ HK1 Hfr2); reflexivity).
  rewrite DeflM.flush_pending_eq. cbv zeta. fold X10.
  unfold DRlA6a_12.tfpc1_pc in Hms2.
  revert Hms2. destruct (Z.eqb_spec (fp_len X10) 0) as [Hz|Hnz]; intros Hms2.
  - (* nothing to copy *)
    destruct (T0 Hz) as (B13 & B22 & B2).
    exists R2, m1, M1. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HL1|]. split; [exact HK2|]. split; [exact B13|]. split; [exact B22|]. split; [exact B2|].
    via1 Hfr2; via1 Hfr1; exact P27.
  - destruct (TN Hnz) as (B10 & B11 & B12 & B1 & BF).
    assert (FO0 : olenX X9 <= olenX (fp_tail X10 (fp_len X10))).
    { pose proof (fp_out_monoR X9) as F. rewrite DeflM.flush_pending_eq in F. cbv zeta in F. fold X10 in F.
      replace (fp_len X10 =? 0) with false in F by (symmetry; apply Z.eqb_neq; exact Hnz). lia. }
    remember (Z.to_nat (fp_len X10)) as n eqn:En. assert (EL : fp_len X10 = Z.of_nat n) by lia.
    rewrite EL in *. cbv iota.
    pose proof BF as (D8 & D9 & D18 & D19 & D20 & D21 & D22 & D23 & D24 & D25 & D26 & D2).
    (* __asan_memcpy *)
    destruct (DeflKitF6a.call_amc6aF ROM mem0 S p zp ds flush ra sp K FR RNG HA0 HF AMEMCPY R2 m1 M1 X10 n
                ((waddr! (AddrA.f_deflate_rle + 0xc58)) : word) SP
                HDI1 HAF1 ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold AM_STK, DRLE_FRAME6a, DRLE_FR6a; lia) B1 D2 B10 B11 B12)
      as (R3 & M3' & Hms3 & Hag3 & C10 & C2 & Hfr3 & HGR3).
    destruct (fp_copy_tailR mem0 m1 M1 M3' X10 n HA0 HDI1 HAF1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) Hag3 HGR3)
      as (HDI3 & HAF3 & K13 & HDI5 & HAF5 & K15).
    assert (KF13 : FKEEP M1 M3') by (apply FKEEP_all; intros a w v Hc Ha1 Ha2; apply K13; [exact Hc | lia | lia]).
    pose proof (SPLL_keep2 M1 M3' HSPL1 KF13) as HSPL3.
    destruct (DRlA6a_12.tfpd1_blkR ROM mem0 S p zp ds flush ra sp RNG HA0 HF R3 _ M3' X10 (Z.of_nat n) HDI3 HAF3 HSPL3
                ltac:(unfold DRlA6a_12.TFPDREGS1; repeat split; via1 Hfr3; assumption)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as (R4 & Hms4 & F13 & F22 & F2 & Hfr4).
    exists R4, m1, (fp_towerL M3' X10 (Z.of_nat n)). split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
      eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
    split.
    { apply (linv_step1 mem0 m1 M1 X10 regs0 _ _ HL1 HDI5 HAF5).
      - apply FKEEP_all. intros a w v Hc Ha1 Ha2. apply K15; [exact Hc | lia | lia].
      - rewrite ES. exact FO0. }
    split; [apply (KEEP_via _ _ _ _ (KEEP_via _ _ _ _ HK2 Hfr3 eq_refl eq_refl) Hfr4); reflexivity|].
    split; [exact F13|]. split; [exact F22|]. split; [exact F2|].
    via1 Hfr4; via1 Hfr3; via1 Hfr2; via1 Hfr1; exact P27.
Qed.

(** * Site 1's FLUSH_BLOCK_ONLY(s, 1): _tr_flush_block (ret f + 0xb98) -> block_start := strstart, _tr_flush_bits
    (ret f + 0xbec) -> the inline flush_pending -> f + 0xcfc (loop_flushR's shape, after the call's setup) *)
Lemma fbt1R : forall mem0 m1 m X regs0 regs,
  LINV mem0 m1 m X regs0 -> KEEP regs0 regs -> getr regs0 4 = zw RTlsA.RATP_A ->
  getr regs 10 = zw S -> getr regs 11 = zw (DeflSlow6_6_free.fb_bufp p X) ->
  getr regs 12 = zw (DeflSlow6_6_free.fb_len X) -> getr regs 13 = zw 1 ->
  getr regs 1 = ((waddr! (AddrA.f_deflate_rle + 0xb88)) : word) ->
  getr regs 8 = zw ((S + 152) / 2 ^ 3 + 2147450880) -> getr regs 20 = zw ((S + 172) / 2 ^ 3 + 2147450880) ->
  getr regs 27 = zw S -> getr regs 23 = zw (S + 172) -> getr regs 2 = zw SP ->
  flush_ok X 1 ->
  (*                     , zlib 1.4: the finish test reads pending and wrap (DRlA6a_12.tret1_blkR); wrap's range comes
     from the loop's break (DRlA6a_25.rbrk_wrapR, through LEXITR), pending's from the flush facts (as
     DFsA6a_33.fbt1F) *)
  0 <= ds_wrap X < 2 ^ 31 ->
  exists R mem0' m1' M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f__tr_flush_block) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_rle + 0xce4)) : word) M s6a_rom)
    /\ LINV mem0' m1' M (flush_block_only X 1) regs0 /\ KEEP regs0 R
    /\ getr R 13 = zw 2147450880 /\ getr R 22 = zw (S / 2 ^ 3 + 2147450880) /\ getr R 2 = zw SP
    /\ getr R 27 = zw S
    /\ 0 <= ds_pending (flush_block_only X 1) < 2 ^ 63 /\ 0 <= ds_wrap (flush_block_only X 1) < 2 ^ 31.
Proof.
  intros mem0 m1 m X regs0 regs HL0 HK HTP A10 A11 A12 A13 A1 A8 A20 A23 A24 A2 HFO Hwr.
  pose proof HL0 as (HA0 & _ & _ & HDI & HAF & HSPL & _ & _ & _).
  pose proof HDI as (_ & _ & (Ews & Ehs & Elbs)).
  pose proof (DeflSlow6_1_free.wf_wsz _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ (dka_h _ _ _ _ _ _ _ _ _ _ _ HA0))) as Wws.
  pose proof HFO as HFO'. unfold DeflSlow6_M_free.flush_ok6 in HFO'. rewrite Elbs, Ews in HFO'. cbv zeta in HFO'.
  destruct HFO' as (_ & _ & Hsb & Hbs & Hstr & Hs31 & _ & Hstr8 & HB9 & Hroom9 & Hpd & Hpo0 & Hpo1 & Htot).
  destruct (fbdi_atR mem0 m1 m X regs0 regs ((waddr! (AddrA.f_deflate_rle + 0xb88)) : word) 1 HL0 HK HTP
              ltac:(apply ret_ok_even; reflexivity) HFO ltac:(lia) A10 A11 A12 A13 A2 A1)
    as (R2 & mem0' & m1' & m' & Hms2 & HL2 & Hfk2 & HK2 & Hfr2).
  set (X8 := tr_flush_block X _ _ 1) in *.
  pose proof HL2 as (HA0' & _ & _ & HDI2 & HAF2 & HSPL2 & _ & _ & _).
  destruct (DRlA6a_12.tfbr1_blkR ROM mem0' S p zp ds flush ra sp RNG HA0' HF R2 m1' m' X8 HDI2 HAF2 HSPL2
              ltac:(via1 Hfr2; exact A2) ltac:(via1 Hfr2; exact A8) ltac:(via1 Hfr2; exact A20)
              ltac:(via1 Hfr2; exact A23) ltac:(via1 Hfr2; exact A24) ltac:(lia))
    as (R3 & M3 & Hms3 & HDI3 & HAF3 & K3 & B10 & B9 & B19 & B24 & B22 & B1 & Hfr3).
  pose proof (linv_step1 mem0' m1' m' X8 regs0 M3 (set_block_start X8 (ds_strstart X8)) HL2 HDI3 HAF3
                (FKEEP_all _ _ K3) ltac:(dsred; lia)) as HL3.
  assert (HK3 : KEEP regs0 R3) by (apply (KEEP_via _ _ _ _ HK2 Hfr3); reflexivity).
  (*                     , zlib 1.4: the two values the finish test reads (DFsA6a_33.fbt1F's Pfb / Wfb) *)
  assert (Pfb : 0 <= ds_pending (flush_pending (set_block_start X8 (ds_strstart X8))) < 2 ^ 63).
  { pose proof HDI3 as (_ & (_ & _ & _ & _ & _ & _ & _ & HC4) & _). pose proof HC4 as (_ & _ & _ & _ & Eout4 & Hao4 & _).
    pose proof (DeflSlow6_1_free.wf_ao _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ (dka_h _ _ _ _ _ _ _ _ _ _ _ HA0))) as Wao4.
    pose proof (DeflSlow6_9p.tfbits_strm6p (set_block_start X8 (ds_strstart X8))) as ES4.
    rewrite DeflM.flush_pending_eq. cbv zeta.
    destruct (Z.eqb_spec (fp_len (tr_flush_bits (set_block_start X8 (ds_strstart X8)))) 0); cbv iota; [lia|].
    rewrite DeflSlow6_9p.fptail_pending6p.
    destruct (DeflSlow6_6_free.fp_len_eq (tr_flush_bits (set_block_start X8 (ds_strstart X8))) ltac:(lia)
                ltac:(rewrite ES4; lia))
      as (_ & Hl1 & Hl2). lia. }
  assert (Wfb : 0 <= ds_wrap (flush_pending (set_block_start X8 (ds_strstart X8))) < 2 ^ 31).
  { rewrite DeflM.flush_pending_eq. cbv zeta.
    destruct (fp_len (tr_flush_bits (set_block_start X8 (ds_strstart X8))) =? 0); cbv iota;
      [| rewrite DeflSlow6_9p.fptail_wrap6p]; rewrite DeflSlow6_9p.tfbits_wrap6p, sbs_wrapR;
      unfold X8; rewrite DeflSlow6_9p.tfb_wrap6p; exact Hwr. }
  destruct (fp_tail1R mem0' m1' M3 (set_block_start X8 (ds_strstart X8)) regs0 R3 HL3 HK3 B10 B9 B19 B24 B22 B1
              ltac:(via1 Hfr3; via1 Hfr2; exact A2) ltac:(via1 Hfr3; via1 Hfr2; exact A23)
              HB9 Hroom9 Hpd Hpo0 Hpo1 Htot)
    as (R4 & m1'' & M4 & Hms4 & HL4 & HK4 & C13 & C22 & C2 & C27).
  exists R4, mem0', m1'', M4. split.
  { eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
  split; [rewrite fbo_fpR; exact HL4|]. split; [exact HK4|]. split; [exact C13|]. split; [exact C22|].
  split; [exact C2|]. split; [exact C27|]. rewrite fbo_fpR. split; [exact Pfb | exact Wfb].
Qed.

(** * Site 0's inline flush_pending: _tr_flush_bits (ret f + 0xda4), len = min(pending, avail_out), the copy
    (__asan_memcpy, ret f + 0xe28) and its stores, to f + 0xeb4 (fp_loopR's shape) *)
Lemma fp_tail0R : forall mem0 m1 m X9 regs0 regs,
  LINV mem0 m1 m X9 regs0 -> KEEP regs0 regs ->
  getr regs 10 = zw S -> getr regs 9 = zw S -> getr regs 19 = zw 2147450880 -> getr regs 24 = zw strm ->
  getr regs 22 = zw (S / 2 ^ 3 + 2147450880) ->
  getr regs 1 = ((waddr! (AddrA.f_deflate_rle + 0xdc8)) : word) -> getr regs 2 = zw SP ->
  getr regs 27 = zw S ->
  BINV PBL X9 -> ds_pending (tr_flush_bits X9) <= PBL ->
  0 <= ds_pending (tr_flush_bits X9) < 2 ^ 31 -> 0 <= ds_pending_out (tr_flush_bits X9) ->
  ds_pending_out (tr_flush_bits X9) + fp_len (tr_flush_bits X9) <= PBL ->
  0 <= cs_total_out (ds_strm (tr_flush_bits X9)) < 2 ^ 64 ->
  exists R m1' M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f__tr_flush_bits) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_rle + 0xed0)) : word) M s6a_rom)
    /\ LINV mem0 m1' M (flush_pending X9) regs0 /\ KEEP regs0 R
    (*                     , zlib 1.4: site 0 keeps the shadow base in a2 (12), and S stays in s11 for the return
       test (DRlA6a_13.tret0_blkR) *)
    /\ getr R 12 = zw 2147450880 /\ getr R 22 = zw (S / 2 ^ 3 + 2147450880) /\ getr R 2 = zw SP
    /\ getr R 27 = zw S.
Proof.
  intros mem0 m1 m X9 regs0 regs HL0 HK P10 P9 P19 P24 P22 P1 P2 P27 HBI Hroom Hpd Hpo0 Hpo1 Htot.
  pose proof HL0 as (HA0 & _ & _ & HDI & HAF & HSPL & HFRM & _ & _).
  pose proof (dka_h _ _ _ _ _ _ _ _ _ _ _ HA0) as HH0.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH0) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA0) as HHI. unfold HIGHMEM_LO, DRLE_FRAME6a, DRLE_FR6a in *.
  apartH HH0 0%nat 1%nat A01. apartH HH0 0%nat 5%nat A05.
  (* _tr_flush_bits *)
  destruct (DeflKitF6a.call_bits6aF ROM mem0 S p zp ds flush ra sp K FR RNG HA0 HF TFBITS regs m1 m X9
              ((waddr! (AddrA.f_deflate_rle + 0xdc8)) : word) SP HDI HAF ltac:(apply ret_ok_even; reflexivity)
              HBI Hroom ltac:(unfold FB_FRAME6a, DRLE_FRAME6a, DRLE_FR6a; lia) P10 P1 P2)
    as (R1 & M1 & Hms1 & HDI1 & HAF1 & Hfr1 & Hag1).
  assert (FB1 : forall x, in_franges (Fbits6a S p ds SP) x -> ~ (sp - 256 <= x < sp)).
  { intros x Hx. unfold Fbits6a, FB_FRAME6a in Hx. cbn [in_franges] in Hx. unfold ds6_SIZE in *. lia. }
  pose proof (fkeep_agreeR _ m M1 Hag1 FB1) as Kp1.
  assert (HL1 : LINV mem0 m1 M1 (tr_flush_bits X9) regs0).
  { apply (linv_step1 mem0 m1 m X9 regs0 M1 _ HL0 HDI1 HAF1 (FKEEP_all m M1 Kp1)).
    rewrite tfb_strmR. lia. }
  assert (HK1 : KEEP regs0 R1) by (apply (KEEP_via _ _ _ _ HK Hfr1); reflexivity).
  pose proof (tfb_strmR X9) as ES.
  set (X10 := tr_flush_bits X9) in *.
  pose proof HDI1 as (_ & (_ & _ & _ & _ & _ & _ & _ & HC1) & _). pose proof HC1 as (_ & _ & _ & _ & Eout & Hao & Hol).
  pose proof (DeflSlow6_1_free.wf_ao _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH0)) as Wao.
  pose proof (fp_len_equR X10 ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
  pose proof (SPLL_keep2 m M1 HSPL (FKEEP_all m M1 Kp1)) as HSPL1.
  (* the length and the dispatch *)
  destruct (DRlA6a_13.tfpc0_blkR ROM mem0 S p zp ds flush ra sp RNG HA0 HF R1 m1 M1 X10 HDI1 HAF1 HSPL1
              ltac:(via1 Hfr1; exact P9) ltac:(via1 Hfr1; exact P19) ltac:(via1 Hfr1; exact P22)
              ltac:(via1 Hfr1; exact P24) ltac:(via1 Hfr1; exact P2) ltac:(lia) ltac:(lia))
    as (R2 & Hms2 & T0 & TN & Hfr2).
  assert (HK2 : KEEP regs0 R2) by (apply (KEEP_via _ _ _ _ HK1 Hfr2); reflexivity).
  rewrite DeflM.flush_pending_eq. cbv zeta. fold X10.
  unfold DRlA6a_13.tfpc0_pc in Hms2.
  revert Hms2. destruct (Z.eqb_spec (fp_len X10) 0) as [Hz|Hnz]; intros Hms2.
  - (* nothing to copy *)
    destruct (T0 Hz) as (B12 & B22 & B2).
    exists R2, m1, M1. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HL1|]. split; [exact HK2|]. split; [exact B12|]. split; [exact B22|]. split; [exact B2|].
    via1 Hfr2; via1 Hfr1; exact P27.
  - destruct (TN Hnz) as (B10 & B11 & B12 & B1 & BF).
    assert (FO0 : olenX X9 <= olenX (fp_tail X10 (fp_len X10))).
    { pose proof (fp_out_monoR X9) as F. rewrite DeflM.flush_pending_eq in F. cbv zeta in F. fold X10 in F.
      replace (fp_len X10 =? 0) with false in F by (symmetry; apply Z.eqb_neq; exact Hnz). lia. }
    remember (Z.to_nat (fp_len X10)) as n eqn:En. assert (EL : fp_len X10 = Z.of_nat n) by lia.
    rewrite EL in *. cbv iota.
    pose proof BF as (D8 & D9 & D18 & D19 & D20 & D21 & D22 & D23 & D24 & D25 & D26 & D2).
    (* __asan_memcpy *)
    destruct (DeflKitF6a.call_amc6aF ROM mem0 S p zp ds flush ra sp K FR RNG HA0 HF AMEMCPY R2 m1 M1 X10 n
                ((waddr! (AddrA.f_deflate_rle + 0xe44)) : word) SP
                HDI1 HAF1 ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold AM_STK, DRLE_FRAME6a, DRLE_FR6a; lia) B1 D2 B10 B11 B12)
      as (R3 & M3' & Hms3 & Hag3 & C10 & C2 & Hfr3 & HGR3).
    destruct (fp_copy_tailR mem0 m1 M1 M3' X10 n HA0 HDI1 HAF1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) Hag3 HGR3)
      as (HDI3 & HAF3 & K13 & HDI5 & HAF5 & K15).
    assert (KF13 : FKEEP M1 M3') by (apply FKEEP_all; intros a w v Hc Ha1 Ha2; apply K13; [exact Hc | lia | lia]).
    pose proof (SPLL_keep2 M1 M3' HSPL1 KF13) as HSPL3.
    destruct (DRlA6a_13.tfpd0_blkR ROM mem0 S p zp ds flush ra sp RNG HA0 HF R3 _ M3' X10 (Z.of_nat n) HDI3 HAF3 HSPL3
                ltac:(unfold DRlA6a_13.TFPDREGS0; repeat split; via1 Hfr3; assumption)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as (R4 & Hms4 & F12 & F22 & F2 & Hfr4).
    exists R4, m1, (fp_towerL M3' X10 (Z.of_nat n)). split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
      eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
    split.
    { apply (linv_step1 mem0 m1 M1 X10 regs0 _ _ HL1 HDI5 HAF5).
      - apply FKEEP_all. intros a w v Hc Ha1 Ha2. apply K15; [exact Hc | lia | lia].
      - rewrite ES. exact FO0. }
    split; [apply (KEEP_via _ _ _ _ (KEEP_via _ _ _ _ HK2 Hfr3 eq_refl eq_refl) Hfr4); reflexivity|].
    split; [exact F12|]. split; [exact F22|]. split; [exact F2|].
    via1 Hfr4; via1 Hfr3; via1 Hfr2; via1 Hfr1; exact P27.
Qed.

(** * Site 0's FLUSH_BLOCK_ONLY(s, 0): _tr_flush_block (ret f + 0xd50) -> block_start := strstart, _tr_flush_bits
    (ret f + 0xda4) -> the inline flush_pending -> f + 0xeb4 (loop_flushR's shape, after the call's setup) *)
Lemma fbt0R : forall mem0 m1 m X regs0 regs,
  LINV mem0 m1 m X regs0 -> KEEP regs0 regs -> getr regs0 4 = zw RTlsA.RATP_A ->
  getr regs 10 = zw S -> getr regs 11 = zw (DeflSlow6_6_free.fb_bufp p X) ->
  getr regs 12 = zw (DeflSlow6_6_free.fb_len X) -> getr regs 13 = zw 0 ->
  getr regs 1 = ((waddr! (AddrA.f_deflate_rle + 0xd74)) : word) ->
  getr regs 8 = zw ((S + 152) / 2 ^ 3 + 2147450880) -> getr regs 20 = zw ((S + 172) / 2 ^ 3 + 2147450880) ->
  getr regs 27 = zw S -> getr regs 23 = zw (S + 172) -> getr regs 2 = zw SP ->
  flush_ok X 0 ->
  exists R mem0' m1' M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f__tr_flush_block) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_rle + 0xed0)) : word) M s6a_rom)
    /\ LINV mem0' m1' M (flush_block_only X 0) regs0 /\ KEEP regs0 R
    (*                     , zlib 1.4: the base in a2 (12), S in s11 (fp_tail0R) *)
    /\ getr R 12 = zw 2147450880 /\ getr R 22 = zw (S / 2 ^ 3 + 2147450880) /\ getr R 2 = zw SP
    /\ getr R 27 = zw S.
Proof.
  intros mem0 m1 m X regs0 regs HL0 HK HTP A10 A11 A12 A13 A1 A8 A20 A23 A24 A2 HFO.
  pose proof HL0 as (HA0 & _ & _ & HDI & HAF & HSPL & _ & _ & _).
  pose proof HDI as (_ & _ & (Ews & Ehs & Elbs)).
  pose proof (DeflSlow6_1_free.wf_wsz _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ (dka_h _ _ _ _ _ _ _ _ _ _ _ HA0))) as Wws.
  pose proof HFO as HFO'. unfold DeflSlow6_M_free.flush_ok6 in HFO'. rewrite Elbs, Ews in HFO'. cbv zeta in HFO'.
  destruct HFO' as (_ & _ & Hsb & Hbs & Hstr & Hs31 & _ & Hstr8 & HB9 & Hroom9 & Hpd & Hpo0 & Hpo1 & Htot).
  destruct (fbdi_atR mem0 m1 m X regs0 regs ((waddr! (AddrA.f_deflate_rle + 0xd74)) : word) 0 HL0 HK HTP
              ltac:(apply ret_ok_even; reflexivity) HFO ltac:(lia) A10 A11 A12 A13 A2 A1)
    as (R2 & mem0' & m1' & m' & Hms2 & HL2 & Hfk2 & HK2 & Hfr2).
  set (X8 := tr_flush_block X _ _ 0) in *.
  pose proof HL2 as (HA0' & _ & _ & HDI2 & HAF2 & HSPL2 & _ & _ & _).
  destruct (DRlA6a_13.tfbr0_blkR ROM mem0' S p zp ds flush ra sp RNG HA0' HF R2 m1' m' X8 HDI2 HAF2 HSPL2
              ltac:(via1 Hfr2; exact A2) ltac:(via1 Hfr2; exact A8) ltac:(via1 Hfr2; exact A20)
              ltac:(via1 Hfr2; exact A23) ltac:(via1 Hfr2; exact A24) ltac:(lia))
    as (R3 & M3 & Hms3 & HDI3 & HAF3 & K3 & B10 & B9 & B19 & B24 & B22 & B1 & Hfr3).
  pose proof (linv_step1 mem0' m1' m' X8 regs0 M3 (set_block_start X8 (ds_strstart X8)) HL2 HDI3 HAF3
                (FKEEP_all _ _ K3) ltac:(dsred; lia)) as HL3.
  assert (HK3 : KEEP regs0 R3) by (apply (KEEP_via _ _ _ _ HK2 Hfr3); reflexivity).
  destruct (fp_tail0R mem0' m1' M3 (set_block_start X8 (ds_strstart X8)) regs0 R3 HL3 HK3 B10 B9 B19 B24 B22 B1
              ltac:(via1 Hfr3; via1 Hfr2; exact A2) ltac:(via1 Hfr3; via1 Hfr2; exact A23)
              HB9 Hroom9 Hpd Hpo0 Hpo1 Htot)
    as (R4 & m1'' & M4 & Hms4 & HL4 & HK4 & C12 & C22 & C2 & C27).
  exists R4, mem0', m1'', M4. split.
  { eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
  split; [rewrite fbo_fpR; exact HL4|]. split; [exact HK4|]. split; [exact C12|]. split; [exact C22|].
  split; [exact C2 | exact C27].
Qed.

(** * The tail (D6U's tail_run, DSlA6a_32.tail_runL's shape): f + 0xabc -> insert := 0, then Z_FINISH ?
    FLUSH_BLOCK(s, 1) : (sym_next == 0 ? block_done : FLUSH_BLOCK(s, 0)), to the epilogue f + 0xee4 *)
Lemma tail_runR : forall mem0 m1 m X regs0 regs,
  LINV mem0 m1 m X regs0 -> KEEP regs0 regs -> getr regs0 4 = zw RTlsA.RATP_A -> TREGSR regs ->
  DeflHuff6u_M.htail_ok FBSAFE X flush ->
  (*                     , zlib 1.4: the wrapper at the break (LEXITR, from DRlA6a_25.rbrk_wrapR), for the Z_FINISH
     return test (DRlA6a_12.tret1_blkR; fbt1R derives the flushed state's pending and wrap) *)
  0 <= ds_wrap X < 2 ^ 31 ->
  exists R mem0' m1' M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_rle + 0xaac)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_rle + 0xefc)) : word) M s6a_rom)
    /\ LINV mem0' m1' M (fst (deflate_tail (set_insert X 0) flush)) regs0 /\ KEEP regs0 R
    /\ getr R 10 = zw (bs_code (snd (deflate_tail (set_insert X 0) flush))) /\ getr R 2 = zw SP.
Proof.
  intros mem0 m1 m X regs0 regs HL0 HK HTP HRG HT HWX.
  pose proof HWX as HWT. rewrite <- (sins_wrapR X 0) in HWT.
  unfold DeflHuff6u_M.htail_ok in HT. cbv zeta in HT.
  destruct HT as (Hstr2 & Hbs2 & Hsn2 & HFIN & HFBT).
  assert (EX : ds_strstart (set_insert X 0) = ds_strstart X /\ ds_block_start (set_insert X 0) = ds_block_start X
               /\ ds_strm (set_insert X 0) = ds_strm X) by (dsred; repeat split).
  destruct EX as (EXs & EXb & EXo).
  pose proof HL0 as (HA0 & _ & _ & HDI & HAF & HSPL & _).
  pose proof HRG as ((Q8 & Q9 & Q19 & Q20 & Q21 & Q22 & Q23 & Q24 & Q25 & Q26 & Q27 & Q18 & Q2) & Q7 & Q28 & Q30).
  destruct (DRlA6a_11.tl_blkR ROM mem0 S p zp ds flush ra sp RNG HA0 HF regs m1 m X HDI HAF HSPL HRG
              ltac:(rewrite EXs in Hstr2; lia) ltac:(rewrite EXb in Hbs2; lia))
    as (R1 & M1 & Hms1 & HDI1 & HAF1 & K1 & TRn & TF & Hfr1).
  pose proof (linv_step1 mem0 m1 m X regs0 M1 (set_insert X 0) HL0 HDI1 HAF1 (FKEEP_all _ _ K1)
                ltac:(rewrite EXo; lia)) as HL1.
  assert (HK1 : KEEP regs0 R1) by (apply (KEEP_via _ _ _ _ HK Hfr1); reflexivity).
  pose proof HL1 as (_ & _ & _ & HDI1' & HAF1' & HSPL1 & _).
  unfold DRlA6a_11.tl_pcR in Hms1.
  revert Hms1. destruct (Z.eqb_spec flush 4) as [F4|F4]; intros Hms1.
  - (* Z_FINISH: FLUSH_BLOCK(s, 1), then finish_started / finish_done *)
    rewrite (tail_finR _ flush F4).
    destruct (TF F4) as (A10 & A11 & A12 & A13 & A1 & A8).
    destruct (fbt1R mem0 m1 M1 (set_insert X 0) regs0 R1 HL1 HK1 HTP A10 A11 A12 A13 A1 A8
                ltac:(via1 Hfr1; exact Q20) ltac:(via1 Hfr1; exact Q23) ltac:(via1 Hfr1; exact Q24)
                ltac:(via1 Hfr1; exact Q2) (HFIN F4) HWT)
      as (R2 & mem0' & m1' & M2 & Hms2 & HL2 & HK2 & C13 & C22 & C2 & C27 & Hpdb & Hwr).
    (* the flushed state as an opaque variable before any conversion at it (kernel cost: an unfold or a cbn at
       flush_block_only .. runs the model; DRlA6a_24's bf_pcR      ) *)
    revert HL2 Hpdb Hwr. generalize (flush_block_only (set_insert X 0) 1) as X5. intros X5 HL2 Hpdb Hwr. cbn [fst snd].
    pose proof HL2 as (HA2 & _ & _ & HDI2 & HAF2 & HSPL2 & _).
    pose proof HDI2 as (_ & (_ & _ & _ & _ & _ & _ & _ & HC2) & _). pose proof HC2 as (_ & _ & _ & _ & Eout & Hao & Hol).
    pose proof (DeflSlow6_1_free.wf_ao _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ (dka_h _ _ _ _ _ _ _ _ _ _ _ HA0))) as Wao.
    destruct (DRlA6a_12.tret1_blkR ROM mem0' S p zp ds flush ra sp RNG HA2 HF R2 m1' M2 _ HDI2 HAF2 HSPL2 C13 C22 C2
                C27 ltac:(lia) Hpdb Hwr)
      as (R3 & Hms3 & D10 & D2 & Hfr3).
    exists R3, mem0', m1', M2. split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2 | exact Hms3]. }
    split; [exact HL2|]. split; [apply (KEEP_via _ _ _ _ HK2 Hfr3); reflexivity|]. split; [| exact D2].
    rewrite D10. repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
  - (* not Z_FINISH *)
    pose proof (TRn F4) as TR1.
    destruct (DRlA6a_11.tn_blkR ROM mem0 S p zp ds flush ra sp RNG HA0 HF R1 m1 M1 (set_insert X 0) HDI1' HAF1' HSPL1
                TR1 ltac:(lia) ltac:(lia) ltac:(lia))
      as (R2 & Hms2 & NFB & Hfr2).
    assert (HK2 : KEEP regs0 R2) by (apply (KEEP_via _ _ _ _ HK1 Hfr2); reflexivity).
    pose proof TR1 as ((T8 & T9 & T19 & T20 & T21 & T22 & T23 & T24 & T25 & T26 & T27 & T18 & T2) & T7 & T28 & T30).
    unfold DRlA6a_11.tn_pcR in Hms2.
    revert Hms2. destruct (Z.eqb_spec (ds_sym_next (set_insert X 0)) 0) as [N0|N0]; intros Hms2.
    + (* nothing to flush: block_done *)
      rewrite (tail_noneR _ flush F4 N0). cbn [fst snd].
      destruct (DRlA6a_11.one_blkR ROM mem0 S p zp ds flush ra sp RNG HA0 HF R2 M1 ltac:(via1 Hfr2; exact T2))
        as (R3 & Hms3 & O10 & Hfr3).
      exists R3, mem0, m1, M1. split.
      { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2 | exact Hms3]. }
      split; [exact HL1|]. split; [apply (KEEP_via _ _ _ _ HK2 Hfr3); reflexivity|].
      split; [exact O10 | via1 Hfr3; via1 Hfr2; exact T2].
    + (* FLUSH_BLOCK(s, 0), then need_more / block_done *)
      rewrite (tail_nfR _ flush F4 N0).
      destruct (NFB N0) as (A10 & A11 & A12 & A13 & A1 & A8).
      destruct (fbt0R mem0 m1 M1 (set_insert X 0) regs0 R2 HL1 HK2 HTP A10 A11 A12 A13 A1 A8
                  ltac:(via1 Hfr2; exact T20) ltac:(via1 Hfr2; exact T23) ltac:(via1 Hfr2; exact T24)
                  ltac:(via1 Hfr2; exact T2) (HFBT F4 N0))
        as (R3 & mem0' & m1' & M3 & Hms3 & HL3 & HK3 & C12 & C22 & C2 & C27).
      (* the flushed state as an opaque variable (the Z_FINISH branch's note) *)
      revert HL3. generalize (flush_block_only (set_insert X 0) 0) as X5. intros X5 HL3. cbn [fst snd].
      pose proof HL3 as (HA3 & _ & _ & HDI3 & HAF3 & HSPL3 & _).
      pose proof HDI3 as (_ & (_ & _ & _ & _ & _ & _ & _ & HC3) & _). pose proof HC3 as (_ & _ & _ & _ & Eout & Hao & Hol).
      pose proof (DeflSlow6_1_free.wf_ao _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ (dka_h _ _ _ _ _ _ _ _ _ _ _ HA0))) as Wao.
      destruct (DRlA6a_13.tret0_blkR ROM mem0' S p zp ds flush ra sp RNG HA3 HF R3 m1' M3 _ HDI3 HAF3 HSPL3 C12 C22 C2
                  C27 ltac:(lia))
        as (R4 & Hms4 & Z10 & D2 & Hfr4).
      assert (HK4 : KEEP regs0 R4) by (apply (KEEP_via _ _ _ _ HK3 Hfr4); reflexivity).
      unfold DRlA6a_13.tret0_pc in Hms4.
      revert Hms4. destruct (Z.eqb_spec (cs_avail_out (ds_strm X5)) 0) as [Az|Anz]; intros Hms4.
      * exists R4, mem0', m1', M3. split.
        { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
          eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
        split; [exact HL3|]. split; [exact HK4|]. split; [exact (Z10 Az) | exact D2].
      * destruct (DRlA6a_11.one_blkR ROM mem0' S p zp ds flush ra sp RNG HA3 HF R4 M3 D2) as (R5 & Hms5 & O10 & Hfr5).
        exists R5, mem0', m1', M3. split.
        { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
          eapply mstepsF_trans; [exact Hms3|]. eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
        split; [exact HL3|]. split; [apply (KEEP_via _ _ _ _ HK4 Hfr5); reflexivity|].
        split; [exact O10 | via1 Hfr5; exact D2].
Qed.

End Walk.
End FXG.

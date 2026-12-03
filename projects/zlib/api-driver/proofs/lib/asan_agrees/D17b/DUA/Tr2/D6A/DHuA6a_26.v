(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 ae3a42f563497df569eb1bea646a880e *)
               
(*                   (ASan deflate side, footprint form;           item 2, huff's composition): deflate_huff on the
   dsl ASan image, the composition, part 6: the tail (tail_runH, DRlA6a_26.tail_runR's shape) from the tail's entry
   (f + 0x580, flush != Z_NO_FLUSH): insert := 0, then FLUSH_BLOCK(s, 1) on Z_FINISH or FLUSH_BLOCK(s, 0) when
   sym_next != 0 (fbt1H / fbt0H: _tr_flush_block through FBDI, block_start, _tr_flush_bits, the spill over SP + 176
   with the loop state's SPLL -> SPLLT, the inline flush_pending), to the epilogue with a0 = bs_code. Generated from
   dhu26.pre + dhu26site.part (x2) + dhu26tail.part by                           Kit: DHuA6a_1's. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require DeflBlkApi6_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_Y. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FlushPendF6a.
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
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; lia) | lia ].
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require DeflHuff6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DHuA6a_1.
Import DHuA6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DHuA6a_6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DHuA6a_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DHuA6a_8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DHuA6a_20. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DHuA6a_21. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DHuA6a_22.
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
Local Abbreviation SP := (sp - 288).
Local Abbreviation K := DHUF_FRAME6a.
Local Abbreviation FR := DHUF_FR6a.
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
Lemma FRf : rng RNG (sp - 5008) 5008.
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

Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.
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
    symexF s6a_segs dhuCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 288) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 288)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 288 <= 2 ^ 64 ->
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
  ((Z.of_nat (length bs) <=? 288) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 288)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 288 <= 2 ^ 64 ->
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
                | lazymatch goal with HB0 : 0 <= sp - 288, HB1 : sp - 288 + 288 <= 2 ^ 64 |- _ =>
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
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DHUF_FRAME6a in H.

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
  unfold DHUF_FR6a, DHUF_FRAME6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DHUF_FR6a; lia | lia]|].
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
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold DHUF_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold DHUF_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(* the DI base after dia_top's frame stores agrees with the old one outside the frame [sp - 288, sp) (the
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
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DHUF_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L40 & L48 & L32 & L8 & L24 & L152 & L144 & L160 & L16 & L136 & L176 & L168 & L120 & L112
                      & L104 & L96 & L88 & L80 & L72 & L64 & L56);
  unfold cell in L40, L48, L32, L8, L24, L152, L144, L160, L16, L136, L176, L168, L120, L112, L104, L96, L88, L80, L72, L64, L56;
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


Local Abbreviation FRMSL := (DHuA6a_1.FRMSL sp).
Local Abbreviation SPLL := (DHuA6a_1.SPLL S flush sp).
Local Abbreviation SPLLT := (DHuA6a_1.SPLLT S flush sp).
Local Abbreviation HREGSL := (DHuA6a_1.HREGSL S sp).
Local Abbreviation fp_towerL := (DHuA6a_1.fp_towerL S p zp).
Local Abbreviation FRETH := (DHuA6a_1.FRETH S sp).
Local Abbreviation FREGSH := (DHuA6a_1.FREGSH S sp).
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
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold DHuA6a_1.FRMSL in F;
  destruct F as (F280 & F272 & F264 & F256 & F248 & F240 & F232 & F224 & F216 & F208 & F200 & F192 & F184);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold DHuA6a_1.SPLL in K;
  destruct K as (K32 & K40 & K24 & K0 & K16 & K152 & K144 & K160 & K8 & K136 & K176 & K168 & K120 & K112
                 & K104 & K96 & K88 & K80 & K72 & K64 & K56 & K48).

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
              | KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold DHUF_FR6a; lia)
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
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DHUF_FR6a; lia)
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
  assert (HB0 : 0 <= sp - 288) by lia; assert (HB1 : sp - 288 + 288 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold DHuA6a_1.FRMSL; repeat split; frame_cells|];
      split; [unfold DHuA6a_1.SPLL; repeat split; frame_cells|];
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

(** * The heap of lz_contract6aF r2, the model's flush_block safety, the callees (DHuA6a_21 / _22's) *)
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.
(* Spec.AsanCtrl in full: DeflCallFwF6a's imports bring another AsanCtrl into scope (the trip's file on) *)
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
Hypothesis HFB : DHuA6a_21.FBDI ROM mem S p zp ds flush ra sp RNG AHEAPa L st LB FBSAFE.

Local Abbreviation LINV := (DHuA6a_20.LINVg ROM mem S p zp ds flush ra sp RNG AHEAPa L st LB (DHuA6a_1.SPLL S flush sp)).
Local Abbreviation LINVT := (DHuA6a_20.LINVg ROM mem S p zp ds flush ra sp RNG AHEAPa L st LB
                               (DHuA6a_1.SPLLT S flush sp)).
Local Abbreviation FKEEP := (DHuA6a_20.FKEEP sp).
Local Abbreviation KEEP := DHuA6a_20.KEEP.
Local Abbreviation FTREGSH := (DHuA6a_5.FTREGSH S sp).
Local Abbreviation flush_ok := (DeflSlow6_M_free.flush_ok6 FBSAFE).
Local Abbreviation linv_step1 := (DHuA6a_20.linv_step1 ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                    HFRAME HATOP HLIVE).
Local Abbreviation linv_step := (DHuA6a_20.linv_step ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                   HFRAME HATOP HLIVE).
Local Abbreviation linv_step1T := (DHuA6a_20.linv_step1T ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                     HFRAME HATOP HLIVE).
Local Abbreviation linv_stepT := (DHuA6a_20.linv_stepT ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                    HFRAME HATOP HLIVE).
Local Abbreviation linv_step176 := (DHuA6a_20.linv_step176 ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                      HFRAME HATOP HLIVE).
Local Abbreviation FKEEP_all := (DHuA6a_20.FKEEP_all ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                   HFRAME HATOP HLIVE).
Local Abbreviation SPLL_keep2 := (DHuA6a_20.SPLL_keep2 ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                    HFRAME HATOP HLIVE).
Local Abbreviation SPLLT_keep2 := (DHuA6a_20.SPLLT_keep2 ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                     HFRAME HATOP HLIVE).
Local Abbreviation KEEP_via := (DHuA6a_20.KEEP_via ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                  HFRAME HATOP HLIVE).
Local Abbreviation KEEP_34 := (DHuA6a_20.KEEP_34 ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                 HFRAME HATOP HLIVE).
Local Abbreviation loop_flushH := (@DHuA6a_22.loop_flushH _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                     LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB).
Local Abbreviation fbdi_atR := (@DHuA6a_22.fbdi_atR _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                  LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB).
Local Abbreviation fbo_fpR := (@DHuA6a_22.fbo_fpR _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB).
Local Notation olenX X := (Z.of_nat (length (cs_out_rev (ds_strm X)))).

Local Ltac via1 H := lazymatch goal with |- getr _ ?r = _ => rewrite (H r eq_refl) end.
Local Abbreviation fp_copy_tailR := (@DHuA6a_21.fp_copy_tailL _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                      LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE).
Local Abbreviation fp_out_monoR := (@DHuA6a_21.fp_out_monoL _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                     LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE).
Local Abbreviation tfb_strmR := (@DHuA6a_21.tfb_strmL _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                  LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE).
Local Abbreviation fkeep_agreeR := (@DHuA6a_21.fkeep_agree _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                     LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE).
Local Abbreviation fp_len_equH7 := (DHuA6a_7.fp_len_equH7 ROM mem S p zp ds flush ra sp RNG HA HF).

Local Ltac apartH HH0 i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH0 i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE in H.

(** * The tail's model (DSlA6a_32's tail_finL / tail_nfL / tail_noneL) *)
(*                     , zlib 1.4: the model's deflate_tail (spec/zmodel/DeflateBlk.v, fin14) turns finish_started
   into finish_done when nothing is pending and the stream is raw (as DRlA6a_26.tail_finR) *)
Lemma tail_finH : forall s fl, fl = 4 ->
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
Lemma sbs_wrapH : forall s v, ds_wrap (set_block_start s v) = ds_wrap s.
Proof. intros s v. destruct s; reflexivity. Qed.
Lemma sins_wrapH : forall s v, ds_wrap (set_insert s v) = ds_wrap s.
Proof. intros s v. destruct s; reflexivity. Qed.

Lemma tail_nfH : forall s fl, fl <> 4 -> ds_sym_next s <> 0 ->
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

Lemma tail_noneH : forall s fl, fl <> 4 -> ds_sym_next s = 0 -> deflate_tail s fl = (s, block_done).
Proof.
  intros s fl Hf Hs. unfold deflate_tail, Z_FINISH. destruct (Z.eqb_spec fl 4) as [E|E]; [lia|]. rewrite Hs.
  reflexivity.
Qed.

(** * Site 1's FLUSH_BLOCK_ONLY(s, 1) (DRlA6a_26.fbt1R's shape): _tr_flush_block (ret f + 0x658) ->
    block_start := strstart, _tr_flush_bits (ret f + 0x6a8) -> len -> the copy (__asan_memcpy, ret f + 0x72c) and its
    stores -> f + 0x7a0.
                        , zlib 1.4: no spill over SP + 176 (the loop state stays over SPLL), s3 = the state's shadow
    byte to the return test; the finish test reads pending and wrap (DHuA6a_8.fin1_blkH): wrap's range comes from the
    loop's break (DHuA6a_25.hbrk_wrapH, through LEXIT), pending's from the flush facts (as DRlA6a_26.fbt1R) *)
Lemma fbt1H : forall mem0 m1 m X regs0 regs,
  LINV mem0 m1 m X regs0 -> KEEP regs0 regs -> getr regs0 4 = zw RTlsA.RATP_A ->
  getr regs 10 = zw S -> getr regs 11 = zw (DeflSlow6_6_free.fb_bufp p X) ->
  getr regs 12 = zw (DeflSlow6_6_free.fb_len X) -> getr regs 13 = zw 1 ->
  getr regs 1 = ((waddr! (AddrA.f_deflate_huff + 0x650)) : word) ->
  getr regs 8 = zw ((S + 152) / 2 ^ 3 + 2147450880) -> getr regs 18 = zw ((S + 172) / 2 ^ 3 + 2147450880) ->
  getr regs 21 = zw (S + 172) -> getr regs 27 = zw S -> getr regs 22 = zw 2147450880 -> getr regs 2 = zw SP ->
  flush_ok X 1 ->
  0 <= ds_wrap X < 2 ^ 31 ->
  exists R mem0' m1' M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f__tr_flush_block) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_huff + 0x7a0)) : word) M s6a_rom)
    /\ LINV mem0' m1' M (flush_block_only X 1) regs0 /\ KEEP regs0 R
    /\ getr R 27 = zw S /\ getr R 2 = zw SP /\ getr R 19 = zw (S / 2 ^ 3 + 2147450880)
    /\ 0 <= ds_pending (flush_block_only X 1) < 2 ^ 63 /\ 0 <= ds_wrap (flush_block_only X 1) < 2 ^ 31.
Proof.
  intros mem0 m1 m X regs0 regs HL0 HK HTP A10 A11 A12 A13 A1 A8 A20 A21 A27 A18 A2 HFO Hwr.
  pose proof HL0 as (HA0 & _ & _ & HDI & HAF & HSPL & _ & _ & _).
  pose proof HDI as (_ & _ & (Ews & Ehs & Elbs)).
  pose proof (DeflSlow6_1_free.wf_wsz _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ (dka_h _ _ _ _ _ _ _ _ _ _ _ HA0))) as Wws.
  pose proof HFO as HFO'. unfold DeflSlow6_M_free.flush_ok6 in HFO'. rewrite Elbs, Ews in HFO'. cbv zeta in HFO'.
  destruct HFO' as (_ & _ & Hsb & Hbs & Hstr & Hs31 & _ & Hstr8 & HB9 & Hroom9 & Hpd & Hpo0 & Hpo1 & Htot).
  destruct (fbdi_atR mem0 m1 m X regs0 regs ((waddr! (AddrA.f_deflate_huff + 0x650)) : word) 1 HL0 HK HTP
              ltac:(apply ret_ok_even; reflexivity) HFO ltac:(lia) A10 A11 A12 A13 A2 A1)
    as (R2 & mem0' & m1' & m' & Hms2 & HL2 & Hfk2 & HK2 & Hfr2).
  set (X8 := tr_flush_block X _ _ 1) in *.
  pose proof HL2 as (HA0' & _ & _ & HDI2 & HAF2 & HSPL2 & _ & _ & _).
  (* block_start := strstart; the bits call's set-up *)
  destruct (DHuA6a_7.fbrT1_blkH ROM mem0' S p zp ds flush ra sp RNG HA0' HF R2 m1' m' X8 HDI2 HAF2 HSPL2
              ltac:(via1 Hfr2; exact A20) ltac:(via1 Hfr2; exact A8) ltac:(via1 Hfr2; exact A21)
              ltac:(via1 Hfr2; exact A27) ltac:(via1 Hfr2; exact A18) ltac:(via1 Hfr2; exact A2) ltac:(lia))
    as (R3 & M3 & Hms3 & HDI3 & HAF3 & K3 & B10 & B9 & B19 & B23 & B1 & Hfr3).
  pose proof (linv_step1 mem0' m1' m' X8 regs0 M3 (set_block_start X8 (ds_strstart X8)) HL2 HDI3 HAF3
                (FKEEP_all _ _ K3) ltac:(dsred; lia)) as HL3.
  assert (HK3 : KEEP regs0 R3) by (apply (KEEP_via _ _ _ _ HK2 Hfr3); reflexivity).
  set (X9 := set_block_start X8 (ds_strstart X8)) in *.
  pose proof (dka_h _ _ _ _ _ _ _ _ _ _ _ HA0') as HH0.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH0) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA0') as HHI. unfold HIGHMEM_LO, DHUF_FRAME6a, DHUF_FR6a in *.
  apartH HH0 0%nat 1%nat A01. apartH HH0 0%nat 5%nat A05.
  pose proof HL3 as (_ & _ & _ & HDI3' & HAF3' & HSPL3 & _).
  (* _tr_flush_bits *)
  destruct (DeflKitF6a.call_bits6aF ROM mem0' S p zp ds flush ra sp K FR RNG HA0' HF TFBITS R3 m1' M3 X9
              ((waddr! (AddrA.f_deflate_huff + 0x69c)) : word) SP HDI3' HAF3' ltac:(apply ret_ok_even; reflexivity)
              HB9 Hroom9 ltac:(unfold FB_FRAME6a, DHUF_FRAME6a, DHUF_FR6a; lia) B10 B1
              ltac:(via1 Hfr3; via1 Hfr2; exact A2))
    as (R4 & M4 & Hms4 & HDI4 & HAF4 & Hfr4 & Hag4).
  assert (FB1 : forall x, in_franges (Fbits6a S p ds SP) x -> ~ (sp - 288 <= x < sp)).
  { intros x Hx. unfold Fbits6a, FB_FRAME6a in Hx. cbn [in_franges] in Hx. unfold ds6_SIZE in *. lia. }
  pose proof (fkeep_agreeR _ M3 M4 Hag4 FB1) as Kp4.
  assert (HL4 : LINV mem0' m1' M4 (tr_flush_bits X9) regs0).
  { apply (linv_step1 mem0' m1' M3 X9 regs0 M4 _ HL3 HDI4 HAF4 (FKEEP_all M3 M4 Kp4)).
    rewrite tfb_strmR. lia. }
  assert (HK4 : KEEP regs0 R4) by (apply (KEEP_via _ _ _ _ HK3 Hfr4); reflexivity).
  pose proof (tfb_strmR X9) as ES.
  set (X10 := tr_flush_bits X9) in *.
  pose proof HDI4 as (_ & (_ & _ & _ & _ & _ & _ & _ & HC4) & _). pose proof HC4 as (_ & _ & _ & _ & Eout & Hao & Hol).
  pose proof (DeflSlow6_1_free.wf_ao _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH0)) as Wao.
  pose proof (fp_len_equH7 X10 ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
  pose proof HL4 as (_ & _ & _ & _ & _ & HSPL4 & _).
  (*                     , zlib 1.4: the two values the finish test reads (DRlA6a_26.fbt1R's Pfb / Wfb) *)
  assert (PW : 0 <= ds_pending (flush_block_only X 1) < 2 ^ 63 /\ 0 <= ds_wrap (flush_block_only X 1) < 2 ^ 31).
  { assert (Pfb : 0 <= ds_pending (flush_pending X9) < 2 ^ 63).
    { rewrite DeflM.flush_pending_eq. cbv zeta. fold X10.
      destruct (Z.eqb_spec (fp_len X10) 0); cbv iota; [lia|].
      rewrite DeflSlow6_9p.fptail_pending6p. lia. }
    assert (Wfb : 0 <= ds_wrap (flush_pending X9) < 2 ^ 31).
    { rewrite DeflM.flush_pending_eq. cbv zeta. fold X10.
      destruct (fp_len X10 =? 0); cbv iota; [| rewrite DeflSlow6_9p.fptail_wrap6p];
        unfold X10; rewrite DeflSlow6_9p.tfbits_wrap6p; unfold X9; rewrite sbs_wrapH; unfold X8;
        rewrite DeflSlow6_9p.tfb_wrap6p; exact Hwr. }
    rewrite fbo_fpR. split; [exact Pfb | exact Wfb]. }
  (* the goal without the two bounds; then PW *)
  cut (exists R mem0' m1' M,
         mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f__tr_flush_block) : word) m s6a_rom)
                (mkst R ((waddr! (AddrA.f_deflate_huff + 0x7a0)) : word) M s6a_rom)
         /\ LINV mem0' m1' M (flush_block_only X 1) regs0 /\ KEEP regs0 R
         /\ getr R 27 = zw S /\ getr R 2 = zw SP /\ getr R 19 = zw (S / 2 ^ 3 + 2147450880)).
  { intros (R & mem0'' & m1'' & M & G1 & G2 & G3 & G4 & G5 & G6). exists R, mem0'', m1'', M.
    split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|]. split; [exact G5|].
    split; [exact G6 | exact PW]. }
  clear PW.
  (* the length and the dispatch (zlib 1.4: no frame spill, the memory stays M4) *)
  destruct (DHuA6a_7.fpcT1_blkH ROM mem0' S p zp ds flush ra sp RNG HA0' HF R4 m1' M4 X10 HDI4 HAF4 HSPL4
              ltac:(via1 Hfr4; exact B9) ltac:(via1 Hfr4; via1 Hfr3; via1 Hfr2; exact A18)
              ltac:(via1 Hfr4; exact B19) ltac:(via1 Hfr4; exact B23)
              ltac:(via1 Hfr4; via1 Hfr3; via1 Hfr2; exact A27)
              ltac:(via1 Hfr4; via1 Hfr3; via1 Hfr2; exact A2) ltac:(lia) ltac:(lia))
    as (R5 & Hms5 & T0 & TN & Hfr5).
  assert (HK5 : KEEP regs0 R5) by (apply (KEEP_via _ _ _ _ HK4 Hfr5); reflexivity).
  rewrite fbo_fpR. fold X8. fold X9. rewrite DeflM.flush_pending_eq. cbv zeta. fold X10.
  unfold DHuA6a_7.fpcT1_pcH in Hms5.
  revert Hms5. destruct (Z.eqb_spec (fp_len X10) 0) as [Hz|Hnz]; intros Hms5.
  - (* nothing to copy *)
    destruct (T0 Hz) as (F27 & F2 & F19).
    exists R5, mem0', m1', M4. split.
    { eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
      eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
    split; [exact HL4|]. split; [exact HK5|]. split; [exact F27|]. split; [exact F2 | exact F19].
  - destruct (TN Hnz) as (D10 & D11 & D12 & D1 & BF).
    assert (FO0 : olenX X9 <= olenX (fp_tail X10 (fp_len X10))).
    { pose proof (fp_out_monoR X9) as F. rewrite DeflM.flush_pending_eq in F. cbv zeta in F. fold X10 in F.
      replace (fp_len X10 =? 0) with false in F by (symmetry; apply Z.eqb_neq; exact Hnz). lia. }
    remember (Z.to_nat (fp_len X10)) as n eqn:En. assert (EL : fp_len X10 = Z.of_nat n) by lia.
    rewrite EL in *. cbv iota.
    pose proof BF as (E8 & E9 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E2).
    (* __asan_memcpy *)
    destruct (DeflKitF6a.call_amc6aF ROM mem0' S p zp ds flush ra sp K FR RNG HA0' HF AMEMCPY R5 m1' M4 X10 n
                ((waddr! (AddrA.f_deflate_huff + 0x714)) : word) SP
                HDI4 HAF4 ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold AM_STK, DHUF_FRAME6a, DHUF_FR6a; lia) D1 E2 D10 D11 D12)
      as (R6 & M6' & Hms6 & Hag6 & C10 & C2 & Hfr6 & HGR6).
    destruct (fp_copy_tailR mem0' m1' M4 M6' X10 n HA0' HDI4 HAF4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia) Hag6 HGR6)
      as (HDI6 & HAF6 & K46 & HDI7 & HAF7 & K47).
    assert (KF46 : FKEEP M4 M6') by (apply FKEEP_all; intros a w v Hc Ha1 Ha2; apply K46; [exact Hc | lia | lia]).
    pose proof (SPLL_keep2 M4 M6' HSPL4 KF46) as HSPL6.
    destruct (DHuA6a_7.fpdT1_blkH ROM mem0' S p zp ds flush ra sp RNG HA0' HF R6 _ M6' X10 (Z.of_nat n) HDI6 HAF6
                HSPL6 ltac:(unfold DHuA6a_7.FPDTREGSH; repeat split; via1 Hfr6; assumption)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as (R7 & Hms7 & (F27 & F2 & F19) & Hfr7).
    exists R7, mem0', m1', (fp_towerL M6' X10 (Z.of_nat n)). split.
    { eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
      eapply mstepsF_trans; [exact Hms4|]. eapply mstepsF_trans; [exact Hms5|].
      eapply mstepsF_trans; [exact Hms6 | exact Hms7]. }
    split.
    { apply (linv_step1 mem0' m1' M4 X10 regs0 _ _ HL4 HDI7 HAF7).
      - apply FKEEP_all. intros a w v Hc Ha1 Ha2. apply K47; [exact Hc | lia | lia].
      - rewrite ES. exact FO0. }
    split; [apply (KEEP_via _ _ _ _ (KEEP_via _ _ _ _ HK5 Hfr6 eq_refl eq_refl) Hfr7); reflexivity|].
    split; [exact F27|]. split; [exact F2 | exact F19].
Qed.

(** * Site 0's FLUSH_BLOCK_ONLY(s, 0) (DRlA6a_26.fbt0R's shape): _tr_flush_block (ret f + 0x810) ->
    block_start := strstart, _tr_flush_bits (ret f + 0x860) -> len -> the copy (__asan_memcpy, ret f + 0x8e4) and its
    stores -> f + 0x984.
                        , zlib 1.4: no spill over SP + 176 (the loop state stays over SPLL), s3 = the state's shadow
    byte to the return test *)
Lemma fbt0H : forall mem0 m1 m X regs0 regs,
  LINV mem0 m1 m X regs0 -> KEEP regs0 regs -> getr regs0 4 = zw RTlsA.RATP_A ->
  getr regs 10 = zw S -> getr regs 11 = zw (DeflSlow6_6_free.fb_bufp p X) ->
  getr regs 12 = zw (DeflSlow6_6_free.fb_len X) -> getr regs 13 = zw 0 ->
  getr regs 1 = ((waddr! (AddrA.f_deflate_huff + 0x834)) : word) ->
  getr regs 8 = zw ((S + 152) / 2 ^ 3 + 2147450880) -> getr regs 18 = zw ((S + 172) / 2 ^ 3 + 2147450880) ->
  getr regs 21 = zw (S + 172) -> getr regs 27 = zw S -> getr regs 22 = zw 2147450880 -> getr regs 2 = zw SP ->
  flush_ok X 0 ->
  exists R mem0' m1' M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f__tr_flush_block) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_huff + 0x984)) : word) M s6a_rom)
    /\ LINV mem0' m1' M (flush_block_only X 0) regs0 /\ KEEP regs0 R
    /\ getr R 27 = zw S /\ getr R 2 = zw SP /\ getr R 19 = zw (S / 2 ^ 3 + 2147450880).
Proof.
  intros mem0 m1 m X regs0 regs HL0 HK HTP A10 A11 A12 A13 A1 A8 A20 A21 A27 A18 A2 HFO.
  pose proof HL0 as (HA0 & _ & _ & HDI & HAF & HSPL & _ & _ & _).
  pose proof HDI as (_ & _ & (Ews & Ehs & Elbs)).
  pose proof (DeflSlow6_1_free.wf_wsz _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ (dka_h _ _ _ _ _ _ _ _ _ _ _ HA0))) as Wws.
  pose proof HFO as HFO'. unfold DeflSlow6_M_free.flush_ok6 in HFO'. rewrite Elbs, Ews in HFO'. cbv zeta in HFO'.
  destruct HFO' as (_ & _ & Hsb & Hbs & Hstr & Hs31 & _ & Hstr8 & HB9 & Hroom9 & Hpd & Hpo0 & Hpo1 & Htot).
  destruct (fbdi_atR mem0 m1 m X regs0 regs ((waddr! (AddrA.f_deflate_huff + 0x834)) : word) 0 HL0 HK HTP
              ltac:(apply ret_ok_even; reflexivity) HFO ltac:(lia) A10 A11 A12 A13 A2 A1)
    as (R2 & mem0' & m1' & m' & Hms2 & HL2 & Hfk2 & HK2 & Hfr2).
  set (X8 := tr_flush_block X _ _ 0) in *.
  pose proof HL2 as (HA0' & _ & _ & HDI2 & HAF2 & HSPL2 & _ & _ & _).
  (* block_start := strstart; the bits call's set-up *)
  destruct (DHuA6a_7.fbrT0_blkH ROM mem0' S p zp ds flush ra sp RNG HA0' HF R2 m1' m' X8 HDI2 HAF2 HSPL2
              ltac:(via1 Hfr2; exact A20) ltac:(via1 Hfr2; exact A8) ltac:(via1 Hfr2; exact A21)
              ltac:(via1 Hfr2; exact A27) ltac:(via1 Hfr2; exact A18) ltac:(via1 Hfr2; exact A2) ltac:(lia))
    as (R3 & M3 & Hms3 & HDI3 & HAF3 & K3 & B10 & B9 & B19 & B23 & B1 & Hfr3).
  pose proof (linv_step1 mem0' m1' m' X8 regs0 M3 (set_block_start X8 (ds_strstart X8)) HL2 HDI3 HAF3
                (FKEEP_all _ _ K3) ltac:(dsred; lia)) as HL3.
  assert (HK3 : KEEP regs0 R3) by (apply (KEEP_via _ _ _ _ HK2 Hfr3); reflexivity).
  set (X9 := set_block_start X8 (ds_strstart X8)) in *.
  pose proof (dka_h _ _ _ _ _ _ _ _ _ _ _ HA0') as HH0.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH0) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA0') as HHI. unfold HIGHMEM_LO, DHUF_FRAME6a, DHUF_FR6a in *.
  apartH HH0 0%nat 1%nat A01. apartH HH0 0%nat 5%nat A05.
  pose proof HL3 as (_ & _ & _ & HDI3' & HAF3' & HSPL3 & _).
  (* _tr_flush_bits *)
  destruct (DeflKitF6a.call_bits6aF ROM mem0' S p zp ds flush ra sp K FR RNG HA0' HF TFBITS R3 m1' M3 X9
              ((waddr! (AddrA.f_deflate_huff + 0x880)) : word) SP HDI3' HAF3' ltac:(apply ret_ok_even; reflexivity)
              HB9 Hroom9 ltac:(unfold FB_FRAME6a, DHUF_FRAME6a, DHUF_FR6a; lia) B10 B1
              ltac:(via1 Hfr3; via1 Hfr2; exact A2))
    as (R4 & M4 & Hms4 & HDI4 & HAF4 & Hfr4 & Hag4).
  assert (FB1 : forall x, in_franges (Fbits6a S p ds SP) x -> ~ (sp - 288 <= x < sp)).
  { intros x Hx. unfold Fbits6a, FB_FRAME6a in Hx. cbn [in_franges] in Hx. unfold ds6_SIZE in *. lia. }
  pose proof (fkeep_agreeR _ M3 M4 Hag4 FB1) as Kp4.
  assert (HL4 : LINV mem0' m1' M4 (tr_flush_bits X9) regs0).
  { apply (linv_step1 mem0' m1' M3 X9 regs0 M4 _ HL3 HDI4 HAF4 (FKEEP_all M3 M4 Kp4)).
    rewrite tfb_strmR. lia. }
  assert (HK4 : KEEP regs0 R4) by (apply (KEEP_via _ _ _ _ HK3 Hfr4); reflexivity).
  pose proof (tfb_strmR X9) as ES.
  set (X10 := tr_flush_bits X9) in *.
  pose proof HDI4 as (_ & (_ & _ & _ & _ & _ & _ & _ & HC4) & _). pose proof HC4 as (_ & _ & _ & _ & Eout & Hao & Hol).
  pose proof (DeflSlow6_1_free.wf_ao _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH0)) as Wao.
  pose proof (fp_len_equH7 X10 ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
  pose proof HL4 as (_ & _ & _ & _ & _ & HSPL4 & _).
  (* the length and the dispatch (zlib 1.4: no frame spill, the memory stays M4) *)
  destruct (DHuA6a_7.fpcT0_blkH ROM mem0' S p zp ds flush ra sp RNG HA0' HF R4 m1' M4 X10 HDI4 HAF4 HSPL4
              ltac:(via1 Hfr4; exact B9) ltac:(via1 Hfr4; via1 Hfr3; via1 Hfr2; exact A18)
              ltac:(via1 Hfr4; exact B19) ltac:(via1 Hfr4; exact B23)
              ltac:(via1 Hfr4; via1 Hfr3; via1 Hfr2; exact A27)
              ltac:(via1 Hfr4; via1 Hfr3; via1 Hfr2; exact A2) ltac:(lia) ltac:(lia))
    as (R5 & Hms5 & T0 & TN & Hfr5).
  assert (HK5 : KEEP regs0 R5) by (apply (KEEP_via _ _ _ _ HK4 Hfr5); reflexivity).
  rewrite fbo_fpR. fold X8. fold X9. rewrite DeflM.flush_pending_eq. cbv zeta. fold X10.
  unfold DHuA6a_7.fpcT0_pcH in Hms5.
  revert Hms5. destruct (Z.eqb_spec (fp_len X10) 0) as [Hz|Hnz]; intros Hms5.
  - (* nothing to copy *)
    destruct (T0 Hz) as (F27 & F2 & F19).
    exists R5, mem0', m1', M4. split.
    { eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
      eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
    split; [exact HL4|]. split; [exact HK5|]. split; [exact F27|]. split; [exact F2 | exact F19].
  - destruct (TN Hnz) as (D10 & D11 & D12 & D1 & BF).
    assert (FO0 : olenX X9 <= olenX (fp_tail X10 (fp_len X10))).
    { pose proof (fp_out_monoR X9) as F. rewrite DeflM.flush_pending_eq in F. cbv zeta in F. fold X10 in F.
      replace (fp_len X10 =? 0) with false in F by (symmetry; apply Z.eqb_neq; exact Hnz). lia. }
    remember (Z.to_nat (fp_len X10)) as n eqn:En. assert (EL : fp_len X10 = Z.of_nat n) by lia.
    rewrite EL in *. cbv iota.
    pose proof BF as (E8 & E9 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E2).
    (* __asan_memcpy *)
    destruct (DeflKitF6a.call_amc6aF ROM mem0' S p zp ds flush ra sp K FR RNG HA0' HF AMEMCPY R5 m1' M4 X10 n
                ((waddr! (AddrA.f_deflate_huff + 0x8f8)) : word) SP
                HDI4 HAF4 ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold AM_STK, DHUF_FRAME6a, DHUF_FR6a; lia) D1 E2 D10 D11 D12)
      as (R6 & M6' & Hms6 & Hag6 & C10 & C2 & Hfr6 & HGR6).
    destruct (fp_copy_tailR mem0' m1' M4 M6' X10 n HA0' HDI4 HAF4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia) Hag6 HGR6)
      as (HDI6 & HAF6 & K46 & HDI7 & HAF7 & K47).
    assert (KF46 : FKEEP M4 M6') by (apply FKEEP_all; intros a w v Hc Ha1 Ha2; apply K46; [exact Hc | lia | lia]).
    pose proof (SPLL_keep2 M4 M6' HSPL4 KF46) as HSPL6.
    destruct (DHuA6a_7.fpdT0_blkH ROM mem0' S p zp ds flush ra sp RNG HA0' HF R6 _ M6' X10 (Z.of_nat n) HDI6 HAF6
                HSPL6 ltac:(unfold DHuA6a_7.FPDTREGSH; repeat split; via1 Hfr6; assumption)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as (R7 & Hms7 & (F27 & F2 & F19) & Hfr7).
    exists R7, mem0', m1', (fp_towerL M6' X10 (Z.of_nat n)). split.
    { eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
      eapply mstepsF_trans; [exact Hms4|]. eapply mstepsF_trans; [exact Hms5|].
      eapply mstepsF_trans; [exact Hms6 | exact Hms7]. }
    split.
    { apply (linv_step1 mem0' m1' M4 X10 regs0 _ _ HL4 HDI7 HAF7).
      - apply FKEEP_all. intros a w v Hc Ha1 Ha2. apply K47; [exact Hc | lia | lia].
      - rewrite ES. exact FO0. }
    split; [apply (KEEP_via _ _ _ _ (KEEP_via _ _ _ _ HK5 Hfr6 eq_refl eq_refl) Hfr7); reflexivity|].
    split; [exact F27|]. split; [exact F2 | exact F19].
Qed.

(** * The tail (DRlA6a_26.tail_runR's shape): f + 0x580 with flush != Z_NO_FLUSH -> insert := 0, then Z_FINISH ?
    FLUSH_BLOCK(s, 1) : (sym_next == 0 ? block_done : FLUSH_BLOCK(s, 0)), to the epilogue f + 0x9a4; the loop state at
    the end has SPLL (no flush) or SPLLT (after a flush's spill over SP + 176) *)
Lemma tail_runH : forall mem0 m1 m X regs0 regs,
  LINV mem0 m1 m X regs0 -> KEEP regs0 regs -> getr regs0 4 = zw RTlsA.RATP_A -> HREGSL regs -> flush <> 0 ->
  DeflHuff6u_M.htail_ok FBSAFE X flush ->
  (*                     , zlib 1.4: the wrapper at the break (LEXIT, from DHuA6a_25.hbrk_wrapH), for the Z_FINISH
     return test (DHuA6a_8.fin1_blkH; fbt1H derives the flushed state's pending and wrap) *)
  0 <= ds_wrap X < 2 ^ 31 ->
  exists R mem0' m1' M (SPL : (word -> option byte) -> Prop),
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_huff + 0x578)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_huff + 0x9b4)) : word) M s6a_rom)
    /\ DHuA6a_20.LINVg ROM mem S p zp ds flush ra sp RNG AHEAPa L st LB SPL mem0' m1' M
         (fst (deflate_tail (set_insert X 0) flush)) regs0
    /\ KEEP regs0 R
    /\ getr R 10 = zw (bs_code (snd (deflate_tail (set_insert X 0) flush))) /\ getr R 2 = zw SP.
Proof.
  intros mem0 m1 m X regs0 regs HL0 HK HTP HRG HF0 HT HWX.
  pose proof HWX as HWT. rewrite <- (sins_wrapH X 0) in HWT.
  unfold DeflHuff6u_M.htail_ok in HT. cbv zeta in HT.
  destruct HT as (Hstr2 & Hbs2 & Hsn2 & HFIN & HFBT).
  pose proof HL0 as (HA0 & _ & _ & HDI & HAF & HSPL & _).
  destruct (DHuA6a_6.tl_blkH ROM mem0 S p zp ds flush ra sp RNG HA0 HF regs m1 m X HDI HAF HSPL HRG)
    as (R1 & M1 & Hms1 & HDI1 & HAF1 & K1 & HRG1 & _ & Hfr1).
  unfold DHuA6a_6.tl_stH, DHuA6a_6.tl_pcH in HDI1, Hms1.
  rewrite (proj2 (Z.eqb_neq flush 0) HF0) in HDI1, Hms1.
  assert (EXo : ds_strm (set_insert X 0) = ds_strm X) by (dsred; reflexivity).
  pose proof (linv_step1 mem0 m1 m X regs0 M1 (set_insert X 0) HL0 HDI1 HAF1 (FKEEP_all _ _ K1)
                ltac:(rewrite EXo; lia)) as HL1.
  assert (HK1 : KEEP regs0 R1) by (apply (KEEP_via _ _ _ _ HK Hfr1); reflexivity).
  pose proof HL1 as (_ & _ & _ & HDI1' & HAF1' & HSPL1 & _).
  pose proof HRG1 as (Q8 & Q9 & Q18 & Q19 & Q20 & Q21 & Q22 & Q23 & Q24 & Q25 & Q26 & Q27 & Q28 & Q15 & Q2).
  revert Hms1. destruct (Z.eqb_spec flush 4) as [F4|F4]; intros Hms1.
  - (* Z_FINISH: FLUSH_BLOCK(s, 1), then finish_started / finish_done *)
    rewrite (tail_finH _ flush F4).
    destruct (DHuA6a_6.fb1_blkH ROM mem0 S p zp ds flush ra sp RNG HA0 HF R1 m1 M1 (set_insert X 0) HDI1' HAF1' HSPL1
                HRG1 ltac:(lia) ltac:(lia))
      as (R2 & Hms2 & A10 & A11 & A12 & A13 & A1 & A8 & Hfr2).
    assert (HK2 : KEEP regs0 R2) by (apply (KEEP_via _ _ _ _ HK1 Hfr2); reflexivity).
    destruct (fbt1H mem0 m1 M1 (set_insert X 0) regs0 R2 HL1 HK2 HTP A10 A11 A12 A13 A1 A8
                ltac:(via1 Hfr2; exact Q20) ltac:(via1 Hfr2; exact Q21) ltac:(via1 Hfr2; exact Q27)
                ltac:(via1 Hfr2; exact Q18) ltac:(via1 Hfr2; exact Q2) (HFIN F4) HWT)
      as (R3 & mem0' & m1' & M3 & Hms3 & HL3 & HK3 & C27 & C2 & C19 & Hpdb & Hwr).
    (* the flushed state as an opaque variable before any unfold / cbn at it *)
    revert HL3 Hpdb Hwr. generalize (flush_block_only (set_insert X 0) 1) as X5. intros X5 HL3 Hpdb Hwr. cbn [fst snd].
    pose proof HL3 as (HA3 & _ & _ & HDI3 & HAF3 & HSPL3 & _).
    pose proof HDI3 as (_ & (_ & _ & _ & _ & _ & _ & _ & HC3) & _). pose proof HC3 as (_ & _ & _ & _ & Eout & Hao & Hol).
    pose proof (DeflSlow6_1_free.wf_ao _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ (dka_h _ _ _ _ _ _ _ _ _ _ _ HA0))) as Wao.
    destruct (DHuA6a_8.fin1_blkH ROM mem0' S p zp ds flush ra sp RNG HA3 HF R3 m1' M3 X5 HDI3 HAF3 HSPL3 C27 C2
                C19 ltac:(lia) Hpdb Hwr)
      as (R4 & Hms4 & D10 & Hfr4).
    (*                     , zlib 1.4: no spill over SP + 176, the loop state stays over SPLL *)
    exists R4, mem0', m1', M3, (DHuA6a_1.SPLL S flush sp). split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
      eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
    split; [exact HL3|]. split; [apply (KEEP_via _ _ _ _ HK3 Hfr4); reflexivity|].
    split; [| via1 Hfr4; exact C2].
    rewrite D10. repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
  - (* not Z_FINISH *)
    destruct (DHuA6a_6.tn_blkH ROM mem0 S p zp ds flush ra sp RNG HA0 HF R1 m1 M1 (set_insert X 0) HDI1' HAF1' HSPL1
                HRG1 ltac:(lia) ltac:(lia) ltac:(lia))
      as (R2 & Hms2 & NN & NFB & Hfr2).
    assert (HK2 : KEEP regs0 R2) by (apply (KEEP_via _ _ _ _ HK1 Hfr2); reflexivity).
    unfold DHuA6a_6.tn_pcH in Hms2.
    revert Hms2. destruct (Z.eqb_spec (ds_sym_next (set_insert X 0)) 0) as [N0|N0]; intros Hms2.
    + (* nothing to flush: block_done *)
      rewrite (tail_noneH _ flush F4 N0). cbn [fst snd].
      destruct (DHuA6a_8.one_blkH ROM mem0 S p zp ds flush ra sp RNG HA0 HF R2 M1 ltac:(via1 Hfr2; exact Q2))
        as (R3 & Hms3 & O10 & Hfr3).
      exists R3, mem0, m1, M1, (DHuA6a_1.SPLL S flush sp). split.
      { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2 | exact Hms3]. }
      split; [exact HL1|]. split; [apply (KEEP_via _ _ _ _ HK2 Hfr3); reflexivity|].
      split; [exact O10 | via1 Hfr3; via1 Hfr2; exact Q2].
    + (* FLUSH_BLOCK(s, 0), then need_more / block_done *)
      rewrite (tail_nfH _ flush F4 N0).
      destruct (NFB N0) as (A10 & A11 & A12 & A13 & A1 & A8).
      destruct (fbt0H mem0 m1 M1 (set_insert X 0) regs0 R2 HL1 HK2 HTP A10 A11 A12 A13 A1 A8
                  ltac:(via1 Hfr2; exact Q20) ltac:(via1 Hfr2; exact Q21) ltac:(via1 Hfr2; exact Q27)
                  ltac:(via1 Hfr2; exact Q18) ltac:(via1 Hfr2; exact Q2) (HFBT F4 N0))
        as (R3 & mem0' & m1' & M3 & Hms3 & HL3 & HK3 & C27 & C2 & C19).
      revert HL3. generalize (flush_block_only (set_insert X 0) 0) as X5. intros X5 HL3. cbn [fst snd].
      pose proof HL3 as (HA3 & _ & _ & HDI3 & HAF3 & HSPL3 & _).
      pose proof HDI3 as (_ & (_ & _ & _ & _ & _ & _ & _ & HC3) & _). pose proof HC3 as (_ & _ & _ & _ & Eout & Hao & Hol).
      pose proof (DeflSlow6_1_free.wf_ao _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ (dka_h _ _ _ _ _ _ _ _ _ _ _ HA0))) as Wao.
      destruct (DHuA6a_8.tnt_blkH ROM mem0' S p zp ds flush ra sp RNG HA3 HF R3 m1' M3 X5 HDI3 HAF3 HSPL3 C27 C2
                  C19 ltac:(lia))
        as (R4 & Hms4 & Z10 & Hfr4).
      assert (HK4 : KEEP regs0 R4) by (apply (KEEP_via _ _ _ _ HK3 Hfr4); reflexivity).
      unfold DHuA6a_8.tnt_pcH in Hms4.
      revert Hms4. destruct (Z.eqb_spec (cs_avail_out (ds_strm X5)) 0) as [Az|Anz]; intros Hms4.
      * exists R4, mem0', m1', M3, (DHuA6a_1.SPLL S flush sp). split.
        { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
          eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
        split; [exact HL3|]. split; [exact HK4|]. split; [exact (Z10 Az) | via1 Hfr4; exact C2].
      * destruct (DHuA6a_8.one_blkH ROM mem0' S p zp ds flush ra sp RNG HA3 HF R4 M3 ltac:(via1 Hfr4; exact C2))
          as (R5 & Hms5 & O10 & Hfr5).
        exists R5, mem0', m1', M3, (DHuA6a_1.SPLL S flush sp). split.
        { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
          eapply mstepsF_trans; [exact Hms3|]. eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
        split; [exact HL3|]. split; [apply (KEEP_via _ _ _ _ HK4 Hfr5); reflexivity|].
        split; [exact O10 | via1 Hfr5; via1 Hfr4; exact C2].
Qed.

End Walk.
End FXG.

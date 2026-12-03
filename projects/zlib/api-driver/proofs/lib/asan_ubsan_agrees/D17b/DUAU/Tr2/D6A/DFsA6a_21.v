(* RETARGET     (                            ,                           ): R1 x1 R2 x1: the 11-15 image's decimal literals -> the AU image by name (meanings in the rules file) *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                             1 border Require(s) re-pointed at the twin's D17b/ texts, 40 line(s) changed; nothing else differs *)
(*        (seat of the Both/ layer): deflate_fast on the both image, the composition, part 1: the two dispatch arms to the trip's end (the match arm f + 0x400, the literal arm f + 0xa3c), made by                       from the ASan text D6A/DFsA6a_21.v (pc-inflate's). The preamble is the laid Both/D6A/DFsA6a_2.v's (            's, my frame-budget edition) with this text's extra Requires. What the both code changes: every lemma takes HSPL2 m (the two cells the both head stores each trip: the arms' first sites read them), carries it by DFsA6a_30.HSPL2_keep2 and gives it back at the arm's end (the loop's flush reads the two cells again); THE INSERT LOOP'S ENTRY STORES sym_next INTO THE FRAME (the cell SP + 32), so the DI base moves there (DFsA6a_30.linv_stepS) and match_tailF / match_armF give the new base (`exists R m1' M`), the cell goes through the loop by each turn's frame clause, and the exit reads it; the loop has no counter register and no sn register; the arms end with HREGSL alone (the both loop head needs no more). The model equalities are the ASan text's, unchanged. No contract is changed. The other comments are the ASan text's. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_3_free DeflSlow6_5_free DeflSlow6_6_free DeflSlow6_7_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_5b_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel TreesTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflFast6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DFsA6a_1.
Import DFsA6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_Y.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DFsA6a_7.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DFsA6a_8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DFsA6a_9.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DFsA6a_10.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DFsA6a_11.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DFsA6a_11b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DFsA6a_30.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
Local Abbreviation SP := (sp - 320).
Local Abbreviation K := DFAST_FRAME6a.
Local Abbreviation FR := DFAST_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
(* the image's shadow: DKF's last conjunct since DeflKitF6a r2 (                ,               ) *)
Let HIS : rng RNG (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) := dkf_imgsh _ _ _ _ _ _ _ HF.
Local Ltac hisN := let a := eval vm_compute in (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in let b := eval vm_compute in (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in constr:(HIS : rng RNG a b).
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
(*         the window from the name (          's item 3): 320 + 128 + 4608 = 5056 on both *)
Lemma FRf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DFsA6a_1.DFAST_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DFsA6a_1.DFAST_FRAME6a.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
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
(*         the frame's range is stated from the names (FRf); this closer wants its numbers *)
Local Ltac acc_frame :=
  let H := fresh "FRfv" in pose proof FRf as H;
  unfold DFAST_FRAME6a, DFAST_FR6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in H; acc_by H.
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
      | _ => let F := hisN in acc_div F
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_frame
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
    symexF s6a_segs dfsCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 320) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 320)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 320 <= 2 ^ 64 ->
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
  ((Z.of_nat (length bs) <=? 320) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 320)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 320 <= 2 ^ 64 ->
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
                | lazymatch goal with HB0 : 0 <= sp - 320, HB1 : sp - 320 + 320 <= 2 ^ 64 |- _ =>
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
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DFAST_FRAME6a, DFAST_FR6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in H.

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
  unfold DFAST_FRAME6a, DFAST_FR6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DFAST_FR6a; lia | lia]|].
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
      | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold DFAST_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold DFAST_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(* the DI base after dia_top's frame stores agrees with the old one outside the frame [sp - 320, sp) (the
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
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DFAST_FRAME6a, DFAST_FR6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  (* both: DFsA6a_1.SPLL's 23 cells, in its order *)
  pose proof HSPL as (L80 & L152 & L184 & L128 & L56 & L72 & L24 & L168 & L144 & L16 & L8 & L160 & L136 & L112
                      & L120 & L48 & L64 & L200 & L208 & L104 & L96 & L88 & L40);
  unfold cell in L80, L152, L184, L128, L56, L72, L24, L168, L144, L16, L8, L160, L136, L112, L120, L48, L64, L200, L208, L104, L96, L88, L40;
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


Local Abbreviation FRMSL := (DFsA6a_1.FRMSL sp).
Local Abbreviation SPLL := (DFsA6a_1.SPLL S flush sp).
Local Abbreviation HREGSL := (DFsA6a_1.HREGSL S sp).
Local Abbreviation fp_towerL := (DFsA6a_1.fp_towerL S p zp).
Local Abbreviation IREGSL := (DFsA6a_1.IREGSL S sp).
Local Abbreviation FRETL := (DFsA6a_1.FRETL S sp).
Local Abbreviation FREGSL := (DFsA6a_1.FREGSL S sp).
Local Abbreviation TREGSL := (DFsA6a_1.TREGSL S sp).
Local Abbreviation CREGSL := (DFsA6a_1.CREGSL S sp).
Local Abbreviation MREGSL := (DFsA6a_1.MREGSL S sp).
Local Abbreviation HSPL2 := (DFsA6a_1.HSPL2 S sp).
Local Ltac the_DI := match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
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
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold DFsA6a_1.FRMSL in F;
  destruct F as (F312 & F304 & F296 & F288 & F280 & F272 & F264 & F256 & F248 & F240 & F232 & F224 & F216);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold DFsA6a_1.SPLL in K;
  destruct K as (K96 & K136 & K128 & K208 & K112 & K120 & K40 & K32 & K24 & K104 & K0 & K8 & K192 & K200
                 & K16 & K144 & K176 & K168 & K160 & K152 & K184 & K88 & K80 & K72 & K64 & K56 & K48).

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
          | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?m1 M1 ?X |- _ =>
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
              | KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold DFAST_FR6a; lia)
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
Local Ltac eq_DI := lazymatch goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

(* AF across a run's stores: into this walk's frame, or inside GDo (the state, the arrays, the pending buffer) *)
Local Ltac gdo_sub := unfold GDo; repeat first [ apply sub_franges_here; cbn; unfold ds6_SIZE, zsl_SIZE in *; lia
                                              | apply sub_franges_later ].
Local Ltac af_fwd_rec HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      af_fwd_rec HAF M1;
      lazymatch goal with H1 : AF6a _ _ _ _ _ _ _ M1 |- _ =>
        let H2 := fresh "HAF" in
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DFAST_FR6a; lia)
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
  assert (HB0 : 0 <= sp - 320) by lia; assert (HB1 : sp - 320 + 320 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold DFsA6a_1.FRMSL; repeat split; frame_cells|];
      split; [unfold DFsA6a_1.SPLL; repeat split; frame_cells|];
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

(** * The heap of lz_contract6aF r2 (      's DFsA6a_30 Section) *)
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock) (CI : list (Z * Z)).
Hypothesis HFRAME : FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis HATOP : RunConst.ATOP + 4096 + K <= sp.
Hypothesis HLIVE : DeflBlkApiF6a.lz_live LB S p zp ds.

Local Abbreviation LINV := (DFsA6a_30.LINV ROM mem S p zp ds flush ra sp RNG AHEAPa L st LB).
Local Abbreviation KEEP := DFsA6a_30.KEEP.
Local Abbreviation linv_step1 := (DFsA6a_30.linv_step1 ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                    HFRAME HATOP HLIVE).
Local Abbreviation FKEEP_all := (DFsA6a_30.FKEEP_all ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                   HFRAME HATOP HLIVE).
Local Abbreviation KEEP_via := (DFsA6a_30.KEEP_via ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                  HFRAME HATOP HLIVE).
Local Abbreviation LKREGSL := (DFsA6a_11.LKREGSL S sp).
(*       , the both image: the both LVREGSL names window only (three parameters: R X se) *)
Local Abbreviation LVREGSL := (DFsA6a_11.LVREGSL p).
Local Abbreviation linv_stepS := (DFsA6a_30.linv_stepS ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                    HFRAME HATOP HLIVE).
Local Abbreviation HSPL2_keep2 := (DFsA6a_30.HSPL2_keep2 ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                     HFRAME HATOP HLIVE).

(** * The arm's end: the loop head, or the loop's FLUSH_BLOCK when bflush *)
Definition endpcF (b : bool) : word :=
  if b then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0xc3c)) : word) else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x144)) : word).

(** * The match arm's tally (mA / mB / mC blocks' states) is the model's fdist_st *)
Lemma szw_rngC : forall a, - 2 ^ 31 <= szwrap 32 a < 2 ^ 31.
Proof.
  intros a. unfold szwrap. change (2 ^ (32 - 1)) with (2 ^ 31).
  pose proof (Z.mod_pos_bound (a + 2 ^ 31) (2 ^ 32) ltac:(lia)). lia.
Qed.

(* the dist register (subw strstart, match_start) against the model's d_code argument, for any 32-bit match_start *)
Lemma dD_eqF : forall X, (szwrap 32 (ds_strstart X - ds_match_start X) - 1) mod 2 ^ 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fdist_D X.
Proof.
  intros X. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fdist_D.
  rewrite <- (DeflSlow6_5_free.mod_pow2_le (szwrap 32 (ds_strstart X - ds_match_start X) - 1) 16 32) by lia.
  rewrite Zminus_mod, szwrap_eqm by lia. rewrite <- Zminus_mod.
  rewrite DeflSlow6_5_free.mod_pow2_le by lia. first [reflexivity | f_equal; lia].
Qed.

Lemma dist_eqF : forall X, 3 <= ds_match_length X <= 258 ->
  set_lookahead (DFsA6a_8.mB_st (DFsA6a_7.mdistF X) (arr_get length_code_a (ds_match_length X - 3))
                   (szwrap 32 (ds_strstart X - ds_match_start X)))
    (ds_lookahead (DFsA6a_8.mB_st (DFsA6a_7.mdistF X) (arr_get length_code_a (ds_match_length X - 3))
                     (szwrap 32 (ds_strstart X - ds_match_start X)))
     - ds_match_length (DFsA6a_8.mB_st (DFsA6a_7.mdistF X) (arr_get length_code_a (ds_match_length X - 3))
                          (szwrap 32 (ds_strstart X - ds_match_start X))))
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fdist_st X.
Proof.
  intros X Hml.
  assert (EW : wrap8 (ds_match_length X - 3) = ds_match_length X - 3) by (rewrite wrap8_mod; apply Z.mod_small; lia).
  pose proof (dD_eqF X) as EDD.
  unfold DFsA6a_8.mB_st, DFsA6a_7.mdistF, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fdist_st. cbv zeta.
  rewrite EW, EDD.
  destruct X; reflexivity.
Qed.

Lemma mB_factsF : forall X lc D,
  ds_sym_next (DFsA6a_8.mB_st (DFsA6a_7.mdistF X) lc D) = ds_sym_next X + 3
  /\ ds_sym_end (DFsA6a_8.mB_st (DFsA6a_7.mdistF X) lc D) = ds_sym_end X
  /\ ds_match_length (DFsA6a_8.mB_st (DFsA6a_7.mdistF X) lc D) = ds_match_length X
  /\ ds_lookahead (DFsA6a_8.mB_st (DFsA6a_7.mdistF X) lc D) = ds_lookahead X
  /\ ds_max_lazy_match (DFsA6a_8.mB_st (DFsA6a_7.mdistF X) lc D) = ds_max_lazy_match X
  /\ ds_strm (DFsA6a_8.mB_st (DFsA6a_7.mdistF X) lc D) = ds_strm X
  /\ ds_strm (DFsA6a_7.mdistF X) = ds_strm X
  /\ ds_dyn_ltree_fc (DFsA6a_7.mdistF X) = ds_dyn_ltree_fc X
  /\ ds_dyn_dtree_fc (DFsA6a_7.mdistF X) = ds_dyn_dtree_fc X.
Proof. intros X lc D. unfold DFsA6a_8.mB_st, DFsA6a_7.mdistF. cbv zeta. dsred. repeat split; reflexivity. Qed.

Lemma fdist_factsF : forall X,
  ds_strstart (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fdist_st X) = ds_strstart X
  /\ ds_match_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fdist_st X) = ds_match_length X
  /\ ds_lookahead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fdist_st X) = ds_lookahead X - ds_match_length X
  /\ ds_sym_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fdist_st X) = ds_sym_next X + 3
  /\ ds_sym_end (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fdist_st X) = ds_sym_end X
  /\ ds_ins_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fdist_st X) = ds_ins_h X
  /\ ds_hash_mask (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fdist_st X) = ds_hash_mask X
  /\ ds_w_mask (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fdist_st X) = ds_w_mask X
  /\ ds_hash_shift (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fdist_st X) = ds_hash_shift X
  /\ ds_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fdist_st X) = ds_window X
  /\ ds_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fdist_st X) = ds_head X
  /\ ds_max_lazy_match (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fdist_st X) = ds_max_lazy_match X
  /\ ds_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fdist_st X) = ds_strm X.
Proof. intros X. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fdist_st. cbv zeta. dsred. repeat split; reflexivity. Qed.

(* the no-insert exit's state in code order is the model's *)
Lemma nml0_eqF : forall T, DFsA6a_11b.nml0_st T = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fml0_st T.
Proof. intros T. destruct T. reflexivity. Qed.

(** * The literal arm's states are the model's flit_st *)
Lemma lit_eqF : forall X, 0 <= arr_get (ds_window X) (ds_strstart X) < 256 ->
  DFsA6a_10.litC_st
    (set_dyn_ltree_fc (DFsA6a_10.slitF X)
       (arr_set (ds_dyn_ltree_fc (DFsA6a_10.slitF X)) (arr_get (ds_window X) (ds_strstart X))
          (wrap16 (arr_get (ds_dyn_ltree_fc (DFsA6a_10.slitF X)) (arr_get (ds_window X) (ds_strstart X)) + 1))))
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.flit_st X.
Proof.
  intros X Hc.
  assert (E : wrap8 (arr_get (ds_window X) (ds_strstart X)) = arr_get (ds_window X) (ds_strstart X))
    by (rewrite wrap8_mod; apply Z.mod_small; lia).
  unfold DFsA6a_10.litC_st, DFsA6a_10.slitF, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.flit_st. cbv zeta. rewrite !E.
  clear E Hc. destruct X; reflexivity.
Qed.

(* set_dyn_ltree_fc / litC_st over a variable state (rewrites, so no kernel conversion runs through slitF) *)
Lemma lt_snF : forall Y a, ds_sym_next (set_dyn_ltree_fc Y a) = ds_sym_next Y.
Proof. reflexivity. Qed.
Lemma lt_seF : forall Y a, ds_sym_end (set_dyn_ltree_fc Y a) = ds_sym_end Y.
Proof. reflexivity. Qed.
Lemma lt_laF : forall Y a, ds_lookahead (set_dyn_ltree_fc Y a) = ds_lookahead Y.
Proof. reflexivity. Qed.
Lemma lt_strF : forall Y a, ds_strstart (set_dyn_ltree_fc Y a) = ds_strstart Y.
Proof. reflexivity. Qed.
Lemma lt_strmF : forall Y a, ds_strm (set_dyn_ltree_fc Y a) = ds_strm Y.
Proof. reflexivity. Qed.
Lemma lc_strmF : forall Y, ds_strm (DFsA6a_10.litC_st Y) = ds_strm Y.
Proof. reflexivity. Qed.

Lemma slit_factsF : forall X,
  ds_strm (DFsA6a_10.slitF X) = ds_strm X /\ ds_dyn_ltree_fc (DFsA6a_10.slitF X) = ds_dyn_ltree_fc X
  /\ ds_sym_next (DFsA6a_10.slitF X) = ds_sym_next X + 3 /\ ds_sym_end (DFsA6a_10.slitF X) = ds_sym_end X
  /\ ds_lookahead (DFsA6a_10.slitF X) = ds_lookahead X /\ ds_strstart (DFsA6a_10.slitF X) = ds_strstart X.
Proof. intros X. unfold DFsA6a_10.slitF. cbv zeta. dsred. repeat split; reflexivity. Qed.

(** * The insert loop (       's DSlA6a_26 ILIS / ILIS_stepL / ins_loopL) *)
Definition ILISF (Y : deflate_state) : Prop :=
  0 <= ds_strstart Y /\ 0 <= ds_ins_h Y < 2 ^ 31 /\ ds_hash_mask Y = hs - 1 /\ ds_w_mask Y = ws - 1
  /\ 0 <= ds_hash_shift Y < 32
  /\ (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window Y) j < 256)
  /\ (forall j, 0 <= j < hs -> 0 <= arr_get (ds_head Y) j < 65536)
  /\ arr_len (ds_head Y) = hs.

Lemma istep_ihF : forall Y,
  ds_ins_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.istep_st Y) = update_hash Y (ds_ins_h Y) (arr_get (ds_window Y) (ds_strstart Y + 3)).
Proof.
  intros Y. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.istep_st, DeflSlow6_2_free.ins_str. cbv zeta. dsred. unfold update_hash. dsred.
  replace (ds_strstart Y + 1 + 2) with (ds_strstart Y + 3) by lia. reflexivity.
Qed.

Lemma ILISF_stepF : forall Y, ILISF Y ->
  ILISF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.istep_st Y) /\ ds_strstart (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.istep_st Y) = ds_strstart Y + 1
  /\ ds_match_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.istep_st Y) = ds_match_length Y - 1
  /\ ds_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.istep_st Y) = ds_strm Y
  /\ ds_hash_shift (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.istep_st Y) = ds_hash_shift Y.
Proof.
  intros Y (Hs & Hih & Hhm & Hwm & Hsh & Hwb & Hhb & Lh). pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  pose proof (update_hash_range (set_strstart Y (ds_strstart Y + 1)) (ds_ins_h Y)
                (arr_get (ds_window Y) (ds_strstart Y + 1 + 2)) ltac:(dsred; lia)) as Hh.
  dsred in Hh. rewrite Hhm in Hh.
  unfold ILISF, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.istep_st, DeflSlow6_2_free.ins_str. cbv zeta. dsred.
  set (h := update_hash _ _ _) in *.
  repeat match goal with |- _ /\ _ => split end; try assumption; try lia; try reflexivity.
  - intros j Hj; rewrite arr_get_set; destruct (_ && _);
      [pose proof (wrap16_range (ds_strstart Y + 1)); lia | apply Hhb; exact Hj].
  - rewrite arr_len_set; exact Lh.
Qed.

(* over a variable state only: a dsred under fdist_st sends the kernel's conversion through the whole record (a 566 s
   Qed) *)
Lemma ILISF_mlF : forall T v, ILISF T -> ILISF (set_match_length T v).
Proof. intros T v H. exact H. Qed.

Lemma ILISF_ofF : forall X, DeflSlow6_M_free.strip_inv X -> ds_w_size X = ws -> ds_hash_size X = hs ->
  ILISF (set_match_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fdist_st X) (ds_match_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fdist_st X) - 1)).
Proof.
  intros X HSI Ews Ehs. apply ILISF_mlF.
  destruct (fdist_factsF X) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13).
  destruct HSI as [Hs0 Hsl Hla0 Hih Hhm Hwm Hhs Hml Hms Hpl Hpm Hma Hstrat Hlazy Hsn Hse Hwb Hhb Hpb Hlh Hlfc Hdfc].
  unfold ILISF. rewrite E1, E6, E7, E8, E9, E10, E11.
  repeat match goal with |- _ /\ _ => split end; try lia.
  - intros j Hj. apply Hwb. lia.
  - intros j Hj. apply Hhb. lia.
Qed.

Lemma ins_loopF : forall n mem0 m1 m Y regs0 regs sn se,
  LINV mem0 m1 m Y regs0 -> KEEP regs0 regs -> LKREGSL regs -> LVREGSL regs Y se ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + 32) 8 sn -> HSPL2 m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart Y + 1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_ins_h Y) ->
  ILISF Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_length Y = Z.of_nat n -> (1 <= n)%nat -> Z.of_nat n <= 258 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart Y + Z.of_nat n + 3 <= 2 * ws -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart Y + Z.of_nat n + 1 < 2 ^ 31 ->
  0 <= se < 2 ^ 31 ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x720)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x858)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ LINV mem0 m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.deflate_fast_insert n Y) regs0 /\ KEEP regs0 R /\ LKREGSL R
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SP + 32) 8 sn /\ HSPL2 M
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.deflate_fast_insert n Y) + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw se
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.deflate_fast_insert n Y) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart Y + Z.of_nat n.
Proof.
  induction n as [|n IH];
    intros mem0 m1 m Y regs0 regs sn se HL0 HK HLK HLV HC32 HSP0 P6 P17 HILI Hml Hn Hn8 Hroom H31 Hse; [lia|].
  pose proof HILI as (Hs & Hih & Hhm & Hwm & Hsh & Hwb & Hhb & Lh).
  pose proof HL0 as (HA0 & _ & _ & HDI & HAF & HSPL & _).
  destruct (DFsA6a_11.il_blkL ROM mem0 S p zp ds flush ra sp RNG HA0 HF regs m1 m Y se HDI HAF HSPL HLK HLV
              P6 P17 ltac:(lia) Hs ltac:(lia) ltac:(lia) Hih Hhm Hwm Hsh Hse Hwb Hhb)
    as (R1 & M1 & Hms1 & HDI1 & HAF1 & K1 & HLK1 & HLV1 & Q6 & Q17 & Hfr1).
  destruct (ILISF_stepF Y HILI) as (HILI1 & E1s & E1m & E1o & E1sh).
  pose proof (istep_ihF Y) as E1h.
  pose proof (linv_step1 mem0 m1 m Y regs0 M1 _ HL0 HDI1 HAF1 (FKEEP_all _ _ K1) ltac:(rewrite E1o; lia)) as HL1.
  assert (HK1 : KEEP regs0 R1) by (apply (KEEP_via _ _ _ _ HK Hfr1); reflexivity).
  (* the frame cell that holds sym_next, and the head's two cells: the turn keeps the frame *)
  pose proof (K1 _ _ _ HC32 ltac:(lia) ltac:(cbn; lia)) as HC32'.
  pose proof (HSPL2_keep2 m M1 HSP0 (FKEEP_all _ _ K1)) as HSP1.
  pose proof HLV1 as (_ & _ & _ & B14).
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fins_step. cbv zeta. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.istep_eq, E1m, Hml.
  unfold DFsA6a_11.il_pcL in Hms1. rewrite Hml in Hms1.
  destruct n as [|n'].
  - replace (Z.of_nat 1 - 1 =? 0) with true in Hms1 by reflexivity.
    replace (Z.of_nat 1 - 1 =? 0) with true by reflexivity. cbn [negb].
    exists R1, M1. split; [exact Hms1|]. split; [exact HL1|]. split; [exact HK1|]. split; [exact HLK1|].
    split; [exact HC32'|]. split; [exact HSP1|].
    split; [rewrite Q6, E1s; f_equal; lia|]. split; [exact B14|].
    rewrite E1s. lia.
  - replace (Z.of_nat (Datatypes.S (Datatypes.S n')) - 1 =? 0) with false in Hms1
      by (symmetry; apply Z.eqb_neq; lia).
    replace (Z.of_nat (Datatypes.S (Datatypes.S n')) - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    cbn [negb].
    destruct (IH mem0 m1 M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.istep_st Y) regs0 R1 sn se HL1 HK1 HLK1
                ltac:(unfold DFsA6a_11.LVREGSL in *; rewrite E1sh; exact HLV1)
                HC32' HSP1
                ltac:(rewrite Q6, E1s; f_equal; lia)
                ltac:(rewrite Q17, E1h; reflexivity)
                HILI1 ltac:(rewrite E1m, Hml; lia) ltac:(lia) ltac:(lia) ltac:(rewrite E1s; lia) ltac:(rewrite E1s; lia)
                Hse)
      as (R2 & M2 & Hms2 & HL2 & HK2 & HLK2 & C32 & CSP & C6 & C14 & E2s).
    exists R2, M2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HL2|]. split; [exact HK2|]. split; [exact HLK2|].
    split; [exact C32|]. split; [exact CSP|]. split; [exact C6|]. split; [exact C14|].
    rewrite E2s, E1s. lia.
Qed.

Lemma ILISF_mlF' : forall T v, ILISF (set_match_length T v) -> ILISF T.
Proof. intros T v H. exact H. Qed.

(** * After the tally (f + 0x6b8 or f + 0x8e8): the inserts, or the no-insert exit. Over a variable state T (the
    match arm passes fdist_st X), so no kernel conversion unfolds the tally's record.        , the both image: the
    inserts' entry stores sym_next into the frame, so the DI base moves: the lemma gives the new base m1' *)
Lemma match_tailF : forall mem0 m1 m T regs0 regs sn se,
  LINV mem0 m1 m T regs0 -> KEEP regs0 regs -> HSPL2 m -> MREGSL regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_length T) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sn -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw se ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_next T = sn -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_end T = se -> ILISF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_match_length T (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_length T - 1)) ->
  3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_length T <= 258 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart T + 262 <= 2 * ws -> 0 <= sn < 2 ^ 31 -> 0 <= se < 2 ^ 31 ->
  exists R m1' M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DFsA6a_9.m3_pcL T) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (endpcF (sn =? se)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ LINV mem0 m1' M (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.ins_cond T then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fins_st T else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fml0_st T) regs0
    /\ KEEP regs0 R
    /\ HREGSL R /\ HSPL2 M.
Proof.
  intros mem0 m1 m T regs0 regs sn se HL3 HK3 HSP3 HRG3 P11 P6 P14 Esn Ese HIL0 Hml Hs262 Hsn Hse.
  pose proof (ILISF_mlF' T _ HIL0) as (Hs0 & Hih & Hhm & Hwm & Hhs & Hwb & Hhb & Hlh).
  pose proof HL3 as (HA0 & _ & _ & HDI3 & HAF3 & HSPL3 & HFRM3 & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  unfold DFsA6a_9.m3_pcL.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.ins_cond T) eqn:Eic.
  - (* f + 0x6b8: sym_next into the frame, match_length--, the inserts' set-up: the base moves to m4 *)
    destruct (DFsA6a_11.ie_blkL ROM mem0 S p zp ds flush ra sp RNG HA0 HF regs regs0 m1 m T HDI3 HAF3 HFRM3 HSPL3 HSP3
                HRG3 P11 ltac:(rewrite Esn; exact P6) ltac:(rewrite Ese; exact P14)
                Hml ltac:(lia) Hih Hhm Hwm Hhs ltac:(lia) ltac:(lia))
      as (R4 & m4 & M4 & Hms4 & HDI4 & HAF4 & Hag4 & HFRM4 & HSPL4 & HSP4 & HC4 & HLK4 & HLV4 & Q6 & Q17 & Hfr4).
    pose proof (linv_stepS mem0 m1 m T regs0 m4 M4 _ HL3 HDI4 HAF4 Hag4 HSPL4 HFRM4 ltac:(dsred; lia)) as HL4.
    assert (HK4 : KEEP regs0 R4) by (apply (KEEP_via _ _ _ _ HK3 Hfr4); reflexivity).
    (* f + 0x720: the insert loop *)
    destruct (ins_loopF (Z.to_nat (ds_match_length T - 1)) mem0 m4 M4 _ regs0 R4 sn se
                HL4 HK4 HLK4 ltac:(rewrite <- Ese; exact HLV4) ltac:(rewrite <- Esn; exact HC4) HSP4
                ltac:(rewrite Q6; reflexivity) ltac:(exact Q17) HIL0
                ltac:(dsred; rewrite Z2Nat.id by lia; reflexivity) ltac:(lia) ltac:(lia)
                ltac:(dsred; rewrite Z2Nat.id by lia; lia) ltac:(dsred; rewrite Z2Nat.id by lia; lia)
                Hse)
      as (R5 & M5 & Hms5 & HL5 & HK5 & HLK5 & C32 & HSP5 & B6 & B14 & E5s).
    pose proof HL5 as (_ & _ & _ & HDI5 & HAF5 & HSPL5 & _).
    (* f + 0x858: strstart := s, sym_next back from the frame, the bflush test *)
    destruct (DFsA6a_11.ix_blkL ROM mem0 S p zp ds flush ra sp RNG HA0 HF R5 m4 M5 _ sn se
                HDI5 HAF5 HSPL5 HLK5 C32 B6 B14 ltac:(rewrite E5s; dsred; rewrite Z2Nat.id by lia; lia) Hsn Hse)
      as (R6 & M6 & Hms6 & HDI6 & HAF6 & K6 & HRG6 & Hfr6).
    pose proof (linv_step1 mem0 m4 M5 _ regs0 M6 _ HL5 HDI6 HAF6 (FKEEP_all _ _ K6) ltac:(dsred; lia)) as HL6.
    assert (HK6 : KEEP regs0 R6) by (apply (KEEP_via _ _ _ _ HK5 Hfr6); reflexivity).
    exists R6, m4, M6. split.
    { eapply mstepsF_trans; [exact Hms4|]. eapply mstepsF_trans; [exact Hms5 | exact Hms6]. }
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fins_st; cbv zeta; exact HL6|]. split; [exact HK6|].
    split; [exact HRG6 | exact (HSPL2_keep2 M5 M6 HSP5 (FKEEP_all _ _ K6))].
  - (* f + 0x8e8: strstart += match_length, match_length = 0, ins_h from two window bytes *)
    destruct (DFsA6a_11b.nx_blkL ROM mem0 S p zp ds flush ra sp RNG HA0 HF regs m1 m T HDI3 HAF3 HSPL3 HSP3 HRG3
                P11 ltac:(rewrite Esn; exact P6) ltac:(rewrite Ese; exact P14)
                Hml Hs0 ltac:(lia) ltac:(lia) Hhm Hhs ltac:(lia) ltac:(lia) Hwb)
      as (R4 & M4 & Hms4 & HDI4 & HAF4 & K4 & HRG4 & Hfr4).
    rewrite Esn, Ese in Hms4.
    pose proof (linv_step1 mem0 m1 m T regs0 M4 _ HL3 HDI4 HAF4 (FKEEP_all _ _ K4)
                  ltac:(unfold DFsA6a_11b.nml0_st; dsred; lia)) as HL4.
    assert (HK4 : KEEP regs0 R4) by (apply (KEEP_via _ _ _ _ HK3 Hfr4); reflexivity).
    rewrite nml0_eqF in HL4.
    exists R4, m1, M4. split; [exact Hms4|]. split; [exact HL4|]. split; [exact HK4|].
    split; [exact HRG4 | exact (HSPL2_keep2 m M4 HSP3 (FKEEP_all _ _ K4))].
Qed.

(** * The match arm (f + 0x400 -> the trip's end): the tally, then match_tailF *)
Lemma match_armF : forall mem0 m1 m X regs0 regs,
  LINV mem0 m1 m X regs0 -> KEEP regs0 regs -> HSPL2 m -> IREGSL regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_length X) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5888) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_M_free.strip_inv X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X + 262 <= 2 * ws ->
  3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_length X <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <= 2 * ws -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fdist_D X < 32768 ->
  exists R m1' M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x400)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (endpcF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_next X + 3 =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_end X)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ LINV mem0 m1' M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fmatch_st X) regs0 /\ KEEP regs0 R
    /\ HREGSL R /\ HSPL2 M.
Proof.
  intros mem0 m1 m X regs0 regs HL0 HK HSP0 HRG P10 P16 HSI Hs262 Hml3 Hla Hfd.
  pose proof HL0 as (HA0 & _ & _ & HDI & HAF & HSPL & _ & _ & _ & HTB & _).
  pose proof HDI as (_ & _ & (Ews & Ehs & Elbs)).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (DeflSlow6_1_free.wf_lbs _ HWF) as Wlb.
  pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  pose proof (ILISF_ofF X HSI Ews Ehs) as HIL0.
  destruct HSI as [Hs0 Hsl Hla0 Hih Hhm Hwm Hhs Hml Hms Hpl Hpm Hma Hstrat Hlazy Hsn Hse Hwb Hhb Hpb Hlh Hlfc Hdfc].
  (* f + 0x400: the tally's three stores *)
  destruct (DFsA6a_7.mA_blkL ROM mem0 S p zp ds flush ra sp RNG HA0 HF regs m1 m X HDI HAF HSPL HSP0 HTB HRG P10 P16
              ltac:(lia) ltac:(lia) Hms (proj1 Hsn) (proj2 Hsn))
    as (R1 & M1 & Hms1 & HDI1 & HAF1 & K1 & HRG1 & A10 & A14 & A12 & A13 & Hfr1).
  destruct (mB_factsF X (arr_get length_code_a (ds_match_length X - 3)) (szwrap 32 (ds_strstart X - ds_match_start X)))
    as (EZn & EZe & EZm & EZl & EZz & EZo & EYo & EYl & EYd).
  pose proof (linv_step1 mem0 m1 m X regs0 M1 _ HL0 HDI1 HAF1 (FKEEP_all _ _ K1) ltac:(rewrite EYo; lia)) as HL1.
  assert (HK1 : KEEP regs0 R1) by (apply (KEEP_via _ _ _ _ HK Hfr1); reflexivity).
  pose proof (HSPL2_keep2 m M1 HSP0 (FKEEP_all _ _ K1)) as HSP1.
  pose proof HL1 as (_ & _ & _ & _ & _ & HSPL1 & _ & _ & _ & HTB1 & _).
  pose proof HRG1 as ((_ & _ & Q19 & _ & _ & _ & _ & _ & Q2) & _).
  (* f + 0x588: the two Freq++ *)
  pose proof (dD_eqF X) as EDD. pose proof (szw_rngC (ds_strstart X - ds_match_start X)) as HDr.
  pose proof (length_code_bound (ds_match_length X - 3)) as Hlc.
  destruct (DFsA6a_8.mB_blkL ROM mem0 S p zp ds flush ra sp RNG HA0 HF R1 m1 M1 (DFsA6a_7.mdistF X)
              (szwrap 32 (ds_strstart X - ds_match_start X)) (arr_get length_code_a (ds_match_length X - 3))
              HDI1 HAF1 HSPL1 HTB1 A10 A14 Q2 Q19 HDr ltac:(rewrite EDD; exact Hfd) Hlc
              ltac:(rewrite EYl; apply Hlfc; lia) ltac:(rewrite EYd; exact Hdfc))
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & K2 & Hfr2).
  pose proof (linv_step1 mem0 m1 M1 _ regs0 M2 _ HL1 HDI2 HAF2 (FKEEP_all _ _ K2) ltac:(rewrite EZo, EYo; lia))
    as HL2.
  assert (HK2 : KEEP regs0 R2) by (apply (KEEP_via _ _ _ _ HK1 Hfr2); reflexivity).
  pose proof (HSPL2_keep2 M1 M2 HSP1 (FKEEP_all _ _ K2)) as HSP2'.
  pose proof HL2 as (_ & _ & _ & _ & _ & HSPLb & _).
  assert (HRG2 : IREGSL R2)
    by (unfold DFsA6a_1.IREGSL, DFsA6a_1.HREGSL in *; rewrite !Hfr2 by reflexivity; exact HRG1).
  (* f + 0x638: lookahead -= match_length, the insert test *)
  destruct (DFsA6a_9.mC_blkL ROM mem0 S p zp ds flush ra sp RNG HA0 HF R2 m1 M2 _ HDI2 HAF2 HSPLb HRG2
              ltac:(rewrite (Hfr2 12%bv eq_refl); exact A12) ltac:(rewrite (Hfr2 13%bv eq_refl); exact A13)
              ltac:(rewrite EZn; lia) ltac:(rewrite EZe; lia)
              ltac:(rewrite EZm; lia) ltac:(rewrite EZm, EZl; lia) ltac:(rewrite EZz; lia))
    as (R3 & M3 & Hms3 & HDI3 & HAF3 & K3 & HRG3 & A6' & A14' & A11' & A5' & Hfr3).
  rewrite (dist_eqF X ltac:(lia)) in Hms3, HDI3.
  rewrite EZn in A6'. rewrite EZe in A14'. rewrite EZm in A11'.
  destruct (fdist_factsF X) as (ET1 & ET2 & ET3 & ET4 & ET5 & ET6 & ET7 & ET8 & ET9 & ET10 & ET11 & ET12 & ET13).
  pose proof (linv_step1 mem0 m1 M2 _ regs0 M3 _ HL2 HDI3 HAF3 (FKEEP_all _ _ K3) ltac:(rewrite ET13, EZo; lia))
    as HL3.
  assert (HK3 : KEEP regs0 R3) by (apply (KEEP_via _ _ _ _ HK2 Hfr3); reflexivity).
  pose proof (HSPL2_keep2 M2 M3 HSP2' (FKEEP_all _ _ K3)) as HSP3.
  destruct (match_tailF mem0 m1 M3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fdist_st X) regs0 R3 (ds_sym_next X + 3) (ds_sym_end X) HL3 HK3 HSP3
              HRG3 ltac:(rewrite A11', ET2; reflexivity) A6' A14' ET4 ET5 HIL0 ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(lia))
    as (R4 & m4 & M4 & Hms4 & HL4 & HK4 & HRG4 & HSP4).
  exists R4, m4, M4. split.
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
    eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
  split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fmatch_st; exact HL4|]. split; [exact HK4|]. split; [exact HRG4 | exact HSP4].
Qed.

(** * The literal arm (f + 0xa3c -> the trip's end) *)
Lemma lit_armF : forall mem0 m1 m X regs0 regs,
  LINV mem0 m1 m X regs0 -> KEEP regs0 regs -> HSPL2 m -> IREGSL regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_M_free.strip_inv X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X + 262 <= 2 * ws -> 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X <= 2 * ws ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0xa3c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (endpcF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_next X + 3 =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_end X)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ LINV mem0 m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.flit_st X) regs0 /\ KEEP regs0 R
    /\ HREGSL R /\ HSPL2 M.
Proof.
  intros mem0 m1 m X regs0 regs HL0 HK HSP0 HRG HSI Hs262 Hla.
  pose proof HL0 as (HA0 & _ & _ & HDI & HAF & HSPL & _).
  pose proof HDI as (_ & _ & (Ews & Ehs & Elbs)).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (DeflSlow6_1_free.wf_lbs _ HWF) as Wlb.
  destruct HSI as [Hs0 Hsl Hla0 Hih Hhm Hwm Hhs Hml Hms Hpl Hpm Hma Hstrat Hlazy Hsn Hse Hwb Hhb Hpb Hlh Hlfc Hdfc].
  assert (Hwb' : forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) by (intros j Hj; apply Hwb; lia).
  pose proof (Hwb' (ds_strstart X) ltac:(lia)) as Hc.
  destruct (slit_factsF X) as (EYo & EYl & EYn & EYe & EYa & EYs).
  (* f + 0xa3c: the tally's three stores *)
  destruct (DFsA6a_10.litA_blkL ROM mem0 S p zp ds flush ra sp RNG HA0 HF regs m1 m X HDI HAF HSPL HSP0 HRG ltac:(lia)
              (proj1 Hsn) (proj2 Hsn) Hwb')
    as (R1 & M1 & Hms1 & HDI1 & HAF1 & K1 & HRG1 & A14 & A11 & A12 & Hfr1).
  pose proof (linv_step1 mem0 m1 m X regs0 M1 _ HL0 HDI1 HAF1 (FKEEP_all _ _ K1) ltac:(rewrite EYo; lia)) as HL1.
  assert (HK1 : KEEP regs0 R1) by (apply (KEEP_via _ _ _ _ HK Hfr1); reflexivity).
  pose proof HL1 as (_ & _ & _ & _ & _ & HSPL1 & _).
  pose proof HRG1 as ((_ & _ & Q19 & _ & _ & _ & _ & _ & Q2) & _).
  (* f + 0xbb4: dyn_ltree[c].Freq++ (the count's offset 4 * c in a4) *)
  destruct (DFsA6a_10.litB_blkL ROM mem0 S p zp ds flush ra sp RNG HA0 HF R1 m1 M1 (DFsA6a_10.slitF X)
              (arr_get (ds_window X) (ds_strstart X)) HDI1 HAF1 HSPL1 A14 Q2 Q19 Hc
              ltac:(rewrite EYl; apply Hlfc; lia))
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & K2 & Hfr2).
  pose proof (linv_step1 mem0 m1 M1 _ regs0 M2 _ HL1 HDI2 HAF2 (FKEEP_all _ _ K2) ltac:(rewrite lt_strmF; lia))
    as HL2.
  assert (HK2 : KEEP regs0 R2) by (apply (KEEP_via _ _ _ _ HK1 Hfr2); reflexivity).
  pose proof HL2 as (_ & _ & _ & _ & _ & HSPLb & _).
  assert (HRG2 : IREGSL R2)
    by (unfold DFsA6a_1.IREGSL, DFsA6a_1.HREGSL in *; rewrite !Hfr2 by reflexivity; exact HRG1).
  (* f + 0xbe0: lookahead--, strstart++, the bflush test *)
  destruct (DFsA6a_10.litC_blkL ROM mem0 S p zp ds flush ra sp RNG HA0 HF R2 m1 M2 _ HDI2 HAF2 HSPLb HRG2
              ltac:(rewrite (Hfr2 12%bv eq_refl); exact A12) ltac:(rewrite (Hfr2 11%bv eq_refl); exact A11)
              ltac:(rewrite lt_snF, EYn; lia) ltac:(rewrite lt_seF, EYe; lia) ltac:(rewrite lt_laF, EYa; lia)
              ltac:(rewrite lt_strF, EYs; lia))
    as (R3 & M3 & Hms3 & HDI3 & HAF3 & K3 & HRG3 & Hfr3).
  pose proof (linv_step1 mem0 m1 M2 _ regs0 M3 _ HL2 HDI3 HAF3 (FKEEP_all _ _ K3) ltac:(rewrite lc_strmF; lia))
    as HL3.
  assert (HK3 : KEEP regs0 R3) by (apply (KEEP_via _ _ _ _ HK2 Hfr3); reflexivity).
  rewrite (lit_eqF X Hc) in HL3.
  (* B6 (C), cure (i): a LOCAL equation for the end pc, over a variable state, in the place of
     `unfold DFsA6a_10.litC_pcL in Hms3`: the kernel checked that unfold and each rewrite after it by reducing
     the pc's `if` over the projections of the concrete setter-chain state set_dyn_ltree_fc (slitF X) (..) *)
  assert (PC : forall Y, DFsA6a_10.litC_pcL Y = endpcF (ds_sym_next Y =? ds_sym_end Y)) by reflexivity.
  rewrite PC in Hms3. rewrite lt_snF, lt_seF, EYn, EYe in Hms3.
  exists R3, M3. split.
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2 | exact Hms3]. }
  split; [exact HL3|]. split; [exact HK3|].
  split; [exact (proj1 HRG3)|].
  exact (HSPL2_keep2 M2 M3 (HSPL2_keep2 M1 M2 (HSPL2_keep2 m M1 HSP0 (FKEEP_all _ _ K1)) (FKEEP_all _ _ K2))
           (FKEEP_all _ _ K3)).
Qed.

End Walk.
End FXG.
